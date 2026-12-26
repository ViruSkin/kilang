import Ki.Code.Steps
/-! The operations: what the machine gives is the number that `Op.run` gives, and the conditions tell when an operation fails. -/
namespace Ki.Code
open Ki

variable {ρ : Names} {n : Nat} {F : List Fact}

theorem fine_good {t : IntTy} (h : t.fine = true) : t.good := by
  simp only [IntTy.fine, Bool.or_eq_true, beq_iff_eq] at h
  unfold IntTy.good; omega

theorem has_iff (t : IntTy) (x : Int) : t.has x = true ↔ t.lo ≤ x ∧ x ≤ t.hi := by simp [IntTy.has]

/-- x is the number of type t that the word a stands for, and a is as `canon` gives it. -/
structure Num (t : IntTy) (a : W) (x : Int) : Prop where
  good : t.good
  lo : t.lo ≤ x
  hi : x ≤ t.hi
  word : a = BitVec.ofInt 64 x

theorem Num.of {t : IntTy} (g : t.good) {a : W} (h : t.canon a = a) : Num t a (t.val a) := ⟨g, (val_range t a).1, (val_range t a).2, h.symm⟩

theorem Num.canon {t : IntTy} {a : W} {x : Int} (h : Num t a x) : t.canon a = a := by rw [h.word]; exact canon_ofInt t (good_top h.good) x ⟨h.lo, h.hi⟩

theorem Num.nat {t : IntTy} {a : W} {x : Int} (h : Num t a x) (hs : t.signed = false) : (a.toNat : Int) = x := by
  have h1 := hi_lt t (good_top h.good); have h2 := h.lo; have h3 := h.hi
  have h4 : t.lo = 0 := by simp [IntTy.lo, hs]
  rw [h.word, BitVec.toNat_ofInt]; omega

theorem hi_signed {t : IntTy} (ht : t.good) (hs : t.signed = true) : t.hi < 2 ^ 63 := by
  have := pow_mono (good_top ht)
  simp only [IntTy.hi, hs, ite_true]; omega

theorem Num.int {t : IntTy} {a : W} {x : Int} (h : Num t a x) (hs : t.signed = true) : a.toInt = x := by
  have h1 := hi_signed h.good hs; have h2 := h.lo; have h3 := h.hi
  have h4 := lo_ge t (good_top h.good)
  rw [h.word, word_toInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- The word, as a natural number, is the number but for a multiple of 2^64. -/
theorem Num.mod {t : IntTy} {a : W} {x : Int} (h : Num t a x) : (a.toNat : Int) = x % 2 ^ 64 := by
  rw [h.word, BitVec.toNat_ofInt]; omega

theorem ofInt_sub (x y : Int) : BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega

theorem ofInt_bmod (x : Int) : BitVec.ofInt 64 (x.bmod (2 ^ 64)) = BitVec.ofInt 64 x := by rw [← word_toInt, toInt_mod]

theorem count_eq {t : IntTy} (ht : t.good) {b : W} {y : Int} (h : (b.toNat : Int) = y % 2 ^ 64) :
    (if t.top = 63 then b else b &&& BitVec.ofNat 64 t.top).toNat % 64 = t.count y := by
  obtain ⟨top, s⟩ := t
  unfold IntTy.count IntTy.bits
  have hb := b.isLt
  rcases ht with g | g | g | g | g <;> simp only at g <;> subst g <;> simp only [ite_true, reduceIte, BitVec.toNat_and, BitVec.toNat_ofNat, reduceCtorEq, Nat.reduceEqDiff]
  · omega
  · rw [show 31 % 2 ^ 64 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show 15 % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show 7 % 2 ^ 64 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show 0 % 2 ^ 64 = 2 ^ 0 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem low_mod {t : IntTy} (ht : t.good) {a : W} {x : Int} (h : (a.toNat : Int) = x % 2 ^ 64) : t.low x = a.toNat % 2 ^ t.bits := by
  have d := pow_dvd (good_top ht)
  have p : (0 : Int) < 2 ^ t.bits := Int.pow_pos (by decide)
  have : (t.low x : Int) = (a.toNat % 2 ^ t.bits : Nat) := by
    unfold IntTy.low
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    push_cast
    rw [h, Int.emod_emod_of_dvd _ d]
  exact_mod_cast this

/-- Bit by bit on the low bits is bit by bit on the words. -/
theorem bits_word {t : IntTy} (ht : t.good) {a b c : W} {x y : Int} (ha : Num t a x) (hb : Num t b y) (g : Nat → Nat → Nat)
    (hg : ∀ p q k, g p q % 2 ^ k = g (p % 2 ^ k) (q % 2 ^ k)) (f : Bool → Bool → Bool) (hf : f false false = false)
    (hc : c.toNat = g a.toNat b.toNat) (hc' : ∀ i, i < 64 → c.getLsbD i = f (a.getLsbD i) (b.getLsbD i)) :
    c = BitVec.ofInt 64 (t.wrap (g (t.low x) (t.low y) : Nat)) := by
  have h := canon_bitwise ht f hf hc' ha.canon hb.canon
  rw [← h]
  show BitVec.ofInt 64 (t.wrap c.toNat) = _
  congr 1; apply wrap_congr
  rw [low_mod ht ha.mod, low_mod ht hb.mod, ← hg, hc]
  push_cast
  exact (Int.emod_emod_of_dvd _ (Int.dvd_refl _)).symm

theorem shl_word {a : W} {x : Int} (h : (a.toNat : Int) = x % 2 ^ 64) (c : Nat) : a <<< c = BitVec.ofInt 64 (x * 2 ^ c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
  have key : ∀ (M p : Nat) (q : Int), (p : Int) = q % M → ((p * 2 ^ c % M : Nat) : Int) = q * 2 ^ c % M := by
    intro M p q h; push_cast; rw [h, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have := key (2 ^ 64) a.toNat x h
  omega

theorem count_lt {t : IntTy} (ht : t.good) (y : Int) : t.count y < 64 := by
  have : t.bits ≤ 64 := by have := good_top ht; simp [IntTy.bits]; omega
  unfold IntTy.count; have : (0 : Int) < t.bits := by simp only [IntTy.bits]; omega
  have := Int.emod_lt_of_pos y this; have := Int.emod_nonneg y (show (t.bits : Int) ≠ 0 by omega); omega

theorem shr_word {t : IntTy} {a : W} {x : Int} (h : Num t a x) (c : Nat) :
    (if t.signed then a.sshiftRight c else a >>> c) = BitVec.ofInt 64 (x / 2 ^ c) := by
  have e2 : ((2 ^ c : Nat) : Int) = 2 ^ c := by push_cast; rfl
  cases hs : t.signed with
  | true =>
    simp only [ite_true]
    rw [← toInt_mod (a.sshiftRight c), BitVec.toInt_sshiftRight, h.int hs, Int.shiftRight_eq_div_pow, e2]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [← ofInt_toNat (a >>> c), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← h.nat hs]
    push_cast; rfl

theorem div_word {t : IntTy} {a b : W} {x y : Int} (ha : Num t a x) (hb : Num t b y) :
    (if t.signed then a.sdiv b else a / b) = BitVec.ofInt 64 (x.tdiv y) := by
  cases hs : t.signed with
  | true =>
    simp only [ite_true]
    rw [← toInt_mod (a.sdiv b), BitVec.toInt_sdiv, ha.int hs, hb.int hs]
    exact ofInt_bmod _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [← ofInt_toNat (a / b), BitVec.toNat_udiv, ← ha.nat hs, ← hb.nat hs]
    rfl

/-- The word that the terms stand for is that of the number. -/
theorem resTm_is (hF : FactsOk ρ n F) (op : Op) {t : IntTy} {a b : Tm} {u v : W} (ha : Is ρ n a u) (hb : Is ρ n b v) {x y : Int}
    (hx : Num t u x) (hy : Num t v y) : Is ρ n (resTm F op t a b) (BitVec.ofInt 64 (op.run t x y)) := by
  have g := hx.good
  have w : ∀ z : Int, t.canon (BitVec.ofInt 64 z) = BitVec.ofInt 64 (t.wrap z) := fun z => congrArg (BitVec.ofInt 64) (val_ofInt t (good_top g) z)
  have cnt : Is ρ n (if t.top = 63 then b else mkBin F .and b (.lit (BitVec.ofNat 64 t.top))) (if t.top = 63 then v else v &&& BitVec.ofNat 64 t.top) := by
    split
    · exact hb
    · exact mkBin_is hF .and hb (Is.lit _)
  have dv : Is ρ n (mkBin F (if t.signed then .sdiv else .udiv) a b) (BitVec.ofInt 64 (x.tdiv y)) := by
    refine (mkBin_is hF _ ha hb).to ?_
    rw [← div_word hx hy]; cases t.signed <;> rfl
  cases op <;> simp only [resTm, Op.run]
  · refine (mkBin_is hF .add ha hb).to ?_; rw [BitVec.ofInt_add, ← hx.word, ← hy.word]; rfl
  · refine (mkBin_is hF .sub ha hb).to ?_; rw [← ofInt_sub, ← hx.word, ← hy.word]; rfl
  · refine (mkBin_is hF .mul ha hb).to ?_; rw [BitVec.ofInt_mul, ← hx.word, ← hy.word]; rfl
  · exact dv
  · refine (mkBin_is hF .sub ha (mkBin_is hF .mul dv hb)).to ?_
    show u - BitVec.ofInt 64 (x.tdiv y) * v = _
    rw [hx.word, hy.word, ← BitVec.ofInt_mul, ofInt_sub]; congr 1
    have := Int.tmod_add_mul_tdiv x y; rw [Int.mul_comm] at this; omega
  · refine (mkExt_is hF g (mkBin_is hF .add ha hb)).to ?_; rw [← w, BitVec.ofInt_add, ← hx.word, ← hy.word]; rfl
  · refine (mkExt_is hF g (mkBin_is hF .sub ha hb)).to ?_; rw [← w, ← ofInt_sub, ← hx.word, ← hy.word]; rfl
  · refine (mkExt_is hF g (mkBin_is hF .mul ha hb)).to ?_; rw [← w, BitVec.ofInt_mul, ← hx.word, ← hy.word]; rfl
  · exact (mkBin_is hF .and ha hb).to (bits_word g hx hy (· &&& ·) (fun _ _ _ => Nat.and_mod_two_pow ..) (· && ·) rfl (BitVec.toNat_and ..) (fun i _ => BitVec.getLsbD_and ..))
  · exact (mkBin_is hF .or ha hb).to (bits_word g hx hy (· ||| ·) (fun _ _ _ => Nat.or_mod_two_pow ..) (· || ·) rfl (BitVec.toNat_or ..) (fun i _ => BitVec.getLsbD_or ..))
  · exact (mkBin_is hF .xor ha hb).to (bits_word g hx hy (· ^^^ ·) (fun _ _ _ => Nat.xor_mod_two_pow ..) (· ^^ ·) rfl (BitVec.toNat_xor ..) (fun i _ => BitVec.getLsbD_xor ..))
  · refine (mkExt_is hF g (mkBin_is hF .shl ha cnt)).to ?_
    rw [← w]; congr 1
    show u <<< (_ % 64) = _
    rw [count_eq g hy.mod]; exact shl_word hx.mod _
  · refine (mkBin_is hF _ ha cnt).to ?_
    rw [← shr_word hx, ← count_eq g hy.mod]
    cases t.signed <;> rfl

/-! ### The conditions -/

theorem bit_iff {a b : Bool} (h : a = true ↔ b = true) : bit a = bit b := by cases a <;> cases b <;> simp_all

theorem zero_iff (a : W) : (a == 0) = true ↔ a.toNat = 0 := by
  rw [beq_iff_eq]; constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl

theorem sub_zero (a b : W) : (a - b == 0) = true ↔ a = b := by
  rw [beq_iff_eq]; constructor
  · intro h; have := BitVec.sub_add_cancel a b; rw [h] at this; rw [← this]; simp
  · intro h; rw [h]; simp

theorem Is.cc {c : Cc} {k : Fk} {a b : Tm} {u v : W} (ha : Is ρ n a u) (hb : Is ρ n b v) {p : Bool} (h : c.holds (k.flags u v) = true ↔ p = true) :
    Is ρ n (mkCc F c k a b) (bit p) := (mkCc_is c k ha hb).to (bit_iff h)

/-- Bounds of the types of less than 64 bits. -/
theorem small {t : IntTy} (ht : t.good) (h : t.top < 63) : -(2 ^ 31 : Int) ≤ t.lo ∧ t.hi < 2 ^ 32 ∧ (t.signed = true → t.hi < 2 ^ 31) ∧ (t.signed = false → t.lo = 0) := by
  obtain ⟨top, s⟩ := t
  rcases ht with g | g | g | g | g <;> simp only at g <;> subst g <;> cases s <;> simp_all [IntTy.lo, IntTy.hi, IntTy.bits]

theorem fitsTm_is (hF : FactsOk ρ n F) {t : IntTy} (ht : t.good) (h63 : t.top < 63) {r : Tm} {z : Int} (hr : Is ρ n r (BitVec.ofInt 64 z))
    (h1 : -(2 ^ 63) ≤ z) (h2 : if t.signed then z < 2 ^ 63 else z < 2 ^ 64) : Is ρ n (fitsTm F t r) (bit (t.has z)) := by
  have ⟨b1, b2, b3, b4⟩ := small ht h63
  unfold fitsTm
  cases hs : t.signed with
  | true =>
    simp only [hs, ite_true] at h2 ⊢
    refine (mkExt_is hF ht hr).cc hr ?_
    simp only [Cc.holds, Fk.flags, Flags.sub]
    rw [sub_zero, has_iff]
    constructor
    · intro e
      have e1 : t.canon (BitVec.ofInt 64 z) = BitVec.ofInt 64 (t.wrap z) := congrArg (BitVec.ofInt 64) (val_ofInt t (good_top ht) z)
      have e2 := congrArg BitVec.toInt (e1.symm.trans e)
      have ⟨w1, w2⟩ := wrap_range t z
      have := b3 hs
      rw [word_toInt, word_toInt, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at e2
      omega
    · intro e; exact canon_ofInt t (good_top ht) z e
  | false =>
    simp only [hs, Bool.false_eq_true, ite_false] at h2 ⊢
    refine (mkBin_is hF .shr hr (Is.lit _)).cc (Is.lit _) ?_
    simp only [Cc.holds, Fk.flags, Flags.logic]
    rw [zero_iff, has_iff]
    obtain ⟨top, s⟩ := t
    simp only at hs h63; subst hs
    rcases ht with g | g | g | g | g <;> simp only at g <;> subst g <;>
      simp only [Bin.run, Sh.run, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofInt, IntTy.bits, IntTy.lo, IntTy.hi, Bool.false_eq_true, ite_false,
        Nat.reduceAdd, Nat.reduceMod, Nat.reducePow] <;> omega

theorem mul_small {x y : Int} {p q : Int} (h1 : -p ≤ x) (h2 : x ≤ p) (h3 : -q ≤ y) (h4 : y ≤ q) (_ : 0 ≤ p) (hq : 0 ≤ q) : -(p * q) ≤ x * y ∧ x * y ≤ p * q := by
  have a : (x * y).natAbs ≤ (p * q).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have : 0 ≤ p * q := Int.mul_nonneg (by omega) hq
  omega

/-- The condition of `passes` holds where the operation does not fail. -/
theorem passes_is (hF : FactsOk ρ n F) (op : Op) {t : IntTy} {a b : Tm} {u v : W} (ha : Is ρ n a u) (hb : Is ρ n b v) {x y : Int}
    (hx : Num t u x) (hy : Num t v y) {c : Tm} (e : passes F op t a b = some c) : Is ρ n c (bit (!op.fails t x y)) := by
  have g := hx.good
  have x1 := hx.lo; have x2 := hx.hi; have y1 := hy.lo; have y2 := hy.hi
  have addw : Is ρ n (mkBin F .add a b) (BitVec.ofInt 64 (x + y)) := resTm_is hF .add ha hb hx hy
  have subw : Is ρ n (mkBin F .sub a b) (BitVec.ofInt 64 (x - y)) := resTm_is hF .sub ha hb hx hy
  have mulw : Is ρ n (mkBin F .mul a b) (BitVec.ofInt 64 (x * y)) := resTm_is hF .mul ha hb hx hy
  have big : ¬ t.top < 63 → t.top = 63 := by have := good_top g; omega
  cases op <;> simp only [passes, reduceCtorEq] at e
  · -- add
    simp only [Option.some.injEq] at e; subst e
    simp only [Op.fails, Bool.not_not]
    split
    · rename_i h
      have ⟨b1, b2, b3, b4⟩ := small g h
      exact fitsTm_is hF g h addw (by omega) (by split <;> omega)
    · rename_i h
      have h := big h
      cases hs : t.signed with
      | true =>
        refine ha.cc hb ?_
        have i1 := hx.int hs; have i2 := hy.int hs
        simp only [ite_true, Cc.holds, Fk.flags, Flags.add, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
        rw [has_iff, BitVec.toInt_add, i1, i2]
        simp only [IntTy.lo, IntTy.hi, hs, h, ite_true, Int.bmod]; omega
      | false =>
        refine ha.cc hb ?_
        have i1 := hx.nat hs; have i2 := hy.nat hs
        simp only [Bool.false_eq_true, ite_false, Cc.holds, Fk.flags, Flags.add, Bool.not_eq_true', decide_eq_false_iff_not]
        rw [has_iff]
        simp only [IntTy.lo, IntTy.hi, hs, IntTy.bits, h, Bool.false_eq_true, ite_false]; omega
  · -- sub
    simp only [Option.some.injEq] at e; subst e
    simp only [Op.fails, Bool.not_not]
    split
    · rename_i h
      have ⟨b1, b2, b3, b4⟩ := small g h
      exact fitsTm_is hF g h subw (by omega) (by split <;> omega)
    · rename_i h
      have h := big h
      cases hs : t.signed with
      | true =>
        refine ha.cc hb ?_
        have i1 := hx.int hs; have i2 := hy.int hs
        simp only [ite_true, Cc.holds, Fk.flags, Flags.sub, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
        rw [has_iff, BitVec.toInt_sub, i1, i2]
        simp only [IntTy.lo, IntTy.hi, hs, h, ite_true, Int.bmod]; omega
      | false =>
        refine ha.cc hb ?_
        have i1 := hx.nat hs; have i2 := hy.nat hs
        have j1 := u.isLt
        simp only [Bool.false_eq_true, ite_false, Cc.holds, Fk.flags, Flags.sub, Bool.not_eq_true', decide_eq_false_iff_not]
        rw [has_iff]
        simp only [IntTy.lo, IntTy.hi, hs, IntTy.bits, h, Bool.false_eq_true, ite_false]; omega
  · -- mul
    simp only [Op.fails, Bool.not_not]
    split at e
    · rename_i h
      simp only [Option.some.injEq] at e; subst e
      have ⟨b1, b2, b3, b4⟩ := small g (by omega)
      cases hs : t.signed with
      | true =>
        have := b3 hs
        have ⟨m1, m2⟩ := mul_small (x := x) (y := y) (p := 2 ^ 31) (q := 2 ^ 31) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact fitsTm_is hF g (by omega) mulw (by omega) (by simp only [hs, ite_true]; omega)
      | false =>
        have := b4 hs
        have m0 : 0 ≤ x * y := Int.mul_nonneg (by omega) (by omega)
        have m1 : x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        exact fitsTm_is hF g (by omega) mulw (by omega) (by simp only [hs, Bool.false_eq_true, ite_false]; omega)
    · split at e
      · exact absurd e (by simp)
      · rename_i h
        have h := big h
        split at e
        · rename_i hs
          simp only [Option.some.injEq] at e; subst e
          refine (mkBin_is hF .mulhs ha hb).cc (mkBin_is hF .sar mulw (Is.lit _)) ?_
          have i1 := hx.int hs; have i2 := hy.int hs
          simp only [Cc.holds, Fk.flags, Flags.sub]
          rw [sub_zero, has_iff]
          simp only [Bin.run, Sh.run, mulhs, i1, i2]
          have l1 : t.lo = -(2 ^ 63) := by simp [IntTy.lo, hs, h]
          have l2 : t.hi = 2 ^ 63 - 1 := by simp [IntTy.hi, hs, h]
          have ⟨m1, m2⟩ := mul_small (x := x) (y := y) (p := 2 ^ 63) (q := 2 ^ 63) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          rw [l1, l2]
          generalize x * y = z at m1 m2 ⊢
          have e3 : ((BitVec.ofInt 64 z).sshiftRight ((63 : W).toNat % 64)).toInt = z.bmod (2 ^ 64) / 2 ^ 63 := by
            rw [BitVec.toInt_sshiftRight, word_toInt, Int.shiftRight_eq_div_pow]; rfl
          rw [← BitVec.toInt_inj, e3, word_toInt, Int.bmod_eq_of_le (n := z / 2 ^ 64) (by omega) (by omega)]
          simp only [Int.bmod]; omega
        · rename_i hs
          have hs : t.signed = false := by simpa using hs
          simp only [Option.some.injEq] at e; subst e
          refine (mkBin_is hF .mulhu ha hb).cc (Is.lit _) ?_
          have i1 := hx.nat hs; have i2 := hy.nat hs
          have j1 := u.isLt; have j2 := v.isLt
          simp only [Cc.holds, Fk.flags, Flags.logic]
          rw [zero_iff, has_iff]
          have l1 : t.lo = 0 := by simp [IntTy.lo, hs]
          have l2 : t.hi = 2 ^ 64 - 1 := by simp [IntTy.hi, hs, h, IntTy.bits]
          rw [l1, l2, ← i1, ← i2]
          simp only [Bin.run, mulhu, BitVec.toNat_ofNat]
          have m : u.toNat * v.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
          have m' : ((u.toNat * v.toNat : Nat) : Int) = u.toNat * v.toNat := by push_cast; rfl
          rw [← m']
          generalize u.toNat * v.toNat = z at m
          omega
  all_goals
    split at e
    · exact absurd e (by simp)
    · rename_i hs
      have hs : t.signed = false := by simpa using hs
      simp only [Option.some.injEq] at e; subst e
      refine hb.cc (Is.lit _) ?_
      have i1 := hx.nat hs; have i2 := hy.nat hs
      simp only [Cc.holds, Fk.flags, Flags.logic, Op.fails, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true', Bool.not_not, decide_eq_false_iff_not]
      rw [has_iff, ← Bool.not_eq_true, zero_iff]
      have l1 : t.lo = 0 := by simp [IntTy.lo, hs]
      have d1 : 0 ≤ x.tdiv y := Int.tdiv_nonneg (by omega) (by omega)
      have d2 : x.tdiv y ≤ x := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; exact Int.ediv_le_self _ (by omega)
      omega

theorem Is.run (hF : FactsOk ρ n F) {t : IntTy} (ht : t.good) {a : Tm} {w : W} (h : Is ρ n a w) (hc : canonT F t a = true) : Num t w (t.val w) :=
  .of ht (h.canon hF ht hc)

/-- Each condition of `castTms` holds where a number of type t is one of type u. -/
theorem castTms_is (hF : FactsOk ρ n F) {t u : IntTy} (hu : u.good) (hf : t.fits u = false) {a : Tm} {w : W} (ha : Is ρ n a w) {x : Int} (hx : Num t w x)
    {c : Tm} (hc : (castTms F t u a).contains c = true) : Is ρ n c (bit (u.has x)) := by
  have hc := List.contains_iff_mem.1 hc
  have ht := hx.good
  have sh : ∀ k, k < 64 → Is ρ n (mkCc F .e .logic (mkBin F .shr a (.lit (BitVec.ofNat 64 k))) (.lit 0)) (bit (decide (w.toNat / 2 ^ k = 0))) := by
    intro k hk
    refine (mkBin_is hF .shr ha (Is.lit _)).cc (Is.lit _) ?_
    simp only [Cc.holds, Fk.flags, Flags.logic]
    rw [zero_iff, decide_eq_true_iff]
    simp only [Bin.run, Sh.run, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [show k % 2 ^ 64 % 64 = k by omega]
  have ns : Is ρ n (mkCc F .ns .logic a (.lit 0)) (bit (decide (w.toNat < 2 ^ 63))) := by
    refine ha.cc (Is.lit _) ?_
    simp only [Cc.holds, Fk.flags, Flags.logic, Bool.not_eq_true']
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not, decide_eq_true_iff]; omega
  have x1 := hx.lo; have x2 := hx.hi
  have m := hx.mod
  have goal : ∀ {p : Bool} {c : Tm}, Is ρ n c (bit p) → (p = true ↔ u.lo ≤ x ∧ x ≤ u.hi) → Is ρ n c (bit (u.has x)) := by
    intro p c h1 h2; exact h1.to (bit_iff (h2.trans (has_iff u x).symm))
  have l1 := lo_ge t (good_top ht)
  have l2 := hi_lt t (good_top ht)
  unfold castTms at hc
  simp only at hc
  cases hus : u.signed with
  | true =>
    simp only [hus, ite_true, Bool.true_and, List.mem_append] at hc
    rcases hc with hc | hc
    · split at hc
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        simp only [List.mem_singleton] at hc; subst hc
        refine ((mkExt_is hF hu ha).cc (p := u.has x) ha ?_)
        have hxw : w = BitVec.ofInt 64 x := hx.word
        simp only [Cc.holds, Fk.flags, Flags.sub]
        rw [sub_zero, has_iff]
        constructor
        · intro e
          rw [hxw] at e
          have e1 : u.canon (BitVec.ofInt 64 x) = BitVec.ofInt 64 (u.wrap x) := congrArg (BitVec.ofInt 64) (val_ofInt u (good_top hu) x)
          have e2 := congrArg BitVec.toInt (e1.symm.trans e)
          have ⟨w1, w2⟩ := wrap_range u x
          have l3 := hi_signed ht h.2
          have l4 := hi_signed hu hus
          have l5 := lo_ge u (good_top hu)
          rw [word_toInt, word_toInt, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at e2
          omega
        · intro e; rw [hxw]; exact canon_ofInt u (good_top hu) x e
      · simp at hc
    · split at hc
      · rename_i h
        have hts : t.signed = false := by simpa using h
        have hn := hx.nat hts
        rcases List.mem_cons.1 hc with hc | hc
        · subst hc
          refine goal (sh u.top (by have := good_top hu; omega)) ?_
          rw [decide_eq_true_iff, ← hn]
          obtain ⟨top, s⟩ := u
          simp only at hus; subst hus
          rcases hu with g | g | g | g | g <;> simp only at g <;> subst g <;> simp only [IntTy.lo, IntTy.hi, ite_true] <;> omega
        · split at hc
          · rename_i h63
            simp only [List.mem_singleton] at hc; subst hc
            refine goal ns ?_
            rw [decide_eq_true_iff, ← hn]
            simp only [IntTy.lo, IntTy.hi, hus, h63, ite_true]; omega
          · simp at hc
      · simp at hc
  | false =>
    simp only [hus, Bool.false_eq_true, ite_false] at hc
    split at hc
    · rename_i h63
      simp only [List.mem_singleton] at hc; subst hc
      refine goal (sh u.bits (by simp only [IntTy.bits]; omega)) ?_
      rw [decide_eq_true_iff]
      obtain ⟨top, s⟩ := u
      simp only at hus h63; subst hus
      rcases hu with g | g | g | g | g <;> simp only at g <;> subst g <;>
        simp only [IntTy.lo, IntTy.hi, IntTy.bits, Bool.false_eq_true, ite_false, Nat.reduceAdd] <;> omega
    · rename_i h63
      have h63 : u.top = 63 := by have := good_top hu; omega
      have hts : t.signed = true := by
        cases h : t.signed with
        | true => rfl
        | false => simp [IntTy.fits, h, hus, h63] at hf; have := good_top ht; omega
      have l3 := hi_signed ht hts
      have fin : (w.toNat < 2 ^ 63) ↔ u.lo ≤ x ∧ x ≤ u.hi := by
        simp only [IntTy.lo, IntTy.hi, hus, h63, IntTy.bits, Bool.false_eq_true, ite_false]; omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | hc <;> subst hc
      · refine goal (sh 63 (by omega)) ?_
        rw [decide_eq_true_iff, ← fin]; omega
      · refine goal ns ?_
        rw [decide_eq_true_iff, ← fin]

theorem cmp_is (c : Cmp) {t : IntTy} {a b : Tm} {u v : W} (ha : Is ρ n a u) (hb : Is ρ n b v) {x y : Int}
    (hx : Num t u x) (hy : Num t v y) : Is ρ n (mkCc F (c.cc t.signed) .sub a b) (bit (c.run x y)) := by
  refine ha.cc hb ?_
  have e : (u - v == 0) = true ↔ x = y := by
    rw [sub_zero]
    constructor
    · intro h
      cases hs : t.signed with
      | true => rw [← hx.int hs, ← hy.int hs, h]
      | false => rw [← hx.nat hs, ← hy.nat hs, h]
    · intro h; rw [hx.word, hy.word, h]
  have z : (u - v == 0) = decide (x = y) := by
    rw [Bool.eq_iff_iff, e, decide_eq_true_iff]
  cases hs : t.signed with
  | true =>
    have l : ((u - v).msb != decide ((u - v).toInt ≠ u.toInt - v.toInt)) = decide (x < y) := by
      have h1 := hx.lo; have h2 := hx.hi; have h3 := hy.lo; have h4 := hy.hi
      have h5 := hi_signed hx.good hs; have h6 := lo_ge t (good_top hx.good)
      rw [BitVec.msb_eq_toInt, BitVec.toInt_sub, hx.int hs, hy.int hs, Bool.eq_iff_iff]
      simp only [Int.bmod, bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq]
      omega
    have l' : ((u - v).msb == decide ((u - v).toInt ≠ u.toInt - v.toInt)) = !decide (x < y) := by rw [← l]; simp [bne]
    cases c <;> simp only [Cmp.cc, ite_true, Cc.holds, Fk.flags, Flags.sub, z, l, l', Cmp.run] <;> simp <;> omega
  | false =>
    have h1 := hx.nat hs; have h2 := hy.nat hs
    cases c <;> simp only [Cmp.cc, Bool.false_eq_true, ite_false, Cc.holds, Fk.flags, Flags.sub, z, Cmp.run] <;> simp <;> omega

theorem truthy_is {a : Tm} {w : W} (ha : Is ρ n a w) : Is ρ n (truthy F a) (bit (w != 0)) := by
  refine ha.cc (Is.lit _) ?_; simp [Cc.holds, Fk.flags, Flags.logic]

theorem falsy_is {a : Tm} {w : W} (ha : Is ρ n a w) : Is ρ n (falsy F a) (bit (w == 0)) := by
  refine ha.cc (Is.lit _) ?_; simp [Cc.holds, Fk.flags, Flags.logic]

/-- Where nothing fails the result is a number of the type. -/
theorem run_range (op : Op) {t : IntTy} {u v : W} {x y : Int} (hx : Num t u x) (hy : Num t v y) (h : op.fails t x y = false) :
    t.lo ≤ op.run t x y ∧ op.run t x y ≤ t.hi := by
  have x1 := hx.lo; have x2 := hx.hi
  have l1 := lo_le t; have l2 := hi_ge t
  cases op <;> simp only [Op.fails, Bool.or_eq_false_iff, Bool.not_eq_false', has_iff, decide_eq_false_iff_not] at h <;> simp only [Op.run]
  case add | sub | mul => exact h
  case div => exact h.2
  case mod =>
    have := Int.tmod_add_mul_tdiv x y
    rcases Int.lt_or_le x 0 with g | g
    · have a : x ≤ x.tmod y ∧ x.tmod y ≤ 0 := by
        have e : (-x).tmod y = -(x.tmod y) := Int.neg_tmod ..
        have b1 := Int.tmod_nonneg y (show 0 ≤ -x by omega)
        have b2 : (-x).tmod y ≤ -x := by
          have := Int.natAbs_tmod (-x) y
          have := Nat.mod_le (-x).natAbs y.natAbs
          omega
        omega
      omega
    · have b1 := Int.tmod_nonneg y g
      have b2 : x.tmod y ≤ x := by
        have := Int.natAbs_tmod x y
        have := Nat.mod_le x.natAbs y.natAbs
        omega
      omega
  case shr =>
    have hp : (0 : Int) < 2 ^ t.count y := Int.pow_pos (by decide)
    constructor
    · rw [Int.le_ediv_iff_mul_le hp]
      have : t.lo * 2 ^ t.count y ≤ t.lo * 1 := Int.mul_le_mul_of_nonpos_left l1 (by omega)
      omega
    · rcases Int.lt_or_le x 0 with h | h
      · have := Int.ediv_neg_of_neg_of_pos h hp; omega
      · have := Int.ediv_le_self (2 ^ t.count y) h; omega
  all_goals exact wrap_range t _

theorem after_ok (hF : FactsOk ρ n F) (op : Op) {t : IntTy} {a b : Tm} {u v : W} (ha : Is ρ n a u) (hb : Is ρ n b v) {x y : Int}
    (hx : Num t u x) (hy : Num t v y) (h : op.fails t x y = false) : FactsOk ρ n (after F op t a b) := by
  have r := resTm_is hF op ha hb hx hy
  have rr := run_range op hx hy h
  have G : FactsOk ρ n (if t.top = 63 then F else .canon (resTm F op t a b) t :: F) := by
    split
    · exact hF
    · intro f hf
      rcases List.mem_cons.1 hf with e | hf
      · subst e; exact ⟨hx.good, r.1, by rw [r.2]; exact canon_ofInt t (good_top hx.good) _ rr⟩
      · exact hF f hf
  have dv : (op = .div ∨ op = .mod) → v ≠ 0 ∧ (t.signed = true → ¬ (v = -1 ∧ u = BitVec.intMin 64)) := by
    intro ho
    have h' : y ≠ 0 ∧ t.lo ≤ x.tdiv y ∧ x.tdiv y ≤ t.hi := by
      rcases ho with e | e <;> subst e <;> simpa only [Op.fails, Bool.or_eq_false_iff, Bool.not_eq_false', has_iff, decide_eq_false_iff_not, ne_eq] using h
    constructor
    · intro e
      cases hs : t.signed with
      | true => have := hy.int hs; rw [e] at this; simp at this; omega
      | false => have := hy.nat hs; rw [e] at this; simp at this; omega
    · intro hs ⟨e1, e2⟩
      have i1 := hy.int hs; have i2 := hx.int hs
      rw [e1] at i1; rw [e2] at i2
      have i1 : y = -1 := by rw [← i1]; rfl
      have i2 : x = -(2 ^ 63) := by rw [← i2]; rfl
      have := hi_signed hx.good hs
      rw [i1, i2, show (-(2 ^ 63) : Int).tdiv (-1) = 2 ^ 63 from rfl] at h'
      omega
  unfold after
  cases op <;> simp only <;> try exact G
  all_goals
    split
    · rename_i hs
      intro f hf
      rcases List.mem_cons.1 hf with e | hf
      · subst e; have := dv (by simp); exact ⟨ha.1, hb.1, by rw [hb.2]; exact this.1, by rw [hb.2, ha.2]; exact this.2 hs⟩
      · exact G f hf
    · intro f hf
      rcases List.mem_cons.1 hf with e | hf
      · subst e; have := dv (by simp); exact ⟨hb.1, by rw [hb.2]; exact this.1⟩
      · exact G f hf

end Ki.Code
