import Ki.Code.Words
/-! The terms of `Sym` and what makes them. -/
namespace Ki.Code
open Ki

/-- The names of the term are below n and hold numbers of their types. -/
def Tm.ok (ρ : Names) (n : Nat) : Tm → Prop
  | .sym i t => i < n ∧ t.good ∧ t.canon (ρ i) = ρ i
  | .lit _ => True
  | .bin _ a b | .cc _ _ a b => a.ok ρ n ∧ b.ok ρ n
  | .ext t a => t.good ∧ a.ok ρ n

/-- The term t stands for the word w. -/
def Is (ρ : Names) (n : Nat) (t : Tm) (w : W) : Prop := t.ok ρ n ∧ t.eval ρ = w

def Fact.ok (ρ : Names) (n : Nat) : Fact → Prop
  | .canon a t => t.good ∧ a.ok ρ n ∧ t.canon (a.eval ρ) = a.eval ρ
  | .nz a => a.ok ρ n ∧ a.eval ρ ≠ 0
  | .divs a b => a.ok ρ n ∧ b.ok ρ n ∧ b.eval ρ ≠ 0 ∧ ¬ (b.eval ρ = -1 ∧ a.eval ρ = BitVec.intMin 64)

def FactsOk (ρ : Names) (n : Nat) (F : List Fact) : Prop := ∀ f ∈ F, f.ok ρ n

variable {ρ : Names} {n : Nat} {F : List Fact}

/-- ρ and σ give the same to the names below n. -/
def Agree (n : Nat) (ρ σ : Names) : Prop := ∀ i < n, ρ i = σ i

theorem Agree.eval {σ : Names} {m : Nat} (h : Agree n ρ σ) (hm : n ≤ m) : ∀ {t : Tm}, t.ok ρ n → t.ok σ m ∧ t.eval σ = t.eval ρ
  | .sym i t, ⟨h1, h2, h3⟩ => ⟨⟨by omega, h2, by rw [← h i h1]; exact h3⟩, (h i h1).symm⟩
  | .lit _, _ => ⟨trivial, rfl⟩
  | .bin o a b, ⟨h1, h2⟩ => by
    have ⟨a1, a2⟩ := Agree.eval h hm h1; have ⟨b1, b2⟩ := Agree.eval h hm h2
    exact ⟨⟨a1, b1⟩, by simp [Tm.eval, a2, b2]⟩
  | .cc c k a b, ⟨h1, h2⟩ => by
    have ⟨a1, a2⟩ := Agree.eval h hm h1; have ⟨b1, b2⟩ := Agree.eval h hm h2
    exact ⟨⟨a1, b1⟩, by simp [Tm.eval, a2, b2]⟩
  | .ext t a, ⟨h1, h2⟩ => by
    have ⟨a1, a2⟩ := Agree.eval h hm h2
    exact ⟨⟨h1, a1⟩, by simp [Tm.eval, a2]⟩

theorem Agree.is {σ : Names} {m : Nat} (h : Agree n ρ σ) (hm : n ≤ m) {t : Tm} {w : W} (ht : Is ρ n t w) : Is σ m t w := by
  have := h.eval hm ht.1; exact ⟨this.1, this.2.trans ht.2⟩

theorem Agree.facts {σ : Names} {m : Nat} (h : Agree n ρ σ) (hm : n ≤ m) (hF : FactsOk ρ n F) : FactsOk σ m F := by
  intro f hf
  have := hF f hf
  cases f with
  | canon a t => have ⟨g, a1, a2⟩ := this; have ⟨b1, b2⟩ := h.eval hm a1; exact ⟨g, b1, by rw [b2]; exact a2⟩
  | nz a => have ⟨a1, a2⟩ := this; have ⟨b1, b2⟩ := h.eval hm a1; exact ⟨b1, by rw [b2]; exact a2⟩
  | divs a b =>
    have ⟨a1, a2, a3⟩ := this; have ⟨b1, b2⟩ := h.eval hm a1; have ⟨c1, c2⟩ := h.eval hm a2
    exact ⟨b1, c1, by rw [b2, c2]; exact a3⟩

theorem Agree.refl (n : Nat) (ρ : Names) : Agree n ρ ρ := fun _ _ => rfl
theorem Agree.trans {σ τ : Names} {m : Nat} (h : Agree n ρ σ) (g : Agree m σ τ) (hm : n ≤ m) : Agree n ρ τ :=
  fun i hi => (h i hi).trans (g i (by omega))
theorem Agree.symm {σ : Names} (h : Agree n ρ σ) : Agree n σ ρ := fun i hi => (h i hi).symm
theorem Agree.le {σ : Names} {m : Nat} (h : Agree n ρ σ) (hm : m ≤ n) : Agree m ρ σ := fun i hi => h i (by omega)

/-! ### Numbers of a type -/

theorem range_canon {a : IntTy} (ha : a.good) {w : W} (h : a.canon w = w) {b : IntTy} (hb : b.good)
    (h1 : b.lo ≤ a.lo) (h2 : a.hi ≤ b.hi) : b.canon w = w := by
  obtain ⟨n, l, u, rfl⟩ := (canon_iff (good_top ha)).1 h
  exact canon_ofInt b (good_top hb) n ⟨by omega, by omega⟩

theorem into_sound {a b : IntTy} (ha : a.good) (hb : b.good) (h : a.into b = true) {w : W} (hw : a.canon w = w) : b.canon w = w := by
  obtain ⟨x, s⟩ := a
  obtain ⟨y, u⟩ := b
  simp only [IntTy.into, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨⟨h1, h2⟩, h3⟩
  · exact canon_top h w
  · rw [← h]; exact hw
  · refine range_canon ha hw hb ?_ ?_ <;>
    · rcases ha with h | h | h | h | h <;> simp only at h <;> subst h <;> (first | (simp only at h1; omega) | skip) <;>
        rcases hb with h | h | h | h | h <;> simp only at h <;> subst h <;> (first | (simp only at h2; omega) | skip) <;>
        cases s <;> cases u <;> simp_all [IntTy.lo, IntTy.hi, IntTy.bits]

theorem fits_sound {a b : IntTy} (ha : a.good) (hb : b.good) (h : a.fits b = true) (n : Int) (hn : a.lo ≤ n ∧ n ≤ a.hi) : b.lo ≤ n ∧ n ≤ b.hi := by
  obtain ⟨x, s⟩ := a
  obtain ⟨y, u⟩ := b
  rcases ha with g | g | g | g | g <;> simp only at g <;> subst g <;>
    rcases hb with g | g | g | g | g <;> simp only at g <;> subst g <;>
    cases s <;> cases u <;> simp_all [IntTy.lo, IntTy.hi, IntTy.bits, IntTy.fits] <;> omega

theorem canon_01 {t : IntTy} (ht : t.good) (h : t.top = 63 ∨ 1 ≤ t.top ∨ t.signed = false) (b : Bool) : t.canon (if b then 1 else 0) = if b then 1 else 0 := by
  obtain ⟨x, s⟩ := t
  rcases ht with g | g | g | g | g <;> simp only at g <;> subst g <;> cases s <;> cases b <;> simp at h ⊢ <;> decide

/-- Bit by bit: an operation of truths that gives 0 for 0 and 0. -/
theorem canon_bitwise {t : IntTy} (ht : t.good) (f : Bool → Bool → Bool) (hf : f false false = false) {a b c : W}
    (hc : ∀ i, i < 64 → c.getLsbD i = f (a.getLsbD i) (b.getLsbD i)) (ha : t.canon a = a) (hb : t.canon b = b) : t.canon c = c := by
  have hbits : t.bits ≤ 64 := by have := good_top ht; simp [IntTy.bits]; omega
  cases hs : t.signed with
  | true =>
    rw [canon_s_iff ht hs] at *
    intro i h1 h2
    have := good_top ht
    rw [hc i h2, hc t.top (by omega), ha i h1 h2, hb i h1 h2]
  | false =>
    rw [canon_u_iff ht hs] at *
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e : ∀ x : W, x.toNat.testBit i = x.getLsbD i := fun x => rfl
    rw [e]
    by_cases h2 : i < 64
    · rw [hc i h2, ← e a, ← e b, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi)),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi)), hf]
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem canon_le {t : IntTy} (ht : t.good) (hs : t.signed = false) {a c : W} (ha : t.canon a = a) (h : c.toNat ≤ a.toNat) : t.canon c = c := by
  rw [canon_u_iff ht hs] at *; omega

theorem canon_sar {t : IntTy} (ht : t.good) {a : W} (ha : t.canon a = a) (n : Nat) : t.canon (a.sshiftRight n) = a.sshiftRight n := by
  have hr := good_top ht
  by_cases h63 : t.top = 63
  · exact canon_top h63 _
  have ⟨v, l, u, e⟩ := (canon_iff hr).1 ha
  have hl := lo_ge t hr
  have hlo := lo_le t
  have hhi := hi_ge t
  have hu : t.hi < 2 ^ 63 := by
    obtain ⟨x, s⟩ := t
    rcases ht with g | g | g | g | g <;> simp only at g <;> subst g <;> cases s <;> simp_all [IntTy.hi, IntTy.bits]
  have hv : a.toInt = v := by rw [e, word_toInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have h1 : v / 2 ^ n ≤ t.hi := by
    rcases Int.lt_or_le v 0 with h | h
    · have := Int.ediv_neg_of_neg_of_pos h hp; omega
    · have := Int.ediv_le_self (2 ^ n) h; omega
  have h2 : t.lo ≤ v / 2 ^ n := by
    rw [Int.le_ediv_iff_mul_le hp]
    have : t.lo * 2 ^ n ≤ t.lo * 1 := Int.mul_le_mul_of_nonpos_left hlo (by omega)
    omega
  rw [canon_iff hr]
  refine ⟨v / 2 ^ n, h2, h1, ?_⟩
  apply BitVec.eq_of_toInt_eq
  have e2 : ((2 ^ n : Nat) : Int) = 2 ^ n := by simp
  rw [BitVec.toInt_sshiftRight, hv, word_toInt, Int.shiftRight_eq_div_pow, e2, Int.bmod_eq_of_le (by omega) (by omega)]

theorem canonT_sound (hF : FactsOk ρ n F) {t : IntTy} (ht : t.good) : ∀ {a : Tm}, a.ok ρ n → canonT F t a = true → t.canon (a.eval ρ) = a.eval ρ := by
  have fact : ∀ a : Tm, F.contains (.canon a t) = true → t.canon (a.eval ρ) = a.eval ρ := fun a h =>
    (hF _ (List.contains_iff_mem.1 h)).2.2
  intro a
  induction a with
  | sym i u =>
    intro ho h
    simp only [canonT, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact into_sound ho.2.1 ht h ho.2.2
    · exact canon_top h _
    · exact fact _ h
  | lit w => intro _ h; exact eq_of_beq h
  | cc c k a b _ _ =>
    intro ho h
    simp only [canonT, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with (h | ⟨_, h⟩) | h
    · exact canon_top h _
    · exact canon_01 ht (by rcases h with h | h <;> simp [h]) _
    · exact fact _ h
  | ext u a _ =>
    intro ho h
    simp only [canonT, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact canon_top h _
    · exact into_sound ho.1 ht h (canon_canon u (good_top ho.1) _)
    · exact fact _ h
  | bin o a b iha ihb =>
    intro ho h
    simp only [canonT, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact canon_top h _
    · exact fact _ h
    · cases o <;> simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at h
      · exact canon_bitwise ht (· && ·) rfl (fun i _ => by simp [Tm.eval, Bin.run]) (iha ho.1 h.1) (ihb ho.2 h.2)
      · exact canon_bitwise ht (· || ·) rfl (fun i _ => by simp [Tm.eval, Bin.run]) (iha ho.1 h.1) (ihb ho.2 h.2)
      · exact canon_bitwise ht (· ^^ ·) rfl (fun i _ => by simp [Tm.eval, Bin.run]) (iha ho.1 h.1) (ihb ho.2 h.2)
      · refine canon_le ht h.1 (iha ho.1 h.2) ?_
        simp only [Tm.eval, Bin.run, BitVec.toNat_udiv]; exact Nat.div_le_self _ _
      · refine canon_le ht h.1 (iha ho.1 h.2) ?_
        simp only [Tm.eval, Bin.run, Sh.run, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      · exact canon_sar ht (iha ho.1 h) _

/-! ### Making terms -/

theorem Is.canon (hF : FactsOk ρ n F) {t : IntTy} (ht : t.good) {a : Tm} {w : W} (ha : Is ρ n a w) (h : canonT F t a = true) : t.canon w = w := by
  rw [← ha.2]; exact canonT_sound hF ht ha.1 h

theorem Is.lit (w : W) : Is ρ n (.lit w) w := ⟨trivial, rfl⟩
theorem Is.bin (o : Bin) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (.bin o a b) (o.run x y) :=
  ⟨⟨ha.1, hb.1⟩, by simp [Tm.eval, ha.2, hb.2]⟩
theorem Is.ext {t : IntTy} (ht : t.good) {a : Tm} {x : W} (ha : Is ρ n a x) : Is ρ n (.ext t a) (t.canon x) := ⟨⟨ht, ha.1⟩, by simp [Tm.eval, ha.2]⟩
theorem Is.to {a : Tm} {x y : W} (ha : Is ρ n a x) (h : x = y) : Is ρ n a y := h ▸ ha

/-- Of a term made of two parts. -/
theorem Is.parts {o : Bin} {a b : Tm} {w : W} (h : Is ρ n (.bin o a b) w) : Is ρ n a (a.eval ρ) ∧ Is ρ n b (b.eval ρ) ∧ w = o.run (a.eval ρ) (b.eval ρ) :=
  ⟨⟨h.1.1, rfl⟩, ⟨h.1.2, rfl⟩, h.2.symm⟩

theorem canon_of_canon {t u : IntTy} (ht : t.good) (hu : u.good) (h : t.top ≤ u.top) (w : W) : t.canon (u.canon w) = t.canon w := by
  show BitVec.ofInt 64 (t.val (BitVec.ofInt 64 (u.val w))) = BitVec.ofInt 64 (t.val w)
  rw [val_ofInt t (good_top ht)]
  apply congrArg
  apply wrap_congr
  have := wrap_mod u w.toNat
  have d : ((2 : Int) ^ t.bits) ∣ 2 ^ u.bits := by
    refine ⟨2 ^ (u.bits - t.bits), ?_⟩
    rw [← Int.pow_add]; congr 1; simp only [IntTy.bits]; omega
  calc u.val w % 2 ^ t.bits = u.val w % 2 ^ u.bits % 2 ^ t.bits := (Int.emod_emod_of_dvd _ d).symm
    _ = w.toNat % 2 ^ u.bits % 2 ^ t.bits := by rw [show u.val w % 2 ^ u.bits = _ from this]
    _ = _ := Int.emod_emod_of_dvd _ d

theorem canon_ins8 (a b : W) : tu8.canon ((a &&& ~~~255#64) ||| b) = tu8.canon b := by
  rw [canon_unsigned (t := tu8) (by simp [IntTy.good, tu8]) rfl, canon_unsigned (t := tu8) (by simp [IntTy.good, tu8]) rfl]
  show ((a &&& ~~~255#64) ||| b) &&& 255#64 = b &&& 255#64
  rw [BitVec.and_comm, BitVec.and_or_distrib_left, ← BitVec.and_assoc, BitVec.and_comm (255#64) a, BitVec.and_assoc]
  simp [BitVec.and_comm]

theorem mkExt_is (hF : FactsOk ρ n F) {t : IntTy} (ht : t.good) {a : Tm} {w : W} (ha : Is ρ n a w) : Is ρ n (mkExt F t a) (t.canon w) := by
  unfold mkExt
  split
  · rename_i h; rw [ha.canon hF ht h]; exact ha
  · split
    · rw [← ha.2]; exact Is.lit _
    · rename_i u x _
      have hx : Is ρ n x (x.eval ρ) := ⟨ha.1.2, rfl⟩
      split
      · rename_i h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact (hx.ext ht).to (by rw [← ha.2]; exact (canon_of_canon ht ha.1.1 h.2 _).symm)
      · exact ha.ext ht
    · rename_i y x _
      have ⟨_, hx, e⟩ := ha.parts
      split
      · rename_i h; subst h
        have e2 : tu8.canon w = tu8.canon (x.eval ρ) := by rw [e]; exact canon_ins8 _ _
        split
        · rename_i h; rw [e2, hx.canon hF ht h]; exact hx
        · rw [e2]; exact hx.ext ht
      · exact ha.ext ht
    · exact ha.ext ht

theorem swap_is {o : Bin} (hc : ∀ x y : W, o.run x y = o.run y x) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) :
    Is ρ n (if swapped a b then .bin o b a else .bin o a b) (o.run x y) := by
  split
  · rw [hc]; exact hb.bin o ha
  · exact ha.bin o hb

theorem sumT_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (sumT a b) (x + y) := swap_is (o := .add) BitVec.add_comm ha hb

theorem mkAdd_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkAdd a b) (x + y) := by
  unfold mkAdd
  split
  · rw [← ha.2, ← hb.2]; exact Is.lit _
  · rename_i z c d
    have ⟨hz, _, e⟩ := ha.parts
    have hd : y = d := hb.2.symm
    subst hd e
    show Is ρ n _ (z.eval ρ + c + y)
    rw [BitVec.add_assoc]
    split
    · rename_i h; rw [h]; simpa using hz
    · exact hz.bin .add (.lit _)
  · rename_i d _ _
    have hd : y = d := hb.2.symm
    subst hd
    split
    · rename_i h; subst h; simpa using ha
    · exact ha.bin .add hb
  · rename_i d z c
    have ⟨hz, _, e⟩ := hb.parts
    have hd : x = d := ha.2.symm
    subst hd e
    show Is ρ n _ (x + (z.eval ρ + c))
    rw [← BitVec.add_assoc, BitVec.add_comm x, BitVec.add_assoc, BitVec.add_comm x c]
    split
    · rename_i h; rw [h]; simpa using hz
    · exact hz.bin .add (.lit _)
  · rename_i d _ _
    have hd : x = d := ha.2.symm
    subst hd
    rw [BitVec.add_comm]
    split
    · rename_i h; subst h; simpa using hb
    · exact hb.bin .add ha
  · rename_i u c v d
    have ⟨hu, _, e⟩ := ha.parts
    have ⟨hv, _, e'⟩ := hb.parts
    subst e e'
    show Is ρ n _ (u.eval ρ + c + (v.eval ρ + d))
    have r : u.eval ρ + c + (v.eval ρ + d) = (u.eval ρ + v.eval ρ) + (c + d) := by ac_rfl
    rw [r]
    split
    · rename_i h; rw [h]; simpa using sumT_is hu hv
    · exact (sumT_is hu hv).bin .add (.lit _)
  · rename_i u c _ _
    have ⟨hu, _, e⟩ := ha.parts
    subst e
    show Is ρ n _ (u.eval ρ + c + y)
    rw [show u.eval ρ + c + y = (u.eval ρ + y) + c by ac_rfl]
    exact (sumT_is hu hb).bin .add (.lit _)
  · rename_i v d _ _
    have ⟨hv, _, e⟩ := hb.parts
    subst e
    show Is ρ n _ (x + (v.eval ρ + d))
    rw [← BitVec.add_assoc]
    exact (sumT_is ha hv).bin .add (.lit _)
  · exact sumT_is ha hb

theorem shl_canon {t : IntTy} (ht : t.good) (w : W) (k : Nat) (h : 64 ≤ k + t.bits) : (t.canon w) <<< k = w <<< k := by
  apply BitVec.eq_of_toNat_eq
  have hb : t.bits ≤ 64 := by have := good_top ht; simp [IntTy.bits]; omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have e : (t.canon w).toNat % 2 ^ t.bits = w.toNat % 2 ^ t.bits := by
    have h1 := wrap_mod t w.toNat
    have h2 : ((t.canon w).toNat : Int) = t.val w % 2 ^ 64 := by
      show ((BitVec.ofInt 64 (t.val w)).toNat : Int) = _
      rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl
    have h3 : ((t.canon w).toNat : Int) % 2 ^ t.bits = (w.toNat : Int) % 2 ^ t.bits := by
      rw [h2, Int.emod_emod_of_dvd _ (pow_dvd (good_top ht))]; exact h1
    exact_mod_cast h3
  have d : (2 : Nat) ^ 64 ∣ 2 ^ t.bits * 2 ^ k := by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
  have g : ∀ a b : Nat, a % 2 ^ t.bits = b % 2 ^ t.bits → a * 2 ^ k % 2 ^ 64 = b * 2 ^ k % 2 ^ 64 := by
    intro a b hab
    have : a * 2 ^ k % (2 ^ t.bits * 2 ^ k) = b * 2 ^ k % (2 ^ t.bits * 2 ^ k) := by rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hab]
    rw [← Nat.mod_mod_of_dvd (a * 2 ^ k) d, this, Nat.mod_mod_of_dvd _ d]
  exact g _ _ e

theorem mkShl_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkShl a b) (Bin.run .shl x y) := by
  unfold mkShl
  split
  · exact ⟨trivial, by rw [← ha.2, ← hb.2]; rfl⟩
  · rename_i t z c
    split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hz : Is ρ n z (z.eval ρ) := ⟨ha.1.2, rfl⟩
      refine (hz.bin .shl (.lit c)).to ?_
      rw [← ha.2, ← hb.2]
      simp only [Bin.run, Sh.run, Tm.eval, Nat.mod_eq_of_lt h.2]
      exact (shl_canon ha.1.1 _ _ h.1).symm
    · exact ha.bin .shl hb
  · exact ha.bin .shl hb

theorem mkTimes_is {a : Tm} {x d : W} (ha : Is ρ n a x) : Is ρ n (mkTimes a d) (x * d) := by
  unfold mkTimes
  split
  · rename_i h; subst h; simpa using ha
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    refine (mkShl_is ha (Is.lit _)).to ?_
    generalize d.toNat.log2 = k at h1 h2
    subst h1
    simp only [Bin.run, Sh.run, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h2, BitVec.shiftLeft_eq_mul_twoPow, BitVec.twoPow]
  · exact ha.bin .mul (.lit _)

theorem mkMul_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkMul a b) (x * y) := by
  unfold mkMul
  split
  · rw [← ha.2, ← hb.2]; exact Is.lit _
  · rename_i d _
    have hd : y = d := hb.2.symm
    subst hd
    exact mkTimes_is ha
  · rename_i d _
    have hd : x = d := ha.2.symm
    subst hd
    rw [BitVec.mul_comm]
    exact mkTimes_is hb
  · exact swap_is (o := .mul) BitVec.mul_comm ha hb

theorem mask_is (hF : FactsOk ρ n F) {a : Tm} {x : W} (ha : Is ρ n a x) (d : W) (o : Tm) (ho : Is ρ n o (x &&& d)) :
    Is ρ n (if d = 0xff then mkExt F ⟨7, false⟩ a else if d = 0xffff then mkExt F ⟨15, false⟩ a
      else if d = 0xffffffff then mkExt F ⟨31, false⟩ a else o) (x &&& d) := by
  have g := fun (t : IntTy) (ht : t.good) (hs : t.signed = false) (e : d = BitVec.ofNat 64 (2 ^ t.bits - 1)) =>
    (mkExt_is hF ht ha).to (y := x &&& d) (by rw [canon_unsigned ht hs, e])
  split
  · rename_i h; exact g ⟨7, false⟩ (by simp [IntTy.good]) rfl (by rw [h]; rfl)
  · split
    · rename_i h; exact g ⟨15, false⟩ (by simp [IntTy.good]) rfl (by rw [h]; rfl)
    · split
      · rename_i h; exact g ⟨31, false⟩ (by simp [IntTy.good]) rfl (by rw [h]; rfl)
      · exact ho

theorem mkAnd_is (hF : FactsOk ρ n F) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkAnd F a b) (x &&& y) := by
  unfold mkAnd
  split
  · rename_i h; subst h; rw [← hb.2, ← ha.2, BitVec.and_self]; exact ⟨ha.1, rfl⟩
  · split
    · rw [← ha.2, ← hb.2]; exact Is.lit _
    · rename_i d _ _
      have hd : y = d := hb.2.symm
      subst hd
      exact mask_is hF ha _ _ (ha.bin .and hb)
    · rename_i d _ _
      have hd : x = d := ha.2.symm
      subst hd
      rw [BitVec.and_comm]
      exact mask_is hF hb _ _ (hb.bin .and ha)
    · exact swap_is (o := .and) BitVec.and_comm ha hb

theorem low_spec {c : W} {s : Bool} {t : IntTy} (h : low c s = some t) : t.good ∧ t.signed = s ∧ c.toNat = 63 - t.top ∧ 7 ≤ t.top ∧ t.top ≤ 31 := by
  unfold low at h
  split at h
  · rename_i e; cases h; subst e; simp [IntTy.good]
  · split at h
    · rename_i e; cases h; subst e; simp [IntTy.good]
    · split at h
      · rename_i e; cases h; subst e; simp [IntTy.good]
      · exact absurd h (by simp)

theorem shl_shr (x : W) (k : Nat) (hk : k ≤ 63) : (x <<< k) >>> k = x &&& BitVec.ofNat 64 (2 ^ (64 - k) - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h1 : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.two_pow_pos (64 - k)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ (64 - k) - 1) (by omega),
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

theorem shr_shl_shr (x : W) (k : Nat) (hk : k ≤ 63) : ((x >>> k) <<< k) >>> k = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.div_mul_le_self x.toNat (2 ^ k)
  have hx := x.isLt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

theorem mkShr_is (hF : FactsOk ρ n F) {o : Bin} {s : Bool} (ho : (o = .shr ∧ s = false) ∨ (o = .sar ∧ s = true)) {a b : Tm} {x y : W}
    (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkShr F o s a b) (o.run x y) := by
  unfold mkShr
  split
  · rename_i z e c d
    split
    · rename_i h
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      have hz : Is ρ n z (z.eval ρ) := ⟨ha.1.1.1, rfl⟩
      refine (hz.bin .shr (.lit e)).to ?_
      rw [← ha.2, ← hb.2]
      simp only [Bin.run, Sh.run, Tm.eval]
      exact (shr_shl_shr _ _ (by omega)).symm
    · split
      · rename_i hcd; subst hcd
        split
        · rename_i t ht
          have ⟨g, hs, hc, h1, h2⟩ := low_spec ht
          have ⟨hz, _, e⟩ := ha.parts
          have hd : y = c := hb.2.symm
          subst hd e
          refine (mkExt_is hF g hz).to ?_
          have e3 : (63 - t.top) % 64 = 63 - t.top := by omega
          rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [canon_unsigned g hs]
            simp only [Bin.run, Sh.run, Tm.eval, hc, e3]
            rw [shl_shr _ _ (by omega)]
            congr 4; simp only [IntTy.bits]; omega
          · rw [canon_signed g hs]
            simp only [Bin.run, Sh.run, Tm.eval, hc, e3]
        · exact ha.bin o hb
      · exact ha.bin o hb
  · rename_i z c d _
    split
    · rename_i hcd; subst hcd
      split
      · rename_i t ht
        have ⟨g, hs, hc, h1, h2⟩ := low_spec ht
        have ⟨hz, _, e⟩ := ha.parts
        have hd : y = c := hb.2.symm
        subst hd e
        refine (mkExt_is hF g hz).to ?_
        have e3 : (63 - t.top) % 64 = 63 - t.top := by omega
        rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [canon_unsigned g hs]
          simp only [Bin.run, Sh.run, Tm.eval, hc, e3]
          rw [shl_shr _ _ (by omega)]
          congr 4; simp only [IntTy.bits]; omega
        · rw [canon_signed g hs]
          simp only [Bin.run, Sh.run, Tm.eval, hc, e3]
      · exact ha.bin o hb
    · exact ha.bin o hb
  · exact ⟨trivial, by rw [← ha.2, ← hb.2]; rfl⟩
  · exact ha.bin o hb

theorem mulhu_comm (x y : W) : Code.mulhu x y = Code.mulhu y x := by simp [Code.mulhu, Nat.mul_comm]
theorem mulhs_comm (x y : W) : Code.mulhs x y = Code.mulhs y x := by simp [Code.mulhs, Int.mul_comm]

theorem Cc.neg_holds (c : Cc) (f : Flags) : c.neg.holds f = !c.holds f := by cases c <;> simp [Cc.neg, Cc.holds] <;> cases f.sf <;> cases f.of <;> simp

def bit (b : Bool) : W := if b then 1 else 0

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl
theorem bit_eq (b : Bool) : (bit b == 0) = !b := by cases b <;> rfl

theorem nzT_sound {F : List Fact} {n : Nat} (hF : FactsOk ρ n F) {a : Tm} {w : W} (ha : Is ρ n a w) (h : nzT F a = true) : w ≠ 0 := by
  unfold nzT at h
  split at h
  · rw [← ha.2]; simpa [Tm.eval] using h
  · rw [← ha.2]
    obtain ⟨f, hf, e⟩ := List.any_eq_true.1 h
    rw [Bool.or_eq_true, beq_iff_eq] at e
    rcases e with e | e
    · subst e; exact (hF _ hf).2
    · split at e
      · rw [beq_iff_eq] at e; subst e; exact (hF _ hf).2.2.1
      · exact absurd e (by simp)

theorem mkMinus_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkMinus a b) (x - y) := by
  unfold mkMinus
  split
  · rename_i d
    have hd : y = d := hb.2.symm
    subst hd
    exact (mkAdd_is ha (.lit _)).to (by simp [BitVec.sub_eq_add_neg])
  · exact ha.bin .sub hb

theorem mkXor_is {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkXor a b) (x ^^^ y) := by
  unfold mkXor
  split
  · rename_i c k u v w
    split
    · rename_i hw
      subst hw
      have e : y = 1 := hb.2.symm
      subst e
      refine ⟨ha.1, ?_⟩
      have := ha.2
      simp only [Tm.eval] at this ⊢
      rw [← this, Cc.neg_holds]
      cases c.holds (k.flags (u.eval ρ) (v.eval ρ)) <;> rfl
    · exact ha.bin .xor hb
  · exact swap_is (o := .xor) BitVec.xor_comm ha hb

theorem mkBin_is (hF : FactsOk ρ n F) (o : Bin) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkBin F o a b) (o.run x y) := by
  unfold mkBin
  split
  · exact mkAdd_is ha hb
  · exact mkMinus_is ha hb
  · exact mkMul_is ha hb
  · exact mkAnd_is hF ha hb
  · exact mkShl_is ha hb
  · exact mkShr_is hF (.inl ⟨rfl, rfl⟩) ha hb
  · exact mkShr_is hF (.inr ⟨rfl, rfl⟩) ha hb
  · exact swap_is (o := .or) BitVec.or_comm ha hb
  · exact mkXor_is ha hb
  · split
    · rename_i h
      have h := nzT_sound hF hb h
      exact (ha.bin .udiv hb).to (by simp only [Bin.run, h, ite_false])
    · exact ha.bin _ hb
  · split
    · rename_i h
      have h := nzT_sound hF hb h
      exact (ha.bin .sdiv hb).to (by simp only [Bin.run, h, ite_false])
    · exact ha.bin _ hb
  · exact swap_is (o := .mulhu) mulhu_comm ha hb
  · exact swap_is (o := .mulhs) mulhs_comm ha hb
  · exact ha.bin _ hb

theorem add_flags_comm (x y : W) : Flags.add x y = Flags.add y x := by
  simp [Flags.add, BitVec.add_comm, Nat.add_comm, Int.add_comm]

theorem mkLogic0_is (c : Cc) {a : Tm} {x : W} (ha : Is ρ n a x) : Is ρ n (mkLogic0 c a) (bit (c.holds (.logic x))) := by
  unfold mkLogic0
  split
  · rename_i c' k' u v
    refine ⟨ha.1, ?_⟩
    have := ha.2
    simp only [Tm.eval] at this ⊢
    rw [this, ← this]
    show bit _ = bit (!((bit _) == 0))
    rw [bit_eq]; simp
  · rename_i c' k' u v
    refine ⟨ha.1, ?_⟩
    have := ha.2
    simp only [Tm.eval] at this ⊢
    rw [← this, Cc.neg_holds]
    show bit _ = bit ((bit _) == 0)
    rw [bit_eq]
  · rename_i u v
    refine ⟨ha.1, ?_⟩
    rw [← ha.2]; rfl
  · rename_i u v
    refine ⟨ha.1, ?_⟩
    rw [← ha.2]; rfl
  · rename_i u d
    refine ⟨⟨ha.1.1, trivial⟩, ?_⟩
    have := ha.2
    simp only [Tm.eval, Bin.run] at this ⊢
    rw [← this]
    simp [Cc.holds, Fk.flags, Flags.sub, Flags.logic, bit, BitVec.sub_eq_add_neg]
  · rename_i u d
    refine ⟨⟨ha.1.1, trivial⟩, ?_⟩
    have := ha.2
    simp only [Tm.eval, Bin.run] at this ⊢
    rw [← this]
    simp [Cc.holds, Fk.flags, Flags.sub, Flags.logic, bit, BitVec.sub_eq_add_neg]
  · exact ⟨⟨ha.1, trivial⟩, by simp [Tm.eval, ha.2, bit, Fk.flags]⟩

theorem mkLogic_is (c : Cc) {a : Tm} {x : W} (ha : Is ρ n a x) : Is ρ n (mkLogic c a) (bit (c.holds (.logic x))) := by
  unfold mkLogic
  split
  · rename_i u v
    split
    · rename_i h
      obtain ⟨h, hc⟩ := h
      subst h
      have hv : Is ρ n v (v.eval ρ) := ⟨ha.1.2, rfl⟩
      have e : x = 0 - v.eval ρ := ha.2.symm
      have z : (x == (0 : W)) = (v.eval ρ == 0) := by
        rw [e, Bool.eq_iff_iff]; simp only [beq_iff_eq]
        constructor <;> intro h
        · have := congrArg (· + v.eval ρ) h; simpa using this.symm
        · rw [h]; rfl
      have : c.holds (.logic x) = c.holds (.logic (v.eval ρ)) := by
        rcases hc with g | g <;> subst g <;> simp only [Cc.holds, Flags.logic, z]
      rw [this]; exact mkLogic0_is c hv
    · exact mkLogic0_is c ha
  · exact mkLogic0_is c ha

theorem sub_zero_holds (c : Cc) (x : W) : (match c with | .be => Cc.e | .a => .ne | c => c).holds (.logic x) = c.holds (.sub x 0) := by
  cases c <;> simp [Cc.holds, Flags.logic, Flags.sub]

theorem cc_is (c : Cc) (k : Fk) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (.cc c k a b) (bit (c.holds (k.flags x y))) :=
  ⟨⟨ha.1, hb.1⟩, by simp [Tm.eval, ha.2, hb.2, bit]⟩

theorem mkSum_is (c : Cc) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkSum c a b) (bit (c.holds (.add x y))) := by
  unfold mkSum
  split
  · rw [add_flags_comm x y]; exact cc_is c .add hb ha
  · exact cc_is c .add ha hb

theorem less_holds (x y : W) : Cc.l.holds (.sub x y) = decide (x.toInt < y.toInt) := by
  have h1 := x.toInt_lt; have h2 := x.le_toInt; have h3 := y.toInt_lt; have h4 := y.le_toInt
  simp only [Cc.holds, Flags.sub]
  rw [BitVec.msb_eq_toInt, BitVec.toInt_sub, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, decide_eq_decide, decide_eq_true_eq, Int.bmod]
  omega

theorem split_is {a : Tm} {x : W} (ha : Is ρ n a x) : ∃ z, Is ρ n a.split.1 z ∧ x = z + a.split.2 := by
  unfold Tm.split
  split
  · have ⟨hz, _, e⟩ := ha.parts
    exact ⟨_, hz, e⟩
  · rename_i c
    exact ⟨0, Is.lit _, by rw [← ha.2]; simp [Tm.eval]⟩
  · exact ⟨x, ha, by simp⟩

theorem sumOf_is {a b q : Tm} {x y : W} (h : sumOf a b = some q) (ha : Is ρ n a x) (hb : Is ρ n b y) : ∃ z, Is ρ n q z ∧ x = y + z := by
  unfold sumOf at h
  have ⟨u, hu, eu⟩ := split_is ha
  have ⟨v, hv, ev⟩ := split_is hb
  generalize a.split = s at h hu eu
  generalize b.split = t at h hv ev
  obtain ⟨p, c⟩ := s
  obtain ⟨r, d⟩ := t
  simp only at h hu eu hv ev
  subst eu ev
  split at h
  · rename_i g; subst g; cases h
    have e : u = v := hu.2.symm.trans hv.2
    subst e
    exact ⟨_, Is.lit _, by rw [show u + d + (c - d) = u + (c - d + d) by ac_rfl, BitVec.sub_add_cancel]⟩
  split at h
  · split at h
    · rename_i g; subst g; cases h
      have e : v = 0 := hv.2.symm
      subst e
      exact ⟨_, mkAdd_is hu (Is.lit _), by rw [show (0 : W) + d + (u + (c - d)) = 0 + (u + (c - d + d)) by ac_rfl, BitVec.sub_add_cancel]; simp⟩
    split at h
    · rename_i a1 a2 _
      have ⟨h1, h2, e⟩ := hu.parts
      generalize a1.eval ρ = w1 at h1 e
      generalize a2.eval ρ = w2 at h2 e
      have e : u = w1 + w2 := e
      subst e
      split at h
      · rename_i g; subst g; cases h
        have e : v = w1 := hv.2.symm.trans h1.2
        subst e
        refine ⟨_, mkAdd_is h2 (Is.lit _), ?_⟩
        rw [show v + d + (w2 + (c - d)) = v + w2 + (c - d + d) by ac_rfl, BitVec.sub_add_cancel]
      split at h
      · rename_i g; subst g; cases h
        have e : v = w2 := hv.2.symm.trans h2.2
        subst e
        refine ⟨_, mkAdd_is h1 (Is.lit _), ?_⟩
        rw [show v + d + (w1 + (c - d)) = w1 + v + (c - d + d) by ac_rfl, BitVec.sub_add_cancel]
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem carry_holds (c : Cc) (hc : c = .b ∨ c = .ae) (y z : W) : c.holds (.sub (y + z) y) = c.holds (.add y z) := by
  have : decide ((y + z).toNat < y.toNat) = decide (2 ^ 64 ≤ y.toNat + z.toNat) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, BitVec.toNat_add]; omega
  rcases hc with h | h <;> subst h <;> simp only [Cc.holds, Flags.sub, Flags.add, this]

theorem above_holds (y : W) : Cc.g.holds (.logic y) = decide ((0 : W).toInt < y.toInt) := by
  simp only [Cc.holds, Flags.logic, BitVec.msb_eq_toInt]
  rw [Bool.eq_iff_iff]
  have : (y == 0) = decide (y.toInt = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; subst h; rfl
    · intro h; exact BitVec.eq_of_toInt_eq h
  rw [this]; simp; omega

/-- The two conditions of a machine without flags are the same just where the sum, or the difference, is not too large. -/
theorem over_is {a b p q : Tm} {k : Fk} {x y : W} (h : over a b = some (k, p, q)) (ha : Is ρ n a x) (hb : Is ρ n b y) :
    ∃ u v, Is ρ n p u ∧ Is ρ n q v ∧ (k = .add ∨ k = .sub) ∧ (x == y) = !(k.flags u v).of := by
  have same : ∀ s t : Bool, (bit s == bit t) = (s == t) := by intro s t; cases s <;> cases t <;> rfl
  unfold over at h
  split at h
  · rename_i q' z u v
    have hq : Is ρ n q' (q'.eval ρ) := ⟨ha.1.1, rfl⟩
    have hu : Is ρ n u (u.eval ρ) := ⟨hb.1.1, rfl⟩
    have hv : Is ρ n v (v.eval ρ) := ⟨hb.1.2, rfl⟩
    have ex : x = bit (decide ((q'.eval ρ).toInt < 0)) := by
      rw [← ha.2]; show bit _ = _; congr 1
      simp only [Cc.holds, Fk.flags, Flags.logic, BitVec.msb_eq_toInt]; simp
    have ey : y = bit (decide ((u.eval ρ).toInt < (v.eval ρ).toInt)) := by
      rw [← hb.2]; show bit _ = _; congr 1; exact less_holds _ _
    have q1 := (q'.eval ρ).toInt_lt; have q2 := (q'.eval ρ).le_toInt
    have v1 := (v.eval ρ).toInt_lt; have v2 := (v.eval ρ).le_toInt
    split at h
    · rename_i g
      have e : u.eval ρ = v.eval ρ + q'.eval ρ := by rw [g]; exact (mkAdd_is hv hq).2
      cases h
      refine ⟨_, _, hv, hq, .inl rfl, ?_⟩
      rw [ex, ey, same, e]
      simp only [Fk.flags, Flags.add, BitVec.toInt_add, Int.bmod]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Decidable.not_not]
      omega
    · exact absurd h (by simp)
  · rename_i q' z u v
    have hq : Is ρ n q' (q'.eval ρ) := ⟨ha.1.1, rfl⟩
    have hv : Is ρ n v (v.eval ρ) := ⟨hb.1.2, rfl⟩
    have ex : x = bit (decide ((0 : W).toInt < (q'.eval ρ).toInt)) := by
      rw [← ha.2]; show bit _ = _; congr 1; exact above_holds _
    have ey : y = bit (decide ((u.eval ρ).toInt < (v.eval ρ).toInt)) := by
      rw [← hb.2]; show bit _ = _; congr 1; exact less_holds _ _
    have q1 := (q'.eval ρ).toInt_lt; have q2 := (q'.eval ρ).le_toInt
    have v1 := (v.eval ρ).toInt_lt; have v2 := (v.eval ρ).le_toInt
    split at h
    · rename_i g
      have e : u.eval ρ = v.eval ρ - q'.eval ρ := by rw [g]; exact (mkMinus_is hv hq).2
      cases h
      refine ⟨_, _, hv, hq, .inr rfl, ?_⟩
      rw [ex, ey, same, e]
      simp only [Fk.flags, Flags.sub, BitVec.toInt_sub, Int.bmod, show (0 : W).toInt = 0 from rfl]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Decidable.not_not]
      omega
    · exact absurd h (by simp)
  · rename_i q' z v z'
    have hq : Is ρ n q' (q'.eval ρ) := ⟨ha.1.1, rfl⟩
    have ex : x = bit (decide ((0 : W).toInt < (q'.eval ρ).toInt)) := by
      rw [← ha.2]; show bit _ = _; congr 1; exact above_holds _
    have ey : y = bit (decide ((v.eval ρ).toInt < 0)) := by
      rw [← hb.2]; show bit _ = _; congr 1
      simp only [Cc.holds, Fk.flags, Flags.logic, BitVec.msb_eq_toInt]; simp
    have q1 := (q'.eval ρ).toInt_lt; have q2 := (q'.eval ρ).le_toInt
    split at h
    · rename_i g
      have e : v.eval ρ = 0 - q'.eval ρ := by rw [g]; exact (mkMinus_is (Is.lit 0) hq).2
      cases h
      refine ⟨_, _, Is.lit 0, hq, .inr rfl, ?_⟩
      rw [ex, ey, same, e]
      simp only [Fk.flags, Flags.sub, BitVec.toInt_sub, Int.bmod, show (0 : W).toInt = 0 from rfl]
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Decidable.not_not]
      omega
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem zero_holds {c d : Cc} (h : c.zero = some d) (y : W) : d.holds (.logic y) = c.holds (.sub 0 y) := by
  have l := less_holds 0 y
  have z : (0 - y == (0 : W)) = (y == 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    constructor <;> intro h
    · have := congrArg (· + y) h; simpa using this.symm
    · subst h; rfl
  have g := above_holds y
  cases c <;> simp only [Cc.zero, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · simp only [Cc.holds, Flags.logic, Flags.sub]
    rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq]
    rw [← BitVec.toNat_inj]; simp; omega
  · simp only [Cc.holds, Flags.logic, Flags.sub]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [← BitVec.toNat_inj]; simp
  · simp only [Cc.holds, Flags.logic, Flags.sub, z]
  · simp only [Cc.holds, Flags.logic, Flags.sub, z]
  · rw [g, l]
  · have h1 := Cc.neg_holds .g (.logic y)
    have h2 := Cc.neg_holds .l (.sub 0 y)
    simp only [Cc.neg] at h1 h2
    rw [h1, h2, g, l]

theorem turn_holds {c d : Cc} (h : c.turn = some d) (x y : W) : d.holds (.sub y x) = c.holds (.sub x y) := by
  have z : (x - y == (0 : W)) = decide (x = y) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    constructor <;> intro h
    · have := congrArg (· + y) h; rwa [BitVec.sub_add_cancel, show (0 : W) + y = y from BitVec.zero_add y] at this
    · subst h; simp
  have a : Cc.a.holds (.sub x y) = decide (y.toNat < x.toNat) := by
    simp only [Cc.holds, Flags.sub, z]
    have : x = y ↔ x.toNat = y.toNat := BitVec.toNat_inj.symm
    rw [Bool.eq_iff_iff]; simp [this]; omega
  have g : Cc.g.holds (.sub x y) = decide (y.toInt < x.toInt) := by
    have l := less_holds x y
    have : Cc.g.holds (.sub x y) = !((x - y == 0) || Cc.l.holds (.sub x y)) := rfl
    rw [this, z, l]
    have : x = y ↔ x.toInt = y.toInt := BitVec.toInt_inj.symm
    rw [Bool.eq_iff_iff]; simp [this]; omega
  cases c <;> simp only [Cc.turn, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · have h1 := Cc.neg_holds .a (.sub x y)
    simp only [Cc.neg] at h1
    rw [h1, a]; rfl
  · rw [a]; rfl
  · have h1 := Cc.neg_holds .g (.sub x y)
    have h2 := Cc.neg_holds .l (.sub y x)
    simp only [Cc.neg] at h1 h2
    rw [h1, h2, g, less_holds]
  · rw [g, less_holds]

theorem same_holds (x y : W) : (x - y == (0 : W)) = (x == y) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
  constructor <;> intro h
  · have := congrArg (· + y) h; rwa [BitVec.sub_add_cancel, show (0 : W) + y = y from BitVec.zero_add y] at this
  · subst h; simp

/-- A number taken from both sides leaves them as they were: the same, or not. -/
theorem mkEq_is {c : Cc} (hc : c = .e ∨ c = .ne) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkEq c a b) (bit (c.holds (.sub x y))) := by
  unfold mkEq
  split
  · rename_i d
    have hd : y = d := hb.2.symm
    subst hd
    have ⟨u, hu, eu⟩ := split_is ha
    generalize a.split = s at hu eu ⊢
    obtain ⟨p, z⟩ := s
    simp only at hu eu ⊢
    subst eu
    have e : ∀ v : W, (u + z - v == (0 : W)) = (u - (v - z) == 0) := by
      intro v; congr 1
      have h1 := u.isLt; have h2 := z.isLt; have h3 := v.isLt
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]; omega
    split
    · rename_i h
      have k : (u + z - y == (0 : W)) = (u == 0) := by rw [e y, h]; congr 1; exact BitVec.sub_zero u
      have : c.holds (.logic u) = c.holds (.sub (u + z) y) := by
        rcases hc with g | g <;> subst g <;> simp only [Cc.holds, Flags.logic, Flags.sub, k]
      rw [← this]; exact mkLogic_is c hu
    · have : c.holds (.sub u (y - z)) = c.holds (.sub (u + z) y) := by
        rcases hc with g | g <;> subst g <;> simp only [Cc.holds, Flags.sub, e y]
      rw [← this]; exact cc_is c .sub hu (Is.lit _)
  · rename_i c' k p q
    split
    · rename_i g; subst g
      have e1 : x = 1 := ha.2.symm
      subst e1
      have hp : Is ρ n p (p.eval ρ) := ⟨hb.1.1, rfl⟩
      have hq : Is ρ n q (q.eval ρ) := ⟨hb.1.2, rfl⟩
      have ey : y = bit (c'.holds (k.flags (p.eval ρ) (q.eval ρ))) := hb.2.symm
      subst ey
      have key : ∀ s : Bool, ((1 : W) == bit s) = s := by intro s; cases s <;> rfl
      rcases hc with g | g <;> subst g
      · rw [show Cc.e.holds (.sub 1 (bit (c'.holds (k.flags (p.eval ρ) (q.eval ρ))))) = _ from same_holds _ _, key]
        exact cc_is c' k hp hq
      · rw [show Cc.ne.holds (.sub 1 (bit (c'.holds (k.flags (p.eval ρ) (q.eval ρ))))) = _ from congrArg (fun x => !x) (same_holds _ _), key, ← Cc.neg_holds]
        exact cc_is c'.neg k hp hq
    · exact cc_is c .sub ha hb
  · exact cc_is c .sub ha hb

/-- 1 can be taken from all but the least. -/
theorem least_holds (x : W) : Cc.no.holds (.sub x 1) = Cc.ne.holds (.sub x 0x8000000000000000) ∧ Cc.o.holds (.sub x 1) = Cc.e.holds (.sub x 0x8000000000000000) := by
  have h1 := x.toInt_lt; have h2 := x.le_toInt
  have key : decide ((x - 1).toInt ≠ x.toInt - (1 : W).toInt) = (x - 0x8000000000000000 == (0 : W)) := by
    rw [same_holds, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_sub, show (1 : W).toInt = 1 from rfl,
      show (0x8000000000000000 : W).toInt = -(2 ^ 63) from rfl]
    simp only [Int.bmod]; omega
  constructor <;> simp only [Cc.holds, Flags.sub, key]

theorem stepOf_is {a b : Tm} {k x y : W} (h : stepOf a b = some k) (ha : Is ρ n a x) (hb : Is ρ n b y) :
    x = y + k ∧ k ≠ 0 ∧ k ≠ 0x8000000000000000 := by
  unfold stepOf at h
  have ⟨u, hu, eu⟩ := split_is ha
  have ⟨v, hv, ev⟩ := split_is hb
  generalize a.split = s at h hu eu
  generalize b.split = t at h hv ev
  obtain ⟨p, c⟩ := s
  obtain ⟨r, d⟩ := t
  simp only at h hu eu hv ev
  subst eu ev
  split at h
  · rename_i g
    obtain ⟨g, g1, g2⟩ := g
    subst g; cases h
    have e : u = v := hu.2.symm.trans hv.2
    subst e
    exact ⟨by rw [show u + d + (c - d) = u + (c - d + d) by ac_rfl, BitVec.sub_add_cancel], g1, g2⟩
  · exact absurd h (by simp)

/-- A number with something added to it is less than it just where the sum is too large, or, of something less than 0, where the difference is not. -/
theorem step_holds (y k : W) (h0 : k ≠ 0) (h1 : k ≠ 0x8000000000000000) :
    (0 < k.toInt → Cc.l.holds (.sub (y + k) y) = (Fk.add.flags y k).of) ∧
    (¬ 0 < k.toInt → Cc.l.holds (.sub (y + k) y) = !(Fk.sub.flags y (-k)).of) := by
  have y1 := y.toInt_lt; have y2 := y.le_toInt
  have k1 := k.toInt_lt; have k2 := k.le_toInt
  have k3 : k.toInt ≠ 0 := fun h => h0 (BitVec.eq_of_toInt_eq h)
  have k4 : k.toInt ≠ -(2 ^ 63) := fun h => h1 (BitVec.eq_of_toInt_eq h)
  have e : (-k).toInt = - k.toInt := by
    rw [BitVec.toInt_neg]; simp only [Int.bmod]; omega
  rw [less_holds]
  constructor <;> intro g <;> simp only [Fk.flags, Flags.add, Flags.sub, BitVec.toInt_add, BitVec.toInt_sub, e, Int.bmod] <;>
    rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Decidable.not_not] <;> omega

theorem mkStep_is {c : Cc} (hc : c = .l ∨ c = .ge) {b : Tm} {k y : W} (hb : Is ρ n b y) (h0 : k ≠ 0) (h1 : k ≠ 0x8000000000000000) :
    Is ρ n (mkStep c b k) (bit (c.holds (.sub (y + k) y))) := by
  have ⟨p, q⟩ := step_holds y k h0 h1
  have ge : Cc.ge.holds (.sub (y + k) y) = !Cc.l.holds (.sub (y + k) y) := Cc.neg_holds .l _
  have no : ∀ f : Flags, Cc.no.holds f = !f.of := fun _ => rfl
  have o : ∀ f : Flags, Cc.o.holds f = f.of := fun _ => rfl
  unfold mkStep
  split
  · rename_i g
    rcases hc with h | h <;> subst h
    · rw [p g, ← o]; exact mkSum_is .o hb (Is.lit _)
    · rw [ge, p g, ← no]; exact mkSum_is .no hb (Is.lit _)
  · rename_i g
    split
    · rename_i e
      subst e
      have m := least_holds y
      have q := q g
      rw [show (-(-1 : W)) = 1 from rfl] at q
      rcases hc with h | h <;> subst h
      · rw [q, ← no]; show Is ρ n _ (bit (Cc.no.holds (.sub y 1))); rw [m.1]; exact mkEq_is (.inr rfl) hb (Is.lit _)
      · rw [ge, q, Bool.not_not, ← o]; show Is ρ n _ (bit (Cc.o.holds (.sub y 1))); rw [m.2]; exact mkEq_is (.inl rfl) hb (Is.lit _)
    · rcases hc with h | h <;> subst h
      · rw [q g, ← no]; exact cc_is .no .sub hb (Is.lit _)
      · rw [ge, q g, Bool.not_not, ← o]; exact cc_is .o .sub hb (Is.lit _)

theorem mkLess_is (c : Cc) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkLess c a b) (bit (c.holds (.sub x y))) := by
  unfold mkLess
  split
  · rename_i d h
    split at h
    · rename_i g; subst g
      have e : x = 0 := ha.2.symm
      subst e
      rw [← zero_holds h]; exact mkLogic_is d hb
    · exact absurd h (by simp)
  split
  · rename_i hc
    split
    · rename_i q h
      obtain ⟨z, hz, e⟩ := sumOf_is h ha hb
      subst e
      rw [carry_holds c hc]; exact mkSum_is c hb hz
    · exact cc_is c .sub ha hb
  split
  · rename_i hc
    subst hc
    have key : Cc.e.holds (.sub x y) = (x == y) := same_holds x y
    split
    · rename_i p q h
      obtain ⟨u, v, hu, hv, _, e⟩ := over_is h ha hb
      rw [key, e]; exact mkSum_is .no hu hv
    · rename_i p q h
      obtain ⟨u, v, hu, hv, _, e⟩ := over_is h ha hb
      rw [key, e]; exact cc_is .no .sub hu hv
    · exact mkEq_is (.inl rfl) ha hb
  split
  · rename_i hc
    subst hc
    have key : Cc.ne.holds (.sub x y) = !(x == y) := congrArg _ (same_holds x y)
    split
    · rename_i p q h
      obtain ⟨u, v, hu, hv, _, e⟩ := over_is h ha hb
      rw [key, e, Bool.not_not]; exact mkSum_is .o hu hv
    · rename_i p q h
      obtain ⟨u, v, hu, hv, _, e⟩ := over_is h ha hb
      rw [key, e, Bool.not_not]; exact cc_is .o .sub hu hv
    · exact mkEq_is (.inr rfl) ha hb
  split
  · rename_i hc
    obtain ⟨g, e⟩ := hc; subst g e
    have e : y = 1 := hb.2.symm
    subst e
    rw [(least_holds x).1]; exact mkEq_is (.inr rfl) ha (Is.lit _)
  split
  · rename_i hc
    obtain ⟨g, e⟩ := hc; subst g e
    have e : y = 1 := hb.2.symm
    subst e
    rw [(least_holds x).2]; exact mkEq_is (.inl rfl) ha (Is.lit _)
  split
  · rename_i hc
    split
    · rename_i k h
      obtain ⟨e, h0, h1⟩ := stepOf_is h ha hb
      subst e
      exact mkStep_is hc hb h0 h1
    · exact cc_is c .sub ha hb
  · exact cc_is c .sub ha hb

theorem mkSub_is (c : Cc) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkSub c a b) (bit (c.holds (.sub x y))) := by
  unfold mkSub
  split
  · rename_i h
    subst h
    have e : y = 0 := hb.2.symm
    subst e
    rw [← sub_zero_holds]
    exact mkLogic_is _ ha
  · exact mkLess_is c ha hb

theorem mkCc_is (c : Cc) (k : Fk) {a b : Tm} {x y : W} (ha : Is ρ n a x) (hb : Is ρ n b y) : Is ρ n (mkCc F c k a b) (bit (c.holds (k.flags x y))) := by
  unfold mkCc
  split
  · rw [← ha.2, ← hb.2]; exact Is.lit _
  split
  · exact mkLogic_is c ha
  · split
    · rename_i hc
      have : c.holds (.logic (x + y)) = c.holds (.add x y) := by rcases hc with g | g <;> subst g <;> rfl
      show Is ρ n _ (bit (c.holds (.add x y)))
      rw [← this]; exact mkLogic_is c (mkAdd_is ha hb)
    · exact mkSum_is c ha hb
  · split
    · rename_i d h
      rw [show Fk.flags .sub x y = Flags.sub x y from rfl, ← turn_holds h]; exact mkSub_is d hb ha
    · exact mkSub_is c ha hb

/-- What a condition of AArch64 says of flags made by k, `Ca.on` says with those of x86-64. -/
theorem Ca.on_holds {c : Ca} {k : Fk} {d : Cc} (h : c.on k = some d) (x y : W) : d.holds (k.flags x y) = c.holds (k.flags x y) := by
  cases c <;> cases k <;> simp [Ca.on] at h <;> subst h <;> simp [Cc.holds, Ca.holds, Fk.flags, Flags.add, Flags.sub, Flags.logic]

theorem mkCa_is {c : Ca} {k : Fk} {a b t : Tm} {x y : W} (h : mkCa F c k a b = some t) (ha : Is ρ n a x) (hb : Is ρ n b y) :
    Is ρ n t (bit (c.holds (k.flags x y))) := by
  simp only [mkCa, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, rfl⟩ := h
  rw [← Ca.on_holds hd]
  exact mkCc_is d k ha hb

end Ki.Code
