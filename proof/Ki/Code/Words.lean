import Ki.Code.Sym
import Ki.Sound
/-! Words of 64 bits: what the terms of `Sym` rest on. -/
namespace Ki.Code
open Ki

theorem pow_mono {m n : Nat} (h : m ≤ n) : (2 : Int) ^ m ≤ 2 ^ n := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) h
  exact_mod_cast this

theorem wrap_s (k : Nat) (n : Int) :
    (IntTy.mk k true).wrap n = if 2 ^ k ≤ n % 2 ^ (k + 1) then n % 2 ^ (k + 1) - 2 ^ (k + 1) else n % 2 ^ (k + 1) := by
  by_cases h : (2 : Int) ^ k ≤ n % 2 ^ (k + 1) <;> simp [IntTy.wrap, IntTy.bits, h]

theorem two_pow_top (t : IntTy) : (2 : Int) ^ t.bits = 2 * 2 ^ t.top := by simp [IntTy.bits, Int.pow_succ]; omega

theorem word_toInt (n : Int) : (BitVec.ofInt 64 n).toInt = n.bmod (2 ^ 64) := BitVec.toInt_ofInt ..

theorem ofInt_congr {a b : Int} (h : a % 2 ^ 64 = b % 2 ^ 64) : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; congr 1

theorem ofInt_toNat (w : W) : BitVec.ofInt 64 w.toNat = w := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofInt]; have := w.isLt; omega

theorem ofInt_toInt (w : W) : BitVec.ofInt 64 w.toInt = w := BitVec.ofInt_toInt

/-- `wrap` depends on the low bits alone. -/
theorem wrap_congr (t : IntTy) {a b : Int} (h : a % 2 ^ t.bits = b % 2 ^ t.bits) : t.wrap a = t.wrap b := by
  simp only [IntTy.wrap, h]

theorem pow_dvd {t : IntTy} (h : t.top ≤ 63) : ((2 : Int) ^ t.bits) ∣ 2 ^ 64 := by
  refine ⟨2 ^ (64 - t.bits), ?_⟩
  rw [← Int.pow_add]; congr 1; simp only [IntTy.bits]; omega

/-- A number of less than 65 bits is there in the word. -/
theorem val_ofInt (t : IntTy) (h : t.top ≤ 63) (n : Int) : t.val (BitVec.ofInt 64 n) = t.wrap n := by
  apply wrap_congr
  simp only [BitVec.toNat_ofInt]
  have h0 : (0 : Int) ≤ n % 2 ^ 64 := Int.emod_nonneg _ (by decide)
  rw [show ((2 ^ 64 : Nat) : Int) = 2 ^ 64 from rfl, Int.toNat_of_nonneg h0]
  exact Int.emod_emod_of_dvd _ (pow_dvd h)

theorem wrap_mod (t : IntTy) (n : Int) : t.wrap n % 2 ^ t.bits = n % 2 ^ t.bits := by
  unfold IntTy.wrap; split <;> simp

theorem wrap_range (t : IntTy) (n : Int) : t.lo ≤ t.wrap n ∧ t.wrap n ≤ t.hi := wrap_has t n

theorem canon_canon (t : IntTy) (h : t.top ≤ 63) (w : W) : t.canon (t.canon w) = t.canon w := by
  show BitVec.ofInt 64 (t.val (BitVec.ofInt 64 (t.val w))) = _
  rw [val_ofInt t h]; exact congrArg _ (wrap_wrap t _)

theorem val_canon (t : IntTy) (h : t.top ≤ 63) (w : W) : t.val (t.canon w) = t.val w := by
  show t.val (BitVec.ofInt 64 (t.val w)) = _
  rw [val_ofInt t h]; exact wrap_wrap t _

/-- The word of a number of the type is as `canon` gives it. -/
theorem canon_ofInt (t : IntTy) (h : t.top ≤ 63) (n : Int) (hn : t.lo ≤ n ∧ n ≤ t.hi) : t.canon (BitVec.ofInt 64 n) = BitVec.ofInt 64 n := by
  show BitVec.ofInt 64 (t.val (BitVec.ofInt 64 n)) = _
  rw [val_ofInt t h, wrap_id t n hn]

theorem val_range (t : IntTy) (w : W) : t.lo ≤ t.val w ∧ t.val w ≤ t.hi := wrap_range t _

theorem lo_ge (t : IntTy) (h : t.top ≤ 63) : -(2 ^ 63 : Int) ≤ t.lo := by
  unfold IntTy.lo; split
  · have := pow_mono h; omega
  · decide

theorem hi_lt (t : IntTy) (h : t.top ≤ 63) : t.hi < 2 ^ 64 := by
  unfold IntTy.hi; split
  · have := pow_mono h; omega
  · have := pow_mono (m := t.bits) (n := 64) (by simp [IntTy.bits]; omega); omega

theorem canon64 (s : Bool) (w : W) : (IntTy.mk 63 s).canon w = w := by
  have h := wrap_mod ⟨63, s⟩ w.toNat
  show BitVec.ofInt 64 (IntTy.wrap _ _) = w
  rw [ofInt_congr (b := w.toNat) (by simpa [IntTy.bits] using h), ofInt_toNat]

theorem canon_top {t : IntTy} (h : t.top = 63) (w : W) : t.canon w = w := by
  cases t; simp only at h; subst h; exact canon64 ..

/-- The number an unsigned word of 64 bits is. -/
theorem val_u64 (w : W) : (IntTy.mk 63 false).val w = w.toNat := by
  have := w.isLt
  apply wrap_id; simp [IntTy.lo, IntTy.hi, IntTy.bits]; omega

theorem val_i64 (w : W) : (IntTy.mk 63 true).val w = w.toInt := by
  have h := w.isLt
  simp only [IntTy.val, wrap_s, BitVec.toInt_eq_toNat_bmod, Int.bmod]
  omega

/-- What `canon` leaves as it is stands for the number the word is, signed or not. -/
theorem val_unsigned {t : IntTy} (hs : t.signed = false) {w : W} (h : t.canon w = w) (ht : t.top ≤ 63) : t.val w = w.toNat := by
  have h1 := val_range t w
  have h2 : (BitVec.ofInt 64 (t.val w)).toNat = w.toNat := congrArg BitVec.toNat h
  have h3 := hi_lt t ht
  have h4 : t.lo = 0 := by simp [IntTy.lo, hs]
  rw [BitVec.toNat_ofInt] at h2; omega

theorem val_signed {t : IntTy} (hs : t.signed = true) {w : W} (h : t.canon w = w) (ht : t.top ≤ 63) : t.val w = w.toInt := by
  have h1 := val_range t w
  have h2 : (BitVec.ofInt 64 (t.val w)).toInt = w.toInt := congrArg BitVec.toInt h
  have h3 : t.hi < 2 ^ 63 := by
    have := pow_mono ht
    simp only [IntTy.hi, hs]; simp; omega
  have h4 := lo_ge t ht
  rw [word_toInt, Int.bmod_eq_of_le (by omega) (by omega)] at h2; exact h2

/-- For whatever type: the word is the number, modulo 2^64. -/
theorem ofInt_val {t : IntTy} {w : W} (h : t.canon w = w) : BitVec.ofInt 64 (t.val w) = w := h

theorem canon_iff {t : IntTy} (ht : t.top ≤ 63) {w : W} : t.canon w = w ↔ ∃ n, t.lo ≤ n ∧ n ≤ t.hi ∧ w = BitVec.ofInt 64 n := by
  constructor
  · intro h; exact ⟨t.val w, (val_range t w).1, (val_range t w).2, h.symm⟩
  · rintro ⟨n, h1, h2, rfl⟩; exact canon_ofInt t ht n ⟨h1, h2⟩

/-- The types of Ki. -/
def _root_.Ki.IntTy.good (t : IntTy) : Prop := t.top = 63 ∨ t.top = 31 ∨ t.top = 15 ∨ t.top = 7 ∨ t.top = 0

theorem good_top {t : IntTy} (h : t.good) : t.top ≤ 63 := by unfold IntTy.good at h; omega

theorem canon_unsigned {t : IntTy} (h : t.good) (hs : t.signed = false) (w : W) : t.canon w = w &&& BitVec.ofNat 64 (2 ^ t.bits - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  obtain ⟨top, s⟩ := t
  simp only at hs; subst hs
  rcases h with h | h | h | h | h <;> simp only at h <;> subst h <;>
    simp only [IntTy.canon, IntTy.word, IntTy.val, IntTy.wrap, IntTy.bits, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Bool.false_and]
  · rw [show (2 ^ (63 + 1) - 1) % 2 ^ 64 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp; omega
  · rw [show (2 ^ (31 + 1) - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp; omega
  · rw [show (2 ^ (15 + 1) - 1) % 2 ^ 64 = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp; omega
  · rw [show (2 ^ (7 + 1) - 1) % 2 ^ 64 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp; omega
  · rw [show (2 ^ (0 + 1) - 1) % 2 ^ 64 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simp; omega

theorem canon_signed {t : IntTy} (h : t.good) (hs : t.signed = true) (w : W) : t.canon w = (w <<< (63 - t.top)).sshiftRight (63 - t.top) := by
  apply BitVec.eq_of_toInt_eq
  have hw := w.isLt
  obtain ⟨top, s⟩ := t
  simp only at hs; subst hs
  rcases h with h | h | h | h | h <;> simp only at h <;> subst h <;>
    simp only [IntTy.canon, IntTy.word, IntTy.val, wrap_s, BitVec.toInt_sshiftRight, BitVec.toInt_shiftLeft, BitVec.toInt_ofInt, Int.bmod,
      Int.shiftRight_eq_div_pow, Nat.shiftLeft_eq] <;> omega

theorem canon_u_iff {t : IntTy} (h : t.good) (hs : t.signed = false) (w : W) : t.canon w = w ↔ w.toNat < 2 ^ t.bits := by
  rw [canon_unsigned h hs]
  have hw := w.isLt
  constructor
  · intro e; rw [← e, BitVec.toNat_and]
    refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
    simp only [BitVec.toNat_ofNat]
    refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
    have := Nat.two_pow_pos t.bits; omega
  · intro e
    apply BitVec.eq_of_toNat_eq
    have hb : 2 ^ t.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := good_top h; simp [IntTy.bits]; omega)
    have := Nat.two_pow_pos t.bits
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt e]

/-- Signed: from bit `top` on all bits are the same. -/
theorem canon_s_iff {t : IntTy} (h : t.good) (hs : t.signed = true) (w : W) :
    t.canon w = w ↔ ∀ i, t.top ≤ i → i < 64 → w.getLsbD i = w.getLsbD t.top := by
  rw [canon_signed h hs]
  have ht := good_top h
  constructor
  · intro e i h1 h2
    have g := fun j => congrArg (fun x => BitVec.getLsbD x j) e
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last] at g
    have g1 := g i; have g2 := g t.top
    rw [← g1, ← g2]
    by_cases hi : i = t.top
    · subst hi; rfl
    · have a1 : ¬ 64 ≤ i := by omega
      have a2 : ¬ (63 - t.top + i < 64) := by omega
      have a3 : ¬ 64 ≤ t.top := by omega
      have a4 : 63 - t.top + t.top = 63 := by omega
      simp [a1, a2, a3, a4]
  · intro e
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.msb_eq_getLsbD_last]
    by_cases h1 : i ≤ t.top
    · have a1 : ¬ 64 ≤ i := by omega
      have a2 : 63 - t.top + i < 64 := by omega
      have a3 : ¬ (63 - t.top + i < 63 - t.top) := by omega
      have a4 : 63 - t.top + i - (63 - t.top) = i := by omega
      simp [a1, a2, a3, a4]
    · have a1 : ¬ 64 ≤ i := by omega
      have a2 : ¬ (63 - t.top + i < 64) := by omega
      have a5 : ¬ (63 < 63 - t.top) := by omega
      have a6 : 63 - (63 - t.top) = t.top := by omega
      simp [a1, a2, a5, a6, e i (by omega) hi]

end Ki.Code
