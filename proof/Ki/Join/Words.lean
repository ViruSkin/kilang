import Ki.Join.Agree
import Ki.Code.Words
import Ki.Code.Mem
import Ki.Own.Leaf
/-! The numbers of the one reading and the words of the other: an operation of the one is that of the other. -/
namespace Ki.Join
open Ki.Code (W)

local macro "nums" : tactic => `(tactic| simp only [Nat.reduceSub, Nat.reduceAdd, Int.reducePow, Int.reduceNeg, Int.reduceSub, decide_eq_true_eq] at *)

theorem wide_cases {w : Nat} (h : wide w = true) : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := by simpa [wide, or_assoc] using h

theorem ity_top {w : Nat} {s : Bool} (h : wide w = true) : (ity w s).top ≤ 63 := by
  rcases wide_cases h with rfl | rfl | rfl | rfl <;> simp [ity]

theorem ity_bits {w : Nat} {s : Bool} (h : wide w = true) : (ity w s).bits = w := by
  rcases wide_cases h with rfl | rfl | rfl | rfl <;> rfl

theorem in_iff {w : Nat} {s : Bool} {n : Int} : Own.inRange w s n = true ↔ if s then -(Own.half w) ≤ n ∧ n < Own.half w else 0 ≤ n ∧ n < 2 ^ w := by
  cases s <;> simp [Own.inRange]
theorem has_iff' {t : IntTy} {n : Int} : t.has n = true ↔ t.lo ≤ n ∧ n ≤ t.hi := by simp [IntTy.has]
theorem wrap_if (t : IntTy) (n : Int) : t.wrap n = if t.signed = true ∧ 2 ^ t.top ≤ n % 2 ^ t.bits then n % 2 ^ t.bits - 2 ^ t.bits else n % 2 ^ t.bits := by
  simp only [IntTy.wrap, Bool.and_eq_true, decide_eq_true_eq]

theorem has_eq {w : Nat} {s : Bool} (h : wide w = true) (n : Int) : (ity w s).has n = Own.inRange w s n := by
  rw [Bool.eq_iff_iff, has_iff', in_iff]
  rcases wide_cases h with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [ity, IntTy.lo, IntTy.hi, IntTy.bits, Own.half, Bool.false_eq_true, ite_true, ite_false] <;> nums <;> omega

theorem wrap_eq {w : Nat} {s : Bool} (h : wide w = true) (n : Int) : (ity w s).wrap n = Own.wrap w s n := by
  rw [wrap_if]
  rcases wide_cases h with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [Own.wrap, ity, IntTy.bits, Own.half, Bool.false_eq_true, false_and, true_and, ite_true, ite_false] <;>
    nums <;> first | done | (split <;> omega)

theorem in_wrap {w : Nat} {s : Bool} (h : wide w = true) {n : Int} (hn : Own.inRange w s n = true) : Own.wrap w s n = n := by
  rw [← wrap_eq h]; refine wrap_id _ n ?_
  have := has_eq (s := s) h n; rw [hn] at this
  simpa [IntTy.has] using this

theorem low_eq {w : Nat} {s : Bool} (h : wide w = true) (n : Int) : (BitVec.ofInt w n).toNat = (ity w s).low n := by
  simp only [IntTy.low, ity_bits h, BitVec.toNat_ofInt]; rfl

/-- An operation of the program is that of the machine: it stops where that fails, and else gives the same. -/
theorem arith_eq (o : Own.Op) {w : Nat} {s : Bool} (h : wide w = true) {x y : Int} (hx : Own.inRange w s x = true) :
    Own.arith o w s x y = if (opOf o).fails (ity w s) x y then none else some ((opOf o).run (ity w s) x y) := by
  cases o <;> simp only [Own.arith, opOf, Op.fails, Op.run, has_eq h, wrap_eq h, Bool.false_eq_true, ite_false]
  case add => cases Own.inRange w s (x + y) <;> simp
  case sub => cases Own.inRange w s (x - y) <;> simp
  case mul => cases Own.inRange w s (x * y) <;> simp
  case div => by_cases e : y = 0 <;> cases Own.inRange w s (x.tdiv y) <;> simp [e]
  case mod =>
    by_cases e : y = 0
    · simp [e]
    · cases c : Own.inRange w s (x.tdiv y)
      · simp
      · have : Own.inRange w s (x.tmod y) = true := by
          have a := Int.tmod_def x y
          rw [in_iff] at hx ⊢
          rcases wide_cases h with rfl | rfl | rfl | rfl <;> cases s <;>
            simp only [Own.half, Bool.false_eq_true, ite_true, ite_false] at hx ⊢ <;>
            (have b1 := Int.natAbs_tmod x y; have b2 := Nat.mod_le x.natAbs y.natAbs
             have b3 : 0 ≤ x → 0 ≤ x.tmod y := fun h => Int.tmod_nonneg _ h
             have b4 : x ≤ 0 → x.tmod y ≤ 0 := fun h => by
               have := Int.tmod_nonneg y (a := -x) (by omega); rw [Int.neg_tmod] at this; omega
             nums; by_cases x0 : 0 ≤ x <;> simp only [x0, true_implies, false_implies] at b3 b4 <;> omega)
        rw [ite_eq_right (by simp [e]), ite_eq_left this, ite_eq_right (by simp [e])]
  case band => rw [BitVec.toNat_and, low_eq (s := s) h, low_eq (s := s) h]
  case bor => rw [BitVec.toNat_or, low_eq (s := s) h, low_eq (s := s) h]
  case bxor => rw [BitVec.toNat_xor, low_eq (s := s) h, low_eq (s := s) h]
  case shl => simp [IntTy.count, ity_bits h]
  case shr =>
    simp only [IntTy.count, ity_bits h, Option.some.injEq]
    refine in_wrap h ?_
    have hp : (0 : Int) < 2 ^ (y % (w : Int)).toNat := Int.pow_pos (by decide)
    generalize (2 : Int) ^ (y % (w : Int)).toNat = z at hp
    have h1 : 0 ≤ x → 0 ≤ x / z ∧ x / z ≤ x := fun h => ⟨Int.ediv_nonneg h (by omega), Int.ediv_le_self _ h⟩
    have h2 : x < 0 → x / z < 0 ∧ x ≤ x / z := fun h => ⟨Int.ediv_neg_of_neg_of_pos h hp, by
      rw [Int.le_ediv_iff_mul_le hp]
      have : x * z ≤ x * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      omega⟩
    rw [in_iff] at hx ⊢
    rcases wide_cases h with rfl | rfl | rfl | rfl <;> cases s <;>
      simp only [Own.half, Bool.false_eq_true, ite_true, ite_false] at hx ⊢ <;>
      nums <;> omega

theorem arith_in {o : Own.Op} {w : Nat} {s : Bool} {x y n : Int} (e : Own.arith o w s x y = some n) : Own.inRange w s n = true := by
  let _ : Own.Fz := .none
  cases o <;> simp only [Own.arith] at e <;> (try split at e) <;> simp at e
  all_goals first
    | (obtain ⟨a, b⟩ := e; subst b; exact a)
    | (subst e; first | assumption | exact Own.wrap_in _ _ _)

theorem val_in {w : Nat} {s : Bool} (h : wide w = true) {n : Int} (hn : Own.inRange w s n = true) : (ity w s).val (BitVec.ofInt 64 n) = n := by
  rw [Code.val_ofInt _ (ity_top h), wrap_eq h, in_wrap h hn]

theorem cmp_eq (o : Own.Cmp) (x y : Int) : o.of x y = (cmpOf o).run x y := by cases o <;> rfl

end Ki.Join
