import Ki.Code.Walk
/-! The cells of `box` and the arrays of the heap, RISC-V: the instructions of `box-take`, `box-give`, `arr-new`, `arr-free` in parts, and that they do what `take`, `give`
and `fit` of `Heap.lean` say. Written by experiment/dotproof/heap.py; what each instruction does stands beside its bytes. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Ki.Vec

/-- A cell; c and l: the registers of its bytes and of its list. -/
def takeR (c l : Nat) (h0 h1 h2 : String) : Code := [
  (0x0, "83328200", fun s => s.load 4 5 (s.r 4 + 8)),  -- ld t0, 8(tp)
  (0x4, "03b30209", fun s => s.load 4 6 (s.r 5 + 144)),  -- ld t1, 144(t0)
  (0x8, "630e0300", fun s => s.on 4 0x24 ((s.r 6) == 0)),  -- beqz t1, 28
  (0xc, h0, fun s => s.keep 4 7 (s.r 5 + (s.r l))),
  (0x10, "03b50300", fun s => s.load 4 10 (s.r 7)),  -- ld a0, 0(t2)
  (0x14, "63080500", fun s => s.on 4 0x24 ((s.r 10) == 0)),  -- beqz a0, 16
  (0x18, "03330500", fun s => s.load 4 6 (s.r 10)),  -- ld t1, 0(a0)
  (0x1c, "23b06300", fun s => s.store8 4 (s.r 7) (s.r 6)),  -- sd t1, 0(t2)
  (0x20, "6f000005", fun s => { s with pc := 0x70 }),  -- j 80
  (0x24, "03b50208", fun s => s.load 4 10 (s.r 5 + 128)),  -- ld a0, 128(t0)
  (0x28, "63140502", fun s => s.on 4 0x50 ((s.r 10) != 0)),  -- bnez a0, 40
  (0x2c, "37050040", fun s => s.keep 4 10 0x40000000),  -- lui a0, 262144
  (0x30, "37030030", fun s => s.keep 4 6 0x30000000),  -- lui t1, 196608
  (0x34, "93d30202", fun s => s.keep 4 7 (s.r 5 >>> 32)),  -- srli t2, t0, 32
  (0x38, "638a0300", fun s => s.on 4 0x4c ((s.r 7) == 0)),  -- beqz t2, 20
  (0x3c, "1305f000", fun s => s.keep 4 10 15),  -- li a0, 15
  (0x40, "13152502", fun s => s.keep 4 10 (s.r 10 <<< 34)),  -- slli a0, a0, 34
  (0x44, "13033000", fun s => s.keep 4 6 3),  -- li t1, 3
  (0x48, "13134302", fun s => s.keep 4 6 (s.r 6 <<< 36)),  -- slli t1, t1, 36
  (0x4c, "23b46208", fun s => s.store8 4 (s.r 5 + 136) (s.r 6)),  -- sd t1, 136(t0)
  (0x50, "03b38208", fun s => s.load 4 6 (s.r 5 + 136)),  -- ld t1, 136(t0)
  (0x54, "33036540", fun s => s.keep 4 6 (s.r 10 - (s.r 6))),  -- sub t1, a0, t1
  (0x58, h1, fun s => s.on 4 0x68 (!(s.r 6).ult (s.r c))),
  (0x5c, "LLLLLLLL9308d005TTTTTTTT", fun s => s.halt),  -- the program stops: exit, with the line
  (0x68, h2, fun s => s.keep 4 10 (s.r 10 - (s.r c))),
  (0x6c, "23b0a208", fun s => s.store8 4 (s.r 5 + 128) (s.r 10))]  -- sd a0, 128(t0)

/-- No cell in the list, or no lists. -/
theorem takeR_none (c l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0) (hr : c ≠ 4 ∧ c ≠ 5 ∧ c ≠ 6 ∧ c ≠ 7 ∧ c ≠ 10 ∧ l ≠ 4 ∧ l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 10) (hl : ¬ (wd s.mem (wd s.mem (s.r 4 + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (s.r 4 + 8) + s.r l) ≠ 0)) :
    Reach (takeR c l h0 h1 h2) s 0x24 fun u => u.r 5 = wd s.mem (s.r 4 + 8) ∧ u.mem = s.mem ∧ Keeps [5, 6, 7, 10] s u := by
  obtain ⟨c4, c5, c6, c7, c10, l4, l5, l6, l7, l10⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only at hl ⊢
  by_cases h1 : wd m (wd m (r 4 + 8) + 144) = 0
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · have h2 : wd m (wd m (r 4 + 8) + r l) = 0 := Classical.byContradiction fun h2 => hl ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 6 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
/-- The free address, and the lowest one set if this is the first cell. -/
theorem takeR_free (c l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0x24) :
    Reach (takeR c l h0 h1 h2) s 0x50 fun u => u.r 10 = (if wd s.mem (s.r 5 + 128) = 0 then highest (s.r 5) else wd s.mem (s.r 5 + 128)) ∧
      u.mem = (if wd s.mem (s.r 5 + 128) = 0 then st8 s.mem (s.r 5 + 136) (lowest (s.r 5)) else s.mem) ∧ Keeps [6, 7, 10] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : wd m (r 5 + 128) = 0
  · simp only [h1, ite_true]
    by_cases h2 : r 5 >>> 32 = 0
    · simp only [highest, lowest, h2, ite_true]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
    · simp only [highest, lowest, h2, ite_false]
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 11 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
theorem takeR_new (c l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0x50) (hr : c ≠ 4 ∧ c ≠ 5 ∧ c ≠ 6 ∧ c ≠ 7 ∧ c ≠ 10 ∧ l ≠ 4 ∧ l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 10) :
    Does (takeR c l h0 h1 h2) s 112 (if (s.r 10 - wd s.mem (s.r 5 + 136)).ult (s.r c) then none else some (s.r 10 - s.r c, st8 s.mem (s.r 5 + 128) (s.r 10 - s.r c)))
      fun x u => u.r 10 = x.1 ∧ u.mem = x.2 ∧ Keeps [6, 10] s u := by
  obtain ⟨c4, c5, c6, c7, c10, l4, l5, l6, l7, l10⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  cases h1 : (r 10 - wd m (r 5 + 136)).ult (r c)
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem takeR_does (c l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0) (hr : c ≠ 4 ∧ c ≠ 5 ∧ c ≠ 6 ∧ c ≠ 7 ∧ c ≠ 10 ∧ l ≠ 4 ∧ l ≠ 5 ∧ l ≠ 6 ∧ l ≠ 7 ∧ l ≠ 10) :
    Does (takeR c l h0 h1 h2) s 112 (take (s.r 4) s.mem (s.r c) (s.r l)) fun x u => u.r 10 = x.1 ∧ u.mem = x.2 ∧ Keeps [5, 6, 7, 10] s u := by
  unfold take
  simp only
  by_cases hl : wd s.mem (wd s.mem (s.r 4 + 8) + 144) ≠ 0 ∧ wd s.mem (wd s.mem (s.r 4 + 8) + s.r l) ≠ 0
  · obtain ⟨c4, c5, c6, c7, c10, l4, l5, l6, l7, l10⟩ := hr
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hl ⊢
    have h1 := hl.1; have h2 := hl.2
    rw [ite_eq_left hl]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1, h2]
    exact ⟨rfl, rfl, rfl, by rest⟩
  · rw [ite_eq_right hl]
    refine (takeR_none c l h0 h1 h2 s hp hr hl).does fun a pa ⟨a1, a2, a3⟩ => (takeR_free c l h0 h1 h2 a pa).does fun b pb ⟨b1, b2, b3⟩ => ?_
    have D := takeR_new c l h0 h1 h2 b pb hr
    obtain ⟨c4, c5, c6, c7, c10, l4, l5, l6, l7, l10⟩ := hr
    rw [b3 5 (by decide), b3 c (by simp [*]), a3 c (by simp [*]), b1, b2, a1, a2] at D
    obtain ⟨u, g, h⟩ := D
    refine ⟨u, g, ?_⟩
    split at h
    · rename_i x hx
      rw [hx]
      exact ⟨h.1, h.2.1, h.2.2.1, (a3.trans (b3.mono (by decide))).trans (h.2.2.2.mono (by decide))⟩
    · rename_i hx; rw [hx]; exact h

/-- `box-take`. -/
def boxTakeR : Code := takeR 12 13 "b383d200" "6378c300" "3305c540"
theorem boxTakeR_bytes : boxTakeR.fits 0 112 = true ∧ ((Ki.Code.ops.find? (·.name = "rv box-take")).map (·.code)) = some boxTakeR.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `box-take` on RISC-V does what `take` says: it comes to its end with the cell and with that memory, or stops the program. -/
theorem box_take_rv (s : State) (hp : s.pc = 0) :
    Does (boxTakeR) s 112 (take (s.r 4) s.mem (s.r 12) (s.r 13)) fun x u => u.r 10 = x.1 ∧ u.mem = x.2 ∧ Keeps [5, 6, 7, 10] s u :=
  takeR_does 12 13 "b383d200" "6378c300" "3305c540" s hp (by decide)

/-- The lists made ready. -/
def readyR : Code := [
  (0x0, "83328200", fun s => s.load 4 5 (s.r 4 + 8)),  -- ld t0, 8(tp)
  (0x4, "03b30209", fun s => s.load 4 6 (s.r 5 + 144)),  -- ld t1, 144(t0)
  (0x8, "63100302", fun s => s.on 4 0x28 ((s.r 6) != 0)),  -- bnez t1, 32
  (0xc, "13830209", fun s => s.keep 4 6 (s.r 5 + 144)),  -- addi t1, t0, 144
  (0x10, "93838239", fun s => s.keep 4 7 (s.r 5 + 920)),  -- addi t2, t0, 920
  (0x14, "13038300", fun s => s.keep 4 6 (s.r 6 + 8)),  -- addi t1, t1, 8
  (0x18, "23300300", fun s => s.store8 4 (s.r 6) 0),  -- sd zero, 0(t1)
  (0x1c, "e36c73fe", fun s => s.on 4 0x14 ((s.r 6).ult (s.r 7))),  -- bltu t1, t2, -8
  (0x20, "13031000", fun s => s.keep 4 6 1),  -- li t1, 1
  (0x24, "23b86208", fun s => s.store8 4 (s.r 5 + 144) (s.r 6))]  -- sd t1, 144(t0)

theorem readyR_loop : ∀ (j : Nat) (s : State), j < 97 → s.pc = 0x14 → (s.r 6).toNat + 8 * (j + 1) = (s.r 7).toNat →
    Reach (readyR) s 0x20 fun u => u.mem = zeros s.mem (s.r 6 + 8) (8 * (j + 1)) ∧ Keeps [6] s u := by
  intro j
  induction j with
  | zero =>
    intro s _ hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    have h3 : (r 6 + 8).ult (r 7) = false := by simp only [BitVec.ult, decide_eq_false_iff_not]; bv_omega
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks [h3]; rfl) ?_
      exact .refl _
    refine ⟨rfl, ?_, by rest⟩
    rw [← zeros_begin m (r 6 + 8) _ 0 (by omega) rfl, zeros_none]
  | succ j ih =>
    intro s hj hp h2
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h2 ⊢
    have h3 : (r 6 + 8).ult (r 7) = true := by simp only [BitVec.ult, decide_eq_true_eq]; bv_omega
    have one : Reach (readyR) ⟨0x14, r, v, fl, m⟩ 0x14 fun u => u.r 6 = r 6 + 8 ∧ u.r 7 = r 7 ∧ u.mem = st8 m (r 6 + 8) 0 ∧ Keeps [6] ⟨0x14, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 3 refine Go.next rfl (by walks [h3]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u (by omega) pu (by rw [u1, u2]; bv_omega)
    refine ⟨w, g, w1, ?_, u4.trans w3⟩
    rw [w2, u3, u1]
    exact zeros_begin m (r 6 + 8) _ (j + 1) (by omega) rfl
theorem readyR_does (s : State) (hp : s.pc = 0) (room : (wd s.mem (s.r 4 + 8)).toNat + 928 < 2 ^ 64) :
    Reach (readyR) s 40 fun u => u.r 5 = wd s.mem (s.r 4 + 8) ∧ u.mem = ready (wd s.mem (s.r 4 + 8)) s.mem ∧ Keeps [5, 6, 7] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold ready
  simp only at room ⊢
  by_cases h1 : wd m (wd m (r 4 + 8) + 144) = 0
  · rw [ite_eq_left h1]
    have a : Reach (readyR) ⟨0, r, v, fl, m⟩ 0x14 fun u => u.r 6 = wd m (r 4 + 8) + 144 ∧ u.r 7 = wd m (r 4 + 8) + 920 ∧ u.r 5 = wd m (r 4 + 8) ∧ u.mem = m ∧ Keeps [5, 6, 7] ⟨0, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 5 refine Go.next rfl (by walks [h1]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine a.trans fun a pa ⟨a1, a2, a3, a4, a5⟩ => (readyR_loop 96 a (by omega) pa (by rw [a1, a2]; bv_omega)).trans fun b pb ⟨b1, b2⟩ => ?_
    have b3 := b2 5 (by decide)
    rw [a3] at b3
    rw [a4, a1, show wd m (r 4 + 8) + 144 + 8 = wd m (r 4 + 8) + 152 by bv_omega] at b1
    obtain ⟨pc', r', v', fl', m'⟩ := b
    cases pb
    simp only at b1 b3 ⊢
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [b3]
    exact ⟨rfl, b3, by simp only [b1], (a5.trans (b2.mono (by decide))).trans (by rest)⟩
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, rfl, by rest⟩

/-- The cell in the register a becomes the first of its list. -/
def putR (a l : Nat) (h0 h1 h2 : String) : Code := [
  (0x0, h0, fun s => s.keep 4 7 (s.r 5 + (s.r l))),
  (0x4, "03b30300", fun s => s.load 4 6 (s.r 7)),  -- ld t1, 0(t2)
  (0x8, h1, fun s => s.store8 4 (s.r a) (s.r 6)),
  (0xc, h2, fun s => s.store8 4 (s.r 7) (s.r a))]

theorem putR_does (a l : Nat) (h0 h1 h2 : String) (s : State) (hp : s.pc = 0) (hr : a ≠ 6 ∧ a ≠ 7 ∧ l ≠ 6 ∧ l ≠ 7) :
    Reach (putR a l h0 h1 h2) s 16 fun u => u.mem = st8 (st8 s.mem (s.r a) (wd s.mem (s.r 5 + s.r l))) (s.r 5 + s.r l) (s.r a) ∧ Keeps [6, 7] s u := by
  obtain ⟨a6, a7, l6, l7⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · walk []
  exact ⟨rfl, rfl, by rest⟩

/-- `box-give`. -/
def boxGiveR : Code := readyR ++ ((putR 11 13 "b383d200" "23b06500" "23b0b300").move 40 ++ [])
theorem boxGiveR_bytes : boxGiveR.fits 0 56 = true ∧ ((Ki.Code.ops.find? (·.name = "rv box-give")).map (·.code)) = some boxGiveR.bytes := ⟨by decide +kernel, by decide +kernel⟩
/-- `box-give` on RISC-V does what `give` says. -/
theorem box_give_rv (s : State) (hp : s.pc = 0) (room : (wd s.mem (s.r 4 + 8)).toNat + 928 < 2 ^ 64) :
    Reach (boxGiveR) s 56 fun u => u.mem = give (s.r 4) s.mem (s.r 11) (s.r 13) ∧ Keeps [5, 6, 7] s u := by
  refine ((readyR_does s hp room).left (c := readyR) rfl).trans fun a pa ⟨a1, a2, a3⟩ => ?_
  refine ((putR_does 11 13 "b383d200" "23b06500" "23b0b300" { a with pc := 0 } rfl (by decide)).within (a := readyR) (b := []) (p := 40) rfl rfl rfl pa (by decide)).trans fun b pb ⟨b1, b2⟩ => ?_
  refine ⟨b, .refl _, pb, ?_, (a3.mono (by decide)).trans (Keeps.mono (fun q hq => b2 q hq) (by decide))⟩
  refine b1.trans ?_
  simp only
  rw [a1, a2, a3 11 (by decide), a3 13 (by decide), give_eq]

/-- How long the cell for an array is, and which list it belongs to; e: the register of the bytes of an element. -/
def fitR (e : Nat) (h0 : String) : Code := [
  (0x0, "63140e00", fun s => s.on 4 0x8 ((s.r 28) != 0)),  -- bnez t3, 8
  (0x4, "130e1000", fun s => s.keep 4 28 1),  -- li t3, 1
  (0x8, "935e5e02", fun s => s.keep 4 29 (s.r 28 >>> 37)),  -- srli t4, t3, 37
  (0xc, "63880e00", fun s => s.on 4 0x1c ((s.r 29) == 0)),  -- beqz t4, 16
  (0x10, "LLLLLLLL9308d005TTTTTTTT", fun s => s.halt),  -- the program stops: exit, with the line
  (0x1c, h0, fun s => s.keep 4 28 (s.r 28 * (s.r e))),
  (0x20, "130e8e00", fun s => s.keep 4 28 (s.r 28 + 8)),  -- addi t3, t3, 8
  (0x24, "930e0040", fun s => s.keep 4 29 1024),  -- li t4, 1024
  (0x28, "63ecce01", fun s => s.on 4 0x40 ((s.r 29).ult (s.r 28))),  -- bltu t4, t3, 24
  (0x2c, "130efe00", fun s => s.keep 4 28 (s.r 28 + 15)),  -- addi t3, t3, 15
  (0x30, "937e0eff", fun s => s.keep 4 29 (s.r 28 &&& 0xfffffffffffffff0)),  -- andi t4, t3, -16
  (0x34, "13df1e00", fun s => s.keep 4 30 (s.r 29 >>> 1)),  -- srli t5, t4, 1
  (0x38, "130f0f09", fun s => s.keep 4 30 (s.r 30 + 144)),  -- addi t5, t5, 144
  (0x3c, "6f000003", fun s => { s with pc := 0x6c }),  -- j 48
  (0x40, "130f8029", fun s => s.keep 4 30 664),  -- li t5, 664
  (0x44, "939e1e00", fun s => s.keep 4 29 (s.r 29 <<< 1)),  -- slli t4, t4, 1
  (0x48, "63f8ce01", fun s => s.on 4 0x58 (!(s.r 29).ult (s.r 28))),  -- bgeu t4, t3, 16
  (0x4c, "939e1e00", fun s => s.keep 4 29 (s.r 29 <<< 1)),  -- slli t4, t4, 1
  (0x50, "130f8f00", fun s => s.keep 4 30 (s.r 30 + 8)),  -- addi t5, t5, 8
  (0x54, "6ff05fff", fun s => { s with pc := 0x48 }),  -- j -12
  (0x58, "930f8039", fun s => s.keep 4 31 920),  -- li t6, 920
  (0x5c, "63f8ef01", fun s => s.on 4 0x6c (!(s.r 31).ult (s.r 30))),  -- bgeu t6, t5, 16
  (0x60, "LLLLLLLL9308d005TTTTTTTT", fun s => s.halt)]  -- the program stops: exit, with the line

theorem fitR_one (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0) : Reach (fitR e h0) s 0x8 fun u => u.r 28 = (if s.r 28 = 0 then 1 else s.r 28) ∧ u.mem = s.mem ∧ Keeps [28] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  simp only
  by_cases h1 : r 28 = 0
  · simp only [h1, ite_true]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  · simp only [h1, ite_false]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks [h1]; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
/-- The size is doubled until it is large enough: L is the logarithm of b - 1. -/
theorem fitR_loop (e : Nat) (h0 : String) (b L : Nat) (hL : L < 63) (h1 : 2 ^ L < b) (h2 : b ≤ 2 ^ (L + 1)) : ∀ (d g : Nat) (s : State), g + d = L + 1 → s.pc = 0x48 → (s.r 28).toNat = b →
    s.r 29 = BitVec.ofNat 64 (2 ^ g) → s.r 30 = BitVec.ofNat 64 (8 * g + 576) →
    Reach (fitR e h0) s 0x58 fun u => u.r 29 = BitVec.ofNat 64 (2 ^ (L + 1)) ∧ u.r 30 = BitVec.ofNat 64 (8 * (L + 1) + 576) ∧ u.mem = s.mem ∧ Keeps [29, 30] s u := by
  intro d
  induction d with
  | zero =>
    intro g s he hp hb h3 h4
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hb h3 h4 ⊢
    have : g = L + 1 := by omega
    subst this
    have pw : 2 ^ (L + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h5 : (BitVec.ofNat 64 (2 ^ (L + 1))).ult (r 28) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pw, hb, decide_eq_false_iff_not]; omega
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 1 refine Go.next rfl (by walks [h3, h5]; rfl) ?_
      exact .refl _
    exact ⟨rfl, h3, h4, rfl, by rest⟩
  | succ d ih =>
    intro g s he hp hb h3 h4
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at hb h3 h4 ⊢
    have p1 : 2 ^ g ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have pw : 2 ^ g < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h5 : (BitVec.ofNat 64 (2 ^ g)).ult (r 28) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ g < 2 ^ 64 by omega), hb, decide_eq_true_eq]; omega
    have one : Reach (fitR e h0) ⟨0x48, r, v, fl, m⟩ 0x48 fun u => u.r 28 = r 28 ∧ u.r 29 = BitVec.ofNat 64 (2 ^ g) <<< 1 ∧ u.r 30 = BitVec.ofNat 64 (8 * g + 576) + 8 ∧ u.mem = m ∧ Keeps [29, 30] ⟨0x48, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 4 refine Go.next rfl (by walks [h3, h4, h5]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w0, w1, w2, w3, w4⟩ := ih (g + 1) u (by omega) pu (by rw [u1]; exact hb)
      (by rw [u2, Nat.pow_succ, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2 by decide]; generalize 2 ^ g = q; bv_omega) (by rw [u3]; bv_omega)
    exact ⟨w, g, w0, w1, w2, w3.trans u4, u5.trans w4⟩
theorem fitR_rest (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0x8) (hr : e ≠ 28 ∧ e ≠ 29 ∧ e ≠ 30 ∧ e ≠ 31) (hs : (s.r 28 * s.r e + 8).toNat ≤ 2 ^ 63) :
    Does (fitR e h0) s 0x6c (fits (s.r 28) (s.r e)) fun x u => u.r 29 = x.1 ∧ u.r 30 = x.2 ∧ u.mem = s.mem ∧ Keeps [28, 29, 30, 31] s u := by
  obtain ⟨n1, n2, n3, n4⟩ := hr
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fits
  simp only at hs ⊢
  by_cases h1 : r 28 >>> 37 = 0
  · rw [ite_eq_left h1]
    cases h2 : (1024 : W).ult (r 28 * r e + 8)
    · refine ⟨?_, ?_, ?_⟩
      rotate_left
      · walk [h1, h2]
      exact ⟨rfl, rfl, rfl, rfl, by rest⟩
    · rw [ite_eq_left rfl]
      replace h5 : 1024 < (r 28 * r e + 8).toNat := by simpa [BitVec.ult] using h2
      have c1 : (r 28 * r e + 8 - 1).toNat = (r 28 * r e + 8).toNat - 1 := by bv_omega
      have a : Reach (fitR e h0) ⟨0x8, r, v, fl, m⟩ 0x48 fun u => u.r 28 = r 28 * r e + 8 ∧ u.r 29 = BitVec.ofNat 64 (2 ^ 11) ∧ u.r 30 = BitVec.ofNat 64 (8 * 11 + 576) ∧ u.mem = m ∧
          Keeps [28, 29, 30, 31] ⟨0x8, r, v, fl, m⟩ u := by
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · iterate 8 refine Go.next rfl (by walks [h1, h2]; rfl) ?_
          exact .refl _
        exact ⟨rfl, rfl, show (1024 : W) <<< 1 = _ by decide, show (664 : W) = _ by decide, rfl, by rest⟩
      rw [c1]
      generalize hb : (r 28 * r e + 8).toNat = b at hs h5 ⊢
      have l1 : b - 1 < 2 ^ (Nat.log2 (b - 1) + 1) := Nat.lt_log2_self
      have l2 : 2 ^ Nat.log2 (b - 1) ≤ b - 1 := Nat.log2_self_le (by omega)
      generalize Nat.log2 (b - 1) = L at l1 l2 ⊢
      have l3 : L < 63 := Nat.lt_of_not_le fun h => by
        have : 2 ^ 63 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) h
        omega
      have l4 : 10 ≤ L := Nat.le_of_not_lt fun h => by
        have : 2 ^ (L + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h
        omega
      refine a.does fun u pu ⟨a1, a2, a3, a4, a5⟩ => (fitR_loop e h0 b L l3 (by omega) (by omega) (L + 1 - 11) 11 u (by omega) pu (by rw [a1]; exact hb) a2 a3).does fun w pw ⟨w1, w2, w3, w4⟩ => ?_
      have k5 := (a5.trans (w4.mono (by decide)))
      rw [a4] at w3
      obtain ⟨pc', r', v', fl', m'⟩ := w
      cases pw
      simp only at w1 w2 w3 k5 ⊢
      by_cases h3 : 43 < L + 1
      · have h4 : (920 : W).ult (BitVec.ofNat 64 (8 * (L + 1) + 576)) = true := (ult_ofNat (a := 920) (by omega) (by omega)).trans (decide_eq_true (by omega))
        rw [ite_eq_left h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [w2, h4]
        rfl
      · have h4 : (920 : W).ult (BitVec.ofNat 64 (8 * (L + 1) + 576)) = false := (ult_ofNat (a := 920) (by omega) (by omega)).trans (decide_eq_false (by omega))
        rw [ite_eq_right h3]
        refine ⟨?_, ?_, ?_⟩
        rotate_left
        · walk [w2, h4]
        refine ⟨rfl, ?_, w2, w3, k5.trans (by rest)⟩
        refine w1.trans ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl, Nat.one_mul]
  · rw [ite_eq_right h1]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    rfl
theorem fitR_does (e : Nat) (h0 : String) (s : State) (hp : s.pc = 0) (hr : e ≠ 28 ∧ e ≠ 29 ∧ e ≠ 30 ∧ e ≠ 31) (hs : (s.r e).toNat < 2 ^ 25) : Does (fitR e h0) s 0x6c (fit (s.r 28) (s.r e)) fun x u => u.r 29 = x.1 ∧ u.r 30 = x.2 ∧ u.mem = s.mem ∧ Keeps [28, 29, 30, 31] s u := by
  refine (fitR_one e h0 s hp).does fun a pa ⟨a1, a2, a3⟩ => ?_
  have h11 := a3 e (by simp [hr.1])
  have D : Does (fitR e h0) a 0x6c (fits (a.r 28) (a.r e)) fun x u => u.r 29 = x.1 ∧ u.r 30 = x.2 ∧ u.mem = a.mem ∧ Keeps [28, 29, 30, 31] a u := by
    by_cases h : a.r 28 >>> 37 = 0
    · have := fits_first (n := s.r 28) hs (by rw [← a1]; exact h)
      exact fitR_rest e h0 a pa hr (by rw [a1, h11, this.1]; omega)
    · unfold fits; rw [ite_eq_right h]
      obtain ⟨pc, r, v, fl, m⟩ := a
      cases pa
      simp only at h
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · walk [h]
      rfl
  rw [a1, a3 e (by simp [hr.1]), a2, ← fit_eq] at D
  obtain ⟨u, g, h⟩ := D
  refine ⟨u, g, ?_⟩
  split at h
  · rename_i x hx
    try rw [hx]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, (a3.mono (by decide)).trans h.2.2.2.2⟩
  · rename_i hx; try rw [hx]
    exact h

/-- `arr-new`. -/
def arrNewR : Code := [
  (0x0, "13060500", fun s => s.keep 4 12 (s.r 10)),  -- mv a2, a0
  (0x4, "130e0600", fun s => s.keep 4 28 (s.r 12))]  -- mv t3, a2
    ++ ((fitR 11 "330ebe02").move 8 ++ ((takeR 29 30 "b383e201" "6378d301" "3305d541").move 116 ++ []))
theorem arrNewR_bytes : arrNewR.fits 0 228 = true ∧ ((Ki.Code.ops.find? (·.name = "rv arr-new")).map (·.code)) = some arrNewR.bytes := ⟨by decide +kernel, by decide +kernel⟩

/-- `arr-new` on RISC-V takes a cell for an array of n elements of s bytes, or stops the program. -/
theorem arr_new_rv (s : State) (hp : s.pc = 0) (hs : (s.r 11).toNat < 2 ^ 25) :
    Does (arrNewR) s 228 (newArr (s.r 4) s.mem (s.r 10) (s.r 11)) fun x u => u.r 10 = x.1 ∧ u.mem = x.2 ∧ Keeps [5, 6, 7, 10, 12, 28, 29, 30, 31] s u := by
  have a : Reach (arrNewR) s 8 fun u => u.r 28 = s.r 10 ∧ u.mem = s.mem ∧ Keeps [12, 28] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 2 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, by rest⟩
  unfold newArr
  refine a.does fun a pa ⟨a1, a2, a3⟩ => ?_
  have D := (fitR_does 11 "330ebe02" { a with pc := 0 } rfl (by decide) (by simp only; rw [a3 11 (by decide)]; exact hs)).within (w := arrNewR) (p := 8) (p' := 116) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a2, a3 11 (by decide)] at D
  refine D.seq fun x b _ pb ⟨b1, b2, b3, b4⟩ => ?_
  have b4 : Keeps [28, 29, 30, 31] a b := b4
  have E := (takeR_does 29 30 "b383e201" "6378d301" "3305d541" { b with pc := 0 } rfl (by decide)).within (w := arrNewR) (a := [
  (0x0, "13060500", fun s => s.keep 4 12 (s.r 10)),  -- mv a2, a0
  (0x4, "130e0600", fun s => s.keep 4 28 (s.r 12))]  -- mv t3, a2
    ++ (fitR 11 "330ebe02").move 8) (b := []) (p := 116) (p' := 228) rfl rfl rfl pb (by decide) rfl
  simp only at E b1 b2 b3
  rw [b1, b2, b3, b4 4 (by decide), a3 4 (by decide)] at E
  obtain ⟨u, g, h⟩ := E
  refine ⟨u, g, ?_⟩
  split at h
  · rename_i y hy
    try rw [hy]
    exact ⟨h.1, h.2.1, h.2.2.1, ((a3.mono (by decide)).trans (b4.mono (by decide))).trans (Keeps.mono (fun q hq => h.2.2.2 q hq) (by decide))⟩
  · rename_i hy; try rw [hy]
    exact h

/-- `arr-free`. -/
def arrFreeR : Code := [
  (0x0, "13070500", fun s => s.keep 4 14 (s.r 10)),  -- mv a4, a0
  (0x4, "83370500", fun s => s.load 4 15 (s.r 10)),  -- ld a5, 0(a0)
  (0x8, "138e0700", fun s => s.keep 4 28 (s.r 15))]  -- mv t3, a5
    ++ ((fitR 11 "330ebe02").move 12 ++ ((readyR).move 120 ++ ((putR 14 30 "b383e201" "23306700" "23b0e300").move 160 ++ [])))
theorem arrFreeR_bytes : arrFreeR.fits 0 176 = true ∧ ((Ki.Code.ops.find? (·.name = "rv arr-free")).map (·.code)) = some arrFreeR.bytes := ⟨by decide +kernel, by decide +kernel⟩

/-- `arr-free` on RISC-V gives the array back to its list, or stops the program (if the array is longer than any can be). -/
theorem arr_free_rv (s : State) (hp : s.pc = 0) (hs : (s.r 11).toNat < 2 ^ 25) (room : (wd s.mem (s.r 4 + 8)).toNat + 928 < 2 ^ 64) :
    Does (arrFreeR) s 176 (freeArr (s.r 4) s.mem (s.r 10) (s.r 11)) fun m' u => u.mem = m' ∧ Keeps [5, 6, 7, 14, 15, 28, 29, 30, 31] s u := by
  have a : Reach (arrFreeR) s 12 fun u => u.r 28 = wd s.mem (s.r 10) ∧ u.r 14 = s.r 10 ∧ u.mem = s.mem ∧ Keeps [14, 15, 28] s u := by
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · iterate 3 refine Go.next rfl (by walks []; rfl) ?_
      exact .refl _
    exact ⟨rfl, rfl, rfl, rfl, by rest⟩
  unfold freeArr
  refine a.does fun a pa ⟨a1, a2, a3, a4⟩ => ?_
  have D := (fitR_does 11 "330ebe02" { a with pc := 0 } rfl (by decide) (by simp only; rw [a4 11 (by decide)]; exact hs)).within (w := arrFreeR) (p := 12) (p' := 120) rfl rfl rfl pa (by decide) rfl
  simp only [a1, a3, a4 11 (by decide)] at D
  obtain ⟨b, gb, h⟩ := D
  generalize fit (wd s.mem (s.r 10)) (s.r 11) = o at h ⊢
  cases o with
  | none => exact ⟨b, gb, h⟩
  | some x =>
  obtain ⟨pb, b1, b2, b3, b4⟩ := h
  have b4 : Keeps [28, 29, 30, 31] a b := b4
  try dsimp only at b1 b2 b3
  have k1 := (a4.mono (M := [5, 6, 7, 14, 15, 28, 29, 30, 31]) (by decide)).trans (b4.mono (by decide))
  have E := (readyR_does { b with pc := 0 } rfl (by simp only; rw [b3, k1 4 (by decide)]; exact room)).within (w := arrFreeR) (a := [
  (0x0, "13070500", fun s => s.keep 4 14 (s.r 10)),  -- mv a4, a0
  (0x4, "83370500", fun s => s.load 4 15 (s.r 10)),  -- ld a5, 0(a0)
  (0x8, "138e0700", fun s => s.keep 4 28 (s.r 15))]  -- mv t3, a5
    ++ (fitR 11 "330ebe02").move 12) (b := (putR 14 30 "b383e201" "23306700" "23b0e300").move 160 ++ []) (p := 120) (p' := 160) rfl rfl rfl pb (by decide) rfl
  obtain ⟨d, gd, pd, d1, d2, d3⟩ := E
  have d3 : Keeps [5, 6, 7] b d := d3
  try dsimp only at d1 d2
  have F := (putR_does 14 30 "b383e201" "23306700" "23b0e300" { d with pc := 0 } rfl (by decide)).within (w := arrFreeR) (a := [
  (0x0, "13070500", fun s => s.keep 4 14 (s.r 10)),  -- mv a4, a0
  (0x4, "83370500", fun s => s.load 4 15 (s.r 10)),  -- ld a5, 0(a0)
  (0x8, "138e0700", fun s => s.keep 4 28 (s.r 15))]  -- mv t3, a5
    ++ ((fitR 11 "330ebe02").move 12 ++ (readyR).move 120)) (b := []) (p := 160) (p' := 176) rfl rfl rfl pd (by decide) rfl
  obtain ⟨u, g, p, u1, u2⟩ := F
  have u2 : Keeps [6, 7] d u := u2
  refine ⟨u, (gb.trans gd).trans g, p, ?_, (k1.trans (d3.mono (by decide))).trans (u2.mono (by decide))⟩
  refine u1.trans ?_
  simp only
  rw [d1, d2, d3 14 (by decide), d3 30 (by decide), b4 14 (by decide), a2, b2, b3, k1 4 (by decide), give_eq]

/-- `arr-fill`. -/
def arrFillR : Code := [
  (0x0, "03370500", fun s => s.load 4 14 (s.r 10)),  -- ld a4, 0(a0)
  (0x4, "637ee602", fun s => s.on 4 0x40 (!(s.r 12).ult (s.r 14))),  -- bgeu a2, a4, 60
  (0x8, "1307f7ff", fun s => s.keep 4 14 (s.r 14 - 1)),  -- addi a4, a4, -1
  (0xc, "3307c740", fun s => s.keep 4 14 (s.r 14 - (s.r 12))),  -- sub a4, a4, a2
  (0x10, "3307b702", fun s => s.keep 4 14 (s.r 14 * (s.r 11))),  -- mul a4, a4, a1
  (0x14, "b306b602", fun s => s.keep 4 13 (s.r 12 * (s.r 11))),  -- mul a3, a2, a1
  (0x18, "b386a600", fun s => s.keep 4 13 (s.r 13 + (s.r 10))),  -- add a3, a3, a0
  (0x1c, "93868600", fun s => s.keep 4 13 (s.r 13 + 8)),  -- addi a3, a3, 8
  (0x20, "3386b600", fun s => s.keep 4 12 (s.r 13 + (s.r 11))),  -- add a2, a3, a1
  (0x24, "630e0700", fun s => s.on 4 0x40 ((s.r 14) == 0)),  -- beqz a4, 28
  (0x28, "83c70600", fun s => s.keep 4 15 ((s.mem (s.r 13)).setWidth 64)),  -- lbu a5, 0(a3)
  (0x2c, "2300f600", fun s => s.store1 4 (s.r 12) ((s.r 15).setWidth 8)),  -- sb a5, 0(a2)
  (0x30, "93861600", fun s => s.keep 4 13 (s.r 13 + 1)),  -- addi a3, a3, 1
  (0x34, "13061600", fun s => s.keep 4 12 (s.r 12 + 1)),  -- addi a2, a2, 1
  (0x38, "1307f7ff", fun s => s.keep 4 14 (s.r 14 - 1)),  -- addi a4, a4, -1
  (0x3c, "6ff09ffe", fun s => { s with pc := 0x24 })]  -- j -24
theorem arrFillR_bytes : arrFillR.fits 0 64 = true ∧ ((Ki.Code.ops.find? (·.name = "rv arr-fill")).map (·.code)) = some arrFillR.bytes := ⟨by decide +kernel, by decide +kernel⟩
theorem arrFillR_loop : ∀ (n : Nat) (s : State), s.pc = 0x24 → (s.r 14).toNat = n →
    Reach arrFillR s 64 fun u => u.mem = copyN s.mem (s.r 12) (s.r 13) n ∧ Keeps [12, 13, 14, 15] s u := by
  intro n
  induction n with
  | zero =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    have h1 : r 14 = 0 := BitVec.eq_of_toNat_eq h
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  | succ n ih =>
    intro s hp h
    obtain ⟨pc, r, v, fl, m⟩ := s
    cases hp
    simp only at h ⊢
    have h1 : ¬ r 14 = 0 := fun e => by rw [e] at h; simp at h
    have one : Reach arrFillR ⟨0x24, r, v, fl, m⟩ 0x24 fun u => u.r 14 = r 14 - 1 ∧ u.r 12 = r 12 + 1 ∧ u.r 13 = r 13 + 1 ∧ u.mem = st1 m (r 12) (m (r 13)) ∧ Keeps [12, 13, 14, 15] ⟨0x24, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 7 refine Go.next rfl (by walks [h1, low_byte]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine one.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := ih u pu (by rw [u1]; bv_omega)
    exact ⟨w, g, w1, by rw [w2, u2, u3, u4]; rfl, u5.trans w3⟩
/-- `arr-fill` on RISC-V does what `fillArr` says. -/
theorem arr_fill_rv (s : State) (hp : s.pc = 0) : Reach arrFillR s 64 fun u => u.mem = fillArr s.mem (s.r 10) (s.r 12) (s.r 11) ∧ Keeps [12, 13, 14, 15] s u := by
  obtain ⟨pc, r, v, fl, m⟩ := s
  cases hp
  unfold fillArr
  simp only
  cases h1 : (r 12).ult (wd m (r 10))
  · refine ⟨?_, ?_, ?_⟩
    rotate_left
    · walk [h1]
    exact ⟨rfl, rfl, by rest⟩
  · have a : Reach arrFillR ⟨0, r, v, fl, m⟩ 0x24 fun u => u.r 14 = (wd m (r 10) - 1 - r 12) * r 11 ∧ u.r 12 = r 10 + r 12 * r 11 + 8 + r 11 ∧ u.r 13 = r 10 + r 12 * r 11 + 8 ∧ u.mem = m ∧ Keeps [12, 13, 14, 15] ⟨0, r, v, fl, m⟩ u := by
      refine ⟨?_, ?_, ?_⟩
      rotate_left
      · iterate 9 refine Go.next rfl (by walks [h1, BitVec.add_comm (r 12 * r 11)]; rfl) ?_
        exact .refl _
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rest⟩
    refine a.trans fun u pu ⟨u1, u2, u3, u4, u5⟩ => ?_
    obtain ⟨w, g, w1, w2, w3⟩ := arrFillR_loop _ u pu rfl
    exact ⟨w, g, w1, by rw [w2, u1, u2, u3, u4]; rfl, u5.trans w3⟩

end Ki.Vec
