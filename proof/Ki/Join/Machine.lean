import Ki.Join.Sound
import Ki.Code.Heaps
/-!
# From the text to the processor

Three things are checked of a program: its types, regions and owners (`Ki.Own`), its machine code (`Ki.Code`), and that these two read the same text the same
way (`agree`). Here they are put together: what the processor does is what the program does with its cells.
-/
namespace Ki.Join
open Ki.Own (V St)
open Ki.Code (W Mem Stack State Ctx Entry To Faults Traps)

/-- **One theorem from the text to the processor.** The machine is at the entry of function g of the code, with the words of the values vs in its registers, and memory
says what the cells of the program say (`Rep`). The program, that is function f of the text called with vs, comes to a value: then the machine, if its stack does not run
out (`To`), comes back with the word of that value; memory says what the cells say now; and no byte has changed outside the cells and the stack. The program
stops: the machine stops the program too, or a check that `kic` left out would have failed (that this does not happen is what `ki-check` with the list shows).
There is no third way: the program never takes one thing for another and never uses what is there no more. -/
theorem joined {Λ : Lays} {L : Map} {k : Stack} {D : Nat} {P : Own.Prog} {World : Own.World} {F : Pairs} {C : Ctx} {h0 : Nat} (hC : Code.checkCode C = true) (hA : agree Λ F h0 P C.prog = true) (G : Laid Λ L k)
    {f g : Nat} {ps : List Sh} {out : Sh} {x : Nat} {b : Code.Fun} (hp : (f, g, ps, out, x) ∈ F) (hb : C.prog[g]? = some b) {s : St} {vs : List V} {ws : List W} {w0 : List W} (hw0 : w0.length = 1 + x) {m : Mem} {σ : State}
    (R : Rep Λ L D s.mem m) (E1 : Encs Λ L ps vs ws) (en : Entry C.link k (C.entry g) b (w0 ++ ws) σ m) (n : Nat) {d : Nat} (hd : D ≤ d) (θ : List Nat) :
    match Own.run P World n d s f θ vs with
    | (.ok v, s') => To C.code k σ fun t =>
        (if out.word then Enc Λ L out v (t.r 0) else v = .unit) ∧ t.pc = (Code.homeOf C.link σ).toNat ∧ t.r 4 = σ.r 4 + BitVec.ofInt 64 (Code.pad C.link) ∧ Code.Same t σ ∧
        (∃ m', Rep Λ L D s'.mem m' ∧ ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → t.mem x = m' x) ∧
        ∀ x : W, ¬ (k.lim ≤ x.toNat ∧ x.toNat < k.top) → (∀ c l, L c = some l → ¬ (l.base ≤ x.toNat ∧ x.toNat < l.base + l.size Λ)) → t.mem x = σ.mem x
    | (.stop, _) => Faults C.code k σ ∨ Traps C.code k σ ∨ GoesFun k C.prog b (w0 ++ ws) m .wrong
    | (.out, _) => True
    | _ => False := by
  have A := agree_right (World := World) hA G hp hb R E1 hw0 n hd θ
  have run := Code.code_right hC hb en
  have hh : b.heap = true → 0 < x := by
    simp only [agree, Bool.and_eq_true, List.all_eq_true] at hA
    have := hA.2 _ hp
    simp only [agree1, hb] at this
    split at this <;> try simp at this
    rename_i e; simp at e; subst e
    intro ht; rcases this.1.2.2.2.2.2.2.1 with h | h
    · simp [ht] at h
    · exact h
  generalize Own.run P World n d s f θ vs = z at A
  obtain ⟨r, s'⟩ := z
  cases r with
  | ok v =>
    obtain ⟨ws', m', ⟨f0, hf⟩, hv, R', M⟩ := A
    have := run f0
    rw [hf f0 (Nat.le_refl _)] at this
    refine this.imp id fun ⟨t, h1, _, h2, h3, h4, _, _, h5, _, _, h6, _⟩ => ⟨t, h1, ?_, h2, h3, h4, ⟨m', R', h6⟩, fun x hx hc => ?_⟩
    · split at hv
      · rename_i ho; rw [ite_eq_left ho]
        obtain ⟨w, r', rfl, hl, hw⟩ := hv
        have := h5 0 w rfl
        rw [Code.outPlace, ite_eq_right (by rintro ⟨a, b⟩; have := hh a; simp only [List.length_cons] at b; omega)] at this
        rw [this]; exact hw
      · rename_i ho; rw [ite_eq_right ho]; exact hv
    · rw [h6 x hx, M.out x hc, en.out x hx]
  | stop =>
    rcases A with ⟨f0, hf⟩ | h
    · have := run f0
      rw [hf f0 (Nat.le_refl _)] at this
      rcases this with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr h)
  | out => trivial
  | _ => exact False.elim A

end Ki.Join
