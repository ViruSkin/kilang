import Ki.Join.Sound
import Ki.Own.Sound
import Ki.Code.Heaps
/-!
# From the text to the processor

Three things are checked of a program: its types, regions and owners (`Ki.Own`), its machine code (`Ki.Code`), and that these two read the same text the same
way (`agree`). Here they are put together: what the processor does is what the program does with its cells.
-/
namespace Ki.Join
open Ki.Own (V St)
open Ki.Code (W Mem Stack State Ctx Entry To Faults Traps)

/-- What the machine does (σ: where it begins, m: the memory there without the stack), if the program comes to r. L: where the cells lie. -/
def Same (Λ : Lays) (L : Map) (Z : Site) (d : Nat) (C : Ctx) (b : Code.Fun) (args : List W) (out : Sh) (σ : State) (m : Mem) (r : Own.Res × St) : Prop :=
  match r with
  | (.ok v, s') => To C.code Z.k σ fun t =>
      ∃ L', Grow L L' ∧ (if out.word then Enc Λ L' out v (t.r 0) else v = .unit) ∧ t.pc = (Code.homeOf C.link σ).toNat ∧ t.r 4 = σ.r 4 + BitVec.ofInt 64 (Code.pad C.link) ∧ Code.Same t σ ∧
      (∃ m', Rep Λ Z L' d s'.mem m' ∧ ∀ x : W, ¬ (Z.k.lim ≤ x.toNat ∧ x.toNat < Z.k.top) → t.mem x = m' x) ∧
      ∀ x : W, ¬ (Z.k.lim ≤ x.toNat ∧ x.toNat < Z.k.top) → ¬ Z.A x.toNat → t.mem x = σ.mem x
  | (.stop, _) => Faults C.code Z.k σ ∨ Traps C.code Z.k σ ∨ GoesFun Z.k C.prog b args m .wrong
  | (.out, _) => True
  | _ => False

/-- The same without the types: of a program that is `gone` or `stuck` it says nothing. -/
theorem follows {Λ : Lays} {L : Map} {Z : Site} {P : Own.Prog} {World : Own.World} {F : Pairs} {C : Ctx} {h0 : Nat} (hC : Code.checkCode C = true) (hA : agree Λ Z.S F h0 P C.prog = true) (G : Z.Ok)
    {f g : Nat} {ps : List Sh} {out : Sh} {x : Nat} {b : Code.Fun} (hp : (f, g, ps, out, x) ∈ F) (hb : C.prog[g]? = some b) {s : St} {vs : List V} {ws w0 : List W} (hw0 : w0.length = 1 + x) {m : Mem} {σ : State}
    {d : Nat} (R : Rep Λ Z L d s.mem m) (E1 : Encs Λ L ps vs ws) (en : Entry C.link Z.k (C.entry g) b (w0 ++ ws) σ m) (n : Nat) (θ : List Nat)
    (h1 : (Own.run P World n d s f θ vs).1 ≠ .stuck) (h2 : (Own.run P World n d s f θ vs).1 ≠ .gone) : Same Λ L Z d C b (w0 ++ ws) out σ m (Own.run P World n d s f θ vs) := by
  have A := agree_right (World := World) hA G hp hb R E1 hw0 n θ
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
  generalize Own.run P World n d s f θ vs = z at A h1 h2
  obtain ⟨r, s'⟩ := z
  cases r with
  | ok v =>
    obtain ⟨L', ws', m', gr, ⟨f0, hf⟩, hv, R', M⟩ := A
    have := run f0
    rw [hf f0 (Nat.le_refl _)] at this
    refine this.imp id fun ⟨t, h1, _, h2, h3, h4, _, _, h5, _, _, h6, _⟩ => ⟨t, h1, L', gr, ?_, h2, h3, h4, ⟨m', R', h6⟩, fun x hx hc => ?_⟩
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
  | stuck => exact h1 rfl
  | gone => exact h2 rfl
  | _ => exact A

/-- **One theorem from the text to the processor.** The types, regions and owners of the program are right (`hT`), its machine code is confirmed (`hC`), and the two readings
agree (`hA`). The machine is at the entry of function g of the code, with the words of the values vs in its registers; memory says what the cells of the program say (`Rep`),
and the cells and the values are such as the types tell (`I`). The program, that is function f of the text called with vs, comes to a value: then the machine, if its stack does
not run out (`To`), comes back with the word of that value; memory says what the cells say now; and no byte has changed outside the addresses at which may be written (`Z.A`) and
the stack. The program stops: the machine stops the program too, or a check that `kic` left out would have failed (that this does not happen is what `ki-check` with the list
shows). There is no third way: the program never takes one thing for another and never uses what is there no more. -/
theorem joined {Λ : Lays} {L : Map} {Z : Site} {P : Own.Prog} {World : Own.World} {F : Pairs} {C : Ctx} {h0 : Nat} (hT : P.check = true) (hW : World.Good P) (hC : Code.checkCode C = true)
    (hA : agree Λ Z.S F h0 P C.prog = true) (G : Z.Ok) {f g : Nat} {ps : List Sh} {out : Sh} {x : Nat} {b : Code.Fun} (hp : (f, g, ps, out, x) ∈ F) (hb : C.prog[g]? = some b) {a : Own.Fn} (hf : P.fns[f]? = some a)
    {s : St} {vs : List V} {ws w0 : List W} (hw0 : w0.length = 1 + x) {m : Mem} {σ : State} {d : Nat} {θ : List Nat} (hr : θ.length = a.sig.rn) (hθ : ∀ r ∈ θ, r ≤ d)
    (ho : ∀ r r', (r, r') ∈ a.sig.outl → Own.rg θ r ≤ Own.rg θ r') (hl : vs.length = a.sig.ps.length) {κ : Type} {K : κ → Option Own.Sl} (hK : Own.Marks d K) {H : Own.Gh}
    (I : let _ : Own.Fz := Own.Fz.none; Own.Inv P d (Own.Fr ((a.sig.ps.map (Own.T.sub θ)).zip vs) K) s.mem H)
    (R : Rep Λ Z L d s.mem m) (E1 : Encs Λ L ps vs ws) (en : Entry C.link Z.k (C.entry g) b (w0 ++ ws) σ m) (n : Nat) :
    Same Λ L Z d C b (w0 ++ ws) out σ m (Own.run P World n d s f θ vs) := by
  let _ : Own.Fz := Own.Fz.none
  obtain ⟨_, _, T⟩ := (Own.all_ok hW (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h) hT n).2.2 K d s f θ vs a H hf hr hθ ho hl hK I
  exact follows hC hA G hp hb hw0 R E1 en n θ (fun e => by rw [e] at T; exact T) (fun e => by rw [e] at T; exact T)

end Ki.Join
