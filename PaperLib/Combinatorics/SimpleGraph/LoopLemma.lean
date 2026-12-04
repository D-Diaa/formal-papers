module

public import PaperLib.Combinatorics.SimpleGraph.Polymorphism

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Taylor Terms, Absorbing Subalgebras, and the Symmetric Graph Loop Lemma

This module develops three foundational results of finite universal algebra and graph homomorphism
theory under standard Lean axioms:

1. **Taylor's Theorem (1977)** for finite idempotent graph polymorphism clones: if the idempotent
   polymorphism algebra `(V, IdemPol(G))` of a finite simple graph `G` has no two-element
   projection quotient of a subalgebra (`¬ HasTwoProjFactor G`), then `G` admits an idempotent
   Taylor polymorphism.
2. **Barto–Kozik Absorption Theorem (2012)** for symmetric connected non-bipartite graphs: if a
   finite connected simple graph `G` containing a triangle admits a Taylor polymorphism, then
   `(V, IdemPol(G))` has a proper absorbing subalgebra.
3. **Minimal-Triangle Factor Theorem (Symmetric Loop Lemma)**: if `G` is a finite connected simple
   graph containing a triangle in which every edge lies in a triangle and every proper subalgebra
   of `(V, IdemPol(G))` induces a bipartite subgraph, then `(V, IdemPol(G))` has no proper
   absorbing subalgebra and hence admits a two-element projection factor (`HasTwoProjFactor G`).

## Main definitions

* `PaperLib.SimpleGraph.IsSubalgebra`: closure of a vertex subset under all positive-arity
  idempotent polymorphisms of a simple graph.
* `PaperLib.SimpleGraph.IsTaylorOp`: an idempotent operation satisfying a two-variable Taylor
  identity at every coordinate.
* `PaperLib.SimpleGraph.Absorbs`: absorption `B ◁ A` witnessed by a positive-arity idempotent
  graph polymorphism.
* `PaperLib.SimpleGraph.HasTwoProjFactor`: existence of a subalgebra `B` admitting a surjective
  homomorphism onto the two-element projection algebra.

## Main results

* `PaperLib.SimpleGraph.exists_taylorOp_of_not_hasTwoProjFactor`: Taylor's theorem for finite
  graph polymorphism clones.
* `PaperLib.SimpleGraph.exists_proper_absorbing_of_fullRow`: full-row absorption dichotomy from a
  Taylor polymorphism.
* `PaperLib.SimpleGraph.exists_proper_absorbing_of_symmetric_linked`: Barto–Kozik absorption
  theorem for finite connected triangle-containing simple graphs.
* `PaperLib.SimpleGraph.not_exists_proper_absorbing_of_minimal_triangle`: absence of proper
  absorbing subalgebras in minimal triangle-containing graphs via shifted odd walks.
* `PaperLib.SimpleGraph.hasTwoProjFactor_of_minimal_triangle`: every minimal triangle-containing
  graph admits a two-element projection factor.

## References

* W. Taylor, *Varieties obeying homotopy laws*, Canad. J. Math. **29**(3) (1977), 498–527.
  DOI: `10.4153/CJM-1977-054-9`.
* L. Barto, M. Kozik, *Absorbing subalgebras, cyclic terms, and the constraint satisfaction
  problem*, Log. Methods Comput. Sci. **8**(1:07) (2012), 1–27.
  DOI: `10.2168/LMCS-8(1:7)2012`.
-/

public section

namespace PaperLib

namespace SimpleGraph

open Rel

variable {V : Type*}

/-! ### Core universal-algebraic predicates for idempotent graph polymorphisms -/

/-- A vertex subset `S ⊆ V` is a **subalgebra** of `(V, IdemPol(G))` if it is closed under every
positive-arity idempotent polymorphism of `G`. -/
@[expose] def IsSubalgebra (G : _root_.SimpleGraph V) (S : Set V) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
    Cslib.Logic.IsPolymorphism f (edgeRel G) → IsIdempotent f →
    ∀ x : Fin m → V, (∀ i, x i ∈ S) → f x ∈ S

/-- An operation `t : (Fin k → V) → V` is a **Taylor operation** if it is idempotent and for every
coordinate `i : Fin k` there exist two-variable patterns `u, v : Fin k → Bool` differing at `i`
such that `t(u[x, y]) = t(v[x, y])` for all `x, y : V`. -/
@[expose] def IsTaylorOp {k : ℕ} (t : (Fin k → V) → V) : Prop :=
  IsIdempotent t ∧
    ∀ i : Fin k, ∃ u v : Fin k → Bool,
      u i = false ∧ v i = true ∧
      ∀ x y : V, t (fun j => if u j then y else x) = t (fun j => if v j then y else x)

/-- A subalgebra `B ⊆ A` **absorbs** `A` (in `IdemPol(G)`) if there is a positive-arity idempotent
polymorphism `q` of `G` landing in `B` whenever at most one argument lies in `A` and all other
arguments lie in `B`. -/
@[expose] def Absorbs (G : _root_.SimpleGraph V) (B A : Set V) : Prop :=
  B ⊆ A ∧ IsSubalgebra G B ∧
    ∃ (k : ℕ) (_ : 0 < k) (q : (Fin k → V) → V),
      Cslib.Logic.IsPolymorphism q (edgeRel G) ∧ IsIdempotent q ∧
      ∀ (i : Fin k) (x : Fin k → V), x i ∈ A → (∀ j, j ≠ i → x j ∈ B) → q x ∈ B

/-- `(V, IdemPol(G))` has a **two-element projection factor** (`2 ∈ HS(V, IdemPol(G))`) if some
subalgebra `B` admits a surjection `φ : B → Bool` on which every positive-arity idempotent
polymorphism of `G` acts as a coordinate projection. -/
@[expose] def HasTwoProjFactor (G : _root_.SimpleGraph V) : Prop :=
  ∃ (B : Set V) (φ : V → Bool),
    IsSubalgebra G B ∧ (∃ b₀ ∈ B, φ b₀ = false) ∧ (∃ b₁ ∈ B, φ b₁ = true) ∧
    ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism f (edgeRel G) → IsIdempotent f →
      ∃ i : Fin m, ∀ x : Fin m → V, (∀ j, x j ∈ B) → φ (f x) = φ (x i)

/-- The full vertex set is always a subalgebra. -/
@[simp] theorem isSubalgebra_univ (G : _root_.SimpleGraph V) : IsSubalgebra G Set.univ :=
  fun _ _ _ _ _ _ _ => Set.mem_univ _

/-- The empty set is always a subalgebra. -/
@[simp] theorem isSubalgebra_empty (G : _root_.SimpleGraph V) : IsSubalgebra G ∅ :=
  fun _ hm _ _ _ _ hx => False.elim (hx ⟨0, hm⟩)

/-- Every singleton vertex set is a subalgebra by idempotence. -/
@[simp] theorem isSubalgebra_singleton (G : _root_.SimpleGraph V) (a : V) :
    IsSubalgebra G {a} := by
  intro _ _ f _ hidem x hx
  have hEq : x = fun _ => a := funext fun i => hx i
  rw [hEq, hidem a]
  rfl

/-- Every subalgebra absorbs itself (witnessed by the unary identity projection). -/
@[simp] theorem absorbs_self (G : _root_.SimpleGraph V) {A : Set V} (hA : IsSubalgebra G A) :
    Absorbs G A A :=
  ⟨Set.Subset.rfl, hA, 1, Nat.one_pos, fun x => x 0, Cslib.Logic.isPolymorphism_projection 0 _,
    fun _ => rfl, fun i x hx _ => by simpa [Fin.eq_zero i] using hx⟩

/-- The intersection of two subalgebras is a subalgebra. -/
theorem isSubalgebra_inter {G : _root_.SimpleGraph V} {S T : Set V}
    (hS : IsSubalgebra G S) (hT : IsSubalgebra G T) : IsSubalgebra G (S ∩ T) :=
  fun m hm f hf hidem x hx =>
    ⟨hS m hm f hf hidem x (fun i => (hx i).1), hT m hm f hf hidem x (fun i => (hx i).2)⟩

/-! ### Section 1: Taylor's Theorem for finite idempotent graph polymorphism clones -/

section Taylor

/-- Two-variable term trees over a finite signature `ar : Fin s → ℕ`. -/
private inductive Term2 {s : ℕ} (ar : Fin s → ℕ) : Type
  | var : Bool → Term2 ar
  | app (o : Fin s) (args : Fin (ar o) → Term2 ar) : Term2 ar

/-- Evaluate a two-variable term tree in an algebra `(V, op)`. -/
private def evalTerm2 {s : ℕ} {ar : Fin s → ℕ}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V) : Term2 ar → V → V → V
  | .var false, x, _ => x
  | .var true, _, y => y
  | .app o args, x, y => op o (fun i => evalTerm2 op (args i) x y)

/-- Evaluate a two-variable term tree in the two-element projection algebra determined by `ξ`. -/
private def projTerm2 {s : ℕ} {ar : Fin s → ℕ}
    (ξ : ∀ o : Fin s, Fin (ar o)) : Term2 ar → Bool
  | .var b => b
  | .app o args => projTerm2 ξ (args (ξ o))

/-- Height (operation nesting depth) of a two-variable term tree. -/
private def depthTerm2 {s : ℕ} {ar : Fin s → ℕ} : Term2 ar → ℕ
  | .var _ => 0
  | .app o args => 1 + Finset.univ.sup (fun i : Fin (ar o) => depthTerm2 (args i))

private lemma depthTerm2_arg_lt {s : ℕ} {ar : Fin s → ℕ} {o : Fin s}
    (args : Fin (ar o) → Term2 ar) (i : Fin (ar o)) :
    depthTerm2 (args i) < depthTerm2 (.app o args) := by
  have hle : depthTerm2 (args i) ≤ Finset.univ.sup (fun j => depthTerm2 (args j)) :=
    Finset.le_sup (f := fun j => depthTerm2 (args j)) (Finset.mem_univ i)
  simp only [depthTerm2]
  omega

/-- Non-dependent `Fin.cons` specialization for tuples into `V`. -/
private abbrev vcons {n : ℕ} (a : V) (r : Fin n → V) : Fin (n + 1) → V :=
  Fin.cons (α := fun _ => V) a r

/-- For an idempotent algebra `(V, op)`, if a subalgebra of a finite power `V^n` maps onto the
two-element projection algebra determined by `ξ`, then a subalgebra of `V` itself already does. -/
private lemma exists_single_projFactor_of_pow {s : ℕ} {ar : Fin s → ℕ}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V)
    (hidem : ∀ o, IsIdempotent (op o)) (ξ : ∀ o : Fin s, Fin (ar o)) :
    ∀ (n : ℕ) (R : Set (Fin n → V)) (ψ : (Fin n → V) → Bool),
      (∀ o (xs : Fin (ar o) → Fin n → V), (∀ j, xs j ∈ R) →
        (fun r => op o (fun j => xs j r)) ∈ R) →
      (∃ u ∈ R, ψ u = false) → (∃ v ∈ R, ψ v = true) →
      (∀ o (xs : Fin (ar o) → Fin n → V), (∀ j, xs j ∈ R) →
        ψ (fun r => op o (fun j => xs j r)) = ψ (xs (ξ o))) →
      ∃ (B : Set V) (φ : V → Bool),
        (∀ o (x : Fin (ar o) → V), (∀ j, x j ∈ B) → op o x ∈ B) ∧
        (∃ b₀ ∈ B, φ b₀ = false) ∧ (∃ b₁ ∈ B, φ b₁ = true) ∧
        (∀ o (x : Fin (ar o) → V), (∀ j, x j ∈ B) → φ (op o x) = φ (x (ξ o)))
  | 0, _, _, _, ⟨u, _, hu⟩, ⟨v, _, hv⟩, _ => by
    rw [Subsingleton.elim u v, hv] at hu
    exact (Bool.false_ne_true hu.symm).elim
  | n + 1, R, ψ, hclosed, ⟨u, huR, huψ⟩, ⟨v, hvR, hvψ⟩, hhom => by
    classical
    by_cases hfib : ∃ a : V, (∃ r₀ : Fin n → V, vcons a r₀ ∈ R ∧ ψ (vcons a r₀) = false) ∧
        (∃ r₁ : Fin n → V, vcons a r₁ ∈ R ∧ ψ (vcons a r₁) = true)
    · rcases hfib with ⟨a, ⟨r₀, hr₀R, hr₀ψ⟩, ⟨r₁, hr₁R, hr₁ψ⟩⟩
      let R' : Set (Fin n → V) := {r | vcons a r ∈ R}
      let ψ' : (Fin n → V) → Bool := fun r => ψ (vcons a r)
      have hcons_op : ∀ o (xs : Fin (ar o) → Fin n → V),
          vcons a (fun r => op o (fun j => xs j r)) = fun r => op o (fun j => vcons a (xs j) r) :=
        fun o xs => funext fun r =>
          Fin.cases (by simp [vcons, hidem o a]) (fun i => by simp [vcons]) r
      refine exists_single_projFactor_of_pow op hidem ξ n R' ψ'
        (fun o xs hxs => by change vcons a _ ∈ R; rw [hcons_op]; exact hclosed o _ hxs)
        ⟨r₀, hr₀R, hr₀ψ⟩ ⟨r₁, hr₁R, hr₁ψ⟩
        (fun o xs hxs => by change ψ (vcons a _) = _; rw [hcons_op]; exact hhom o _ hxs)
    · have hconst : ∀ a : V, ∀ r₁ r₂ : Fin n → V,
          vcons a r₁ ∈ R → vcons a r₂ ∈ R → ψ (vcons a r₁) = ψ (vcons a r₂) := by
        intro a r₁ r₂ h₁ h₂
        by_contra hne
        apply hfib
        cases hb₁ : ψ (vcons a r₁) <;> cases hb₂ : ψ (vcons a r₂)
        · exact (hne (hb₁.trans hb₂.symm)).elim
        · exact ⟨a, ⟨r₁, h₁, hb₁⟩, ⟨r₂, h₂, hb₂⟩⟩
        · exact ⟨a, ⟨r₂, h₂, hb₂⟩, ⟨r₁, h₁, hb₁⟩⟩
        · exact (hne (hb₁.trans hb₂.symm)).elim
      let B : Set V := {a | ∃ r : Fin n → V, vcons a r ∈ R}
      let φ : V → Bool := fun a =>
        if h : ∃ r : Fin n → V, vcons a r ∈ R then ψ (vcons a h.choose) else false
      have hφ_eq : ∀ {a : V} {r : Fin n → V}, vcons a r ∈ R → φ a = ψ (vcons a r) := by
        intro a r hr
        have hex : ∃ r' : Fin n → V, vcons a r' ∈ R := ⟨r, hr⟩
        simp only [φ, hex, ↓reduceDIte]
        exact hconst a hex.choose r hex.choose_spec hr
      have hcons_eta : ∀ x : Fin (n + 1) → V, vcons (x 0) (Fin.tail x) = x := Fin.cons_self_tail
      have hcons_mat : ∀ o (x : Fin (ar o) → V) (rs : Fin (ar o) → Fin n → V),
          vcons (op o x) (fun i => op o (fun j => rs j i)) =
            fun r => op o (fun j => vcons (x j) (rs j) r) := fun o x rs =>
        funext fun r => Fin.cases (by simp [vcons]) (fun i => by simp [vcons]) r
      refine ⟨B, φ, ?_, ?_, ?_, ?_⟩
      · intro o x hx
        choose rs hrs using hx
        exact ⟨fun i => op o (fun j => rs j i), by rw [hcons_mat]; exact hclosed o _ hrs⟩
      · have hu' : vcons (u 0) (Fin.tail u) ∈ R := by rwa [hcons_eta]
        exact ⟨u 0, ⟨Fin.tail u, hu'⟩, (hφ_eq hu').trans (by rwa [hcons_eta])⟩
      · have hv' : vcons (v 0) (Fin.tail v) ∈ R := by rwa [hcons_eta]
        exact ⟨v 0, ⟨Fin.tail v, hv'⟩, (hφ_eq hv').trans (by rwa [hcons_eta])⟩
      · intro o x hx
        choose rs hrs using hx
        have hmem : vcons (op o x) (fun i => op o (fun j => rs j i)) ∈ R := by
          rw [hcons_mat]; exact hclosed o _ hrs
        rw [hφ_eq hmem, hcons_mat, hhom o _ hrs, ← hφ_eq (hrs (ξ o))]

/-- Prefix star-composition over the first `r` basic operations, indexed uniformly on `Ω`. -/
private def starPrefix {s : ℕ} {ar : Fin s → ℕ}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V) :
    (r : ℕ) → r ≤ s → (∀ o : Fin s, Fin (ar o)) → ((∀ o : Fin s, Fin (ar o)) → V) → V
  | 0, _, ξ₀, g => g ξ₀
  | r + 1, hr, ξ₀, g =>
    let o : Fin s := ⟨r, hr⟩
    op o (fun c => starPrefix op r (Nat.le_of_succ_le hr) (Function.update ξ₀ o c) g)

private lemma starPrefix_isIdemPol {s : ℕ} {ar : Fin s → ℕ} {G : _root_.SimpleGraph V}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V)
    (hpol : ∀ o, Cslib.Logic.IsPolymorphism (op o) (edgeRel G))
    (hidem : ∀ o, IsIdempotent (op o)) :
    ∀ (r : ℕ) (hr : r ≤ s) (ξ₀ : ∀ o : Fin s, Fin (ar o)),
      Cslib.Logic.IsPolymorphism (starPrefix op r hr ξ₀) (edgeRel G) ∧
      IsIdempotent (starPrefix op r hr ξ₀)
  | 0, _, ξ₀ =>
    ⟨(isPolymorphism_edgeRel_iff G _).mpr (fun _ _ hab => hab ξ₀), fun _ => rfl⟩
  | r + 1, hr, ξ₀ => by
    let o : Fin s := ⟨r, hr⟩
    have ih := fun c => starPrefix_isIdemPol op hpol hidem r (Nat.le_of_succ_le hr)
      (Function.update ξ₀ o c)
    refine ⟨(isPolymorphism_edgeRel_iff G _).mpr fun a b hab => ?_, fun x => ?_⟩
    · exact (isPolymorphism_edgeRel_iff G (op o)).mp (hpol o) _ _ fun c =>
        (isPolymorphism_edgeRel_iff G _).mp (ih c).1 a b hab
    · simp only [starPrefix]
      have hEq : (fun c => starPrefix op r (Nat.le_of_succ_le hr)
          (Function.update ξ₀ o c) (fun _ => x)) = fun _ => x := by
        funext c
        exact (ih c).2 x
      rw [hEq, hidem o x]

private lemma starPrefix_recover {s : ℕ} {ar : Fin s → ℕ}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V)
    (hidem : ∀ o, IsIdempotent (op o))
    (o₀ : Fin s) (args : Fin (ar o₀) → V) :
    ∀ (r : ℕ) (hr : r ≤ s) (ξ₀ : ∀ o : Fin s, Fin (ar o)),
      starPrefix op r hr ξ₀ (fun ξ => args (ξ o₀)) =
        if o₀.val < r then op o₀ args else args (ξ₀ o₀)
  | 0, _, ξ₀ => by simp [starPrefix]
  | r + 1, hr, ξ₀ => by
    let o : Fin s := ⟨r, hr⟩
    simp only [starPrefix]
    by_cases hlt : o₀.val < r
    · have hlt' : o₀.val < r + 1 := Nat.lt_succ_of_lt hlt
      simp only [hlt', ↓reduceIte]
      have hEq : (fun c => starPrefix op r (Nat.le_of_succ_le hr)
          (Function.update ξ₀ o c) (fun ξ => args (ξ o₀))) = fun _ => op o₀ args := by
        funext c
        rw [starPrefix_recover op hidem o₀ args r (Nat.le_of_succ_le hr)]
        simp [hlt]
      rw [hEq, hidem o]
    · by_cases heq : o₀.val = r
      · have hlt' : o₀.val < r + 1 := by omega
        have ho : o = o₀ := Fin.ext heq.symm
        subst ho
        simp only [hlt', ↓reduceIte]
        have hEq : (fun c => starPrefix op r (Nat.le_of_succ_le hr)
            (Function.update ξ₀ o c) (fun ξ => args (ξ o))) = args := by
          funext c
          rw [starPrefix_recover op hidem o args r (Nat.le_of_succ_le hr)]
          simp [hlt]
        rw [hEq]
      · have hnot' : ¬ o₀.val < r + 1 := by omega
        have hne : o₀ ≠ o := fun h => heq (congrArg Fin.val h)
        simp only [hnot', ↓reduceIte]
        have hEq : (fun c => starPrefix op r (Nat.le_of_succ_le hr)
            (Function.update ξ₀ o c) (fun ξ => args (ξ o₀))) = fun _ => args (ξ₀ o₀) := by
          funext c
          rw [starPrefix_recover op hidem o₀ args r (Nat.le_of_succ_le hr)]
          simp [hlt, Function.update_of_ne hne]
        rw [hEq, hidem o]

/-- Iterated star-power `F^{*L}` of an operation `F : (Ω → V) → V`. -/
private def iterStar {Ω : Type*} (F : (Ω → V) → V) : (L : ℕ) → ((Fin L → Ω) → V) → V
  | 0, g => g Fin.elim0
  | L + 1, g => F (fun ξ => iterStar F L (fun w => g (Fin.cons ξ w)))

private lemma iterStar_isIdemPol {Ω : Type*} {G : _root_.SimpleGraph V}
    (F : (Ω → V) → V) (hF_pol : Cslib.Logic.IsPolymorphism F (edgeRel G))
    (hF_idem : IsIdempotent F) :
    ∀ L : ℕ, Cslib.Logic.IsPolymorphism (iterStar F L) (edgeRel G) ∧
      IsIdempotent (iterStar F L)
  | 0 => ⟨(isPolymorphism_edgeRel_iff G _).mpr (fun _ _ hab => hab Fin.elim0), fun _ => rfl⟩
  | L + 1 => by
    have ih := iterStar_isIdemPol F hF_pol hF_idem L
    refine ⟨(isPolymorphism_edgeRel_iff G _).mpr fun a b hab => ?_, fun x => ?_⟩
    · exact (isPolymorphism_edgeRel_iff G F).mp hF_pol _ _ fun ξ =>
        (isPolymorphism_edgeRel_iff G _).mp ih.1 _ _ fun w => hab (Fin.cons ξ w)
    · simp only [iterStar]
      have hEq : (fun _ : Ω => iterStar F L (fun _ => x)) = fun _ => x := by
        funext _
        exact ih.2 x
      rw [hEq, hF_idem x]

private lemma iterStar_const_eq {Ω : Type*} (F : (Ω → V) → V) (hF_idem : IsIdempotent F) :
    ∀ (L : ℕ) (a : V), iterStar F L (fun _ => a) = a
  | 0, _ => rfl
  | L + 1, a => by
    simp only [iterStar]
    have : (fun _ : Ω => iterStar F L (fun _ => a)) = fun _ => a := by
      funext _; exact iterStar_const_eq F hF_idem L a
    rw [this, hF_idem]

/-- Realize a two-variable term tree `t` as a Boolean variable pattern on `Fin L → Ω`, placing
operation layers only at coordinates in `active ⊆ Fin L`. -/
private noncomputable def embedTerm {s : ℕ} {ar : Fin s → ℕ} :
    (L : ℕ) → Finset (Fin L) → Term2 ar → (Fin L → ∀ o : Fin s, Fin (ar o)) → Bool
  | 0, _, .var b, _ => b
  | 0, _, .app _ _, _ => false
  | L + 1, active, t, w =>
    let active' : Finset (Fin L) := active.preimage Fin.succ (Fin.succ_injective L).injOn
    if (0 : Fin (L + 1)) ∈ active then
      match t with
      | .var b => b
      | .app o args => embedTerm L active' (args (w 0 o)) (w ∘ Fin.succ)
    else
      embedTerm L active' t (w ∘ Fin.succ)

private lemma card_preimage_succ_of_mem {L : ℕ} {active : Finset (Fin (L + 1))}
    (h0 : (0 : Fin (L + 1)) ∈ active) :
    (active.preimage Fin.succ (Fin.succ_injective L).injOn).card + 1 = active.card := by
  have hunion : insert (0 : Fin (L + 1))
      ((active.preimage Fin.succ (Fin.succ_injective L).injOn).image Fin.succ) = active := by
    ext x
    refine Fin.cases (by simp [h0]) (fun i => by simp) x
  conv_rhs => rw [← hunion]
  rw [Finset.card_insert_of_notMem (by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact Fin.succ_ne_zero i hi),
    Finset.card_image_of_injective _ (Fin.succ_injective L)]

private lemma card_preimage_succ_of_notMem {L : ℕ} {active : Finset (Fin (L + 1))}
    (h0 : (0 : Fin (L + 1)) ∉ active) :
    (active.preimage Fin.succ (Fin.succ_injective L).injOn).card = active.card := by
  have himg : (active.preimage Fin.succ (Fin.succ_injective L).injOn).image Fin.succ = active := by
    ext x
    refine Fin.cases (by simp [h0]) (fun i => by simp) x
  conv_rhs => rw [← himg]
  rw [Finset.card_image_of_injective _ (Fin.succ_injective L)]

private lemma iterStar_embedTerm {s : ℕ} {ar : Fin s → ℕ}
    (op : ∀ o : Fin s, (Fin (ar o) → V) → V)
    (F : ((∀ o : Fin s, Fin (ar o)) → V) → V)
    (hF_idem : IsIdempotent F)
    (hF_rec : ∀ (o : Fin s) (args : Fin (ar o) → V), F (fun ξ => args (ξ o)) = op o args)
    (x y : V) :
    ∀ (L : ℕ) (active : Finset (Fin L)) (t : Term2 ar), depthTerm2 t ≤ active.card →
      iterStar F L (fun w => if embedTerm L active t w then y else x) = evalTerm2 op t x y
  | 0, active, .var false, _ => rfl
  | 0, active, .var true, _ => rfl
  | 0, active, .app _ _, hdepth => by
    have hcard : active.card = 0 := by simp [Finset.eq_empty_of_isEmpty active]
    simp only [depthTerm2] at hdepth; omega
  | L + 1, active, t, hdepth => by
    let active' := active.preimage Fin.succ (Fin.succ_injective L).injOn
    simp only [iterStar]
    by_cases h0 : (0 : Fin (L + 1)) ∈ active
    · have hcard : active'.card + 1 = active.card := card_preimage_succ_of_mem h0
      cases t with
      | var b =>
        have hEq : (fun ξ => iterStar F L (fun w =>
            if embedTerm (L + 1) active (.var b) (Fin.cons ξ w) then y else x)) =
            fun _ => evalTerm2 op (.var b) x y := by
          funext ξ
          cases b <;> simp only [embedTerm, h0, ↓reduceIte, evalTerm2, Bool.false_eq_true]
          · exact iterStar_const_eq F hF_idem L x
          · exact iterStar_const_eq F hF_idem L y
        rw [hEq, hF_idem]
      | app o args =>
        have hEq : (fun ξ => iterStar F L (fun w =>
            if embedTerm (L + 1) active (.app o args) (Fin.cons ξ w) then y else x)) =
            fun ξ => evalTerm2 op (args (ξ o)) x y := by
          funext ξ
          simp only [embedTerm, h0, ↓reduceIte, Fin.cons_zero, Fin.cons_comp_succ]
          have hd : depthTerm2 (args (ξ o)) ≤ active'.card := by
            have := depthTerm2_arg_lt args (ξ o); omega
          exact iterStar_embedTerm op F hF_idem hF_rec x y L active' (args (ξ o)) hd
        rw [hEq, hF_rec o (fun c => evalTerm2 op (args c) x y)]
        rfl
    · have hcard : active'.card = active.card := card_preimage_succ_of_notMem h0
      have hEq : (fun ξ => iterStar F L (fun w =>
          if embedTerm (L + 1) active t (Fin.cons ξ w) then y else x)) =
          fun _ => evalTerm2 op t x y := by
        funext ξ
        simp only [embedTerm, h0, ↓reduceIte, Fin.cons_comp_succ]
        exact iterStar_embedTerm op F hF_idem hF_rec x y L active' t (by omega)
      rw [hEq, hF_idem]

private lemma embedTerm_eq_projTerm2 {s : ℕ} {ar : Fin s → ℕ}
    (ξ₀ : ∀ o : Fin s, Fin (ar o)) :
    ∀ (L : ℕ) (active : Finset (Fin L)) (t : Term2 ar), depthTerm2 t ≤ active.card →
      ∀ (w : Fin L → ∀ o : Fin s, Fin (ar o)), (∀ l ∈ active, w l = ξ₀) →
      embedTerm L active t w = projTerm2 ξ₀ t
  | 0, _, .var b, _, _, _ => rfl
  | 0, active, .app _ _, hdepth, _, _ => by
    have hcard : active.card = 0 := by simp [Finset.eq_empty_of_isEmpty active]
    simp only [depthTerm2] at hdepth; omega
  | L + 1, active, t, hdepth, w, hw => by
    let active' := active.preimage Fin.succ (Fin.succ_injective L).injOn
    have hw' : ∀ l ∈ active', (w ∘ Fin.succ) l = ξ₀ := fun l hl =>
      hw l.succ (Finset.mem_preimage.mp hl)
    by_cases h0 : (0 : Fin (L + 1)) ∈ active
    · have hcard : active'.card + 1 = active.card := card_preimage_succ_of_mem h0
      have hw0 : w 0 = ξ₀ := hw 0 h0
      cases t with
      | var b => simp [embedTerm, h0, projTerm2]
      | app o args =>
        simp only [embedTerm, h0, ↓reduceIte, hw0, projTerm2]
        have hd : depthTerm2 (args (ξ₀ o)) ≤ active'.card := by
          have := depthTerm2_arg_lt args (ξ₀ o); omega
        exact embedTerm_eq_projTerm2 ξ₀ L active' (args (ξ₀ o)) hd (w ∘ Fin.succ) hw'
    · have hcard : active'.card = active.card := card_preimage_succ_of_notMem h0
      simp only [embedTerm, h0, ↓reduceIte]
      exact embedTerm_eq_projTerm2 ξ₀ L active' t (by omega) (w ∘ Fin.succ) hw'

/-- **Taylor's Theorem (1977)** for finite idempotent graph polymorphism clones: if `G` is a finite
simple graph and `(V, IdemPol(G))` has no two-element projection factor, then `G` admits a
positive-arity Taylor polymorphism. -/
theorem exists_taylorOp_of_not_hasTwoProjFactor [Finite V] {G : _root_.SimpleGraph V}
    (hno : ¬ HasTwoProjFactor G) :
    ∃ (k : ℕ) (_ : 0 < k) (t : (Fin k → V) → V),
      Cslib.Logic.IsPolymorphism t (edgeRel G) ∧ IsTaylorOp t := by
  have : Fintype V := Fintype.ofFinite V
  classical
  by_cases hsub : Subsingleton V
  · refine ⟨1, Nat.zero_lt_one, fun a => a 0,
      (isPolymorphism_edgeRel_iff G _).mpr (fun _ _ hab => hab 0), fun _ => rfl, fun i => ?_⟩
    exact ⟨fun _ => false, fun _ => true, rfl, rfl, fun _ _ => Subsingleton.elim _ _⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, v₁, hvne⟩ := hnt
    -- All finite pairs `(B, φ)` where `φ` takes both values on `B`.
    let P := { p : Finset V × (V → Bool) //
      (∃ b₀ ∈ p.1, p.2 b₀ = false) ∧ (∃ b₁ ∈ p.1, p.2 b₁ = true) }
    have hPne : Nonempty P := by
      refine ⟨⟨(Finset.univ, fun v => decide (v = v₁)),
        ⟨v₀, Finset.mem_univ _, by simp [hvne]⟩, ⟨v₁, Finset.mem_univ _, by simp⟩⟩⟩
    -- For each `p = (B, φ) ∈ P`, some positive-arity idempotent polymorphism witnesses that
    -- `(B, φ)` is not a two-element projection factor.
    have hwit : ∀ p : P, ∃ (m : ℕ) (_ : 0 < m) (f : (Fin m → V) → V),
        Cslib.Logic.IsPolymorphism f (edgeRel G) ∧ IsIdempotent f ∧
        ¬ ((∀ x : Fin m → V, (∀ j, x j ∈ (p.1.1 : Set V)) → f x ∈ (p.1.1 : Set V)) ∧
           (∃ i : Fin m, ∀ x : Fin m → V,
             (∀ j, x j ∈ (p.1.1 : Set V)) → p.1.2 (f x) = p.1.2 (x i))) := by
      intro p
      by_cases hcl : IsSubalgebra G (p.1.1 : Set V)
      · by_contra hall
        push Not at hall
        apply hno
        refine ⟨(p.1.1 : Set V), p.1.2, hcl, p.2.1, p.2.2, fun m hm f hf hidem => ?_⟩
        exact (hall m hm f hf hidem).2
      · unfold IsSubalgebra at hcl
        push Not at hcl
        rcases hcl with ⟨m, hm, f, hf, hidem, x, hx, hnotmem⟩
        exact ⟨m, hm, f, hf, hidem, fun h => hnotmem (h.1 x hx)⟩
    choose mp hmp fp hfp_pol hfp_idem hfp_fail using hwit
    let s : ℕ := Fintype.card P
    let eP : Fin s ≃ P := (Fintype.equivFin P).symm
    let ar : Fin s → ℕ := fun o => mp (eP o)
    have har_pos : ∀ o : Fin s, 0 < ar o := fun o => hmp (eP o)
    let op : ∀ o : Fin s, (Fin (ar o) → V) → V := fun o => fp (eP o)
    have hop_pol : ∀ o, Cslib.Logic.IsPolymorphism (op o) (edgeRel G) := fun o => hfp_pol (eP o)
    have hop_idem : ∀ o, IsIdempotent (op o) := fun o => hfp_idem (eP o)
    let Ω : Type _ := ∀ o : Fin s, Fin (ar o)
    have hΩ_ne : Nonempty Ω := ⟨fun o => ⟨0, har_pos o⟩⟩
    -- For every `ξ : Ω`, two 2-variable terms agree on `V` yet differ under `projTerm2 ξ`.
    have hpair : ∀ ξ : Ω, ∃ t₁ t₂ : Term2 ar,
        (∀ x y : V, evalTerm2 op t₁ x y = evalTerm2 op t₂ x y) ∧
        projTerm2 ξ t₁ = false ∧ projTerm2 ξ t₂ = true := by
      intro ξ
      by_contra hnone
      -- Then `projTerm2 ξ` is well-defined on the 2-generated subalgebra of `V^(V × V)`.
      have hwd : ∀ t₁ t₂ : Term2 ar,
          (∀ x y : V, evalTerm2 op t₁ x y = evalTerm2 op t₂ x y) →
          projTerm2 ξ t₁ = projTerm2 ξ t₂ := by
        intro t₁ t₂ hEq
        by_contra hne'
        cases hb₁ : projTerm2 ξ t₁ <;> cases hb₂ : projTerm2 ξ t₂
        · exact hne' (hb₁.trans hb₂.symm)
        · exact hnone ⟨t₁, t₂, hEq, hb₁, hb₂⟩
        · exact hnone ⟨t₂, t₁, fun x y => (hEq x y).symm, hb₂, hb₁⟩
        · exact hne' (hb₁.trans hb₂.symm)
      let eV2 : Fin (Fintype.card (V × V)) ≃ V × V := (Fintype.equivFin (V × V)).symm
      let R : Set (Fin (Fintype.card (V × V)) → V) :=
        {g | ∃ t : Term2 ar, ∀ r, g r = evalTerm2 op t (eV2 r).1 (eV2 r).2}
      let ψ : (Fin (Fintype.card (V × V)) → V) → Bool := fun g =>
        if h : ∃ t : Term2 ar, ∀ r, g r = evalTerm2 op t (eV2 r).1 (eV2 r).2 then
          projTerm2 ξ h.choose
        else false
      have hψ_eval : ∀ (t : Term2 ar),
          ψ (fun r => evalTerm2 op t (eV2 r).1 (eV2 r).2) = projTerm2 ξ t := by
        intro t
        have hex : ∃ t' : Term2 ar,
            ∀ r, evalTerm2 op t (eV2 r).1 (eV2 r).2 = evalTerm2 op t' (eV2 r).1 (eV2 r).2 :=
          ⟨t, fun _ => rfl⟩
        simp only [ψ, hex, ↓reduceDIte]
        refine hwd hex.choose t fun x y => ?_
        have hspec := hex.choose_spec (eV2.symm (x, y))
        simpa using hspec.symm
      have hR_closed : ∀ o (xs : Fin (ar o) → Fin (Fintype.card (V × V)) → V),
          (∀ j, xs j ∈ R) → (fun r => op o (fun j => xs j r)) ∈ R := by
        intro o xs hxs
        choose ts hts using hxs
        refine ⟨.app o ts, fun r => ?_⟩
        simp only [evalTerm2]
        congr 1
        funext j
        exact hts j r
      have hψ_hom : ∀ o (xs : Fin (ar o) → Fin (Fintype.card (V × V)) → V),
          (∀ j, xs j ∈ R) → ψ (fun r => op o (fun j => xs j r)) = ψ (xs (ξ o)) := by
        intro o xs hxs
        choose ts hts using hxs
        have h1 : (fun r => op o (fun j => xs j r)) =
            fun r => evalTerm2 op (.app o ts) (eV2 r).1 (eV2 r).2 := by
          funext r
          simp only [evalTerm2]
          congr 1
          funext j
          exact hts j r
        have h2 : xs (ξ o) = fun r => evalTerm2 op (ts (ξ o)) (eV2 r).1 (eV2 r).2 :=
          funext (hts (ξ o))
        rw [h1, h2, hψ_eval, hψ_eval]
        rfl
      obtain ⟨B, φ, hBcl, ⟨b₀, hb₀B, hb₀φ⟩, ⟨b₁, hb₁B, hb₁φ⟩, hBhom⟩ :=
        exists_single_projFactor_of_pow op hop_idem ξ (Fintype.card (V × V)) R ψ hR_closed
          ⟨fun r => (eV2 r).1, ⟨.var false, fun _ => rfl⟩, hψ_eval (.var false)⟩
          ⟨fun r => (eV2 r).2, ⟨.var true, fun _ => rfl⟩, hψ_eval (.var true)⟩ hψ_hom
      let Bfin : Finset V := B.toFinset
      let p₀ : P := ⟨(Bfin, φ),
        ⟨b₀, Set.mem_toFinset.mpr hb₀B, hb₀φ⟩, ⟨b₁, Set.mem_toFinset.mpr hb₁B, hb₁φ⟩⟩
      let o₀ : Fin s := eP.symm p₀
      have hfail := hfp_fail (eP o₀)
      have hp₀ : eP o₀ = p₀ := Equiv.apply_symm_apply eP p₀
      have hEqB : ((eP o₀).1.1 : Set V) = B := by rw [hp₀]; ext x; simp [p₀, Bfin]
      have hEqφ : (eP o₀).1.2 = φ := by rw [hp₀]
      rw [hEqB, hEqφ] at hfail
      exact hfail ⟨hBcl o₀, ξ o₀, hBhom o₀⟩
    choose tL tR htEq htL htR using hpair
    -- Build the single star-composition `F : (Ω → V) → V` and its `L`-fold star power.
    obtain ⟨ξ_def⟩ := hΩ_ne
    let F : (Ω → V) → V := starPrefix op s le_rfl ξ_def
    have hF_pol : Cslib.Logic.IsPolymorphism F (edgeRel G) :=
      (starPrefix_isIdemPol op hop_pol hop_idem s le_rfl ξ_def).1
    have hF_idem : IsIdempotent F :=
      (starPrefix_isIdemPol op hop_pol hop_idem s le_rfl ξ_def).2
    have hF_rec : ∀ (o : Fin s) (args : Fin (ar o) → V), F (fun ξ => args (ξ o)) = op o args := by
      intro o args
      simpa [F, o.isLt] using starPrefix_recover op hop_idem o args s le_rfl ξ_def
    let D : ℕ := 1 + Finset.univ.sup (fun ξ : Ω => max (depthTerm2 (tL ξ)) (depthTerm2 (tR ξ)))
    let L : ℕ := D * Fintype.card Ω
    let W := Fin L → Ω
    let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    let T : (Fin (Fintype.card W) → V) → V := fun a => iterStar F L (fun w => a (eW.symm w))
    have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨fun _ => ξ_def⟩
    have hiter := iterStar_isIdemPol F hF_pol hF_idem L
    refine ⟨Fintype.card W, hW_pos, T, ?_, ?_, ?_⟩
    · exact (isPolymorphism_edgeRel_iff G T).mpr fun a b hab =>
        (isPolymorphism_edgeRel_iff G _).mp hiter.1 _ _ fun w => hab (eW.symm w)
    · intro x
      exact hiter.2 x
    · intro i
      let w₀ : W := eW i
      -- By pigeonhole, some `ξ₀ : Ω` appears at least `D` times among `w₀ 0, ..., w₀ (L - 1)`.
      have hcard_lt :
          (Finset.univ : Finset Ω).card * (D - 1) < (Finset.univ : Finset (Fin L)).card := by
        simp only [Finset.card_univ, Fintype.card_fin, L]
        have hΩpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨ξ_def⟩
        have hDpos : 1 ≤ D := Nat.le_add_right 1 _
        have hmul : Fintype.card Ω * (D - 1) + Fintype.card Ω = D * Fintype.card Ω := by
          rw [Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hDpos]
        omega
      obtain ⟨ξ₀, _, hfib_gt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := w₀) (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset Ω))
        (fun _ _ => Finset.mem_univ _) hcard_lt
      let active : Finset (Fin L) := Finset.univ.filter (fun l => w₀ l = ξ₀)
      have hactive_ge : D ≤ active.card := by
        have hDpos : 1 ≤ D := Nat.le_add_right 1 _
        change D - 1 < active.card at hfib_gt
        omega
      have hmax : max (depthTerm2 (tL ξ₀)) (depthTerm2 (tR ξ₀)) ≤ D := by
        have hle := Finset.le_sup
          (f := fun ξ : Ω => max (depthTerm2 (tL ξ)) (depthTerm2 (tR ξ))) (Finset.mem_univ ξ₀)
        omega
      have hdL : depthTerm2 (tL ξ₀) ≤ active.card :=
        (le_max_left _ _).trans (hmax.trans hactive_ge)
      have hdR : depthTerm2 (tR ξ₀) ≤ active.card :=
        (le_max_right _ _).trans (hmax.trans hactive_ge)
      have hw₀_active : ∀ l ∈ active, w₀ l = ξ₀ := fun l hl => (Finset.mem_filter.mp hl).2
      refine ⟨fun j => embedTerm L active (tL ξ₀) (eW j),
        fun j => embedTerm L active (tR ξ₀) (eW j), ?_, ?_, ?_⟩
      · exact (embedTerm_eq_projTerm2 ξ₀ L active (tL ξ₀) hdL w₀ hw₀_active).trans (htL ξ₀)
      · exact (embedTerm_eq_projTerm2 ξ₀ L active (tR ξ₀) hdR w₀ hw₀_active).trans (htR ξ₀)
      · intro x y
        simp only [T, Equiv.apply_symm_apply]
        rw [iterStar_embedTerm op F hF_idem hF_rec x y L active (tL ξ₀) hdL,
          iterStar_embedTerm op F hF_idem hF_rec x y L active (tR ξ₀) hdR]
        exact htEq ξ₀ x y

end Taylor

/-! ### Section 2: Barto–Kozik Absorption Theorem for symmetric linked graph relations -/

section Absorption

/-- A subset `M` with `A₀ ⊆ M ⊆ A` is *absorbable into `A₀`* if some positive-arity idempotent
polymorphism of `G` maps every tuple with at most one coordinate in `M` and the rest in `A₀` into
`A₀`. -/
private def IsAbsorbable (G : _root_.SimpleGraph V) (A₀ M : Set V) : Prop :=
  A₀ ⊆ M ∧
    ∃ (m : ℕ) (_ : 0 < m) (u : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism u (edgeRel G) ∧ IsIdempotent u ∧
      ∀ (i : Fin m) (x : Fin m → V), x i ∈ M → (∀ j, j ≠ i → x j ∈ A₀) → u x ∈ A₀

/-- **Full-Row Absorption Dichotomy**: given a Taylor polymorphism `t` of `G` and an
`IdemPol(G)`-invariant relation `R ⊆ A × C` that is left-total on `A` and has both a full row
and a non-full row, either the full-row set `A₀` absorbs `A` or some non-full row `X ⊂ C` absorbs
`C`. -/
theorem exists_proper_absorbing_of_fullRow [Finite V] {G : _root_.SimpleGraph V}
    {k : ℕ} (hk : 0 < k) {t : (Fin k → V) → V}
    (ht_pol : Cslib.Logic.IsPolymorphism t (edgeRel G)) (ht_tay : IsTaylorOp t)
    {A C : Set V} (hA : IsSubalgebra G A) (hC : IsSubalgebra G C)
    {R : V → V → Prop}
    (hR_pol : ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism f (edgeRel G) → IsIdempotent f →
      ∀ a b : Fin m → V, (∀ i, R (a i) (b i)) → R (f a) (f b))
    (hsub : ∀ a ∈ A, ∃ c ∈ C, R a c)
    (hfull : ∃ a₀ ∈ A, ∀ c ∈ C, R a₀ c)
    (hnotfull : ∃ a₁ ∈ A, ∃ c₁ ∈ C, ¬ R a₁ c₁) :
    (∃ B : Set V, B.Nonempty ∧ B ⊂ A ∧ Absorbs G B A) ∨
    (∃ X : Set V, X.Nonempty ∧ X ⊂ C ∧ Absorbs G X C) := by
  have : Fintype V := Fintype.ofFinite V
  classical
  let A₀ : Set V := {a ∈ A | ∀ c ∈ C, R a c}
  have hA₀_sub : A₀ ⊆ A := fun _ ha => ha.1
  have hA₀_ne : A₀.Nonempty := by rcases hfull with ⟨a₀, ha₀, h⟩; exact ⟨a₀, ha₀, h⟩
  have hA₀_ssub : A₀ ⊂ A := by
    refine ⟨hA₀_sub, fun hsub' => ?_⟩
    rcases hnotfull with ⟨a₁, ha₁, c₁, hc₁, hnr⟩
    exact hnr ((hsub' ha₁).2 c₁ hc₁)
  have hA₀_alg : IsSubalgebra G A₀ := by
    intro m hm f hf hidem x hx
    refine ⟨hA m hm f hf hidem x (fun i => (hx i).1), fun c hc => ?_⟩
    have hR := hR_pol m hm f hf hidem x (fun _ => c) (fun i => (hx i).2 c hc)
    rwa [hidem c] at hR
  -- Pick a maximum-cardinality absorbable subset `M` with `A₀ ⊆ M ⊆ A`.
  let absFin : Finset (Finset V) :=
    Finset.univ.filter fun M => (M : Set V) ⊆ A ∧ IsAbsorbable G A₀ (M : Set V)
  have hA₀_mem : A₀.toFinset ∈ absFin := by
    simp only [absFin, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    refine ⟨hA₀_sub, subset_rfl, 1, Nat.zero_lt_one, fun x => x 0,
      (isPolymorphism_edgeRel_iff G _).mpr (fun _ _ hab => hab 0), fun _ => rfl,
      fun i x hx _ => by have : i = 0 := Subsingleton.elim i 0; rwa [← this]⟩
  obtain ⟨Mfin, hM_mem, hM_max⟩ := Finset.exists_max_image absFin Finset.card ⟨_, hA₀_mem⟩
  simp only [absFin, Finset.mem_filter, Finset.mem_univ, true_and] at hM_mem
  rcases hM_mem with ⟨hM_subA, hA₀_subM, m, hm, u, hu_pol, hu_idem, hu_abs⟩
  let M : Set V := (Mfin : Set V)
  by_cases hMA : M = A
  · left
    refine ⟨A₀, hA₀_ne, hA₀_ssub, hA₀_sub, hA₀_alg, m, hm, u, hu_pol, hu_idem, ?_⟩
    simpa [M, hMA] using hu_abs
  · -- `A \ M` is nonempty; pick `a ∈ A \ M` maximizing `|(R a) ∩ C|`.
    have hdiff_ne : (A.toFinset \ Mfin).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      apply hMA
      exact Set.Subset.antisymm hM_subA fun x hx => hempty (Set.mem_toFinset.mpr hx)
    let rowFin (a : V) : Finset V := C.toFinset.filter (fun c => R a c)
    obtain ⟨a, ha_diff, ha_max⟩ := Finset.exists_max_image (A.toFinset \ Mfin)
      (fun x => (rowFin x).card) hdiff_ne
    have haA : a ∈ A := Set.mem_toFinset.mp (Finset.mem_sdiff.mp ha_diff).1
    have haM : a ∉ M := (Finset.mem_sdiff.mp ha_diff).2
    let X : Set V := {c ∈ C | R a c}
    have hX_subC : X ⊆ C := fun _ hc => hc.1
    have hX_ne : X.Nonempty := by
      rcases hsub a haA with ⟨c, hcC, hac⟩
      exact ⟨c, hcC, hac⟩
    have hX_ssubC : X ⊂ C := by
      refine ⟨hX_subC, fun hCsub => haM (hA₀_subM ⟨haA, fun c hc => (hCsub hc).2⟩)⟩
    have hX_alg : IsSubalgebra G X := by
      intro r hr f hf hidem y hy
      refine ⟨hC r hr f hf hidem y (fun j => (hy j).1), ?_⟩
      have hR := hR_pol r hr f hf hidem (fun _ => a) y (fun j => (hy j).2)
      rwa [hidem a] at hR
    let AX : Set V := {a' ∈ A | ∀ c ∈ X, R a' c}
    have hAX_alg : IsSubalgebra G AX := by
      intro r hr f hf hidem y hy
      refine ⟨hA r hr f hf hidem y (fun j => (hy j).1), fun c hc => ?_⟩
      have hR := hR_pol r hr f hf hidem y (fun _ => c) (fun j => (hy j).2 c hc)
      rwa [hidem c] at hR
    have hA₀_subAX : A₀ ⊆ AX := fun a' ha' => ⟨ha'.1, fun c hc => ha'.2 c hc.1⟩
    have ha_AX : a ∈ AX := ⟨haA, fun _ hc => hc.2⟩
    have hrow_eq_X : ∀ a' ∈ AX, a' ∉ M → ∀ c ∈ C, R a' c → c ∈ X := by
      intro a' ha'AX ha'M c hcC ha'c
      have hsub_fin : rowFin a ⊆ rowFin a' := by
        intro z hz
        simp only [rowFin, Finset.mem_filter, Set.mem_toFinset] at hz ⊢
        exact ⟨hz.1, ha'AX.2 z hz⟩
      have hle : (rowFin a').card ≤ (rowFin a).card :=
        ha_max a' (Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr ha'AX.1, ha'M⟩)
      have hEq := Finset.eq_of_subset_of_card_le hsub_fin hle
      have hc_mem : c ∈ rowFin a' := by simp [rowFin, hcC, ha'c]
      rw [← hEq] at hc_mem
      simpa [rowFin, X] using hc_mem
    -- Case split on whether `t` leaves `M` in every coordinate from `AX` with one entry in `A₀`.
    by_cases hcase : ∀ i : Fin k, ∃ b : Fin k → V,
        (∀ j, b j ∈ AX) ∧ b i ∈ A₀ ∧ t b ∉ M
    · -- Case 1: `X` absorbs `C` via `t`.
      right
      refine ⟨X, hX_ne, hX_ssubC, hX_subC, hX_alg, k, hk, t, ht_pol, ht_tay.1, ?_⟩
      intro i y hyi hyX
      obtain ⟨b, hbAX, hbi, htbM⟩ := hcase i
      have htbAX : t b ∈ AX := hAX_alg k hk t ht_pol ht_tay.1 b hbAX
      have htyC : t y ∈ C := hC k hk t ht_pol ht_tay.1 y (fun j =>
        if hj : j = i then hj ▸ hyi else (hyX j hj).1)
      have hRb : ∀ j : Fin k, R (b j) (y j) := fun j =>
        if hj : j = i then by subst hj; exact hbi.2 (y j) hyi
        else (hbAX j).2 (y j) (hyX j hj)
      exact hrow_eq_X (t b) htbAX htbM (t y) htyC (hR_pol k hk t ht_pol ht_tay.1 b y hRb)
    · -- Case 2: some coordinate `i` keeps `t` inside `M`, contradicting maximality of `M`.
      push Not at hcase
      rcases hcase with ⟨i, hiM⟩
      obtain ⟨uT, vT, huTi, hvTi, htId⟩ := ht_tay.2 i
      let s : V → V → V := fun x y => t (fun j => if vT j then x else y)
      have hs_pol : Cslib.Logic.IsPolymorphism (fun p : Fin 2 → V => s (p 0) (p 1))
          (edgeRel G) := by
        rw [isPolymorphism_edgeRel_iff]
        intro p₁ p₂ hp
        exact (isPolymorphism_edgeRel_iff G t).mp ht_pol _ _ fun j => by
          cases vT j <;> simp [hp 0, hp 1]
      have hs_idem : IsIdempotent (fun p : Fin 2 → V => s (p 0) (p 1)) := by
        intro x
        simp only [s, ite_self]
        exact ht_tay.1 x
      have hs_A₀_AX : ∀ x ∈ A₀, ∀ y ∈ AX, s x y ∈ M := fun x hx y hy =>
        hiM (fun j => if vT j then x else y)
          (fun j => by cases vT j <;> simp [hA₀_subAX hx, hy])
          (by simp [hvTi, hx])
      have hs_AX_A₀ : ∀ x ∈ AX, ∀ y ∈ A₀, s x y ∈ M := fun x hx y hy => by
        have hEq : s x y = t (fun j => if uT j then x else y) := (htId y x).symm
        rw [hEq]
        exact hiM (fun j => if uT j then x else y)
          (fun j => by cases uT j <;> simp [hx, hA₀_subAX hy])
          (by simp [huTi, hy])
      have hs_A₀_A₀ : ∀ x ∈ A₀, ∀ y ∈ A₀, s x y ∈ A₀ := fun x hx y hy =>
        hA₀_alg 2 (by omega) (fun p => s (p 0) (p 1)) hs_pol hs_idem ![x, y]
          (fun j => by fin_cases j <;> assumption)
      -- `w` (arity `2 * m`) absorbs `AX` into `A₀`.
      let e2m : Fin m × Fin 2 ≃ Fin (2 * m) :=
        (Equiv.prodComm (Fin m) (Fin 2)).trans finProdFinEquiv
      let w : (Fin (2 * m) → V) → V := fun z =>
        u (fun r => s (z (e2m (r, 0))) (z (e2m (r, 1))))
      have hw_pol : Cslib.Logic.IsPolymorphism w (edgeRel G) := by
        rw [isPolymorphism_edgeRel_iff]
        intro z₁ z₂ hz
        exact (isPolymorphism_edgeRel_iff G u).mp hu_pol _ _ fun r =>
          (isPolymorphism_edgeRel_iff G _).mp hs_pol
            ![z₁ (e2m (r, 0)), z₁ (e2m (r, 1))] ![z₂ (e2m (r, 0)), z₂ (e2m (r, 1))]
            (fun b => by fin_cases b <;> exact hz _)
      have hw_idem : IsIdempotent w := by
        intro x
        have hEq : (fun r : Fin m => s x x) = fun _ => x := by
          funext r; exact hs_idem x
        simpa [w, hEq] using hu_idem x
      have hw_abs : ∀ (j₀ : Fin (2 * m)) (z : Fin (2 * m) → V),
          z j₀ ∈ AX → (∀ j, j ≠ j₀ → z j ∈ A₀) → w z ∈ A₀ := by
        intro j₀ z hz₀ hzA₀
        let r₀ : Fin m := (e2m.symm j₀).1
        refine hu_abs r₀ _ ?_ ?_
        · cases hb : (e2m.symm j₀).2 using Fin.cases with
          | zero =>
            have h0 : e2m (r₀, 0) = j₀ := by
              have : (r₀, (0 : Fin 2)) = e2m.symm j₀ := Prod.ext rfl hb.symm
              rw [this, Equiv.apply_symm_apply]
            have h1 : e2m (r₀, 1) ≠ j₀ := fun h => by
              have := congrArg (fun p => (e2m.symm p).2) h
              simp [hb] at this
            rw [h0]
            exact hs_AX_A₀ _ hz₀ _ (hzA₀ _ h1)
          | succ b =>
            have hb1 : b = 0 := Subsingleton.elim b 0
            subst hb1
            have h1 : e2m (r₀, 1) = j₀ := by
              have : (r₀, (1 : Fin 2)) = e2m.symm j₀ := Prod.ext rfl hb.symm
              rw [this, Equiv.apply_symm_apply]
            have h0 : e2m (r₀, 0) ≠ j₀ := fun h => by
              have := congrArg (fun p => (e2m.symm p).2) h
              simp [hb] at this
            rw [h1]
            exact hs_A₀_AX _ (hzA₀ _ h0) _ hz₀
        · intro r hr
          have h0 : e2m (r, 0) ≠ j₀ := fun h => hr (by
            have := congrArg (fun p => (e2m.symm p).1) h; simpa [r₀] using this)
          have h1 : e2m (r, 1) ≠ j₀ := fun h => hr (by
            have := congrArg (fun p => (e2m.symm p).1) h; simpa [r₀] using this)
          exact hs_A₀_A₀ _ (hzA₀ _ h0) _ (hzA₀ _ h1)
      -- Star composition `v = w * u` absorbs `M ∪ AX` into `A₀`.
      let eProd : Fin (2 * m) × Fin m ≃ Fin (2 * m * m) := finProdFinEquiv
      let v : (Fin (2 * m * m) → V) → V := fun z =>
        w (fun r => u (fun c => z (eProd (r, c))))
      have hv_pol : Cslib.Logic.IsPolymorphism v (edgeRel G) := by
        rw [isPolymorphism_edgeRel_iff]
        intro z₁ z₂ hz
        exact (isPolymorphism_edgeRel_iff G w).mp hw_pol _ _ fun r =>
          (isPolymorphism_edgeRel_iff G u).mp hu_pol _ _ fun c => hz (eProd (r, c))
      have hv_idem : IsIdempotent v := by
        intro x
        have hEq : (fun r : Fin (2 * m) => u (fun _ => x)) = fun _ => x := by
          funext r; exact hu_idem x
        simpa [v, hEq] using hw_idem x
      let M'fin : Finset V := Mfin ∪ AX.toFinset
      have hM'_mem : M'fin ∈ absFin := by
        simp only [absFin, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun x hx => ?_, fun x hx => Finset.mem_union_left _ (hA₀_subM hx),
          2 * m * m, by positivity, v, hv_pol, hv_idem, ?_⟩
        · rcases Finset.mem_union.mp hx with hxM | hxAX
          · exact hM_subA hxM
          · exact (Set.mem_toFinset.mp hxAX).1
        · intro j₀ z hz₀ hzA₀
          let r₀ : Fin (2 * m) := (eProd.symm j₀).1
          let c₀ : Fin m := (eProd.symm j₀).2
          have hrc₀ : eProd (r₀, c₀) = j₀ := Equiv.apply_symm_apply eProd j₀
          have hother : ∀ r : Fin (2 * m), r ≠ r₀ →
              u (fun c => z (eProd (r, c))) ∈ A₀ := fun r hr =>
            hA₀_alg m hm u hu_pol hu_idem _ fun c => hzA₀ _ fun h => hr (by
              have := congrArg (fun p => (eProd.symm p).1) h; simpa [r₀] using this)
          rcases Finset.mem_union.mp hz₀ with hzM | hzAX
          · refine hA₀_alg (2 * m) (by positivity) w hw_pol hw_idem
              (fun r => u (fun c => z (eProd (r, c)))) fun r => ?_
            by_cases hr : r = r₀
            · subst hr
              refine hu_abs c₀ _ (by rwa [hrc₀]) fun c hc => hzA₀ _ fun h => hc (by
                have := congrArg (fun p => (eProd.symm p).2) h; simpa [c₀] using this)
            · exact hother r hr
          · refine hw_abs r₀ (fun r => u (fun c => z (eProd (r, c)))) ?_ hother
            refine hAX_alg m hm u hu_pol hu_idem _ fun c => ?_
            by_cases hc : c = c₀
            · subst hc; rw [hrc₀]; exact Set.mem_toFinset.mp hzAX
            · exact hA₀_subAX (hzA₀ _ fun h => hc (by
                have := congrArg (fun p => (eProd.symm p).2) h; simpa [c₀] using this))
      have hcard_lt : Mfin.card < M'fin.card := Finset.card_lt_card
        ⟨Finset.subset_union_left, fun hsub' =>
          haM (hsub' (Finset.mem_union_right _ (Set.mem_toFinset.mpr ha_AX)))⟩
      have hle := hM_max M'fin hM'_mem
      omega

/-- Walk relation of exact length `d` in `G`. -/
private def walkRel (G : _root_.SimpleGraph V) (d : ℕ) (u v : V) : Prop :=
  ∃ w : G.Walk u v, w.length = d

private lemma walkRel_symm {G : _root_.SimpleGraph V} {d : ℕ} {u v : V}
    (h : walkRel G d u v) : walkRel G d v u := by
  rcases h with ⟨w, hw⟩
  exact ⟨w.reverse, by simp [hw]⟩

private lemma walkRel_trans {G : _root_.SimpleGraph V} {d₁ d₂ : ℕ} {u v w : V}
    (h₁ : walkRel G d₁ u v) (h₂ : walkRel G d₂ v w) : walkRel G (d₁ + d₂) u w := by
  rcases h₁ with ⟨w₁, hw₁⟩
  rcases h₂ with ⟨w₂, hw₂⟩
  exact ⟨w₁.append w₂, by simp [hw₁, hw₂]⟩

private lemma walkRel_step_two {G : _root_.SimpleGraph V} {d : ℕ} {u v v' : V}
    (h : walkRel G d u v) (hadj : G.Adj v v') : walkRel G (d + 2) u v :=
  walkRel_trans h ⟨.cons hadj (.cons hadj.symm .nil), rfl⟩

private lemma walkRel_add_two_mul {G : _root_.SimpleGraph V} {d : ℕ} {u v v' : V}
    (h : walkRel G d u v) (hadj : G.Adj v v') : ∀ t : ℕ, walkRel G (d + 2 * t) u v
  | 0 => h
  | t + 1 => by
    have ih := walkRel_add_two_mul h hadj t
    have hEq : d + 2 * (t + 1) = d + 2 * t + 2 := by omega
    rw [hEq]
    exact walkRel_step_two ih hadj

private lemma walkRel_succ_iff {G : _root_.SimpleGraph V} {d : ℕ} {x y : V} :
    walkRel G (d + 1) x y ↔ ∃ z : V, G.Adj x z ∧ walkRel G d z y := by
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil => simp at hw
    | cons hadj rest => exact ⟨_, hadj, rest, by simpa using hw⟩
  · rintro ⟨z, hadj, w, hw⟩
    exact ⟨.cons hadj w, by simp [hw]⟩

private lemma walkRel_preserved {G : _root_.SimpleGraph V} (d : ℕ) {m : ℕ}
    (f : (Fin m → V) → V) (hf : Cslib.Logic.IsPolymorphism f (edgeRel G)) :
    ∀ (u v : Fin m → V), (∀ i, walkRel G d (u i) (v i)) → walkRel G d (f u) (f v) := by
  induction d with
  | zero =>
    intro u v huv
    have hEq : u = v := funext fun i =>
      let ⟨_, hw⟩ := huv i; _root_.SimpleGraph.Walk.eq_of_length_eq_zero hw
    rw [hEq]; exact ⟨.nil, rfl⟩
  | succ d ih =>
    intro u v huv
    have hstep : ∀ i : Fin m, ∃ z : V, G.Adj (u i) z ∧ walkRel G d z (v i) :=
      fun i => walkRel_succ_iff.mp (huv i)
    choose z hz_adj hz_walk using hstep
    exact walkRel_succ_iff.mpr
      ⟨f z, (isPolymorphism_edgeRel_iff G f).mp hf u z hz_adj, ih z v hz_walk⟩

/-- In a finite connected simple graph `G` containing a triangle `{a, b, c}`, every pair of
vertices is joined by a walk of length `L` for every `L ≥ 2 * Fintype.card V + 3`. -/
private lemma walkRel_all_of_connected_triangle [Fintype V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    {L : ℕ} (hL : 2 * Fintype.card V + 3 ≤ L) (u v : V) :
    walkRel G L u v := by
  classical
  obtain ⟨p₁⟩ := hconn u a
  obtain ⟨p₂⟩ := hconn a v
  let q₁ := p₁.toPath
  let q₂ := p₂.toPath
  have hlen₁ : q₁.1.length < Fintype.card V := q₁.2.length_lt
  have hlen₂ : q₂.1.length < Fintype.card V := q₂.2.length_lt
  by_cases hpar : (L - (q₁.1.length + q₂.1.length)) % 2 = 0
  · let t := (L - (q₁.1.length + q₂.1.length)) / 2
    have hL_eq : q₁.1.length + 2 * t + q₂.1.length = L := by omega
    rw [← hL_eq]
    exact walkRel_trans (walkRel_add_two_mul ⟨q₁.1, rfl⟩ hab t) ⟨q₂.1, rfl⟩
  · let tri : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
    let q₁' := q₁.1.append tri
    have hlen₁' : q₁'.length = q₁.1.length + 3 := by simp [q₁', tri]
    let t := (L - (q₁'.length + q₂.1.length)) / 2
    have hL_eq : q₁'.length + 2 * t + q₂.1.length = L := by omega
    rw [← hL_eq]
    exact walkRel_trans (walkRel_add_two_mul ⟨q₁', rfl⟩ hab t) ⟨q₂.1, rfl⟩

/-- **Barto–Kozik Absorption Theorem (2012)** for symmetric connected triangle-containing graphs:
if a finite connected simple graph `G` containing a triangle admits a Taylor polymorphism, then
`(V, IdemPol(G))` has a proper absorbing subalgebra. -/
theorem exists_proper_absorbing_of_symmetric_linked [Finite V] {G : _root_.SimpleGraph V}
    {k : ℕ} (hk : 0 < k) {t : (Fin k → V) → V}
    (ht_pol : Cslib.Logic.IsPolymorphism t (edgeRel G)) (ht_tay : IsTaylorOp t)
    (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    ∃ B : Set V, B.Nonempty ∧ B ⊂ Set.univ ∧ Absorbs G B Set.univ := by
  have : Fintype V := Fintype.ofFinite V
  classical
  -- `L₀ = 2 * |V| + 3` is a universal walk length; `d = 1` is non-universal (`G` is loopless).
  let L₀ : ℕ := 2 * Fintype.card V + 3
  have h1_not : ∃ u v : V, ¬ walkRel G 1 u v := by
    refine ⟨a, a, fun ⟨w, hw⟩ => ?_⟩
    cases w with
    | nil => simp at hw
    | cons hadj rest =>
      have hnil : rest.length = 0 := by simpa using hw
      have hEq := _root_.SimpleGraph.Walk.eq_of_length_eq_zero hnil
      rw [hEq] at hadj
      exact G.loopless.irrefl a hadj
  let badDs : Finset ℕ := (Finset.range (L₀ + 1)).filter fun d => ∃ u v : V, ¬ walkRel G d u v
  have h1_mem : 1 ∈ badDs := by
    simp only [badDs, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h1_not⟩
  obtain ⟨d, hd_mem, hd_max⟩ := Finset.exists_max_image badDs id ⟨1, h1_mem⟩
  simp only [badDs, Finset.mem_filter, Finset.mem_range] at hd_mem
  have hd_ge1 : 1 ≤ d := hd_max 1 h1_mem
  have hd_lt : d < L₀ := by
    by_contra hge
    have hEq : d = L₀ := by omega
    subst hEq
    rcases hd_mem.2 with ⟨u, v, huv⟩
    exact huv (walkRel_all_of_connected_triangle hconn hab hbc hca le_rfl u v)
  -- For every `d' > d`, `walkRel G d'` is universal!
  have hd_succ_all : ∀ u v : V, walkRel G (d + 1) u v := by
    by_contra hnot
    push Not at hnot
    have hmem' : d + 1 ∈ badDs := by
      simp only [badDs, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hnot⟩
    have hle := hd_max (d + 1) hmem'
    simp only [id_eq] at hle
    omega
  have hall_ge : ∀ r : ℕ, d + 1 ≤ r → ∀ u v : V, walkRel G r u v := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases heq : r = d
      · subst heq; exact hd_succ_all
      · intro u v
        have hstep := ih (by omega)
        -- Every vertex `v` has a neighbor `v'` since `G` is connected and has an edge `a ~ b`.
        have hdeg : ∃ v' : V, G.Adj v' v := by
          by_cases hva : v = a
          · subst hva; exact ⟨b, hab.symm⟩
          · obtain ⟨p⟩ := hconn a v
            cases p with
            | nil => exact (hva rfl).elim
            | cons _ _ =>
              obtain ⟨p'⟩ := hconn v a
              cases p' with
              | nil => exact (hva rfl).elim
              | cons hvv' _ => exact ⟨_, hvv'.symm⟩
        obtain ⟨v', hv'⟩ := hdeg
        exact walkRel_trans (hstep u v') ⟨.cons hv' .nil, rfl⟩
  let R : V → V → Prop := walkRel G d
  have hR_symm : ∀ u v, R u v → R v u := fun _ _ => walkRel_symm
  have hR_pol : ∀ (m : ℕ), 0 < m → ∀ (f : (Fin m → V) → V),
      Cslib.Logic.IsPolymorphism f (edgeRel G) → IsIdempotent f →
      ∀ u v : Fin m → V, (∀ i, R (u i) (v i)) → R (f u) (f v) :=
    fun _ _ f hf _ => walkRel_preserved d f hf
  have hR_notfull : ∃ u v : V, ¬ R u v := hd_mem.2
  -- Every pair `u, v : V` has a common `R`-neighbor since `2 * d ≥ d + 1`.
  have hR_pair : ∀ u v : V, ∃ w : V, R u w ∧ R v w := by
    intro u v
    obtain ⟨p, hp⟩ := hall_ge (d + d) (by omega) u v
    have hsplit : ∀ {n₁ n₂ : ℕ} {x y : V} (w : G.Walk x y), w.length = n₁ + n₂ →
        ∃ z : V, walkRel G n₁ x z ∧ walkRel G n₂ z y := by
      intro n₁
      induction n₁ with
      | zero =>
        intro n₂ x y w hw
        exact ⟨x, ⟨.nil, rfl⟩, ⟨w, by simpa using hw⟩⟩
      | succ n₁ ih =>
        intro n₂ x y w hw
        cases w with
        | nil => simp at hw; omega
        | cons hadj rest =>
          obtain ⟨z, ⟨w₁, hw₁⟩, hw₂⟩ := ih rest (by simpa [Nat.succ_add] using hw)
          exact ⟨z, ⟨.cons hadj w₁, by simp [hw₁]⟩, hw₂⟩
    obtain ⟨z, hz₁, hz₂⟩ := hsplit p hp
    exact ⟨z, hz₁, hR_symm z v hz₂⟩
  -- Case 1: `R` already has a full row `a₀`.
  by_cases hfull : ∃ a₀ : V, ∀ y : V, R a₀ y
  · rcases hfull with ⟨a₀, ha₀⟩
    rcases hR_notfull with ⟨a₁, c₁, hnr⟩
    have hres := exists_proper_absorbing_of_fullRow hk ht_pol ht_tay
      (isSubalgebra_univ G) (isSubalgebra_univ G) hR_pol
      (fun u _ => let ⟨w, hw, _⟩ := hR_pair u u; ⟨w, Set.mem_univ _, hw⟩)
      ⟨a₀, Set.mem_univ _, fun c _ => ha₀ c⟩
      ⟨a₁, Set.mem_univ _, c₁, Set.mem_univ _, hnr⟩
    rcases hres with h | h <;> exact h
  · -- Case 2: No full row; find largest `m ≥ 2` where every subset of size `≤ m` has a common
    -- `R`-neighbor.
    push Not at hfull
    have hno_all : ¬ ∃ w : V, ∀ x ∈ (Finset.univ : Finset V), R x w := by
      rintro ⟨w, hw⟩
      obtain ⟨y, hy⟩ := hfull w
      exact hy (hR_symm y w (hw y (Finset.mem_univ y)))
    let goodMs : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
      ∀ T : Finset V, T.card ≤ m → ∃ w : V, ∀ x ∈ T, R x w
    have h2_mem : 2 ∈ goodMs := by
      simp only [goodMs, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, fun T hT => ?_⟩
      · have h3 : 3 ≤ Fintype.card V := by
          have hne1 : a ≠ b := G.ne_of_adj hab
          have hne2 : b ≠ c := G.ne_of_adj hbc
          have hne3 : c ≠ a := G.ne_of_adj hca
          have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hcard3 : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hne2]
            · simp [hne1, hne3.symm]
          have := Finset.card_le_card hsub
          simp only [Finset.card_univ, hcard3] at this
          exact this
        omega
      · by_cases hTe : T = ∅
        · subst hTe; exact ⟨a, fun _ hx => (Finset.notMem_empty _ hx).elim⟩
        · obtain ⟨x₁, hx₁⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
          by_cases hT1 : (T.erase x₁) = ∅
          · obtain ⟨w, hw, _⟩ := hR_pair x₁ x₁
            refine ⟨w, fun x hx => ?_⟩
            by_cases hxx : x = x₁
            · subst hxx; exact hw
            · exact (Finset.notMem_empty x (hT1 ▸ Finset.mem_erase.mpr ⟨hxx, hx⟩)).elim
          · obtain ⟨x₂, hx₂⟩ := Finset.nonempty_iff_ne_empty.mpr hT1
            have hx₂T : x₂ ∈ T := Finset.mem_of_mem_erase hx₂
            have hne12 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
            obtain ⟨w, hw₁, hw₂⟩ := hR_pair x₁ x₂
            refine ⟨w, fun x hx => ?_⟩
            by_cases h1 : x = x₁
            · subst h1; exact hw₁
            · by_cases h2 : x = x₂
              · subst h2; exact hw₂
              · exfalso
                have h3sub : ({x₁, x₂, x} : Finset V) ⊆ T := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption
                have h3card : ({x₁, x₂, x} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_singleton]
                  · simp [Ne.symm h2]
                  · simp [Ne.symm hne12, Ne.symm h1]
                have := Finset.card_le_card h3sub
                omega
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image goodMs id ⟨2, h2_mem⟩
    have hm_ge2 : 2 ≤ m := hm_max 2 h2_mem
    simp only [goodMs, Finset.mem_filter, Finset.mem_range] at hm_mem
    have hm_lt : m < Fintype.card V := by
      by_contra hge
      have : m = Fintype.card V := by omega
      subst this
      exact hno_all (hm_mem.2 Finset.univ (by simp))
    have hnot_succ : ∃ T : Finset V, T.card ≤ m + 1 ∧ ∀ w : V, ∃ x ∈ T, ¬ R x w := by
      by_contra hall
      push Not at hall
      have hmem' : m + 1 ∈ goodMs := by
        simp only [goodMs, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hall⟩
      have hle := hm_max (m + 1) hmem'
      simp only [id_eq] at hle
      omega
    obtain ⟨T, hT_le, hT_no⟩ := hnot_succ
    have hT_card : T.card = m + 1 := by
      by_contra hne
      have hle : T.card ≤ m := by omega
      obtain ⟨w, hw⟩ := hm_mem.2 T hle
      obtain ⟨x, hx, hnx⟩ := hT_no w
      exact hnx (hw x hx)
    -- Extract two distinct elements `a₁, a₂ ∈ T` and set `T' = T \ {a₁, a₂}` (card `m - 1 ≥ 1`).
    obtain ⟨a₁, ha₁T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨a₂, ha₂T'⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha₁T]; omega : 0 < (T.erase a₁).card)
    have ha₂T : a₂ ∈ T := Finset.mem_of_mem_erase ha₂T'
    have hne12 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂T').1
    let T' : Finset V := (T.erase a₁).erase a₂
    have hT'_card : T'.card = m - 1 := by
      rw [Finset.card_erase_of_mem ha₂T', Finset.card_erase_of_mem ha₁T, hT_card]
      omega
    obtain ⟨a₀, ha₀T'⟩ := Finset.card_pos.mp (by omega : 0 < T'.card)
    let C₀ : Set V := {w : V | ∀ x ∈ T', R x w}
    have hC₀_alg : IsSubalgebra G C₀ := fun r hr f hf hidem ys hys x hx => by
      have hR := hR_pol r hr f hf hidem (fun _ => x) ys (fun j => hys j x hx)
      rwa [hidem x] at hR
    have hC₀_tot : ∀ u : V, ∃ w ∈ C₀, R u w := by
      intro u
      have hcard : (insert u T').card ≤ m := by
        have := Finset.card_insert_le u T'
        omega
      obtain ⟨w, hw⟩ := hm_mem.2 (insert u T') hcard
      exact ⟨w, fun x hx => hw x (Finset.mem_insert_of_mem hx), hw u (Finset.mem_insert_self u T')⟩
    have hC₀_full : ∀ w ∈ C₀, R a₀ w := fun w hw => hw a₀ ha₀T'
    have hC₀_disj : ∀ w ∈ C₀, ¬ (R a₁ w ∧ R a₂ w) := by
      intro w hw ⟨h1, h2⟩
      obtain ⟨x, hxT, hnx⟩ := hT_no w
      by_cases hx1 : x = a₁
      · subst hx1; exact hnx h1
      · by_cases hx2 : x = a₂
        · subst hx2; exact hnx h2
        · exact hnx (hw x (Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, hxT⟩⟩))
    -- Pick a minimum-cardinality subalgebra `C` satisfying the three properties.
    let validC : Finset (Finset V) := Finset.univ.filter fun Cf =>
      IsSubalgebra G (Cf : Set V) ∧ (∀ u : V, ∃ w ∈ (Cf : Set V), R u w) ∧
      (∀ w ∈ (Cf : Set V), R a₀ w) ∧ (∀ w ∈ (Cf : Set V), ¬ (R a₁ w ∧ R a₂ w))
    have hC₀_mem : C₀.toFinset ∈ validC := by
      simp only [validC, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
      exact ⟨hC₀_alg, hC₀_tot, hC₀_full, hC₀_disj⟩
    obtain ⟨Cfin, hC_mem, hC_min⟩ := Finset.exists_min_image validC Finset.card ⟨_, hC₀_mem⟩
    simp only [validC, Finset.mem_filter, Finset.mem_univ, true_and] at hC_mem
    rcases hC_mem with ⟨hC_alg, hC_tot, hC_full, hC_disj⟩
    let C : Set V := (Cfin : Set V)
    have hC_notfull : ∃ u ∈ (Set.univ : Set V), ∃ c₁ ∈ C, ¬ R u c₁ := by
      obtain ⟨c₁, hc₁C, ha₂c₁⟩ := hC_tot a₂
      exact ⟨a₁, Set.mem_univ _, c₁, hc₁C, fun ha₁c₁ => hC_disj c₁ hc₁C ⟨ha₁c₁, ha₂c₁⟩⟩
    rcases exists_proper_absorbing_of_fullRow hk ht_pol ht_tay
        (isSubalgebra_univ G) hC_alg hR_pol (fun u _ => hC_tot u)
        ⟨a₀, Set.mem_univ _, hC_full⟩ hC_notfull with hA_abs | hC_abs
    · exact hA_abs
    · -- Pull back the proper absorbing subalgebra `D ⊂ C` to `A_D = R⁻¹(D) ◁ V`.
      rcases hC_abs with ⟨D, hD_ne, hD_ssubC, _, hD_alg, r, hr, q, hq_pol, hq_idem, hq_abs⟩
      let AD : Set V := {u : V | ∃ w ∈ D, R u w}
      have hAD_ne : AD.Nonempty := by
        rcases hD_ne with ⟨w, hwD⟩
        exact ⟨a₀, w, hwD, hC_full w (hD_ssubC.1 hwD)⟩
      have hAD_alg : IsSubalgebra G AD := by
        intro n hn f hf hidem xs hxs
        choose ws hwsD hwsR using hxs
        exact ⟨f ws, hD_alg n hn f hf hidem ws hwsD, hR_pol n hn f hf hidem xs ws hwsR⟩
      have hAD_abs : Absorbs G AD Set.univ := by
        refine ⟨Set.subset_univ _, hAD_alg, r, hr, q, hq_pol, hq_idem, fun i xs _ hxs => ?_⟩
        obtain ⟨ci, hciC, hRi⟩ := hC_tot (xs i)
        have hex : ∀ j : Fin r, ∃ w ∈ C, (j ≠ i → w ∈ D) ∧ R (xs j) w := fun j =>
          if hj : j = i then by subst hj; exact ⟨ci, hciC, fun h => (h rfl).elim, hRi⟩
          else
            let ⟨w, hwD, hRw⟩ := hxs j hj
            ⟨w, hD_ssubC.1 hwD, fun _ => hwD, hRw⟩
        choose ws hwsC hwsD hwsR using hex
        exact ⟨q ws, hq_abs i ws (hwsC i) (fun j hj => hwsD j hj),
          hR_pol r hr q hq_pol hq_idem xs ws hwsR⟩
      by_cases hAD_univ : AD = Set.univ
      · exfalso
        have hD_tot : ∀ u : V, ∃ w ∈ D, R u w := fun u => by
          have : u ∈ AD := hAD_univ ▸ Set.mem_univ u
          exact this
        have hD_mem : D.toFinset ∈ validC := by
          simp only [validC, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
          exact ⟨hD_alg, hD_tot, fun w hw => hC_full w (hD_ssubC.1 hw),
            fun w hw => hC_disj w (hD_ssubC.1 hw)⟩
        have hlt : D.toFinset.card < Cfin.card := Finset.card_lt_card
          ⟨fun x hx => hD_ssubC.1 (Set.mem_toFinset.mp hx), fun hsub' =>
            hD_ssubC.2 fun x hx => Set.mem_toFinset.mp (hsub' hx)⟩
        have hle := hC_min D.toFinset hD_mem
        omega
      · exact ⟨AD, hAD_ne, ⟨Set.subset_univ _, fun h => hAD_univ (Set.Subset.antisymm
          (Set.subset_univ _) h)⟩, hAD_abs⟩

end Absorption

/-! ### Section 3: Shifted-odd-walk obstruction and the Minimal-Triangle Factor Theorem -/

section LoopLemma

/-- Iterated graph neighborhood `N^r(B)`. -/
private def iterN (G : _root_.SimpleGraph V) (B : Set V) : ℕ → Set V
  | 0 => B
  | r + 1 => {v : V | ∃ u ∈ iterN G B r, G.Adj u v}

/-- Build a closed walk of length `m` in `H` from a cyclic list of `m` adjacencies. -/
private lemma exists_closed_walk_of_cyclic_adj {W : Type*} {H : _root_.SimpleGraph W}
    {m : ℕ} (hm : 0 < m) (y : Fin m → W)
    (hadj : ∀ i : Fin m, H.Adj (y i) (y ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∃ w : H.Walk (y ⟨0, hm⟩) (y ⟨0, hm⟩), w.length = m := by
  have hbuild : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ w : H.Walk (y ⟨0, hm⟩) (y ⟨r % m, Nat.mod_lt _ hm⟩), w.length = r := by
    intro r
    induction r with
    | zero =>
      intro _
      have h0 : (⟨0 % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.zero_mod m)
      exact ⟨(_root_.SimpleGraph.Walk.nil : H.Walk (y ⟨0, hm⟩) (y ⟨0, hm⟩)).copy rfl
        (congrArg y h0.symm), by simp⟩
    | succ r ih =>
      intro hr
      obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le hr)
      have hmod : (r % m + 1) % m = (r + 1) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hstep : H.Adj (y ⟨r % m, Nat.mod_lt _ hm⟩) (y ⟨(r + 1) % m, Nat.mod_lt _ hm⟩) := by
        simpa [hmod] using hadj ⟨r % m, Nat.mod_lt _ hm⟩
      exact ⟨w.append (.cons hstep .nil), by simp [hw]⟩
  obtain ⟨w, hw⟩ := hbuild m le_rfl
  have h0 : (⟨m % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext (Nat.mod_self m)
  exact ⟨w.copy rfl (congrArg y h0), by simpa using hw⟩

/-- **Shifted-Odd-Walk Obstruction**: in a finite connected simple graph `G` containing a triangle
where every edge lies in a triangle and every proper subalgebra of `(V, IdemPol(G))` induces a
bipartite subgraph, `(V, IdemPol(G))` admits no proper absorbing subalgebra. -/
theorem not_exists_proper_absorbing_of_minimal_triangle [Finite V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (htri : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (hbip : ∀ S : Set V, S ⊂ Set.univ → IsSubalgebra G S → (G.induce S).IsBipartite) :
    ¬ ∃ B : Set V, B.Nonempty ∧ B ⊂ Set.univ ∧ Absorbs G B Set.univ := by
  have : Fintype V := Fintype.ofFinite V
  classical
  rintro ⟨B, hB_ne, hB_ssub, _, hB_alg, k, hk, q, hq_pol, hq_idem, hq_abs⟩
  let N := iterN G B
  have hdeg : ∀ u : V, ∃ v : V, G.Adj u v := fun u => by
    by_cases hua : u = a
    · subst hua; exact ⟨b, hab⟩
    · obtain ⟨p⟩ := hconn u a
      cases p with
      | nil => exact (hua rfl).elim
      | cons huv _ => exact ⟨_, huv⟩
  have hiterN_ne : ∀ r, (N r).Nonempty := by
    intro r
    induction r with
    | zero => exact hB_ne
    | succ r ih =>
      rcases ih with ⟨u, hu⟩
      rcases hdeg u with ⟨v, huv⟩
      exact ⟨v, u, hu, huv⟩
  have hiterN_alg : ∀ r, IsSubalgebra G (N r) := by
    intro r
    induction r with
    | zero => exact hB_alg
    | succ r ih =>
      intro m hm f hf hidem xs hxs
      choose us husN husAdj using hxs
      exact ⟨f us, ih m hm f hf hidem us husN,
        (isPolymorphism_edgeRel_iff G f).mp hf us xs husAdj⟩
  have hiterN_abs : ∀ r (i : Fin k) (xs : Fin k → V),
      (∀ j, j ≠ i → xs j ∈ N r) → q xs ∈ N r := by
    intro r
    induction r with
    | zero => intro i xs hxs; exact hq_abs i xs (Set.mem_univ _) hxs
    | succ r ih =>
      intro i xs hxs
      have hex : ∀ j : Fin k, ∃ u : V, (j ≠ i → u ∈ N r) ∧ G.Adj u (xs j) := fun j =>
        if hj : j = i then
          let ⟨u, hu⟩ := hdeg (xs j)
          ⟨u, fun h => (h hj).elim, hu.symm⟩
        else
          let ⟨u, huN, huAdj⟩ := hxs j hj
          ⟨u, fun _ => huN, huAdj⟩
      choose us husN husAdj using hex
      exact ⟨q us, ih i us (fun j hj => husN j hj),
        (isPolymorphism_edgeRel_iff G q).mp hq_pol us xs husAdj⟩
  have hiterN_walk : ∀ r u v, u ∈ B → walkRel G r u v → v ∈ N r := by
    intro r
    induction r with
    | zero =>
      intro u v hu ⟨w, hw⟩
      rwa [← _root_.SimpleGraph.Walk.eq_of_length_eq_zero hw]
    | succ r ih =>
      intro u v hu hwalk
      obtain ⟨z, hzv, hz_walk⟩ := walkRel_succ_iff.mp (walkRel_symm hwalk)
      exact ⟨z, ih u z hu (walkRel_symm hz_walk), hzv.symm⟩
  -- At `L = 2 * |V| + 3`, `N L = Set.univ`.
  let L : ℕ := 2 * Fintype.card V + 3
  have hL_univ : N L = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    rcases hB_ne with ⟨b₀, hb₀⟩
    exact hiterN_walk L b₀ v hb₀ (walkRel_all_of_connected_triangle hconn hab hbc hca le_rfl b₀ v)
  -- Pick the largest `j < L` such that `N j ≠ Set.univ`.
  let properJs : Finset ℕ := (Finset.range L).filter fun j => N j ≠ Set.univ
  have h0_mem : 0 ∈ properJs := by
    simp only [properJs, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, fun hEq => hB_ssub.2 (hEq ▸ subset_rfl)⟩
  obtain ⟨j, hj_mem, hj_max⟩ := Finset.exists_max_image properJs id ⟨0, h0_mem⟩
  simp only [properJs, Finset.mem_filter, Finset.mem_range] at hj_mem
  have hj_succ : N (j + 1) = Set.univ := by
    by_cases hlt : j + 1 < L
    · by_contra hne
      have hmem' : j + 1 ∈ properJs := by
        simp only [properJs, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, hne⟩
      have hle := hj_max (j + 1) hmem'
      simp only [id_eq] at hle
      omega
    · have hEq : j + 1 = L := by omega
      rwa [hEq]
  -- Pick `u ∈ N j`; since `N (j + 1) = univ`, `u` has a neighbor `w ∈ N j`,
  -- and `{u, w}` lies in a triangle `{u, w, z}`.
  obtain ⟨u, hu⟩ := hiterN_ne j
  have hu_next : u ∈ N (j + 1) := hj_succ ▸ Set.mem_univ u
  rcases hu_next with ⟨w, hw, hwu⟩
  obtain ⟨z, hzu, hzw⟩ := htri u w hwu.symm
  -- Shifted odd walk of length `M = 2 * k + 1` staying inside `N j`.
  let M : ℕ := 2 * k + 1
  have hM_pos : 0 < M := by omega
  let seqNat : ℕ → V := fun n => if n = 0 then z else if n % 2 = 1 then u else w
  let seq : Fin M → V := fun r => seqNat r.val
  have hseq_adj : ∀ r : Fin M, G.Adj (seq r) (seq ⟨(r.val + 1) % M, Nat.mod_lt _ hM_pos⟩) := by
    intro r
    change G.Adj (seqNat r.val) (seqNat ((r.val + 1) % M))
    by_cases hr0 : r.val = 0
    · have h1 : (r.val + 1) % M = 1 := by
        rw [hr0, Nat.zero_add, Nat.mod_eq_of_lt (by dsimp [M]; omega)]
      rw [h1, hr0]
      simpa [seqNat] using hzu.symm
    · by_cases hrLast : r.val = 2 * k
      · have h0 : (r.val + 1) % M = 0 := by
          have : r.val + 1 = M := by dsimp [M]; omega
          rw [this, Nat.mod_self]
        have hpar : ¬ (r.val % 2 = 1) := by omega
        rw [h0]
        simp only [seqNat, hr0, hpar, ↓reduceIte]
        exact hzw
      · have hlt : r.val + 1 < M := by have := r.isLt; dsimp [M] at this ⊢; omega
        have hmod : (r.val + 1) % M = r.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hmod]
        have hne1 : r.val + 1 ≠ 0 := by omega
        by_cases hodd : r.val % 2 = 1
        · have heven : ¬ ((r.val + 1) % 2 = 1) := by omega
          simp only [seqNat, hr0, hne1, hodd, heven, ↓reduceIte]
          exact hwu.symm
        · have hodd' : (r.val + 1) % 2 = 1 := by omega
          simp only [seqNat, hr0, hne1, hodd, hodd', ↓reduceIte]
          exact hwu
  have hseq_mem : ∀ r : Fin M, r.val ≠ 0 → seq r ∈ N j := by
    intro r hr0
    simp only [seq, seqNat, hr0, ↓reduceIte]
    split_ifs <;> assumption
  let y : Fin M → V := fun i =>
    q (fun s : Fin k => seq ⟨(i.val + s.val) % M, Nat.mod_lt _ hM_pos⟩)
  have hy_mem : ∀ i : Fin M, y i ∈ N j := by
    intro i
    by_cases hzero : ∃ s₀ : Fin k, (i.val + s₀.val) % M = 0
    · obtain ⟨s₀, hs₀⟩ := hzero
      refine hiterN_abs j s₀ _ fun s hs => hseq_mem _ ?_
      intro hmod
      apply hs
      apply Fin.ext
      have hi : i.val < 2 * k + 1 := i.isLt
      have hs1 : s.val < k := s.isLt
      have hs2 : s₀.val < k := s₀.isLt
      obtain ⟨q₁, hq₁⟩ := Nat.dvd_of_mod_eq_zero hmod
      obtain ⟨q₂, hq₂⟩ := Nat.dvd_of_mod_eq_zero hs₀
      have hq₁_le : q₁ ≤ 1 := by
        by_contra hgt; have hle : M * 2 ≤ M * q₁ := Nat.mul_le_mul_left M (by omega)
        dsimp [M] at hle hq₁; omega
      have hq₂_le : q₂ ≤ 1 := by
        by_contra hgt; have hle : M * 2 ≤ M * q₂ := Nat.mul_le_mul_left M (by omega)
        dsimp [M] at hle hq₂; omega
      dsimp [M] at hq₁ hq₂
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq₁_le with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq₂_le with rfl | rfl <;> omega
    · push Not at hzero
      exact hiterN_alg j k hk q hq_pol hq_idem _ fun s => hseq_mem _ (hzero s)
  have hy_adj : ∀ i : Fin M, G.Adj (y i) (y ⟨(i.val + 1) % M, Nat.mod_lt _ hM_pos⟩) := by
    intro i
    refine (isPolymorphism_edgeRel_iff G q).mp hq_pol _ _ fun s => ?_
    have hmod : ((i.val + s.val) % M + 1) % M = ((i.val + 1) % M + s.val) % M := by
      rw [Nat.add_mod ((i.val + s.val) % M), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod ((i.val + 1) % M), Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    simpa [hmod] using hseq_adj ⟨(i.val + s.val) % M, Nat.mod_lt _ hM_pos⟩
  -- Project `y` into `G.induce (N j)` to get an odd closed walk of length `M = 2k + 1`.
  let ySub : Fin M → N j := fun i => ⟨y i, hy_mem i⟩
  obtain ⟨walk, hwalk_len⟩ := exists_closed_walk_of_cyclic_adj (H := G.induce (N j)) hM_pos ySub
    (fun i => hy_adj i)
  have hj_ssub : N j ⊂ Set.univ := ⟨Set.subset_univ _, fun h => hj_mem.2
    (Set.Subset.antisymm (Set.subset_univ _) h)⟩
  have hbip_j : (G.induce (N j)).IsBipartite := hbip (N j) hj_ssub (hiterN_alg j)
  have heven : Even walk.length :=
    (_root_.SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip_j) _ walk
  rw [hwalk_len] at heven
  rcases heven with ⟨r, hr⟩
  omega

/-- **Minimal-Triangle Factor Theorem (Symmetric Loop Lemma)**: if `G` is a finite connected simple
graph containing a triangle such that every edge lies in a triangle and every proper subalgebra of
`(V, IdemPol(G))` induces a bipartite subgraph, then `(V, IdemPol(G))` admits a two-element
projection factor (`2 ∈ HS(V, IdemPol(G))`). -/
theorem hasTwoProjFactor_of_minimal_triangle [Finite V] {G : _root_.SimpleGraph V}
    (hconn : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (htri : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w)
    (hbip : ∀ S : Set V, S ⊂ Set.univ → IsSubalgebra G S → (G.induce S).IsBipartite) :
    HasTwoProjFactor G := by
  by_contra hno
  obtain ⟨k, hk, t, ht_pol, ht_tay⟩ :=
    exists_taylorOp_of_not_hasTwoProjFactor hno
  exact not_exists_proper_absorbing_of_minimal_triangle hconn hab hbc hca htri hbip
    (exists_proper_absorbing_of_symmetric_linked hk ht_pol ht_tay hconn hab hbc hca)

end LoopLemma

end SimpleGraph

end PaperLib
