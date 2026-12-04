/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.Ultrafilter.Basic

import PaperLib.ModelTheory.Semantics.Diagram.Basic
import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import Mathlib.Data.Rat.Init
import TauCeti.ModelTheory.Complexity

/-!
# Ultraproducts, Łoś's Theorem, Compactness, and Łoś–Tarski Preservation

This module develops a reusable API for first-order ultraproducts on Mathlib's canonical
carrier `(u : Filter I).Product M`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Ultraproduct carrier and functoriality**: `UltraproductCarrier`, quotient projection `mk`,
   equality criterion `mk_eq_mk_iff`, term realization `term_realize_mk`, expansion compatibility
   `isExpansionOn_ultraproduct`, functorial maps (`mapHom`, `mapEmbedding`, `mapEquiv`),
   principal ultrafilter isomorphism `pureUltraproductEquiv`, and finite-index / finite-structure
   rigidity (`finiteIndexUltraproductEquiv`, `finiteStructureUltrapowerEquiv`).
2. **Łoś's theorem**: direct structural induction on `FirstOrder.Language.BoundedFormula`
   (`losTheorem_boundedFormula_iff`, `losTheorem_formula_iff`, `losTheorem_satisfies_iff`),
   agreement with `Ultraproduct.sentence_realize`, and transfer lemmas for Boolean connectives,
   existential formulas, theories, and universal/existential fragments.
3. **Diagonal elementary embedding and proper extensions**: `ultrapowerDiag`,
   `ultrapowerDiag_isElementaryEmbedding`, Tarski's elementary equivalence
   `ultrapower_elementarilyEquivalent`, and non-surjectivity witnesses including the nonstandard
   element `[(id : ℕ → ℕ)]` dominating all standard naturals in `(ℕ, ≤)`.
4. **Compactness via ultraproducts**: direct finite-subtheory filter `finSubtheoryFilter`,
   ultrafilter extension, `compactness_via_ultraproducts`, indexed-union and entailment
   compactness, plus a nonstandard non-well-founded linear order modeling `Th(ℕ, ≤)`.
5. **Łoś–Tarski universal class characterization**: `losTarski_universalClass_iff` characterizing
   universal classes as classes closed under embeddings (equivalently substructures and
   isomorphisms) and ultraproducts, bridging to
   `PaperLib.ModelTheory.Semantics.Diagram.LosTarski`, with positive witnesses
   (`Theory.simpleGraph`, `Language.order.linearOrderTheory`) and negative witnesses
   (`Language.order.dlo` and the existential loop-graph theory).
-/

public section

universe u v u' v' w w₁ w₂ w₃

open FirstOrder FirstOrder.Language Filter

namespace PaperLib.ModelTheory.UltraproductFraisse

/-! ## Section 1: Ultraproduct Carrier, Quotient API, and Functoriality -/

section Carrier

variable {L : Language.{u, v}} {I : Type w₁}

/-- Canonical carrier of the ultraproduct `∏ M_i / u`, wrapping Mathlib's
`(u : Filter I).Product M`. -/
abbrev UltraproductCarrier (u : Ultrafilter I) (M : I → Type w₂) : Type (max w₁ w₂) :=
  (u : Filter I).Product M

/-- Definitional unfolding of `UltraproductCarrier`. -/
theorem ultraproductCarrier_def (u : Ultrafilter I) (M : I → Type w₂) :
    UltraproductCarrier u M = (u : Filter I).Product M := rfl

/-- Canonical quotient projection from `∀ i, M i` into `UltraproductCarrier u M`. -/
@[expose]
def mk (u : Ultrafilter I) (M : I → Type w₂) (f : ∀ i, M i) : UltraproductCarrier u M :=
  (f : (u : Filter I).Product M)

/-- Definitional unfolding of `mk`. -/
theorem mk_def (u : Ultrafilter I) (M : I → Type w₂) :
    mk u M = fun f : ∀ i, M i ↦ (f : (u : Filter I).Product M) := rfl

/-- Applying `mk` to a family `f` yields its quotient class in `(u : Filter I).Product M`. -/
@[simp]
theorem mk_apply (u : Ultrafilter I) (M : I → Type w₂) (f : ∀ i, M i) :
    mk u M f = (f : (u : Filter I).Product M) := rfl

/-- The quotient projection `mk` is surjective. -/
theorem mk_surjective (u : Ultrafilter I) (M : I → Type w₂) : Function.Surjective (mk u M) :=
  Quotient.exists_rep

/-- Every element of `UltraproductCarrier u M` has a representative in `∀ i, M i`. -/
theorem exists_rep {u : Ultrafilter I} {M : I → Type w₂} (x : UltraproductCarrier u M) :
    ∃ f : ∀ i, M i, mk u M f = x :=
  Quotient.exists_rep x

/-- Two representatives define the same ultraproduct class iff they agree `u`-almost everywhere. -/
theorem mk_eq_mk_iff {u : Ultrafilter I} {M : I → Type w₂} {f g : ∀ i, M i} :
    mk u M f = mk u M g ↔ ∀ᶠ i in u, f i = g i :=
  Quotient.eq''

/-- The ultraproduct of a family of nonempty types is nonempty. -/
theorem ultraproductCarrier_nonempty (u : Ultrafilter I) (M : I → Type w₂)
    [hM : ∀ i, Nonempty (M i)] : Nonempty (UltraproductCarrier u M) :=
  ⟨mk u M fun i ↦ Classical.choice (hM i)⟩

/-- An ultraproduct is nonempty iff every coordinate fiber is nonempty. -/
theorem ultraproductCarrier_nonempty_iff (u : Ultrafilter I) (M : I → Type w₂) :
    Nonempty (UltraproductCarrier u M) ↔ ∀ i, Nonempty (M i) :=
  ⟨fun ⟨x⟩ i ↦ let ⟨f, _⟩ := exists_rep x; ⟨f i⟩,
    fun hM ↦ ⟨mk u M fun i ↦ Classical.choice (hM i)⟩⟩

/-- Every ultrafilter on `I` witnesses that `I` is nonempty. -/
theorem nonempty_index_of_ultrafilter (u : Ultrafilter I) : Nonempty I :=
  let ⟨i, _⟩ := Filter.nonempty_of_mem u.univ_sets; ⟨i⟩

/-- Coordinatewise interpretation of a function symbol on quotient classes. -/
theorem funMap_mk {M : I → Type w₂} [∀ i, L.Structure (M i)] {u : Ultrafilter I} {n : ℕ}
    (f : L.Functions n) (x : Fin n → ∀ i, M i) :
    Structure.funMap f (fun k ↦ mk u M (x k)) =
      mk u M (fun i ↦ Structure.funMap f (fun k ↦ x k i)) :=
  Ultraproduct.funMap_cast f x

/-- Coordinatewise interpretation of a relation symbol on quotient classes. -/
theorem relMap_mk_iff {M : I → Type w₂} [∀ i, L.Structure (M i)] {u : Ultrafilter I} {n : ℕ}
    (r : L.Relations n) (x : Fin n → ∀ i, M i) :
    Structure.RelMap r (fun k ↦ mk u M (x k)) ↔
      ∀ᶠ i in u, Structure.RelMap r (fun k ↦ x k i) := by
  change Structure.RelMap r (fun k ↦ (x k : (u : Filter I).Product M)) ↔ _
  apply relMap_quotient_mk'

/-- Term realization in an ultraproduct agrees with the class of coordinatewise realizations,
proved directly by structural induction on terms. -/
theorem term_realize_mk {M : I → Type w₂} [∀ i, L.Structure (M i)] {u : Ultrafilter I}
    {β : Type*} (x : β → ∀ i, M i) (t : L.Term β) :
    t.realize (fun b ↦ mk u M (x b)) = mk u M (fun i ↦ t.realize (fun b ↦ x b i)) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.realize, ih]
    exact funMap_mk f (fun k i ↦ (ts k).realize (fun b ↦ x b i))

/-- Expansion compatibility: if `ϕ : L →ᴸ L'` is a language homomorphism and each `M i` is a
`ϕ`-expansion, then `UltraproductCarrier u M` is also a `ϕ`-expansion. -/
theorem isExpansionOn_ultraproduct {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    {M : I → Type w₂} [∀ i, L.Structure (M i)] [∀ i, L'.Structure (M i)]
    [∀ i, ϕ.IsExpansionOn (M i)] (u : Ultrafilter I) :
    ϕ.IsExpansionOn (UltraproductCarrier u M) where
  map_onFunction {n} f x := by
    choose g hg using fun k : Fin n ↦ exists_rep (x k)
    have hx : x = fun k ↦ mk u M (g k) := funext fun k ↦ (hg k).symm
    rw [hx, funMap_mk, funMap_mk]; simp only [LHom.map_onFunction]
  map_onRelation {n} r x := by
    choose g hg using fun k : Fin n ↦ exists_rep (x k)
    have hx : x = fun k ↦ mk u M (g k) := funext fun k ↦ (hg k).symm
    rw [hx, relMap_mk_iff, relMap_mk_iff]; simp only [LHom.map_onRelation]

/-- Functorial action of an indexed family of `L`-homomorphisms on ultraproducts. -/
def mapHom {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (f : ∀ i, M i →[L] N i) :
    UltraproductCarrier u M →[L] UltraproductCarrier u N where
  toFun := Quotient.lift (fun g ↦ mk u N (fun i ↦ f i (g i))) fun _ _ hg ↦
    mk_eq_mk_iff.mpr (hg.mono fun i hi ↦ congrArg (f i) hi)
  map_fun' {n} fn x := by
    choose g hg using fun k : Fin n ↦ exists_rep (x k)
    have hx : x = fun k ↦ mk u M (g k) := funext fun k ↦ (hg k).symm
    rw [hx, funMap_mk]
    change mk u N (fun i ↦ f i (Structure.funMap fn (fun k ↦ g k i))) =
      Structure.funMap fn (fun k ↦ mk u N (fun i ↦ f i (g k i)))
    rw [funMap_mk]; congr 1; funext i; exact (f i).map_fun fn (fun k ↦ g k i)
  map_rel' {n} r x hrx := by
    choose g hg using fun k : Fin n ↦ exists_rep (x k)
    have hx : x = fun k ↦ mk u M (g k) := funext fun k ↦ (hg k).symm
    rw [hx] at hrx ⊢; rw [relMap_mk_iff] at hrx
    change Structure.RelMap r (fun k ↦ mk u N (fun i ↦ f i (g k i)))
    rw [relMap_mk_iff]; exact hrx.mono fun i hi ↦ (f i).map_rel r (fun k ↦ g k i) hi

/-- Action of `mapHom` on quotient classes. -/
theorem mapHom_mk {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (f : ∀ i, M i →[L] N i) (g : ∀ i, M i) :
    mapHom u f (mk u M g) = mk u N (fun i ↦ f i (g i)) := by
  unfold mapHom; rfl

/-- `mapHom` preserves identities and composition. -/
theorem mapHom_id_and_comp {M : I → Type w₂} {N : I → Type w₃} {P : I → Type*}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)] [∀ i, L.Structure (P i)]
    (u : Ultrafilter I) (h : ∀ i, N i →[L] P i) (f : ∀ i, M i →[L] N i) :
    mapHom u (fun i ↦ Hom.id L (M i)) = Hom.id L (UltraproductCarrier u M) ∧
      mapHom u (fun i ↦ (h i).comp (f i)) = (mapHom u h).comp (mapHom u f) :=
  ⟨by ext x; obtain ⟨g, rfl⟩ := exists_rep x; rw [mapHom_mk]; rfl,
   by ext x; obtain ⟨g, rfl⟩ := exists_rep x; rw [mapHom_mk]; rfl⟩

/-- Functorial action of an indexed family of `L`-embeddings on ultraproducts. -/
def mapEmbedding {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (f : ∀ i, M i ↪[L] N i) :
    UltraproductCarrier u M ↪[L] UltraproductCarrier u N where
  toFun := mapHom u (fun i ↦ (f i).toHom)
  inj' x y hxy := by
    obtain ⟨g₁, rfl⟩ := exists_rep x; obtain ⟨g₂, rfl⟩ := exists_rep y
    rw [mapHom_mk, mapHom_mk, mk_eq_mk_iff] at hxy
    exact mk_eq_mk_iff.mpr (hxy.mono fun i hi ↦ (f i).injective hi)
  map_fun' {n} fn x := (mapHom u (fun i ↦ (f i).toHom)).map_fun fn x
  map_rel' {n} r x := by
    choose g hg using fun k : Fin n ↦ exists_rep (x k)
    have hx : x = fun k ↦ mk u M (g k) := funext fun k ↦ (hg k).symm
    rw [hx, relMap_mk_iff]
    have hcomp : (⇑(mapHom u (fun i ↦ (f i).toHom)) ∘ fun k ↦ mk u M (g k)) =
        fun k ↦ mk u N (fun i ↦ f i (g k i)) :=
      funext fun k ↦ mapHom_mk u (fun i ↦ (f i).toHom) (g k)
    rw [hcomp, relMap_mk_iff]
    exact eventually_congr (Filter.Eventually.of_forall fun i ↦ (f i).map_rel r (fun k ↦ g k i))

/-- Action of `mapEmbedding` on quotient classes. -/
theorem mapEmbedding_mk {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (f : ∀ i, M i ↪[L] N i) (g : ∀ i, M i) :
    mapEmbedding u f (mk u M g) = mk u N (fun i ↦ f i (g i)) := by
  unfold mapEmbedding; exact mapHom_mk u (fun i ↦ (f i).toHom) g

/-- Functorial action of an indexed family of `L`-isomorphisms on ultraproducts. -/
def mapEquiv {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (e : ∀ i, M i ≃[L] N i) :
    UltraproductCarrier u M ≃[L] UltraproductCarrier u N where
  toFun := mapHom u (fun i ↦ (e i).toHom)
  invFun := mapHom u (fun i ↦ (e i).symm.toHom)
  left_inv x := by
    obtain ⟨g, rfl⟩ := exists_rep x; rw [mapHom_mk, mapHom_mk]
    congr 1; funext i; exact (e i).left_inv (g i)
  right_inv y := by
    obtain ⟨g, rfl⟩ := exists_rep y; rw [mapHom_mk, mapHom_mk]
    congr 1; funext i; exact (e i).right_inv (g i)
  map_fun' {n} fn x := (mapHom u (fun i ↦ (e i).toHom)).map_fun fn x
  map_rel' {n} r x := (mapEmbedding u (fun i ↦ (e i).toEmbedding)).map_rel r x

/-- Action of `mapEquiv` on quotient classes. -/
theorem mapEquiv_mk {M : I → Type w₂} {N : I → Type w₃}
    [∀ i, L.Structure (M i)] [∀ i, L.Structure (N i)]
    (u : Ultrafilter I) (e : ∀ i, M i ≃[L] N i) (g : ∀ i, M i) :
    mapEquiv u e (mk u M g) = mk u N (fun i ↦ e i (g i)) := by
  unfold mapEquiv; exact mapHom_mk u (fun i ↦ (e i).toHom) g

/-- Principal ultrafilter isomorphism: for nonempty factors `M i`, the ultraproduct along
`pure i₀` is canonically isomorphic to `M i₀`. -/
noncomputable def pureUltraproductEquiv {M : I → Type w₂}
    [∀ i, L.Structure (M i)] [hM : ∀ i, Nonempty (M i)] (i₀ : I) :
    M i₀ ≃[L] UltraproductCarrier (pure i₀) M := by
  classical
  refine
    { toFun := fun m ↦ mk (pure i₀) M fun i ↦ if h : i = i₀ then h ▸ m else Classical.choice (hM i)
      invFun := Quotient.lift (fun g ↦ g i₀) fun _ _ hg ↦ by
        change ∀ᶠ i in (pure i₀ : Filter I), _ at hg
        simpa only [Filter.eventually_pure] using hg
      left_inv := fun m ↦ by
        change (if h : i₀ = i₀ then h ▸ m else Classical.choice (hM i₀)) =
          m; simp only [↓reduceDIte]
      right_inv := fun x ↦ by
        obtain ⟨g, rfl⟩ := exists_rep x
        change mk (pure i₀) M (fun i ↦ if h : i = i₀ then h ▸ g i₀ else Classical.choice (hM i)) =
          mk (pure i₀) M g
        rw [mk_eq_mk_iff]; simp only [Ultrafilter.coe_pure, Filter.eventually_pure, ↓reduceDIte]
      map_fun' := fun {n} fn x ↦ ?_
      map_rel' := fun {n} r x ↦ ?_ }
  · change mk (pure i₀) M
        (fun i ↦ if h : i = i₀ then h ▸ Structure.funMap fn x else Classical.choice (hM i)) =
      Structure.funMap fn (fun k ↦ mk (pure i₀) M
        (fun i ↦ if h : i = i₀ then h ▸ x k else Classical.choice (hM i)))
    rw [funMap_mk, mk_eq_mk_iff]
    simp only [Ultrafilter.coe_pure, Filter.eventually_pure, ↓reduceDIte]
  · change Structure.RelMap r (fun k ↦ mk (pure i₀) M
        (fun i ↦ if h : i = i₀ then h ▸ x k else Classical.choice (hM i))) ↔
      Structure.RelMap r x
    rw [relMap_mk_iff]; simp only [Ultrafilter.coe_pure, Filter.eventually_pure, ↓reduceDIte]

/-- Action of `pureUltraproductEquiv` on elements of `M i₀`: it sends `m` to the quotient class of
any family `g` with `g i₀ = m`. -/
theorem pureUltraproductEquiv_apply {M : I → Type w₂}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (i₀ : I) (m : M i₀) (g : ∀ i, M i)
    (hg : g i₀ = m) :
    pureUltraproductEquiv (L := L) (M := M) i₀ m = mk (pure i₀) M g := by
  have h : (pureUltraproductEquiv (L := L) (M := M) i₀).symm (mk (pure i₀) M g) = m := by
    unfold pureUltraproductEquiv; exact hg
  rw [← h]
  exact (pureUltraproductEquiv (L := L) (M := M) i₀).right_inv (mk (pure i₀) M g)

/-- Evaluation of the inverse of `pureUltraproductEquiv` on quotient classes. -/
theorem pureUltraproductEquiv_symm_mk {M : I → Type w₂}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (i₀ : I) (g : ∀ i, M i) :
    (pureUltraproductEquiv (L := L) (M := M) i₀).symm (mk (pure i₀) M g) = g i₀ := by
  unfold pureUltraproductEquiv; rfl

/-- Principal ultrapower isomorphism without nonemptiness hypothesis. -/
def pureUltrapowerEquiv (M : Type w₂) [L.Structure M] (i₀ : I) :
    M ≃[L] UltraproductCarrier (pure i₀) (fun _ : I ↦ M) where
  toFun m := mk (pure i₀) (fun _ ↦ M) (fun _ ↦ m)
  invFun := Quotient.lift (fun g ↦ g i₀) fun _ _ hg ↦ by
    change ∀ᶠ i in (pure i₀ : Filter I), _ at hg
    simpa only [Filter.eventually_pure] using hg
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨g, rfl⟩ := exists_rep x
    change mk (pure i₀) (fun _ ↦ M) (fun _ ↦ g i₀) = mk (pure i₀) (fun _ ↦ M) g
    rw [mk_eq_mk_iff]; simp only [Ultrafilter.coe_pure, Filter.eventually_pure]
  map_fun' {n} fn x := by
    change mk (pure i₀) (fun _ ↦ M) (fun _ ↦ Structure.funMap fn x) =
      Structure.funMap fn (fun k ↦ mk (pure i₀) (fun _ ↦ M) (fun _ ↦ x k))
    rw [funMap_mk, mk_eq_mk_iff]; simp only [Ultrafilter.coe_pure, Filter.eventually_pure]
  map_rel' {n} r x := by
    change Structure.RelMap r (fun k ↦ mk (pure i₀) (fun _ ↦ M) (fun _ ↦ x k)) ↔
      Structure.RelMap r x
    rw [relMap_mk_iff]; simp only [Ultrafilter.coe_pure, Filter.eventually_pure]

/-- Action of `pureUltrapowerEquiv` on elements of `M`. -/
@[simp]
theorem pureUltrapowerEquiv_apply (M : Type w₂) [L.Structure M] (i₀ : I) (m : M) :
    pureUltrapowerEquiv (L := L) M i₀ m = mk (pure i₀) (fun _ ↦ M) (fun _ ↦ m) := by
  unfold pureUltrapowerEquiv; rfl

/-- Finite-index rigidity: every ultraproduct over a finite index type `I` is isomorphic to one
of its factor structures `M i₀`. -/
theorem finiteIndexUltraproductEquiv [Finite I] {M : I → Type w₂}
    [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] (u : Ultrafilter I) :
    ∃ i₀ : I, Nonempty (M i₀ ≃[L] UltraproductCarrier u M) := by
  obtain ⟨i₀, rfl⟩ := Ultrafilter.eq_pure_of_finite u
  exact ⟨i₀, ⟨pureUltraproductEquiv i₀⟩⟩

/-- Finite-structure rigidity: every ultrapower of a finite structure `M` is canonically
isomorphic to `M` via the diagonal map. -/
noncomputable def finiteStructureUltrapowerEquiv (M : Type w₂) [L.Structure M] [Finite M]
    (u : Ultrafilter I) : M ≃[L] UltraproductCarrier u (fun _ : I ↦ M) := by
  have hbij : Function.Bijective (fun m : M ↦ mk u (fun _ : I ↦ M) (fun _ ↦ m)) := by
    refine ⟨fun _ _ hm ↦ Filter.eventually_const.mp (mk_eq_mk_iff.mp hm), fun x ↦ ?_⟩
    obtain ⟨g, rfl⟩ := exists_rep x
    have hex : ∀ᶠ i in u, ∃ m : M, g i = m := Filter.Eventually.of_forall fun i ↦ ⟨g i, rfl⟩
    obtain ⟨m, hm⟩ := Ultrafilter.eventually_exists_iff.mp hex
    exact ⟨m, mk_eq_mk_iff.mpr (hm.mono fun _ hi ↦ hi.symm)⟩
  refine
    { toEquiv := Equiv.ofBijective _ hbij
      map_fun' := fun {n} fn x ↦ by
        change mk u (fun _ ↦ M) (fun _ ↦ Structure.funMap fn x) =
          Structure.funMap fn (fun k ↦ mk u (fun _ ↦ M) (fun _ ↦ x k))
        rw [funMap_mk]
      map_rel' := fun {n} r x ↦ by
        change Structure.RelMap r (fun k ↦ mk u (fun _ ↦ M) (fun _ ↦ x k)) ↔ Structure.RelMap r x
        rw [relMap_mk_iff, Filter.eventually_const] }

/-- Action of `finiteStructureUltrapowerEquiv` on elements of `M`. -/
@[simp]
theorem finiteStructureUltrapowerEquiv_apply (M : Type w₂) [L.Structure M] [Finite M]
    (u : Ultrafilter I) (m : M) :
    finiteStructureUltrapowerEquiv (L := L) M u m = mk u (fun _ ↦ M) (fun _ ↦ m) := by
  unfold finiteStructureUltrapowerEquiv; rfl

end Carrier

/-! ## Section 2: Łoś's Theorem via Direct Structural Induction -/

section LosTheorem

variable {L : Language.{u, v}} {I : Type w₁} {M : I → Type w₂} [∀ i, L.Structure (M i)]

private theorem sum_elim_apply_eq {β : Type*} {n : ℕ}
    (v : β → ∀ i, M i) (xs : Fin n → ∀ i, M i) (i : I) :
    Sum.elim (fun b ↦ v b i) (fun k ↦ xs k i) = fun z ↦ Sum.elim v xs z i := by
  funext z; cases z <;> rfl

private theorem fin_snoc_apply_eq {n : ℕ} (xs : Fin n → ∀ i, M i) (g : ∀ i, M i) (i : I) :
    (fun k : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ ∀ j, M j) xs g) k i) =
      Fin.snoc (fun k : Fin n ↦ xs k i) (g i) := by
  funext k
  refine Fin.lastCases (by simp only [Fin.snoc_last]) (fun j ↦ by simp only [Fin.snoc_castSucc]) k

/-- **Łoś's theorem for bounded formulas**, proved directly by structural induction on
`FirstOrder.Language.BoundedFormula` (`falsum`, `equal`, `rel`, `imp`, `all`), using choice in
the universal quantifier step. -/
theorem losTheorem_boundedFormula_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n)
    (v : β → ∀ i, M i) (xs : Fin n → ∀ i, M i) :
    φ.Realize (fun b ↦ mk u M (v b)) (fun k ↦ mk u M (xs k)) ↔
      ∀ᶠ i in u, φ.Realize (fun b ↦ v b i) (fun k ↦ xs k i) := by
  induction φ with
  | falsum => simp only [BoundedFormula.Realize, Filter.eventually_const]
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    have hcomp : Sum.elim (fun b ↦ mk u M (v b)) (fun k ↦ mk u M (xs k)) =
        fun z ↦ mk u M (Sum.elim v xs z) := by funext z; cases z <;> rfl
    rw [hcomp, term_realize_mk, term_realize_mk, mk_eq_mk_iff]
    exact eventually_congr (Filter.Eventually.of_forall fun _ ↦ by simp only [sum_elim_apply_eq])
  | rel r ts =>
    simp only [BoundedFormula.Realize]
    have hcomp : Sum.elim (fun b ↦ mk u M (v b)) (fun k ↦ mk u M (xs k)) =
        fun z ↦ mk u M (Sum.elim v xs z) := by funext z; cases z <;> rfl
    rw [hcomp]
    have hts : (fun k ↦ (ts k).realize (fun z ↦ mk u M (Sum.elim v xs z))) =
        fun k ↦ mk u M (fun i ↦ (ts k).realize (fun z ↦ Sum.elim v xs z i)) :=
      funext fun k ↦ term_realize_mk (Sum.elim v xs) (ts k)
    rw [hts, relMap_mk_iff]
    exact eventually_congr (Filter.Eventually.of_forall fun _ ↦ by simp only [sum_elim_apply_eq])
  | imp _ _ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize, ih₁ xs, ih₂ xs]; rw [Ultrafilter.eventually_imp]
  | @all k φ ih =>
    simp only [BoundedFormula.Realize]
    refine ⟨fun hall ↦ ?_, fun hev x ↦ ?_⟩
    · by_contra hnot
      rw [← Ultrafilter.eventually_not] at hnot
      have hnot' : ∀ᶠ i in u, ∃ a : M i, ¬ φ.Realize (fun b ↦ v b i)
          (Fin.snoc (fun j ↦ xs j i) a) := hnot.mono fun _ hi ↦ by push Not at hi; exact hi
      let g : ∀ i, M i := fun i ↦
        Classical.epsilon fun a : M i ↦ ¬ φ.Realize (fun b ↦ v b i) (Fin.snoc (fun j ↦ xs j i) a)
      have hspec : ∀ᶠ i in u, ¬ φ.Realize (fun b ↦ v b i) (Fin.snoc (fun j ↦ xs j i) (g i)) :=
        hnot'.mono fun _ hi ↦ Classical.epsilon_spec hi
      have hmg : φ.Realize (fun b ↦ mk u M (v b)) (Fin.snoc (fun j ↦ mk u M (xs j)) (mk u M g)) :=
        hall (mk u M g)
      have hsnoc : Fin.snoc (fun j ↦ mk u M (xs j)) (mk u M g) =
          fun j ↦ mk u M ((Fin.snoc (α := fun _ ↦ ∀ i, M i) xs g) j) :=
        (Fin.comp_snoc (mk u M) xs g).symm
      rw [hsnoc, ih (Fin.snoc (α := fun _ ↦ ∀ i, M i) xs g)] at hmg
      have hmg' : ∀ᶠ i in u, φ.Realize (fun b ↦ v b i) (Fin.snoc (fun j ↦ xs j i) (g i)) :=
        hmg.mono fun _ hi ↦ by simpa only [fin_snoc_apply_eq] using hi
      exact Filter.eventually_const.mp ((hmg'.and hspec).mono fun _ ⟨h1, h2⟩ ↦ h2 h1)
    · obtain ⟨g, rfl⟩ := exists_rep x
      have hsnoc : Fin.snoc (fun j ↦ mk u M (xs j)) (mk u M g) =
          fun j ↦ mk u M ((Fin.snoc (α := fun _ ↦ ∀ i, M i) xs g) j) :=
        (Fin.comp_snoc (mk u M) xs g).symm
      rw [hsnoc, ih (Fin.snoc (α := fun _ ↦ ∀ i, M i) xs g)]
      exact hev.mono fun i hi ↦ by simpa only [fin_snoc_apply_eq] using hi (g i)

/-- Compatibility of `losTheorem_boundedFormula_iff` with Mathlib's
`FirstOrder.Language.Ultraproduct.boundedFormula_realize_cast`. -/
theorem losTheorem_boundedFormula_eq_mathlib [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n)
    (v : β → ∀ i, M i) (xs : Fin n → ∀ i, M i) :
    (φ.Realize (fun b ↦ mk u M (v b)) (fun k ↦ mk u M (xs k)) ↔
      ∀ᶠ i in u, φ.Realize (fun b ↦ v b i) (fun k ↦ xs k i)) ∧
    ((φ.Realize (fun b ↦ (v b : (u : Filter I).Product M))
        (fun k ↦ (xs k : (u : Filter I).Product M))) ↔
      ∀ᶠ i in u, φ.Realize (fun b ↦ v b i) (fun k ↦ xs k i)) :=
  ⟨losTheorem_boundedFormula_iff u φ v xs, Ultraproduct.boundedFormula_realize_cast φ v xs⟩

/-- **Łoś's theorem for first-order formulas**. -/
theorem losTheorem_formula_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {β : Type*} (φ : L.Formula β) (v : β → ∀ i, M i) :
    φ.Realize (fun b ↦ mk u M (v b)) ↔ ∀ᶠ i in u, φ.Realize (fun b ↦ v b i) := by
  let z0 : Fin 0 → ∀ i, M i := Fin.elim0
  have h0 : (default : Fin 0 → UltraproductCarrier u M) = fun k : Fin 0 ↦ mk u M (z0 k) :=
    Subsingleton.elim _ _
  have h1 : ∀ i : I, (default : Fin 0 → M i) = fun k : Fin 0 ↦ z0 k i :=
    fun _ ↦ Subsingleton.elim _ _
  rw [Formula.Realize, h0, losTheorem_boundedFormula_iff u φ v z0]
  exact eventually_congr (Filter.Eventually.of_forall fun i ↦ by rw [Formula.Realize, h1 i])

/-- **Łoś's theorem for sentences**: `UltraproductCarrier u M ⊨ σ` iff `M i ⊨ σ` holds
`u`-almost everywhere. -/
theorem losTheorem_satisfies_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I) (σ : L.Sentence) :
    UltraproductCarrier u M ⊨ σ ↔ ∀ᶠ i in u, M i ⊨ σ := by
  let e0 : Empty → ∀ i, M i := Empty.elim
  have h0 : (default : Empty → UltraproductCarrier u M) = fun b : Empty ↦ mk u M (e0 b) :=
    Subsingleton.elim _ _
  have h1 : ∀ i : I, (default : Empty → M i) = fun b : Empty ↦ e0 b i :=
    fun _ ↦ Subsingleton.elim _ _
  rw [Sentence.Realize, h0, losTheorem_formula_iff u σ e0]
  exact eventually_congr (Filter.Eventually.of_forall fun i ↦ by rw [Sentence.Realize, h1 i])

/-- Direct agreement between `losTheorem_satisfies_iff` and `Ultraproduct.sentence_realize`. -/
theorem losTheorem_satisfies_eq_mathlib [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    (σ : L.Sentence) :
    (UltraproductCarrier u M ⊨ σ ↔ ∀ᶠ i in u, M i ⊨ σ) ∧
      ((u : Filter I).Product M ⊨ σ ↔ ∀ᶠ i in u, M i ⊨ σ) :=
  ⟨losTheorem_satisfies_iff u σ, Ultraproduct.sentence_realize σ⟩

/-- Negation transfer across ultraproducts. -/
theorem losTheorem_not_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I) (σ : L.Sentence) :
    UltraproductCarrier u M ⊨ σ.not ↔ ∀ᶠ i in u, ¬ (M i ⊨ σ) :=
  (losTheorem_satisfies_iff u σ.not).trans
    (eventually_congr (Filter.Eventually.of_forall fun i ↦ Sentence.realize_not (M i)))

/-- Conjunction transfer across ultraproducts. -/
theorem losTheorem_inf_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I) (σ τ : L.Sentence) :
    UltraproductCarrier u M ⊨ (σ ⊓ τ) ↔
      (∀ᶠ i in u, M i ⊨ σ) ∧ (∀ᶠ i in u, M i ⊨ τ) := by
  rw [losTheorem_satisfies_iff, ← Filter.eventually_and]
  exact eventually_congr (Filter.Eventually.of_forall fun _ ↦ by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf])

/-- Disjunction transfer across ultraproducts. -/
theorem losTheorem_sup_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I) (σ τ : L.Sentence) :
    UltraproductCarrier u M ⊨ (σ ⊔ τ) ↔
      (∀ᶠ i in u, M i ⊨ σ) ∨ (∀ᶠ i in u, M i ⊨ τ) := by
  rw [losTheorem_satisfies_iff, ← Ultrafilter.eventually_or]
  exact eventually_congr (Filter.Eventually.of_forall fun _ ↦ by
    simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup])

/-- Existential quantifier transfer for bounded formulas across ultraproducts. -/
theorem losTheorem_ex_boundedFormula_iff [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {β : Type*} {n : ℕ} (φ : L.BoundedFormula β (n + 1))
    (v : β → ∀ i, M i) (xs : Fin n → ∀ i, M i) :
    φ.ex.Realize (fun b ↦ mk u M (v b)) (fun k ↦ mk u M (xs k)) ↔
      ∀ᶠ i in u, ∃ a : M i, φ.Realize (fun b ↦ v b i) (Fin.snoc (fun k ↦ xs k i) a) :=
  (losTheorem_boundedFormula_iff u φ.ex v xs).trans
    (eventually_congr (Filter.Eventually.of_forall fun _ ↦ BoundedFormula.realize_ex))

/-- Theory transfer: if every sentence of `T` holds `u`-almost everywhere, then the ultraproduct
models `T`. -/
theorem losTheorem_theory_model_of_eventually [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {T : L.Theory} (hT : ∀ σ ∈ T, ∀ᶠ i in u, M i ⊨ σ) : UltraproductCarrier u M ⊨ T :=
  ⟨fun σ hσ ↦ (losTheorem_satisfies_iff u σ).mpr (hT σ hσ)⟩

/-- Uniform theory transfer: an ultraproduct of models of `T` models `T`. -/
theorem losTheorem_theory_model [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {T : L.Theory} [∀ i, M i ⊨ T] : UltraproductCarrier u M ⊨ T :=
  losTheorem_theory_model_of_eventually u fun _ hσ ↦
    Filter.Eventually.of_forall fun _ ↦ Theory.realize_sentence_of_mem T hσ

/-- Finite theory transfer: for finite `T`, `UltraproductCarrier u M ⊨ T` iff `M i ⊨ T` holds
`u`-almost everywhere. -/
theorem losTheorem_theory_model_iff_of_finite [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {T : L.Theory} (hT : T.Finite) :
    UltraproductCarrier u M ⊨ T ↔ ∀ᶠ i in u, M i ⊨ T := by
  refine ⟨fun hmod ↦ ?_, fun hev ↦ losTheorem_theory_model_of_eventually u fun σ hσ ↦
      hev.mono fun _ hi ↦ @Theory.realize_sentence_of_mem _ _ _ _ hi σ hσ⟩
  have hball : ∀ᶠ i in u, ∀ σ ∈ T, M i ⊨ σ :=
    (Filter.eventually_all_finite hT).mpr fun σ hσ ↦
      (losTheorem_satisfies_iff u σ).mp (@Theory.realize_sentence_of_mem _ _ _ _ hmod σ hσ)
  exact hball.mono fun _ hi ↦ ⟨hi⟩

/-- Universal sentence transfer along an ultraproduct of embeddings. -/
theorem losTheorem_isUniversal_of_embeddings [∀ i, Nonempty (M i)] (u : Ultrafilter I)
    {N : I → Type w₃} [∀ i, L.Structure (N i)] {σ : L.Sentence} (hσ : σ.IsUniversal)
    (f : ∀ i, M i ↪[L] N i) (hN : ∀ᶠ i in u, N i ⊨ σ) :
    UltraproductCarrier u M ⊨ σ := by
  rw [losTheorem_satisfies_iff]
  exact hN.mono fun i hi ↦ by
    have hcomp : ((f i) ∘ (default : Empty → M i)) = default := Subsingleton.elim _ _
    have hcomp0 : ((f i) ∘ (default : Fin 0 → M i)) = default := Subsingleton.elim _ _
    rw [Sentence.Realize, Formula.Realize] at hi ⊢
    exact hσ.realize_embedding (f i) (by rwa [hcomp, hcomp0])

/-- Existential sentence transfer along an ultraproduct of embeddings. -/
theorem losTheorem_isExistential_of_embeddings {N : I → Type w₃} [∀ i, L.Structure (N i)]
    [∀ i, Nonempty (N i)] (u : Ultrafilter I) {σ : L.Sentence} (hσ : σ.IsExistential)
    (f : ∀ i, M i ↪[L] N i) (hM : ∀ᶠ i in u, M i ⊨ σ) :
    UltraproductCarrier u N ⊨ σ := by
  rw [losTheorem_satisfies_iff]
  exact hM.mono fun i hi ↦ by
    have hcomp : ((f i) ∘ (default : Empty → M i)) = default := Subsingleton.elim _ _
    have hcomp0 : ((f i) ∘ (default : Fin 0 → M i)) = default := Subsingleton.elim _ _
    rw [Sentence.Realize, Formula.Realize] at hi ⊢
    have hreal := hσ.realize_embedding (f i) hi
    rwa [hcomp, hcomp0] at hreal

end LosTheorem

/-! ## Section 3: Diagonal Elementary Embedding and Proper Elementary Extensions -/

section UltrapowerDiagonal

variable {L : Language.{u, v}} {I : Type w₁}

/-- Diagonal map sending `m : M` to the constant-sequence class `[(fun _ ↦ m)]` in the ultrapower
`UltraproductCarrier u (fun _ ↦ M)`. -/
@[expose]
def ultrapowerDiagMap (u : Ultrafilter I) (M : Type w₂) (m : M) :
    UltraproductCarrier u (fun _ : I ↦ M) :=
  mk u (fun _ ↦ M) (fun _ ↦ m)

/-- Definitional unfolding of `ultrapowerDiagMap`. -/
theorem ultrapowerDiagMap_def (u : Ultrafilter I) (M : Type w₂) :
    ultrapowerDiagMap u M = fun m ↦ mk u (fun _ ↦ M) (fun _ ↦ m) := rfl

/-- Equality of diagonal classes coincides with equality in `M`. -/
@[simp]
theorem ultrapowerDiagMap_eq_iff (u : Ultrafilter I) {M : Type w₂} {m₁ m₂ : M} :
    ultrapowerDiagMap u M m₁ = ultrapowerDiagMap u M m₂ ↔ m₁ = m₂ := by
  change mk u (fun _ ↦ M) (fun _ ↦ m₁) = mk u (fun _ ↦ M) (fun _ ↦ m₂) ↔ _
  rw [mk_eq_mk_iff, Filter.eventually_const]

/-- The diagonal map `ultrapowerDiagMap` is injective. -/
theorem ultrapowerDiagMap_injective (u : Ultrafilter I) (M : Type w₂) :
    Function.Injective (ultrapowerDiagMap u M) :=
  fun _ _ h ↦ (ultrapowerDiagMap_eq_iff u).mp h

/-- Term realization along `ultrapowerDiagMap`. -/
theorem ultrapowerDiagMap_term_realize {M : Type w₂} [L.Structure M] (u : Ultrafilter I)
    {β : Type*} (t : L.Term β) (v : β → M) :
    t.realize (ultrapowerDiagMap u M ∘ v) = ultrapowerDiagMap u M (t.realize v) := by
  simpa only [Function.comp_def, ultrapowerDiagMap] using
    term_realize_mk (u := u) (M := fun _ : I ↦ M) (fun b _ ↦ v b) t

private def emptyUltrapowerEquiv {M : Type w₂} [L.Structure M] (u : Ultrafilter I)
    (hE : IsEmpty M) : M ≃[L] UltraproductCarrier u (fun _ : I ↦ M) := by
  have hI : Nonempty I := nonempty_index_of_ultrafilter u
  have hEU : IsEmpty (UltraproductCarrier u (fun _ : I ↦ M)) :=
    ⟨fun x ↦ let ⟨g, _⟩ := exists_rep x; hE.false (g (Classical.choice hI))⟩
  refine
    { toEquiv := Equiv.equivOfIsEmpty M (UltraproductCarrier u (fun _ : I ↦ M))
      map_fun' := fun {n} fn x ↦ hE.elim (Structure.funMap fn x)
      map_rel' := fun {n} r x ↦ ?_ }
  cases n with
  | zero =>
    have hfx : ((Equiv.equivOfIsEmpty M (UltraproductCarrier u (fun _ : I ↦ M))).toFun ∘ x) =
        fun k : Fin 0 ↦ mk u (fun _ : I ↦ M) (fun _ ↦ x k) := Subsingleton.elim _ _
    rw [hfx, relMap_mk_iff, Filter.eventually_const]
  | succ _ => exact hE.elim (x 0)

/-- The diagonal map `ultrapowerDiagMap` is an elementary embedding, preserving and reflecting
all first-order bounded formulas (without requiring `Nonempty M`). -/
theorem ultrapowerDiag_isElementaryEmbedding {M : Type w₂} [L.Structure M] (u : Ultrafilter I)
    {β : Type*} {n : ℕ} (φ : L.BoundedFormula β n) (v : β → M) (xs : Fin n → M) :
    φ.Realize (ultrapowerDiagMap u M ∘ v) (ultrapowerDiagMap u M ∘ xs) ↔ φ.Realize v xs := by
  by_cases hM : Nonempty M
  · have : ∀ _ : I, Nonempty M := fun _ ↦ hM
    simpa only [Function.comp_def, ultrapowerDiagMap, Filter.eventually_const] using
      losTheorem_boundedFormula_iff (u := u) (M := fun _ : I ↦ M) φ (fun b _ ↦ v b) (fun k _ ↦ xs k)
  · have hE : IsEmpty M := not_nonempty_iff.mp hM
    let e := (emptyUltrapowerEquiv (L := L) u hE).toElementaryEmbedding
    have heq : (ultrapowerDiagMap u M : M → UltraproductCarrier u (fun _ : I ↦ M)) = e :=
      funext fun m ↦ hE.elim m
    rw [heq]; exact e.map_boundedFormula φ v xs

/-- Canonical diagonal elementary embedding `M ↪ₑ[L] UltraproductCarrier u (fun _ ↦ M)`. -/
def ultrapowerDiag (u : Ultrafilter I) (M : Type w₂) [L.Structure M] :
    M ↪ₑ[L] UltraproductCarrier u (fun _ : I ↦ M) where
  toFun := ultrapowerDiagMap u M
  map_formula' {_} φ x := by
    have h0 : (ultrapowerDiagMap u M ∘ (default : Fin 0 → M)) = default := Subsingleton.elim _ _
    rw [Formula.Realize, Formula.Realize, ← h0]
    exact ultrapowerDiag_isElementaryEmbedding u φ x default

/-- Action of `ultrapowerDiag` on elements of `M`. -/
@[simp]
theorem ultrapowerDiag_apply (u : Ultrafilter I) (M : Type w₂) [L.Structure M] (m : M) :
    ultrapowerDiag (L := L) u M m = mk u (fun _ ↦ M) (fun _ ↦ m) := by
  unfold ultrapowerDiag; rfl

/-- Sentence and theory satisfaction are invariant under passing to any ultrapower. -/
theorem ultrapower_sentence_iff {M : Type w₂} [L.Structure M] (u : Ultrafilter I)
    (σ : L.Sentence) : UltraproductCarrier u (fun _ : I ↦ M) ⊨ σ ↔ M ⊨ σ :=
  ((ultrapowerDiag (L := L) u M).map_sentence σ).symm

/-- Theory satisfaction is invariant under passing to any ultrapower. -/
theorem ultrapower_theory_iff {M : Type w₂} [L.Structure M] (u : Ultrafilter I) (T : L.Theory) :
    UltraproductCarrier u (fun _ ↦ M) ⊨ T ↔ M ⊨ T :=
  ((ultrapowerDiag (L := L) u M).theory_model_iff T).symm

/-- **Tarski's elementary equivalence for ultrapowers**: every structure `M` is elementarily
equivalent to every ultrapower `UltraproductCarrier u (fun _ ↦ M)`. -/
theorem ultrapower_elementarilyEquivalent (u : Ultrafilter I) (M : Type w₂) [L.Structure M] :
    M ≅[L] UltraproductCarrier u (fun _ ↦ M) :=
  (ultrapowerDiag (L := L) u M).elementarilyEquivalent

/-- For a finite structure `M`, the diagonal elementary embedding is bijective. -/
theorem ultrapowerDiag_bijective_of_finite (u : Ultrafilter I) (M : Type w₂) [L.Structure M]
    [Finite M] : Function.Bijective (ultrapowerDiag (L := L) u M) := by
  have heq : (ultrapowerDiag (L := L) u M : M → UltraproductCarrier u (fun _ : I ↦ M)) =
      finiteStructureUltrapowerEquiv (L := L) M u :=
    funext fun m ↦ by rw [ultrapowerDiag_apply, finiteStructureUltrapowerEquiv_apply]
  rw [heq]; exact (finiteStructureUltrapowerEquiv (L := L) M u).bijective

/-- For any infinite structure `M`, the diagonal elementary embedding into the ultrapower along
`Filter.hyperfilter ℕ` is not surjective. -/
theorem not_surjective_ultrapowerDiag_hyperfilter (M : Type w₂) [L.Structure M] [Infinite M] :
    ¬ Function.Surjective (ultrapowerDiag (L := L) (Filter.hyperfilter ℕ) M) := by
  intro hsurj
  let emb : ℕ ↪ M := Infinite.natEmbedding M
  obtain ⟨m, hm⟩ := hsurj (mk (Filter.hyperfilter ℕ) (fun _ ↦ M) emb)
  rw [ultrapowerDiag_apply, mk_eq_mk_iff] at hm
  have hfin : {k : ℕ | m = emb k}.Finite :=
    Set.Subsingleton.finite fun _ hk₁ _ hk₂ ↦ emb.injective (hk₁.symm.trans hk₂)
  exact Filter.notMem_hyperfilter_of_finite hfin hm

/-- Canonical nonstandard natural number `[(id : ℕ → ℕ)]` in the ultrapower of `ℕ` along
`Filter.hyperfilter ℕ`. -/
@[expose]
noncomputable def nonstandardNatElement :
    UltraproductCarrier (Filter.hyperfilter ℕ) (fun _ : ℕ ↦ ℕ) :=
  mk (Filter.hyperfilter ℕ) (fun _ ↦ ℕ) id

/-- In the ultrapower of `(ℕ, ≤)` along `Filter.hyperfilter ℕ`, `nonstandardNatElement` strictly
dominates every standard natural number `ultrapowerDiag n`. -/
theorem ultrapowerDiag_lt_nonstandardNatElement (n : ℕ) :
    @Structure.RelMap Language.order
        (UltraproductCarrier (Filter.hyperfilter ℕ) (fun _ : ℕ ↦ ℕ))
        (@Ultraproduct.structure ℕ (fun _ ↦ ℕ) (Filter.hyperfilter ℕ) Language.order
          (fun _ ↦ Language.orderStructure ℕ))
        2 (leSymb : Language.order.Relations 2)
        ![@ultrapowerDiag Language.order _ (Filter.hyperfilter ℕ) ℕ (Language.orderStructure ℕ) n,
          nonstandardNatElement] ∧
      @ultrapowerDiag Language.order _ (Filter.hyperfilter ℕ) ℕ (Language.orderStructure ℕ) n ≠
        nonstandardNatElement := by
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  have hord : Language.order.OrderedStructure ℕ := ⟨fun _ ↦ Iff.rfl⟩
  constructor
  · have hvec :
        ![ultrapowerDiag (L := Language.order) (Filter.hyperfilter ℕ) ℕ n,
          nonstandardNatElement] =
        fun k : Fin 2 ↦
          mk (Filter.hyperfilter ℕ) (fun _ : ℕ ↦ ℕ) (if k = 0 then (fun _ ↦ n) else id) := by
      funext k
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun m ↦ Fin.elim0 m) j) k
      · simp only [Matrix.cons_val_zero, ultrapowerDiag_apply, ↓reduceIte]
      · rfl
    rw [hvec, relMap_mk_iff]
    have hmem : {i : ℕ | n ≤ i} ∈ Filter.hyperfilter ℕ := by
      refine Filter.mem_hyperfilter_of_finite_compl
        ((Finset.finite_toSet (Finset.range n)).subset ?_)
      intro i hi
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hi
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hi)
    exact Filter.mem_of_superset hmem fun i hi ↦ by
      change Structure.RelMap (leSymb : Language.order.Relations 2)
        (fun k : Fin 2 ↦ (if k = 0 then (fun _ : ℕ ↦ n) else id) i)
      rw [hord.relMap_leSymb]; exact hi
  · intro heq
    rw [ultrapowerDiag_apply, nonstandardNatElement, mk_eq_mk_iff] at heq
    have hfin : {i : ℕ | n = i}.Finite :=
      Set.Subsingleton.finite fun _ ha _ hb ↦ ha.symm.trans hb
    exact Filter.notMem_hyperfilter_of_finite hfin heq

/-- `nonstandardNatElement` lies outside the range of the diagonal elementary embedding of
`(ℕ, ≤)`, witnessing that the embedding is not surjective. -/
theorem not_surjective_ultrapowerDiag_nat :
    ¬ Function.Surjective
      (@ultrapowerDiag Language.order _ (Filter.hyperfilter ℕ) ℕ (Language.orderStructure ℕ)) :=
  fun hsurj ↦ let ⟨n, hn⟩ := hsurj nonstandardNatElement
    (ultrapowerDiag_lt_nonstandardNatElement n).2 hn

/-- Unconditional witness of a proper elementary extension of `(ℕ, ≤)` in `Language.order`. -/
theorem exists_proper_elementary_extension_nat :
    ∃ (S : Language.order.Structure ℕ) (N : Type) (_ : Language.order.Structure N)
      (f : @ElementaryEmbedding Language.order ℕ N S _),
      @Language.OrderedStructure Language.order ℕ _ _ S ∧ ¬ Function.Surjective f := by
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  exact ⟨Language.orderStructure ℕ,
    UltraproductCarrier (Filter.hyperfilter ℕ) (fun _ : ℕ ↦ ℕ),
    inferInstance,
    ultrapowerDiag (L := Language.order) (Filter.hyperfilter ℕ) ℕ,
    ⟨fun _ ↦ Iff.rfl⟩,
    not_surjective_ultrapowerDiag_nat⟩

end UltrapowerDiagonal

/-! ## Section 4: First-Order Compactness Directly via Ultraproducts -/

section Compactness

variable {L : Language.{u, v}}

/-- Index type of finite subtheories of an `L`-theory `T`. -/
abbrev FinSubtheory (T : L.Theory) : Type (max u v) :=
  {S : Finset L.Sentence // (S : Set L.Sentence) ⊆ T}

/-- The upward cone `{S' | S ⊆ S'}` in `FinSubtheory T`. -/
@[expose]
def finSubtheoryCone (T : L.Theory) (S : FinSubtheory T) : Set (FinSubtheory T) :=
  {S' : FinSubtheory T | S.1 ⊆ S'.1}

/-- Membership characterization for `finSubtheoryCone`. -/
@[simp]
theorem mem_finSubtheoryCone_iff {T : L.Theory} {S S' : FinSubtheory T} :
    S' ∈ finSubtheoryCone T S ↔ S.1 ⊆ S'.1 := Iff.rfl

/-- The finite-extension filter on `FinSubtheory T`, generated by the upward cones
`finSubtheoryCone T S`. -/
@[expose]
def finSubtheoryFilter (T : L.Theory) : Filter (FinSubtheory T) :=
  ⨅ S : FinSubtheory T, Filter.principal (finSubtheoryCone T S)

/-- Every upward cone `finSubtheoryCone T S` belongs to `finSubtheoryFilter T`. -/
theorem finSubtheoryCone_mem_finSubtheoryFilter (T : L.Theory) (S : FinSubtheory T) :
    finSubtheoryCone T S ∈ finSubtheoryFilter T :=
  Filter.mem_iInf_of_mem S (Filter.mem_principal_self _)

/-- The finite-extension filter `finSubtheoryFilter T` is proper (`NeBot`), witnessed by directed
finite unions of finite subtheories. -/
theorem finSubtheoryFilter_neBot (T : L.Theory) : (finSubtheoryFilter T).NeBot := by
  classical
  have hdir : Directed (· ⊇ ·) (finSubtheoryCone T) := fun S₁ S₂ ↦
    ⟨⟨S₁.1 ∪ S₂.1, by rw [Finset.coe_union]; exact Set.union_subset S₁.2 S₂.2⟩,
      fun _ hS' ↦ Finset.subset_union_left.trans hS',
      fun _ hS' ↦ Finset.subset_union_right.trans hS'⟩
  have : Nonempty (FinSubtheory T) := ⟨⟨∅, by simp⟩⟩
  rw [finSubtheoryFilter, (Filter.hasBasis_iInf_principal hdir).neBot_iff]
  intro S _
  exact ⟨S, Finset.Subset.refl _⟩

/-- Every sentence `σ ∈ T` belongs to `S.1` almost everywhere along any ultrafilter extending
`finSubtheoryFilter T`. -/
theorem eventually_mem_of_le_finSubtheoryFilter {T : L.Theory} {u : Ultrafilter (FinSubtheory T)}
    (hu : (u : Filter (FinSubtheory T)) ≤ finSubtheoryFilter T) {σ : L.Sentence} (hσ : σ ∈ T) :
    ∀ᶠ S : FinSubtheory T in u, σ ∈ S.1 := by
  let S₀ : FinSubtheory T :=
    ⟨{σ}, by simpa only [Finset.coe_singleton] using Set.singleton_subset_iff.mpr hσ⟩
  exact Filter.mem_of_superset (hu (finSubtheoryCone_mem_finSubtheoryFilter T S₀))
    fun _ hS ↦ hS (Finset.mem_singleton_self σ)

/-- **First-order compactness theorem via ultraproducts**: a first-order theory `T` is satisfiable
iff every finite subtheory is satisfiable, proved directly by extending `finSubtheoryFilter T` to
an ultrafilter and applying `losTheorem_satisfies_iff`. -/
theorem compactness_via_ultraproducts (T : L.Theory) :
    T.IsSatisfiable ↔ T.IsFinitelySatisfiable := by
  refine ⟨fun hsat S hST ↦ hsat.mono hST, fun hfin ↦ ?_⟩
  have : (finSubtheoryFilter T).NeBot := finSubtheoryFilter_neBot T
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (finSubtheoryFilter T)
  let M : (S : FinSubtheory T) → Theory.ModelType.{u, v, max u v} (S.1 : L.Theory) :=
    fun S ↦ Classical.choice (hfin S.1 S.2)
  let P : Type (max u v) := UltraproductCarrier u (fun S ↦ (M S : Type (max u v)))
  have _ : Nonempty P := ultraproductCarrier_nonempty u (fun S ↦ (M S : Type (max u v)))
  have _ : P ⊨ T := losTheorem_theory_model_of_eventually u fun σ hσ ↦
    (eventually_mem_of_le_finSubtheoryFilter hu hσ).mono fun S hσS ↦
      Theory.realize_sentence_of_mem (S.1 : L.Theory) hσS
  exact ⟨Theory.ModelType.of T P⟩

/-- Indexed-union compactness via ultraproducts. -/
theorem compactness_iUnion_via_ultraproducts {ι : Type*} (T : ι → L.Theory) :
    Theory.IsSatisfiable (⋃ i, T i) ↔ ∀ s : Finset ι, Theory.IsSatisfiable (⋃ i ∈ s, T i) := by
  rw [compactness_via_ultraproducts]
  refine ⟨fun hfin s ↦ (compactness_via_ultraproducts _).mpr fun S hS ↦
      hfin S (hS.trans (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion T i)),
    fun hfin S hS ↦ ?_⟩
  classical
  choose idx hidx using fun σ : S ↦ Set.mem_iUnion.mp (hS σ.2)
  exact (hfin (Finset.univ.image idx)).mono fun σ hσ ↦
    Set.mem_biUnion (Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_univ _, rfl⟩) (hidx ⟨σ, hσ⟩)

/-- Semantic entailment compactness via ultraproducts: `T ⊨ᵇ σ` iff some finite subtheory of `T`
semantically entails `σ`. -/
theorem compactness_entailment_iff_finset (T : L.Theory) (σ : L.Sentence) :
    T ⊨ᵇ σ ↔ ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ (S : L.Theory) ⊨ᵇ σ := by
  rw [Theory.models_iff_not_satisfiable, compactness_via_ultraproducts]
  constructor
  · intro hnot
    simp only [Theory.IsFinitelySatisfiable, not_forall] at hnot
    obtain ⟨F, hFT, hFunsat⟩ := hnot
    classical
    refine ⟨F.erase σ.not, fun τ hτ ↦ ?_, (Theory.models_iff_not_satisfiable σ).mpr fun hsat ↦ ?_⟩
    · have hτ' := Finset.mem_erase.mp (Finset.mem_coe.mp hτ)
      rcases hFT hτ'.2 with hT | hEq
      · exact hT
      · exact (hτ'.1 (Set.mem_singleton_iff.mp hEq)).elim
    · refine hFunsat (hsat.mono fun τ hτ ↦ ?_)
      by_cases h : τ = σ.not
      · exact Or.inr (Set.mem_singleton_iff.mpr h)
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hτ⟩))
  · rintro ⟨S, hST, hSσ⟩ hfin
    rw [Theory.models_iff_not_satisfiable] at hSσ
    classical
    have hsub : ((insert σ.not S : Finset L.Sentence) : L.Theory) ⊆ T ∪ {σ.not} := fun τ hτ ↦
      (Finset.mem_insert.mp (Finset.mem_coe.mp hτ)).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl (hST h))
    exact hSσ ((hfin (insert σ.not S) hsub).mono fun τ hτ ↦
      hτ.elim (fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
        (fun h ↦ Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp h)))))

/-- Descending-step sentence `c (n + 1) ≤ c n ∧ c (n + 1) ≠ c n` in `Language.order[[ℕ]]`. -/
@[expose]
def descendingStepSentence (n : ℕ) : (Language.order[[ℕ]]).Sentence :=
  let cNext : (Language.order[[ℕ]]).Term (Empty ⊕ Fin 0) := (Language.order.con (n + 1)).term
  let cCurr : (Language.order[[ℕ]]).Term (Empty ⊕ Fin 0) := (Language.order.con n).term
  (BoundedFormula.rel ((Language.order.lhomWithConstants ℕ).onRelation leSymb) ![cNext, cCurr]) ⊓
    (BoundedFormula.equal cNext cCurr).not

/-- The theory extending `Th(ℕ, ≤)` in `Language.order[[ℕ]]` with an infinite strictly descending
chain of constants `c 0 > c 1 > c 2 > ⋯`. -/
@[expose]
def descendingChainTheory : (Language.order[[ℕ]]).Theory :=
  (Language.order.lhomWithConstants ℕ).onTheory
      (@Language.completeTheory Language.order ℕ (Language.orderStructure ℕ)) ∪
    Set.range descendingStepSentence

private theorem realize_descendingStepSentence_iff (M : Type*) [Language.order.Structure M]
    [LE M] [Language.order.OrderedStructure M] (sExp : (Language.order[[ℕ]]).Structure M)
    [(Language.order.lhomWithConstants ℕ).IsExpansionOn M] (n : ℕ) :
    M ⊨ descendingStepSentence n ↔
      ((Language.order.con (n + 1) : M) ≤ (Language.order.con n : M) ∧
        (Language.order.con (n + 1) : M) ≠ (Language.order.con n : M)) := by
  simp only [Sentence.Realize, Formula.Realize, descendingStepSentence, BoundedFormula.realize_inf,
    BoundedFormula.Realize]
  have hcon : ∀ k : ℕ, (Language.order.con k).term.realize
      (Sum.elim (default : Empty → M) (default : Fin 0 → M)) = (Language.order.con k : M) :=
    fun _ ↦ Term.realize_constants
  have hvec : (fun i : Fin 2 ↦
      (![(Language.order.con (n + 1)).term, (Language.order.con n).term] i).realize
        (Sum.elim (default : Empty → M) (default : Fin 0 → M))) =
      ![(Language.order.con (n + 1) : M), (Language.order.con n : M)] := by
    funext i
    refine Fin.cases (hcon (n + 1)) (fun j ↦ Fin.cases (hcon n) (fun k ↦ Fin.elim0 k) j) i
  rw [hvec, LHom.map_onRelation, Language.OrderedStructure.relMap_leSymb, hcon (n + 1), hcon n]
  rfl

private theorem descendingStepSentence_injective : Function.Injective descendingStepSentence := by
  intro a b hab
  by_contra hne
  let sNat : Language.order.Structure ℕ := Language.orderStructure ℕ
  have hord : @Language.OrderedStructure Language.order ℕ _ _ sNat := ⟨fun _ ↦ Iff.rfl⟩
  let cMap : ℕ → ℕ := fun k ↦ if k = a then 1 else 0
  let sExp : (Language.order[[ℕ]]).Structure ℕ :=
    @withConstantsStructure Language.order ℕ sNat ℕ (constantsOn.structure cMap)
  have hexp : @LHom.IsExpansionOn Language.order (Language.order[[ℕ]])
      (Language.order.lhomWithConstants ℕ) ℕ sNat sExp := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have ha : @Sentence.Realize (Language.order[[ℕ]]) ℕ sExp (descendingStepSentence a) := by
    rw [@realize_descendingStepSentence_iff ℕ sNat _ hord sExp hexp a]
    change cMap (a + 1) ≤ cMap a ∧ cMap (a + 1) ≠ cMap a
    simp only [cMap, Nat.add_eq_left, one_ne_zero, ↓reduceIte]
    omega
  rw [hab, @realize_descendingStepSentence_iff ℕ sNat _ hord sExp hexp b] at ha
  change cMap (b + 1) ≤ cMap b ∧ cMap (b + 1) ≠ cMap b at ha
  simp only [cMap, Ne.symm hne, ↓reduceIte] at ha
  omega

/-- Every finite subtheory of `descendingChainTheory` is realized in `(ℕ, ≤)` by interpreting
the constants as `k ↦ N - k` for sufficiently large `N : ℕ`. -/
theorem descendingChainTheory_isFinitelySatisfiable :
    descendingChainTheory.IsFinitelySatisfiable := by
  classical
  let sNat : Language.order.Structure ℕ := Language.orderStructure ℕ
  have hord : @Language.OrderedStructure Language.order ℕ _ _ sNat := ⟨fun _ ↦ Iff.rfl⟩
  intro F hF
  let idxSet : Finset ℕ :=
    F.biUnion fun σ ↦
      if h : ∃ n : ℕ, descendingStepSentence n = σ then {Classical.choose h} else ∅
  let N : ℕ := idxSet.sup id + 1
  let cMap : ℕ → ℕ := fun k ↦ N - k
  let sExp : (Language.order[[ℕ]]).Structure ℕ :=
    @withConstantsStructure Language.order ℕ sNat ℕ (constantsOn.structure cMap)
  have hexp : @LHom.IsExpansionOn Language.order (Language.order[[ℕ]])
      (Language.order.lhomWithConstants ℕ) ℕ sNat sExp := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hTh : @Theory.Model (Language.order[[ℕ]]) ℕ sExp
      ((Language.order.lhomWithConstants ℕ).onTheory
        (@Language.completeTheory Language.order ℕ sNat)) :=
    (@LHom.onTheory_model Language.order (Language.order[[ℕ]]) ℕ sNat sExp
      (Language.order.lhomWithConstants ℕ) hexp
      (@Language.completeTheory Language.order ℕ sNat)).mpr
      (@Language.model_completeTheory Language.order ℕ sNat)
  have hModF : @Theory.Model (Language.order[[ℕ]]) ℕ sExp (F : (Language.order[[ℕ]]).Theory) := by
    refine ⟨fun σ hσF ↦ ?_⟩
    rcases hF hσF with hσTh | ⟨n, rfl⟩
    · exact @Theory.realize_sentence_of_mem (Language.order[[ℕ]]) ℕ sExp _ hTh σ hσTh
    · have hnMem : n ∈ idxSet := by
        refine Finset.mem_biUnion.mpr ⟨descendingStepSentence n, hσF, ?_⟩
        split_ifs with h
        · rw [descendingStepSentence_injective (Classical.choose_spec h)]
          exact Finset.mem_singleton_self n
        · exact (h ⟨n, rfl⟩).elim
      have hnLe : n ≤ idxSet.sup id := Finset.le_sup (f := id) hnMem
      rw [@realize_descendingStepSentence_iff ℕ sNat _ hord sExp hexp n]
      change cMap (n + 1) ≤ cMap n ∧ cMap (n + 1) ≠ cMap n
      simp only [cMap]
      omega
  exact @Theory.Model.isSatisfiable (Language.order[[ℕ]]) (F : (Language.order[[ℕ]]).Theory)
    ℕ _ sExp hModF

/-- By `compactness_via_ultraproducts`, `descendingChainTheory` is satisfiable. -/
theorem descendingChainTheory_isSatisfiable : descendingChainTheory.IsSatisfiable :=
  (compactness_via_ultraproducts descendingChainTheory).mpr
    descendingChainTheory_isFinitelySatisfiable

/-- Concrete nonstandard model witness via `compactness_via_ultraproducts`: there exists a linear
order `(N, ≤)` elementarily equivalent to `(ℕ, ≤)` that is not well-founded (`¬ WellFoundedLT N`),
explicitly carrying an infinite strictly descending chain. -/
theorem exists_linearOrder_model_completeTheory_nat_not_wellFoundedLT :
    ∃ (S : Language.order.Structure ℕ) (N : Type) (_ : Language.order.Structure N)
      (_ : LinearOrder N) (_ : Language.order.OrderedStructure N) (_ : Nonempty N),
      @Language.OrderedStructure Language.order ℕ _ _ S ∧
        @ElementarilyEquivalent Language.order ℕ N S _ ∧ ¬ WellFoundedLT N := by
  classical
  let _ : Language.order.Structure ℕ := Language.orderStructure ℕ
  have hordNat : Language.order.OrderedStructure ℕ := ⟨fun _ ↦ Iff.rfl⟩
  obtain ⟨M₀⟩ := descendingChainTheory_isSatisfiable
  let N : Type := (M₀ : Type)
  let _ : Language.order.Structure N := (Language.order.lhomWithConstants ℕ).reduct N
  have _ : (Language.order.lhomWithConstants ℕ).IsExpansionOn N :=
    (Language.order.lhomWithConstants ℕ).isExpansionOn_reduct N
  have hNTh : N ⊨ Language.order.completeTheory ℕ :=
    (LHom.onTheory_model (Language.order.lhomWithConstants ℕ)
      (Language.order.completeTheory ℕ)).mp (M₀.is_model.mono Set.subset_union_left)
  have hElem : ℕ ≅[Language.order] N := Set.ext fun σ ↦
    ⟨fun h ↦ Language.mem_completeTheory.mpr (Theory.realize_sentence_of_mem _ h), fun h ↦ by
      by_contra hnot
      have hnotMem : σ.not ∈ Language.order.completeTheory ℕ :=
        Language.mem_completeTheory.mpr ((Sentence.realize_not ℕ).mpr
          (mt Language.mem_completeTheory.mpr hnot))
      exact ((Sentence.realize_not N).mp (Theory.realize_sentence_of_mem _ hnotMem))
        (Language.mem_completeTheory.mp h)⟩
  have _ : N ⊨ Language.order.linearOrderTheory :=
    (hElem.theory_model_iff (T := Language.order.linearOrderTheory)).mp Language.model_linearOrder
  let _ : LinearOrder N := Language.linearOrderOfModels Language.order N
  have hordN : Language.order.OrderedStructure N := ⟨fun x ↦ by
    have hx : x = ![x 0, x 1] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    rw [hx]; exact Iff.rfl⟩
  let c : ℕ → N := fun n ↦ (Language.order.con n : N)
  have hdesc : ∀ n : ℕ, c (n + 1) < c n := fun n ↦ by
    have hsat : M₀ ⊨ descendingStepSentence n :=
      Theory.realize_sentence_of_mem descendingChainTheory (Or.inr ⟨n, rfl⟩)
    have ⟨hle, hne⟩ := (realize_descendingStepSentence_iff (M := N) M₀.struc n).mp hsat
    exact lt_of_le_of_ne hle hne
  have hnotWF : ¬ WellFoundedLT N := by
    intro hwf
    obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := hwf.has_min (Set.range c) ⟨c 0, 0, rfl⟩
    exact hmin (c (k + 1)) ⟨k + 1, rfl⟩ (hdesc k)
  exact ⟨Language.orderStructure ℕ, N, inferInstance, inferInstance, hordN, M₀.nonempty',
    hordNat, hElem, hnotWF⟩

end Compactness

/-! ## Section 5: Łoś–Tarski Preservation Theorem and Universal Classes -/

section LosTarski

variable {L : Language.{u, v}}

/-- A class of `L`-structures is closed under downward `L`-embeddings on nonempty structures. -/
@[expose]
def IsClosedUnderEmbeddings (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : Prop :=
  ∀ (M N : CategoryTheory.Bundled.{max u v w} L.Structure),
    Nonempty M → Nonempty N → N ∈ K → (M ↪[L] N) → M ∈ K

/-- A class of `L`-structures is closed under nonempty substructures. -/
@[expose]
def IsClosedUnderSubstructures (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : Prop :=
  ∀ (N : CategoryTheory.Bundled.{max u v w} L.Structure),
    Nonempty N → N ∈ K → ∀ S : L.Substructure N, Nonempty S →
      CategoryTheory.Bundled.of (c := L.Structure) S ∈ K

/-- A class of `L`-structures is closed under `L`-isomorphisms on nonempty structures. -/
@[expose]
def IsClosedUnderEquivs (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : Prop :=
  ∀ (M N : CategoryTheory.Bundled.{max u v w} L.Structure),
    Nonempty M → Nonempty N → N ∈ K → (M ≃[L] N) → M ∈ K

/-- A class of `L`-structures is closed under ultraproducts of nonempty members. -/
@[expose]
def IsClosedUnderUltraproducts (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : Prop :=
  ∀ {I : Type (max u v w)} (u : Ultrafilter I)
    (M : I → CategoryTheory.Bundled.{max u v w} L.Structure),
    (∀ i, Nonempty (M i)) → (∀ i, M i ∈ K) →
      CategoryTheory.Bundled.of (c := L.Structure)
        (UltraproductCarrier u (fun i ↦ (M i : Type (max u v w)))) ∈ K

/-- A class `K` of `L`-structures is a *universal class* if it coincides on nonempty structures
with the model class of some universal first-order theory `T`. -/
@[expose]
def IsUniversalClass (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : Prop :=
  ∃ T : L.Theory, T.IsUniversal ∧
    ∀ M : CategoryTheory.Bundled.{max u v w} L.Structure, Nonempty M → (M ∈ K ↔ M ⊨ T)

/-- Closure under downward embeddings is equivalent to closure under nonempty substructures
together with isomorphisms. -/
theorem isClosedUnderEmbeddings_iff_substructures_and_equivs
    (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) :
    IsClosedUnderEmbeddings K ↔ IsClosedUnderSubstructures K ∧ IsClosedUnderEquivs K := by
  refine ⟨fun hemb ↦ ⟨fun N hN hNK S hS ↦ hemb _ N hS hN hNK S.subtype,
      fun M N hM hN hNK e ↦ hemb M N hM hN hNK e.toEmbedding⟩,
    fun ⟨hsub, heq⟩ M N ⟨m₀⟩ hN hNK f ↦ ?_⟩
  have hRne : Nonempty f.toHom.range := ⟨⟨f m₀, f.toHom.mem_range_self m₀⟩⟩
  exact heq M _ ⟨m₀⟩ hRne (hsub N hN hNK f.toHom.range hRne) f.equivRange

/-- Every universal theory is closed under substructures. -/
theorem universalTheory_closed_substructures {T : L.Theory} [T.IsUniversal]
    {N : Type w} [L.Structure N] [N ⊨ T] (S : L.Substructure N) : S ⊨ T :=
  Substructure.models_of_isUniversal S T

/-- Every universal theory is closed under downward embeddings. -/
theorem universalTheory_closed_embeddings {T : L.Theory} [T.IsUniversal]
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] [N ⊨ T] (f : M ↪[L] N) :
    M ⊨ T :=
  Theory.IsUniversal.models_of_embedding f

/-- Every theory is closed under ultraproducts of nonempty models (and in particular every
universal theory is). -/
theorem universalTheory_closed_ultraproducts {T : L.Theory}
    {I : Type w₁} {M : I → Type w₂} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)]
    (u : Ultrafilter I) [∀ i, M i ⊨ T] : UltraproductCarrier u M ⊨ T :=
  losTheorem_theory_model u

/-- The universal theory of a class `K`: all universal sentences valid on every nonempty member
of `K`. -/
@[expose]
def universalTheoryOfClass (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) : L.Theory :=
  {φ : L.Sentence | φ.IsUniversal ∧
    ∀ M : CategoryTheory.Bundled.{max u v w} L.Structure, Nonempty M → M ∈ K → M ⊨ φ}

/-- `universalTheoryOfClass K` is always a universal theory. -/
theorem isUniversal_universalTheoryOfClass
    (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) :
    (universalTheoryOfClass K).IsUniversal :=
  ⟨fun _ h ↦ h.1⟩

private theorem isQF_constantsVarsEquiv_local {γ α : Type*} {n : ℕ}
    {φ : L[[γ]].BoundedFormula α n} (hφ : φ.IsQF) :
    (BoundedFormula.constantsVarsEquiv φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA => cases hA <;> exact (by constructor : BoundedFormula.IsAtomic _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_relabelEquiv_local {α β : Type*} (g : α ≃ β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) : (BoundedFormula.relabelEquiv g φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA => cases hA <;> exact (by constructor : BoundedFormula.IsAtomic _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem isQF_restrictFreeVar_local {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA => cases hA <;> exact (by constructor : BoundedFormula.IsAtomic _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

/-- **Semantic Łoś–Tarski preservation theorem for universal classes**: a class `K` of
`L`-structures is axiomatizable on nonempty structures by a universal theory iff `K` is closed
under downward embeddings and ultraproducts. -/
theorem losTarski_universalClass_iff
    (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) :
    IsUniversalClass K ↔ IsClosedUnderEmbeddings K ∧ IsClosedUnderUltraproducts K := by
  refine ⟨fun ⟨T, hTU, hKT⟩ ↦ ⟨fun M N hM hN hNK f ↦ ?_, fun u M hMne hMK ↦ ?_⟩,
    fun ⟨hemb, hult⟩ ↦ ?_⟩
  · have _ : N ⊨ T := (hKT N hN).mp hNK
    exact (hKT M hM).mpr (universalTheory_closed_embeddings f)
  · have _ : ∀ i, M i ⊨ T := fun i ↦ (hKT (M i) (hMne i)).mp (hMK i)
    exact (hKT _ (ultraproductCarrier_nonempty u (fun i ↦ (M i : Type (max u v w))))).mpr
      (universalTheory_closed_ultraproducts u)
  · refine ⟨universalTheoryOfClass K, isUniversal_universalTheoryOfClass K, fun M hM ↦
      ⟨fun hMK ↦ ⟨fun _ hφ ↦ hφ.2 M hM hMK⟩, fun hMT ↦ ?_⟩⟩
    classical
    have hfin : ∀ S : FinSubtheory (L.diagram M),
        ∃ (N : CategoryTheory.Bundled.{max u v w} L.Structure) (_ : Nonempty N) (_ : N ∈ K)
          (v : M → N),
          @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure v))
            (S.1 : L[[M]].Theory) := by
      intro S
      let δ : L[[M]].Sentence := Formula.iInf fun φ : ↥S.1 ↦ (φ : L[[M]].Sentence)
      have hδQF : δ.IsQF := BoundedFormula.IsQF.iInf fun φ ↦ (mem_diagram.mp (S.2 φ.2)).1
      have hMδ : M ⊨ δ := by
        rw [Sentence.Realize, Formula.realize_iInf]
        exact fun φ ↦ (mem_diagram.mp (S.2 φ.2)).2
      let ψ : L.Formula M := Formula.equivSentence.symm δ
      have hψQF : ψ.IsQF :=
        isQF_relabelEquiv_local (Equiv.sumEmpty M Empty) (isQF_constantsVarsEquiv_local hδQF)
      have hMψ : ψ.Realize (id : M → M) := (Formula.realize_equivSentence_symm_con M δ).mpr hMδ
      let ψ₀ : L.Formula ↥ψ.freeVarFinset := ψ.restrictFreeVar id
      let θ : L.Sentence := (Formula.relabel Sum.inr ψ₀.not).iAlls ↥ψ.freeVarFinset
      have hθU : θ.IsUniversal := by
        dsimp only [θ, Formula.iAlls]
        exact ((isQF_restrictFreeVar_local hψQF id).not.relabel _).relabel _ |>.isUniversal.alls
      have hMnotθ : ¬ M ⊨ θ := by
        rw [Sentence.Realize, Formula.realize_iAlls]
        intro hall
        have hsub := hall Subtype.val
        rw [Formula.realize_relabel, Formula.realize_not] at hsub
        exact hsub ((BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
          (v := Subtype.val) (xs := default) id (fun _ ↦ rfl)).mpr hMψ)
      have hnotMem : θ ∉ universalTheoryOfClass K := fun hmem ↦
        hMnotθ (Theory.realize_sentence_of_mem (universalTheoryOfClass K) hmem)
      simp only [universalTheoryOfClass, Set.mem_ofPred_eq, hθU, true_and] at hnotMem
      push Not at hnotMem
      obtain ⟨N, hNne, hNK, hNnotθ⟩ := hnotMem
      rw [Sentence.Realize, Formula.realize_iAlls, not_forall] at hNnotθ
      obtain ⟨v₀, hv₀⟩ := hNnotθ
      rw [Formula.realize_relabel, Formula.realize_not, not_not] at hv₀
      let v : M → N :=
        fun m ↦ if hm : m ∈ ψ.freeVarFinset then v₀ ⟨m, hm⟩ else Classical.choice hNne
      have hv₀' : ψ₀.Realize v₀ := by
        simpa only [Function.comp_def, Sum.elim_inr] using hv₀
      have hNψ : ψ.Realize v :=
        (BoundedFormula.realize_restrictFreeVar (φ := ψ) (f := id)
          (v := v₀) (xs := default) v (fun a ↦ by simp [v])).mp hv₀'
      have hNδ : @Sentence.Realize L[[M]] N
          (@withConstantsStructure L N _ M (constantsOn.structure v)) δ :=
        (Formula.realize_equivSentence_symm (M := N) δ v).mp hNψ
      refine ⟨N, hNne, hNK, v, ?_⟩
      let _ : (constantsOn M).Structure N := constantsOn.structure v
      exact ⟨fun φ hφS ↦ ((Formula.realize_iInf).mp hNδ) ⟨φ, hφS⟩⟩
    choose N hNne hNK v hv using hfin
    have : (finSubtheoryFilter (L.diagram M)).NeBot := finSubtheoryFilter_neBot (L.diagram M)
    obtain ⟨u, hu⟩ := Ultrafilter.exists_le (finSubtheoryFilter (L.diagram M))
    let P : Type (max u v w) :=
      UltraproductCarrier u (fun S : FinSubtheory (L.diagram M) ↦ (N S : Type (max u v w)))
    have hPK : CategoryTheory.Bundled.of (c := L.Structure) P ∈ K := hult u N hNne hNK
    have hPne : Nonempty P := ultraproductCarrier_nonempty u (fun S ↦ (N S : Type (max u v w)))
    let _ : ∀ S : FinSubtheory (L.diagram M), (constantsOn M).Structure (N S) :=
      fun S ↦ constantsOn.structure (v S)
    have hPexp : @LHom.IsExpansionOn L L[[M]] (L.lhomWithConstants M) P
        (@Ultraproduct.structure _ (fun S ↦ (N S : Type (max u v w))) u L (fun S ↦ (N S).str))
        (@Ultraproduct.structure _ (fun S ↦ (N S : Type (max u v w))) u L[[M]]
          (fun S ↦ @withConstantsStructure L (N S) (N S).str M (constantsOn.structure (v S)))) :=
      isExpansionOn_ultraproduct (L.lhomWithConstants M) u
    have hPdiag : @Theory.Model L[[M]] P
        (@Ultraproduct.structure _ (fun S ↦ (N S : Type (max u v w))) u L[[M]]
          (fun S ↦ @withConstantsStructure L (N S) (N S).str M (constantsOn.structure (v S))))
        (L.diagram M) :=
      losTheorem_theory_model_of_eventually (L := L[[M]]) u fun σ hσ ↦
        (eventually_mem_of_le_finSubtheoryFilter hu hσ).mono fun S hσS ↦
          @Theory.realize_sentence_of_mem L[[M]] (N S) _ (S.1 : L[[M]].Theory) (hv S) σ hσS
    let f : M ↪[L] P := @Embedding.ofModelsDiagram L M M.str P
      (@Ultraproduct.structure _ (fun S ↦ (N S : Type (max u v w))) u L (fun S ↦ (N S).str))
      (@Ultraproduct.structure _ (fun S ↦ (N S : Type (max u v w))) u L[[M]]
        (fun S ↦ @withConstantsStructure L (N S) (N S).str M (constantsOn.structure (v S))))
      hPexp hPdiag
    exact hemb M (CategoryTheory.Bundled.of (c := L.Structure) P) hM hPne hPK f

/-- Equivalent formulation of `losTarski_universalClass_iff` via substructures, isomorphisms, and
ultraproducts. -/
theorem losTarski_universalClass_iff_substructure_equiv_ultraproduct
    (K : Set (CategoryTheory.Bundled.{max u v w} L.Structure)) :
    IsUniversalClass K ↔
      IsClosedUnderSubstructures K ∧ IsClosedUnderEquivs K ∧ IsClosedUnderUltraproducts K := by
  rw [losTarski_universalClass_iff, isClosedUnderEmbeddings_iff_substructures_and_equivs, and_assoc]

/-- Bridge to `PaperLib.ModelTheory.Semantics.Diagram.LosTarski`: a first-order theory `T` is
equivalent on nonempty structures to a universal theory iff its models are closed under nonempty
substructures. -/
theorem losTarski_theory_iff (T : L.Theory) :
    (∃ T' : L.Theory, T'.IsUniversal ∧
      ∀ (M : Type (max u v w)) [L.Structure M] [Nonempty M], M ⊨ T ↔ M ⊨ T') ↔
    (∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] [N ⊨ T]
      (S : L.Substructure N), Nonempty S → S ⊨ T) :=
  (Theory.models_of_embedding_iff_exists_isUniversal.{u, v, w} (T := T)).symm.trans
    (Theory.models_of_embedding_iff_forall_substructure.{u, v, w} (T := T))

/-! ### Positive and Negative Witnesses for Universal Classes -/

/-- The theory of simple graphs `Theory.simpleGraph` is universal. -/
theorem simpleGraph_isUniversal : Theory.simpleGraph.IsUniversal :=
  ⟨fun _ hφ ↦ hφ.elim (fun h ↦ h ▸ Relations.isUniversal_irreflexive adj)
    (fun h ↦ h ▸ Relations.isUniversal_symmetric adj)⟩

/-- Positive witness: the class of simple graphs is a universal class (closed under substructures,
embeddings, and ultraproducts). -/
theorem simpleGraph_isUniversalClass :
    IsUniversalClass.{0, 0, w}
      {G : CategoryTheory.Bundled.{w} Language.graph.Structure | G ⊨ Theory.simpleGraph} :=
  ⟨Theory.simpleGraph, simpleGraph_isUniversal, fun _ _ ↦ Iff.rfl⟩

/-- Concrete non-degenerate positive witness: an ultraproduct of complete graphs on `Fin 3` models
`Theory.simpleGraph`. -/
theorem ultraproduct_completeGraph_models_simpleGraph (u : Ultrafilter ℕ) :
    @Theory.Model Language.graph
      (UltraproductCarrier u (fun _ : ℕ ↦ Fin 3))
      (@Ultraproduct.structure ℕ (fun _ ↦ Fin 3) u Language.graph
        (fun _ ↦ (⊤ : SimpleGraph (Fin 3)).structure))
      Theory.simpleGraph := by
  let _ : Language.graph.Structure (Fin 3) := (⊤ : SimpleGraph (Fin 3)).structure
  have _ : ∀ _ : ℕ, (Fin 3) ⊨ Theory.simpleGraph :=
    fun _ ↦ Language.simpleGraph_model (⊤ : SimpleGraph (Fin 3))
  exact losTheorem_theory_model (M := fun _ : ℕ ↦ Fin 3) u

/-- Positive witness: the class of linear orders is a universal class. -/
theorem linearOrderTheory_isUniversalClass :
    IsUniversalClass.{0, 0, w}
      {M : CategoryTheory.Bundled.{w} Language.order.Structure |
        M ⊨ Language.order.linearOrderTheory} :=
  ⟨Language.order.linearOrderTheory, inferInstance, fun _ _ ↦ Iff.rfl⟩

/-- Negative witness 1: dense linear orders without endpoints (`Language.order.dlo`) fail
substructure closure (`Unit ↪ ℚ`), and hence do not form a universal class. -/
theorem not_isUniversalClass_dlo :
    ¬ IsUniversalClass.{0, 0, 0}
      {M : CategoryTheory.Bundled.{0} Language.order.Structure | M ⊨ Language.order.dlo} := by
  intro hU
  have hcl := (losTarski_universalClass_iff _).mp hU
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have hordQ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  have hQdlo : ℚ ⊨ Language.order.dlo := Language.model_dlo
  let _ : Language.order.Structure Unit := Language.orderStructure Unit
  have hordU : Language.order.OrderedStructure Unit := ⟨fun _ ↦ Iff.rfl⟩
  let f : Unit ↪[Language.order] ℚ :=
    { toFun := fun _ ↦ (0 : ℚ)
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_fun' := fun {n} fn ↦ Empty.elim fn
      map_rel' := fun {n} r x ↦ by
        cases r
        have h1 : Structure.RelMap (leSymb : Language.order.Relations 2)
            ((fun _ : Unit ↦ (0 : ℚ)) ∘ x) ↔ (0 : ℚ) ≤ 0 := hordQ.relMap_leSymb _
        have h2 : Structure.RelMap (leSymb : Language.order.Relations 2) x ↔ x 0 ≤ x 1 :=
          hordU.relMap_leSymb x
        have h00 : (0 : ℚ) ≤ 0 ↔ x 0 ≤ x 1 := ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩
        exact h1.trans (h00.trans h2.symm) }
  have _ : Unit ⊨ Language.order.dlo :=
    hcl.1 (CategoryTheory.Bundled.of (c := Language.order.Structure) Unit)
      (CategoryTheory.Bundled.of (c := Language.order.Structure) ℚ) ⟨()⟩ ⟨(0 : ℚ)⟩ hQdlo f
  obtain ⟨_, hu⟩ := (Language.noTopOrder_of_dlo (L := Language.order) (M := Unit)).exists_not_le ()
  exact hu (le_refl ())

/-- Existential graph sentence asserting the existence of a reflexive vertex (`∃ x, adj x x`). -/
@[expose]
def existsLoopSentence : Language.graph.Sentence :=
  (BoundedFormula.rel adj ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).ex

/-- Semantics of `existsLoopSentence`: a graph structure models `existsLoopSentence` iff it has a
reflexive vertex. -/
theorem realize_existsLoopSentence_iff {V : Type w} [Language.graph.Structure V] :
    V ⊨ existsLoopSentence ↔ ∃ x : V, Structure.RelMap adj ![x, x] := by
  change (BoundedFormula.rel adj ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).ex.Realize
      default default ↔ _
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun x ↦ ?_
  simp only [BoundedFormula.Realize]
  have hvec : (fun i : Fin 2 ↦
      (![Term.var (Sum.inr (0 : Fin 1)), Term.var (Sum.inr (0 : Fin 1))] i :
          Language.graph.Term (Empty ⊕ Fin 1)).realize
        (Sum.elim (default : Empty → V) (Fin.snoc (default : Fin 0 → V) x))) = ![x, x] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;> rfl
  rw [hvec]

/-- Negative witness 2: graphs with a reflexive vertex (`{existsLoopSentence}`) fail substructure
closure (embedding the loopless singleton into a 2-vertex graph with a loop at `true`), and hence
do not form a universal class. -/
theorem not_isUniversalClass_existsLoop :
    ¬ IsUniversalClass.{0, 0, 0}
      {G : CategoryTheory.Bundled.{0} Language.graph.Structure |
        G ⊨ ({existsLoopSentence} : Language.graph.Theory)} := by
  intro hU
  have hcl := (losTarski_universalClass_iff _).mp hU
  let sBool : Language.graph.Structure Bool :=
    { funMap := fun fn ↦ Empty.elim fn
      RelMap := fun {_} r x ↦ by cases r; exact x 0 = true ∧ x 1 = true }
  let sUnit : Language.graph.Structure Unit :=
    { funMap := fun fn ↦ Empty.elim fn
      RelMap := fun {_} r _ ↦ by cases r; exact False }
  have hBoolMod : @Theory.Model Language.graph Bool sBool {existsLoopSentence} := by
    let _ : Language.graph.Structure Bool := sBool
    exact Theory.model_singleton_iff.mpr (realize_existsLoopSentence_iff.mpr ⟨true, ⟨rfl, rfl⟩⟩)
  let f : @Embedding Language.graph Unit Bool sUnit sBool :=
    { toFun := fun _ ↦ false
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_fun' := fun {n} fn ↦ Empty.elim fn
      map_rel' := fun {n} r x ↦ by
        cases r; exact ⟨fun ⟨h, _⟩ ↦ Bool.false_ne_true h, False.elim⟩ }
  have hUnitMod : @Theory.Model Language.graph Unit sUnit {existsLoopSentence} :=
    hcl.1 ⟨Unit, sUnit⟩ ⟨Bool, sBool⟩ ⟨()⟩ ⟨true⟩ hBoolMod f
  let _ : Language.graph.Structure Unit := sUnit
  obtain ⟨_, hloop⟩ := realize_existsLoopSentence_iff.mp (Theory.model_singleton_iff.mp hUnitMod)
  exact hloop

end LosTarski

end PaperLib.ModelTheory.UltraproductFraisse
