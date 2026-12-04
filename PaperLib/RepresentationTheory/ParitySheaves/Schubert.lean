module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Schubert Stratifications and Leray--Serre Degeneration for Even-Graded Free Modules

This module formalizes open Schubert poset strata, geometric Schubert cells and closures along
relative position maps on preordered coweight posets, and Leray--Serre spectral sequence
degeneration together with split-exact freeness propagation for even-graded free modules over a
commutative ring.

## Main declarations

* `CategoryTheory.schubertCell`, `CategoryTheory.schubertOrbitCell`,
  `CategoryTheory.schubertOrbitClosure`, `CategoryTheory.schubertOrbitClosure_eq_biUnion`,
  `CategoryTheory.schubertOrbitCell_subset_schubertOrbitClosure_iff`: open poset Schubert strata and
  geometric Schubert cell/closure stratifications along relative position maps.
* `CategoryTheory.IsEvenGradedFree`, `CategoryTheory.SerrePageCohomology`,
  `CategoryTheory.serreNextPageEquivOfDiffZero`, `CategoryTheory.serreE2NextPageEquiv`: even-graded
  free module families, spectral sequence page cohomology subquotients, and canonical `E_2`-page
  degeneration equivalences.
* `LinearEquiv.ofSplitExact`, `LinearEquiv.ofShortExactAndFree`,
  `CategoryTheory.IsEvenGradedFree.of_serreAbutmentFiltration`,
  `CategoryTheory.isEvenGradedFree_iteratedSerreAbutment`: linear splittings of short exact
  sequences with free quotient and preservation of even-graded freeness across finite Leray
  filtrations and iterated fibration towers.
-/

@[expose] public section

open scoped TensorProduct

namespace CategoryTheory

section SchubertPoset

variable {X : Type*}

/-- The open Schubert stratum inside the lower interval `Set.Iic μ` of a preorder, defined as the
set difference `Set.Iic μ \ Set.Iio μ` removing strict lower elements `μ' < μ`. -/
def schubertCell [Preorder X] (μ : X) : Set X := Set.Iic μ \ Set.Iio μ

/-- Definitional expansion of `schubertCell μ` as `Set.Iic μ \ Set.Iio μ`. -/
lemma schubertCell_def [Preorder X] (μ : X) : schubertCell μ = Set.Iic μ \ Set.Iio μ := rfl

/-- An element `μ'` belongs to `schubertCell μ` if and only if `μ' ≤ μ` and `¬ μ' < μ`. -/
@[simp, grind =]
lemma mem_schubertCell_iff [Preorder X] {μ' μ : X} :
    μ' ∈ schubertCell μ ↔ μ' ≤ μ ∧ ¬ μ' < μ := Iff.rfl

/-- The open Schubert stratum `schubertCell μ` is contained in `Set.Iic μ`. -/
lemma schubertCell_subset_Iic [Preorder X] (μ : X) : schubertCell μ ⊆ Set.Iic μ := Set.sdiff_subset

/-- The open Schubert stratum `schubertCell μ` is disjoint from the strict lower set `Set.Iio μ`. -/
lemma disjoint_schubertCell_Iio [Preorder X] (μ : X) :
    Disjoint (schubertCell μ) (Set.Iio μ) := disjoint_sdiff_self_left

/-- The lower interval `Set.Iic μ` decomposes as `schubertCell μ ∪ Set.Iio μ`. -/
lemma schubertCell_union_Iio [Preorder X] (μ : X) : schubertCell μ ∪ Set.Iio μ = Set.Iic μ :=
  Set.sdiff_union_of_subset Set.Iio_subset_Iic_self

/-- In a partial order, the open Schubert stratum `schubertCell μ` is the singleton `{μ}`. -/
@[simp]
lemma schubertCell_eq_singleton [PartialOrder X] (μ : X) : schubertCell μ = {μ} := by
  ext μ'
  simp only [mem_schubertCell_iff, lt_iff_le_and_ne, not_and, not_not, Set.mem_singleton_iff]
  exact ⟨fun ⟨hle, hne⟩ ↦ hne hle, fun h ↦ ⟨h.le, fun _ ↦ h⟩⟩

end SchubertPoset

section SchubertGeometry

/-- The geometric Schubert cell associated to a relative position map `coweight : Pt → X` at
`lam : X`, defined as the fiber `{p | coweight p = lam}`. -/
def schubertOrbitCell {X Pt : Type*} (coweight : Pt → X) (lam : X) : Set Pt :=
  {p | coweight p = lam}

/-- Definitional expansion of `schubertOrbitCell coweight lam` as `{p | coweight p = lam}`. -/
lemma schubertOrbitCell_def {X Pt : Type*} (coweight : Pt → X) (lam : X) :
    schubertOrbitCell coweight lam = {p | coweight p = lam} := rfl

/-- A point `p` belongs to `schubertOrbitCell coweight lam` if and only if `coweight p = lam`. -/
@[simp, grind =]
lemma mem_schubertOrbitCell_iff {X Pt : Type*} (coweight : Pt → X) {p : Pt} {lam : X} :
    p ∈ schubertOrbitCell coweight lam ↔ coweight p = lam := Iff.rfl

/-- The geometric Schubert closure associated to `coweight : Pt → X` at `μ : X`, defined as the
lower-set preimage `{p | coweight p ≤ μ}`. -/
def schubertOrbitClosure {X Pt : Type*} [Preorder X] (coweight : Pt → X) (μ : X) : Set Pt :=
  {p | coweight p ≤ μ}

/-- Definitional expansion of `schubertOrbitClosure coweight μ` as `{p | coweight p ≤ μ}`. -/
lemma schubertOrbitClosure_def {X Pt : Type*} [Preorder X] (coweight : Pt → X) (μ : X) :
    schubertOrbitClosure coweight μ = {p | coweight p ≤ μ} := rfl

/-- A point `p` belongs to `schubertOrbitClosure coweight μ` if and only if `coweight p ≤ μ`. -/
@[simp, grind =]
lemma mem_schubertOrbitClosure_iff {X Pt : Type*} [Preorder X] (coweight : Pt → X) {p : Pt}
    {μ : X} : p ∈ schubertOrbitClosure coweight μ ↔ coweight p ≤ μ := Iff.rfl

/-- If `coweight` is invariant under an action of `G` on `Pt`, then every geometric Schubert cell
`schubertOrbitCell coweight lam` is `G`-invariant. -/
lemma smul_mem_schubertOrbitCell_iff {G X Pt : Type*} [SMul G Pt] (coweight : Pt → X)
    (hinv : ∀ (g : G) (p : Pt), coweight (g • p) = coweight p) (g : G) (p : Pt) (lam : X) :
    g • p ∈ schubertOrbitCell coweight lam ↔ p ∈ schubertOrbitCell coweight lam := by
  simp [hinv]

/-- Geometric Schubert cells over distinct indices `lam₁ ≠ lam₂` are disjoint. -/
lemma disjoint_schubertOrbitCell {X Pt : Type*} (coweight : Pt → X) {lam₁ lam₂ : X}
    (hne : lam₁ ≠ lam₂) :
    Disjoint (schubertOrbitCell coweight lam₁) (schubertOrbitCell coweight lam₂) := by
  rw [Set.disjoint_left]
  exact fun _ hp₁ hp₂ ↦ hne (hp₁.symm.trans hp₂)

/-- Every point `p : Pt` lies in a geometric Schubert cell, namely that of `coweight p`. -/
lemma exists_mem_schubertOrbitCell {X Pt : Type*} (coweight : Pt → X) (p : Pt) :
    ∃ lam : X, p ∈ schubertOrbitCell coweight lam := ⟨coweight p, rfl⟩

/-- Every geometric Schubert closure `schubertOrbitClosure coweight μ` decomposes as the union of
`schubertOrbitCell coweight lam` over `lam ∈ Set.Iic μ`. -/
lemma schubertOrbitClosure_eq_biUnion {X Pt : Type*} [Preorder X] (coweight : Pt → X) (μ : X) :
    schubertOrbitClosure coweight μ = ⋃ lam ∈ Set.Iic μ, schubertOrbitCell coweight lam := by
  ext p
  simp only [mem_schubertOrbitClosure_iff, Set.mem_iUnion, Set.mem_Iic, mem_schubertOrbitCell_iff]
  exact ⟨fun h ↦ ⟨coweight p, h, rfl⟩, fun ⟨_, hle, heq⟩ ↦ heq ▸ hle⟩

/-- If `lam ≤ μ`, then `schubertOrbitCell coweight lam` is contained in
`schubertOrbitClosure coweight μ`. -/
lemma schubertOrbitCell_subset_schubertOrbitClosure_of_le {X Pt : Type*} [Preorder X]
    (coweight : Pt → X) {lam μ : X} (h : lam ≤ μ) :
    schubertOrbitCell coweight lam ⊆ schubertOrbitClosure coweight μ := by
  intro p hp
  rw [mem_schubertOrbitClosure_iff]
  rw [mem_schubertOrbitCell_iff] at hp
  exact hp.le.trans h

/-- Every geometric Schubert cell `schubertOrbitCell coweight μ` is contained in its own closure
`schubertOrbitClosure coweight μ`. -/
lemma schubertOrbitCell_subset_schubertOrbitClosure_self {X Pt : Type*} [Preorder X]
    (coweight : Pt → X) (μ : X) :
    schubertOrbitCell coweight μ ⊆ schubertOrbitClosure coweight μ :=
  schubertOrbitCell_subset_schubertOrbitClosure_of_le coweight le_rfl

/-- If `schubertOrbitCell coweight lam` meets `schubertOrbitClosure coweight μ` nonemptily, then
`lam ≤ μ`. -/
lemma le_of_nonempty_schubertOrbitCell_inter_closure {X Pt : Type*} [Preorder X]
    (coweight : Pt → X) {lam μ : X}
    (hne : (schubertOrbitCell coweight lam ∩ schubertOrbitClosure coweight μ).Nonempty) :
    lam ≤ μ := by
  rcases hne with ⟨p, hp_cell, hp_clos⟩
  exact hp_cell ▸ hp_clos

/-- Order characterization of geometric Schubert closures: for any nonempty cell
`schubertOrbitCell coweight lam`, it is contained in `schubertOrbitClosure coweight μ` if and only
if `lam ≤ μ`. -/
lemma schubertOrbitCell_subset_schubertOrbitClosure_iff {X Pt : Type*} [Preorder X]
    (coweight : Pt → X) {lam μ : X} (hne : (schubertOrbitCell coweight lam).Nonempty) :
    schubertOrbitCell coweight lam ⊆ schubertOrbitClosure coweight μ ↔ lam ≤ μ := by
  refine ⟨fun hsub ↦ le_of_nonempty_schubertOrbitCell_inter_closure coweight ?_,
    schubertOrbitCell_subset_schubertOrbitClosure_of_le coweight⟩
  rcases hne with ⟨p, hp⟩
  exact ⟨p, hp, hsub hp⟩

/-- Monotonicity of geometric Schubert closures: `μ₁ ≤ μ₂` implies
`schubertOrbitClosure coweight μ₁ ⊆ schubertOrbitClosure coweight μ₂`. -/
lemma schubertOrbitClosure_mono {X Pt : Type*} [Preorder X] (coweight : Pt → X) {μ₁ μ₂ : X}
    (h : μ₁ ≤ μ₂) : schubertOrbitClosure coweight μ₁ ⊆ schubertOrbitClosure coweight μ₂ :=
  fun _ hp ↦ hp.trans h

/-- Exhaustion of the ambient space `Pt` by the indexed union of all geometric Schubert closures. -/
@[simp]
lemma iUnion_schubertOrbitClosure_eq_univ {X Pt : Type*} [Preorder X] (coweight : Pt → X) :
    (⋃ μ : X, schubertOrbitClosure coweight μ) = Set.univ := by
  ext p
  simp only [Set.mem_iUnion, mem_schubertOrbitClosure_iff, Set.mem_univ, iff_true]
  exact ⟨coweight p, le_rfl⟩

/-- Positive non-vacuity witness: for the relative position map `k ↦ 2 * k` on `ℤ`, the cell at `0`
is contained in the Schubert closure of `2`. -/
lemma schubertOrbitCell_subset_closure_zero_le_two :
    schubertOrbitCell (fun k : ℤ ↦ 2 * k) 0 ⊆ schubertOrbitClosure (fun k : ℤ ↦ 2 * k) 2 :=
  schubertOrbitCell_subset_schubertOrbitClosure_of_le (fun k : ℤ ↦ 2 * k) (by omega)

/-- Negative non-tautology witness: for the relative position map `k ↦ 2 * k` on `ℤ`, the nonempty
cell at `2` (inhabited by `1 : ℤ`) is not contained in the Schubert closure of `0`. -/
lemma not_schubertOrbitCell_subset_closure_two_le_zero :
    ¬ (schubertOrbitCell (fun k : ℤ ↦ 2 * k) 2 ⊆ schubertOrbitClosure (fun k : ℤ ↦ 2 * k) 0) := by
  intro h
  have h1 : (2 : ℤ) * 1 ≤ 0 := h (by simp)
  omega

end SchubertGeometry

/-- A `ℤ`-graded `Λ`-module family `H` is even-graded free if each degree `H n` is a free
`Λ`-module and vanishes (`Subsingleton`) whenever `n` is odd. -/
def IsEvenGradedFree (Λ : Type*) [CommRing Λ] (H : ℤ → Type*)
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)] : Prop :=
  (∀ n : ℤ, Module.Free Λ (H n)) ∧ ∀ n : ℤ, Odd n → Subsingleton (H n)

section EvenGradedFree

/-- Unfolding characterization of `IsEvenGradedFree`: every degree is `Λ`-free and every odd degree
is subsingleton. -/
@[simp, grind =]
lemma isEvenGradedFree_iff {Λ : Type*} [CommRing Λ] {H : ℤ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)] :
    IsEvenGradedFree Λ H ↔
      (∀ n : ℤ, Module.Free Λ (H n)) ∧ ∀ n : ℤ, Odd n → Subsingleton (H n) :=
  Iff.rfl

/-- Every degree of an even-graded free family is a free `Λ`-module. -/
lemma IsEvenGradedFree.free {Λ : Type*} [CommRing Λ] {H : ℤ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)] (hH : IsEvenGradedFree Λ H) (n : ℤ) :
    Module.Free Λ (H n) := hH.1 n

/-- Every odd degree of an even-graded free family is subsingleton. -/
lemma IsEvenGradedFree.subsingleton_of_odd {Λ : Type*} [CommRing Λ] {H : ℤ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)] (hH : IsEvenGradedFree Λ H) {n : ℤ}
    (hn : Odd n) : Subsingleton (H n) := hH.2 n hn

/-- Every element in an odd degree of an even-graded free family equals zero. -/
lemma IsEvenGradedFree.eq_zero_of_odd {Λ : Type*} [CommRing Λ] {H : ℤ → Type*}
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)] (hH : IsEvenGradedFree Λ H) {n : ℤ}
    (hn : Odd n) (x : H n) : x = 0 :=
  @Subsingleton.elim _ (hH.subsingleton_of_odd hn) x 0

/-- Transport of `IsEvenGradedFree` across degreewise `Λ`-linear equivalences. -/
lemma IsEvenGradedFree.of_equiv {Λ : Type*} [CommRing Λ] {H₁ H₂ : ℤ → Type*}
    [∀ n, AddCommGroup (H₁ n)] [∀ n, Module Λ (H₁ n)]
    [∀ n, AddCommGroup (H₂ n)] [∀ n, Module Λ (H₂ n)]
    (hH₁ : IsEvenGradedFree Λ H₁) (e : ∀ n : ℤ, H₁ n ≃ₗ[Λ] H₂ n) :
    IsEvenGradedFree Λ H₂ := by
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have : Module.Free Λ (H₁ n) := hH₁.free n
    exact Module.Free.of_equiv (e n)
  · have hsub : Subsingleton (H₁ n) := hH₁.subsingleton_of_odd hn
    exact ⟨fun x y ↦ (e n).symm.injective
      (@Subsingleton.elim _ hsub ((e n).symm x) ((e n).symm y))⟩

/-- If the sum `p + q` of two integers is odd, then either `p` is odd or `q` is odd. -/
lemma odd_or_odd_of_odd_add {p q : ℤ} (h : Odd (p + q)) : Odd p ∨ Odd q := by
  rcases Int.even_or_odd p with hp | hp
  · rcases Int.even_or_odd q with hq | hq
    · exact absurd (hp.add hq) (Int.not_even_iff_odd.mpr h)
    · exact Or.inr hq
  · exact Or.inl hp

/-- For any integers `p, q, r`, either the source total degree `p + q` or the Serre differential
target total degree `(p + r) + (q - r + 1) = p + q + 1` is odd. -/
lemma odd_total_or_odd_target_total (p q r : ℤ) :
    Odd (p + q) ∨ Odd ((p + r) + (q - r + 1)) := by
  have heq : (p + r) + (q - r + 1) = (p + q) + 1 := by omega
  rw [heq]
  rcases Int.even_or_odd (p + q) with heven | hodd
  · exact Or.inr heven.add_one
  · exact Or.inl hodd

/-- On a bigraded `Λ`-module page `E` whose odd total degrees `p + q` are subsingleton, every
differential `d : E p q →ₗ[Λ] E (p + r) (q - r + 1)` of total degree `+1` vanishes. -/
lemma serreDifferential_eq_zero_of_odd_total_subsingleton {Λ : Type*} [CommRing Λ]
    (E : ℤ → ℤ → Type*) [∀ p q, AddCommGroup (E p q)] [∀ p q, Module Λ (E p q)]
    (hOdd : ∀ p q : ℤ, Odd (p + q) → Subsingleton (E p q))
    {p q r : ℤ} (d : E p q →ₗ[Λ] E (p + r) (q - r + 1)) : d = 0 := by
  ext x
  rcases odd_total_or_odd_target_total p q r with hdom | hcod
  · have hx : x = 0 := @Subsingleton.elim _ (hOdd p q hdom) x 0
    simp [hx]
  · exact @Subsingleton.elim _ (hOdd (p + r) (q - r + 1) hcod) (d x) 0

/-- If `B` and `F` satisfy `IsEvenGradedFree`, then for every bidegree `(p, q)` the tensor product
`B p ⊗[Λ] F q` is a free `Λ`-module. -/
lemma IsEvenGradedFree.tensorBidegree_free {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) (p q : ℤ) :
    Module.Free Λ (B p ⊗[Λ] F q) := by
  have : Module.Free Λ (B p) := hB.free p
  have : Module.Free Λ (F q) := hF.free q
  infer_instance

/-- If `B` and `F` satisfy `IsEvenGradedFree`, then for every bidegree `(p, q)` with `p + q` odd,
`B p ⊗[Λ] F q` is subsingleton. -/
lemma IsEvenGradedFree.tensorBidegree_subsingleton_of_odd {Λ : Type*} [CommRing Λ]
    {B F : ℤ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) {p q : ℤ} (hodd : Odd (p + q)) :
    Subsingleton (B p ⊗[Λ] F q) := by
  rcases odd_or_odd_of_odd_add hodd with hp | hq
  · have : Subsingleton (B p) := hB.subsingleton_of_odd hp
    infer_instance
  · have : Subsingleton (F q) := hF.subsingleton_of_odd hq
    infer_instance

/-- When `B` and `F` satisfy `IsEvenGradedFree`, every `Λ`-linear differential
`d : B p ⊗[Λ] F q →ₗ[Λ] B (p + r) ⊗[Λ] F (q - r + 1)` vanishes. -/
lemma serreDifferential_eq_zero_of_isEvenGradedFree {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F)
    {p q r : ℤ} (d : (B p ⊗[Λ] F q) →ₗ[Λ] (B (p + r) ⊗[Λ] F (q - r + 1))) : d = 0 :=
  serreDifferential_eq_zero_of_odd_total_subsingleton (fun a b ↦ B a ⊗[Λ] F b)
    (fun _ _ hab ↦ hB.tensorBidegree_subsingleton_of_odd hF hab) d

/-- The cohomology subquotient `ker(d_out) / im(d_in)` of a spectral sequence page term `E` with
incoming differential `d_in : E_in →ₗ[Λ] E` and outgoing differential `d_out : E →ₗ[Λ] E_out`. -/
abbrev SerrePageCohomology {Λ E_in E E_out : Type*} [CommRing Λ]
    [AddCommGroup E_in] [Module Λ E_in] [AddCommGroup E] [Module Λ E]
    [AddCommGroup E_out] [Module Λ E_out]
    (d_in : E_in →ₗ[Λ] E) (d_out : E →ₗ[Λ] E_out) : Type _ :=
  LinearMap.ker d_out ⧸ (LinearMap.range d_in).comap (LinearMap.ker d_out).subtype

/-- When both `d_in = 0` and `d_out = 0`, the spectral sequence page subquotient
`SerrePageCohomology d_in d_out` is canonically `Λ`-linearly isomorphic to `E`. -/
def serreNextPageEquivOfDiffZero {Λ E_in E E_out : Type*} [CommRing Λ]
    [AddCommGroup E_in] [Module Λ E_in] [AddCommGroup E] [Module Λ E]
    [AddCommGroup E_out] [Module Λ E_out]
    (d_in : E_in →ₗ[Λ] E) (d_out : E →ₗ[Λ] E_out)
    (h_in : d_in = 0) (h_out : d_out = 0) :
    SerrePageCohomology d_in d_out ≃ₗ[Λ] E where
  toFun := Submodule.liftQ ((LinearMap.range d_in).comap (LinearMap.ker d_out).subtype)
    (LinearMap.ker d_out).subtype (by simp [h_in])
  invFun x := Submodule.Quotient.mk ⟨x, by simp [h_out]⟩
  map_add' x y := map_add _ x y
  map_smul' r x := map_smul _ r x
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv _ := rfl

/-- Underlying forward `Λ`-linear map of `serreNextPageEquivOfDiffZero` as `Submodule.liftQ` of the
kernel subtype inclusion. -/
lemma serreNextPageEquivOfDiffZero_def {Λ E_in E E_out : Type*} [CommRing Λ]
    [AddCommGroup E_in] [Module Λ E_in] [AddCommGroup E] [Module Λ E]
    [AddCommGroup E_out] [Module Λ E_out]
    (d_in : E_in →ₗ[Λ] E) (d_out : E →ₗ[Λ] E_out) (h_in : d_in = 0) (h_out : d_out = 0) :
    (serreNextPageEquivOfDiffZero d_in d_out h_in h_out).toLinearMap =
      Submodule.liftQ ((LinearMap.range d_in).comap (LinearMap.ker d_out).subtype)
        (LinearMap.ker d_out).subtype (by simp [h_in]) :=
  LinearMap.ext fun _ ↦ rfl

/-- Applying `serreNextPageEquivOfDiffZero` to the quotient class of `x` returns `x.1`. -/
@[simp]
lemma serreNextPageEquivOfDiffZero_apply {Λ E_in E E_out : Type*} [CommRing Λ]
    [AddCommGroup E_in] [Module Λ E_in] [AddCommGroup E] [Module Λ E]
    [AddCommGroup E_out] [Module Λ E_out]
    (d_in : E_in →ₗ[Λ] E) (d_out : E →ₗ[Λ] E_out) (h_in : d_in = 0) (h_out : d_out = 0)
    (x : LinearMap.ker d_out) :
    serreNextPageEquivOfDiffZero d_in d_out h_in h_out (Submodule.Quotient.mk x) = x.1 := rfl

/-- Applying the inverse of `serreNextPageEquivOfDiffZero` to `x` returns its quotient class in
`SerrePageCohomology d_in d_out`. -/
@[simp]
lemma serreNextPageEquivOfDiffZero_symm_apply {Λ E_in E E_out : Type*} [CommRing Λ]
    [AddCommGroup E_in] [Module Λ E_in] [AddCommGroup E] [Module Λ E]
    [AddCommGroup E_out] [Module Λ E_out]
    (d_in : E_in →ₗ[Λ] E) (d_out : E →ₗ[Λ] E_out) (h_in : d_in = 0) (h_out : d_out = 0) (x : E) :
    (serreNextPageEquivOfDiffZero d_in d_out h_in h_out).symm x =
      Submodule.Quotient.mk ⟨x, by simp [h_out]⟩ := rfl

/-- Canonical `Λ`-linear isomorphism `SerrePageCohomology d_in d_out ≃ₗ[Λ] B p ⊗[Λ] F q` on the
tensor-product page of two even-graded free `Λ`-module families `B` and `F`. -/
def serreE2NextPageEquiv {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) (p q r : ℤ)
    (d_in : (B (p - r) ⊗[Λ] F (q + r - 1)) →ₗ[Λ] (B p ⊗[Λ] F q))
    (d_out : (B p ⊗[Λ] F q) →ₗ[Λ] (B (p + r) ⊗[Λ] F (q - r + 1))) :
    SerrePageCohomology d_in d_out ≃ₗ[Λ] (B p ⊗[Λ] F q) :=
  serreNextPageEquivOfDiffZero d_in d_out
    (by
      have hsum : (p - r) + (q + r - 1) + 1 = p + q := by omega
      rcases Int.even_or_odd ((p - r) + (q + r - 1)) with hev | hodd
      · have := hB.tensorBidegree_subsingleton_of_odd hF (p := p) (q := q) (hsum ▸ hev.add_one)
        exact Subsingleton.elim _ _
      · have := hB.tensorBidegree_subsingleton_of_odd hF hodd
        exact Subsingleton.elim _ _)
    (serreDifferential_eq_zero_of_isEvenGradedFree hB hF d_out)

/-- Definitional characterization of `serreE2NextPageEquiv` via `serreNextPageEquivOfDiffZero`. -/
lemma serreE2NextPageEquiv_def {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) (p q r : ℤ)
    (d_in : (B (p - r) ⊗[Λ] F (q + r - 1)) →ₗ[Λ] (B p ⊗[Λ] F q))
    (d_out : (B p ⊗[Λ] F q) →ₗ[Λ] (B (p + r) ⊗[Λ] F (q - r + 1))) :
    serreE2NextPageEquiv hB hF p q r d_in d_out =
      serreNextPageEquivOfDiffZero d_in d_out
        (by
          have hsum : (p - r) + (q + r - 1) + 1 = p + q := by omega
          rcases Int.even_or_odd ((p - r) + (q + r - 1)) with hev | hodd
          · have := hB.tensorBidegree_subsingleton_of_odd hF (p := p) (q := q) (hsum ▸ hev.add_one)
            exact Subsingleton.elim _ _
          · have := hB.tensorBidegree_subsingleton_of_odd hF hodd
            exact Subsingleton.elim _ _)
        (serreDifferential_eq_zero_of_isEvenGradedFree hB hF d_out) := rfl

/-- Applying `serreE2NextPageEquiv` to the quotient class of `x` returns `x.1`. -/
@[simp]
lemma serreE2NextPageEquiv_apply {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) (p q r : ℤ)
    (d_in : (B (p - r) ⊗[Λ] F (q + r - 1)) →ₗ[Λ] (B p ⊗[Λ] F q))
    (d_out : (B p ⊗[Λ] F q) →ₗ[Λ] (B (p + r) ⊗[Λ] F (q - r + 1))) (x : LinearMap.ker d_out) :
    serreE2NextPageEquiv hB hF p q r d_in d_out (Submodule.Quotient.mk x) = x.1 := rfl

/-- Applying the inverse of `serreE2NextPageEquiv` to `x` returns its quotient class in
`SerrePageCohomology d_in d_out`. -/
@[simp]
lemma serreE2NextPageEquiv_symm_apply {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F) (p q r : ℤ)
    (d_in : (B (p - r) ⊗[Λ] F (q + r - 1)) →ₗ[Λ] (B p ⊗[Λ] F q))
    (d_out : (B p ⊗[Λ] F q) →ₗ[Λ] (B (p + r) ⊗[Λ] F (q - r + 1))) (x : B p ⊗[Λ] F q) :
    (serreE2NextPageEquiv hB hF p q r d_in d_out).symm x =
      Submodule.Quotient.mk ⟨x, by
        simp [serreDifferential_eq_zero_of_isEvenGradedFree hB hF d_out]⟩ := rfl

/-- For any bidegree section `σ : ℤ → ℤ × ℤ` with `(σ n).1 + (σ n).2 = n`, the diagonal tensor
family `n ↦ B (σ n).1 ⊗[Λ] F (σ n).2` of two even-graded free families is even-graded free. -/
lemma IsEvenGradedFree.tensorDiagonal {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F)
    (σ : ℤ → ℤ × ℤ) (hσ : ∀ n : ℤ, (σ n).1 + (σ n).2 = n) :
    IsEvenGradedFree Λ (fun n ↦ B (σ n).1 ⊗[Λ] F (σ n).2) := by
  refine ⟨fun n ↦ hB.tensorBidegree_free hF (σ n).1 (σ n).2, fun n hn ↦ ?_⟩
  rw [← hσ n] at hn
  exact hB.tensorBidegree_subsingleton_of_odd hF hn

/-- For any finite indexed family of bidegrees `(bidegree n i)` summing to `n`, the finite product
`n ↦ ∀ i : Fin (bidegreeCount n), B (bidegree n i).1 ⊗[Λ] F (bidegree n i).2` of two even-graded
free families is even-graded free. -/
lemma IsEvenGradedFree.piBidegree {Λ : Type*} [CommRing Λ] {B F : ℤ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F)
    (bidegreeCount : ℤ → ℕ) (bidegree : ∀ n : ℤ, Fin (bidegreeCount n) → ℤ × ℤ)
    (hbidegree : ∀ (n : ℤ) (i : Fin (bidegreeCount n)),
      (bidegree n i).1 + (bidegree n i).2 = n) :
    IsEvenGradedFree Λ
      (fun n ↦ (i : Fin (bidegreeCount n)) → (B (bidegree n i).1 ⊗[Λ] F (bidegree n i).2)) := by
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have : ∀ i : Fin (bidegreeCount n),
        Module.Free Λ (B (bidegree n i).1 ⊗[Λ] F (bidegree n i).2) :=
      fun i ↦ hB.tensorBidegree_free hF (bidegree n i).1 (bidegree n i).2
    infer_instance
  · have : ∀ i : Fin (bidegreeCount n),
        Subsingleton (B (bidegree n i).1 ⊗[Λ] F (bidegree n i).2) := by
      intro i
      have hodd_i : Odd ((bidegree n i).1 + (bidegree n i).2) := by rw [hbidegree n i]; exact hn
      exact hB.tensorBidegree_subsingleton_of_odd hF hodd_i
    infer_instance

end EvenGradedFree

section SplitExactFree

/-- Every surjective `Λ`-linear map `p : B →ₗ[Λ] C` onto a free `Λ`-module `C` admits a `Λ`-linear
section `s : C →ₗ[Λ] B` satisfying `p ∘ₗ s = LinearMap.id`. -/
lemma exists_linearSection_of_surjective_free {Λ B C : Type*} [CommRing Λ]
    [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C] [Module.Free Λ C]
    (p : B →ₗ[Λ] C) (hp : Function.Surjective p) :
    ∃ s : C →ₗ[Λ] B, p ∘ₗ s = LinearMap.id := by
  let b := Module.Free.chooseBasis Λ C
  let s : C →ₗ[Λ] B := b.constr Λ (fun i ↦ Classical.choose (hp (b i)))
  refine ⟨s, b.ext fun i ↦ ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, s,
    Module.Basis.constr_basis]
  exact Classical.choose_spec (hp (b i))

/-- Given an exact pair of `Λ`-linear maps `i : A →ₗ[Λ] B` and `p : B →ₗ[Λ] C` with `i` injective
and a linear section `s : C →ₗ[Λ] B` satisfying `p ∘ₗ s = LinearMap.id`, `i.coprod s` induces a
`Λ`-linear equivalence `(A × C) ≃ₗ[Λ] B`. -/
noncomputable def _root_.LinearEquiv.ofSplitExact {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (s : C →ₗ[Λ] B)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hs : p ∘ₗ s = LinearMap.id) : (A × C) ≃ₗ[Λ] B :=
  LinearEquiv.ofBijective (i.coprod s) ⟨by
    intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    simp only [LinearMap.coprod_apply] at h
    have hc : c₁ = c₂ := by
      have hp := congr_arg p h
      have hs₁ := LinearMap.congr_fun hs c₁
      have hs₂ := LinearMap.congr_fun hs c₂
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hs₁ hs₂
      simpa only [map_add, hexact.apply_apply_eq_zero, zero_add, hs₁, hs₂] using hp
    subst hc
    exact Prod.ext (hi (add_right_cancel h)) rfl,
    by
    intro b
    have hker : b - s (p b) ∈ LinearMap.ker p := by
      have hs_b := LinearMap.congr_fun hs (p b)
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hs_b
      simp [LinearMap.mem_ker, hs_b]
    rw [hexact.linearMap_ker_eq] at hker
    rcases hker with ⟨a, ha⟩
    exact ⟨(a, p b), by simp [ha]⟩⟩

/-- Underlying forward `Λ`-linear map of `LinearEquiv.ofSplitExact` as `i.coprod s`. -/
lemma _root_.LinearEquiv.ofSplitExact_def {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (s : C →ₗ[Λ] B)
    (hi : Function.Injective i) (hexact : Function.Exact i p) (hs : p ∘ₗ s = LinearMap.id) :
    (LinearEquiv.ofSplitExact i p s hi hexact hs).toLinearMap = i.coprod s := rfl

/-- Applying `LinearEquiv.ofSplitExact` to `x : A × C` evaluates to `i x.1 + s x.2`. -/
@[simp]
lemma _root_.LinearEquiv.ofSplitExact_apply {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (s : C →ₗ[Λ] B)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hs : p ∘ₗ s = LinearMap.id) (x : A × C) :
    LinearEquiv.ofSplitExact i p s hi hexact hs x = i x.1 + s x.2 := rfl

/-- The second component of `(LinearEquiv.ofSplitExact i p s hi hexact hs).symm b` is `p b`. -/
@[simp]
lemma _root_.LinearEquiv.ofSplitExact_symm_snd {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (s : C →ₗ[Λ] B)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hs : p ∘ₗ s = LinearMap.id) (b : B) :
    ((LinearEquiv.ofSplitExact i p s hi hexact hs).symm b).2 = p b := by
  let e := LinearEquiv.ofSplitExact i p s hi hexact hs
  have hb : i (e.symm b).1 + s (e.symm b).2 = b := e.apply_symm_apply b
  have hp := congr_arg p hb
  have hs_c := LinearMap.congr_fun hs (e.symm b).2
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hs_c
  simpa only [map_add, hexact.apply_apply_eq_zero, zero_add, hs_c] using hp

/-- Applying `i` to the first component of `(LinearEquiv.ofSplitExact i p s hi hexact hs).symm b`
recovers `b - s (p b)`. -/
@[simp]
lemma _root_.LinearEquiv.ofSplitExact_apply_symm_fst {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (s : C →ₗ[Λ] B)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hs : p ∘ₗ s = LinearMap.id) (b : B) :
    i ((LinearEquiv.ofSplitExact i p s hi hexact hs).symm b).1 = b - s (p b) := by
  let e := LinearEquiv.ofSplitExact i p s hi hexact hs
  have hb : i (e.symm b).1 + s (e.symm b).2 = b := e.apply_symm_apply b
  rw [LinearEquiv.ofSplitExact_symm_snd] at hb
  exact eq_sub_of_add_eq hb

/-- Given a short exact sequence `0 → A → B → C → 0` of `Λ`-modules with `C` free over `Λ`,
choosing a `Λ`-linear section of `p` produces a `Λ`-linear splitting `(A × C) ≃ₗ[Λ] B`. -/
noncomputable def _root_.LinearEquiv.ofShortExactAndFree {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup C] [Module Λ C] [Module.Free Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) : (A × C) ≃ₗ[Λ] B :=
  LinearEquiv.ofSplitExact i p
    (Classical.choose (exists_linearSection_of_surjective_free p hp))
    hi hexact
    (Classical.choose_spec (exists_linearSection_of_surjective_free p hp))

/-- Definitional expansion of `LinearEquiv.ofShortExactAndFree` in terms of
`LinearEquiv.ofSplitExact` and a chosen linear section of `p`. -/
lemma _root_.LinearEquiv.ofShortExactAndFree_def {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup C] [Module Λ C] [Module.Free Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) :
    LinearEquiv.ofShortExactAndFree i p hi hexact hp =
      LinearEquiv.ofSplitExact i p
        (Classical.choose (exists_linearSection_of_surjective_free p hp))
        hi hexact
        (Classical.choose_spec (exists_linearSection_of_surjective_free p hp)) := rfl

/-- Evaluating `LinearEquiv.ofShortExactAndFree` on `(a, 0)` returns `i a`. -/
@[simp]
lemma _root_.LinearEquiv.ofShortExactAndFree_apply_zero_right {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup C] [Module Λ C] [Module.Free Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) (a : A) :
    LinearEquiv.ofShortExactAndFree i p hi hexact hp (a, 0) = i a := by
  rw [LinearEquiv.ofShortExactAndFree_def]
  simp

/-- The second component of `(LinearEquiv.ofShortExactAndFree i p hi hexact hp).symm b` is `p b`. -/
@[simp]
lemma _root_.LinearEquiv.ofShortExactAndFree_symm_snd {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B]
    [AddCommGroup C] [Module Λ C] [Module.Free Λ C]
    (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C) (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) (b : B) :
    ((LinearEquiv.ofShortExactAndFree i p hi hexact hp).symm b).2 = p b := by
  rw [LinearEquiv.ofShortExactAndFree_def]
  simp

/-- In a short exact sequence `0 → A → B → C → 0` of `Λ`-modules, if `A` and `C` are free
`Λ`-modules, then `B` is a free `Λ`-module. -/
lemma module_free_of_shortExact {Λ A B C : Type*} [CommRing Λ]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    [Module.Free Λ A] [Module.Free Λ C] (i : A →ₗ[Λ] B) (p : B →ₗ[Λ] C)
    (hi : Function.Injective i) (hexact : Function.Exact i p) (hp : Function.Surjective p) :
    Module.Free Λ B :=
  Module.Free.of_equiv (LinearEquiv.ofShortExactAndFree i p hi hexact hp)

/-- If a `ℤ`-graded `Λ`-module family `H` satisfies `H 0 ≃ₗ[Λ] Λ` and is subsingleton in all
nonzero degrees, then `H` satisfies `IsEvenGradedFree`. -/
lemma isEvenGradedFree_of_concentrated_degree_zero {Λ : Type*} [CommRing Λ]
    (H : ℤ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)]
    (e0 : H 0 ≃ₗ[Λ] Λ) (h_ne : ∀ n : ℤ, n ≠ 0 → Subsingleton (H n)) :
    IsEvenGradedFree Λ H := by
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; exact Module.Free.of_equiv e0.symm
    · have : Subsingleton (H n) := h_ne n hn0
      infer_instance
  · apply h_ne n
    rintro rfl
    exact Int.not_even_iff_odd.mpr hn Even.zero

/-- Leray--Serre spectral sequence abutment theorem: if `B` and `F` satisfy `IsEvenGradedFree` and
each graded piece `H n` is isomorphic to the terminal stage `Fil n (stepCount n)` of a finite
filtration starting from a subsingleton `Fil n 0`, where each filtration step sits in a short exact
sequence with quotient `SerrePageCohomology (d_in n j) (d_out n j)` at bidegree
`p n j + q n j = n` on `B (p n j) ⊗[Λ] F (q n j)`, then `H` satisfies `IsEvenGradedFree`. -/
lemma IsEvenGradedFree.of_serreAbutmentFiltration {Λ : Type*} [CommRing Λ]
    {B F H : ℤ → Type*} [∀ n, AddCommGroup (B n)] [∀ n, Module Λ (B n)]
    [∀ n, AddCommGroup (F n)] [∀ n, Module Λ (F n)]
    [∀ n, AddCommGroup (H n)] [∀ n, Module Λ (H n)]
    (hB : IsEvenGradedFree Λ B) (hF : IsEvenGradedFree Λ F)
    (Fil : ℤ → ℕ → Type*) [∀ n j, AddCommGroup (Fil n j)] [∀ n j, Module Λ (Fil n j)]
    (stepCount : ℤ → ℕ) (p q r : ℤ → ℕ → ℤ)
    (hpq : ∀ (n : ℤ) (j : ℕ), j < stepCount n → p n j + q n j = n)
    (d_in : ∀ n j,
      (B (p n j - r n j) ⊗[Λ] F (q n j + r n j - 1)) →ₗ[Λ] (B (p n j) ⊗[Λ] F (q n j)))
    (d_out : ∀ n j,
      (B (p n j) ⊗[Λ] F (q n j)) →ₗ[Λ] (B (p n j + r n j) ⊗[Λ] F (q n j - r n j + 1)))
    (hFil0 : ∀ n : ℤ, Subsingleton (Fil n 0))
    (ι : ∀ n j, Fil n j →ₗ[Λ] Fil n (j + 1))
    (π : ∀ n j, Fil n (j + 1) →ₗ[Λ] SerrePageCohomology (d_in n j) (d_out n j))
    (hι : ∀ n j, j < stepCount n → Function.Injective (ι n j))
    (hexact : ∀ n j, j < stepCount n → Function.Exact (ι n j) (π n j))
    (hπ : ∀ n j, j < stepCount n → Function.Surjective (π n j))
    (abutmentEquiv : ∀ n : ℤ, Fil n (stepCount n) ≃ₗ[Λ] H n) :
    IsEvenGradedFree Λ H := by
  have hStage : ∀ (n : ℤ) (j : ℕ), j ≤ stepCount n →
      Module.Free Λ (Fil n j) ∧ (Odd n → Subsingleton (Fil n j)) := by
    intro n j
    induction j with
    | zero =>
      intro _
      have : Subsingleton (Fil n 0) := hFil0 n
      exact ⟨inferInstance, fun _ ↦ inferInstance⟩
    | succ j ih =>
      intro hj
      have hj_lt : j < stepCount n := hj
      rcases ih (Nat.le_of_lt hj_lt) with ⟨hFree_j, hSub_j⟩
      let ePage := serreE2NextPageEquiv hB hF (p n j) (q n j) (r n j) (d_in n j) (d_out n j)
      have : Module.Free Λ (B (p n j) ⊗[Λ] F (q n j)) := hB.tensorBidegree_free hF (p n j) (q n j)
      have : Module.Free Λ (SerrePageCohomology (d_in n j) (d_out n j)) :=
        Module.Free.of_equiv ePage.symm
      refine ⟨module_free_of_shortExact (ι n j) (π n j)
          (hι n j hj_lt) (hexact n j hj_lt) (hπ n j hj_lt),
        fun hn ↦ ?_⟩
      have hodd_pq : Odd (p n j + q n j) := by rw [hpq n j hj_lt]; exact hn
      have : Subsingleton (B (p n j) ⊗[Λ] F (q n j)) :=
        hB.tensorBidegree_subsingleton_of_odd hF hodd_pq
      have : Subsingleton (SerrePageCohomology (d_in n j) (d_out n j)) := ePage.toEquiv.subsingleton
      have : Subsingleton (Fil n j) := hSub_j hn
      refine Subsingleton.intro fun x y ↦ ?_
      have hπ0 : π n j (x - y) = 0 := Subsingleton.elim _ _
      rcases (hexact n j hj_lt (x - y)).mp hπ0 with ⟨a, ha⟩
      rw [Subsingleton.elim a 0, map_zero] at ha
      exact sub_eq_zero.mp ha.symm
  refine ⟨fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have : Module.Free Λ (Fil n (stepCount n)) := (hStage n (stepCount n) le_rfl).1
    exact Module.Free.of_equiv (abutmentEquiv n)
  · have : Subsingleton (Fil n (stepCount n)) := (hStage n (stepCount n) le_rfl).2 hn
    exact (abutmentEquiv n).symm.toEquiv.subsingleton

/-- Iterated fibration abutment induction: for a tower of graded `Λ`-module families `H k` with
even-graded free base `H 0`, even-graded free fibers `F k`, and a step propagation rule from `H k`
and `F k` to `H (k + 1)`, every stage `H m` satisfies `IsEvenGradedFree`. -/
lemma isEvenGradedFree_iteratedSerreAbutment {Λ : Type*} [CommRing Λ]
    (H F : ℕ → ℤ → Type*) [∀ k n, AddCommGroup (H k n)] [∀ k n, Module Λ (H k n)]
    [∀ k n, AddCommGroup (F k n)] [∀ k n, Module Λ (F k n)]
    (h0 : IsEvenGradedFree Λ (H 0)) (hF : ∀ k : ℕ, IsEvenGradedFree Λ (F k))
    (hStep : ∀ k : ℕ, IsEvenGradedFree Λ (H k) → IsEvenGradedFree Λ (F k) →
      IsEvenGradedFree Λ (H (k + 1))) (m : ℕ) :
    IsEvenGradedFree Λ (H m) := by
  induction m with
  | zero => exact h0
  | succ k ih => exact hStep k ih (hF k)

/-- Concrete `ℤ`-graded `Λ`-module family equal to `{i : ℕ // i < 1} → Λ` in even degrees and
`{i : ℕ // i < 0} → Λ` in odd degrees. -/
abbrev standardEvenCohomology (Λ : Type*) (n : ℤ) : Type _ :=
  ({i : ℕ // i < if Even n then 1 else 0} → Λ)

/-- The family `standardEvenCohomology Λ` satisfies `IsEvenGradedFree` over every commutative ring
`Λ`. -/
lemma isEvenGradedFree_standardEvenCohomology (Λ : Type*) [CommRing Λ] :
    IsEvenGradedFree Λ (standardEvenCohomology Λ) := by
  refine ⟨fun n ↦ inferInstance, fun n hn ↦ ?_⟩
  unfold standardEvenCohomology
  split_ifs with hev
  · exact (Int.not_odd_iff_even.mpr hev hn).elim
  · exact ⟨fun _ _ ↦ funext fun ⟨_, hi⟩ ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Positive non-vacuity witness: the degree-`0` module `standardEvenCohomology ℤ 0` is
nontrivial. -/
lemma nontrivial_standardEvenCohomology_zero :
    Nontrivial (standardEvenCohomology ℤ 0) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 : (0 : ℤ) = 1 := congr_fun h ⟨0, by simp⟩
  omega

/-- Negative non-tautology witness: the constant graded family `n ↦ ℤ` does not satisfy
`IsEvenGradedFree` over `ℤ` because its degree-`1` component is nontrivial. -/
lemma not_isEvenGradedFree_const_int :
    ¬ IsEvenGradedFree ℤ (fun _ : ℤ ↦ ℤ) := by
  intro h
  have hodd : Odd (1 : ℤ) := ⟨0, by omega⟩
  have hsub : Subsingleton ℤ := h.subsingleton_of_odd hodd
  exact @false_of_nontrivial_of_subsingleton ℤ _ hsub

end SplitExactFree

end CategoryTheory
