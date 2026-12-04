module

public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Analysis.VonNeumannAlgebra.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

/-!
# Ternary Rings of Operators, Eleftherakis's Theorem, and TRO/$\Delta$-Equivalence

Concrete theory of ternary rings of operators (TROs) between complex Hilbert spaces, their left
and right linking C⋆-algebras and finite-dimensional von Neumann algebras, Eleftherakis's
commutant characterization theorem in finite dimensions, TRO-equivalence and $\Delta$-equivalence
of concrete operator subsystems, and stability under finite-dimensional Hilbert tensor products.

## Main declarations

- `OperatorSpace.adjointSubmodule`, `OperatorSpace.compSpan`, `OperatorSpace.closedCompSpan`,
  `OperatorSpace.rangeSpan`: adjoint subspaces, composition spans, and closed range spans.
- `OperatorSpace.IsTRO`, `OperatorSpace.IsNonDegenerate`, `OperatorSpace.ActsNonDegenerately`,
  `OperatorSpace.IsNonDegenerate.actsNonDegenerately`,
  `OperatorSpace.IsTRO.isNonDegenerate_iff_actsNonDegenerately`: TROs and non-degeneracy.
- `OperatorSpace.IsTRO.leftStarSubalgebra`, `OperatorSpace.IsTRO.rightStarSubalgebra`,
  `OperatorSpace.IsTRO.leftVonNeumannAlgebra`, `OperatorSpace.IsTRO.rightVonNeumannAlgebra`:
  left and right linking C⋆-subalgebras and finite-dimensional concrete von Neumann algebras.
- `OperatorSpace.IsTRO.exists_frame_right`, `OperatorSpace.IsTRO.exists_frame_left`,
  `OperatorSpace.IsTRO.exists_commutant_starAlgEquiv`: finite Parseval frames and Eleftherakis's
  commutant `⋆`-isomorphism characterization theorem.
- `OperatorSpace.tensorCLM`, `OperatorSpace.tensorSubmodule`, `OperatorSubsystem.tensorProduct`:
  tensor products of bounded operators, operator subspaces, and operator subsystems.
- `OperatorSubsystem.TROEquivBy`, `OperatorSubsystem.TROEquiv`, `OperatorSubsystem.DeltaEquiv`,
  `OperatorSubsystem.TROEquiv.trans`, `OperatorSubsystem.TROEquivBy.cstarClosure`,
  `OperatorSubsystem.TROEquiv.tensorProduct`: TRO/$\Delta$-equivalence and stability properties.
- `OperatorSubsystem.troEquiv_top_finTwo_finThree`, `OperatorSpace.not_isNonDegenerate_bot`:
  unequal-dimension non-degenerate witness and zero-TRO sharpness witness.

## References

- G. K. Eleftherakis, *TRO equivalent algebras*, Houston J. Math. 38 (2012), 153–175.
- G. K. Eleftherakis, E. T. A. Kakariadis, and I. G. Todorov, *Morita equivalence for operator
  systems*, J. Operator Theory 77 (2017), 341–363.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace TensorProduct
open ContinuousLinearMap (comp_assoc adjoint_comp adjoint_adjoint adjoint_one
  add_comp comp_add smul_comp comp_smul)

universe u v w z

/-! ### Section 1: Concrete Operator Space Operations -/

namespace OperatorSpace

private lemma finDimCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] : FiniteDimensional ℂ (E →L[ℂ] F) :=
  FiniteDimensional.of_injective
    (ContinuousLinearMap.coeLM ℂ : (E →L[ℂ] F) →ₗ[ℂ] (E →ₗ[ℂ] F))
    ContinuousLinearMap.coe_injective

private lemma one_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) : (1 : F →L[ℂ] F) ∘L f = f := rfl
private lemma comp_one_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] F) : f ∘L (1 : E →L[ℂ] E) = f := rfl
private lemma comp_finset_sum {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (s : Finset ι) (f : F →L[ℂ] G) (g : ι → E →L[ℂ] F) :
    f ∘L (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘L g i := by ext x; simp [map_sum]
private lemma finset_sum_comp {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (s : Finset ι) (f : ι → F →L[ℂ] G) (g : E →L[ℂ] F) :
    (∑ i ∈ s, f i) ∘L g = ∑ i ∈ s, f i ∘L g := by ext x; simp

section CompOperations

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℂ K]
variable {L : Type w} [NormedAddCommGroup L] [NormedSpace ℂ L]

/-- The algebraic linear span of compositions `y ∘L x` with `y ∈ Y` and `x ∈ X`. -/
def compSpan (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    Submodule ℂ (H →L[ℂ] L) :=
  Submodule.span ℂ {z : H →L[ℂ] L | ∃ y ∈ Y, ∃ x ∈ X, z = y ∘L x}
theorem compSpan_def (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    compSpan Y X = Submodule.span ℂ {z : H →L[ℂ] L | ∃ y ∈ Y, ∃ x ∈ X, z = y ∘L x} := rfl

/-- The operator-norm topological closure of `compSpan Y X`. -/
def closedCompSpan (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    Submodule ℂ (H →L[ℂ] L) := (compSpan Y X).topologicalClosure
theorem closedCompSpan_def (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    closedCompSpan Y X = (compSpan Y X).topologicalClosure := rfl

theorem comp_mem_compSpan {Y : Submodule ℂ (K →L[ℂ] L)} {X : Submodule ℂ (H →L[ℂ] K)}
    {y : K →L[ℂ] L} {x : H →L[ℂ] K} (hy : y ∈ Y) (hx : x ∈ X) : y ∘L x ∈ compSpan Y X :=
  Submodule.subset_span ⟨y, hy, x, hx, rfl⟩
theorem compSpan_le_closedCompSpan (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    compSpan Y X ≤ closedCompSpan Y X := Submodule.le_topologicalClosure _
theorem comp_mem_closedCompSpan {Y : Submodule ℂ (K →L[ℂ] L)} {X : Submodule ℂ (H →L[ℂ] K)}
    {y : K →L[ℂ] L} {x : H →L[ℂ] K} (hy : y ∈ Y) (hx : x ∈ X) : y ∘L x ∈ closedCompSpan Y X :=
  compSpan_le_closedCompSpan Y X (comp_mem_compSpan hy hx)
theorem isClosed_closedCompSpan (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    IsClosed (closedCompSpan Y X : Set (H →L[ℂ] L)) := Submodule.isClosed_topologicalClosure _

/-- Universal property of `compSpan`: `compSpan Y X ≤ Z` iff all products `y ∘L x` lie in `Z`. -/
theorem compSpan_le_iff {Y : Submodule ℂ (K →L[ℂ] L)} {X : Submodule ℂ (H →L[ℂ] K)}
    {Z : Submodule ℂ (H →L[ℂ] L)} : compSpan Y X ≤ Z ↔ ∀ y ∈ Y, ∀ x ∈ X, y ∘L x ∈ Z := by
  rw [compSpan_def, Submodule.span_le]
  exact ⟨fun h y hy x hx ↦ h ⟨y, hy, x, hx, rfl⟩, fun h _ ⟨y, hy, x, hx, hz⟩ ↦ hz ▸ h y hy x hx⟩

/-- Universal property of `closedCompSpan` into a closed submodule `Z`. -/
theorem closedCompSpan_le_iff {Y : Submodule ℂ (K →L[ℂ] L)} {X : Submodule ℂ (H →L[ℂ] K)}
    {Z : Submodule ℂ (H →L[ℂ] L)} (hZ : IsClosed (Z : Set (H →L[ℂ] L))) :
    closedCompSpan Y X ≤ Z ↔ ∀ y ∈ Y, ∀ x ∈ X, y ∘L x ∈ Z := by
  rw [closedCompSpan_def, ← compSpan_le_iff]
  exact ⟨fun h ↦ (Submodule.le_topologicalClosure _).trans h,
    fun h ↦ Submodule.topologicalClosure_minimal _ h hZ⟩

/-- In finite dimensions, `closedCompSpan` coincides with the algebraic `compSpan`. -/
theorem closedCompSpan_eq_compSpan_of_finiteDimensional
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ L]
    (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    closedCompSpan Y X = compSpan Y X := by
  have _ := finDimCLM H L
  exact (compSpan Y X).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq

theorem compSpan_mono {Y₁ Y₂ : Submodule ℂ (K →L[ℂ] L)} {X₁ X₂ : Submodule ℂ (H →L[ℂ] K)}
    (hY : Y₁ ≤ Y₂) (hX : X₁ ≤ X₂) : compSpan Y₁ X₁ ≤ compSpan Y₂ X₂ :=
  compSpan_le_iff.mpr fun _ hy _ hx ↦ comp_mem_compSpan (hY hy) (hX hx)
theorem closedCompSpan_mono {Y₁ Y₂ : Submodule ℂ (K →L[ℂ] L)} {X₁ X₂ : Submodule ℂ (H →L[ℂ] K)}
    (hY : Y₁ ≤ Y₂) (hX : X₁ ≤ X₂) : closedCompSpan Y₁ X₁ ≤ closedCompSpan Y₂ X₂ :=
  Submodule.topologicalClosure_mono (compSpan_mono hY hX)

/-- Taking the topological closure of the right factor does not change `closedCompSpan`. -/
theorem closedCompSpan_topologicalClosure_right (Y : Submodule ℂ (K →L[ℂ] L))
    (X : Submodule ℂ (H →L[ℂ] K)) :
    closedCompSpan Y X.topologicalClosure = closedCompSpan Y X :=
  le_antisymm ((closedCompSpan_le_iff (isClosed_closedCompSpan Y X)).mpr fun y hy _ hx ↦
    closure_minimal (fun _ hx' ↦ comp_mem_closedCompSpan hy hx')
      ((isClosed_closedCompSpan Y X).preimage (ContinuousLinearMap.compL ℂ H K L y).continuous) hx)
    (closedCompSpan_mono le_rfl (Submodule.le_topologicalClosure X))

/-- Taking the topological closure of the left factor does not change `closedCompSpan`. -/
theorem closedCompSpan_topologicalClosure_left (Y : Submodule ℂ (K →L[ℂ] L))
    (X : Submodule ℂ (H →L[ℂ] K)) :
    closedCompSpan Y.topologicalClosure X = closedCompSpan Y X :=
  le_antisymm ((closedCompSpan_le_iff (isClosed_closedCompSpan Y X)).mpr fun _ hy x hx ↦
    closure_minimal (fun _ hy' ↦ comp_mem_closedCompSpan hy' hx)
      ((isClosed_closedCompSpan Y X).preimage
        ((ContinuousLinearMap.compL ℂ H K L).flip x).continuous) hy)
    (closedCompSpan_mono (Submodule.le_topologicalClosure Y) le_rfl)

/-- Associativity of the algebraic composition span `compSpan`. -/
theorem compSpan_assoc {M : Type z} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (Z : Submodule ℂ (L →L[ℂ] M)) (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    compSpan Z (compSpan Y X) = compSpan (compSpan Z Y) X := by
  refine le_antisymm (compSpan_le_iff.mpr fun z hz w hw ↦ ?_)
    (compSpan_le_iff.mpr fun w hw x hx ↦ ?_)
  · refine Submodule.span_induction (p := fun w _ ↦ z ∘L w ∈ compSpan (compSpan Z Y) X) ?_
      (by simp [zero_mem]) (fun _ _ _ _ ha hb ↦ by rw [comp_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [comp_smul]; exact Submodule.smul_mem _ c ha) hw
    rintro _ ⟨y, hy, x, hx, rfl⟩; rw [← comp_assoc]
    exact comp_mem_compSpan (comp_mem_compSpan hz hy) hx
  · refine Submodule.span_induction (p := fun w _ ↦ w ∘L x ∈ compSpan Z (compSpan Y X)) ?_
      (by simp [zero_mem]) (fun _ _ _ _ ha hb ↦ by rw [add_comp]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [smul_comp]; exact Submodule.smul_mem _ c ha) hw
    rintro _ ⟨z, hz, y, hy, rfl⟩; rw [comp_assoc]
    exact comp_mem_compSpan hz (comp_mem_compSpan hy hx)

/-- Associativity of the closed composition span `closedCompSpan`. -/
theorem closedCompSpan_assoc {M : Type z} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (Z : Submodule ℂ (L →L[ℂ] M)) (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    closedCompSpan Z (closedCompSpan Y X) = closedCompSpan (closedCompSpan Z Y) X := by
  rw [closedCompSpan_def Y X, closedCompSpan_topologicalClosure_right, closedCompSpan_def Z Y,
    closedCompSpan_topologicalClosure_left, closedCompSpan_def, closedCompSpan_def, compSpan_assoc]

/-- The closed linear span of the ranges `{x ξ | x ∈ X, ξ ∈ H}` inside `K`. -/
def rangeSpan (X : Submodule ℂ (H →L[ℂ] K)) : Submodule ℂ K :=
  (Submodule.span ℂ {η : K | ∃ x ∈ X, ∃ ξ : H, η = x ξ}).topologicalClosure
theorem rangeSpan_def (X : Submodule ℂ (H →L[ℂ] K)) :
    rangeSpan X = (Submodule.span ℂ {η : K | ∃ x ∈ X, ∃ ξ : H, η = x ξ}).topologicalClosure := rfl
theorem isClosed_rangeSpan (X : Submodule ℂ (H →L[ℂ] K)) :
    IsClosed (rangeSpan X : Set K) := Submodule.isClosed_topologicalClosure _
theorem apply_mem_rangeSpan {X : Submodule ℂ (H →L[ℂ] K)} {x : H →L[ℂ] K}
    (hx : x ∈ X) (ξ : H) : x ξ ∈ rangeSpan X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, ξ, rfl⟩)
theorem rangeSpan_le_iff {X : Submodule ℂ (H →L[ℂ] K)} {U : Submodule ℂ K}
    (hU : IsClosed (U : Set K)) : rangeSpan X ≤ U ↔ ∀ x ∈ X, ∀ ξ : H, x ξ ∈ U :=
  ⟨fun h _ hx ξ ↦ h (apply_mem_rangeSpan hx ξ), fun h ↦
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr fun _ ⟨_, hx, ξ, hη⟩ ↦ hη ▸ h _ hx ξ) hU⟩

end CompOperations

section AdjointOperations

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The adjoint submodule `X* = {y : K →L[ℂ] H | y† ∈ X}` of a subspace `X ≤ H →L[ℂ] K`. -/
def adjointSubmodule (X : Submodule ℂ (H →L[ℂ] K)) : Submodule ℂ (K →L[ℂ] H) where
  carrier := {y : K →L[ℂ] H | y.adjoint ∈ X}
  add_mem' {a b} ha hb := by change (a + b).adjoint ∈ X; rw [map_add]; exact X.add_mem ha hb
  zero_mem' := by change (0 : K →L[ℂ] H).adjoint ∈ X; rw [map_zero]; exact X.zero_mem
  smul_mem' c {a} ha := by change (c • a).adjoint ∈ X; rw [map_smulₛₗ]; exact X.smul_mem _ ha
theorem adjointSubmodule_def (X : Submodule ℂ (H →L[ℂ] K)) :
    (adjointSubmodule X : Set (K →L[ℂ] H)) = {y : K →L[ℂ] H | y.adjoint ∈ X} := rfl
@[simp, grind =] theorem mem_adjointSubmodule {X : Submodule ℂ (H →L[ℂ] K)} {y : K →L[ℂ] H} :
    y ∈ adjointSubmodule X ↔ y.adjoint ∈ X := Iff.rfl
theorem adjoint_mem_adjointSubmodule {X : Submodule ℂ (H →L[ℂ] K)} {x : H →L[ℂ] K} (hx : x ∈ X) :
    x.adjoint ∈ adjointSubmodule X := by simpa only [mem_adjointSubmodule, adjoint_adjoint] using hx
@[simp, grind =] theorem adjointSubmodule_adjointSubmodule (X : Submodule ℂ (H →L[ℂ] K)) :
    adjointSubmodule (adjointSubmodule X) = X := by
  ext _; simp only [mem_adjointSubmodule, adjoint_adjoint]
theorem isClosed_adjointSubmodule {X : Submodule ℂ (H →L[ℂ] K)}
    (hX : IsClosed (X : Set (H →L[ℂ] K))) : IsClosed (adjointSubmodule X : Set (K →L[ℂ] H)) :=
  hX.preimage ContinuousLinearMap.adjoint.continuous
theorem adjointSubmodule_mono {X Y : Submodule ℂ (H →L[ℂ] K)} (h : X ≤ Y) :
    adjointSubmodule X ≤ adjointSubmodule Y := fun _ hy ↦ h hy
theorem adjointSubmodule_topologicalClosure (X : Submodule ℂ (H →L[ℂ] K)) :
    adjointSubmodule X.topologicalClosure = (adjointSubmodule X).topologicalClosure :=
  SetLike.coe_injective <|
    ContinuousLinearMap.adjoint.toHomeomorph.preimage_closure (X : Set (H →L[ℂ] K))

/-- `adjointSubmodule` reverses the order of `compSpan`. -/
theorem adjointSubmodule_compSpan (Y : Submodule ℂ (K →L[ℂ] L)) (X : Submodule ℂ (H →L[ℂ] K)) :
    adjointSubmodule (compSpan Y X) = compSpan (adjointSubmodule X) (adjointSubmodule Y) := by
  refine le_antisymm (fun z hz ↦ ?_) (compSpan_le_iff.mpr fun x' hx' y' hy' ↦ by
    change (x' ∘L y').adjoint ∈ compSpan Y X; rw [adjoint_comp]; exact comp_mem_compSpan hy' hx')
  simpa only [adjoint_adjoint] using Submodule.span_induction
    (p := fun w _ ↦ w.adjoint ∈ compSpan (adjointSubmodule X) (adjointSubmodule Y))
    (by rintro _ ⟨y, hy, x, hx, rfl⟩; rw [adjoint_comp]
        exact comp_mem_compSpan (adjoint_mem_adjointSubmodule hx) (adjoint_mem_adjointSubmodule hy))
    (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun _ _ _ ha ↦ by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha)
    (mem_adjointSubmodule.mp hz)

/-- `adjointSubmodule` reverses the order of `closedCompSpan`. -/
theorem adjointSubmodule_closedCompSpan (Y : Submodule ℂ (K →L[ℂ] L))
    (X : Submodule ℂ (H →L[ℂ] K)) :
    adjointSubmodule (closedCompSpan Y X) =
      closedCompSpan (adjointSubmodule X) (adjointSubmodule Y) := by
  rw [closedCompSpan_def, adjointSubmodule_topologicalClosure, adjointSubmodule_compSpan,
    closedCompSpan_def]

/-- The closed range span of `X` equals `⊤` if and only if the common kernel of `X*` is trivial. -/
theorem rangeSpan_eq_top_iff_ker_adjoint_eq_bot (X : Submodule ℂ (H →L[ℂ] K)) :
    rangeSpan X = ⊤ ↔ ∀ η : K, (∀ x ∈ X, x.adjoint η = 0) → η = 0 := by
  have : CompleteSpace (rangeSpan X) := (isClosed_rangeSpan X).completeSpace_coe
  have horth : ∀ η : K, η ∈ (rangeSpan X)ᗮ ↔ ∀ x ∈ X, x.adjoint η = 0 := fun η ↦
    ⟨fun hη x hx ↦ ext_inner_left ℂ fun ξ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        exact (Submodule.mem_orthogonal (rangeSpan X) η).mp hη (x ξ) (apply_mem_rangeSpan hx ξ),
     fun hη ↦ (Submodule.mem_orthogonal (rangeSpan X) η).mpr fun _ hu ↦
        (Submodule.mem_orthogonal_singleton_iff_inner_left).mp <|
          ((rangeSpan_le_iff (Submodule.isClosed_orthogonal _)).mpr fun x hx ξ ↦ by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
              ← ContinuousLinearMap.adjoint_inner_right, hη x hx, inner_zero_right]) hu⟩
  refine ⟨fun htop η hη ↦ ?_, fun hker ↦ Submodule.orthogonal_eq_bot_iff.mp ?_⟩
  · have hmem : η ∈ (rangeSpan X)ᗮ := (horth η).mpr hη
    rwa [htop, Submodule.top_orthogonal_eq_bot] at hmem
  · ext η; simp only [Submodule.mem_bot, horth]
    exact ⟨hker η, fun h _ _ ↦ by rw [h, map_zero]⟩

end AdjointOperations

/-! ### Section 2: Ternary Rings of Operators and Non-Degeneracy -/

section TRO

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A concrete **ternary ring of operators (TRO)** between complex Hilbert spaces `H` and `K`: a
norm-closed subspace `M ≤ H →L[ℂ] K` closed under `(x, y, z) ↦ x ∘L y† ∘L z`. -/
def IsTRO (M : Submodule ℂ (H →L[ℂ] K)) : Prop :=
  IsClosed (M : Set (H →L[ℂ] K)) ∧ ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x ∘L y.adjoint ∘L z ∈ M
theorem isTRO_def (M : Submodule ℂ (H →L[ℂ] K)) :
    IsTRO M = (IsClosed (M : Set (H →L[ℂ] K)) ∧
      ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x ∘L y.adjoint ∘L z ∈ M) := rfl
theorem isTRO_iff {M : Submodule ℂ (H →L[ℂ] K)} :
    IsTRO M ↔ IsClosed (M : Set (H →L[ℂ] K)) ∧
      ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x ∘L y.adjoint ∘L z ∈ M := Iff.rfl

/-- The adjoint submodule of a TRO is again a TRO. -/
theorem IsTRO.adjointSubmodule {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    IsTRO (OperatorSpace.adjointSubmodule M) := by
  refine ⟨isClosed_adjointSubmodule hM.1, fun x hx y hy z hz ↦ ?_⟩
  change (x ∘L y.adjoint ∘L z).adjoint ∈ M
  rw [adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]
  simpa only [adjoint_adjoint] using hM.2 z.adjoint hz y.adjoint hy x.adjoint hx

/-- Right action of `[M* M]` preserves a TRO `M`. -/
theorem IsTRO.closedCompSpan_left_le {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    closedCompSpan M (closedCompSpan (OperatorSpace.adjointSubmodule M) M) ≤ M := by
  rw [closedCompSpan_def _ M, closedCompSpan_topologicalClosure_right]
  refine (closedCompSpan_le_iff hM.1).mpr fun x hx w hw ↦ Submodule.span_induction
    (p := fun w _ ↦ x ∘L w ∈ M) ?_ (by simp [zero_mem])
    (fun _ _ _ _ ha hb ↦ by rw [comp_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [comp_smul]; exact Submodule.smul_mem _ c ha) hw
  rintro _ ⟨y, hy, z, hz, rfl⟩; simpa only [adjoint_adjoint] using hM.2 x hx y.adjoint hy z hz

theorem IsTRO.compSpan_left_le {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    compSpan M (compSpan (OperatorSpace.adjointSubmodule M) M) ≤ M :=
  ((compSpan_le_closedCompSpan _ _).trans
    (closedCompSpan_mono le_rfl (compSpan_le_closedCompSpan _ _))).trans hM.closedCompSpan_left_le
theorem IsTRO.closedCompSpan_right_le {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    closedCompSpan (closedCompSpan M (OperatorSpace.adjointSubmodule M)) M ≤ M := by
  rw [← closedCompSpan_assoc]; exact hM.closedCompSpan_left_le
theorem IsTRO.closedCompSpan_left_mul_le {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    closedCompSpan (closedCompSpan (OperatorSpace.adjointSubmodule M) M)
      (closedCompSpan (OperatorSpace.adjointSubmodule M) M) ≤
      closedCompSpan (OperatorSpace.adjointSubmodule M) M := by
  rw [← closedCompSpan_assoc]; exact closedCompSpan_mono le_rfl hM.closedCompSpan_left_le
theorem IsTRO.closedCompSpan_right_mul_le {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) :
    closedCompSpan (closedCompSpan M (OperatorSpace.adjointSubmodule M))
      (closedCompSpan M (OperatorSpace.adjointSubmodule M)) ≤
      closedCompSpan M (OperatorSpace.adjointSubmodule M) := by
  simpa only [adjointSubmodule_adjointSubmodule] using
    hM.adjointSubmodule.closedCompSpan_left_mul_le

/-- A subspace `X ≤ H →L[ℂ] K` satisfies `IsNonDegenerate` (unital linking algebras) when
`1_H ∈ [X* X]` and `1_K ∈ [X X*]`. This implies `ActsNonDegenerately X` in general and is
equivalent to it for TROs on finite-dimensional Hilbert spaces. -/
def IsNonDegenerate (X : Submodule ℂ (H →L[ℂ] K)) : Prop :=
  (1 : H →L[ℂ] H) ∈ closedCompSpan (OperatorSpace.adjointSubmodule X) X ∧
    (1 : K →L[ℂ] K) ∈ closedCompSpan X (OperatorSpace.adjointSubmodule X)
theorem isNonDegenerate_def (X : Submodule ℂ (H →L[ℂ] K)) :
    IsNonDegenerate X =
      ((1 : H →L[ℂ] H) ∈ closedCompSpan (OperatorSpace.adjointSubmodule X) X ∧
        (1 : K →L[ℂ] K) ∈ closedCompSpan X (OperatorSpace.adjointSubmodule X)) := rfl
@[simp, grind =] theorem isNonDegenerate_iff {X : Submodule ℂ (H →L[ℂ] K)} :
    IsNonDegenerate X ↔
      (1 : H →L[ℂ] H) ∈ closedCompSpan (OperatorSpace.adjointSubmodule X) X ∧
        (1 : K →L[ℂ] K) ∈ closedCompSpan X (OperatorSpace.adjointSubmodule X) := Iff.rfl
theorem IsNonDegenerate.adjointSubmodule {X : Submodule ℂ (H →L[ℂ] K)} (hX : IsNonDegenerate X) :
    IsNonDegenerate (OperatorSpace.adjointSubmodule X) :=
  ⟨by simpa only [adjointSubmodule_adjointSubmodule] using hX.2,
   by simpa only [adjointSubmodule_adjointSubmodule] using hX.1⟩

/-- A subspace `X ≤ H →L[ℂ] K` **acts non-degenerately** when `[X H] = K` and `[X* K] = H`. -/
def ActsNonDegenerately (X : Submodule ℂ (H →L[ℂ] K)) : Prop :=
  rangeSpan X = ⊤ ∧ rangeSpan (OperatorSpace.adjointSubmodule X) = ⊤
theorem actsNonDegenerately_def (X : Submodule ℂ (H →L[ℂ] K)) :
    ActsNonDegenerately X =
      (rangeSpan X = ⊤ ∧ rangeSpan (OperatorSpace.adjointSubmodule X) = ⊤) := rfl
@[simp, grind =] theorem actsNonDegenerately_iff {X : Submodule ℂ (H →L[ℂ] K)} :
    ActsNonDegenerately X ↔
      rangeSpan X = ⊤ ∧ rangeSpan (OperatorSpace.adjointSubmodule X) = ⊤ := Iff.rfl
theorem ActsNonDegenerately.adjointSubmodule {X : Submodule ℂ (H →L[ℂ] K)}
    (hX : ActsNonDegenerately X) : ActsNonDegenerately (OperatorSpace.adjointSubmodule X) :=
  ⟨hX.2, by simpa only [adjointSubmodule_adjointSubmodule] using hX.1⟩

private lemma rangeSpan_eq_top_of_one_mem_closedCompSpan {X : Submodule ℂ (H →L[ℂ] K)}
    (h1 : (1 : K →L[ℂ] K) ∈ closedCompSpan X (OperatorSpace.adjointSubmodule X)) :
    rangeSpan X = ⊤ := by
  rw [rangeSpan_eq_top_iff_ker_adjoint_eq_bot]; intro η hη
  let Z : Submodule ℂ (K →L[ℂ] K) :=
    { carrier := {T | T.adjoint η = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b).adjoint η = 0; rw [map_add, add_apply, ha, hb, add_zero]
      zero_mem' := by change (0 : K →L[ℂ] K).adjoint η = 0; simp
      smul_mem' := fun c {a} ha ↦ by
        change (c • a).adjoint η = 0; rw [map_smulₛₗ, smul_apply, ha, smul_zero] }
  have hZ : IsClosed (Z : Set (K →L[ℂ] K)) := isClosed_singleton.preimage
    ((ContinuousLinearMap.apply ℂ K η).continuous.comp ContinuousLinearMap.adjoint.continuous)
  have hle : closedCompSpan X (OperatorSpace.adjointSubmodule X) ≤ Z :=
    (closedCompSpan_le_iff hZ).mpr fun x hx _ _ ↦ by
      change (x ∘L _).adjoint η = 0
      rw [adjoint_comp, ContinuousLinearMap.comp_apply, hη x hx, map_zero]
  simpa only [adjoint_one, one_apply_eq_self] using show (1 : K →L[ℂ] K).adjoint η = 0 from hle h1

/-- Every non-degenerate subspace `X ≤ H →L[ℂ] K` acts non-degenerately on `H` and `K`. -/
theorem IsNonDegenerate.actsNonDegenerately {X : Submodule ℂ (H →L[ℂ] K)}
    (hX : IsNonDegenerate X) : ActsNonDegenerately X :=
  ⟨rangeSpan_eq_top_of_one_mem_closedCompSpan hX.2,
    rangeSpan_eq_top_of_one_mem_closedCompSpan hX.adjointSubmodule.2⟩

/-- The linking C⋆-subalgebra `[M* M] ≤ H →L[ℂ] H` on the domain space `H` of a non-degenerate
TRO `M` (acting on `M` on the right by precomposition; named `left` after the source space `H`
of `H →L[ℂ] K`). -/
def IsTRO.leftStarSubalgebra {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := closedCompSpan (OperatorSpace.adjointSubmodule M) M
  mul_mem' {_ _} ha hb := hM.closedCompSpan_left_mul_le (comp_mem_closedCompSpan ha hb)
  one_mem' := hnd.1
  add_mem' {_ _} ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c hnd.1
  star_mem' {_} ha :=
    (by rw [adjointSubmodule_closedCompSpan, adjointSubmodule_adjointSubmodule] :
      OperatorSpace.adjointSubmodule (closedCompSpan (OperatorSpace.adjointSubmodule M) M) =
        closedCompSpan (OperatorSpace.adjointSubmodule M) M) ▸
      adjoint_mem_adjointSubmodule ha
theorem IsTRO.leftStarSubalgebra_def {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) :
    (hM.leftStarSubalgebra hnd : Set (H →L[ℂ] H)) =
      closedCompSpan (OperatorSpace.adjointSubmodule M) M := rfl
@[simp, grind =] theorem IsTRO.mem_leftStarSubalgebra {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) {a : H →L[ℂ] H} :
    a ∈ hM.leftStarSubalgebra hnd ↔
      a ∈ closedCompSpan (OperatorSpace.adjointSubmodule M) M := Iff.rfl
theorem IsTRO.comp_leftStarSubalgebra_mem {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) {m : H →L[ℂ] K} {a : H →L[ℂ] H}
    (hm : m ∈ M) (ha : a ∈ hM.leftStarSubalgebra hnd) : m ∘L a ∈ M :=
  hM.closedCompSpan_left_le (comp_mem_closedCompSpan hm ha)

/-- The linking C⋆-subalgebra `[M M*] ≤ K →L[ℂ] K` on the codomain space `K` of a non-degenerate
TRO `M` (acting on `M` on the left by postcomposition; named `right` after the target space `K`
of `H →L[ℂ] K`). -/
def IsTRO.rightStarSubalgebra {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) : StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := closedCompSpan M (OperatorSpace.adjointSubmodule M)
  mul_mem' {_ _} ha hb := hM.closedCompSpan_right_mul_le (comp_mem_closedCompSpan ha hb)
  one_mem' := hnd.2
  add_mem' {_ _} ha hb := Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c hnd.2
  star_mem' {_} ha :=
    (by rw [adjointSubmodule_closedCompSpan, adjointSubmodule_adjointSubmodule] :
      OperatorSpace.adjointSubmodule (closedCompSpan M (OperatorSpace.adjointSubmodule M)) =
        closedCompSpan M (OperatorSpace.adjointSubmodule M)) ▸
      adjoint_mem_adjointSubmodule ha
theorem IsTRO.rightStarSubalgebra_def {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) :
    (hM.rightStarSubalgebra hnd : Set (K →L[ℂ] K)) =
      closedCompSpan M (OperatorSpace.adjointSubmodule M) := rfl
@[simp, grind =] theorem IsTRO.mem_rightStarSubalgebra {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) {b : K →L[ℂ] K} :
    b ∈ hM.rightStarSubalgebra hnd ↔
      b ∈ closedCompSpan M (OperatorSpace.adjointSubmodule M) := Iff.rfl
theorem IsTRO.rightStarSubalgebra_comp_mem {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) {b : K →L[ℂ] K} {m : H →L[ℂ] K}
    (hb : b ∈ hM.rightStarSubalgebra hnd) (hm : m ∈ M) : b ∘L m ∈ M :=
  hM.closedCompSpan_right_le (comp_mem_closedCompSpan hb hm)

/-- The linking von Neumann algebra `[M* M]` on finite-dimensional `H` (acting on `M` on the
right) of a non-degenerate TRO `M ≤ H →L[ℂ] K`. -/
def IsTRO.leftVonNeumannAlgebra [FiniteDimensional ℂ H] {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) : VonNeumannAlgebra H :=
  have _ : FiniteDimensional ℂ (H →L[ℂ] H) := FiniteDimensional.of_injective
    (ContinuousLinearMap.coeLM ℂ : (H →L[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) ContinuousLinearMap.coe_injective
  have _ : FiniteDimensional ℂ (hM.leftStarSubalgebra hnd) := FiniteDimensional.of_injective
    (hM.leftStarSubalgebra hnd).toSubalgebra.toSubmodule.subtype Subtype.val_injective
  (hM.leftStarSubalgebra hnd).toVonNeumannAlgebraOfFiniteDimensional
theorem IsTRO.leftVonNeumannAlgebra_def [FiniteDimensional ℂ H] {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) :
    (hM.leftVonNeumannAlgebra hnd).toStarSubalgebra = hM.leftStarSubalgebra hnd := rfl
@[simp, grind =] theorem IsTRO.mem_leftVonNeumannAlgebra [FiniteDimensional ℂ H]
    {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) (hnd : IsNonDegenerate M) {a : H →L[ℂ] H} :
    a ∈ hM.leftVonNeumannAlgebra hnd ↔
      a ∈ closedCompSpan (OperatorSpace.adjointSubmodule M) M := Iff.rfl

/-- The linking von Neumann algebra `[M M*]` on finite-dimensional `K` (acting on `M` on the
left) of a non-degenerate TRO `M ≤ H →L[ℂ] K`. -/
def IsTRO.rightVonNeumannAlgebra [FiniteDimensional ℂ K] {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) : VonNeumannAlgebra K :=
  have _ : FiniteDimensional ℂ (K →L[ℂ] K) := FiniteDimensional.of_injective
    (ContinuousLinearMap.coeLM ℂ : (K →L[ℂ] K) →ₗ[ℂ] (K →ₗ[ℂ] K)) ContinuousLinearMap.coe_injective
  have _ : FiniteDimensional ℂ (hM.rightStarSubalgebra hnd) := FiniteDimensional.of_injective
    (hM.rightStarSubalgebra hnd).toSubalgebra.toSubmodule.subtype Subtype.val_injective
  (hM.rightStarSubalgebra hnd).toVonNeumannAlgebraOfFiniteDimensional
theorem IsTRO.rightVonNeumannAlgebra_def [FiniteDimensional ℂ K] {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hnd : IsNonDegenerate M) :
    (hM.rightVonNeumannAlgebra hnd).toStarSubalgebra = hM.rightStarSubalgebra hnd := rfl
@[simp, grind =] theorem IsTRO.mem_rightVonNeumannAlgebra [FiniteDimensional ℂ K]
    {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M) (hnd : IsNonDegenerate M) {b : K →L[ℂ] K} :
    b ∈ hM.rightVonNeumannAlgebra hnd ↔
      b ∈ closedCompSpan M (OperatorSpace.adjointSubmodule M) := Iff.rfl

end TRO

section FiniteDimensionalTRO

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]

omit [CompleteSpace H] in
private lemma one_mem_of_injective_of_pow_succ_mem {S : Submodule ℂ (H →L[ℂ] H)}
    {P : H →L[ℂ] H} (hinj : Function.Injective P) (hpow : ∀ k : ℕ, P ^ (k + 1) ∈ S) :
    (1 : H →L[ℂ] H) ∈ S := by
  by_cases hH : Subsingleton H
  · exact (Subsingleton.elim (1 : H →L[ℂ] H) 0).symm ▸ S.zero_mem
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    have _ := finDimCLM H H
    let p : Polynomial ℂ := minpoly ℂ P
    have hp0 : Polynomial.aeval P p = 0 := minpoly.aeval ℂ P
    have hcoeff0 : p.coeff 0 ≠ 0 := fun h0 ↦ by
      have hdiv : p = Polynomial.X * p.divX := by
        simpa [h0] using (Polynomial.X_mul_divX_add p).symm
      have hdiv_ne : p.divX ≠ 0 := fun h ↦
        minpoly.ne_zero (Algebra.IsIntegral.isIntegral P) (by simpa [h] using hdiv)
      have haev_mul : P * Polynomial.aeval P p.divX = 0 := by
        simpa only [hp0, map_mul, Polynomial.aeval_X] using
          (congrArg (Polynomial.aeval P) hdiv).symm
      have haev_div : Polynomial.aeval P p.divX = 0 := ContinuousLinearMap.ext fun ξ ↦
        hinj (by simpa [ContinuousLinearMap.mul_def] using congr($haev_mul ξ))
      have hdeg_lt : p.divX.degree < p.degree := Polynomial.degree_lt_degree <| by
        conv_rhs => rw [hdiv, Polynomial.natDegree_X_mul hdiv_ne]
        exact Nat.lt_succ_self _
      have hlc : (p.divX.leadingCoeff)⁻¹ ≠ 0 :=
        inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hdiv_ne)
      have hmin := minpoly.min ℂ P
        (Polynomial.monic_of_natDegree_le_of_coeff_eq_one p.divX.natDegree
          (by rw [Polynomial.natDegree_C_mul hlc])
          (by simp [Polynomial.leadingCoeff_ne_zero.mpr hdiv_ne]))
        (by rw [map_mul, haev_div, mul_zero])
      rw [Polynomial.degree_C_mul hlc] at hmin; exact not_lt_of_ge hmin hdeg_lt
    have haev := congrArg (Polynomial.aeval P) (Polynomial.X_mul_divX_add p)
    simp only [hp0, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haev
    have hPdiv : P * Polynomial.aeval P p.divX ∈ S := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      exact S.sum_mem fun k _ ↦ by rw [mul_smul_comm, ← pow_succ']; exact S.smul_mem _ (hpow k)
    have h1 : (1 : H →L[ℂ] H) = (-(p.coeff 0)⁻¹) • (P * Polynomial.aeval P p.divX) := by
      rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right haev, smul_smul,
        inv_mul_cancel₀ hcoeff0, one_smul]
    rw [h1]; exact S.smul_mem _ hPdiv

private lemma finBasis_sum_comp_adjoint_inner {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : Submodule ℂ (E →L[ℂ] F)} (b : Module.Basis ι ℂ M) (y : F) :
    ⟪(∑ i, (b i : E →L[ℂ] F) ∘L (b i : E →L[ℂ] F).adjoint) y, y⟫_ℂ =
      ∑ i, ((‖(b i : E →L[ℂ] F).adjoint y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]; norm_cast

private lemma finBasis_sum_comp_adjoint_injective {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : Submodule ℂ (E →L[ℂ] F)} (b : Module.Basis ι ℂ M) (hr : rangeSpan M = ⊤) :
    Function.Injective
      ((∑ i, (b i : E →L[ℂ] F) ∘L (b i : E →L[ℂ] F).adjoint : F →L[ℂ] F)) :=
  (injective_iff_map_eq_zero _).mpr fun η hη ↦ by
    have hsum_zero : ∑ i, ‖(b i : E →L[ℂ] F).adjoint η‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re
        ((finBasis_sum_comp_adjoint_inner b η).symm.trans (by rw [hη, inner_zero_left]))
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre
    have hb0 : ∀ i, (b i : E →L[ℂ] F).adjoint η = 0 := fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)))
    refine (rangeSpan_eq_top_iff_ker_adjoint_eq_bot M).mp hr η fun m hm ↦ ?_
    have hcoe : m = ∑ i, b.repr ⟨m, hm⟩ i • (b i : E →L[ℂ] F) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        (congrArg (Subtype.val : M → E →L[ℂ] F) (b.sum_repr ⟨m, hm⟩)).symm
    rw [hcoe, map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smulₛₗ, smul_apply, hb0 i, smul_zero]

private lemma one_mem_closedCompSpan_of_rangeSpan {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) (hr : rangeSpan M = ⊤) :
    (1 : K →L[ℂ] K) ∈ closedCompSpan M (OperatorSpace.adjointSubmodule M) := by
  have _ := finDimCLM H K
  let b := Module.finBasis ℂ M
  let P : K →L[ℂ] K := ∑ i, (b i : H →L[ℂ] K) ∘L (b i : H →L[ℂ] K).adjoint
  have hP_mem : P ∈ closedCompSpan M (OperatorSpace.adjointSubmodule M) := Submodule.sum_mem _
    fun i _ ↦ comp_mem_closedCompSpan (b i).2 (adjoint_mem_adjointSubmodule (b i).2)
  have hpow : ∀ k : ℕ, P ^ (k + 1) ∈ closedCompSpan M (OperatorSpace.adjointSubmodule M) := by
    intro k; induction k with
    | zero => simpa only [zero_add, pow_one] using hP_mem
    | succ k ih =>
        rw [pow_succ]; exact hM.closedCompSpan_right_mul_le (comp_mem_closedCompSpan ih hP_mem)
  exact one_mem_of_injective_of_pow_succ_mem (finBasis_sum_comp_adjoint_injective b hr) hpow

/-- On finite-dimensional Hilbert spaces, a TRO is non-degenerate if and only if it acts
non-degenerately. -/
theorem IsTRO.isNonDegenerate_iff_actsNonDegenerately {M : Submodule ℂ (H →L[ℂ] K)}
    (hM : IsTRO M) : IsNonDegenerate M ↔ ActsNonDegenerately M :=
  ⟨fun h ↦ h.actsNonDegenerately, fun h ↦
    ⟨by simpa only [adjointSubmodule_adjointSubmodule] using
          one_mem_closedCompSpan_of_rangeSpan hM.adjointSubmodule h.2,
     one_mem_closedCompSpan_of_rangeSpan hM h.1⟩⟩

/-! ### Section 3: Finite Parseval Frames and Eleftherakis's Characterization Theorem -/

/-- Every non-degenerate finite-dimensional TRO `M ≤ H →L[ℂ] K` admits a finite right Parseval
frame `w : Fin r → H →L[ℂ] K` in `M` satisfying `∑ i, w i ∘L (w i)† = 1_K`. -/
theorem IsTRO.exists_frame_right {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) :
    ∃ (r : ℕ) (w : Fin r → H →L[ℂ] K), (∀ i, w i ∈ M) ∧ ∑ i, w i ∘L (w i).adjoint = 1 := by
  have _ := finDimCLM H K
  let b := Module.finBasis ℂ M
  let R : VonNeumannAlgebra K := hM.rightVonNeumannAlgebra hnd
  let B : K →L[ℂ] K := ∑ i, (b i : H →L[ℂ] K) ∘L (b i : H →L[ℂ] K).adjoint
  have hB_mem : B ∈ R := Submodule.sum_mem (closedCompSpan M (OperatorSpace.adjointSubmodule M))
    fun i _ ↦ comp_mem_closedCompSpan (b i).2 (adjoint_mem_adjointSubmodule (b i).2)
  have hB_adj : B.adjoint = B := by simp only [B, map_sum, adjoint_comp, adjoint_adjoint]
  have hB_pos : B.toLinearMap.IsPositive :=
    ⟨fun x y ↦ by
       change ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ
       rw [← ContinuousLinearMap.adjoint_inner_right, hB_adj],
     fun y ↦ by
       change 0 ≤ (⟪B y, y⟫_ℂ).re
       rw [finBasis_sum_comp_adjoint_inner b y, Complex.re_sum]
       exact Finset.sum_nonneg fun i _ ↦ by rw [Complex.ofReal_re]; exact sq_nonneg _⟩
  have hB_inj : Function.Injective B.toLinearMap :=
    finBasis_sum_comp_adjoint_injective b hnd.actsNonDegenerately.1
  obtain ⟨u, hu⟩ := hB_pos.sqrt_isUnit_iff.mpr
    ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hB_inj))
  let S : K →L[ℂ] K := hB_pos.sqrt.toContinuousLinearMap
  let T : K →L[ℂ] K := ((u⁻¹ : (K →ₗ[ℂ] K)ˣ) : K →ₗ[ℂ] K).toContinuousLinearMap
  have hTS : T ∘L S = 1 := ContinuousLinearMap.ext fun y ↦ by
    change ((u⁻¹ : (K →ₗ[ℂ] K)ˣ) : K →ₗ[ℂ] K) (hB_pos.sqrt y) = y
    rw [← hu]; exact LinearMap.congr_fun (Units.inv_mul u) y
  have hST : S ∘L T = 1 := ContinuousLinearMap.ext fun y ↦ by
    change hB_pos.sqrt (((u⁻¹ : (K →ₗ[ℂ] K)ˣ) : K →ₗ[ℂ] K) y) = y
    rw [← hu]; exact LinearMap.congr_fun (Units.mul_inv u) y
  have hSS : S ∘L S = B := ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun hB_pos.sqrt_sq y
  have hS_adj : S.adjoint = S :=
    (show (S : K →ₗ[ℂ] K).IsSymmetric from hB_pos.sqrt_isSymmetric).clm_adjoint_eq
  have hT_adj : T.adjoint = T := by
    have hST_adj : T.adjoint ∘L S = 1 := by
      simpa only [adjoint_comp, hS_adj, adjoint_one] using congrArg ContinuousLinearMap.adjoint hST
    calc T.adjoint = (T.adjoint ∘L S) ∘L T := by rw [comp_assoc, hST, comp_one_clm]
      _ = T := by rw [hST_adj, one_comp_clm]
  have hT_mem : T ∈ R := by
    rw [← R.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro c hc
    have hcS : c ∘L S = S ∘L c := ContinuousLinearMap.ext fun y ↦ LinearMap.congr_fun
      (hB_pos.commute_sqrt (LinearMap.ext fun z ↦
        DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hc B hB_mem).symm z)) y
    change c ∘L T = T ∘L c
    calc c ∘L T = T ∘L (S ∘L c) ∘L T := by rw [← comp_assoc, ← comp_assoc, hTS, one_comp_clm]
      _ = T ∘L c ∘L (S ∘L T) := by rw [← hcS, comp_assoc]
      _ = T ∘L c := by rw [hST, comp_one_clm]
  refine ⟨Module.finrank ℂ M, fun i ↦ T ∘L (b i : H →L[ℂ] K),
    fun i ↦ hM.rightStarSubalgebra_comp_mem hnd hT_mem (b i).2, ?_⟩
  calc ∑ i, (T ∘L (b i : H →L[ℂ] K)) ∘L (T ∘L (b i : H →L[ℂ] K)).adjoint
      = ∑ i, T ∘L ((b i : H →L[ℂ] K) ∘L (b i : H →L[ℂ] K).adjoint) ∘L T :=
          Finset.sum_congr rfl fun i _ ↦ by rw [adjoint_comp, hT_adj]; simp only [comp_assoc]
    _ = T ∘L (S ∘L S) ∘L T := by simp only [hSS, B, comp_finset_sum, finset_sum_comp, comp_assoc]
    _ = (T ∘L S) ∘L (S ∘L T) := by simp only [comp_assoc]
    _ = 1 := by rw [hTS, hST, one_comp_clm]

/-- Every non-degenerate finite-dimensional TRO `M ≤ H →L[ℂ] K` admits a finite left Parseval
frame `v : Fin s → H →L[ℂ] K` in `M` satisfying `∑ j, (v j)† ∘L v j = 1_H`. -/
theorem IsTRO.exists_frame_left {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) :
    ∃ (s : ℕ) (v : Fin s → H →L[ℂ] K), (∀ j, v j ∈ M) ∧ ∑ j, (v j).adjoint ∘L v j = 1 := by
  obtain ⟨s, u, huM, husum⟩ := hM.adjointSubmodule.exists_frame_right hnd.adjointSubmodule
  exact ⟨s, fun j ↦ (u j).adjoint, fun j ↦ huM j, by simpa only [adjoint_adjoint] using husum⟩

private lemma commuting_closedCompSpan {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Submodule ℂ (F →L[ℂ] E)} {X : Submodule ℂ (E →L[ℂ] F)} {c : E →L[ℂ] E}
    (h : ∀ y ∈ Y, ∀ x ∈ X, (y ∘L x) ∘L c = c ∘L (y ∘L x)) :
    ∀ a ∈ closedCompSpan Y X, a * c = c * a := by
  let Z : Submodule ℂ (E →L[ℂ] E) :=
    { carrier := {a | a * c = c * a}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) * c = c * (a + b); rw [add_mul, mul_add, ha, hb]
      zero_mem' := by change 0 * c = c * 0; simp
      smul_mem' := fun r {a} ha ↦ by
        change (r • a) * c = c * (r • a); rw [smul_mul_assoc, mul_smul_comm, ha] }
  exact (closedCompSpan_le_iff (Z := Z) (isClosed_eq
    ((ContinuousLinearMap.compL ℂ E E E).flip c).continuous
    (ContinuousLinearMap.compL ℂ E E E c).continuous)).mpr h

private lemma frame_intertwiner {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {M : Submodule ℂ (E →L[ℂ] F)} {r : ℕ} (w : Fin r → E →L[ℂ] F)
    (hwM : ∀ i, w i ∈ M) (hwsum : ∑ i, w i ∘L (w i).adjoint = 1)
    {c : E →L[ℂ] E} (hc : ∀ a ∈ closedCompSpan (adjointSubmodule M) M, a * c = c * a)
    (hcStar : ∀ a ∈ closedCompSpan (adjointSubmodule M) M, a * c.adjoint = c.adjoint * a) :
    let f : F →L[ℂ] F := ∑ i, w i ∘L c ∘L (w i).adjoint
    (∀ m ∈ M, f ∘L m = m ∘L c) ∧ (∀ m ∈ M, m.adjoint ∘L f = c ∘L m.adjoint) ∧
    (∀ b ∈ closedCompSpan M (adjointSubmodule M), b * f = f * b) := by
  intro f
  have hinter : ∀ {d : E →L[ℂ] E},
      (∀ a ∈ closedCompSpan (adjointSubmodule M) M, a * d = d * a) →
      ∀ m ∈ M, (∑ i, w i ∘L d ∘L (w i).adjoint) ∘L m = m ∘L d := fun {d} hd m hm ↦ by
    calc (∑ i, w i ∘L d ∘L (w i).adjoint) ∘L m
        = ∑ i, w i ∘L (d ∘L ((w i).adjoint ∘L m)) := by simp only [finset_sum_comp, comp_assoc]
      _ = ∑ i, w i ∘L (((w i).adjoint ∘L m) ∘L d) := Finset.sum_congr rfl fun i _ ↦
            congrArg (w i ∘L ·)
              (hd _ (comp_mem_closedCompSpan (adjoint_mem_adjointSubmodule (hwM i)) hm)).symm
      _ = (∑ i, w i ∘L (w i).adjoint) ∘L m ∘L d := by simp only [finset_sum_comp, comp_assoc]
      _ = m ∘L d := by rw [hwsum, one_comp_clm]
  have hf : ∀ m ∈ M, f ∘L m = m ∘L c := hinter hc
  have hf_adj : ∀ m ∈ M, m.adjoint ∘L f = c ∘L m.adjoint := fun m hm ↦ by
    simpa only [f, map_sum, adjoint_comp, adjoint_adjoint, comp_assoc] using
      congrArg ContinuousLinearMap.adjoint (hinter hcStar m hm)
  refine ⟨hf, hf_adj, commuting_closedCompSpan fun x hx y hy ↦ ?_⟩
  have h1 : y ∘L f = c ∘L y := by simpa only [adjoint_adjoint] using hf_adj y.adjoint hy
  calc (x ∘L y) ∘L f = (x ∘L c) ∘L y := by rw [comp_assoc, h1, ← comp_assoc]
    _ = f ∘L (x ∘L y) := by rw [← hf x hx, comp_assoc]

/-- **Eleftherakis's Characterization Theorem** (finite-dimensional case): for any non-degenerate
TRO `M ≤ H →L[ℂ] K` between finite-dimensional Hilbert spaces, there is a unital `⋆`-isomorphism
`π : [M* M]' ≃⋆ₐ[ℂ] [M M*]'` intertwining every `m ∈ M`, and `M` equals the intertwiner space. -/
theorem IsTRO.exists_commutant_starAlgEquiv {M : Submodule ℂ (H →L[ℂ] K)} (hM : IsTRO M)
    (hnd : IsNonDegenerate M) :
    ∃ π : (hM.leftVonNeumannAlgebra hnd).commutant ≃⋆ₐ[ℂ]
        (hM.rightVonNeumannAlgebra hnd).commutant,
      (∀ a' : (hM.leftVonNeumannAlgebra hnd).commutant, ∀ m ∈ M,
        (π a' : K →L[ℂ] K) ∘L m = m ∘L (a' : H →L[ℂ] H)) ∧
      (∀ x : H →L[ℂ] K, x ∈ M ↔
        ∀ a' : (hM.leftVonNeumannAlgebra hnd).commutant,
          x ∘L (a' : H →L[ℂ] H) = (π a' : K →L[ℂ] K) ∘L x) := by
  let A : VonNeumannAlgebra H := hM.leftVonNeumannAlgebra hnd
  let B : VonNeumannAlgebra K := hM.rightVonNeumannAlgebra hnd
  obtain ⟨r, w, hwM, hwsum⟩ := hM.exists_frame_right hnd
  obtain ⟨s, v, hvM, hvsum⟩ := hM.exists_frame_left hnd
  let πFun : A.commutant → (K →L[ℂ] K) := fun a' ↦ ∑ i, w i ∘L (a' : H →L[ℂ] H) ∘L (w i).adjoint
  let σFun : B.commutant → (H →L[ℂ] H) := fun b' ↦ ∑ j, (v j).adjoint ∘L (b' : K →L[ℂ] K) ∘L v j
  have hπ : ∀ a' : A.commutant, (∀ m ∈ M, πFun a' ∘L m = m ∘L (a' : H →L[ℂ] H)) ∧
      (∀ m ∈ M, m.adjoint ∘L πFun a' = (a' : H →L[ℂ] H) ∘L m.adjoint) ∧
      πFun a' ∈ B.commutant := fun a' ↦
    let h := frame_intertwiner w hwM hwsum
      (fun g hg ↦
        VonNeumannAlgebra.mem_commutant_iff.mp a'.2 g ((hM.mem_leftVonNeumannAlgebra hnd).mpr hg))
      (fun g hg ↦ by
        have hs := VonNeumannAlgebra.mem_commutant_iff.mp (star a').2 g
          ((hM.mem_leftVonNeumannAlgebra hnd).mpr hg)
        change g * (a' : H →L[ℂ] H).adjoint = (a' : H →L[ℂ] H).adjoint * g
        exact hs)
    ⟨h.1, h.2.1, VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg ↦
      h.2.2 g ((hM.mem_rightVonNeumannAlgebra hnd).mp hg)⟩
  have hσ : ∀ b' : B.commutant, (∀ m ∈ M, m ∘L σFun b' = (b' : K →L[ℂ] K) ∘L m) ∧
      σFun b' ∈ A.commutant := fun b' ↦
    let h := frame_intertwiner (M := OperatorSpace.adjointSubmodule M) (fun j ↦ (v j).adjoint)
      (fun j ↦ adjoint_mem_adjointSubmodule (hvM j)) (by simpa only [adjoint_adjoint] using hvsum)
      (fun g hg ↦ VonNeumannAlgebra.mem_commutant_iff.mp b'.2 g
        ((hM.mem_rightVonNeumannAlgebra hnd).mpr
          (by simpa only [adjointSubmodule_adjointSubmodule] using hg)))
      (fun g hg ↦ by
        have hs := VonNeumannAlgebra.mem_commutant_iff.mp (star b').2 g
          ((hM.mem_rightVonNeumannAlgebra hnd).mpr
            (by simpa only [adjointSubmodule_adjointSubmodule] using hg))
        change g * (b' : K →L[ℂ] K).adjoint = (b' : K →L[ℂ] K).adjoint * g
        exact hs)
    ⟨fun m hm ↦ by
       simpa only [σFun, adjoint_adjoint] using h.2.1 m.adjoint (adjoint_mem_adjointSubmodule hm),
     VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg ↦ by
       simpa only [σFun, adjoint_adjoint] using
         h.2.2 g (by simpa only [adjointSubmodule_adjointSubmodule] using
           (hM.mem_leftVonNeumannAlgebra hnd).mp hg)⟩
  let π : A.commutant ≃⋆ₐ[ℂ] B.commutant :=
    { toFun := fun a' ↦ ⟨πFun a', (hπ a').2.2⟩
      invFun := fun b' ↦ ⟨σFun b', (hσ b').2⟩
      left_inv := fun a' ↦ Subtype.ext <| by
        change ∑ j, (v j).adjoint ∘L πFun a' ∘L v j = (a' : H →L[ℂ] H)
        calc _ = (∑ j, (v j).adjoint ∘L v j) ∘L (a' : H →L[ℂ] H) := by
                simp only [finset_sum_comp, comp_assoc]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [(hπ a').1 _ (hvM j)]
          _ = (a' : H →L[ℂ] H) := by rw [hvsum, one_comp_clm]
      right_inv := fun b' ↦ Subtype.ext <| by
        change ∑ i, w i ∘L σFun b' ∘L (w i).adjoint = (b' : K →L[ℂ] K)
        calc _ = (b' : K →L[ℂ] K) ∘L ∑ i, w i ∘L (w i).adjoint := by
                simp only [comp_finset_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by
                  rw [← comp_assoc, (hσ b').1 _ (hwM i), comp_assoc]
          _ = (b' : K →L[ℂ] K) := by rw [hwsum, comp_one_clm]
      map_mul' := fun a₁ a₂ ↦ Subtype.ext <| by
        change πFun (a₁ * a₂) = πFun a₁ ∘L πFun a₂
        calc _ = ∑ i, (πFun a₁ ∘L w i) ∘L (a₂ : H →L[ℂ] H) ∘L (w i).adjoint :=
                Finset.sum_congr rfl fun i _ ↦ by rw [(hπ a₁).1 _ (hwM i), comp_assoc]; rfl
          _ = πFun a₁ ∘L πFun a₂ := by simp only [πFun, comp_finset_sum, comp_assoc]
      map_add' := fun a₁ a₂ ↦ Subtype.ext <| by
        change ∑ i, w i ∘L ((a₁ : H →L[ℂ] H) + (a₂ : H →L[ℂ] H)) ∘L (w i).adjoint =
          πFun a₁ + πFun a₂
        simp only [πFun, add_comp, comp_add, Finset.sum_add_distrib]
      map_smul' := fun c a' ↦ Subtype.ext <| by
        change ∑ i, w i ∘L (c • (a' : H →L[ℂ] H)) ∘L (w i).adjoint = c • πFun a'
        simp only [πFun, smul_comp, comp_smul, Finset.smul_sum]
      map_star' := fun a' ↦ Subtype.ext <| by
        change ∑ i, w i ∘L (a' : H →L[ℂ] H).adjoint ∘L (w i).adjoint = (πFun a').adjoint
        simp only [πFun, map_sum, adjoint_comp, adjoint_adjoint, comp_assoc] }
  refine ⟨π, fun a' m hm ↦ (hπ a').1 m hm,
    fun x ↦ ⟨fun hx a' ↦ ((hπ a').1 x hx).symm, fun hx ↦ ?_⟩⟩
  have hmemA : ∀ i, (w i).adjoint ∘L x ∈ A := fun i ↦ by
    rw [← A.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]; intro a' ha'
    let aSub : A.commutant := ⟨a', ha'⟩
    change a' ∘L ((w i).adjoint ∘L x) = ((w i).adjoint ∘L x) ∘L a'
    calc _ = ((w i).adjoint ∘L πFun aSub) ∘L x := by rw [← comp_assoc, (hπ aSub).2.1 _ (hwM i)]
      _ = (w i).adjoint ∘L (x ∘L a') := by rw [comp_assoc]; exact congrArg _ (hx aSub).symm
      _ = ((w i).adjoint ∘L x) ∘L a' := by rw [comp_assoc]
  have hx_eq : x = ∑ i, w i ∘L ((w i).adjoint ∘L x) := by
    calc x = (∑ i, w i ∘L (w i).adjoint) ∘L x := by rw [hwsum, one_comp_clm]
      _ = ∑ i, w i ∘L ((w i).adjoint ∘L x) := by simp only [finset_sum_comp, comp_assoc]
  rw [hx_eq]; exact M.sum_mem fun i _ ↦ hM.comp_leftStarSubalgebra_mem hnd (hwM i) (hmemA i)

end FiniteDimensionalTRO

/-! ### Section 4A: Tensor Products of Bounded Operators and Operator Subspaces -/

section TensorOperators

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
variable {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
variable {K₂ : Type z} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- The bounded tensor product `f ⊗ g : (H₁ ⊗[ℂ] H₂) →L[ℂ] (K₁ ⊗[ℂ] K₂)`. -/
def tensorCLM (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (K₁ ⊗[ℂ] K₂) :=
  TensorProduct.mapL f g
theorem tensorCLM_def (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) :
    tensorCLM f g = TensorProduct.mapL f g := rfl
@[simp, grind =] theorem tensorCLM_tmul (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) (x : H₁) (y : H₂) :
    tensorCLM f g (x ⊗ₜ[ℂ] y) = f x ⊗ₜ[ℂ] g y := TensorProduct.mapL_tmul f g x y
@[simp] theorem tensorCLM_one : tensorCLM (1 : H₁ →L[ℂ] H₁) (1 : H₂ →L[ℂ] H₂) = 1 :=
  TensorProduct.mapL_id_id
theorem tensorCLM_comp {L₁ L₂ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (f₁ : K₁ →L[ℂ] L₁) (f₂ : H₁ →L[ℂ] K₁) (g₁ : K₂ →L[ℂ] L₂) (g₂ : H₂ →L[ℂ] K₂) :
    tensorCLM (f₁ ∘L f₂) (g₁ ∘L g₂) = tensorCLM f₁ g₁ ∘L tensorCLM f₂ g₂ :=
  TensorProduct.mapL_comp f₁ f₂ g₁ g₂
@[simp] theorem tensorCLM_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    [CompleteSpace (H₁ ⊗[ℂ] H₂)] [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace (K₁ ⊗[ℂ] K₂)] (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) :
    (tensorCLM f g).adjoint = tensorCLM f.adjoint g.adjoint := TensorProduct.adjoint_mapL f g
theorem tensorCLM_add_left (f₁ f₂ : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) :
    tensorCLM (f₁ + f₂) g = tensorCLM f₁ g + tensorCLM f₂ g := TensorProduct.mapL_add_left f₁ f₂ g
theorem tensorCLM_add_right (f : H₁ →L[ℂ] K₁) (g₁ g₂ : H₂ →L[ℂ] K₂) :
    tensorCLM f (g₁ + g₂) = tensorCLM f g₁ + tensorCLM f g₂ := TensorProduct.mapL_add_right f g₁ g₂
theorem tensorCLM_smul_left (c : ℂ) (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) :
    tensorCLM (c • f) g = c • tensorCLM f g := TensorProduct.mapL_smul_left c f g
theorem tensorCLM_smul_right (c : ℂ) (f : H₁ →L[ℂ] K₁) (g : H₂ →L[ℂ] K₂) :
    tensorCLM f (c • g) = c • tensorCLM f g := TensorProduct.mapL_smul_right c f g
@[simp] theorem tensorCLM_zero_left (g : H₂ →L[ℂ] K₂) : tensorCLM (0 : H₁ →L[ℂ] K₁) g = 0 :=
  TensorProduct.mapL_zero_left g
@[simp] theorem tensorCLM_zero_right (f : H₁ →L[ℂ] K₁) : tensorCLM f (0 : H₂ →L[ℂ] K₂) = 0 :=
  TensorProduct.mapL_zero_right f

/-- The algebraic tensor product submodule `X₁ ⊗ X₂ ≤ (H₁ ⊗ H₂) →L[ℂ] (K₁ ⊗ K₂)`. -/
def tensorSubmodule (X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)) (X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)) :
    Submodule ℂ ((H₁ ⊗[ℂ] H₂) →L[ℂ] (K₁ ⊗[ℂ] K₂)) :=
  Submodule.span ℂ {z | ∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, z = tensorCLM x₁ x₂}
theorem tensorSubmodule_def (X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)) (X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)) :
    tensorSubmodule X₁ X₂ = Submodule.span ℂ {z | ∃ x₁ ∈ X₁, ∃ x₂ ∈ X₂, z = tensorCLM x₁ x₂} := rfl
theorem tensorCLM_mem_tensorSubmodule {X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)}
    {X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)} {x₁ : H₁ →L[ℂ] K₁} {x₂ : H₂ →L[ℂ] K₂}
    (hx₁ : x₁ ∈ X₁) (hx₂ : x₂ ∈ X₂) : tensorCLM x₁ x₂ ∈ tensorSubmodule X₁ X₂ :=
  Submodule.subset_span ⟨x₁, hx₁, x₂, hx₂, rfl⟩
theorem tensorSubmodule_le_iff {X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)}
    {X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)} {Z : Submodule ℂ ((H₁ ⊗[ℂ] H₂) →L[ℂ] (K₁ ⊗[ℂ] K₂))} :
    tensorSubmodule X₁ X₂ ≤ Z ↔ ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, tensorCLM x₁ x₂ ∈ Z := by
  rw [tensorSubmodule_def, Submodule.span_le]
  exact ⟨fun h x₁ hx₁ x₂ hx₂ ↦ h ⟨x₁, hx₁, x₂, hx₂, rfl⟩,
    fun h _ ⟨x₁, hx₁, x₂, hx₂, hz⟩ ↦ hz ▸ h x₁ hx₁ x₂ hx₂⟩
theorem tensorSubmodule_mono {X₁ Y₁ : Submodule ℂ (H₁ →L[ℂ] K₁)}
    {X₂ Y₂ : Submodule ℂ (H₂ →L[ℂ] K₂)} (h₁ : X₁ ≤ Y₁) (h₂ : X₂ ≤ Y₂) :
    tensorSubmodule X₁ X₂ ≤ tensorSubmodule Y₁ Y₂ :=
  tensorSubmodule_le_iff.mpr fun _ hx₁ _ hx₂ ↦ tensorCLM_mem_tensorSubmodule (h₁ hx₁) (h₂ hx₂)

/-- `adjointSubmodule` distributes over `tensorSubmodule`. -/
theorem adjointSubmodule_tensorSubmodule [CompleteSpace H₁] [CompleteSpace H₂]
    [CompleteSpace (H₁ ⊗[ℂ] H₂)] [CompleteSpace K₁] [CompleteSpace K₂]
    [CompleteSpace (K₁ ⊗[ℂ] K₂)]
    (X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)) (X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)) :
    adjointSubmodule (tensorSubmodule X₁ X₂) =
      tensorSubmodule (adjointSubmodule X₁) (adjointSubmodule X₂) := by
  refine le_antisymm (fun z hz ↦ ?_) (tensorSubmodule_le_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
    change (tensorCLM x₁ x₂).adjoint ∈ tensorSubmodule X₁ X₂
    rw [tensorCLM_adjoint]; exact tensorCLM_mem_tensorSubmodule hx₁ hx₂)
  simpa only [adjoint_adjoint] using Submodule.span_induction
    (p := fun w _ ↦ w.adjoint ∈ tensorSubmodule (adjointSubmodule X₁) (adjointSubmodule X₂))
    (by rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩; rw [tensorCLM_adjoint]
        exact tensorCLM_mem_tensorSubmodule
          (adjoint_mem_adjointSubmodule hx₁) (adjoint_mem_adjointSubmodule hx₂))
    (by rw [map_zero]; exact zero_mem _) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun _ _ _ ha ↦ by rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ha)
    (mem_adjointSubmodule.mp hz)

/-- `compSpan` distributes over `tensorSubmodule`. -/
theorem compSpan_tensorSubmodule {L₁ L₂ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
    [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    (Y₁ : Submodule ℂ (K₁ →L[ℂ] L₁)) (Y₂ : Submodule ℂ (K₂ →L[ℂ] L₂))
    (X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)) (X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)) :
    compSpan (tensorSubmodule Y₁ Y₂) (tensorSubmodule X₁ X₂) =
      tensorSubmodule (compSpan Y₁ X₁) (compSpan Y₂ X₂) := by
  refine le_antisymm (compSpan_le_iff.mpr fun y hy x hx ↦ ?_)
    (tensorSubmodule_le_iff.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_)
  · refine Submodule.span_induction
      (p := fun y _ ↦ y ∘L x ∈ tensorSubmodule (compSpan Y₁ X₁) (compSpan Y₂ X₂)) ?_
      (by simp [zero_mem]) (fun _ _ _ _ ha hb ↦ by rw [add_comp]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [smul_comp]; exact Submodule.smul_mem _ c ha) hy
    rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    refine Submodule.span_induction
      (p := fun x _ ↦ tensorCLM y₁ y₂ ∘L x ∈ tensorSubmodule (compSpan Y₁ X₁) (compSpan Y₂ X₂)) ?_
      (by simp [zero_mem]) (fun _ _ _ _ ha hb ↦ by rw [comp_add]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [comp_smul]; exact Submodule.smul_mem _ c ha) hx
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩; rw [← tensorCLM_comp]
    exact tensorCLM_mem_tensorSubmodule (comp_mem_compSpan hy₁ hx₁) (comp_mem_compSpan hy₂ hx₂)
  · refine Submodule.span_induction (p := fun z₁ _ ↦
        tensorCLM z₁ z₂ ∈ compSpan (tensorSubmodule Y₁ Y₂) (tensorSubmodule X₁ X₂)) ?_
      (by simp [zero_mem]) (fun _ _ _ _ ha hb ↦ by rw [tensorCLM_add_left]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [tensorCLM_smul_left]; exact Submodule.smul_mem _ c ha) hz₁
    rintro _ ⟨y₁, hy₁, x₁, hx₁, rfl⟩
    refine Submodule.span_induction (p := fun z₂ _ ↦ tensorCLM (y₁ ∘L x₁) z₂ ∈
        compSpan (tensorSubmodule Y₁ Y₂) (tensorSubmodule X₁ X₂)) ?_ (by simp [zero_mem])
      (fun _ _ _ _ ha hb ↦ by rw [tensorCLM_add_right]; exact add_mem ha hb)
      (fun c _ _ ha ↦ by rw [tensorCLM_smul_right]; exact Submodule.smul_mem _ c ha) hz₂
    rintro _ ⟨y₂, hy₂, x₂, hx₂, rfl⟩; rw [tensorCLM_comp]
    exact comp_mem_compSpan (tensorCLM_mem_tensorSubmodule hy₁ hy₂)
      (tensorCLM_mem_tensorSubmodule hx₁ hx₂)

/-- The tensor product of two finite-dimensional TROs is a TRO. -/
theorem IsTRO.tensorSubmodule [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [CompleteSpace H₂] [FiniteDimensional ℂ H₂] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    {M₁ : Submodule ℂ (H₁ →L[ℂ] K₁)} {M₂ : Submodule ℂ (H₂ →L[ℂ] K₂)}
    (hM₁ : IsTRO M₁) (hM₂ : IsTRO M₂) : IsTRO (OperatorSpace.tensorSubmodule M₁ M₂) := by
  have _ := finDimCLM (H₁ ⊗[ℂ] H₂) (K₁ ⊗[ℂ] K₂)
  let N := OperatorSpace.tensorSubmodule M₁ M₂
  have hle : compSpan N (compSpan (OperatorSpace.adjointSubmodule N) N) ≤ N := by
    rw [adjointSubmodule_tensorSubmodule, compSpan_tensorSubmodule, compSpan_tensorSubmodule]
    exact tensorSubmodule_mono hM₁.compSpan_left_le hM₂.compSpan_left_le
  exact ⟨N.isClosed_of_finiteDimensional, fun _ hx _ hy _ hz ↦
    hle (comp_mem_compSpan hx (comp_mem_compSpan (adjoint_mem_adjointSubmodule hy) hz))⟩

/-- The tensor product of two non-degenerate finite-dimensional operator subspaces is
non-degenerate. -/
theorem IsNonDegenerate.tensorSubmodule [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [CompleteSpace H₂] [FiniteDimensional ℂ H₂] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    {X₁ : Submodule ℂ (H₁ →L[ℂ] K₁)} {X₂ : Submodule ℂ (H₂ →L[ℂ] K₂)}
    (h₁ : IsNonDegenerate X₁) (h₂ : IsNonDegenerate X₂) :
    IsNonDegenerate (OperatorSpace.tensorSubmodule X₁ X₂) :=
  ⟨compSpan_le_closedCompSpan _ _ <| by
     rw [adjointSubmodule_tensorSubmodule, compSpan_tensorSubmodule, ← tensorCLM_one]
     exact tensorCLM_mem_tensorSubmodule
       (by simpa only [closedCompSpan_eq_compSpan_of_finiteDimensional] using h₁.1)
       (by simpa only [closedCompSpan_eq_compSpan_of_finiteDimensional] using h₂.1),
   compSpan_le_closedCompSpan _ _ <| by
     rw [adjointSubmodule_tensorSubmodule, compSpan_tensorSubmodule, ← tensorCLM_one]
     exact tensorCLM_mem_tensorSubmodule
       (by simpa only [closedCompSpan_eq_compSpan_of_finiteDimensional] using h₁.2)
       (by simpa only [closedCompSpan_eq_compSpan_of_finiteDimensional] using h₂.2)⟩

end TensorOperators

section TopBotWitnesses

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem isTRO_top : IsTRO (⊤ : Submodule ℂ (H →L[ℂ] K)) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ ↦ trivial⟩
theorem isTRO_bot : IsTRO (⊥ : Submodule ℂ (H →L[ℂ] K)) :=
  ⟨isClosed_singleton, fun _ hx _ _ _ _ ↦ by rw [(Submodule.mem_bot ℂ).mp hx]; simp⟩

/-- When `H` is nontrivial, the zero TRO `⊥ ≤ H →L[ℂ] K` is degenerate. -/
theorem not_isNonDegenerate_bot [Nontrivial H] :
    ¬ IsNonDegenerate (⊥ : Submodule ℂ (H →L[ℂ] K)) := fun hnd ↦ by
  have hle : closedCompSpan (adjointSubmodule (⊥ : Submodule ℂ (H →L[ℂ] K)))
      (⊥ : Submodule ℂ (H →L[ℂ] K)) ≤ ⊥ :=
    (closedCompSpan_le_iff isClosed_singleton).mpr fun _ _ _ hx ↦ by
      rw [(Submodule.mem_bot ℂ).mp hx, ContinuousLinearMap.comp_zero]; exact Submodule.zero_mem _
  exact one_ne_zero ((Submodule.mem_bot ℂ).mp (hle hnd.1))

private lemma rangeSpan_top_eq_top [Nontrivial H] :
    rangeSpan (⊤ : Submodule ℂ (H →L[ℂ] K)) = ⊤ := by
  rw [rangeSpan_eq_top_iff_ker_adjoint_eq_bot]; intro η hη
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  let x : H →L[ℂ] K := (ContinuousLinearMap.toSpanSingleton ℂ η).comp (innerSL ℂ ξ)
  have hinner : ⟪ξ, x.adjoint η⟫_ℂ = 0 := by rw [hη x trivial, inner_zero_right]
  rw [ContinuousLinearMap.adjoint_inner_right] at hinner
  change ⟪⟪ξ, ξ⟫_ℂ • η, η⟫_ℂ = 0 at hinner
  have hξ2 : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hη2 : ⟪η, η⟫_ℂ = ((‖η‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_smul_left, hξ2, hη2, Complex.conj_ofReal, ← Complex.ofReal_mul] at hinner
  have hmul : ‖ξ‖ ^ 2 * ‖η‖ ^ 2 = 0 :=
    Complex.ofReal_injective (hinner.trans Complex.ofReal_zero.symm)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))))

theorem actsNonDegenerately_top [Nontrivial H] [Nontrivial K] :
    ActsNonDegenerately (⊤ : Submodule ℂ (H →L[ℂ] K)) := by
  refine ⟨rangeSpan_top_eq_top, ?_⟩
  have hadj : adjointSubmodule (⊤ : Submodule ℂ (H →L[ℂ] K)) = ⊤ :=
    Submodule.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  rw [hadj]; exact rangeSpan_top_eq_top
theorem isNonDegenerate_top [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]
    [Nontrivial H] [Nontrivial K] : IsNonDegenerate (⊤ : Submodule ℂ (H →L[ℂ] K)) :=
  isTRO_top.isNonDegenerate_iff_actsNonDegenerately.mpr actsNonDegenerately_top

end TopBotWitnesses

end OperatorSpace

/-! ### Section 4B: TRO-Equivalence, $\Delta$-Equivalence, and Tensor Products of Subsystems -/

namespace OperatorSubsystem

open OperatorSpace

section TROEquiv

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Two concrete operator subsystems `S ≤ H →L[ℂ] H` and `T ≤ K →L[ℂ] K` are **TRO-equivalent
via `M`** when `M ≤ H →L[ℂ] K` is a non-degenerate TRO implementing `M* T M ⊆ S` and
`M S M* ⊆ T`. -/
def TROEquivBy (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K))
    (M : Submodule ℂ (H →L[ℂ] K)) : Prop :=
  IsTRO M ∧ IsNonDegenerate M ∧
    (∀ x ∈ M, ∀ y ∈ M, ∀ t ∈ T, x.adjoint ∘L t ∘L y ∈ S) ∧
    (∀ x ∈ M, ∀ y ∈ M, ∀ s ∈ S, x ∘L s ∘L y.adjoint ∈ T)
theorem troEquivBy_def (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K))
    (M : Submodule ℂ (H →L[ℂ] K)) :
    S.TROEquivBy T M = (IsTRO M ∧ IsNonDegenerate M ∧
      (∀ x ∈ M, ∀ y ∈ M, ∀ t ∈ T, x.adjoint ∘L t ∘L y ∈ S) ∧
      (∀ x ∈ M, ∀ y ∈ M, ∀ s ∈ S, x ∘L s ∘L y.adjoint ∈ T)) := rfl
@[simp, grind =] theorem troEquivBy_iff {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)} :
    S.TROEquivBy T M ↔ IsTRO M ∧ IsNonDegenerate M ∧
      (∀ x ∈ M, ∀ y ∈ M, ∀ t ∈ T, x.adjoint ∘L t ∘L y ∈ S) ∧
      (∀ x ∈ M, ∀ y ∈ M, ∀ s ∈ S, x ∘L s ∘L y.adjoint ∈ T) := Iff.rfl

/-- Two concrete operator subsystems `S` and `T` are **TRO-equivalent** if there exists a
non-degenerate TRO `M` implementing `S.TROEquivBy T M`. -/
def TROEquiv (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K)) : Prop :=
  ∃ M : Submodule ℂ (H →L[ℂ] K), S.TROEquivBy T M
theorem troEquiv_def (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K)) :
    S.TROEquiv T = ∃ M : Submodule ℂ (H →L[ℂ] K), S.TROEquivBy T M := rfl
@[simp, grind =] theorem troEquiv_iff {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} :
    S.TROEquiv T ↔ ∃ M : Submodule ℂ (H →L[ℂ] K), S.TROEquivBy T M := Iff.rfl

/-- Reflexivity of `TROEquivBy`, implemented by the scalar multiples `ℂ · 1_H`. -/
theorem TROEquivBy.refl (S : OperatorSubsystem (H →L[ℂ] H)) :
    S.TROEquivBy S (Submodule.span ℂ {(1 : H →L[ℂ] H)}) := by
  let M : Submodule ℂ (H →L[ℂ] H) := Submodule.span ℂ {(1 : H →L[ℂ] H)}
  have h1M : (1 : H →L[ℂ] H) ∈ M := Submodule.subset_span rfl
  have _ : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hconj : ∀ (U : Submodule ℂ (H →L[ℂ] H)) {x y u}, x ∈ M → y ∈ M → u ∈ U →
      x.adjoint ∘L u ∘L y ∈ U ∧ x ∘L u ∘L y.adjoint ∈ U := fun U {_ _ _} hx hy hu ↦ by
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_clm, comp_one_clm, smul_smul]
    exact ⟨U.smul_mem _ hu, U.smul_mem _ hu⟩
  refine ⟨⟨M.isClosed_of_finiteDimensional, fun _ hx _ hy _ hz ↦ ?_⟩,
    ⟨by simpa only [adjoint_one, one_comp_clm] using
        comp_mem_closedCompSpan (adjoint_mem_adjointSubmodule h1M) h1M,
     by simpa only [adjoint_one, one_comp_clm] using
        comp_mem_closedCompSpan h1M (adjoint_mem_adjointSubmodule h1M)⟩,
    fun _ hx _ hy _ ht ↦ (hconj S.carrier hx hy ht).1,
    fun _ hx _ hy _ hs ↦ (hconj S.carrier hx hy hs).2⟩
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp only [map_smulₛₗ, adjoint_one, smul_comp, comp_smul, one_comp_clm, smul_smul]
  exact M.smul_mem _ h1M
theorem TROEquiv.refl (S : OperatorSubsystem (H →L[ℂ] H)) : S.TROEquiv S := ⟨_, TROEquivBy.refl S⟩

/-- Symmetry of `TROEquivBy`, implemented by the adjoint TRO `M*`. -/
theorem TROEquivBy.symm {S : OperatorSubsystem (H →L[ℂ] H)} {T : OperatorSubsystem (K →L[ℂ] K)}
    {M : Submodule ℂ (H →L[ℂ] K)} (h : S.TROEquivBy T M) :
    T.TROEquivBy S (adjointSubmodule M) :=
  ⟨h.1.adjointSubmodule, h.2.1.adjointSubmodule,
   fun x hx y hy s hs ↦ by
     simpa only [adjoint_adjoint] using h.2.2.2 x.adjoint hx y.adjoint hy s hs,
   fun x hx y hy t ht ↦ by
     simpa only [adjoint_adjoint] using h.2.2.1 x.adjoint hx y.adjoint hy t ht⟩
theorem TROEquiv.symm {S : OperatorSubsystem (H →L[ℂ] H)} {T : OperatorSubsystem (K →L[ℂ] K)}
    (h : S.TROEquiv T) : T.TROEquiv S := let ⟨_, hM⟩ := h; ⟨_, hM.symm⟩

theorem TROEquivBy.compSpan_left_le {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)} (h : S.TROEquivBy T M) :
    compSpan (adjointSubmodule M) (compSpan T.carrier M) ≤ S.carrier := by
  refine compSpan_le_iff.mpr fun x hx w hw ↦ Submodule.span_induction
    (p := fun w _ ↦ x ∘L w ∈ S.carrier) ?_ (by simp [zero_mem])
    (fun _ _ _ _ ha hb ↦ by rw [comp_add]; exact add_mem ha hb)
    (fun c _ _ ha ↦ by rw [comp_smul]; exact S.carrier.smul_mem c ha) hw
  rintro _ ⟨t, ht, y, hy, rfl⟩
  simpa only [adjoint_adjoint, mem_carrier] using h.2.2.1 x.adjoint hx y hy t ht
theorem TROEquivBy.compSpan_right_le {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)} (h : S.TROEquivBy T M) :
    compSpan M (compSpan S.carrier (adjointSubmodule M)) ≤ T.carrier := by
  simpa only [adjointSubmodule_adjointSubmodule] using h.symm.compSpan_left_le

/-- Bimodule reconstruction on the left: `[M* T M] = S` whenever `S` is closed and
`S.TROEquivBy T M`. -/
theorem TROEquivBy.closedCompSpan_left_eq {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)}
    (h : S.TROEquivBy T M) (hS : IsClosed (S : Set (H →L[ℂ] H))) :
    closedCompSpan (adjointSubmodule M) (closedCompSpan T.carrier M) = S.carrier := by
  refine le_antisymm ?_ fun s hs ↦ ?_
  · rw [closedCompSpan_def T.carrier M, closedCompSpan_topologicalClosure_right, closedCompSpan_def]
    exact Submodule.topologicalClosure_minimal _ h.compSpan_left_le hS
  · let Z := closedCompSpan (adjointSubmodule M) (closedCompSpan T.carrier M)
    have hZ : IsClosed (Z : Set (H →L[ℂ] H)) := isClosed_closedCompSpan _ _
    let g := (ContinuousLinearMap.compL ℂ H H H).flip s
    have hle' : closedCompSpan (adjointSubmodule M) M ≤ Z.comap g.toLinearMap :=
      (closedCompSpan_le_iff (hZ.preimage g.continuous)).mpr fun x₁ hx₁ y₁ hy₁ ↦ by
        let f := ContinuousLinearMap.compL ℂ H H H ((x₁ ∘L y₁) ∘L s)
        have hle : closedCompSpan (adjointSubmodule M) M ≤ Z.comap f.toLinearMap :=
          (closedCompSpan_le_iff (hZ.preimage f.continuous)).mpr fun x₂ hx₂ y₂ hy₂ ↦ by
            have hEq : ((x₁ ∘L y₁) ∘L s) ∘L (x₂ ∘L y₂) =
                x₁ ∘L ((y₁ ∘L s ∘L x₂.adjoint.adjoint) ∘L y₂) := by
              simp only [adjoint_adjoint, comp_assoc]
            change ((x₁ ∘L y₁) ∘L s) ∘L (x₂ ∘L y₂) ∈ Z; rw [hEq]
            exact comp_mem_closedCompSpan hx₁
              (comp_mem_closedCompSpan (h.2.2.2 y₁ hy₁ x₂.adjoint hx₂ s hs) hy₂)
        change (x₁ ∘L y₁) ∘L s ∈ Z
        simpa only [comp_one_clm] using show ((x₁ ∘L y₁) ∘L s) ∘L 1 ∈ Z from hle h.2.1.1
    simpa only [one_comp_clm] using show (1 : H →L[ℂ] H) ∘L s ∈ Z from hle' h.2.1.1

/-- Bimodule reconstruction on the right: `[M S M*] = T` whenever `T` is closed. -/
theorem TROEquivBy.closedCompSpan_right_eq {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)}
    (h : S.TROEquivBy T M) (hT : IsClosed (T : Set (K →L[ℂ] K))) :
    closedCompSpan M (closedCompSpan S.carrier (adjointSubmodule M)) = T.carrier := by
  simpa only [adjointSubmodule_adjointSubmodule] using h.symm.closedCompSpan_left_eq hT

private lemma rightStarSubalgebra_bimodule_mem {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)}
    (h : S.TROEquivBy T M) (hT : IsClosed (T : Set (K →L[ℂ] K)))
    {a : K →L[ℂ] K} (ha : a ∈ closedCompSpan M (adjointSubmodule M))
    {t : K →L[ℂ] K} (ht : t ∈ T) : a ∘L t ∈ T ∧ t ∘L a ∈ T := by
  have hleft : ∀ b ∈ closedCompSpan M (adjointSubmodule M), ∀ u ∈ T, b ∘L u ∈ T :=
    fun b hb u hu ↦ by
      let g := (ContinuousLinearMap.compL ℂ K K K).flip u
      have hle₁ : closedCompSpan M (adjointSubmodule M) ≤ T.carrier.comap g.toLinearMap :=
        (closedCompSpan_le_iff (hT.preimage g.continuous)).mpr fun x hx y hy ↦ by
          let f := ContinuousLinearMap.compL ℂ K K K ((x ∘L y) ∘L u)
          have hle₂ : closedCompSpan M (adjointSubmodule M) ≤ T.carrier.comap f.toLinearMap :=
            (closedCompSpan_le_iff (hT.preimage f.continuous)).mpr fun z hz w hw ↦ by
              have hEq : ((x ∘L y) ∘L u) ∘L (z ∘L w) =
                  x ∘L (y.adjoint.adjoint ∘L u ∘L z) ∘L w.adjoint.adjoint := by
                simp only [adjoint_adjoint, comp_assoc]
              change ((x ∘L y) ∘L u) ∘L (z ∘L w) ∈ T; rw [hEq]
              exact h.2.2.2 x hx w.adjoint hw _ (h.2.2.1 y.adjoint hy z hz u hu)
          change (x ∘L y) ∘L u ∈ T
          simpa only [comp_one_clm] using show ((x ∘L y) ∘L u) ∘L 1 ∈ T from hle₂ h.2.1.2
      exact hle₁ hb
  refine ⟨hleft a ha t ht, ?_⟩
  have ha_star : a.adjoint ∈ closedCompSpan M (adjointSubmodule M) :=
    (by rw [adjointSubmodule_closedCompSpan, adjointSubmodule_adjointSubmodule] :
      adjointSubmodule (closedCompSpan M (adjointSubmodule M)) =
        closedCompSpan M (adjointSubmodule M)) ▸ adjoint_mem_adjointSubmodule ha
  simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint] using
    star_mem (hleft a.adjoint ha_star (star t) (star_mem ht))

private def multiplierStarSubalgebra (T : OperatorSubsystem (K →L[ℂ] K)) :
    StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := {a | (∀ t ∈ T, a ∘L t ∈ T) ∧ (∀ t ∈ T, t ∘L a ∈ T)}
  mul_mem' {_ _} ha hb :=
    ⟨fun t ht ↦ by rw [ContinuousLinearMap.mul_def, comp_assoc]; exact ha.1 _ (hb.1 t ht),
     fun t ht ↦ by rw [ContinuousLinearMap.mul_def, ← comp_assoc]; exact hb.2 _ (ha.2 t ht)⟩
  one_mem' := ⟨fun _ ht ↦ ht, fun _ ht ↦ ht⟩
  add_mem' {_ _} ha hb :=
    ⟨fun t ht ↦ by rw [add_comp]; exact add_mem (ha.1 t ht) (hb.1 t ht),
     fun t ht ↦ by rw [comp_add]; exact add_mem (ha.2 t ht) (hb.2 t ht)⟩
  zero_mem' := ⟨fun _ _ ↦ by simp [zero_mem], fun _ _ ↦ by simp [zero_mem]⟩
  algebraMap_mem' c :=
    ⟨fun _ ht ↦ by rw [Algebra.algebraMap_eq_smul_one, smul_comp, one_comp_clm]
                   exact T.carrier.smul_mem c ht,
     fun _ ht ↦ by rw [Algebra.algebraMap_eq_smul_one, comp_smul, comp_one_clm]
                   exact T.carrier.smul_mem c ht⟩
  star_mem' {_} ha :=
    ⟨fun t ht ↦ by simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint]
                     using star_mem (ha.2 (star t) (star_mem ht)),
     fun t ht ↦ by simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint]
                     using star_mem (ha.1 (star t) (star_mem ht))⟩

/-- Transitivity of `TROEquiv` for norm-closed concrete operator subsystems on arbitrary complex
Hilbert spaces. -/
theorem TROEquiv.trans {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {U : OperatorSubsystem (L →L[ℂ] L)}
    (hS : IsClosed (S : Set (H →L[ℂ] H))) (hT : IsClosed (T : Set (K →L[ℂ] K)))
    (hU : IsClosed (U : Set (L →L[ℂ] L))) (h₁ : S.TROEquiv T) (h₂ : T.TROEquiv U) :
    S.TROEquiv U := by
  obtain ⟨M₁, hM₁⟩ := h₁; obtain ⟨M₂, hM₂⟩ := h₂
  let R₁ := closedCompSpan M₁ (adjointSubmodule M₁)
  let L₂ := closedCompSpan (adjointSubmodule M₂) M₂
  let A : StarSubalgebra ℂ (K →L[ℂ] K) :=
    (StarAlgebra.adjoin ℂ ((R₁ : Set (K →L[ℂ] K)) ∪ (L₂ : Set (K →L[ℂ] K)))).topologicalClosure
  let Asub : Submodule ℂ (K →L[ℂ] K) := A.toSubalgebra.toSubmodule
  have hR₁A : R₁ ≤ Asub := fun _ ha ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inl ha))
  have hL₂A : L₂ ≤ Asub := fun _ ha ↦
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (Or.inr ha))
  have hA_adj : adjointSubmodule Asub = Asub := Submodule.ext fun x ↦
    ⟨fun ha ↦ by
       have hmem : star x.adjoint ∈ A := StarMemClass.star_mem (s := A) ha
       rwa [ContinuousLinearMap.star_eq_adjoint, adjoint_adjoint] at hmem,
     fun ha ↦ show x.adjoint ∈ A from StarMemClass.star_mem (s := A) ha⟩
  have hAA : closedCompSpan Asub Asub ≤ Asub :=
    (closedCompSpan_le_iff (StarSubalgebra.isClosed_topologicalClosure _)).mpr
      fun _ ha _ hb ↦ A.mul_mem ha hb
  have hA_bim : A ≤ multiplierStarSubalgebra T := by
    have hBim_closed : IsClosed (multiplierStarSubalgebra T : Set (K →L[ℂ] K)) := by
      have hEq : (multiplierStarSubalgebra T : Set (K →L[ℂ] K)) =
          (⋂ t ∈ (T : Set (K →L[ℂ] K)), {a | a ∘L t ∈ T}) ∩
            (⋂ t ∈ (T : Set (K →L[ℂ] K)), {a | t ∘L a ∈ T}) := by
        ext a; simp [multiplierStarSubalgebra]
      rw [hEq]
      exact (isClosed_biInter fun t _ ↦
        hT.preimage ((ContinuousLinearMap.compL ℂ K K K).flip t).continuous).inter
        (isClosed_biInter fun t _ ↦ hT.preimage (ContinuousLinearMap.compL ℂ K K K t).continuous)
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (Set.union_subset
      (fun _ ha ↦ ⟨fun _ ht ↦ (rightStarSubalgebra_bimodule_mem hM₁ hT ha ht).1,
        fun _ ht ↦ (rightStarSubalgebra_bimodule_mem hM₁ hT ha ht).2⟩) fun b ha ↦ by
        have ha' : b ∈ closedCompSpan (adjointSubmodule M₂)
            (adjointSubmodule (adjointSubmodule M₂)) := by
          simpa only [L₂, adjointSubmodule_adjointSubmodule] using SetLike.mem_coe.mp ha
        exact ⟨fun _ ht ↦ (rightStarSubalgebra_bimodule_mem hM₂.symm hT ha' ht).1,
          fun _ ht ↦ (rightStarSubalgebra_bimodule_mem hM₂.symm hT ha' ht).2⟩)) hBim_closed
  let N := closedCompSpan M₂ (closedCompSpan Asub M₁)
  have hN_adj : adjointSubmodule N =
      closedCompSpan (adjointSubmodule M₁) (closedCompSpan Asub (adjointSubmodule M₂)) := by
    simp only [N, adjointSubmodule_closedCompSpan, hA_adj, closedCompSpan_assoc]
  have hM₂M₁_le : closedCompSpan M₂ M₁ ≤ N := closedCompSpan_mono le_rfl fun _ hx ↦ by
    simpa only [one_comp_clm] using
      comp_mem_closedCompSpan (show (1 : K →L[ℂ] K) ∈ Asub from A.one_mem) hx
  have hATA : closedCompSpan Asub (closedCompSpan T.carrier Asub) ≤ T.carrier :=
    (closedCompSpan_mono le_rfl ((closedCompSpan_le_iff hT).mpr
      fun t ht a ha ↦ (hA_bim ha).2 t ht)).trans
      ((closedCompSpan_le_iff hT).mpr fun a ha t ht ↦ (hA_bim ha).1 t ht)
  have hN_tro : IsTRO N := by
    refine ⟨isClosed_closedCompSpan _ _, fun x hx y hy z hz ↦ ?_⟩
    have hA2 : closedCompSpan Asub (closedCompSpan Asub M₁) ≤ closedCompSpan Asub M₁ := by
      rw [closedCompSpan_assoc]; exact closedCompSpan_mono hAA le_rfl
    have htriple : closedCompSpan N (closedCompSpan (adjointSubmodule N) N) ≤ N := by
      rw [hN_adj]
      calc _ = closedCompSpan M₂ (closedCompSpan Asub (closedCompSpan R₁ (closedCompSpan Asub
                (closedCompSpan L₂ (closedCompSpan Asub M₁))))) := by
              simp only [N, R₁, L₂, closedCompSpan_assoc]
        _ ≤ closedCompSpan M₂ (closedCompSpan Asub (closedCompSpan Asub (closedCompSpan Asub
              (closedCompSpan Asub (closedCompSpan Asub M₁))))) :=
              closedCompSpan_mono le_rfl (closedCompSpan_mono le_rfl (closedCompSpan_mono hR₁A
                (closedCompSpan_mono le_rfl (closedCompSpan_mono hL₂A le_rfl))))
        _ ≤ N := closedCompSpan_mono le_rfl <| (closedCompSpan_mono le_rfl (closedCompSpan_mono
              le_rfl (closedCompSpan_mono le_rfl hA2))).trans <| (closedCompSpan_mono le_rfl
              (closedCompSpan_mono le_rfl hA2)).trans <| (closedCompSpan_mono le_rfl hA2).trans hA2
    exact htriple (comp_mem_closedCompSpan hx
      (comp_mem_closedCompSpan (adjoint_mem_adjointSubmodule hy) hz))
  have hN_nd : IsNonDegenerate N :=
    ⟨((closedCompSpan_mono le_rfl fun _ hx ↦ by
        simpa only [one_comp_clm] using comp_mem_closedCompSpan hM₂.2.1.1 hx).trans <|
        (by simp only [L₂, adjointSubmodule_closedCompSpan, closedCompSpan_assoc] :
          closedCompSpan (adjointSubmodule M₁) (closedCompSpan L₂ M₁) =
            closedCompSpan (adjointSubmodule (closedCompSpan M₂ M₁)) (closedCompSpan M₂ M₁)) ▸
        closedCompSpan_mono (adjointSubmodule_mono hM₂M₁_le) hM₂M₁_le) hM₁.2.1.1,
     ((closedCompSpan_mono (fun _ hx ↦ by
        simpa only [comp_one_clm] using comp_mem_closedCompSpan hx hM₁.2.1.2) le_rfl).trans <|
        (by simp only [R₁, adjointSubmodule_closedCompSpan, closedCompSpan_assoc] :
          closedCompSpan (closedCompSpan M₂ R₁) (adjointSubmodule M₂) =
            closedCompSpan (closedCompSpan M₂ M₁) (adjointSubmodule (closedCompSpan M₂ M₁))) ▸
        closedCompSpan_mono hM₂M₁_le (adjointSubmodule_mono hM₂M₁_le)) hM₂.2.1.2⟩
  have hNSN : closedCompSpan N (closedCompSpan S.carrier (adjointSubmodule N)) ≤ U.carrier := by
    rw [hN_adj]
    calc _ = closedCompSpan M₂ (closedCompSpan Asub (closedCompSpan
              (closedCompSpan M₁ (closedCompSpan S.carrier (adjointSubmodule M₁)))
              (closedCompSpan Asub (adjointSubmodule M₂)))) := by
            simp only [N, closedCompSpan_assoc]
      _ = closedCompSpan M₂ (closedCompSpan (closedCompSpan Asub (closedCompSpan T.carrier Asub))
            (adjointSubmodule M₂)) := by
            rw [hM₁.closedCompSpan_right_eq hT]; simp only [closedCompSpan_assoc]
      _ ≤ closedCompSpan M₂ (closedCompSpan T.carrier (adjointSubmodule M₂)) :=
            closedCompSpan_mono le_rfl (closedCompSpan_mono hATA le_rfl)
      _ = U.carrier := hM₂.closedCompSpan_right_eq hU
  have hNUN : closedCompSpan (adjointSubmodule N) (closedCompSpan U.carrier N) ≤ S.carrier := by
    rw [hN_adj]
    calc _ = closedCompSpan (adjointSubmodule M₁) (closedCompSpan Asub (closedCompSpan
              (closedCompSpan (adjointSubmodule M₂) (closedCompSpan U.carrier M₂))
              (closedCompSpan Asub M₁))) := by simp only [N, closedCompSpan_assoc]
      _ = closedCompSpan (adjointSubmodule M₁)
            (closedCompSpan (closedCompSpan Asub (closedCompSpan T.carrier Asub)) M₁) := by
            rw [hM₂.closedCompSpan_left_eq hT]; simp only [closedCompSpan_assoc]
      _ ≤ closedCompSpan (adjointSubmodule M₁) (closedCompSpan T.carrier M₁) :=
            closedCompSpan_mono le_rfl (closedCompSpan_mono hATA le_rfl)
      _ = S.carrier := hM₁.closedCompSpan_left_eq hS
  exact ⟨N, hN_tro, hN_nd,
    fun _ hx _ hy _ hu ↦ hNUN (comp_mem_closedCompSpan (adjoint_mem_adjointSubmodule hx)
      (comp_mem_closedCompSpan hu hy)),
    fun _ hx _ hy _ hs ↦ hNSN (comp_mem_closedCompSpan hx
      (comp_mem_closedCompSpan hs (adjoint_mem_adjointSubmodule hy)))⟩

/-- Transitivity of `TROEquiv` on finite-dimensional Hilbert spaces. -/
theorem TROEquiv.trans_of_finiteDimensional
    [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ L]
    {S : OperatorSubsystem (H →L[ℂ] H)} {T : OperatorSubsystem (K →L[ℂ] K)}
    {U : OperatorSubsystem (L →L[ℂ] L)} (h₁ : S.TROEquiv T) (h₂ : T.TROEquiv U) :
    S.TROEquiv U := by
  have _ := finDimCLM H H; have _ := finDimCLM K K; have _ := finDimCLM L L
  exact h₁.trans S.carrier.isClosed_of_finiteDimensional T.carrier.isClosed_of_finiteDimensional
    U.carrier.isClosed_of_finiteDimensional h₂

private lemma cstarClosure_bimodule_right {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)} (h : S.TROEquivBy T M) :
    ∀ x ∈ M, ∀ y ∈ M, ∀ s ∈ S.cstarClosure, x ∘L s ∘L y.adjoint ∈ T.cstarClosure := by
  let W : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {s | ∀ x ∈ M, ∀ y ∈ M, x ∘L s ∘L y.adjoint ∈ T.cstarClosure}
      mul_mem' := fun {a b} ha hb x hx y hy ↦ by
        let f : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K) := (ContinuousLinearMap.compL ℂ K H K (x ∘L a)).comp
          ((ContinuousLinearMap.compL ℂ K H H).flip (b ∘L y.adjoint))
        have hle : closedCompSpan (adjointSubmodule M) M ≤
            T.cstarClosure.toSubalgebra.toSubmodule.comap f.toLinearMap :=
          (closedCompSpan_le_iff (T.isClosed_cstarClosure.preimage f.continuous)).mpr
            fun w hw z hz ↦ by
              have hEq : (x ∘L a) ∘L ((w ∘L z) ∘L (b ∘L y.adjoint)) =
                  (x ∘L a ∘L w.adjoint.adjoint) ∘L (z ∘L b ∘L y.adjoint) := by
                simp only [adjoint_adjoint, comp_assoc]
              change (x ∘L a) ∘L ((w ∘L z) ∘L (b ∘L y.adjoint)) ∈ T.cstarClosure; rw [hEq]
              exact T.cstarClosure.mul_mem (ha x hx w.adjoint hw) (hb z hz y hy)
        simpa only [one_comp_clm, ContinuousLinearMap.mul_def, comp_assoc] using
          show (x ∘L a) ∘L (1 ∘L (b ∘L y.adjoint)) ∈ T.cstarClosure from hle h.2.1.1
      one_mem' := fun x hx y hy ↦ T.subset_cstarClosure (h.2.2.2 x hx y hy 1 S.one_mem')
      add_mem' := fun {_ _} ha hb x hx y hy ↦ by
        simp only [add_comp, comp_add]; exact T.cstarClosure.add_mem (ha x hx y hy) (hb x hx y hy)
      zero_mem' := fun _ _ _ _ ↦ by simp [zero_mem]
      algebraMap_mem' := fun c x hx y hy ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_comp, comp_smul]
        exact SMulMemClass.smul_mem c (T.subset_cstarClosure (h.2.2.2 x hx y hy 1 S.one_mem'))
      star_mem' := fun {_} ha x hx y hy ↦ by
        simpa only [ContinuousLinearMap.star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
          using StarMemClass.star_mem (s := T.cstarClosure) (ha y hy x hx) }
  have hW_closed : IsClosed (W : Set (H →L[ℂ] H)) := by
    rw [show (W : Set (H →L[ℂ] H)) = ⋂ x ∈ (M : Set (H →L[ℂ] K)),
        ⋂ y ∈ (M : Set (H →L[ℂ] K)), {s | x ∘L s ∘L y.adjoint ∈ T.cstarClosure} by
      ext s; simp [W]]
    refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
      T.isClosed_cstarClosure.preimage ((ContinuousLinearMap.compL ℂ K H K x).comp
        ((ContinuousLinearMap.compL ℂ K H H).flip y.adjoint)).continuous
  exact fun x hx y hy _ hs ↦ S.cstarClosure_minimal (S := W)
    (fun _ hs x hx y hy ↦ T.subset_cstarClosure (h.2.2.2 x hx y hy _ hs)) hW_closed hs x hx y hy

/-- TRO-equivalence lifts from concrete operator subsystems `S, T` to their generated C⋆-algebras
`S.cstarClosure` and `T.cstarClosure` via the same TRO `M`. -/
theorem TROEquivBy.cstarClosure {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} {M : Submodule ℂ (H →L[ℂ] K)} (h : S.TROEquivBy T M) :
    (ofStarSubalgebra S.cstarClosure).TROEquivBy (ofStarSubalgebra T.cstarClosure) M := by
  refine ⟨h.1, h.2.1, fun x hx y hy t ht ↦ ?_, cstarClosure_bimodule_right h⟩
  simpa only [adjoint_adjoint, mem_ofStarSubalgebra] using cstarClosure_bimodule_right h.symm
    x.adjoint (adjoint_mem_adjointSubmodule hx) y.adjoint (adjoint_mem_adjointSubmodule hy) t ht
theorem TROEquiv.cstarClosure {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} (h : S.TROEquiv T) :
    (ofStarSubalgebra S.cstarClosure).TROEquiv (ofStarSubalgebra T.cstarClosure) :=
  let ⟨_, hM⟩ := h; ⟨_, hM.cstarClosure⟩

end TROEquiv

section DeltaEquiv

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Two concrete operator subsystems `S` and `T` are **$\Delta$-equivalent** if they admit
unital complete order isomorphisms onto TRO-equivalent concrete operator subsystems `S'` and
`T'`. -/
def DeltaEquiv (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K)) : Prop :=
  ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H') (_ : CompleteSpace H')
    (K' : Type u) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K') (_ : CompleteSpace K')
    (S' : OperatorSubsystem (H' →L[ℂ] H')) (T' : OperatorSubsystem (K' →L[ℂ] K'))
    (φ : S →ₗ[ℂ] S') (ψ : T →ₗ[ℂ] T'),
    IsUnital φ ∧ IsCompleteOrderIso φ ∧ IsUnital ψ ∧ IsCompleteOrderIso ψ ∧ S'.TROEquiv T'
theorem deltaEquiv_def (S : OperatorSubsystem (H →L[ℂ] H)) (T : OperatorSubsystem (K →L[ℂ] K)) :
    S.DeltaEquiv T = ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
      (_ : CompleteSpace H') (K' : Type u) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K')
      (_ : CompleteSpace K') (S' : OperatorSubsystem (H' →L[ℂ] H'))
      (T' : OperatorSubsystem (K' →L[ℂ] K')) (φ : S →ₗ[ℂ] S') (ψ : T →ₗ[ℂ] T'),
      IsUnital φ ∧ IsCompleteOrderIso φ ∧ IsUnital ψ ∧ IsCompleteOrderIso ψ ∧ S'.TROEquiv T' := rfl
@[simp, grind =] theorem deltaEquiv_iff {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} :
    S.DeltaEquiv T ↔ ∃ (H' : Type u) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
      (_ : CompleteSpace H') (K' : Type u) (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K')
      (_ : CompleteSpace K') (S' : OperatorSubsystem (H' →L[ℂ] H'))
      (T' : OperatorSubsystem (K' →L[ℂ] K')) (φ : S →ₗ[ℂ] S') (ψ : T →ₗ[ℂ] T'),
      IsUnital φ ∧ IsCompleteOrderIso φ ∧ IsUnital ψ ∧ IsCompleteOrderIso ψ ∧
        S'.TROEquiv T' := Iff.rfl

/-- TRO-equivalent operator subsystems are $\Delta$-equivalent. -/
theorem TROEquiv.deltaEquiv {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} (h : S.TROEquiv T) : S.DeltaEquiv T :=
  ⟨H, inferInstance, inferInstance, inferInstance, K, inferInstance, inferInstance, inferInstance,
    S, T, LinearMap.id, LinearMap.id, rfl, ⟨fun _ _ ↦ Iff.rfl, Function.surjective_id⟩,
    rfl, ⟨fun _ _ ↦ Iff.rfl, Function.surjective_id⟩, h⟩
theorem DeltaEquiv.refl (S : OperatorSubsystem (H →L[ℂ] H)) : S.DeltaEquiv S :=
  (TROEquiv.refl S).deltaEquiv
theorem DeltaEquiv.symm {S : OperatorSubsystem (H →L[ℂ] H)} {T : OperatorSubsystem (K →L[ℂ] K)}
    (h : S.DeltaEquiv T) : T.DeltaEquiv S := by
  obtain ⟨H', _, _, _, K', _, _, _, S', T', φ, ψ, hφ1, hφiso, hψ1, hψiso, htro⟩ := h
  exact ⟨K', inferInstance, inferInstance, inferInstance, H', inferInstance, inferInstance,
    inferInstance, T', S', ψ, φ, hψ1, hψiso, hφ1, hφiso, htro.symm⟩
theorem DeltaEquiv.of_isCompleteOrderIso {S : OperatorSubsystem (H →L[ℂ] H)}
    {T : OperatorSubsystem (K →L[ℂ] K)} (φ : S →ₗ[ℂ] T)
    (hφ1 : IsUnital φ) (hφiso : IsCompleteOrderIso φ) : S.DeltaEquiv T :=
  ⟨K, inferInstance, inferInstance, inferInstance, K, inferInstance, inferInstance, inferInstance,
    T, T, φ, LinearMap.id, hφ1, hφiso, rfl, ⟨fun _ _ ↦ Iff.rfl, Function.surjective_id⟩,
    TROEquiv.refl T⟩

end DeltaEquiv

section TensorSubsystems

variable {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [FiniteDimensional ℂ H₁]
variable {H₂ : Type v} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [FiniteDimensional ℂ H₂]
variable {K₁ : Type w} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [FiniteDimensional ℂ K₁]
variable {K₂ : Type z} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K₂]

/-- The spatial tensor product `S₁ ⊗ S₂` of two finite-dimensional concrete operator subsystems. -/
def tensorProduct (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)) (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    OperatorSubsystem ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) where
  carrier := tensorSubmodule S₁.carrier S₂.carrier
  one_mem' := by rw [← tensorCLM_one]; exact tensorCLM_mem_tensorSubmodule S₁.one_mem' S₂.one_mem'
  star_mem' {_} hx := Submodule.span_induction
    (p := fun y _ ↦ star y ∈ tensorSubmodule S₁.carrier S₂.carrier)
    (by rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        rw [ContinuousLinearMap.star_eq_adjoint, tensorCLM_adjoint,
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
        exact tensorCLM_mem_tensorSubmodule (S₁.star_mem' hs₁) (S₂.star_mem' hs₂))
    (by rw [star_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [star_add]; exact add_mem ha hb)
    (fun _ _ _ ha ↦ by rw [star_smul]; exact Submodule.smul_mem _ _ ha) hx
theorem tensorProduct_def (S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁))
    (S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)) :
    (S₁.tensorProduct S₂).carrier = tensorSubmodule S₁.carrier S₂.carrier := rfl
theorem tensorCLM_mem_tensorProduct {S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)}
    {S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)} {s₁ : H₁ →L[ℂ] H₁} {s₂ : H₂ →L[ℂ] H₂}
    (hs₁ : s₁ ∈ S₁) (hs₂ : s₂ ∈ S₂) : tensorCLM s₁ s₂ ∈ S₁.tensorProduct S₂ :=
  tensorCLM_mem_tensorSubmodule hs₁ hs₂

/-- Stability of `TROEquivBy` under finite-dimensional spatial tensor products. -/
theorem TROEquivBy.tensorProduct {S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)}
    {T₁ : OperatorSubsystem (K₁ →L[ℂ] K₁)} {M₁ : Submodule ℂ (H₁ →L[ℂ] K₁)}
    {S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)} {T₂ : OperatorSubsystem (K₂ →L[ℂ] K₂)}
    {M₂ : Submodule ℂ (H₂ →L[ℂ] K₂)} (h₁ : S₁.TROEquivBy T₁ M₁) (h₂ : S₂.TROEquivBy T₂ M₂) :
    (S₁.tensorProduct S₂).TROEquivBy (T₁.tensorProduct T₂) (tensorSubmodule M₁ M₂) := by
  have hL : compSpan (adjointSubmodule (tensorSubmodule M₁ M₂))
      (compSpan (T₁.tensorProduct T₂).carrier (tensorSubmodule M₁ M₂)) ≤
      (S₁.tensorProduct S₂).carrier := by
    rw [adjointSubmodule_tensorSubmodule, tensorProduct_def, tensorProduct_def,
      compSpan_tensorSubmodule, compSpan_tensorSubmodule]
    exact tensorSubmodule_mono h₁.compSpan_left_le h₂.compSpan_left_le
  have hR : compSpan (tensorSubmodule M₁ M₂)
      (compSpan (S₁.tensorProduct S₂).carrier (adjointSubmodule (tensorSubmodule M₁ M₂))) ≤
      (T₁.tensorProduct T₂).carrier := by
    rw [adjointSubmodule_tensorSubmodule, tensorProduct_def, tensorProduct_def,
      compSpan_tensorSubmodule, compSpan_tensorSubmodule]
    exact tensorSubmodule_mono h₁.compSpan_right_le h₂.compSpan_right_le
  exact ⟨h₁.1.tensorSubmodule h₂.1, h₁.2.1.tensorSubmodule h₂.2.1,
    fun _ hx _ hy _ ht ↦ hL (comp_mem_compSpan (adjoint_mem_adjointSubmodule hx)
      (comp_mem_compSpan ht hy)),
    fun _ hx _ hy _ hs ↦ hR (comp_mem_compSpan hx
      (comp_mem_compSpan hs (adjoint_mem_adjointSubmodule hy)))⟩
theorem TROEquiv.tensorProduct {S₁ : OperatorSubsystem (H₁ →L[ℂ] H₁)}
    {T₁ : OperatorSubsystem (K₁ →L[ℂ] K₁)} {S₂ : OperatorSubsystem (H₂ →L[ℂ] H₂)}
    {T₂ : OperatorSubsystem (K₂ →L[ℂ] K₂)} (h₁ : S₁.TROEquiv T₁) (h₂ : S₂.TROEquiv T₂) :
    (S₁.tensorProduct S₂).TROEquiv (T₁.tensorProduct T₂) :=
  let ⟨_, hM₁⟩ := h₁; let ⟨_, hM₂⟩ := h₂; ⟨_, hM₁.tensorProduct hM₂⟩

end TensorSubsystems

section SanityWitnesses

/-- The full operator algebras `B(H)` and `B(K)` on nontrivial finite-dimensional complex Hilbert
spaces are TRO-equivalent via `⊤ : Submodule ℂ (H →L[ℂ] K)`. -/
theorem troEquivBy_top {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] [Nontrivial H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] [Nontrivial K] :
    (⊤ : OperatorSubsystem (H →L[ℂ] H)).TROEquivBy (⊤ : OperatorSubsystem (K →L[ℂ] K)) ⊤ :=
  ⟨isTRO_top, isNonDegenerate_top, fun _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ _ _ ↦ trivial⟩

/-- Concrete non-degenerate intended-domain witness across unequal dimensions: `B(ℂ²)` and
`B(ℂ³)` are TRO-equivalent via `⊤ : Submodule ℂ (ℂ² →L[ℂ] ℂ³)`. -/
theorem troEquiv_top_finTwo_finThree :
    (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).TROEquiv
      (⊤ : OperatorSubsystem (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) :=
  ⟨⊤, troEquivBy_top⟩

end SanityWitnesses

end OperatorSubsystem
