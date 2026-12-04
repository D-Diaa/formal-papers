module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.Zero
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange


/-!
# Calderón Projectors and Agranovich–Dynin–Seeley Boundary Reduction

This module develops the operator-theoretic Calderón projector formalism, interior-boundary shear
decoupling, Fredholm index reduction, and the Agranovich–Dynin boundary index comparison formula for
coupled linear boundary-value operators on topological vector spaces and Banach spaces.

Given `L : E →L[𝕜] F`, a Cauchy trace `γ : E →L[𝕜] T`, and a boundary operator `B : T →L[𝕜] G`,
`boundaryValueOp L γ B : E →L[𝕜] F × G` sends `u ↦ (L u, B (γ u))`. For a Poisson reproducing
operator `K : T →L[𝕜] E` (`L ∘ K = 0` and `K (γ u) = u` on `ker L`), the Calderón projector
`calderonProjector γ K := γ ∘ K : T →L[𝕜] T` is an idempotent onto `(ker L).map γ`, topologically
complementary to `ker P = ker K`, with `ker L ≃L[𝕜] range P`. When `L ∘ R = id`, shear equivalences
`domainShearEquiv` and `codomainShearEquiv` conjugate `boundaryValueOp L γ B` to
`(id_F).prodMap ((B ∘ γ).domRestrict (ker L))`, reducing Fredholmness, bijectivity, unconditional
indices, and unique solvability to `calderonBoundaryOp γ K B : range P →L[𝕜] G` (or
`augmentedBoundaryOp P hP B : T →L[𝕜] G × ker P`), and yielding the Agranovich–Dynin index jump
formula `ind(𝒫_{L,γ,B₂}) - ind(𝒫_{L,γ,B₁}) = ind(M)` under compact boundary defect on `range P`.

## Main declarations

* `ContinuousLinearMap.boundaryValueOp`, `ContinuousLinearMap.IsPoissonOperator`,
  `ContinuousLinearMap.calderonProjector`, `ContinuousLinearMap.calderonBoundaryOp`.
* `ContinuousLinearMap.IsPoissonOperator.isIdempotentElem_calderonProjector`,
  `ContinuousLinearMap.IsPoissonOperator.range_calderonProjector_eq_map_ker`,
  `ContinuousLinearMap.IsPoissonOperator.ker_calderonProjector_eq_ker`,
  `ContinuousLinearMap.IsPoissonOperator.isTopCompl_range_ker_calderonProjector`,
  `ContinuousLinearMap.IsPoissonOperator.kerEquivCalderonRange`.
* `ContinuousLinearMap.domainShearEquiv`, `ContinuousLinearMap.codomainShearEquiv`,
  `ContinuousLinearMap.codomainShearEquiv_comp_boundaryValueOp_comp_domainShearEquiv`,
  `ContinuousLinearMap.isFredholm_boundaryValueOp_iff_domRestrict_ker`,
  `ContinuousLinearMap.bijective_boundaryValueOp_iff_domRestrict_ker`,
  `ContinuousLinearMap.index_boundaryValueOp_eq_domRestrict_ker`.
* `ContinuousLinearMap.isFredholm_boundaryValueOp_iff_calderonBoundaryOp`,
  `ContinuousLinearMap.index_boundaryValueOp_eq_calderonBoundaryOp`,
  `ContinuousLinearMap.bijective_boundaryValueOp_iff_calderonBoundaryOp`,
  `ContinuousLinearMap.existsUnique_boundaryValueOp_eq_of_calderonBoundaryEquiv`.
* `ContinuousLinearMap.augmentedBoundaryOp`, `ContinuousLinearMap.idempotentProdEquiv`,
  `ContinuousLinearMap.augmentedBoundaryOp_comp_idempotentProdEquiv`,
  `ContinuousLinearMap.isFredholm_boundaryValueOp_iff_augmentedBoundaryOp`,
  `ContinuousLinearMap.index_boundaryValueOp_eq_augmentedBoundaryOp`.
* `ContinuousLinearMap.isFredholm_boundaryValueOp_of_isCompactOperator_calderonBoundaryOp_sub`,
  `ContinuousLinearMap.index_boundaryValueOp_sub_eq_index_of_isCompactOperator`.
-/

public section

open Function Module Submodule

namespace ContinuousLinearMap

/-! ### Coupled boundary-value operator, Poisson reproducing operators, and Calderón projector -/

section Definitions

variable {𝕜 E F T G : Type*} [Semiring 𝕜]
  [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
  [TopologicalSpace T] [AddCommMonoid T] [Module 𝕜 T]
  [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G]

/-- The coupled interior-boundary operator `𝒫_{L, γ, B} : E →L[𝕜] F × G` sending `u` to
`(L u, B (γ u))`, where `L` is an interior operator, `γ` is a Cauchy trace operator, and `B` is a
boundary condition operator. -/
@[expose]
def boundaryValueOp (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) : E →L[𝕜] F × G :=
  L.prod (B.comp γ)

/-- Definitional expansion of `ContinuousLinearMap.boundaryValueOp`. -/
theorem boundaryValueOp_def (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    boundaryValueOp L γ B = L.prod (B.comp γ) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.boundaryValueOp`. -/
@[simp, grind =]
theorem boundaryValueOp_apply (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) (u : E) :
    boundaryValueOp L γ B u = (L u, B (γ u)) := rfl

/-- First (interior) component of `boundaryValueOp L γ B u`. -/
@[grind =]
theorem boundaryValueOp_fst (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) (u : E) :
    (boundaryValueOp L γ B u).1 = L u := rfl

/-- Second (boundary) component of `boundaryValueOp L γ B u`. -/
@[grind =]
theorem boundaryValueOp_snd (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) (u : E) :
    (boundaryValueOp L γ B u).2 = B (γ u) := rfl

/-- With zero boundary operator `B = 0`, `boundaryValueOp L γ 0` reduces to `inl ∘ L`. -/
@[simp]
theorem boundaryValueOp_zero_right (L : E →L[𝕜] F) (γ : E →L[𝕜] T) :
    boundaryValueOp L γ (0 : T →L[𝕜] G) = (inl 𝕜 F G).comp L := by ext u <;> simp

/-- Additivity of `boundaryValueOp L γ B` in the boundary operator `B`. -/
theorem boundaryValueOp_add_right [ContinuousAdd F] [ContinuousAdd G]
    (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B₁ B₂ : T →L[𝕜] G) :
    boundaryValueOp L γ (B₁ + B₂) =
      boundaryValueOp L γ B₁ + (inr 𝕜 F G).comp ((B₂ : T →L[𝕜] G).comp γ) := by ext u <;> simp

/-- Scalar multiplication of the boundary operator in `boundaryValueOp L γ (c • B)`. -/
theorem boundaryValueOp_smul_right {S : Type*} [Monoid S] [DistribMulAction S G]
    [SMulCommClass 𝕜 S G] [ContinuousConstSMul S G]
    (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (c : S) (B : T →L[𝕜] G) :
    boundaryValueOp L γ (c • B) = L.prod (c • (B.comp γ)) := by ext u <;> simp

/-- The kernel of `boundaryValueOp L γ B` consists of homogeneous interior solutions `u ∈ ker L`
whose Cauchy trace lies in `ker B`. -/
theorem ker_boundaryValueOp (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    LinearMap.ker (boundaryValueOp L γ B : E →ₗ[𝕜] F × G) =
      LinearMap.ker (L : E →ₗ[𝕜] F) ⊓ LinearMap.ker ((B.comp γ : E →L[𝕜] G) : E →ₗ[𝕜] G) :=
  ker_prod L (B.comp γ)

/-- Membership characterization of the kernel of `boundaryValueOp L γ B`. -/
theorem mem_ker_boundaryValueOp_iff (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (B : T →L[𝕜] G) (u : E) :
    u ∈ LinearMap.ker (boundaryValueOp L γ B : E →ₗ[𝕜] F × G) ↔ L u = 0 ∧ B (γ u) = 0 := by
  simp [ker_boundaryValueOp]

/-- A continuous linear map `K : T →L[𝕜] E` is a **Poisson reproducing operator** for `(L, γ)` if
every potential `K t` solves `L (K t) = 0` (`L ∘ K = 0`) and every homogeneous solution `u ∈ ker L`
is reconstructed from its Cauchy trace (`K (γ u) = u`). -/
@[expose]
def IsPoissonOperator (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (K : T →L[𝕜] E) : Prop :=
  L.comp K = 0 ∧ ∀ u : E, L u = 0 → K (γ u) = u

/-- Definitional expansion of `ContinuousLinearMap.IsPoissonOperator`. -/
theorem isPoissonOperator_def (L : E →L[𝕜] F) (γ : E →L[𝕜] T) (K : T →L[𝕜] E) :
    IsPoissonOperator L γ K = (L.comp K = 0 ∧ ∀ u : E, L u = 0 → K (γ u) = u) := rfl

/-- Equivalence characterization of `ContinuousLinearMap.IsPoissonOperator`. -/
theorem isPoissonOperator_iff {L : E →L[𝕜] F} {γ : E →L[𝕜] T} {K : T →L[𝕜] E} :
    IsPoissonOperator L γ K ↔ L.comp K = 0 ∧ ∀ u : E, L u = 0 → K (γ u) = u := Iff.rfl

/-- The **Calderón projector** `P_{γ, K} := γ ∘ K : T →L[𝕜] T` on the Cauchy trace space `T`
associated to a trace map `γ : E →L[𝕜] T` and a Poisson operator `K : T →L[𝕜] E`. -/
@[expose]
def calderonProjector (γ : E →L[𝕜] T) (K : T →L[𝕜] E) : T →L[𝕜] T := γ.comp K

/-- Definitional expansion of `ContinuousLinearMap.calderonProjector`. -/
theorem calderonProjector_def (γ : E →L[𝕜] T) (K : T →L[𝕜] E) :
    calderonProjector γ K = γ.comp K := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.calderonProjector`. -/
@[simp, grind =]
theorem calderonProjector_apply (γ : E →L[𝕜] T) (K : T →L[𝕜] E) (t : T) :
    calderonProjector γ K t = γ (K t) := rfl

/-- The restriction `B|_{range P} : range P →L[𝕜] G` of a boundary operator `B : T →L[𝕜] G` to the
range of the Calderón projector `P = γ ∘ K`. -/
@[expose]
def calderonBoundaryOp (γ : E →L[𝕜] T) (K : T →L[𝕜] E) (B : T →L[𝕜] G) :
    LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) →L[𝕜] G :=
  B.domRestrict (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T))

/-- Definitional expansion of `ContinuousLinearMap.calderonBoundaryOp`. -/
theorem calderonBoundaryOp_def (γ : E →L[𝕜] T) (K : T →L[𝕜] E) (B : T →L[𝕜] G) :
    calderonBoundaryOp γ K B =
      B.domRestrict (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.calderonBoundaryOp`. -/
@[simp, grind =]
theorem calderonBoundaryOp_apply (γ : E →L[𝕜] T) (K : T →L[𝕜] E) (B : T →L[𝕜] G)
    (y : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :
    calderonBoundaryOp γ K B y = B y := rfl

/-- The Calderón boundary restriction of the zero boundary operator vanishes. -/
@[simp]
theorem calderonBoundaryOp_zero (γ : E →L[𝕜] T) (K : T →L[𝕜] E) :
    calderonBoundaryOp γ K (0 : T →L[𝕜] G) = 0 := rfl

end Definitions

/-! ### Idempotence, Cauchy data range, and trace–Poisson equivalence -/

section CalderonProperties

section Semiring

variable {𝕜 E F T : Type*} [Semiring 𝕜]
  [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
  [TopologicalSpace T] [AddCommMonoid T] [Module 𝕜 T]
  {L : E →L[𝕜] F} {γ : E →L[𝕜] T} {K : T →L[𝕜] E}

namespace IsPoissonOperator

/-- Every potential `K t` produced by a Poisson operator satisfies `L (K t) = 0`. -/
theorem map_apply_eq_zero (hK : IsPoissonOperator L γ K) (t : T) : L (K t) = 0 := by
  simpa using DFunLike.congr_fun hK.1 t

/-- Every potential `K t` belongs to `ker L`. -/
theorem apply_mem_ker (hK : IsPoissonOperator L γ K) (t : T) :
    K t ∈ LinearMap.ker (L : E →ₗ[𝕜] F) :=
  LinearMap.mem_ker.mpr (hK.map_apply_eq_zero t)

/-- A Poisson operator reproduces homogeneous solutions (`L u = 0 → K (γ u) = u`). -/
theorem reproduce (hK : IsPoissonOperator L γ K) {u : E} (hu : L u = 0) : K (γ u) = u := hK.2 u hu

/-- Precomposing a Poisson operator `K` with `P = γ ∘ K` yields `K ∘ P = K`. -/
theorem comp_calderonProjector (hK : IsPoissonOperator L γ K) :
    K.comp (calderonProjector γ K) = K :=
  ext fun t ↦ hK.reproduce (hK.map_apply_eq_zero t)

/-- Pointwise form of `comp_calderonProjector`: `K (calderonProjector γ K t) = K t`. -/
theorem apply_calderonProjector (hK : IsPoissonOperator L γ K) (t : T) :
    K (calderonProjector γ K t) = K t :=
  DFunLike.congr_fun hK.comp_calderonProjector t

/-- Reproducing identity `K (γ (K t)) = K t` for a Poisson operator `K`. -/
theorem apply_trace_apply (hK : IsPoissonOperator L γ K) (t : T) : K (γ (K t)) = K t :=
  hK.apply_calderonProjector t

/-- The Calderón projector `P = γ ∘ K` of a Poisson operator is idempotent (`P * P = P`). -/
theorem isIdempotentElem_calderonProjector (hK : IsPoissonOperator L γ K) :
    _root_.IsIdempotentElem (calderonProjector γ K) := by
  ext t; simpa [calderonProjector_def] using congrArg γ (hK.apply_calderonProjector t)

/-- Composition idempotence `P ∘ P = P` for the Calderón projector `P = calderonProjector γ K`. -/
theorem calderonProjector_comp_self (hK : IsPoissonOperator L γ K) :
    (calderonProjector γ K).comp (calderonProjector γ K) = calderonProjector γ K :=
  hK.isIdempotentElem_calderonProjector.eq

/-- Pointwise idempotence `P (P t) = P t` of the Calderón projector `P = γ ∘ K`. -/
theorem calderonProjector_idem (hK : IsPoissonOperator L γ K) (t : T) :
    calderonProjector γ K (calderonProjector γ K t) = calderonProjector γ K t :=
  DFunLike.congr_fun hK.calderonProjector_comp_self t

/-- For `u ∈ ker L`, the Cauchy trace `γ u` lies in the range of the Calderón projector. -/
theorem trace_mem_range_calderonProjector (hK : IsPoissonOperator L γ K)
    (u : LinearMap.ker (L : E →ₗ[𝕜] F)) :
    γ u ∈ LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) :=
  ⟨γ u, congrArg γ (hK.reproduce u.2)⟩

/-- The range of the Calderón projector `P = γ ∘ K` equals the Cauchy data subspace `γ(ker L)`. -/
theorem range_calderonProjector_eq_map_ker (hK : IsPoissonOperator L γ K) :
    LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) =
      (LinearMap.ker (L : E →ₗ[𝕜] F)).map (γ : E →ₗ[𝕜] T) := by
  ext t
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ ⟨K s, hK.apply_mem_ker s, rfl⟩,
    fun ⟨u, hu, hut⟩ ↦ hut ▸ hK.trace_mem_range_calderonProjector ⟨u, hu⟩⟩

/-- A trace `t : T` belongs to the range of the Calderón projector if and only if `P t = t`. -/
theorem mem_range_calderonProjector_iff (hK : IsPoissonOperator L γ K) {t : T} :
    t ∈ LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) ↔ calderonProjector γ K t = t :=
  LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hK.isIdempotentElem_calderonProjector)

/-- The kernel of the Calderón projector `P = γ ∘ K` coincides with the kernel of `K`. -/
theorem ker_calderonProjector_eq_ker (hK : IsPoissonOperator L γ K) :
    LinearMap.ker (calderonProjector γ K : T →ₗ[𝕜] T) = LinearMap.ker (K : T →ₗ[𝕜] E) := by
  ext t; simp only [LinearMap.mem_ker, coe_coe]
  exact ⟨fun ht ↦ by rw [← hK.apply_calderonProjector t, ht, map_zero],
    fun ht ↦ by simp [calderonProjector_apply, ht]⟩

/-- The restricted Cauchy trace map `ker L →L[𝕜] range P` and the restricted Poisson operator
`range P →L[𝕜] ker L` are mutually inverse continuous linear equivalences. -/
@[expose]
def kerEquivCalderonRange (hK : IsPoissonOperator L γ K) :
    LinearMap.ker (L : E →ₗ[𝕜] F) ≃L[𝕜] LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) :=
  ContinuousLinearEquiv.equivOfInverse
    ((γ.domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F))).codRestrict
      (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) hK.trace_mem_range_calderonProjector)
    ((K.domRestrict (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T))).codRestrict
      (LinearMap.ker (L : E →ₗ[𝕜] F)) fun y ↦ hK.apply_mem_ker y)
    (fun u ↦ Subtype.ext (hK.reproduce u.2))
    (fun y ↦ Subtype.ext (hK.mem_range_calderonProjector_iff.mp y.2))

/-- Underlying trace value of `hK.kerEquivCalderonRange u`. -/
@[simp]
theorem coe_kerEquivCalderonRange_apply (hK : IsPoissonOperator L γ K)
    (u : LinearMap.ker (L : E →ₗ[𝕜] F)) : (hK.kerEquivCalderonRange u : T) = γ u := rfl

/-- Subtype-level evaluation of `hK.kerEquivCalderonRange`. -/
theorem kerEquivCalderonRange_apply (hK : IsPoissonOperator L γ K)
    (u : LinearMap.ker (L : E →ₗ[𝕜] F)) :
    hK.kerEquivCalderonRange u = ⟨γ u, hK.trace_mem_range_calderonProjector u⟩ := rfl

/-- Underlying interior solution value of `hK.kerEquivCalderonRange.symm y`. -/
@[simp]
theorem coe_kerEquivCalderonRange_symm_apply (hK : IsPoissonOperator L γ K)
    (y : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :
    (hK.kerEquivCalderonRange.symm y : E) = K y := rfl

/-- Subtype-level evaluation of `hK.kerEquivCalderonRange.symm`. -/
theorem kerEquivCalderonRange_symm_apply (hK : IsPoissonOperator L γ K)
    (y : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :
    hK.kerEquivCalderonRange.symm y = ⟨K y, hK.apply_mem_ker y⟩ := rfl

/-- Restricting `B ∘ γ` to `ker L` factors as `calderonBoundaryOp γ K B` composed with
`kerEquivCalderonRange`. -/
theorem domRestrict_ker_eq_calderonBoundaryOp_comp {G : Type*}
    [TopologicalSpace G] [AddCommMonoid G] [Module 𝕜 G]
    (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    (B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F)) =
      (calderonBoundaryOp γ K B).comp
        (hK.kerEquivCalderonRange : LinearMap.ker (L : E →ₗ[𝕜] F) →L[𝕜]
          LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :=
  ext fun _ ↦ rfl

end IsPoissonOperator

end Semiring

section Ring

variable {𝕜 E F T : Type*} [Ring 𝕜]
  [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
  [TopologicalSpace T] [AddCommGroup T] [Module 𝕜 T]
  {L : E →L[𝕜] F} {γ : E →L[𝕜] T} {K : T →L[𝕜] E}

/-- For any Poisson operator `K`, `range P` and `ker P` form a topological direct sum
`T = range P ⊕ ker P` (and `IsTopCompl (ker P) (range P)` under `[ContinuousSub T]`). -/
theorem IsPoissonOperator.isTopCompl_range_ker_calderonProjector (hK : IsPoissonOperator L γ K) :
    Submodule.IsTopCompl (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T))
      (LinearMap.ker (calderonProjector γ K : T →ₗ[𝕜] T)) :=
  ContinuousLinearMap.IsIdempotentElem.isTopCompl hK.isIdempotentElem_calderonProjector

/-- Under `[ContinuousSub T]`, `ker P` and `range P` are topologically complementary in `T`. -/
theorem IsPoissonOperator.isTopCompl_ker_range_calderonProjector [ContinuousSub T]
    (hK : IsPoissonOperator L γ K) :
    Submodule.IsTopCompl (LinearMap.ker (calderonProjector γ K : T →ₗ[𝕜] T))
      (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :=
  hK.isTopCompl_range_ker_calderonProjector.symm

end Ring

end CalderonProperties

/-! ### Interior-boundary shear decoupling and Seeley Fredholm reduction -/

private theorem index_id_prodMap_eq {R E₁ E₂ F₂ : Type*} [Ring R]
    [AddCommGroup E₁] [Module R E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module R E₂] [TopologicalSpace E₂]
    [AddCommGroup F₂] [Module R F₂] [TopologicalSpace F₂] (S : E₂ →L[R] F₂) :
    ((ContinuousLinearMap.id R E₁).prodMap S).index = S.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, coe_prodMap, coe_id,
    LinearMap.ker_prodMap, LinearMap.range_prodMap, LinearMap.ker_id, LinearMap.range_id]
  rw [((Submodule.prodEquiv _ _).trans LinearEquiv.uniqueProd).finrank_eq,
    ((Submodule.quotientProdEquiv _ _).trans LinearEquiv.uniqueProd).finrank_eq]

private theorem index_prodMap_id_eq {R E₁ F₁ E₂ : Type*} [Ring R]
    [AddCommGroup E₁] [Module R E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module R F₁] [TopologicalSpace F₁]
    [AddCommGroup E₂] [Module R E₂] [TopologicalSpace E₂] (S : E₁ →L[R] F₁) :
    (S.prodMap (ContinuousLinearMap.id R E₂)).index = S.index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, coe_prodMap, coe_id,
    LinearMap.ker_prodMap, LinearMap.range_prodMap, LinearMap.ker_id, LinearMap.range_id]
  rw [((Submodule.prodEquiv _ _).trans LinearEquiv.prodUnique).finrank_eq,
    ((Submodule.quotientProdEquiv _ _).trans LinearEquiv.prodUnique).finrank_eq]

section ShearReduction

section Ring

variable {𝕜 E F T G : Type*} [Ring 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace T] [AddCommGroup T] [Module 𝕜 T]
  [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G]

/-- Right-inverse characterization `L ∘ R = id_F ↔ Function.RightInverse R L`. -/
theorem comp_eq_id_iff_rightInverse (L : E →L[𝕜] F) (R : F →L[𝕜] E) :
    L.comp R = ContinuousLinearMap.id 𝕜 F ↔ Function.RightInverse R L :=
  ⟨fun h f ↦ DFunLike.congr_fun h f, fun h ↦ ext h⟩

private theorem sub_rightInverse_mem_ker {L : E →L[𝕜] F} {R : F →L[𝕜] E}
    (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) (u : E) :
    u - R (L u) ∈ LinearMap.ker (L : E →ₗ[𝕜] F) := by
  rw [LinearMap.mem_ker, coe_coe, map_sub, (comp_eq_id_iff_rightInverse L R).mp hR (L u), sub_self]

/-- The interior domain shear equivalence `Ψ_R : F × ker L ≃L[𝕜] E` associated to a right inverse
`R` of `L`, sending `(f, z) ↦ R f + z` with inverse `u ↦ (L u, u - R (L u))`. -/
@[expose]
def domainShearEquiv [IsTopologicalAddGroup E] (L : E →L[𝕜] F) (R : F →L[𝕜] E)
    (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) :
    (F × LinearMap.ker (L : E →ₗ[𝕜] F)) ≃L[𝕜] E :=
  (ContinuousLinearEquiv.equivOfRightInverse L R ((comp_eq_id_iff_rightInverse L R).mp hR)).symm

/-- Pointwise evaluation of `ContinuousLinearMap.domainShearEquiv`. -/
@[simp]
theorem domainShearEquiv_apply [IsTopologicalAddGroup E] (L : E →L[𝕜] F) (R : F →L[𝕜] E)
    (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) (p : F × LinearMap.ker (L : E →ₗ[𝕜] F)) :
    domainShearEquiv L R hR p = R p.1 + p.2 := rfl

/-- First (interior image) component of `(domainShearEquiv L R hR).symm u`. -/
@[simp]
theorem domainShearEquiv_symm_apply_fst [IsTopologicalAddGroup E] (L : E →L[𝕜] F) (R : F →L[𝕜] E)
    (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) (u : E) :
    ((domainShearEquiv L R hR).symm u).1 = L u := rfl

/-- Underlying value of the second (`ker L`) component of `(domainShearEquiv L R hR).symm u`. -/
@[simp]
theorem coe_domainShearEquiv_symm_apply_snd [IsTopologicalAddGroup E] (L : E →L[𝕜] F)
    (R : F →L[𝕜] E) (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) (u : E) :
    (((domainShearEquiv L R hR).symm u).2 : E) = u - R (L u) := rfl

/-- Pointwise evaluation of `(domainShearEquiv L R hR).symm`. -/
theorem domainShearEquiv_symm_apply [IsTopologicalAddGroup E] (L : E →L[𝕜] F) (R : F →L[𝕜] E)
    (hR : L.comp R = ContinuousLinearMap.id 𝕜 F) (u : E) :
    (domainShearEquiv L R hR).symm u =
      (L u, ⟨u - R (L u), by
        rw [LinearMap.mem_ker, coe_coe, map_sub, (comp_eq_id_iff_rightInverse L R).mp hR (L u),
          sub_self]⟩) := rfl

/-- The target shear equivalence `Θ_{R, γ, B} : F × G ≃L[𝕜] F × G` sending `(f, g)` to
`(f, g - B (γ (R f)))`, with inverse `(f, g') ↦ (f, g' + B (γ (R f)))`. -/
@[expose]
def codomainShearEquiv [IsTopologicalAddGroup G] (R : F →L[𝕜] E) (γ : E →L[𝕜] T)
    (B : T →L[𝕜] G) : (F × G) ≃L[𝕜] F × G :=
  ((ContinuousLinearEquiv.refl 𝕜 F).skewProd (ContinuousLinearEquiv.refl 𝕜 G)
    (B.comp (γ.comp R))).symm

/-- Pointwise evaluation of `ContinuousLinearMap.codomainShearEquiv`. -/
@[simp]
theorem codomainShearEquiv_apply [IsTopologicalAddGroup G] (R : F →L[𝕜] E) (γ : E →L[𝕜] T)
    (B : T →L[𝕜] G) (p : F × G) :
    codomainShearEquiv R γ B p = (p.1, p.2 - B (γ (R p.1))) := rfl

/-- Pointwise evaluation of `(ContinuousLinearMap.codomainShearEquiv R γ B).symm`. -/
@[simp]
theorem codomainShearEquiv_symm_apply [IsTopologicalAddGroup G] (R : F →L[𝕜] E) (γ : E →L[𝕜] T)
    (B : T →L[𝕜] G) (p : F × G) :
    (codomainShearEquiv R γ B).symm p = (p.1, p.2 + B (γ (R p.1))) := rfl

/-- **Interior-boundary shear block diagonalization**: when `L ∘ R = id_F`, conjugating
`boundaryValueOp L γ B` by `domainShearEquiv L R hR` and `codomainShearEquiv R γ B` decouples it
into `id_F × (B ∘ γ)|_{ker L}`. -/
theorem codomainShearEquiv_comp_boundaryValueOp_comp_domainShearEquiv
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    (L : E →L[𝕜] F) (R : F →L[𝕜] E) (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    (codomainShearEquiv R γ B : (F × G) →L[𝕜] F × G).comp
        ((boundaryValueOp L γ B).comp
          (domainShearEquiv L R hR : (F × LinearMap.ker (L : E →ₗ[𝕜] F)) →L[𝕜] E)) =
      (ContinuousLinearMap.id 𝕜 F).prodMap
        ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F))) := by
  have hRf := (comp_eq_id_iff_rightInverse L R).mp hR
  refine ext fun ⟨f, z⟩ ↦ Prod.ext ?_ ?_
  · have hz : L z = 0 := z.2
    simp [hRf f, hz]
  · change (B (γ (R f + z)) - B (γ (R (L (R f + z))))) = B (γ z)
    have hz : L z = 0 := z.2
    rw [map_add L, hRf f, hz, add_zero, map_add γ, map_add B]; abel

/-- **Seeley bijectivity reduction to `ker L`**: when `L` admits a continuous linear right inverse
`R`, `boundaryValueOp L γ B` is bijective if and only if `(B ∘ γ)|_{ker L}` is bijective. -/
theorem bijective_boundaryValueOp_iff_domRestrict_ker
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    Function.Bijective (boundaryValueOp L γ B) ↔
      Function.Bijective ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F))) := by
  have hconj := codomainShearEquiv_comp_boundaryValueOp_comp_domainShearEquiv L R hR γ B
  have hbij_lhs :
      Function.Bijective
        ((codomainShearEquiv R γ B : (F × G) →L[𝕜] F × G).comp
          ((boundaryValueOp L γ B).comp
            (domainShearEquiv L R hR : (F × LinearMap.ker (L : E →ₗ[𝕜] F)) →L[𝕜] E))) ↔
        Function.Bijective (boundaryValueOp L γ B) := by
    change Function.Bijective
        (((codomainShearEquiv R γ B) ∘ (boundaryValueOp L γ B)) ∘ (domainShearEquiv L R hR)) ↔ _
    rw [(domainShearEquiv L R hR).bijective.of_comp_iff,
      (codomainShearEquiv R γ B).bijective.of_comp_iff']
  rw [← hbij_lhs, hconj]
  change Function.Bijective (Prod.map id ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F)))) ↔
    _
  refine ⟨fun h ↦ ⟨fun z₁ z₂ hz ↦ ?_, fun g ↦ ?_⟩, fun h ↦ Function.bijective_id.prodMap h⟩
  · exact (Prod.mk.inj (h.1 (a₁ := (0, z₁)) (a₂ := (0, z₂)) (by simpa using hz))).2
  · obtain ⟨⟨_, z⟩, hz⟩ := h.2 (0, g); exact ⟨z, congrArg Prod.snd hz⟩

/-- **Unconditional algebraic index reduction to `ker L`**: when `L` admits a continuous linear
right inverse `R`, `(boundaryValueOp L γ B).index = ((B ∘ γ)|_{ker L}).index` over any ring `𝕜`. -/
theorem index_boundaryValueOp_eq_domRestrict_ker
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    (boundaryValueOp L γ B).index =
      ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F))).index := by
  have hconj :=
    congrArg index (codomainShearEquiv_comp_boundaryValueOp_comp_domainShearEquiv L R hR γ B)
  rwa [index_equiv_comp, index_comp_equiv, index_id_prodMap_eq] at hconj

/-- **Unconditional Calderón index reduction**: under a right inverse `R` for `L` and a Poisson
operator `K` for `(L, γ)`, `(boundaryValueOp L γ B).index = (calderonBoundaryOp γ K B).index`. -/
theorem index_boundaryValueOp_eq_calderonBoundaryOp
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    (boundaryValueOp L γ B).index = (calderonBoundaryOp γ K B).index := by
  rw [index_boundaryValueOp_eq_domRestrict_ker hR γ B,
    hK.domRestrict_ker_eq_calderonBoundaryOp_comp B, index_comp_equiv]

/-- **Calderón bijectivity reduction**: under a right inverse `R` for `L` and a Poisson operator
`K` for `(L, γ)`, `boundaryValueOp L γ B` is bijective iff `calderonBoundaryOp γ K B` is. -/
theorem bijective_boundaryValueOp_iff_calderonBoundaryOp
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    Function.Bijective (boundaryValueOp L γ B) ↔
      Function.Bijective (calderonBoundaryOp γ K B) := by
  rw [bijective_boundaryValueOp_iff_domRestrict_ker hR γ B,
    hK.domRestrict_ker_eq_calderonBoundaryOp_comp B]
  exact hK.kerEquivCalderonRange.bijective.of_comp_iff (calderonBoundaryOp γ K B)

/-- **Green–Poisson unique solution formula**: when `L ∘ R = id_F`, `K` is a Poisson operator for
`(L, γ)`, and `eB : range P ≃L[𝕜] G` lifts `calderonBoundaryOp γ K B`, for every `(f, g) : F × G`
there exists a unique `u : E` solving `boundaryValueOp L γ B u = (f, g)`, given explicitly by
`u = R f + K (eB.symm (g - B (γ (R f))))`. -/
theorem existsUnique_boundaryValueOp_eq_of_calderonBoundaryEquiv
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) {B : T →L[𝕜] G}
    (eB : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) ≃L[𝕜] G)
    (heB : (eB : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) →L[𝕜] G) =
      calderonBoundaryOp γ K B) (fg : F × G) :
    (∃! u : E, boundaryValueOp L γ B u = fg) ∧
      (∀ u : E, boundaryValueOp L γ B u = fg ↔
        u = R fg.1 + K (eB.symm (fg.2 - B (γ (R fg.1))))) := by
  have hsol : ∀ u : E, boundaryValueOp L γ B u = fg ↔
      u = R fg.1 + K (eB.symm (fg.2 - B (γ (R fg.1)))) := fun u ↦ by
    constructor
    · intro hu
      have hLu : L u = fg.1 := congrArg Prod.fst hu
      have hBu : B (γ u) = fg.2 := congrArg Prod.snd hu
      set z : LinearMap.ker (L : E →ₗ[𝕜] F) := ⟨u - R fg.1, hLu ▸ sub_rightInverse_mem_ker hR u⟩
      have hu_decomp : u = R fg.1 + z := by simp [z]
      set y : LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) :=
        ⟨γ z, hK.trace_mem_range_calderonProjector z⟩
      have heBy : eB y = fg.2 - B (γ (R fg.1)) := by
        have hBy : eB y = B (γ z) := DFunLike.congr_fun heB y
        rw [hBy]
        change B (γ (u - R fg.1)) = fg.2 - B (γ (R fg.1)); rw [map_sub, map_sub, hBu]
      have hy_eq : y = eB.symm (fg.2 - B (γ (R fg.1))) := by rw [← heBy, eB.symm_apply_apply]
      have hKy : K y = z := hK.reproduce z.2
      rw [hu_decomp, ← hKy, hy_eq]
    · rintro rfl
      set y := eB.symm (fg.2 - B (γ (R fg.1)))
      have hγKy : γ (K y) = y := hK.mem_range_calderonProjector_iff.mp y.2
      have hBy : B y = eB y := (DFunLike.congr_fun heB y).symm
      refine Prod.ext
        (by simp [(comp_eq_id_iff_rightInverse L R).mp hR fg.1, hK.map_apply_eq_zero y]) ?_
      change B (γ (R fg.1 + K y)) = fg.2
      rw [map_add, map_add, hγKy, hBy]
      simp only [y, ContinuousLinearEquiv.apply_symm_apply]; abel
  exact ⟨⟨R fg.1 + K (eB.symm (fg.2 - B (γ (R fg.1)))), (hsol _).mpr rfl,
    fun u hu ↦ (hsol u).mp hu⟩, hsol⟩

end Ring

section NormedField

variable {𝕜 E F T G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
  [TopologicalSpace T] [AddCommGroup T] [Module 𝕜 T]
  [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G] [IsTopologicalAddGroup G]

/-- **Seeley Fredholm reduction to `ker L`**: over any nontrivially normed field, when `L` admits a
continuous linear right inverse `R`, `boundaryValueOp L γ B` is Fredholm if and only if
`(B ∘ γ)|_{ker L}` is Fredholm. -/
theorem isFredholm_boundaryValueOp_iff_domRestrict_ker
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    (γ : E →L[𝕜] T) (B : T →L[𝕜] G) :
    IsFredholm (boundaryValueOp L γ B) ↔
      IsFredholm ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F))) := by
  have hconj :
      (codomainShearEquiv R γ B : (F × G) →L[𝕜] F × G).comp (boundaryValueOp L γ B) =
        ((ContinuousLinearMap.id 𝕜 F).prodMap
          ((B.comp γ).domRestrict (LinearMap.ker (L : E →ₗ[𝕜] F)))).comp
          ((domainShearEquiv L R hR).symm : E →L[𝕜] F × LinearMap.ker (L : E →ₗ[𝕜] F)) := by
    rw [← codomainShearEquiv_comp_boundaryValueOp_comp_domainShearEquiv L R hR γ B]; ext u <;> simp
  rw [isFredholm_iff_of_comp_eq (domainShearEquiv L R hR).symm (codomainShearEquiv R γ B) hconj,
    isFredholm_prodMap_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨IsFredholm.id, h⟩⟩

/-- **Calderón Fredholm reduction**: when `L` admits a right inverse `R` and `K` is a Poisson
operator for `(L, γ)`, `boundaryValueOp L γ B` is Fredholm iff `calderonBoundaryOp γ K B` is
Fredholm. -/
theorem isFredholm_boundaryValueOp_iff_calderonBoundaryOp
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    IsFredholm (boundaryValueOp L γ B) ↔ IsFredholm (calderonBoundaryOp γ K B) := by
  rw [isFredholm_boundaryValueOp_iff_domRestrict_ker hR γ B,
    hK.domRestrict_ker_eq_calderonBoundaryOp_comp B]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv hK.kerEquivCalderonRange⟩
  have h' := h.comp_equiv hK.kerEquivCalderonRange.symm
  rwa [comp_assoc, ContinuousLinearEquiv.coe_comp_coe_symm, comp_id] at h'

end NormedField

end ShearReduction

/-! ### Augmented trace-space boundary operator -/

section AugmentedBoundaryOp

section Ring

variable {𝕜 E F T G : Type*} [Ring 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
  [TopologicalSpace T] [AddCommGroup T] [Module 𝕜 T]
  [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G]

variable [IsTopologicalAddGroup T]

/-- The **augmented trace-space boundary operator** `B̃_P : T →L[𝕜] G × ker P` associated to an
idempotent `P : T →L[𝕜] T` and `B : T →L[𝕜] G`, sending `t ↦ (B (P t), t - P t)`. -/
@[expose]
def augmentedBoundaryOp (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    T →L[𝕜] G × LinearMap.ker (P : T →ₗ[𝕜] T) :=
  (B.comp P).prod (((ContinuousLinearMap.id 𝕜 T) - P).codRestrict (LinearMap.ker (P : T →ₗ[𝕜] T))
    fun t ↦ by
      have hPt : P (P t) = P t := DFunLike.congr_fun hP.eq t
      simp [hPt])

/-- Definitional expansion of `ContinuousLinearMap.augmentedBoundaryOp`. -/
theorem augmentedBoundaryOp_def (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    augmentedBoundaryOp P hP B =
      (B.comp P).prod
        (((ContinuousLinearMap.id 𝕜 T) - P).codRestrict (LinearMap.ker (P : T →ₗ[𝕜] T)) fun t ↦ by
          have hPt : P (P t) = P t := DFunLike.congr_fun hP.eq t
          simp [hPt]) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.augmentedBoundaryOp`. -/
theorem augmentedBoundaryOp_apply (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (B : T →L[𝕜] G) (t : T) :
    augmentedBoundaryOp P hP B t =
      (B (P t), ⟨t - P t, by
        have hPt : P (P t) = P t := DFunLike.congr_fun hP.eq t
        simp [hPt]⟩) := rfl

/-- First (boundary value on `P t`) component of `augmentedBoundaryOp P hP B t`. -/
@[simp, grind =]
theorem augmentedBoundaryOp_fst (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (B : T →L[𝕜] G) (t : T) :
    (augmentedBoundaryOp P hP B t).1 = B (P t) := rfl

/-- Underlying value of the second (`ker P`) component of `augmentedBoundaryOp P hP B t`. -/
@[simp, grind =]
theorem coe_augmentedBoundaryOp_snd (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (B : T →L[𝕜] G) (t : T) :
    ((augmentedBoundaryOp P hP B t).2 : T) = t - P t := rfl

/-- Direct-sum continuous linear equivalence `Δ_P : range P × ker P ≃L[𝕜] T` induced by an
idempotent `P : T →L[𝕜] T`, sending `(y, z) ↦ y + z` with inverse `t ↦ (P t, t - P t)`. -/
@[expose]
def idempotentProdEquiv (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P) :
    (LinearMap.range (P : T →ₗ[𝕜] T) × LinearMap.ker (P : T →ₗ[𝕜] T)) ≃L[𝕜] T :=
  ContinuousLinearEquiv.equivOfInverse
    ((LinearMap.range (P : T →ₗ[𝕜] T)).subtypeL.coprod (LinearMap.ker (P : T →ₗ[𝕜] T)).subtypeL)
    (P.rangeRestrict.prod
      (((ContinuousLinearMap.id 𝕜 T) - P).codRestrict (LinearMap.ker (P : T →ₗ[𝕜] T)) fun t ↦ by
        have hPt : P (P t) = P t := DFunLike.congr_fun hP.eq t
        simp [hPt]))
    (fun ⟨y, z⟩ ↦ by
      have hy : P y = y := ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP y
      have hz : P z = 0 := z.2
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change P ((y : T) + z) = y; rw [map_add, hy, hz, add_zero]
      · change ((y : T) + z) - P ((y : T) + z) = z
        rw [map_add, hy, hz, add_zero, add_sub_cancel_left])
    (fun t ↦ by change P t + (t - P t) = t; abel)

/-- Pointwise evaluation of `ContinuousLinearMap.idempotentProdEquiv`. -/
@[simp]
theorem idempotentProdEquiv_apply (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (yz : LinearMap.range (P : T →ₗ[𝕜] T) × LinearMap.ker (P : T →ₗ[𝕜] T)) :
    idempotentProdEquiv P hP yz = (yz.1 : T) + yz.2 := rfl

/-- Underlying value of the first (`range P`) component of `(idempotentProdEquiv P hP).symm t`. -/
@[simp]
theorem coe_idempotentProdEquiv_symm_apply_fst (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (t : T) : (((idempotentProdEquiv P hP).symm t).1 : T) = P t := rfl

/-- Underlying value of the second (`ker P`) component of `(idempotentProdEquiv P hP).symm t`. -/
@[simp]
theorem coe_idempotentProdEquiv_symm_apply_snd (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P)
    (t : T) : (((idempotentProdEquiv P hP).symm t).2 : T) = t - P t := rfl

/-- Precomposing `augmentedBoundaryOp P hP B` with `idempotentProdEquiv P hP` block-diagonalizes it
into `B|_{range P} × id_{ker P}`. -/
theorem augmentedBoundaryOp_comp_idempotentProdEquiv (P : T →L[𝕜] T)
    (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    (augmentedBoundaryOp P hP B).comp
        (idempotentProdEquiv P hP :
          (LinearMap.range (P : T →ₗ[𝕜] T) × LinearMap.ker (P : T →ₗ[𝕜] T)) →L[𝕜] T) =
      (B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))).prodMap
        (ContinuousLinearMap.id 𝕜 (LinearMap.ker (P : T →ₗ[𝕜] T))) := by
  refine ext fun ⟨y, z⟩ ↦ Prod.ext ?_ (Subtype.ext ?_)
  · have hy : P y = y := ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP y
    have hz : P z = 0 := z.2
    change B (P ((y : T) + z)) = B y; rw [map_add, hy, hz, add_zero]
  · have hy : P y = y := ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP y
    have hz : P z = 0 := z.2
    change ((y : T) + z) - P ((y : T) + z) = z; rw [map_add, hy, hz, add_zero, add_sub_cancel_left]

/-- The algebraic index of `augmentedBoundaryOp P hP B` coincides unconditionally with the index of
`B|_{range P}`. -/
theorem index_augmentedBoundaryOp_eq_domRestrict_range (P : T →L[𝕜] T)
    (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    (augmentedBoundaryOp P hP B).index =
      (B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))).index := by
  have hconj := congrArg index (augmentedBoundaryOp_comp_idempotentProdEquiv P hP B)
  rwa [index_comp_equiv, index_prodMap_id_eq] at hconj

/-- Bijectivity of `augmentedBoundaryOp P hP B` is equivalent to bijectivity of `B|_{range P}`. -/
theorem bijective_augmentedBoundaryOp_iff_domRestrict_range (P : T →L[𝕜] T)
    (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    Function.Bijective (augmentedBoundaryOp P hP B) ↔
      Function.Bijective (B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))) := by
  have hconj := augmentedBoundaryOp_comp_idempotentProdEquiv P hP B
  have hbij :
      Function.Bijective
        ((augmentedBoundaryOp P hP B).comp
          (idempotentProdEquiv P hP :
            (LinearMap.range (P : T →ₗ[𝕜] T) × LinearMap.ker (P : T →ₗ[𝕜] T)) →L[𝕜] T)) ↔
        Function.Bijective (augmentedBoundaryOp P hP B) :=
    (idempotentProdEquiv P hP).bijective.of_comp_iff (augmentedBoundaryOp P hP B)
  rw [← hbij, hconj]
  change Function.Bijective
      (Prod.map (B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))) id) ↔ _
  refine ⟨fun h ↦ ⟨fun y₁ y₂ hy ↦ ?_, fun g ↦ ?_⟩, fun h ↦ h.prodMap Function.bijective_id⟩
  · exact (Prod.mk.inj (h.1 (a₁ := (y₁, 0)) (a₂ := (y₂, 0)) (by simpa using hy))).1
  · obtain ⟨⟨y, _⟩, hy⟩ := h.2 (g, 0); exact ⟨y, congrArg Prod.fst hy⟩

/-- **Unconditional index equality with the augmented Calderón operator**: when `L ∘ R = id_F` and
`K` is a Poisson operator for `(L, γ)`, `(boundaryValueOp L γ B).index` equals
`(augmentedBoundaryOp (calderonProjector γ K) hP B).index`. -/
theorem index_boundaryValueOp_eq_augmentedBoundaryOp
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    (boundaryValueOp L γ B).index =
      (augmentedBoundaryOp (calderonProjector γ K)
        hK.isIdempotentElem_calderonProjector B).index := by
  rw [index_boundaryValueOp_eq_calderonBoundaryOp hR hK B,
    index_augmentedBoundaryOp_eq_domRestrict_range, calderonBoundaryOp_def]

end Ring

section NormedField

variable {𝕜 E F T G : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F] [IsTopologicalAddGroup F]
  [TopologicalSpace T] [AddCommGroup T] [Module 𝕜 T] [IsTopologicalAddGroup T]
  [TopologicalSpace G] [AddCommGroup G] [Module 𝕜 G]

/-- `augmentedBoundaryOp P hP B` is Fredholm if and only if `B|_{range P}` is Fredholm. -/
theorem isFredholm_augmentedBoundaryOp_iff_domRestrict_range
    (P : T →L[𝕜] T) (hP : _root_.IsIdempotentElem P) (B : T →L[𝕜] G) :
    IsFredholm (augmentedBoundaryOp P hP B) ↔
      IsFredholm (B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))) := by
  have hconj :
      (ContinuousLinearEquiv.refl 𝕜 (G × LinearMap.ker (P : T →ₗ[𝕜] T)) :
          (G × LinearMap.ker (P : T →ₗ[𝕜] T)) →L[𝕜] G × LinearMap.ker (P : T →ₗ[𝕜] T)).comp
          (augmentedBoundaryOp P hP B) =
        ((B.domRestrict (LinearMap.range (P : T →ₗ[𝕜] T))).prodMap
          (ContinuousLinearMap.id 𝕜 (LinearMap.ker (P : T →ₗ[𝕜] T)))).comp
          ((idempotentProdEquiv P hP).symm :
            T →L[𝕜] LinearMap.range (P : T →ₗ[𝕜] T) × LinearMap.ker (P : T →ₗ[𝕜] T)) := by
    rw [← augmentedBoundaryOp_comp_idempotentProdEquiv P hP B]; ext t <;> simp
  rw [isFredholm_iff_of_comp_eq (idempotentProdEquiv P hP).symm (.refl 𝕜 _) hconj,
    isFredholm_prodMap_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, IsFredholm.id⟩⟩

/-- **Fredholm equivalence with the augmented Calderón boundary operator**: when `L ∘ R = id_F` and
`K` is a Poisson operator for `(L, γ)`, `boundaryValueOp L γ B` is Fredholm if and only if
`augmentedBoundaryOp (calderonProjector γ K) hP B` is Fredholm. -/
theorem isFredholm_boundaryValueOp_iff_augmentedBoundaryOp [IsTopologicalAddGroup G]
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K) (B : T →L[𝕜] G) :
    IsFredholm (boundaryValueOp L γ B) ↔
      IsFredholm (augmentedBoundaryOp (calderonProjector γ K)
        hK.isIdempotentElem_calderonProjector B) := by
  rw [isFredholm_boundaryValueOp_iff_calderonBoundaryOp hR hK B,
    isFredholm_augmentedBoundaryOp_iff_domRestrict_range, calderonBoundaryOp_def]

end NormedField

end AugmentedBoundaryOp

/-! ### Agranovich–Dynin boundary index comparison formula -/

section AgranovichDynin

variable {𝕜 E F T G₁ G₂ : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup T] [NormedSpace 𝕜 T] [CompleteSpace T]
  [NormedAddCommGroup G₁] [NormedSpace 𝕜 G₁]
  [NormedAddCommGroup G₂] [NormedSpace 𝕜 G₂] [CompleteSpace G₂]

/-- **Agranovich–Dynin Fredholmness transfer**: let `E, F, G₁` be normed spaces and `T, G₂` be
Banach spaces over a complete `ℝ`/`ℂ`-like normed field `𝕜` (in particular when `E, F, T, G₁, G₂`
are Banach spaces). Suppose `L : E →L[𝕜] F` admits a right inverse `R`, `K : T →L[𝕜] E` is a
Poisson operator for `(L, γ)`, and `calderonBoundaryOp γ K B₂ - M ∘ calderonBoundaryOp γ K B₁` is
compact. If `boundaryValueOp L γ B₁` and `M : G₁ →L[𝕜] G₂` are Fredholm, then
`boundaryValueOp L γ B₂` is Fredholm. -/
theorem isFredholm_boundaryValueOp_of_isCompactOperator_calderonBoundaryOp_sub
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K)
    {B₁ : T →L[𝕜] G₁} {B₂ : T →L[𝕜] G₂} {M : G₁ →L[𝕜] G₂}
    (hC : IsCompactOperator (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)))
    (hB₁ : IsFredholm (boundaryValueOp L γ B₁)) (hM : IsFredholm M) :
    IsFredholm (boundaryValueOp L γ B₂) := by
  have hClosed : IsClosed (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) : Set T) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range hK.isIdempotentElem_calderonProjector
  have : CompleteSpace (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :=
    hClosed.completeSpace_coe
  have hB₁_red : IsFredholm (calderonBoundaryOp γ K B₁) :=
    (isFredholm_boundaryValueOp_iff_calderonBoundaryOp hR hK B₁).mp hB₁
  have hB₂_eq : calderonBoundaryOp γ K B₂ =
      M.comp (calderonBoundaryOp γ K B₁) +
        (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)) := by abel
  refine (isFredholm_boundaryValueOp_iff_calderonBoundaryOp hR hK B₂).mpr ?_
  rw [hB₂_eq]
  exact (hM.comp hB₁_red).add_of_isCompactOperator hC

/-- **Agranovich–Dynin boundary index comparison formula**: under the hypotheses of
`isFredholm_boundaryValueOp_of_isCompactOperator_calderonBoundaryOp_sub`,
`(boundaryValueOp L γ B₂).index - (boundaryValueOp L γ B₁).index = M.index`. -/
theorem index_boundaryValueOp_sub_eq_index_of_isCompactOperator
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K)
    {B₁ : T →L[𝕜] G₁} {B₂ : T →L[𝕜] G₂} {M : G₁ →L[𝕜] G₂}
    (hC : IsCompactOperator (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)))
    (hB₁ : IsFredholm (boundaryValueOp L γ B₁)) (hM : IsFredholm M) :
    (boundaryValueOp L γ B₂).index - (boundaryValueOp L γ B₁).index = M.index := by
  have hClosed : IsClosed (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T) : Set T) :=
    ContinuousLinearMap.IsIdempotentElem.isClosed_range hK.isIdempotentElem_calderonProjector
  have : CompleteSpace (LinearMap.range (calderonProjector γ K : T →ₗ[𝕜] T)) :=
    hClosed.completeSpace_coe
  have hB₁_red : IsFredholm (calderonBoundaryOp γ K B₁) :=
    (isFredholm_boundaryValueOp_iff_calderonBoundaryOp hR hK B₁).mp hB₁
  have hMB₁ : IsFredholm (M.comp (calderonBoundaryOp γ K B₁)) := hM.comp hB₁_red
  have hB₂_eq : calderonBoundaryOp γ K B₂ =
      M.comp (calderonBoundaryOp γ K B₁) +
        (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)) := by abel
  have hcomp : (M.comp (calderonBoundaryOp γ K B₁)).index =
      M.index + (calderonBoundaryOp γ K B₁).index := by
    simpa only [index_def, toLinearMap_comp] using hM.index_comp hB₁_red
  rw [index_boundaryValueOp_eq_calderonBoundaryOp hR hK B₂,
    index_boundaryValueOp_eq_calderonBoundaryOp hR hK B₁, hB₂_eq,
    index_add_of_isCompactOperator hMB₁ hC, hcomp]
  omega

/-- Combined Agranovich–Dynin Fredholmness and index comparison theorem: if
`calderonBoundaryOp γ K B₂ - M ∘ calderonBoundaryOp γ K B₁` is compact and both
`boundaryValueOp L γ B₁` and `M` are Fredholm, then `boundaryValueOp L γ B₂` is Fredholm and
`(boundaryValueOp L γ B₂).index - (boundaryValueOp L γ B₁).index = M.index`. -/
theorem isFredholm_and_index_sub_eq_of_isCompactOperator_calderonBoundaryOp_sub
    {L : E →L[𝕜] F} {R : F →L[𝕜] E} (hR : L.comp R = ContinuousLinearMap.id 𝕜 F)
    {γ : E →L[𝕜] T} {K : T →L[𝕜] E} (hK : IsPoissonOperator L γ K)
    {B₁ : T →L[𝕜] G₁} {B₂ : T →L[𝕜] G₂} {M : G₁ →L[𝕜] G₂}
    (hC : IsCompactOperator (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)))
    (hB₁ : IsFredholm (boundaryValueOp L γ B₁)) (hM : IsFredholm M) :
    IsFredholm (boundaryValueOp L γ B₂) ∧
      (boundaryValueOp L γ B₂).index - (boundaryValueOp L γ B₁).index = M.index :=
  ⟨isFredholm_boundaryValueOp_of_isCompactOperator_calderonBoundaryOp_sub hR hK hC hB₁ hM,
    index_boundaryValueOp_sub_eq_index_of_isCompactOperator hR hK hC hB₁ hM⟩

end AgranovichDynin

/-! ### Concrete non-vacuity and separating witnesses on nontrivial normed spaces -/

section Witnesses

/-- Positive and negative witnesses for `IsPoissonOperator` on `ℝ × ℝ`: with `L = fst`, `R = inl`,
and `γ = id`, `K = inr ∘ snd` is a Poisson operator whose Calderón projector `(x, y) ↦ (0, y)`
satisfies `P ≠ 0` and `P ≠ id`, whereas `0` fails to reproduce `ker L`. -/
theorem exists_isPoissonOperator_and_not_isPoissonOperator_real_prod :
    Nontrivial (ℝ × ℝ) ∧
      (∃ (L : (ℝ × ℝ) →L[ℝ] ℝ) (R : ℝ →L[ℝ] ℝ × ℝ) (γ K : (ℝ × ℝ) →L[ℝ] ℝ × ℝ),
        L.comp R = ContinuousLinearMap.id ℝ ℝ ∧ IsPoissonOperator L γ K ∧
        calderonProjector γ K ≠ 0 ∧ calderonProjector γ K ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      (∃ (L : (ℝ × ℝ) →L[ℝ] ℝ) (γ K : (ℝ × ℝ) →L[ℝ] ℝ × ℝ), ¬ IsPoissonOperator L γ K) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · refine ⟨fst ℝ ℝ ℝ, inl ℝ ℝ ℝ, ContinuousLinearMap.id ℝ (ℝ × ℝ),
      (inr ℝ ℝ ℝ).comp (snd ℝ ℝ ℝ), ext fun _ ↦ rfl, ?_, ?_, ?_⟩
    · rw [isPoissonOperator_iff]
      refine ⟨ext fun _ ↦ rfl, ?_⟩; rintro ⟨x, y⟩ (hx : x = 0); subst hx; rfl
    · intro h0; have h01 := congrArg Prod.snd (DFunLike.congr_fun h0 (0, 1)); norm_num at h01
    · intro hid; have h10 := congrArg Prod.fst (DFunLike.congr_fun hid (1, 0)); norm_num at h10
  · refine ⟨fst ℝ ℝ ℝ, ContinuousLinearMap.id ℝ (ℝ × ℝ), 0, ?_⟩
    rw [isPoissonOperator_iff]; rintro ⟨_, hrep⟩
    have h01 := congrArg Prod.snd (hrep (0, 1) rfl); norm_num at h01

/-- Concrete nontrivial Fredholm-index and Agranovich–Dynin witnesses on `ℝ × ℝ`:
`boundaryValueOp (fst ℝ ℝ ℝ) id (snd ℝ ℝ ℝ)` is bijective and Fredholm of index `0`, while
replacing the boundary operator by `0 : ℝ × ℝ →L[ℝ] ℝ × ℝ` yields a Fredholm operator of index
`-1`, matching `M.index = -1` for `M = 0 : ℝ →L[ℝ] ℝ × ℝ`. -/
theorem exists_fredholm_boundaryValueOp_nonzero_index_jump :
    ∃ (L : (ℝ × ℝ) →L[ℝ] ℝ) (R : ℝ →L[ℝ] ℝ × ℝ) (γ K : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)
      (B₁ : (ℝ × ℝ) →L[ℝ] ℝ) (B₂ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (M : ℝ →L[ℝ] ℝ × ℝ),
      L.comp R = ContinuousLinearMap.id ℝ ℝ ∧ IsPoissonOperator L γ K ∧
      IsFredholm (boundaryValueOp L γ B₁) ∧ Function.Bijective (boundaryValueOp L γ B₁) ∧
      (boundaryValueOp L γ B₁).index = 0 ∧ IsFredholm M ∧
      IsCompactOperator (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)) ∧
      IsFredholm (boundaryValueOp L γ B₂) ∧ (boundaryValueOp L γ B₂).index = -1 ∧
      (boundaryValueOp L γ B₂).index - (boundaryValueOp L γ B₁).index = M.index := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := fst ℝ ℝ ℝ
  let R : ℝ →L[ℝ] ℝ × ℝ := inl ℝ ℝ ℝ
  let γ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let K : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (inr ℝ ℝ ℝ).comp (snd ℝ ℝ ℝ)
  let B₁ : (ℝ × ℝ) →L[ℝ] ℝ := snd ℝ ℝ ℝ
  let B₂ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := 0
  let M : ℝ →L[ℝ] ℝ × ℝ := 0
  have hR : L.comp R = ContinuousLinearMap.id ℝ ℝ := ext fun _ ↦ rfl
  have hK : IsPoissonOperator L γ K := by
    rw [isPoissonOperator_iff]
    refine ⟨ext fun _ ↦ rfl, ?_⟩
    rintro ⟨x, y⟩ (hx : x = 0); subst hx; rfl
  have hB₁_eq : boundaryValueOp L γ B₁ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := ext fun ⟨_, _⟩ ↦ rfl
  have hB₁_fred : IsFredholm (boundaryValueOp L γ B₁) := hB₁_eq ▸ IsFredholm.id
  have hB₁_bij : Function.Bijective (boundaryValueOp L γ B₁) := hB₁_eq ▸ Function.bijective_id
  have hB₁_ind : (boundaryValueOp L γ B₁).index = 0 := by rw [hB₁_eq, index_id]
  have hM_fred : IsFredholm M := isFredholm_of_finiteDimensional M
  have hM_ind : M.index = -1 := by
    rw [index_eq_of_finiteDimensional M, Module.finrank_self, Module.finrank_prod,
      Module.finrank_self]; norm_num
  have hDef_zero : calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁) = 0 := by
    simp only [B₂, M, calderonBoundaryOp_zero, zero_comp]
    abel
  have hDef_compact :
      IsCompactOperator (calderonBoundaryOp γ K B₂ - M.comp (calderonBoundaryOp γ K B₁)) :=
    hDef_zero ▸ isCompactOperator_zero
  have hAD :=
    isFredholm_and_index_sub_eq_of_isCompactOperator_calderonBoundaryOp_sub hR hK hDef_compact
      hB₁_fred hM_fred
  have hB₂_ind : (boundaryValueOp L γ B₂).index = -1 := by
    have hjump := hAD.2; rw [hB₁_ind, hM_ind] at hjump; omega
  exact ⟨L, R, γ, K, B₁, B₂, M, hR, hK, hB₁_fred, hB₁_bij, hB₁_ind, hM_fred, hDef_compact,
    hAD.1, hB₂_ind, hAD.2⟩

/-- Infinite-dimensional non-Fredholm witness on the Hilbert sequence space `ℓ²(ℕ, ℝ)`:
for `E = ℝ × ℓ²(ℕ, ℝ)`, `F = ℝ`, and `T = G = ℓ²(ℕ, ℝ)`, `L = fst` has right inverse `R = inl` and
Poisson operator `K = inr` (with `γ = snd`), while `B = 0` yields
`¬ IsFredholm (boundaryValueOp L γ 0)` because `ker L ≃ ℓ²(ℕ, ℝ)` is infinite-dimensional. -/
theorem exists_not_isFredholm_boundaryValueOp_lp :
    Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ (L : (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] ℝ)
        (R : ℝ →L[ℝ] ℝ × lp (fun _ : ℕ ↦ ℝ) 2)
        (γ : (ℝ × lp (fun _ : ℕ ↦ ℝ) 2) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
        (K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ × lp (fun _ : ℕ ↦ ℝ) 2)
        (B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2),
        L.comp R = ContinuousLinearMap.id ℝ ℝ ∧ IsPoissonOperator L γ K ∧
        ¬ IsFredholm (boundaryValueOp L γ B) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hNontriv : Nontrivial H := by
    refine ⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ ?_⟩
    have h0 := congrArg (fun f : H ↦ (f : ℕ → ℝ) 0) h; simp at h0
  have hInf : ¬ FiniteDimensional ℝ H := by
    intro hfin
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ (lp.single 2 n (1 : ℝ) : H)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      let ev : H →ₗ[ℝ] ℝ :=
        { toFun := fun f ↦ (f : ℕ → ℝ) i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hi0 := congrArg ev hg; rw [map_sum, map_zero] at hi0
      have hsum : (∑ x ∈ s, ev (g x • lp.single 2 x (1 : ℝ))) = g i := by
        calc
          (∑ x ∈ s, ev (g x • lp.single 2 x (1 : ℝ)))
              = ∑ x ∈ s, g x * (if x = i then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [map_smul, smul_eq_mul]
                change g x * (lp.single 2 x (1 : ℝ) : ℕ → ℝ) i = _
                rw [lp.single_apply]; by_cases hxi : x = i <;> simp [hxi]
          _ = g i := by simp [hi]
      exact hsum.symm.trans hi0
    exact hli.finite.false
  let L : (ℝ × H) →L[ℝ] ℝ := fst ℝ ℝ H
  let R : ℝ →L[ℝ] ℝ × H := inl ℝ ℝ H
  let γ : (ℝ × H) →L[ℝ] H := snd ℝ ℝ H
  let K : H →L[ℝ] ℝ × H := inr ℝ ℝ H
  have hR : L.comp R = ContinuousLinearMap.id ℝ ℝ := ext fun _ ↦ rfl
  have hK : IsPoissonOperator L γ K := by
    rw [isPoissonOperator_iff]
    refine ⟨ext fun _ ↦ rfl, ?_⟩; rintro ⟨x, h⟩ (hx : x = 0); subst hx; rfl
  refine ⟨hNontriv, L, R, γ, K, 0, hR, hK, ?_⟩
  rw [isFredholm_boundaryValueOp_iff_calderonBoundaryOp hR hK 0, calderonBoundaryOp_zero,
    TauCeti.isFredholm_zero_iff]
  intro hFred
  have hRangeTop : LinearMap.range (calderonProjector γ K : H →ₗ[ℝ] H) = ⊤ :=
    LinearMap.range_eq_top.mpr fun h ↦ ⟨h, rfl⟩
  have hFinRange : FiniteDimensional ℝ (LinearMap.range (calderonProjector γ K : H →ₗ[ℝ] H)) :=
    hFred.1
  rw [hRangeTop] at hFinRange
  exact hInf ((Submodule.topEquiv : (⊤ : Submodule ℝ H) ≃ₗ[ℝ] H).finiteDimensional)

end Witnesses

end ContinuousLinearMap
