module

public import PaperLib.Analysis.PDE.Carleman
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.ConstrainedCoercivity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weinstein Symplectic Linearized Operators, Generalized Kernels, and Symplectic Splitting

Hilbert-space symplectic operator algebra, generalized-kernel calculus, and finite-rank symplectic
projection theory governing linearized Hamiltonian evolutions around solitary waves.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.ContinuousLinearMap.symplecticPairing`: metric skew-bilinear form `⟪J u, v⟫_ℝ`.
- `PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`: skew-symmetric operator satisfying
  `J ∘L J = -_root_.ContinuousLinearMap.id ℝ H`.
- `PaperLib.Submodule.symplecticOrthogonal`: `J`-symplectic orthogonal complement `(U.map J)ᗮ`.
- `PaperLib.ContinuousLinearMap.weinsteinGenerator`: linearized Hamiltonian generator `J ∘L L`.
- `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`: metric adjoint generator `-(L ∘L J)`.
- `PaperLib.ContinuousLinearMap.genKer`: order-`k` generalized kernel `ker (T ^ k)`.
- `PaperLib.ContinuousLinearMap.generalizedKernel`: full generalized kernel `⨆ k, genKer T k`.
- `PaperLib.ContinuousLinearMap.jordanPairSymplecticProj`: explicit rank-two symplectic
  projection annihilating a Jordan pair `(ξ₀, ξ₁)`.
- `PaperLib.ContinuousLinearMap.symplecticGramMatrix`: finite-rank symplectic Gram matrix
  `M i j = symplecticPairing J (ξ i) (ξ j)`.
- `PaperLib.ContinuousLinearMap.symplecticSpanProj`,
  `PaperLib.ContinuousLinearMap.symplecticCompProj`: complementary finite-rank symplectic
  projections associated with an invertible symplectic Gram matrix.
- `PaperLib.ContinuousLinearMap.planarSymplecticJ`,
  `PaperLib.ContinuousLinearMap.planarShearHessian`: planar `ℝ²` witnesses.

## Main results

- `PaperLib.ContinuousLinearMap.generalizedKernel_eq_maxGenEigenspace_zero`: identification with
  `Module.End.maxGenEigenspace (T : H →ₗ[ℝ] H) 0`.
- `PaperLib.ContinuousLinearMap.comp_weinsteinGenerator_pow`,
  `PaperLib.ContinuousLinearMap.comp_weinsteinAdjointGenerator_pow`,
  `PaperLib.ContinuousLinearMap.symplecticPairing_weinsteinGenerator_pow`: polynomial intertwining
  and symplectic power adjointness.
- `PaperLib.ContinuousLinearMap.hasDerivAt_half_inner_apply_of_weinsteinGenerator`,
  `PaperLib.ContinuousLinearMap.half_inner_apply_eq_on_Icc_of_weinsteinGenerator`: linearized
  quadratic energy identity and conservation along homogeneous evolutions.
- `PaperLib.ContinuousLinearMap.genKer_weinsteinAdjointGenerator`,
  `PaperLib.ContinuousLinearMap.weinsteinGenerator_mem_symplecticOrthogonal_genKer`,
  `PaperLib.ContinuousLinearMap.weinsteinGenerator_mem_symplecticOrthogonal_generalizedKernel`:
  generalized-kernel duality and symplectic complement invariance.
- `PaperLib.ContinuousLinearMap.symplecticPairing_eq_gssSlope_of_jordanPair`,
  `PaperLib.ContinuousLinearMap.ne_zero_and_mem_genKer_two_of_gssSlope_ne_zero`,
  `PaperLib.ContinuousLinearMap.linearIndependent_jordanPair_of_gssSlope_ne_zero`,
  `PaperLib.ContinuousLinearMap.not_exists_weinsteinGenerator_eq_of_gssSlope_ne_zero`: rank-two
  Jordan chain nondegeneracy and Weinstein slope stopping criterion (with
  `PaperLib.ContinuousLinearMap.gssSlope`).
- `PaperLib.ContinuousLinearMap.jordanPairSymplecticProj_comp_self`,
  `PaperLib.ContinuousLinearMap.ker_jordanPairSymplecticProj`,
  `PaperLib.ContinuousLinearMap.range_jordanPairSymplecticProj`,
  `PaperLib.ContinuousLinearMap.linearIndependent_of_symplecticGramMatrix_mul_eq_one`,
  `PaperLib.ContinuousLinearMap.symplecticSpanProj_comp_self`,
  `PaperLib.ContinuousLinearMap.symplecticCompProj_comp_self`,
  `PaperLib.ContinuousLinearMap.ker_symplecticCompProj`,
  `PaperLib.ContinuousLinearMap.range_symplecticCompProj`,
  `PaperLib.ContinuousLinearMap.isCompl_span_symplecticOrthogonal`: finite-rank symplectic
  projection idempotence and direct-sum splitting.
- `PaperLib.ContinuousLinearMap.isOrthogonalComplexStructure_planarSymplecticJ`,
  `PaperLib.ContinuousLinearMap.genKer_one_lt_genKer_two_planarShear`,
  `PaperLib.ContinuousLinearMap.planarShearHessian_gssSlope_eq_one`,
  `PaperLib.ContinuousLinearMap.genKer_weinsteinGenerator_planarId_eq_bot`,
  `PaperLib.ContinuousLinearMap.lowerFormBoundOn_planarId_top`: planar `ℝ²` separation and
  coercivity witnesses.

## References

* M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*,
  SIAM Journal on Mathematical Analysis 16(3) (1985), 472–491, doi:10.1137/0516034.
* M. I. Weinstein, *Lyapunov stability of ground states of nonlinear dispersive evolution
  equations*, Communications on Pure and Applied Mathematics 39(1) (1986), 51–67,
  doi:10.1002/cpa.3160390103.
* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, Journal of Functional Analysis 74(1) (1987), 160–197,
  doi:10.1016/0022-1236(87)90044-9.
* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, II*, Journal of Functional Analysis 94(2) (1990), 308–348,
  doi:10.1016/0022-1236(90)90016-e.
* T. Cazenave, *Semilinear Schrödinger Equations*, American Mathematical Society (2003),
  doi:10.1090/cln/010.
* C. Sulem and P.-L. Sulem, *The Nonlinear Schrödinger Equation: Self-Focusing and Wave Collapse*,
  Springer (2004), doi:10.1007/b98958.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer (2014),
  doi:10.1007/978-1-4939-2181-2.

## Tags

symplectic structure, linearized Hamiltonian operator, generalized kernel, Jordan chain,
Vakhitov–Kolokolov slope, symplectic projection
-/

public section

open scoped InnerProductSpace

namespace PaperLib

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section SymplecticDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Metric skew-bilinear pairing `ω_J(u, v) = ⟪J u, v⟫_ℝ` of `J : H →L[ℝ] H`. -/
def symplecticPairing (J : H →L[ℝ] H) (u v : H) : ℝ := ⟪J u, v⟫_ℝ

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
theorem symplecticPairing_def (J : H →L[ℝ] H) (u v : H) :
    symplecticPairing J u v = ⟪J u, v⟫_ℝ := by rfl

/-- Left zero vanishing of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_zero_left (J : H →L[ℝ] H) (v : H) :
    symplecticPairing J 0 v = 0 := by simp [symplecticPairing_def]

/-- Right zero vanishing of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_zero_right (J : H →L[ℝ] H) (u : H) :
    symplecticPairing J u 0 = 0 := by simp [symplecticPairing_def]

/-- Vanishing of `PaperLib.ContinuousLinearMap.symplecticPairing` for the zero operator. -/
@[simp, grind =] theorem zero_symplecticPairing (u v : H) :
    symplecticPairing (0 : H →L[ℝ] H) u v = 0 := by simp [symplecticPairing_def]

/-- Left negation linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_neg_left (J : H →L[ℝ] H) (u v : H) :
    symplecticPairing J (-u) v = -symplecticPairing J u v := by simp [symplecticPairing_def]

/-- Right negation linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_neg_right (J : H →L[ℝ] H) (u v : H) :
    symplecticPairing J u (-v) = -symplecticPairing J u v := by simp [symplecticPairing_def]

/-- Left additivity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_add_left (J : H →L[ℝ] H) (u₁ u₂ v : H) :
    symplecticPairing J (u₁ + u₂) v =
      symplecticPairing J u₁ v + symplecticPairing J u₂ v := by
  simp [symplecticPairing_def, inner_add_left]

/-- Right additivity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_add_right (J : H →L[ℝ] H) (u v₁ v₂ : H) :
    symplecticPairing J u (v₁ + v₂) =
      symplecticPairing J u v₁ + symplecticPairing J u v₂ := by
  simp [symplecticPairing_def, inner_add_right]

/-- Left subtraction linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_sub_left (J : H →L[ℝ] H) (u₁ u₂ v : H) :
    symplecticPairing J (u₁ - u₂) v =
      symplecticPairing J u₁ v - symplecticPairing J u₂ v := by
  simp [symplecticPairing_def, inner_sub_left]

/-- Right subtraction linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_sub_right (J : H →L[ℝ] H) (u v₁ v₂ : H) :
    symplecticPairing J u (v₁ - v₂) =
      symplecticPairing J u v₁ - symplecticPairing J u v₂ := by
  simp [symplecticPairing_def, inner_sub_right]

/-- Left scalar linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_smul_left (J : H →L[ℝ] H) (c : ℝ) (u v : H) :
    symplecticPairing J (c • u) v = c * symplecticPairing J u v := by
  simp [symplecticPairing_def, real_inner_smul_left]

/-- Right scalar linearity of `PaperLib.ContinuousLinearMap.symplecticPairing`. -/
@[simp, grind =] theorem symplecticPairing_smul_right (J : H →L[ℝ] H) (c : ℝ) (u v : H) :
    symplecticPairing J u (c • v) = c * symplecticPairing J u v := by
  simp [symplecticPairing_def, real_inner_smul_right]

/-- When `J` is skew-symmetric, `symplecticPairing J u u = 0`. -/
theorem symplecticPairing_self_eq_zero {J : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (u : H) :
    symplecticPairing J u u = 0 := hJ.inner_self_eq_zero u

/-- When `J` is skew-symmetric, `symplecticPairing J u v = -symplecticPairing J v u`. -/
theorem symplecticPairing_swap {J : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (u v : H) :
    symplecticPairing J u v = -symplecticPairing J v u := by
  rw [symplecticPairing_def, symplecticPairing_def, ← coe_coe, hJ.inner_left u v, coe_coe,
    real_inner_comm u (J v)]

/-- A bounded operator `J : H →L[ℝ] H` is an **orthogonal complex structure** if `J` is
skew-symmetric and `J.comp J = -_root_.ContinuousLinearMap.id ℝ H`. -/
def IsOrthogonalComplexStructure (J : H →L[ℝ] H) : Prop :=
  (J : H →ₗ[ℝ] H).IsSkewSymmetric ∧ J.comp J = -_root_.ContinuousLinearMap.id ℝ H

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`. -/
theorem isOrthogonalComplexStructure_def (J : H →L[ℝ] H) :
    IsOrthogonalComplexStructure J =
      ((J : H →ₗ[ℝ] H).IsSkewSymmetric ∧ J.comp J = -_root_.ContinuousLinearMap.id ℝ H) := by
  rfl

/-- Equivalence characterization of
`PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`. -/
@[grind =] theorem isOrthogonalComplexStructure_iff {J : H →L[ℝ] H} :
    IsOrthogonalComplexStructure J ↔
      (J : H →ₗ[ℝ] H).IsSkewSymmetric ∧ J.comp J = -_root_.ContinuousLinearMap.id ℝ H := by
  exact Iff.rfl

/-- Skew-symmetry extracted from `PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`. -/
theorem IsOrthogonalComplexStructure.isSkewSymmetric {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) : (J : H →ₗ[ℝ] H).IsSkewSymmetric := hJ.1

/-- Operator-square identity `J.comp J = -id` extracted from
`PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`. -/
theorem IsOrthogonalComplexStructure.comp_self {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) : J.comp J = -_root_.ContinuousLinearMap.id ℝ H := hJ.2

/-- Pointwise involution `J (J u) = -u` of an orthogonal complex structure. -/
theorem IsOrthogonalComplexStructure.apply_apply {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (u : H) : J (J u) = -u := by
  simpa using DFunLike.congr_fun hJ.comp_self u

/-- Negating an orthogonal complex structure yields an orthogonal complex structure. -/
theorem IsOrthogonalComplexStructure.neg {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) : IsOrthogonalComplexStructure (-J) :=
  ⟨hJ.isSkewSymmetric.neg, by ext u; simp [hJ.apply_apply]⟩

/-- Orthogonal complex structures preserve inner products: `⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem IsOrthogonalComplexStructure.inner_map_map {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (u v : H) : ⟪J u, J v⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [← coe_coe, hJ.isSkewSymmetric.inner_left u ((J : H →ₗ[ℝ] H) v), coe_coe,
    hJ.apply_apply, inner_neg_right, neg_neg]

/-- Orthogonal complex structures act as linear isometries (`‖J u‖ = ‖u‖`). -/
theorem IsOrthogonalComplexStructure.norm_map {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (u : H) : ‖J u‖ = ‖u‖ := by
  have hsq : ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ.inner_map_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- An orthogonal complex structure is injective. -/
theorem IsOrthogonalComplexStructure.injective {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) : Function.Injective J := fun _ _ huv ↦ by
  have h2 := congr_arg J huv; rwa [hJ.apply_apply, hJ.apply_apply, neg_inj] at h2

/-- An orthogonal complex structure is surjective (`J (-J v) = v`). -/
theorem IsOrthogonalComplexStructure.surjective {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) : Function.Surjective J := fun v ↦
  ⟨-J v, by rw [map_neg, hJ.apply_apply, neg_neg]⟩

/-- Left nondegeneracy `(∀ v, symplecticPairing J u v = 0) ↔ u = 0`. -/
theorem IsOrthogonalComplexStructure.forall_symplecticPairing_eq_zero_iff_left {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {u : H} :
    (∀ v : H, symplecticPairing J u v = 0) ↔ u = 0 :=
  ⟨fun h ↦ hJ.injective (by simpa using inner_self_eq_zero.mp (h (J u))),
    fun hu v ↦ by simp [hu]⟩

/-- Right nondegeneracy `(∀ u, symplecticPairing J u v = 0) ↔ v = 0`. -/
theorem IsOrthogonalComplexStructure.forall_symplecticPairing_eq_zero_iff_right {J : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {v : H} :
    (∀ u : H, symplecticPairing J u v = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv u ↦ by simp [hv]⟩
  have hJv : ⟪J (-J v), v⟫_ℝ = 0 := h (-J v)
  rw [map_neg, hJ.apply_apply, neg_neg] at hJv; exact inner_self_eq_zero.mp hJv

end SymplecticDefs

end ContinuousLinearMap

namespace Submodule

open _root_.Submodule

section SymplecticOrthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `J`-symplectic orthogonal complement `U^{\perp_J} = (U.map J)ᗮ`. -/
noncomputable def symplecticOrthogonal (J : H →L[ℝ] H) (U : _root_.Submodule ℝ H) :
    _root_.Submodule ℝ H :=
  (U.map (J : H →ₗ[ℝ] H))ᗮ

/-- Definitional unfolding of `PaperLib.Submodule.symplecticOrthogonal`. -/
theorem symplecticOrthogonal_def (J : H →L[ℝ] H) (U : _root_.Submodule ℝ H) :
    symplecticOrthogonal J U = (U.map (J : H →ₗ[ℝ] H))ᗮ := by rfl

/-- Membership characterization of `PaperLib.Submodule.symplecticOrthogonal`. -/
@[grind =] theorem mem_symplecticOrthogonal_iff {J : H →L[ℝ] H} {U : _root_.Submodule ℝ H}
    {v : H} : v ∈ symplecticOrthogonal J U ↔ ∀ u ∈ U, ⟪J u, v⟫_ℝ = 0 := by
  rw [symplecticOrthogonal_def, _root_.Submodule.mem_orthogonal]
  refine ⟨fun hv u hu ↦ hv (J u) (_root_.Submodule.mem_map_of_mem hu), fun hv w hw ↦ ?_⟩
  rcases _root_.Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩; exact hv u hu

/-- Characterization of `PaperLib.Submodule.symplecticOrthogonal` via
`PaperLib.ContinuousLinearMap.symplecticPairing`. -/
theorem mem_symplecticOrthogonal_iff_symplecticPairing {J : H →L[ℝ] H}
    {U : _root_.Submodule ℝ H} {v : H} :
    v ∈ symplecticOrthogonal J U ↔ ∀ u ∈ U, ContinuousLinearMap.symplecticPairing J u v = 0 :=
  mem_symplecticOrthogonal_iff

/-- `PaperLib.Submodule.symplecticOrthogonal` reverses submodule inclusion. -/
theorem symplecticOrthogonal_anti (J : H →L[ℝ] H) {U V : _root_.Submodule ℝ H} (hUV : U ≤ V) :
    symplecticOrthogonal J V ≤ symplecticOrthogonal J U := fun _ hv ↦
  mem_symplecticOrthogonal_iff.mpr fun w hw ↦ mem_symplecticOrthogonal_iff.mp hv w (hUV hw)

/-- The symplectic orthogonal complement of `⊥` is `⊤`. -/
@[simp, grind =] theorem bot_symplecticOrthogonal (J : H →L[ℝ] H) :
    symplecticOrthogonal J (⊥ : _root_.Submodule ℝ H) = ⊤ := by
  rw [symplecticOrthogonal_def, _root_.Submodule.map_bot, _root_.Submodule.bot_orthogonal_eq_top]

/-- The symplectic orthogonal complement turns submodule joins into intersections. -/
@[simp, grind =] theorem sup_symplecticOrthogonal (J : H →L[ℝ] H)
    (U V : _root_.Submodule ℝ H) :
    symplecticOrthogonal J (U ⊔ V) = symplecticOrthogonal J U ⊓ symplecticOrthogonal J V := by
  ext v; simp only [mem_symplecticOrthogonal_iff, mem_inf]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (mem_sup_left hu), fun w hw ↦ h w (mem_sup_right hw)⟩,
    fun ⟨hU, hV⟩ x hx ↦ ?_⟩
  rcases mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
  rw [map_add, inner_add_left, hU u hu, hV w hw, add_zero]

/-- Symplectic orthogonal complement of `⊤` is `⊥` under
`PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure`. -/
theorem top_symplecticOrthogonal_of_isOrthogonalComplexStructure {J : H →L[ℝ] H}
    (hJ : ContinuousLinearMap.IsOrthogonalComplexStructure J) :
    symplecticOrthogonal J (⊤ : _root_.Submodule ℝ H) = ⊥ := by
  ext v; simp only [mem_symplecticOrthogonal_iff, mem_top, forall_true_left, mem_bot]
  exact hJ.forall_symplecticPairing_eq_zero_iff_right

end SymplecticOrthogonal

end Submodule

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.Submodule

section WeinsteinDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Weinstein linearized Hamiltonian generator** `A_{J, L} = J ∘ L`. -/
def weinsteinGenerator (J L : H →L[ℝ] H) : H →L[ℝ] H := J.comp L

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
theorem weinsteinGenerator_def (J L : H →L[ℝ] H) : weinsteinGenerator J L = J.comp L := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[grind =] theorem weinsteinGenerator_apply (J L : H →L[ℝ] H) (u : H) :
    weinsteinGenerator J L u = J (L u) := by rfl

/-- Left zero vanishing of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[simp, grind =] theorem weinsteinGenerator_zero_left (L : H →L[ℝ] H) :
    weinsteinGenerator (0 : H →L[ℝ] H) L = 0 := by ext u; simp [weinsteinGenerator_apply]

/-- Right zero vanishing of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[simp, grind =] theorem weinsteinGenerator_zero_right (J : H →L[ℝ] H) :
    weinsteinGenerator J (0 : H →L[ℝ] H) = 0 := by ext u; simp [weinsteinGenerator_apply]

/-- Left negation linearity of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[simp, grind =] theorem weinsteinGenerator_neg_left (J L : H →L[ℝ] H) :
    weinsteinGenerator (-J) L = -weinsteinGenerator J L := by
  ext u; simp [weinsteinGenerator_apply]

/-- Right negation linearity of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[simp, grind =] theorem weinsteinGenerator_neg_right (J L : H →L[ℝ] H) :
    weinsteinGenerator J (-L) = -weinsteinGenerator J L := by
  ext u; simp [weinsteinGenerator_apply]

/-- Right scalar linearity of `PaperLib.ContinuousLinearMap.weinsteinGenerator`. -/
@[simp, grind =] theorem weinsteinGenerator_smul_right
    (J : H →L[ℝ] H) (c : ℝ) (L : H →L[ℝ] H) :
    weinsteinGenerator J (c • L) = c • weinsteinGenerator J L := by
  ext u; simp [weinsteinGenerator_apply]

/-- The **companion metric adjoint generator** `A_{J, L}♯ = -L ∘ J`. -/
def weinsteinAdjointGenerator (J L : H →L[ℝ] H) : H →L[ℝ] H := -(L.comp J)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
theorem weinsteinAdjointGenerator_def (J L : H →L[ℝ] H) :
    weinsteinAdjointGenerator J L = -(L.comp J) := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[grind =] theorem weinsteinAdjointGenerator_apply (J L : H →L[ℝ] H) (u : H) :
    weinsteinAdjointGenerator J L u = -L (J u) := by rfl

/-- Left zero vanishing of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[simp, grind =] theorem weinsteinAdjointGenerator_zero_left (L : H →L[ℝ] H) :
    weinsteinAdjointGenerator (0 : H →L[ℝ] H) L = 0 := by
  ext u; simp [weinsteinAdjointGenerator_apply]

/-- Right zero vanishing of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[simp, grind =] theorem weinsteinAdjointGenerator_zero_right (J : H →L[ℝ] H) :
    weinsteinAdjointGenerator J (0 : H →L[ℝ] H) = 0 := by
  ext u; simp [weinsteinAdjointGenerator_apply]

/-- Left negation linearity of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[simp, grind =] theorem weinsteinAdjointGenerator_neg_left (J L : H →L[ℝ] H) :
    weinsteinAdjointGenerator (-J) L = -weinsteinAdjointGenerator J L := by
  ext u; simp [weinsteinAdjointGenerator_apply]

/-- Right negation linearity of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[simp, grind =] theorem weinsteinAdjointGenerator_neg_right (J L : H →L[ℝ] H) :
    weinsteinAdjointGenerator J (-L) = -weinsteinAdjointGenerator J L := by
  ext u; simp [weinsteinAdjointGenerator_apply]

/-- Right scalar linearity of `PaperLib.ContinuousLinearMap.weinsteinAdjointGenerator`. -/
@[simp, grind =] theorem weinsteinAdjointGenerator_smul_right
    (J : H →L[ℝ] H) (c : ℝ) (L : H →L[ℝ] H) :
    weinsteinAdjointGenerator J (c • L) = c • weinsteinAdjointGenerator J L := by
  ext u; simp [weinsteinAdjointGenerator_apply]

/-- The order-`k` generalized kernel `ker(T^k)` of `T : H →L[ℝ] H`. -/
def genKer (T : H →L[ℝ] H) (k : ℕ) : _root_.Submodule ℝ H :=
  LinearMap.ker (((T ^ k : H →L[ℝ] H) : H →ₗ[ℝ] H))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.genKer`. -/
theorem genKer_def (T : H →L[ℝ] H) (k : ℕ) :
    genKer T k = LinearMap.ker (((T ^ k : H →L[ℝ] H) : H →ₗ[ℝ] H)) := by rfl

/-- Membership characterization of `PaperLib.ContinuousLinearMap.genKer`. -/
@[simp, grind =] theorem mem_genKer_iff {T : H →L[ℝ] H} {k : ℕ} {u : H} :
    u ∈ genKer T k ↔ (T ^ k) u = 0 := by exact Iff.rfl

/-- The order-zero generalized kernel `genKer T 0` is `⊥`. -/
@[simp, grind =] theorem genKer_zero (T : H →L[ℝ] H) : genKer T 0 = ⊥ := by ext u; simp

/-- At order `1`, `genKer T 1` coincides with `LinearMap.ker (T : H →ₗ[ℝ] H)`. -/
theorem genKer_one (T : H →L[ℝ] H) :
    genKer T 1 = LinearMap.ker (T : H →ₗ[ℝ] H) := by ext u; simp

/-- Monotonicity of generalized kernels: `j ≤ k` implies `genKer T j ≤ genKer T k`. -/
theorem genKer_mono (T : H →L[ℝ] H) {j k : ℕ} (hjk : j ≤ k) :
    genKer T j ≤ genKer T k := by
  intro u hu; rw [mem_genKer_iff] at hu ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [add_comm, pow_add, _root_.ContinuousLinearMap.mul_def, comp_apply, hu, map_zero]

/-- Any bounded operator `T` maps `genKer T k` into itself. -/
theorem map_mem_genKer {T : H →L[ℝ] H} {k : ℕ} {u : H} (hu : u ∈ genKer T k) :
    T u ∈ genKer T k := by
  rw [mem_genKer_iff] at hu ⊢
  rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hu, map_zero]

/-- The full generalized kernel `𝒩_g(T) = ⨆ k : ℕ, genKer T k` of `T : H →L[ℝ] H`. -/
def generalizedKernel (T : H →L[ℝ] H) : _root_.Submodule ℝ H := ⨆ k : ℕ, genKer T k

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.generalizedKernel`. -/
theorem generalizedKernel_def (T : H →L[ℝ] H) :
    generalizedKernel T = ⨆ k : ℕ, genKer T k := by rfl

/-- Inclusion of each finite-order generalized kernel into
`PaperLib.ContinuousLinearMap.generalizedKernel T`. -/
theorem genKer_le_generalizedKernel (T : H →L[ℝ] H) (k : ℕ) :
    genKer T k ≤ generalizedKernel T := le_iSup (genKer T) k

/-- Membership characterization of `PaperLib.ContinuousLinearMap.generalizedKernel`. -/
@[grind =] theorem mem_generalizedKernel_iff {T : H →L[ℝ] H} {u : H} :
    u ∈ generalizedKernel T ↔ ∃ k : ℕ, (T ^ k) u = 0 := by
  rw [generalizedKernel_def]
  have hdir : Directed (· ≤ ·) (genKer T) := Monotone.directed_le fun _ _ ↦ genKer_mono T
  rw [_root_.Submodule.mem_iSup_of_directed (genKer T) hdir]; simp

/-- Bridge identifying `PaperLib.ContinuousLinearMap.generalizedKernel T` with
`Module.End.maxGenEigenspace (T : H →ₗ[ℝ] H) 0`. -/
theorem generalizedKernel_eq_maxGenEigenspace_zero (T : H →L[ℝ] H) :
    generalizedKernel T = Module.End.maxGenEigenspace (T : H →ₗ[ℝ] H) 0 := by
  ext u; rw [mem_generalizedKernel_iff, Module.End.mem_maxGenEigenspace]
  simp only [zero_smul, sub_zero]; exact exists_congr fun k ↦ by rw [← toLinearMap_pow]; rfl

/-- Any bounded operator `T` maps `generalizedKernel T` into itself. -/
theorem map_mem_generalizedKernel {T : H →L[ℝ] H} {u : H} (hu : u ∈ generalizedKernel T) :
    T u ∈ generalizedKernel T := by
  rcases mem_generalizedKernel_iff.mp hu with ⟨k, hk⟩
  exact genKer_le_generalizedKernel T k (map_mem_genKer (mem_genKer_iff.mpr hk))

end WeinsteinDefs

section IntertwiningAndInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smul_neg_pow_neg_one (n : ℕ) (w : H) :
    ((-1 : ℝ) ^ n) • -w = ((-1 : ℝ) ^ (n + 1)) • w := by
  have hsign : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  rw [smul_neg, hsign, neg_smul]

/-- **Metric Adjoint Identity for Weinstein Generators.** -/
theorem inner_weinsteinGenerator {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (hL : L.IsSymmetric) (u v : H) :
    ⟪weinsteinGenerator J L u, v⟫_ℝ = ⟪u, weinsteinAdjointGenerator J L v⟫_ℝ := by
  rw [weinsteinGenerator_apply, ← coe_coe, hJ.inner_left (L u) v, coe_coe, hL.apply_clm u (J v),
    weinsteinAdjointGenerator_apply, inner_neg_right]

/-- **Iterated Metric Adjoint Identity.** -/
theorem inner_weinsteinGenerator_pow {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (hL : L.IsSymmetric) (k : ℕ) (u v : H) :
    ⟪(weinsteinGenerator J L ^ k) u, v⟫_ℝ =
      ⟪u, (weinsteinAdjointGenerator J L ^ k) v⟫_ℝ := by
  induction k generalizing u v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, inner_weinsteinGenerator hJ hL, ih,
      ← mul_apply_eq_comp, ← pow_succ]

/-- **Hessian–Generator Power Intertwining.** -/
theorem comp_weinsteinGenerator_pow (J L : H →L[ℝ] H) (k : ℕ) :
    L.comp (weinsteinGenerator J L ^ k) =
      ((-1 : ℝ) ^ k) • ((weinsteinAdjointGenerator J L ^ k).comp L) := by
  induction k with
  | zero => ext u; simp
  | succ n ih =>
    ext u; have step2 := DFunLike.congr_fun ih (J (L u))
    simp only [comp_apply, smul_apply] at step2
    have hcomm : (weinsteinAdjointGenerator J L ^ n) (L (J (L u))) =
        -((weinsteinAdjointGenerator J L ^ (n + 1)) (L u)) := by
      rw [pow_succ, mul_apply_eq_comp,
        show L (J (L u)) = -(weinsteinAdjointGenerator J L (L u)) by
          simp [weinsteinAdjointGenerator_apply], map_neg]
    rw [comp_apply, pow_succ, mul_apply_eq_comp, weinsteinGenerator_apply, step2, hcomm,
      smul_neg_pow_neg_one, smul_apply, comp_apply]

/-- Intertwining `J.comp (weinsteinAdjointGenerator J L) = -(weinsteinGenerator J L).comp J`. -/
theorem comp_weinsteinAdjointGenerator (J L : H →L[ℝ] H) :
    J.comp (weinsteinAdjointGenerator J L) = -(weinsteinGenerator J L).comp J := by
  ext u; simp [weinsteinAdjointGenerator_apply, weinsteinGenerator_apply]

/-- **Symplectic Intertwining of Powers of `A♯` and `A`.** -/
theorem comp_weinsteinAdjointGenerator_pow (J L : H →L[ℝ] H) (k : ℕ) :
    J.comp (weinsteinAdjointGenerator J L ^ k) =
      ((-1 : ℝ) ^ k) • ((weinsteinGenerator J L ^ k).comp J) := by
  induction k with
  | zero => ext u; simp
  | succ n ih =>
    ext u; have step2 := DFunLike.congr_fun ih (-L (J u))
    simp only [comp_apply, smul_apply] at step2
    have hpow : (weinsteinGenerator J L ^ n) (J (-L (J u))) =
        -((weinsteinGenerator J L ^ (n + 1)) (J u)) := by
      rw [map_neg, map_neg, pow_succ, mul_apply_eq_comp, weinsteinGenerator_apply]
    rw [comp_apply, pow_succ, mul_apply_eq_comp, weinsteinAdjointGenerator_apply, step2, hpow,
      smul_neg_pow_neg_one, smul_apply, comp_apply]

/-- **Symplectic Skew-Adjointness of the Weinstein Generator.** -/
theorem symplecticPairing_weinsteinGenerator_add {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) (u v : H) :
    symplecticPairing J (weinsteinGenerator J L u) v +
      symplecticPairing J u (weinsteinGenerator J L v) = 0 := by
  rw [symplecticPairing_def, symplecticPairing_def, weinsteinGenerator_apply,
    weinsteinGenerator_apply, hJ.apply_apply, inner_neg_left, hJ.inner_map_map, hL.apply_clm u v,
    neg_add_cancel]

/-- **Iterated Symplectic Power Adjointness.** -/
theorem symplecticPairing_weinsteinGenerator_pow {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) (k : ℕ) (u v : H) :
    symplecticPairing J ((weinsteinGenerator J L ^ k) u) v =
      (-1 : ℝ) ^ k * symplecticPairing J u ((weinsteinGenerator J L ^ k) v) := by
  induction k generalizing u v with
  | zero => simp
  | succ n ih =>
    have hskew :
        symplecticPairing J (weinsteinGenerator J L ((weinsteinGenerator J L ^ n) u)) v =
          -symplecticPairing J ((weinsteinGenerator J L ^ n) u) (weinsteinGenerator J L v) := by
      linarith [symplecticPairing_weinsteinGenerator_add hJ hL ((weinsteinGenerator J L ^ n) u) v]
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [hskew, ih u (weinsteinGenerator J L v), ← mul_apply_eq_comp, ← pow_succ,
      pow_succ (-1 : ℝ) n]; ring

/-- **Linearized Quadratic Energy Identity Along Inhomogeneous Evolutions.** -/
theorem hasDerivAt_half_inner_apply_of_weinsteinGenerator {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (hL : L.IsSymmetric)
    {v : ℝ → H} {f : H} {t : ℝ} (hv : HasDerivAt v (weinsteinGenerator J L (v t) + f) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪L (v s), v s⟫_ℝ) ⟪L (v t), f⟫_ℝ t := by
  have hLv : HasDerivAt (fun s ↦ L (v s)) (L (weinsteinGenerator J L (v t) + f)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hv
  refine ((hLv.inner ℝ hv).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hsym : ⟪L (weinsteinGenerator J L (v t) + f), v t⟫_ℝ =
      ⟪L (v t), weinsteinGenerator J L (v t) + f⟫_ℝ := by
    rw [hL.apply_clm (weinsteinGenerator J L (v t) + f) (v t), real_inner_comm]
  have hJ0 : ⟪L (v t), J (L (v t))⟫_ℝ = 0 := hJ.inner_self_right_eq_zero (L (v t))
  rw [hsym, inner_add_right, weinsteinGenerator_apply, hJ0]; ring

/-- **Homogeneous Linearized Energy Derivative (`f = 0`).** -/
theorem hasDerivAt_half_inner_apply_zero_of_weinsteinGenerator {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (hL : L.IsSymmetric) {v : ℝ → H} {t : ℝ}
    (hv : HasDerivAt v (weinsteinGenerator J L (v t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪L (v s), v s⟫_ℝ) 0 t := by
  have hv0 : HasDerivAt v (weinsteinGenerator J L (v t) + 0) t := by simpa using hv
  simpa using hasDerivAt_half_inner_apply_of_weinsteinGenerator hJ hL hv0

/-- **Conservation of Linearized Quadratic Energy on Closed Intervals.** -/
theorem half_inner_apply_eq_on_Icc_of_weinsteinGenerator {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (hL : L.IsSymmetric) {v : ℝ → H} {a b : ℝ}
    (hcont : ContinuousOn v (Set.Icc a b))
    (hv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (weinsteinGenerator J L (v t)) t)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (1 / 2 : ℝ) * ⟪L (v s), v s⟫_ℝ = (1 / 2 : ℝ) * ⟪L (v t), v t⟫_ℝ := by
  set E : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ⟪L (v r), v r⟫_ℝ
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    continuousOn_const.mul ((L.continuous.comp_continuousOn hcont).inner hcont)
  have hE_deriv : ∀ r ∈ interior (Set.Icc a b), HasDerivAt E 0 r := fun r hr ↦ by
    rw [interior_Icc] at hr
    exact hasDerivAt_half_inner_apply_zero_of_weinsteinGenerator hJ hL (hv r hr)
  have hE_diff : DifferentiableOn ℝ E (interior (Set.Icc a b)) := fun r hr ↦
    (hE_deriv r hr).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hE_cont hE_diff
    fun r hr ↦ (hE_deriv r hr).deriv.ge
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hE_cont hE_diff
    fun r hr ↦ (hE_deriv r hr).deriv.le
  rcases le_total s t with hst | hts
  · exact le_antisymm (hmono hs ht hst) (hanti hs ht hst)
  · exact le_antisymm (hanti ht hs hts) (hmono ht hs hts)

/-- **Generalized Kernel Duality Between `A♯` and `A`.** -/
theorem genKer_weinsteinAdjointGenerator {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (k : ℕ) :
    genKer (weinsteinAdjointGenerator J L) k =
      (genKer (weinsteinGenerator J L) k).map (J : H →ₗ[ℝ] H) := by
  ext w; rw [mem_genKer_iff, _root_.Submodule.mem_map]
  have hinter (x : H) : J ((weinsteinAdjointGenerator J L ^ k) x) =
      ((-1 : ℝ) ^ k) • (weinsteinGenerator J L ^ k) (J x) := by
    simpa using DFunLike.congr_fun (comp_weinsteinAdjointGenerator_pow J L k) x
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hJu⟩ ↦ ?_⟩
  · have hJw := (smul_eq_zero.mp ((hinter w).symm.trans (by simp [hw]))).resolve_left
      (pow_ne_zero k (by norm_num))
    exact ⟨-J w, by simp [mem_genKer_iff, hJw], by simp [hJ.apply_apply]⟩
  · rw [← hJu]; refine hJ.injective ?_
    rw [coe_coe, hinter, hJ.apply_apply, map_neg, mem_genKer_iff.mp hu]; simp

/-- **`A`-Invariance of Symplectic Orthogonal Complements of Order-`k` Generalized Kernels.** -/
theorem weinsteinGenerator_mem_symplecticOrthogonal_genKer {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) {k : ℕ} {v : H}
    (hv : v ∈ Submodule.symplecticOrthogonal J (genKer (weinsteinGenerator J L) k)) :
    weinsteinGenerator J L v ∈
      Submodule.symplecticOrthogonal J (genKer (weinsteinGenerator J L) k) := by
  rw [Submodule.mem_symplecticOrthogonal_iff_symplecticPairing] at hv ⊢
  exact fun u hu ↦ by
    linarith [symplecticPairing_weinsteinGenerator_add hJ hL u v, hv _ (map_mem_genKer hu)]

/-- **`A`-Invariance of the Symplectic Orthogonal Complement of the Generalized Kernel.** -/
theorem weinsteinGenerator_mem_symplecticOrthogonal_generalizedKernel {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) {v : H}
    (hv : v ∈ Submodule.symplecticOrthogonal J (generalizedKernel (weinsteinGenerator J L))) :
    weinsteinGenerator J L v ∈
      Submodule.symplecticOrthogonal J (generalizedKernel (weinsteinGenerator J L)) := by
  rw [Submodule.mem_symplecticOrthogonal_iff_symplecticPairing] at hv ⊢
  intro u hu
  linarith [symplecticPairing_weinsteinGenerator_add hJ hL u v,
    hv _ (map_mem_generalizedKernel hu)]

end IntertwiningAndInvariance

section JordanChainAndProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Symmetry zero mode `L ξ₀ = 0` lies in the kernel of `weinsteinGenerator J L`. -/
theorem weinsteinGenerator_apply_zero_mode (J : H →L[ℝ] H) {L : H →L[ℝ] H} {ξ₀ : H}
    (hξ₀ : L ξ₀ = 0) : weinsteinGenerator J L ξ₀ = 0 := by
  rw [weinsteinGenerator_apply, hξ₀, map_zero]

/-- Under `PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure J`, `L ξ₁ = -J ξ₀` yields
`A ξ₁ = ξ₀`. -/
theorem weinsteinGenerator_apply_jordanPartner {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {ξ₀ ξ₁ : H} (hξ₁ : L ξ₁ = -J ξ₀) :
    weinsteinGenerator J L ξ₁ = ξ₀ := by
  rw [weinsteinGenerator_apply, hξ₁, map_neg, hJ.apply_apply, neg_neg]

/-- Under `PaperLib.ContinuousLinearMap.IsOrthogonalComplexStructure J`, `L ξ₀ = 0` and
`L ξ₁ = -J ξ₀` give `(weinsteinGenerator J L ^ 2) ξ₁ = 0`. -/
theorem weinsteinGenerator_sq_apply_jordanPartner {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {ξ₀ ξ₁ : H}
    (hξ₀ : L ξ₀ = 0) (hξ₁ : L ξ₁ = -J ξ₀) :
    (weinsteinGenerator J L ^ 2) ξ₁ = 0 := by
  rw [sq, _root_.ContinuousLinearMap.mul_def, comp_apply,
    weinsteinGenerator_apply_jordanPartner hJ hξ₁, weinsteinGenerator_apply_zero_mode J hξ₀]

/-- **Symplectic Pairing Equals Weinstein–Vakhitov–Kolokolov Slope.** -/
theorem symplecticPairing_eq_gssSlope_of_jordanPair {J L : H →L[ℝ] H} {ξ₀ ξ₁ : H}
    (hξ₁ : L ξ₁ = -J ξ₀) : symplecticPairing J ξ₀ ξ₁ = gssSlope L ξ₁ := by
  have hJξ₀ : J ξ₀ = -L ξ₁ := by rw [hξ₁, neg_neg]
  rw [symplecticPairing_def, hJξ₀, inner_neg_left, gssSlope_def]

/-- **Solvability Necessary Condition for Jordan Extension.** -/
theorem inner_apply_self_eq_zero_of_exists_weinsteinGenerator_eq {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) {ξ₀ ξ₁ : H}
    (hξ₀ : L ξ₀ = 0) (hξ₁ : L ξ₁ = -J ξ₀)
    (hz : ∃ z : H, weinsteinGenerator J L z = ξ₁) : ⟪L ξ₁, ξ₁⟫_ℝ = 0 := by
  rcases hz with ⟨z, hz⟩
  have hJξ₁ : J ξ₁ = -L z := by
    have h1 := congr_arg J hz; rwa [weinsteinGenerator_apply, hJ.apply_apply, eq_comm] at h1
  calc
    ⟪L ξ₁, ξ₁⟫_ℝ = -⟪J ξ₀, ξ₁⟫_ℝ := by rw [hξ₁, inner_neg_left]
    _ = ⟪ξ₀, J ξ₁⟫_ℝ := by rw [← coe_coe, hJ.isSkewSymmetric.inner_left ξ₀ ξ₁, coe_coe, neg_neg]
    _ = -⟪L ξ₀, z⟫_ℝ := by rw [hJξ₁, inner_neg_right, ← hL.apply_clm ξ₀ z]
    _ = 0 := by rw [hξ₀, inner_zero_left, neg_zero]

/-- **Nondegeneracy and Exact Jordan Height Two Under Non-Vanishing Slope.** -/
theorem ne_zero_and_mem_genKer_two_of_gssSlope_ne_zero {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {ξ₀ ξ₁ : H}
    (hξ₀ : L ξ₀ = 0) (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) :
    ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 ∧
      ξ₁ ∈ genKer (weinsteinGenerator J L) 2 ∧
      ξ₁ ∉ genKer (weinsteinGenerator J L) 1 := by
  have hω : symplecticPairing J ξ₀ ξ₁ ≠ 0 := by
    rwa [symplecticPairing_eq_gssSlope_of_jordanPair hξ₁]
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ hω (by simp [h0])
  refine ⟨hξ₀_ne, fun h1 ↦ hω (by simp [h1]),
    mem_genKer_iff.mpr (weinsteinGenerator_sq_apply_jordanPartner hJ hξ₀ hξ₁), ?_⟩
  rw [mem_genKer_iff, pow_one, weinsteinGenerator_apply_jordanPartner hJ hξ₁]; exact hξ₀_ne

/-- **Linear Independence of the Rank-Two Jordan Pair.** -/
theorem linearIndependent_jordanPair_of_gssSlope_ne_zero {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) {ξ₀ ξ₁ : H} (hξ₁ : L ξ₁ = -J ξ₀)
    (hκ : gssSlope L ξ₁ ≠ 0) : LinearIndependent ℝ ![ξ₀, ξ₁] := by
  have hω : symplecticPairing J ξ₀ ξ₁ ≠ 0 := by
    rwa [symplecticPairing_eq_gssSlope_of_jordanPair hξ₁]
  have hξ₁_ne : ξ₁ ≠ 0 := fun h1 ↦ hω (by simp [h1])
  rw [linearIndependent_fin2]; refine ⟨hξ₁_ne, fun a ha ↦ ?_⟩
  have h0 : a • ξ₁ = ξ₀ := ha
  have hpair := congr_arg (fun w ↦ symplecticPairing J w ξ₁) h0
  rw [symplecticPairing_smul_left, symplecticPairing_self_eq_zero hJ.isSkewSymmetric,
    mul_zero] at hpair
  exact hω hpair.symm

/-- **Weinstein Slope Stopping Criterion (No Height-Three Jordan Extension).** -/
theorem not_exists_weinsteinGenerator_eq_of_gssSlope_ne_zero {J L : H →L[ℝ] H}
    (hJ : IsOrthogonalComplexStructure J) (hL : L.IsSymmetric) {ξ₀ ξ₁ : H}
    (hξ₀ : L ξ₀ = 0) (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) :
    ¬ ∃ z : H, weinsteinGenerator J L z = ξ₁ := fun hz ↦
  hκ (by rw [gssSlope_def,
    inner_apply_self_eq_zero_of_exists_weinsteinGenerator_eq hJ hL hξ₀ hξ₁ hz, neg_zero])

/-- Explicit rank-two symplectic projection annihilating `ξ₀` and `ξ₁`. -/
noncomputable def jordanPairSymplecticProj (J L : H →L[ℝ] H) (ξ₀ ξ₁ : H) :
    H →L[ℝ] H :=
  _root_.ContinuousLinearMap.id ℝ H -
    (gssSlope L ξ₁)⁻¹ • ((innerSL ℝ ξ₁).comp J).smulRight ξ₀ +
    (gssSlope L ξ₁)⁻¹ • ((innerSL ℝ ξ₀).comp J).smulRight ξ₁

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.jordanPairSymplecticProj`. -/
theorem jordanPairSymplecticProj_def (J L : H →L[ℝ] H) (ξ₀ ξ₁ : H) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ = _root_.ContinuousLinearMap.id ℝ H -
      (gssSlope L ξ₁)⁻¹ • ((innerSL ℝ ξ₁).comp J).smulRight ξ₀ +
      (gssSlope L ξ₁)⁻¹ • ((innerSL ℝ ξ₀).comp J).smulRight ξ₁ := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.jordanPairSymplecticProj`. -/
@[simp, grind =] theorem jordanPairSymplecticProj_apply (J L : H →L[ℝ] H) (ξ₀ ξ₁ u : H) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ u =
      u - (symplecticPairing J u ξ₁ / gssSlope L ξ₁) • ξ₀ +
        (symplecticPairing J u ξ₀ / gssSlope L ξ₁) • ξ₁ := by
  have h (w : H) : (gssSlope L ξ₁)⁻¹ * ⟪w, J u⟫_ℝ =
      symplecticPairing J u w / gssSlope L ξ₁ := by
    rw [real_inner_comm, ← symplecticPairing_def, div_eq_mul_inv, mul_comm]
  simp [jordanPairSymplecticProj_def, smul_smul, h]

/-- `jordanPairSymplecticProj` annihilates `ξ₀` when `gssSlope L ξ₁ ≠ 0`. -/
theorem jordanPairSymplecticProj_apply_left {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H}
    (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ ξ₀ = 0 := by
  rw [jordanPairSymplecticProj_apply, symplecticPairing_eq_gssSlope_of_jordanPair hξ₁,
    symplecticPairing_self_eq_zero hJ, div_self hκ, zero_div, one_smul, zero_smul, sub_self,
    zero_add]

/-- `jordanPairSymplecticProj` annihilates `ξ₁` when `gssSlope L ξ₁ ≠ 0`. -/
theorem jordanPairSymplecticProj_apply_right {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H}
    (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ ξ₁ = 0 := by
  rw [jordanPairSymplecticProj_apply, symplecticPairing_self_eq_zero hJ,
    symplecticPairing_swap hJ ξ₁ ξ₀, symplecticPairing_eq_gssSlope_of_jordanPair hξ₁,
    zero_div, zero_smul, sub_zero, neg_div, div_self hκ, neg_one_smul, add_neg_cancel]

private lemma jordanPairSymplecticProj_mem_symplecticOrthogonal {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H}
    (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) (u : H) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ u ∈
      Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ {ξ₀, ξ₁}) := by
  rw [Submodule.mem_symplecticOrthogonal_iff_symplecticPairing]
  have hω01 := symplecticPairing_eq_gssSlope_of_jordanPair hξ₁
  have h0 : symplecticPairing J ξ₀ (jordanPairSymplecticProj J L ξ₀ ξ₁ u) = 0 := by
    rw [jordanPairSymplecticProj_apply, symplecticPairing_add_right, symplecticPairing_sub_right,
      symplecticPairing_smul_right, symplecticPairing_smul_right,
      symplecticPairing_self_eq_zero hJ, hω01, symplecticPairing_swap hJ u ξ₀,
      mul_zero, sub_zero, div_mul_cancel₀ _ hκ]; ring
  have h1 : symplecticPairing J ξ₁ (jordanPairSymplecticProj J L ξ₀ ξ₁ u) = 0 := by
    rw [jordanPairSymplecticProj_apply, symplecticPairing_add_right, symplecticPairing_sub_right,
      symplecticPairing_smul_right, symplecticPairing_smul_right,
      symplecticPairing_self_eq_zero hJ, symplecticPairing_swap hJ ξ₁ ξ₀, hω01,
      symplecticPairing_swap hJ u ξ₁, mul_zero, add_zero]; field_simp; ring
  intro w hw; rcases _root_.Submodule.mem_span_pair.mp hw with ⟨a, b, rfl⟩
  rw [symplecticPairing_add_left, symplecticPairing_smul_left, symplecticPairing_smul_left,
    h0, h1]; ring

private lemma jordanPairSymplecticProj_eq_self_of_mem {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ v : H}
    (hv : v ∈ Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ {ξ₀, ξ₁})) :
    jordanPairSymplecticProj J L ξ₀ ξ₁ v = v := by
  have hv0 := Submodule.mem_symplecticOrthogonal_iff_symplecticPairing.mp hv ξ₀
    (_root_.Submodule.subset_span (by simp))
  have hv1 := Submodule.mem_symplecticOrthogonal_iff_symplecticPairing.mp hv ξ₁
    (_root_.Submodule.subset_span (by simp))
  rw [jordanPairSymplecticProj_apply, symplecticPairing_swap hJ v ξ₁,
    symplecticPairing_swap hJ v ξ₀, hv0, hv1]; simp

/-- **Idempotence of the Rank-Two Jordan Symplectic Projection.** -/
theorem jordanPairSymplecticProj_comp_self {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H}
    (hξ₁ : L ξ₁ = -J ξ₀) (hκ : gssSlope L ξ₁ ≠ 0) :
    (jordanPairSymplecticProj J L ξ₀ ξ₁).comp (jordanPairSymplecticProj J L ξ₀ ξ₁) =
      jordanPairSymplecticProj J L ξ₀ ξ₁ := by
  ext u
  exact jordanPairSymplecticProj_eq_self_of_mem hJ
    (jordanPairSymplecticProj_mem_symplecticOrthogonal hJ hξ₁ hκ u)

/-- **Kernel of the Rank-Two Jordan Symplectic Projection.** -/
theorem ker_jordanPairSymplecticProj {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H} (hξ₁ : L ξ₁ = -J ξ₀)
    (hκ : gssSlope L ξ₁ ≠ 0) :
    LinearMap.ker (jordanPairSymplecticProj J L ξ₀ ξ₁ : H →ₗ[ℝ] H) =
      _root_.Submodule.span ℝ {ξ₀, ξ₁} := by
  ext u; rw [LinearMap.mem_ker, coe_coe, _root_.Submodule.mem_span_pair]
  refine ⟨fun hu ↦ ⟨symplecticPairing J u ξ₁ / gssSlope L ξ₁,
    -(symplecticPairing J u ξ₀ / gssSlope L ξ₁), ?_⟩, fun ⟨a, b, h⟩ ↦ ?_⟩
  · have heq := (jordanPairSymplecticProj_apply J L ξ₀ ξ₁ u).symm.trans hu
    rw [neg_smul]; exact (sub_eq_zero.mp (by abel_nf at heq ⊢; exact heq)).symm
  · rw [← h, map_add, map_smul, map_smul, jordanPairSymplecticProj_apply_left hJ hξ₁ hκ,
      jordanPairSymplecticProj_apply_right hJ hξ₁ hκ, smul_zero, smul_zero, add_zero]

/-- **Range of the Rank-Two Jordan Symplectic Projection.** -/
theorem range_jordanPairSymplecticProj {J L : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) {ξ₀ ξ₁ : H} (hξ₁ : L ξ₁ = -J ξ₀)
    (hκ : gssSlope L ξ₁ ≠ 0) :
    LinearMap.range (jordanPairSymplecticProj J L ξ₀ ξ₁ : H →ₗ[ℝ] H) =
      Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ {ξ₀, ξ₁}) :=
  _root_.Submodule.ext fun v ↦ LinearMap.mem_range.trans
    ⟨fun ⟨u, hu⟩ ↦ hu ▸ jordanPairSymplecticProj_mem_symplecticOrthogonal hJ hξ₁ hκ u,
      fun hv ↦ ⟨v, jordanPairSymplecticProj_eq_self_of_mem hJ hv⟩⟩

/-- The finite-rank **symplectic Gram matrix** `M_{i j} = symplecticPairing J (ξ i) (ξ j)`. -/
def symplecticGramMatrix {ι : Type*} (J : H →L[ℝ] H) (ξ : ι → H) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ symplecticPairing J (ξ i) (ξ j)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.symplecticGramMatrix`. -/
theorem symplecticGramMatrix_def {ι : Type*} (J : H →L[ℝ] H) (ξ : ι → H) :
    symplecticGramMatrix J ξ = Matrix.of fun i j ↦ symplecticPairing J (ξ i) (ξ j) := by rfl

/-- Entry evaluation of `PaperLib.ContinuousLinearMap.symplecticGramMatrix`. -/
@[simp, grind =] theorem symplecticGramMatrix_apply {ι : Type*}
    (J : H →L[ℝ] H) (ξ : ι → H) (i j : ι) :
    symplecticGramMatrix J ξ i j = symplecticPairing J (ξ i) (ξ j) := by rfl

/-- When `J` is skew-symmetric, `(symplecticGramMatrix J ξ).transpose` equals
`-symplecticGramMatrix J ξ`. -/
theorem transpose_symplecticGramMatrix {ι : Type*} {J : H →L[ℝ] H}
    (hJ : (J : H →ₗ[ℝ] H).IsSkewSymmetric) (ξ : ι → H) :
    (symplecticGramMatrix J ξ).transpose = -symplecticGramMatrix J ξ := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, symplecticGramMatrix_apply,
    symplecticGramMatrix_apply, symplecticPairing_swap hJ]

/-- The finite-rank symplectic span projection
`Q_ξ(u) = ∑ i, ∑ j, (W i j * symplecticPairing J (ξ j) u) • ξ i`. -/
noncomputable def symplecticSpanProj {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) : H →L[ℝ] H :=
  ∑ i : ι, ∑ j : ι, W i j • (innerSL ℝ (J (ξ j))).smulRight (ξ i)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.symplecticSpanProj`. -/
theorem symplecticSpanProj_def {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) :
    symplecticSpanProj J ξ W =
      ∑ i : ι, ∑ j : ι, W i j • (innerSL ℝ (J (ξ j))).smulRight (ξ i) := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.symplecticSpanProj`. -/
@[simp, grind =] theorem symplecticSpanProj_apply {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) (u : H) :
    symplecticSpanProj J ξ W u =
      ∑ i : ι, ∑ j : ι, (W i j * symplecticPairing J (ξ j) u) • ξ i := by
  rw [symplecticSpanProj_def]
  simp only [sum_apply, smul_apply, smulRight_apply, innerSL_apply_apply,
    ← symplecticPairing_def, mul_smul]

/-- The complementary symplectic projection `P_ξ = id - Q_ξ` onto
`PaperLib.Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ))`. -/
noncomputable def symplecticCompProj {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) : H →L[ℝ] H :=
  _root_.ContinuousLinearMap.id ℝ H - symplecticSpanProj J ξ W

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.symplecticCompProj`. -/
theorem symplecticCompProj_def {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) :
    symplecticCompProj J ξ W =
      _root_.ContinuousLinearMap.id ℝ H - symplecticSpanProj J ξ W := by rfl

/-- Pointwise evaluation of `PaperLib.ContinuousLinearMap.symplecticCompProj`. -/
@[grind =] theorem symplecticCompProj_apply {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) (u : H) :
    symplecticCompProj J ξ W u = u - symplecticSpanProj J ξ W u := by rfl

/-- Every value `symplecticSpanProj J ξ W u` lies in `_root_.Submodule.span ℝ (Set.range ξ)`. -/
theorem symplecticSpanProj_mem_span {ι : Type*} [Fintype ι]
    (J : H →L[ℝ] H) (ξ : ι → H) (W : Matrix ι ι ℝ) (u : H) :
    symplecticSpanProj J ξ W u ∈ _root_.Submodule.span ℝ (Set.range ξ) := by
  rw [symplecticSpanProj_apply]
  exact _root_.Submodule.sum_mem _ fun i _ ↦ _root_.Submodule.sum_mem _ fun _ _ ↦
    _root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span ⟨i, rfl⟩)

/-- Any vector in `symplecticOrthogonal J (span ℝ (range ξ))` lies in the kernel of
`PaperLib.ContinuousLinearMap.symplecticSpanProj`. -/
theorem symplecticSpanProj_eq_zero_of_mem_symplecticOrthogonal {ι : Type*} [Fintype ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ} {v : H}
    (hv : v ∈ Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ))) :
    symplecticSpanProj J ξ W v = 0 := by
  rw [symplecticSpanProj_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Submodule.mem_symplecticOrthogonal_iff_symplecticPairing.mp hv (ξ j)
    (_root_.Submodule.subset_span ⟨j, rfl⟩), mul_zero, zero_smul]

/-- **Linear Independence of Families with Left-Invertible Symplectic Gram Matrix.** -/
theorem linearIndependent_of_symplecticGramMatrix_mul_eq_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hWM : W * symplecticGramMatrix J ξ = 1) : LinearIndependent ℝ ξ := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hMc : ∀ j : ι, ∑ m : ι, symplecticPairing J (ξ j) (ξ m) * c m = 0 := fun j ↦ by
    have hpair : symplecticPairing J (ξ j) (∑ m : ι, c m • ξ m) = 0 := by simp [hc]
    rw [symplecticPairing_def, inner_sum] at hpair
    simpa only [real_inner_smul_right, ← symplecticPairing_def, mul_comm (c _)] using hpair
  calc
    c k = ∑ m : ι, ((1 : Matrix ι ι ℝ) k m) * c m := by simp [Matrix.one_apply]
    _ = ∑ m : ι, (∑ j : ι, W k j * symplecticPairing J (ξ j) (ξ m)) * c m := by
          rw [← hWM]; simp only [Matrix.mul_apply, symplecticGramMatrix_apply]
    _ = ∑ j : ι, W k j * ∑ m : ι, symplecticPairing J (ξ j) (ξ m) * c m := by
          simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = 0 := by simp [hMc]

/-- When `W * symplecticGramMatrix J ξ = 1`, `symplecticSpanProj` fixes every `ξ k`. -/
theorem symplecticSpanProj_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hWM : W * symplecticGramMatrix J ξ = 1) (k : ι) :
    symplecticSpanProj J ξ W (ξ k) = ξ k := by
  rw [symplecticSpanProj_apply]
  have hsum : ∀ i : ι, (∑ j : ι, (W i j * symplecticPairing J (ξ j) (ξ k)) • ξ i) =
      ((W * symplecticGramMatrix J ξ) i k) • ξ i := fun i ↦ by
    rw [← Finset.sum_smul, Matrix.mul_apply]; rfl
  simp_rw [hsum, hWM, Matrix.one_apply, ite_smul, one_smul, zero_smul]; simp

/-- When `W * symplecticGramMatrix J ξ = 1`, `symplecticCompProj` annihilates every `ξ k`. -/
theorem symplecticCompProj_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hWM : W * symplecticGramMatrix J ξ = 1) (k : ι) :
    symplecticCompProj J ξ W (ξ k) = 0 := by
  rw [symplecticCompProj_apply, symplecticSpanProj_apply_basis hWM, sub_self]

/-- When `symplecticGramMatrix J ξ * W = 1`, `Q_ξ(u)` matches `u` against `ξ k` under `ω_J`. -/
theorem symplecticPairing_basis_symplecticSpanProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hMW : symplecticGramMatrix J ξ * W = 1) (k : ι) (u : H) :
    symplecticPairing J (ξ k) (symplecticSpanProj J ξ W u) = symplecticPairing J (ξ k) u := by
  rw [symplecticSpanProj_apply, symplecticPairing_def, inner_sum]
  simp_rw [inner_sum, real_inner_smul_right, ← symplecticPairing_def]
  calc
    ∑ i : ι, ∑ j : ι, (W i j * symplecticPairing J (ξ j) u) *
          symplecticPairing J (ξ k) (ξ i) =
      ∑ j : ι, ((1 : Matrix ι ι ℝ) k j) * symplecticPairing J (ξ j) u := by
      rw [Finset.sum_comm, ← hMW]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [symplecticGramMatrix_apply]; ring
    _ = symplecticPairing J (ξ k) u := by simp [Matrix.one_apply]

/-- **Symplectic Orthogonality of the Complementary Finite-Rank Projection.** -/
theorem symplecticPairing_basis_symplecticCompProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hMW : symplecticGramMatrix J ξ * W = 1) (k : ι) (u : H) :
    symplecticPairing J (ξ k) (symplecticCompProj J ξ W u) = 0 := by
  rw [symplecticCompProj_apply, symplecticPairing_sub_right,
    symplecticPairing_basis_symplecticSpanProj hMW, sub_self]

/-- Every image vector `P_ξ u` belongs to `symplecticOrthogonal J (span ℝ (range ξ))` when
`symplecticGramMatrix J ξ * W = 1`. -/
theorem symplecticCompProj_mem_symplecticOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hMW : symplecticGramMatrix J ξ * W = 1) (u : H) :
    symplecticCompProj J ξ W u ∈
      Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ)) := by
  rw [Submodule.mem_symplecticOrthogonal_iff]; intro w hw
  refine _root_.Submodule.span_induction ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨k, rfl⟩; exact symplecticPairing_basis_symplecticCompProj hMW k u
  · intro x y _ _ hx hy; rw [map_add, inner_add_left, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, real_inner_smul_left, hx, mul_zero]

/-- **Idempotence of `PaperLib.ContinuousLinearMap.symplecticSpanProj`.** -/
theorem symplecticSpanProj_comp_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hMW : symplecticGramMatrix J ξ * W = 1) :
    (symplecticSpanProj J ξ W).comp (symplecticSpanProj J ξ W) = symplecticSpanProj J ξ W := by
  ext u
  have hQP := symplecticSpanProj_eq_zero_of_mem_symplecticOrthogonal (W := W)
    (symplecticCompProj_mem_symplecticOrthogonal hMW u)
  rw [symplecticCompProj_apply, map_sub, sub_eq_zero] at hQP; exact hQP.symm

/-- **Idempotence of `PaperLib.ContinuousLinearMap.symplecticCompProj`.** -/
theorem symplecticCompProj_comp_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hMW : symplecticGramMatrix J ξ * W = 1) :
    (symplecticCompProj J ξ W).comp (symplecticCompProj J ξ W) = symplecticCompProj J ξ W := by
  ext u; simp only [comp_apply, symplecticCompProj_apply]
  have hQQ := DFunLike.congr_fun (symplecticSpanProj_comp_self hMW) u
  simp only [comp_apply] at hQQ; rw [map_sub, hQQ, sub_self, sub_zero]

private lemma symplecticSpanProj_eq_self_of_mem_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hWM : W * symplecticGramMatrix J ξ = 1) {v : H}
    (hv : v ∈ _root_.Submodule.span ℝ (Set.range ξ)) : symplecticSpanProj J ξ W v = v := by
  refine _root_.Submodule.span_induction ?_ (by simp) ?_ ?_ hv
  · rintro _ ⟨k, rfl⟩; exact symplecticSpanProj_apply_basis hWM k
  · intro x y _ _ hx hy; rw [map_add, hx, hy]
  · intro c x _ hx; rw [map_smul, hx]

/-- **Range of `PaperLib.ContinuousLinearMap.symplecticSpanProj`.** -/
theorem range_symplecticSpanProj {ι : Type*} [Fintype ι] [DecidableEq ι] {J : H →L[ℝ] H}
    {ξ : ι → H} {W : Matrix ι ι ℝ} (hWM : W * symplecticGramMatrix J ξ = 1) :
    LinearMap.range (symplecticSpanProj J ξ W : H →ₗ[ℝ] H) =
      _root_.Submodule.span ℝ (Set.range ξ) :=
  _root_.Submodule.ext fun v ↦ LinearMap.mem_range.trans
    ⟨fun ⟨u, hu⟩ ↦ hu ▸ symplecticSpanProj_mem_span J ξ W u,
      fun hv ↦ ⟨v, symplecticSpanProj_eq_self_of_mem_span hWM hv⟩⟩

/-- **Kernel of `PaperLib.ContinuousLinearMap.symplecticCompProj`.** -/
theorem ker_symplecticCompProj {ι : Type*} [Fintype ι] [DecidableEq ι] {J : H →L[ℝ] H}
    {ξ : ι → H} {W : Matrix ι ι ℝ} (hWM : W * symplecticGramMatrix J ξ = 1) :
    LinearMap.ker (symplecticCompProj J ξ W : H →ₗ[ℝ] H) =
      _root_.Submodule.span ℝ (Set.range ξ) := by
  ext v; rw [LinearMap.mem_ker, coe_coe, symplecticCompProj_apply, sub_eq_zero]
  exact ⟨fun hv ↦ hv ▸ symplecticSpanProj_mem_span J ξ W v,
    fun hv ↦ (symplecticSpanProj_eq_self_of_mem_span hWM hv).symm⟩

/-- **Kernel of `PaperLib.ContinuousLinearMap.symplecticSpanProj`.** -/
theorem ker_symplecticSpanProj {ι : Type*} [Fintype ι] [DecidableEq ι] {J : H →L[ℝ] H}
    {ξ : ι → H} {W : Matrix ι ι ℝ} (hMW : symplecticGramMatrix J ξ * W = 1) :
    LinearMap.ker (symplecticSpanProj J ξ W : H →ₗ[ℝ] H) =
      Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ)) := by
  ext v; rw [LinearMap.mem_ker, coe_coe]
  refine ⟨fun hv ↦ ?_, symplecticSpanProj_eq_zero_of_mem_symplecticOrthogonal⟩
  have hPv : symplecticCompProj J ξ W v = v := by simp [symplecticCompProj_apply, hv]
  exact hPv ▸ symplecticCompProj_mem_symplecticOrthogonal hMW v

/-- **Range of `PaperLib.ContinuousLinearMap.symplecticCompProj`.** -/
theorem range_symplecticCompProj {ι : Type*} [Fintype ι] [DecidableEq ι] {J : H →L[ℝ] H}
    {ξ : ι → H} {W : Matrix ι ι ℝ} (hMW : symplecticGramMatrix J ξ * W = 1) :
    LinearMap.range (symplecticCompProj J ξ W : H →ₗ[ℝ] H) =
      Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ)) := by
  ext v; rw [LinearMap.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ symplecticCompProj_mem_symplecticOrthogonal hMW u,
    fun hv ↦ ⟨v, ?_⟩⟩
  rw [coe_coe, symplecticCompProj_apply,
    symplecticSpanProj_eq_zero_of_mem_symplecticOrthogonal hv, sub_zero]

/-- **Internal Symplectic Direct-Sum Decomposition.** -/
theorem isCompl_span_symplecticOrthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : H →L[ℝ] H} {ξ : ι → H} {W : Matrix ι ι ℝ}
    (hWM : W * symplecticGramMatrix J ξ = 1) (hMW : symplecticGramMatrix J ξ * W = 1) :
    IsCompl (_root_.Submodule.span ℝ (Set.range ξ))
      (Submodule.symplecticOrthogonal J (_root_.Submodule.span ℝ (Set.range ξ))) := by
  refine IsCompl.of_eq (eq_bot_iff.mpr fun v ⟨hv_span, hv_orth⟩ ↦ ?_)
    (eq_top_iff.mpr fun u _ ↦ ?_)
  · exact (_root_.Submodule.mem_bot ℝ).mpr
      ((symplecticSpanProj_eq_self_of_mem_span hWM hv_span).symm.trans
        (symplecticSpanProj_eq_zero_of_mem_symplecticOrthogonal (W := W) hv_orth))
  · have hdecomp : symplecticSpanProj J ξ W u + symplecticCompProj J ξ W u = u := by
      simp [symplecticCompProj_apply]
    exact hdecomp ▸ _root_.Submodule.add_mem_sup (symplecticSpanProj_mem_span J ξ W u)
      (symplecticCompProj_mem_symplecticOrthogonal hMW u)

end JordanChainAndProjection

section PlanarWitnesses

/-- Standard quarter-turn complex structure `J(x₀, x₁) = (-x₁, x₀)` on `ℝ²`. -/
noncomputable def planarSymplecticJ :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 0 (1 : ℝ)) +
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.planarSymplecticJ`. -/
theorem planarSymplecticJ_def :
    planarSymplecticJ =
      -(EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 0 (1 : ℝ)) +
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single 1 (1 : ℝ)) := by rfl

/-- First coordinate of `PaperLib.ContinuousLinearMap.planarSymplecticJ`. -/
@[simp, grind =] theorem planarSymplecticJ_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticJ x 0 = -x 1 := by simp [planarSymplecticJ_def, (by decide : (0 : Fin 2) ≠ 1)]

/-- Second coordinate of `PaperLib.ContinuousLinearMap.planarSymplecticJ`. -/
@[simp, grind =] theorem planarSymplecticJ_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarSymplecticJ x 1 = x 0 := by simp [planarSymplecticJ_def, (by decide : (1 : Fin 2) ≠ 0)]

/-- Coordinate vector action of `PaperLib.ContinuousLinearMap.planarSymplecticJ`. -/
@[simp, grind =] theorem planarSymplecticJ_toLp (x₀ x₁ : ℝ) :
    planarSymplecticJ (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![-x₁, x₀] := by
  ext i; fin_cases i <;> simp

/-- `planarSymplecticJ` is an orthogonal complex structure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOrthogonalComplexStructure_planarSymplecticJ :
    IsOrthogonalComplexStructure planarSymplecticJ := by
  rw [isOrthogonalComplexStructure_iff, LinearMap.isSkewSymmetric_iff]
  refine ⟨fun x y ↦ ?_, by ext x i; fin_cases i <;> simp⟩
  simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, planarSymplecticJ_apply_zero,
    planarSymplecticJ_apply_one, RCLike.inner_apply, conj_trivial]; ring

/-- The zero operator on `EuclideanSpace ℝ (Fin 2)` is not an orthogonal complex structure. -/
theorem not_isOrthogonalComplexStructure_zero :
    ¬ IsOrthogonalComplexStructure
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun h.comp_self (WithLp.toLp 2 ![1, 0]))
  simp at h0

/-- Non-vacuity witness: an orthogonal complex structure exists on `ℝ²`. -/
theorem exists_isOrthogonalComplexStructure_planar :
    ∃ J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      IsOrthogonalComplexStructure J :=
  ⟨planarSymplecticJ, isOrthogonalComplexStructure_planarSymplecticJ⟩

/-- Non-tautology witness: a non-orthogonal-complex-structure operator exists on `ℝ²`. -/
theorem exists_not_isOrthogonalComplexStructure_planar :
    ∃ J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ¬ IsOrthogonalComplexStructure J :=
  ⟨0, not_isOrthogonalComplexStructure_zero⟩

/-- Degenerate symmetric planar shear Hessian `L(x₀, x₁) = (0, -x₁)` on `ℝ²`. -/
noncomputable def planarShearHessian :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.planarShearHessian`. -/
theorem planarShearHessian_def :
    planarShearHessian =
      -(EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 1 (1 : ℝ)) := by rfl

/-- First coordinate of `PaperLib.ContinuousLinearMap.planarShearHessian`. -/
@[simp, grind =] theorem planarShearHessian_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearHessian x 0 = 0 := by simp [planarShearHessian_def, (by decide : (0 : Fin 2) ≠ 1)]

/-- Second coordinate of `PaperLib.ContinuousLinearMap.planarShearHessian`. -/
@[simp, grind =] theorem planarShearHessian_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarShearHessian x 1 = -x 1 := by simp [planarShearHessian_def]

/-- Coordinate vector action of `PaperLib.ContinuousLinearMap.planarShearHessian`. -/
@[simp, grind =] theorem planarShearHessian_toLp (x₀ x₁ : ℝ) :
    planarShearHessian (WithLp.toLp 2 ![x₀, x₁]) = WithLp.toLp 2 ![0, -x₁] := by
  ext i; fin_cases i <;> simp

/-- `planarShearHessian` is symmetric on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isSymmetric_planarShearHessian :
    (planarShearHessian :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
  fun x y ↦ by
    simp only [coe_coe, PiLp.inner_apply, Fin.sum_univ_two, planarShearHessian_apply_zero,
      planarShearHessian_apply_one, RCLike.inner_apply, conj_trivial]; ring

/-- The Weinstein generator `A = J ∘ L_{\mathrm{sh}}` acts as `(x₀, x₁) ↦ (x₁, 0)`. -/
theorem weinsteinGenerator_planarShear_toLp (x₀ x₁ : ℝ) :
    weinsteinGenerator planarSymplecticJ planarShearHessian (WithLp.toLp 2 ![x₀, x₁]) =
      WithLp.toLp 2 ![x₁, 0] := by
  rw [weinsteinGenerator_apply, planarShearHessian_toLp, planarSymplecticJ_toLp, neg_neg]

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` lies in `genKer 2` of the shear generator. -/
theorem genKer_two_planarShear_eq_top :
    genKer (weinsteinGenerator planarSymplecticJ planarShearHessian) 2 = ⊤ := by
  ext x; simp only [mem_genKer_iff, _root_.Submodule.mem_top, iff_true]
  ext i; fin_cases i <;> simp [sq, weinsteinGenerator_apply]

/-- Strict generalized-kernel inclusion `genKer 1 < genKer 2` for the planar shear generator. -/
theorem genKer_one_lt_genKer_two_planarShear :
    genKer (weinsteinGenerator planarSymplecticJ planarShearHessian) 1 <
      genKer (weinsteinGenerator planarSymplecticJ planarShearHessian) 2 := by
  refine lt_of_le_of_ne
    (genKer_mono (weinsteinGenerator planarSymplecticJ planarShearHessian) (by decide))
    fun heq ↦ ?_
  have hmem : (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      genKer (weinsteinGenerator planarSymplecticJ planarShearHessian) 1 := by
    rw [heq, genKer_two_planarShear_eq_top]; trivial
  rw [mem_genKer_iff, pow_one, weinsteinGenerator_planarShear_toLp] at hmem
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmem; simp at h0

/-- Exact Weinstein slope `gssSlope planarShearHessian (0, 1) = 1 > 0` for `ξ₁ = (0, 1)`. -/
theorem planarShearHessian_gssSlope_eq_one :
    gssSlope planarShearHessian (WithLp.toLp 2 ![0, 1]) = 1 := by
  rw [gssSlope_def, planarShearHessian_toLp, EuclideanSpace.inner_toLp_toLp]; norm_num

/-- For the identity Hessian on `EuclideanSpace ℝ (Fin 2)`, the Weinstein generator is `J`. -/
@[simp, grind =] theorem weinsteinGenerator_planarId_eq :
    weinsteinGenerator planarSymplecticJ
      (_root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = planarSymplecticJ := by
  ext x i; simp [weinsteinGenerator_apply]

/-- Every iterated generalized kernel of `weinsteinGenerator planarSymplecticJ id` is `⊥`. -/
theorem genKer_weinsteinGenerator_planarId_eq_bot (k : ℕ) :
    genKer (weinsteinGenerator planarSymplecticJ
      (_root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) k = ⊥ := by
  rw [weinsteinGenerator_planarId_eq]; ext x; rw [mem_genKer_iff, _root_.Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  induction k with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp] at hx
    exact ih (isOrthogonalComplexStructure_planarSymplecticJ.injective (by simpa using hx))

/-- The identity Hessian on `EuclideanSpace ℝ (Fin 2)` satisfies `LowerFormBoundOn ⊤ 1`. -/
theorem lowerFormBoundOn_planarId_top :
    (_root_.ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).LowerFormBoundOn ⊤ 1 := by
  rw [lowerFormBoundOn_iff]; intro x _; simp

end PlanarWitnesses

end ContinuousLinearMap

end PaperLib
