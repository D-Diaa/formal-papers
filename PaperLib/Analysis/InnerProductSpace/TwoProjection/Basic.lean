module

public import PaperLib.Analysis.InnerProductSpace.HalmosTwoSubspaces
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Ando's Oblique Projections, the Duncan--Taylor Identity, and Two-Projection Eigenvalue Relations

Bounded-operator theory for oblique projections, bounded reflections, and pairs of orthogonal
projections on a complete complex Hilbert space $H$:

1. **Ando's oblique projections and polar symmetry** (`ContinuousLinearMap`): for a bounded
   idempotent $Q^2 = Q$, $\mathrm{ran}(Q) = \ker(I - Q)$ is closed, $Q + Q^* - I$ is invertible,
   and $P_{\mathrm{ran}(Q)} = Q(Q + Q^* - I)^{-1}$, $P_{\ker(Q)} = (I - Q)(I - Q - Q^*)^{-1}$; for
   a reflection $R^2 = I$, $R + R^*$ is invertible, $P_{\ker(R \mp I)} = (R \pm I)(R + R^*)^{-1}$
   (up to sign), and its polar factor $\rho$ is a symmetry satisfying $\rho R \rho = R^*$.
2. **Duncan--Taylor norm identity** (`ClosedSubmodule`): $\|P + Q\| = 1 + \|PQ\|$ for $N, M \neq 0$.
3. **Davis eigenvalue relations** (`ClosedSubmodule`): $PQPf = f \iff f \in N \cap M$, eigenvalue
   transfers between $PQP$ ($\mu \notin \{0, 1\}$) and $P - Q$ ($\pm\sqrt{1 - \mu}$), and exact
   eigenvalue equivalences between $P - Q$ and $P + Q$ for $0 < |\lambda| < 1$ and $\lambda = 0$.
4. **Finite-dimensional witnesses** (`ClosedSubmodule`): witnesses on `EuclideanSpace ℂ (Fin 2)`
   and `ℂ` separating $\sqrt{1 - \lambda}$ from $\sqrt{1 - \lambda^2}$ and $\lambda = 0$.

## Main declarations

* `ContinuousLinearMap.isClosed_range_of_isIdempotentElem`,
  `ContinuousLinearMap.isUnit_add_adjoint_sub_one_of_isIdempotentElem`,
  `ContinuousLinearMap.starProjection_range_of_isIdempotentElem`,
  `ContinuousLinearMap.starProjection_ker_of_isIdempotentElem`,
  `ContinuousLinearMap.isUnit_add_adjoint_of_sq_eq_one`,
  `ContinuousLinearMap.starProjection_ker_sub_one_of_sq_eq_one`,
  `ContinuousLinearMap.starProjection_ker_add_one_of_sq_eq_one`,
  `ContinuousLinearMap.isSelfAdjoint_polarFactor_of_sq_eq_one`,
  `ContinuousLinearMap.polarFactor_sq_eq_one_of_sq_eq_one`,
  `ContinuousLinearMap.polarFactor_mul_self_mul_polarFactor_of_sq_eq_one`.
* `ClosedSubmodule.norm_proj_add_proj`.
* `ClosedSubmodule.proj_mul_proj_mul_proj_apply_eq_self_iff`,
  `ClosedSubmodule.eigenvalue_proj_sub_proj_of_proj_mul_proj_mul_proj`,
  `ClosedSubmodule.eigenvalue_proj_mul_proj_mul_proj_of_proj_sub_proj`,
  `ClosedSubmodule.exists_eigenvalue_proj_add_proj_iff_eigenvalue_proj_sub_proj`,
  `ClosedSubmodule.exists_zero_eigenvalue_proj_sub_proj_iff`.
* `ClosedSubmodule.exists_finTwo_proj_mul_proj_mul_proj_half_witness`,
  `ClosedSubmodule.exists_complex_zero_eigenvalue_proj_sub_proj_not_zero_eigenvalue_add`.
-/

@[expose] public section
noncomputable section

open InnerProductSpace
open scoped InnerProduct InnerProductSpace

/-! ### Part 1: Ando's Oblique Projections and Polar Symmetry of Reflections -/

namespace ContinuousLinearMap

section IdempotentPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma range_eq_ker_one_sub_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : Q * Q = Q) :
    Q.range = (1 - Q).ker := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker, coe_coe]
    change Q x - (Q * Q) x = 0
    rw [hQ, sub_self]
  · have hsub : y - Q y = 0 := by simpa [LinearMap.mem_ker] using hy
    exact (sub_eq_zero.mp hsub).symm

/-- The range of a bounded idempotent `Q` (`Q * Q = Q`) coincides with `ker (1 - Q)` and is
therefore topologically closed. -/
theorem isClosed_range_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : Q * Q = Q) :
    IsClosed (Q.range : Set H) := by
  rw [range_eq_ker_one_sub_of_isIdempotentElem hQ]
  exact (1 - Q).isClosed_ker

end IdempotentPreHilbert

section AndoAndPolar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma ringInverse_eq_of_mul_eq_one {A B : H →L[ℂ] H} (hAB : A * B = 1) (hBA : B * A = 1) :
    Ring.inverse A = B :=
  Ring.inverse_unit ⟨A, B, hAB, hBA⟩

omit [CompleteSpace H] in
private lemma starProjection_congr {U V : Submodule ℂ H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h; rfl

private lemma isSelfAdjoint_add_adjoint_sub_one (Q : H →L[ℂ] H) :
    IsSelfAdjoint (Q + Q.adjoint - 1) := by
  rw [isSelfAdjoint_iff', map_sub, map_add, adjoint_adjoint, adjoint_one, add_comm]

/-- For every bounded idempotent `Q` (`Q * Q = Q`), the self-adjoint operator `Q + Q.adjoint - 1`
is invertible. -/
theorem isUnit_add_adjoint_sub_one_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : Q * Q = Q) :
    IsUnit (Q + Q.adjoint - 1) := by
  set A : H →L[ℂ] H := Q + Q.adjoint - 1
  set D : H →L[ℂ] H := Q - Q.adjoint
  have hQadj : Q.adjoint * Q.adjoint = Q.adjoint := by
    rw [mul_def, ← adjoint_comp, ← mul_def, hQ]
  have hAsq : A * A = 1 + D.adjoint * D := by
    have hDadj : D.adjoint = -D := by simp only [D, map_sub, adjoint_adjoint, neg_sub]
    have h1 : A * A = 1 - D * D := by dsimp only [A, D]; noncomm_ring; rw [hQ, hQadj]; abel
    rw [h1, hDadj, neg_mul]; abel
  have hAA_sp : IsStrictlyPositive (A * A) := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, 1, zero_lt_one, fun x ↦ ?_⟩
    · have hAsa := isSelfAdjoint_add_adjoint_sub_one Q
      rw [isSelfAdjoint_iff', mul_def, adjoint_comp, hAsa.adjoint_eq, ← mul_def]
    · rw [hAsq, add_apply, one_apply_eq_self, mul_def, comp_apply, inner_add_right,
        adjoint_inner_right, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq, one_mul]
      exact le_add_of_nonneg_right (sq_nonneg ‖D x‖)
  exact ((Commute.refl A).isUnit_mul_iff.mp hAA_sp.isUnit).1

/-- Ando's oblique-projection formula for the range of a bounded idempotent `Q`:
`Q.range.starProjection = Q * Ring.inverse (Q + Q.adjoint - 1)`. -/
theorem starProjection_range_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : Q * Q = Q) :
    let _ : CompleteSpace Q.range := (isClosed_range_of_isIdempotentElem hQ).completeSpace_coe
    Q.range.starProjection = Q * Ring.inverse (Q + Q.adjoint - 1) := by
  intro _
  set A : H →L[ℂ] H := Q + Q.adjoint - 1
  have hA : IsUnit A := isUnit_add_adjoint_sub_one_of_isIdempotentElem hQ
  set Ainv : H →L[ℂ] H := Ring.inverse A
  have hAAinv : A * Ainv = 1 := Ring.mul_inverse_cancel A hA
  have hAinvA : Ainv * A = 1 := Ring.inverse_mul_cancel A hA
  have hAsa : IsSelfAdjoint A := isSelfAdjoint_add_adjoint_sub_one Q
  have hAinv_sa : IsSelfAdjoint Ainv := by
    rw [isSelfAdjoint_iff']
    refine (ringInverse_eq_of_mul_eq_one ?_ ?_).symm
    · rw [← hAsa.adjoint_eq, mul_def, ← adjoint_comp, ← mul_def, hAinvA, adjoint_one]
    · rw [← hAsa.adjoint_eq, mul_def, ← adjoint_comp, ← mul_def, hAAinv, adjoint_one]
  have hAQ : A * Q = Q.adjoint * A := by
    have hQadj : Q.adjoint * Q.adjoint = Q.adjoint := by
      rw [mul_def, ← adjoint_comp, ← mul_def, hQ]
    dsimp only [A]; noncomm_ring; rw [hQ, hQadj]; abel
  have hP_eq : Q * Ainv = Ainv * Q.adjoint := by
    calc Q * Ainv = (Ainv * A) * (Q * Ainv) := by rw [hAinvA, one_mul]
      _ = Ainv * (A * Q) * Ainv := by simp only [mul_assoc]
      _ = Ainv * Q.adjoint * (A * Ainv) := by rw [hAQ]; simp only [mul_assoc]
      _ = Ainv * Q.adjoint := by rw [hAAinv, mul_one]
  have hPsa : IsSelfAdjoint (Q * Ainv) := isSelfAdjoint_iff'.mpr <| by
    calc (Q * Ainv).adjoint = Ainv.adjoint * Q.adjoint := by rw [mul_def, adjoint_comp, ← mul_def]
      _ = Q * Ainv := by rw [hAinv_sa.adjoint_eq, hP_eq]
  ext x : 1
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · exact ⟨Ainv x, rfl⟩
  · obtain ⟨z, rfl⟩ := hw
    have hQz : Q (Q z) = Q z := DFunLike.congr_fun hQ z
    have hAz : A (Q z) = Q.adjoint (Q z) := by
      change Q (Q z) + Q.adjoint (Q z) - Q z = Q.adjoint (Q z); rw [hQz]; abel
    have hPw : (Q * Ainv) (Q z) = Q z := by
      rw [hP_eq]; change Ainv (Q.adjoint (Q z)) = Q z
      rw [← hAz]; change (Ainv * A) (Q z) = Q z; rw [hAinvA, one_apply_eq_self]
    change ⟪x - (Q * Ainv) x, Q z⟫_ℂ = 0
    rw [inner_sub_left, ← adjoint_inner_right, hPsa.adjoint_eq, hPw, sub_self]

/-- Ando's oblique-projection formula for the kernel of a bounded idempotent `Q`:
`Q.ker.starProjection = (1 - Q) * Ring.inverse (1 - Q - Q.adjoint)`. -/
theorem starProjection_ker_of_isIdempotentElem {Q : H →L[ℂ] H} (hQ : Q * Q = Q) :
    Q.ker.starProjection = (1 - Q) * Ring.inverse (1 - Q - Q.adjoint) := by
  have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by noncomm_ring; rw [hQ]; abel
  let _ : CompleteSpace (1 - Q).range := (isClosed_range_of_isIdempotentElem h1Q).completeSpace_coe
  have hrange_ker : (1 - Q).range = Q.ker := by
    rw [range_eq_ker_one_sub_of_isIdempotentElem h1Q, sub_sub_cancel]
  have hsum : (1 - Q) + (1 - Q).adjoint - 1 = 1 - Q - Q.adjoint := by
    rw [map_sub, adjoint_one]; abel
  have hrange_proj := starProjection_range_of_isIdempotentElem h1Q
  dsimp only at hrange_proj
  rw [← starProjection_congr hrange_ker, hrange_proj, hsum]

omit [CompleteSpace H] in
private lemma isIdempotentElem_half_one_sub {R : H →L[ℂ] H} (hR : R * R = 1) :
    ((2 : ℂ)⁻¹ • (1 - R)) * ((2 : ℂ)⁻¹ • (1 - R)) = (2 : ℂ)⁻¹ • (1 - R) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hsq : (1 - R) * (1 - R) = (2 : ℂ) • (1 - R) := by
    rw [sub_mul, mul_sub, one_mul, mul_sub, mul_one, one_mul, hR, two_smul]; abel
  rw [hsq, smul_smul]; congr 1; norm_num

/-- For every bounded reflection `R` (`R * R = 1`), the self-adjoint operator `R + R.adjoint` is
invertible. -/
theorem isUnit_add_adjoint_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    IsUnit (R + R.adjoint) := by
  set Q : H →L[ℂ] H := (2 : ℂ)⁻¹ • (1 - R)
  have hQunit : IsUnit (Q + Q.adjoint - 1) :=
    isUnit_add_adjoint_sub_one_of_isIdempotentElem (isIdempotentElem_half_one_sub hR)
  have hconj2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp only [map_inv₀, map_ofNat]
  have hhalf : (2 : ℂ)⁻¹ • (1 : H →L[ℂ] H) + (2 : ℂ)⁻¹ • (1 : H →L[ℂ] H) = 1 := by
    rw [← add_smul]; norm_num
  have hQeq : Q + Q.adjoint - 1 = (-(2 : ℂ)⁻¹) • (R + R.adjoint) := by
    calc Q + Q.adjoint - 1
        = (2 : ℂ)⁻¹ • (1 - R) + (2 : ℂ)⁻¹ • (1 - R.adjoint) - 1 := by
            dsimp only [Q]; rw [map_smulₛₗ, hconj2, map_sub, adjoint_one]
      _ = ((2 : ℂ)⁻¹ • 1 + (2 : ℂ)⁻¹ • 1 - 1) - (2 : ℂ)⁻¹ • (R + R.adjoint) := by
            simp only [smul_sub, smul_add]; abel
      _ = (-(2 : ℂ)⁻¹) • (R + R.adjoint) := by rw [hhalf, sub_self, zero_sub, neg_smul]
  rw [hQeq] at hQunit
  obtain ⟨u, hu⟩ := hQunit
  refine isUnit_iff_exists.mpr ⟨(-(2 : ℂ)⁻¹) • (↑u⁻¹ : H →L[ℂ] H), ?_, ?_⟩
  · rw [mul_smul_comm, ← smul_mul_assoc, ← hu]; exact u.mul_inv
  · rw [smul_mul_assoc, ← mul_smul_comm, ← hu]; exact u.inv_mul

/-- Orthogonal projection onto the `+1`-eigenspace `ker (R - 1)` of a bounded reflection `R`:
`(R - 1).ker.starProjection = (1 + R) * Ring.inverse (R + R.adjoint)`. -/
theorem starProjection_ker_sub_one_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    (R - 1).ker.starProjection = (1 + R) * Ring.inverse (R + R.adjoint) := by
  set Q : H →L[ℂ] H := (2 : ℂ)⁻¹ • (1 - R)
  have hQ : Q * Q = Q := isIdempotentElem_half_one_sub hR
  have hker_eq : Q.ker = (R - 1).ker := by
    ext x; change Q x = 0 ↔ (R - 1) x = 0
    simp only [Q, smul_apply, sub_apply, one_apply_eq_self, smul_eq_zero,
      inv_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    exact eq_comm
  have hconj2 : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by simp only [map_inv₀, map_ofNat]
  have hhalf : (2 : ℂ)⁻¹ • (1 : H →L[ℂ] H) + (2 : ℂ)⁻¹ • (1 : H →L[ℂ] H) = 1 := by
    rw [← add_smul]; norm_num
  have h1subQ : 1 - Q = (2 : ℂ)⁻¹ • (1 + R) := by
    calc 1 - Q = (2 : ℂ)⁻¹ • 1 + (2 : ℂ)⁻¹ • 1 - (2 : ℂ)⁻¹ • (1 - R) := by rw [hhalf]
      _ = (2 : ℂ)⁻¹ • (1 + R) := by simp only [smul_sub, smul_add]; abel
  have hden : 1 - Q - Q.adjoint = (2 : ℂ)⁻¹ • (R + R.adjoint) := by
    calc 1 - Q - Q.adjoint
        = ((2 : ℂ)⁻¹ • 1 + (2 : ℂ)⁻¹ • 1) - (2 : ℂ)⁻¹ • (1 - R) -
            (2 : ℂ)⁻¹ • (1 - R.adjoint) := by
            rw [hhalf]; dsimp only [Q]; rw [map_smulₛₗ, hconj2, map_sub, adjoint_one]
      _ = (2 : ℂ)⁻¹ • (R + R.adjoint) := by simp only [smul_sub, smul_add]; abel
  have hRunit : IsUnit (R + R.adjoint) := isUnit_add_adjoint_of_sq_eq_one hR
  have hinv_smul : Ring.inverse ((2 : ℂ)⁻¹ • (R + R.adjoint)) =
      (2 : ℂ) • Ring.inverse (R + R.adjoint) := by
    refine ringInverse_eq_of_mul_eq_one ?_ ?_
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
        Ring.mul_inverse_cancel _ hRunit]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        Ring.inverse_mul_cancel _ hRunit]
  rw [← starProjection_congr hker_eq, starProjection_ker_of_isIdempotentElem hQ, hden, h1subQ,
    hinv_smul, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Orthogonal projection onto the `-1`-eigenspace `ker (R + 1)` of a bounded reflection `R`:
`(R + 1).ker.starProjection = (R - 1) * Ring.inverse (R + R.adjoint)`. -/
theorem starProjection_ker_add_one_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    (R + 1).ker.starProjection = (R - 1) * Ring.inverse (R + R.adjoint) := by
  have hnegR : (-R) * (-R) = 1 := by simpa only [neg_mul_neg] using hR
  have hker_eq : (-R - 1).ker = (R + 1).ker := by
    ext x; change (-R - 1) x = 0 ↔ (R + 1) x = 0
    rw [sub_apply, neg_apply, one_apply_eq_self, add_apply, one_apply_eq_self,
      show -R x - x = -(R x + x) by abel, neg_eq_zero]
  have hRunit : IsUnit (R + R.adjoint) := isUnit_add_adjoint_of_sq_eq_one hR
  have hinv_neg : Ring.inverse (-R + (-R).adjoint) = -Ring.inverse (R + R.adjoint) := by
    rw [map_neg, ← neg_add]
    exact ringInverse_eq_of_mul_eq_one
      (by rw [neg_mul_neg, Ring.mul_inverse_cancel _ hRunit])
      (by rw [neg_mul_neg, Ring.inverse_mul_cancel _ hRunit])
  rw [← starProjection_congr hker_eq, starProjection_ker_sub_one_of_sq_eq_one hnegR, hinv_neg,
    mul_neg, ← neg_mul, show -(1 + -R) = R - 1 by abel]

/-- The polar factor of a bounded reflection `R` (`R * R = 1`) is self-adjoint. -/
theorem isSelfAdjoint_polarFactor_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    IsSelfAdjoint R.polarFactor := by
  have hRinv : R.IsInvertible := isInvertible_iff_isUnit.mpr (isUnit_iff_exists.mpr ⟨R, hR, hR⟩)
  have hmod_unit : IsUnit R.modulus := (R.isStrictlyPositive_modulus_of_isInvertible hRinv).isUnit
  have hmod_inv_pos : (Ring.inverse R.modulus).IsPositive :=
    nonneg_iff_isPositive.mp
      (R.isStrictlyPositive_modulus_of_isInvertible hRinv).ringInverse.nonneg
  have hmod_inv_sq :
      Ring.inverse R.modulus ∘L Ring.inverse R.modulus = (R.adjoint)† ∘L R.adjoint := by
    have hRadj : R.adjoint * R.adjoint = 1 := by
      rw [mul_def, ← adjoint_comp, ← mul_def, hR, adjoint_one]
    have hmul : (R.adjoint * R) * (R * R.adjoint) = 1 := by
      calc (R.adjoint * R) * (R * R.adjoint) = R.adjoint * (R * R) * R.adjoint := by
            simp only [mul_assoc]
        _ = 1 := by rw [hR, mul_one, hRadj]
    have hmul' : (R * R.adjoint) * (R.adjoint * R) = 1 := by
      calc (R * R.adjoint) * (R.adjoint * R) = R * (R.adjoint * R.adjoint) * R := by
            simp only [mul_assoc]
        _ = 1 := by rw [hRadj, mul_one, hR]
    have hmod_sq_inv : Ring.inverse (R.modulus * R.modulus) = R * R.adjoint := by
      rw [mul_def, modulus_comp_modulus, ← mul_def]; exact ringInverse_eq_of_mul_eq_one hmul hmul'
    have hinv_sq : Ring.inverse R.modulus * Ring.inverse R.modulus =
        Ring.inverse (R.modulus * R.modulus) := by
      refine (ringInverse_eq_of_mul_eq_one ?_ ?_).symm
      · rw [mul_assoc, ← mul_assoc R.modulus (Ring.inverse R.modulus),
          Ring.mul_inverse_cancel _ hmod_unit, one_mul, Ring.mul_inverse_cancel _ hmod_unit]
      · rw [mul_assoc, ← mul_assoc (Ring.inverse R.modulus) R.modulus,
          Ring.inverse_mul_cancel _ hmod_unit, one_mul, Ring.inverse_mul_cancel _ hmod_unit]
    rw [← mul_def, hinv_sq, hmod_sq_inv, mul_def, adjoint_adjoint]
  have hinv_eq_mod_adj : Ring.inverse R.modulus = (R.adjoint).modulus :=
    eq_modulus_iff.mpr ⟨hmod_inv_pos, hmod_inv_sq⟩
  have hpol_adj : R.polarFactor = R.polarFactor.adjoint := by
    calc R.polarFactor = R ∘L Ring.inverse R.modulus := R.polarFactor_eq_comp_inverse hmod_unit
      _ = R ∘L (R.adjoint).modulus := by rw [hinv_eq_mod_adj]
      _ = R ∘L (R ∘L R.polarFactor.adjoint) := by rw [R.modulus_adjoint]
      _ = (R * R) ∘L R.polarFactor.adjoint := by rw [← comp_assoc, ← mul_def R R]
      _ = R.polarFactor.adjoint := by rw [hR, one_def, id_comp]
  exact isSelfAdjoint_iff'.mpr hpol_adj.symm

/-- The polar factor of a bounded reflection `R` (`R * R = 1`) is itself a reflection:
`R.polarFactor * R.polarFactor = 1`. -/
theorem polarFactor_sq_eq_one_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    R.polarFactor * R.polarFactor = 1 := by
  have hker : R.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    have hRx : R x = 0 := hx
    calc x = (R * R) x := by rw [hR, one_apply_eq_self]
      _ = R (R x) := rfl
      _ = 0 := by rw [hRx, map_zero]
  have hker_orth : R.kerᗮ = ⊤ := by rw [hker, Submodule.bot_orthogonal_eq_top]
  have hproj : R.kerᗮ.starProjection = 1 := by
    rw [starProjection_congr hker_orth, Submodule.starProjection_top']
  have hsa := (isSelfAdjoint_polarFactor_of_sq_eq_one hR).adjoint_eq
  calc R.polarFactor * R.polarFactor = R.polarFactor.adjoint ∘L R.polarFactor := by
        rw [hsa, mul_def]
    _ = 1 := by rw [R.adjoint_polarFactor_comp_polarFactor, hproj]

/-- Polar symmetry of a bounded reflection `R` (`R * R = 1`):
`R.polarFactor * R * R.polarFactor = R.adjoint`. -/
theorem polarFactor_mul_self_mul_polarFactor_of_sq_eq_one {R : H →L[ℂ] H} (hR : R * R = 1) :
    R.polarFactor * R * R.polarFactor = R.adjoint := by
  have hsa := (isSelfAdjoint_polarFactor_of_sq_eq_one hR).adjoint_eq
  have hpm : R.polarFactor * R.modulus = R := by rw [mul_def, R.polarFactor_comp_modulus]
  calc R.polarFactor * R * R.polarFactor
      = R.polarFactor * (R.polarFactor * R.modulus) * R.polarFactor := by rw [hpm]
    _ = (R.polarFactor * R.polarFactor) * R.modulus * R.polarFactor := by simp only [mul_assoc]
    _ = R.modulus ∘L R.polarFactor.adjoint := by
        rw [polarFactor_sq_eq_one_of_sq_eq_one hR, one_mul, hsa, mul_def]
    _ = R.adjoint := R.modulus_comp_adjoint_polarFactor

end AndoAndPolar

end ContinuousLinearMap

/-! ### Part 2: Duncan--Taylor Norm Identity -/

namespace ClosedSubmodule

section DuncanTaylor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_proj_add_proj_le (N M : ClosedSubmodule ℂ H) :
    ‖N.proj + M.proj‖ ≤ 1 + ‖N.proj * M.proj‖ := by
  set P : H →L[ℂ] H := N.proj
  set Q : H →L[ℂ] H := M.proj
  have hP_idem (z : H) : P (P z) = P z := N.proj_apply_idem z
  have hQ_idem (z : H) : Q (Q z) = Q z := M.proj_apply_idem z
  have hP_sym (u v : H) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := N.inner_proj_left_eq_right u v
  have hQ_sym (u v : H) : ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := M.inner_proj_left_eq_right u v
  set B₁ : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := ContinuousLinearMap.blockOp P 0 0 Q
  set B₂ : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    ContinuousLinearMap.blockOp 0 (P * Q) (Q * P) 0
  set B : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := B₁ + B₂
  have hB₁_norm : ‖B₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [B₁, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      zero_apply, add_zero, zero_add]
    exact add_le_add (by nlinarith [N.norm_proj_apply_le x.fst, norm_nonneg (P x.fst)])
      (by nlinarith [M.norm_proj_apply_le x.snd, norm_nonneg (Q x.snd)])
  have hQP_norm : ‖Q * P‖ = ‖P * Q‖ := by
    have hadj : (P * Q).adjoint = Q * P := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
        N.proj_selfAdjoint.adjoint_eq, M.proj_selfAdjoint.adjoint_eq, ContinuousLinearMap.mul_def]
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
  have hB₂_norm : ‖B₂‖ ≤ ‖P * Q‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [B₂, ContinuousLinearMap.blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      zero_apply, add_zero, zero_add]
    have h1 : ‖(P * Q) x.snd‖ ^ 2 ≤ ‖P * Q‖ ^ 2 * ‖x.snd‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) ((P * Q).le_opNorm x.snd) 2).trans_eq (mul_pow _ _ 2)
    have h2 : ‖(Q * P) x.fst‖ ^ 2 ≤ ‖P * Q‖ ^ 2 * ‖x.fst‖ ^ 2 := by
      rw [← hQP_norm]
      exact (pow_le_pow_left₀ (norm_nonneg _) ((Q * P).le_opNorm x.fst) 2).trans_eq (mul_pow _ _ 2)
    linarith
  have hB_norm : ‖B‖ ≤ 1 + ‖P * Q‖ := (norm_add_le B₁ B₂).trans (add_le_add hB₁_norm hB₂_norm)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set v : WithLp 2 (H × H) := WithLp.toLp 2 (P x, Q x)
  have hv_sq : ‖v‖ ^ 2 ≤ ‖(P + Q) x‖ * ‖x‖ := by
    have hnorm_v : ‖v‖ ^ 2 = RCLike.re ⟪x, (P + Q) x⟫_ℂ := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [v, WithLp.toLp_fst, WithLp.toLp_snd, add_apply, inner_add_right, map_add,
        ← inner_self_eq_norm_sq (𝕜 := ℂ), hP_sym, hP_idem, hQ_sym, hQ_idem]
    rw [hnorm_v, mul_comm]; exact (RCLike.re_le_norm _).trans (norm_inner_le_norm x ((P + Q) x))
  have hvBv : ‖(P + Q) x‖ ^ 2 = RCLike.re ⟪v, B v⟫_ℂ := by
    have hB_eq : B = ContinuousLinearMap.blockOp P (P * Q) (Q * P) Q := by
      dsimp only [B, B₁, B₂]
      rw [← ContinuousLinearMap.blockOp_add, add_zero, zero_add, add_zero, zero_add]
    have h1 : ⟪P x, P (Q x)⟫_ℂ = ⟪P x, Q x⟫_ℂ := by rw [← hP_sym, hP_idem]
    have h2 : ⟪Q x, Q (P x)⟫_ℂ = ⟪Q x, P x⟫_ℂ := by rw [← hQ_sym, hQ_idem]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), add_apply, hB_eq, ContinuousLinearMap.inner_blockOp_apply]
    simp only [v, WithLp.toLp_fst, WithLp.toLp_snd]
    change RCLike.re ⟪P x + Q x, P x + Q x⟫_ℂ = RCLike.re
      (⟪P x, P (P x)⟫_ℂ + ⟪P x, P (Q (Q x))⟫_ℂ + ⟪Q x, Q (P (P x))⟫_ℂ + ⟪Q x, Q (Q x)⟫_ℂ)
    rw [hP_idem, hQ_idem, h1, h2, inner_add_left, inner_add_right, inner_add_right]; ring_nf
  have hle : ‖(P + Q) x‖ ^ 2 ≤ (1 + ‖P * Q‖) * (‖(P + Q) x‖ * ‖x‖) :=
    calc ‖(P + Q) x‖ ^ 2 = RCLike.re ⟪v, B v⟫_ℂ := hvBv
      _ ≤ ‖v‖ * ‖B v‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm v (B v))
      _ ≤ ‖B‖ * ‖v‖ ^ 2 := by nlinarith [B.le_opNorm v, norm_nonneg v]
      _ ≤ (1 + ‖P * Q‖) * (‖(P + Q) x‖ * ‖x‖) :=
        mul_le_mul hB_norm hv_sq (sq_nonneg ‖v‖) (by positivity)
  rcases eq_or_ne ((P + Q) x) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hne)).mp (by nlinarith)

omit [CompleteSpace H] in
private lemma norm_inv_smul {v : H} (hv : v ≠ 0) : ‖(‖v‖⁻¹ : ℂ) • v‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma inner_self_proj (N : ClosedSubmodule ℂ H) (u : H) :
    ⟪u, N.proj u⟫_ℂ = ⟪N.proj u, N.proj u⟫_ℂ := by
  calc ⟪u, N.proj u⟫_ℂ = ⟪N.proj u, u⟫_ℂ := (N.inner_proj_left_eq_right u u).symm
    _ = ⟪N.proj (N.proj u), u⟫_ℂ := by rw [N.proj_apply_idem]
    _ = ⟪N.proj u, N.proj u⟫_ℂ := N.inner_proj_left_eq_right _ u

private lemma one_le_norm_proj_add_proj {N M : ClosedSubmodule ℂ H} (hN : N ≠ ⊥) :
    1 ≤ ‖N.proj + M.proj‖ := by
  obtain ⟨w, hwN, hw0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h ↦ hN (ClosedSubmodule.toSubmodule_injective h))
  let u : H := (‖w‖⁻¹ : ℂ) • w
  have hu_norm : ‖u‖ = 1 := norm_inv_smul hw0
  have hPu : N.proj u = u := (N.proj_apply_eq_self_iff).mpr (N.smul_mem _ hwN)
  have hquad : 1 ≤ RCLike.re ⟪u, (N.proj + M.proj) u⟫_ℂ := by
    rw [add_apply, inner_add_right, hPu, inner_self_proj, map_add,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq, hu_norm, one_pow]
    exact le_add_of_nonneg_right (sq_nonneg ‖M.proj u‖)
  calc (1 : ℝ) ≤ RCLike.re ⟪u, (N.proj + M.proj) u⟫_ℂ := hquad
    _ ≤ ‖u‖ * ‖(N.proj + M.proj) u‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖N.proj + M.proj‖ := by
        simpa [hu_norm] using mul_le_mul_of_nonneg_left
          ((N.proj + M.proj).le_opNorm u) (norm_nonneg u)

/-- **Duncan--Taylor Norm Identity.** For nonzero closed subspaces `N, M` of a complete complex
Hilbert space, `‖N.proj + M.proj‖ = 1 + ‖N.proj * M.proj‖`. -/
theorem norm_proj_add_proj {N M : ClosedSubmodule ℂ H} (hN : N ≠ ⊥) (hM : M ≠ ⊥) :
    ‖N.proj + M.proj‖ = 1 + ‖N.proj * M.proj‖ := by
  refine le_antisymm (norm_proj_add_proj_le N M) ?_
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  by_cases hPQ0 : P * Q = 0
  · rw [hPQ0, norm_zero, add_zero, add_comm]
    exact one_le_norm_proj_add_proj hM
  have hP_idem (z : H) : P (P z) = P z := N.proj_apply_idem z
  have hQ_idem (z : H) : Q (Q z) = Q z := M.proj_apply_idem z
  have hP_sym (u v : H) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := N.inner_proj_left_eq_right u v
  have hQ_sym (u v : H) : ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := M.inner_proj_left_eq_right u v
  have h1_le : 1 ≤ ‖P + Q‖ := one_le_norm_proj_add_proj hN
  suffices hPQ : ‖P * Q‖ ≤ ‖P + Q‖ - 1 by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.mpr h1_le) fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  let u : H := (‖z‖⁻¹ : ℂ) • z
  have hu_norm : ‖u‖ = 1 := norm_inv_smul hz0
  suffices hunit : ‖(P * Q) u‖ ≤ ‖P + Q‖ - 1 by
    calc ‖(P * Q) z‖ = ‖(‖z‖ : ℂ) • (P * Q) u‖ := by
          rw [← map_smul, smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz0),
            one_smul]
      _ = ‖z‖ * ‖(P * Q) u‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      _ ≤ (‖P + Q‖ - 1) * ‖z‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hunit (norm_nonneg z)
  rcases eq_or_ne (P (Q u)) 0 with hPQu0 | hPQu_ne
  · change ‖P (Q u)‖ ≤ ‖P + Q‖ - 1; rw [hPQu0, norm_zero]; linarith
  have hQu_ne : Q u ≠ 0 := fun h0 ↦ hPQu_ne (by rw [h0, map_zero])
  let x : H := (‖Q u‖⁻¹ : ℂ) • Q u
  have hx_norm : ‖x‖ = 1 := norm_inv_smul hQu_ne
  have hQx : Q x = x := (M.proj_apply_eq_self_iff).mpr (M.smul_mem _ (M.proj_apply_mem u))
  let α : ℝ := ‖P x‖
  have hPx_ne : P x ≠ 0 := by
    change P ((‖Q u‖⁻¹ : ℂ) • Q u) ≠ 0; rw [map_smul]
    exact smul_ne_zero (by simp [hQu_ne]) hPQu_ne
  have hα_pos : 0 < α := norm_pos_iff.mpr hPx_ne
  have hPQu_le_α : ‖P (Q u)‖ ≤ α := by
    have hQu_le_1 : ‖Q u‖ ≤ 1 := by simpa [hu_norm] using M.norm_proj_apply_le u
    have hPx_eq : ‖P x‖ = ‖Q u‖⁻¹ * ‖P (Q u)‖ := by
      change ‖P ((‖Q u‖⁻¹ : ℂ) • Q u)‖ = _
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    rw [show α = ‖P x‖ from rfl, hPx_eq]
    exact le_mul_of_one_le_left (norm_nonneg _)
      ((one_le_inv₀ (norm_pos_iff.mpr hQu_ne)).mpr hQu_le_1)
  let y : H := (α⁻¹ : ℂ) • P x
  have hy_norm : ‖y‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ hα_pos.ne']
  have hPy : P y = y := (N.proj_apply_eq_self_iff).mpr (N.smul_mem _ (N.proj_apply_mem x))
  have hPx_eq_αy : P x = (α : ℂ) • y := by
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'), one_smul]
  have hinner_xy : ⟪x, y⟫_ℂ = (α : ℂ) := by
    have hxPx : ⟪x, P x⟫_ℂ = (α : ℂ) ^ 2 :=
      (inner_self_proj N x).trans (inner_self_eq_norm_sq_to_K (P x))
    rw [inner_smul_right, hxPx]; field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne']
  have hxy_norm_sq : ‖x + y‖ ^ 2 = 2 * (1 + α) := by
    rw [norm_add_sq (𝕜 := ℂ), hx_norm, hy_norm, hinner_xy, RCLike.re_to_complex,
      Complex.ofReal_re]; ring
  have hPxy_sq : ‖P (x + y)‖ ^ 2 = (1 + α) ^ 2 := by
    have hPxy : P (x + y) = ((1 + α : ℝ) : ℂ) • y := by
      rw [map_add, hPx_eq_αy, hPy, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul,
        add_comm]
    rw [hPxy, norm_smul, hy_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hQxy_sq : (1 + α) ^ 2 ≤ ‖Q (x + y)‖ ^ 2 := by
    have hinner : ⟪x, Q (x + y)⟫_ℂ = ((1 + α : ℝ) : ℂ) := by
      rw [map_add, hQx, inner_add_right, inner_self_eq_norm_sq_to_K, hx_norm, ← hQ_sym, hQx,
        hinner_xy]; push_cast; ring
    have hle_norm : 1 + α ≤ ‖Q (x + y)‖ := by
      calc 1 + α = ‖((1 + α : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        _ = ‖⟪x, Q (x + y)⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖Q (x + y)‖ := by simpa [hx_norm] using norm_inner_le_norm x (Q (x + y))
    exact pow_le_pow_left₀ (by linarith) hle_norm 2
  have hquad_lb : (1 + α) * ‖x + y‖ ^ 2 ≤ RCLike.re ⟪x + y, (P + Q) (x + y)⟫_ℂ := by
    rw [add_apply, inner_add_right, inner_self_proj N (x + y), inner_self_proj M (x + y), map_add,
      inner_self_eq_norm_sq, inner_self_eq_norm_sq, hxy_norm_sq]; nlinarith [hPxy_sq, hQxy_sq]
  have hquad_ub : RCLike.re ⟪x + y, (P + Q) (x + y)⟫_ℂ ≤ ‖P + Q‖ * ‖x + y‖ ^ 2 :=
    calc RCLike.re ⟪x + y, (P + Q) (x + y)⟫_ℂ
        ≤ ‖x + y‖ * ‖(P + Q) (x + y)‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖P + Q‖ * ‖x + y‖ ^ 2 := by nlinarith [(P + Q).le_opNorm (x + y), norm_nonneg (x + y)]
  have h1α_le : 1 + α ≤ ‖P + Q‖ :=
    (mul_le_mul_iff_left₀ (by linarith : 0 < ‖x + y‖ ^ 2)).mp (hquad_lb.trans hquad_ub)
  change ‖P (Q u)‖ ≤ ‖P + Q‖ - 1; linarith

end DuncanTaylor

/-! ### Part 3: Eigenvalue Relations Between `P Q P` and `P ± Q` -/

section EigenvalueRelations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fixed-point characterization of `P Q P`: `(N.proj * M.proj * N.proj) f = f ↔ f ∈ N ⊓ M`. -/
theorem proj_mul_proj_mul_proj_apply_eq_self_iff {N M : ClosedSubmodule ℂ H} {f : H} :
    (N.proj * M.proj * N.proj) f = f ↔ f ∈ N ⊓ M := by
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  have hP_sym (u v : H) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := N.inner_proj_left_eq_right u v
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hfN : f ∈ N := by
      have hmem : P (Q (P f)) ∈ N := N.proj_apply_mem _
      rwa [show P (Q (P f)) = f from hf] at hmem
    have hPf : P f = f := (N.proj_apply_eq_self_iff).mpr hfN
    have hPQf : P (Q f) = f := by
      have h := hf; change P (Q (P f)) = f at h; rwa [hPf] at h
    have hnorm_Q : ‖Q f‖ ^ 2 = ‖f‖ ^ 2 := by
      have hinner : ⟪Q f, Q f⟫_ℂ = ⟪f, f⟫_ℂ :=
        calc ⟪Q f, Q f⟫_ℂ = ⟪f, Q f⟫_ℂ := (inner_self_proj M f).symm
          _ = ⟪P f, Q f⟫_ℂ := by rw [hPf]
          _ = ⟪f, P (Q f)⟫_ℂ := hP_sym f (Q f)
          _ = ⟪f, f⟫_ℂ := by rw [hPQf]
      simpa only [inner_self_eq_norm_sq] using congrArg RCLike.re hinner
    have hfM : f ∈ M := (M.toSubmodule.mem_iff_norm_starProjection f).mpr
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_Q)
    exact ⟨hfN, hfM⟩
  · obtain ⟨hfN, hfM⟩ := hf; change P (Q (P f)) = f
    have hPf : P f = f := (N.proj_apply_eq_self_iff).mpr hfN
    have hQf : Q f = f := (M.proj_apply_eq_self_iff).mpr hfM
    rw [hPf, hQf, hPf]

/-- Every eigenvalue `μ ∉ {0, 1}` of `N.proj * M.proj * N.proj` is real in `(0, 1)` and yields
eigenvectors of `N.proj - M.proj` for both eigenvalues `±√(1 - μ)`. -/
theorem eigenvalue_proj_sub_proj_of_proj_mul_proj_mul_proj {N M : ClosedSubmodule ℂ H} {f : H}
    (hf : f ≠ 0) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1)
    (heig : (N.proj * M.proj * N.proj) f = μ • f) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ (r : ℂ) = μ ∧
      ∃ g₁ g₂ : H, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧
        (N.proj - M.proj) g₁ = (Real.sqrt (1 - r) : ℂ) • g₁ ∧
        (N.proj - M.proj) g₂ = (-(Real.sqrt (1 - r) : ℂ)) • g₂ := by
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  have hQ_idem (z : H) : Q (Q z) = Q z := M.proj_apply_idem z
  have hP_sym (u v : H) : ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ := N.inner_proj_left_eq_right u v
  have hPf : P f = f := by
    have h1 : P (P (Q (P f))) = P (μ • f) := congrArg P heig
    change P (Q (P f)) = μ • f at heig
    rw [N.proj_apply_idem, heig, map_smul] at h1
    exact (smul_right_injective H hμ0 h1).symm
  have hPQf : P (Q f) = μ • f := by
    have h := heig; change P (Q (P f)) = μ • f at h; rwa [hPf] at h
  have hinner : μ * (‖f‖ : ℂ) ^ 2 = (‖Q f‖ : ℂ) ^ 2 :=
    calc μ * (‖f‖ : ℂ) ^ 2 = μ * ⟪f, f⟫_ℂ := congrArg (μ * ·) (inner_self_eq_norm_sq_to_K f).symm
      _ = ⟪f, μ • f⟫_ℂ := (inner_smul_right f f μ).symm
      _ = ⟪f, P (Q f)⟫_ℂ := by rw [hPQf]
      _ = ⟪P f, Q f⟫_ℂ := (hP_sym f (Q f)).symm
      _ = ⟪f, Q f⟫_ℂ := by rw [hPf]
      _ = ⟪Q f, Q f⟫_ℂ := inner_self_proj M f
      _ = (‖Q f‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (Q f)
  have hf_norm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hf)
  set r : ℝ := ‖Q f‖ ^ 2 / ‖f‖ ^ 2
  have hr_eq : (r : ℂ) = μ := by
    have hfn : (‖f‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf))
    apply mul_right_cancel₀ hfn
    push_cast [r]; rw [div_mul_cancel₀ _ hfn]; exact hinner.symm
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) fun h0 ↦ hμ0 (by rw [← hr_eq, ← h0]; simp)
  have hr_lt_one : r < 1 := lt_of_le_of_ne ((div_le_one hf_norm_pos).mpr
    (pow_le_pow_left₀ (norm_nonneg _) (M.norm_proj_apply_le f) 2))
    fun h1 ↦ hμ1 (by rw [← hr_eq, h1]; simp)
  set s : ℝ := Real.sqrt (1 - r)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hr_lt_one)
  have hs_sq : s ^ 2 = 1 - r := Real.sq_sqrt (sub_pos.mpr hr_lt_one).le
  let g₁ : H := ((1 + s : ℝ) : ℂ) • f - Q f; let g₂ : H := ((1 - s : ℝ) : ℂ) • f - Q f
  have hPQf_r : P (Q f) = (r : ℂ) • f := by rw [hr_eq, hPQf]
  have hEig (c : ℝ) :
      (P - Q) ((c : ℂ) • f - Q f) = ((c - r : ℝ) : ℂ) • f + ((1 - c : ℝ) : ℂ) • Q f := by
    rw [sub_apply, map_sub, map_sub, map_smul, map_smul, hPf, hPQf_r, hQ_idem]; push_cast; module
  have hg₁_eig : (P - Q) g₁ = (s : ℂ) • g₁ := by
    dsimp only [g₁]; rw [hEig (1 + s)]
    rw [show ((1 + s - r : ℝ) : ℂ) = (s : ℂ) * ((1 + s : ℝ) : ℂ) from
      by exact_mod_cast (by linarith [hs_sq] : 1 + s - r = s * (1 + s)),
      show ((1 - (1 + s) : ℝ) : ℂ) = -(s : ℂ) from by push_cast; ring,
      ← smul_smul, smul_sub]; module
  have hg₂_eig : (P - Q) g₂ = (-(s : ℂ)) • g₂ := by
    dsimp only [g₂]; rw [hEig (1 - s)]
    rw [show ((1 - s - r : ℝ) : ℂ) = (-(s : ℂ)) * ((1 - s : ℝ) : ℂ) from
      by exact_mod_cast (by linarith [hs_sq] : 1 - s - r = (-s) * (1 - s)),
      show ((1 - (1 - s) : ℝ) : ℂ) = (s : ℂ) from by push_cast; ring,
      ← smul_smul, smul_sub]; module
  have hg_ne (c : ℝ) (hc : c ≠ r) : (c : ℂ) • f - Q f ≠ 0 := fun h0 ↦ by
    have hQf : Q f = (c : ℂ) • f := (sub_eq_zero.mp h0).symm
    have hPQ_eq : (r : ℂ) • f = (c : ℂ) • f :=
      calc (r : ℂ) • f = P (Q f) := hPQf_r.symm
        _ = P ((c : ℂ) • f) := by rw [hQf]
        _ = (c : ℂ) • f := by rw [map_smul, hPf]
    exact hc (Complex.ofReal_injective (smul_left_injective ℂ hf hPQ_eq)).symm
  have hne2 : 1 - s ≠ r := fun _ ↦ by
    have : s = 1 := mul_left_cancel₀ hs_pos.ne' (by nlinarith [hs_sq])
    linarith
  exact ⟨r, hr_pos, hr_lt_one, hr_eq, g₁, g₂, hg_ne (1 + s) (by linarith), hg_ne (1 - s) hne2,
    hg₁_eig, hg₂_eig⟩

/-- Conversely, every eigenvalue `μ ∉ {0, 1, -1}` of `N.proj - M.proj` produces a nonzero
eigenvector `N.proj g` of `N.proj * M.proj * N.proj` with eigenvalue `1 - μ ^ 2`. -/
theorem eigenvalue_proj_mul_proj_mul_proj_of_proj_sub_proj {N M : ClosedSubmodule ℂ H} {g : H}
    (hg : g ≠ 0) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) (hμneg1 : μ ≠ -1)
    (heig : (N.proj - M.proj) g = μ • g) :
    N.proj g ≠ 0 ∧ (N.proj * M.proj * N.proj) (N.proj g) = (1 - μ ^ 2) • (N.proj g) := by
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  have hP_idem (z : H) : P (P z) = P z := N.proj_apply_idem z
  have hQ_idem (z : H) : Q (Q z) = Q z := M.proj_apply_idem z
  have hPQg : P (Q g) = (1 - μ) • P g := by
    have h1 : P (P g - Q g) = P (μ • g) := congrArg P heig
    rw [map_sub, hP_idem, map_smul] at h1
    rw [sub_smul, one_smul]; exact (sub_eq_of_eq_add' (eq_add_of_sub_eq h1)).symm
  have hQPg : Q (P g) = (1 + μ) • Q g := by
    have h1 : Q (P g - Q g) = Q (μ • g) := congrArg Q heig
    rw [map_sub, hQ_idem, map_smul] at h1
    rw [add_smul, one_smul, add_comm]; exact eq_add_of_sub_eq h1
  have hQg_ne : Q g ≠ 0 := fun h0 ↦ by
    have hPg_eq : P g = μ • g := by
      have hsub : P g - Q g = μ • g := heig; rw [h0, sub_zero] at hsub; exact hsub
    have hP2 : P g = μ • P g := by conv_lhs => rw [← hP_idem g, hPg_eq, map_smul]
    have h1sub : (1 - μ) • P g = 0 := by rw [sub_smul, one_smul, ← hP2, sub_self]
    have hPg0 : P g = 0 := (smul_eq_zero.mp h1sub).resolve_left (sub_ne_zero.mpr hμ1.symm)
    rw [hPg0] at hPg_eq
    exact hg ((smul_eq_zero.mp hPg_eq.symm).resolve_left hμ0)
  have hPg_ne : P g ≠ 0 := fun h0 ↦ by
    have hQg : Q g = -(μ • g) := by
      have hsub : P g - Q g = μ • g := heig
      rw [h0, zero_sub] at hsub; exact neg_eq_iff_eq_neg.mp hsub
    have hQ2 : Q g = -(μ • Q g) := by conv_lhs => rw [← hQ_idem g, hQg, map_neg, map_smul]
    have h1add : (1 + μ) • Q g = 0 := by rw [add_smul, one_smul, eq_neg_iff_add_eq_zero.mp hQ2]
    exact hQg_ne ((smul_eq_zero.mp h1add).resolve_left fun h ↦
      hμneg1 (eq_neg_of_add_eq_zero_right h))
  have hPQP : (P * Q * P) (P g) = (1 - μ ^ 2) • P g := by
    change P (Q (P (P g))) = (1 - μ ^ 2) • P g
    rw [hP_idem, hQPg, map_smul, hPQg, smul_smul]; congr 1; ring
  exact ⟨hPg_ne, hPQP⟩

/-- Eigenvalue equivalence between `N.proj - M.proj` and `N.proj + M.proj` for nonzero real
`lam` with `|lam| < 1`. -/
theorem exists_eigenvalue_proj_add_proj_iff_eigenvalue_proj_sub_proj
    {N M : ClosedSubmodule ℂ H} {lam : ℝ} (hlam0 : lam ≠ 0) (hlamlt : |lam| < 1) :
    (∃ g : H, g ≠ 0 ∧ (N.proj - M.proj) g = (lam : ℂ) • g) ↔
      (∃ f₁ : H, f₁ ≠ 0 ∧
        (N.proj + M.proj) f₁ = ((1 + Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ) • f₁) ∧
      (∃ f₂ : H, f₂ ≠ 0 ∧
        (N.proj + M.proj) f₂ = ((1 - Real.sqrt (1 - lam ^ 2) : ℝ) : ℂ) • f₂) := by
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  set D : H →L[ℂ] H := P + Q - 1; set E : H →L[ℂ] H := P - Q
  have hDE : D * E = -(E * D) := by
    dsimp only [D, E]; noncomm_ring; rw [N.proj_idem, M.proj_idem]; abel
  have hD2E2 : D * D + E * E = 1 := by
    dsimp only [D, E]; noncomm_ring; rw [N.proj_idem, M.proj_idem]; abel
  have hlam_sq_lt : lam ^ 2 < 1 := by nlinarith [abs_lt.mp hlamlt]
  set s : ℝ := Real.sqrt (1 - lam ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlam_sq_lt)
  have hs_sq : s ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (sub_pos.mpr hlam_sq_lt).le
  have hD_eq (v : H) (c : ℝ) : (P + Q) v = ((1 + c : ℝ) : ℂ) • v ↔ D v = (c : ℂ) • v := by
    change P v + Q v = ((1 + c : ℝ) : ℂ) • v ↔ P v + Q v - v = (c : ℂ) • v
    rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    exact ⟨fun h ↦ by rw [h, add_sub_cancel_left], fun h ↦ by rw [← h]; abel⟩
  have hAnticommZero (v : H) (hv0 : v ≠ 0) (a b : ℝ) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
      (hDv : D v = (a : ℂ) • v) (hEv : E v = (b : ℂ) • v) : False := by
    have h1 : E (D v) = ((a * b : ℝ) : ℂ) • v := by
      rw [hDv, map_smul, hEv, smul_smul]; push_cast; ring_nf
    have h2 : E (D v) = (-(a * b : ℝ) : ℂ) • v := by
      have hed : E (D v) = -(D (E v)) := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          neg_eq_iff_eq_neg.mp hDE.symm]; simp
      rw [hed, hEv, map_smul, hDv, smul_smul, neg_smul]; push_cast; ring_nf
    have hsum : ((2 * a * b : ℝ) : ℂ) • v = 0 := by
      have h3 := congrArg₂ (· - ·) h1 h2
      rw [sub_self, ← sub_smul] at h3; convert h3.symm using 2; push_cast; ring
    exact mul_ne_zero (mul_ne_zero two_ne_zero ha0) hb0
      (Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hsum).resolve_right hv0))
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg0, hg_eig⟩
    have hDDg : D (D g) = (s ^ 2 : ℂ) • g := by
      have hsub : D * D = 1 - E * E := eq_sub_of_add_eq hD2E2
      calc D (D g) = (D * D) g := rfl
        _ = g - E (E g) := by rw [hsub]; rfl
        _ = g - ((lam : ℂ) ^ 2) • g := by rw [hg_eig, map_smul, hg_eig, smul_smul, ← sq]
        _ = (1 - (lam : ℂ) ^ 2) • g := by rw [sub_smul, one_smul]
        _ = (s ^ 2 : ℂ) • g := by
            congr 1; exact_mod_cast (by linarith [hs_sq] : 1 - lam ^ 2 = s ^ 2)
    let f₁ : H := (s : ℂ) • g + D g; let f₂ : H := (s : ℂ) • g - D g
    refine ⟨⟨f₁, fun h0 ↦ hAnticommZero g hg0 (-s) lam (neg_ne_zero.mpr hs_pos.ne') hlam0 (by
        simpa [Complex.ofReal_neg] using eq_neg_of_add_eq_zero_right h0) hg_eig,
      (hD_eq f₁ s).mpr ?_⟩,
      ⟨f₂, fun h0 ↦ hAnticommZero g hg0 s lam hs_pos.ne' hlam0 (sub_eq_zero.mp h0).symm hg_eig, ?_⟩⟩
    · dsimp only [f₁]; rw [map_add, map_smul, hDDg, smul_add, smul_smul, ← sq, add_comm]
    · have hD_sub : (P + Q) f₂ = ((1 - s : ℝ) : ℂ) • f₂ ↔ D f₂ = (-(s : ℂ)) • f₂ := by
        simpa [sub_eq_add_neg] using hD_eq f₂ (-s)
      refine hD_sub.mpr ?_
      dsimp only [f₂]; rw [map_sub, map_smul, hDDg, neg_smul, smul_sub, smul_smul, ← sq]; abel
  · rintro ⟨⟨f₁, hf₁, hf₁_eig⟩, _⟩
    have hDf₁ : D f₁ = (s : ℂ) • f₁ := (hD_eq f₁ s).mp hf₁_eig
    have hEEf₁ : E (E f₁) = ((lam ^ 2 : ℝ) : ℂ) • f₁ := by
      have hsub : E * E = 1 - D * D := eq_sub_of_add_eq' hD2E2
      calc E (E f₁) = (E * E) f₁ := rfl
        _ = f₁ - D (D f₁) := by rw [hsub]; rfl
        _ = f₁ - ((s : ℂ) ^ 2) • f₁ := by rw [hDf₁, map_smul, hDf₁, smul_smul, ← sq]
        _ = (1 - (s : ℂ) ^ 2) • f₁ := by rw [sub_smul, one_smul]
        _ = ((lam ^ 2 : ℝ) : ℂ) • f₁ := by
            congr 1; exact_mod_cast (by linarith [hs_sq] : 1 - s ^ 2 = lam ^ 2)
    let g : H := E f₁ + (lam : ℂ) • f₁
    have hg0 : g ≠ 0 := fun h0 ↦ hAnticommZero f₁ hf₁ s (-lam) hs_pos.ne' (neg_ne_zero.mpr hlam0)
      hDf₁ (by simpa [Complex.ofReal_neg, neg_smul] using eq_neg_of_add_eq_zero_left h0)
    have hg_eig : E g = (lam : ℂ) • g := by
      dsimp only [g]; rw [map_add, map_smul, hEEf₁, smul_add, smul_smul]; push_cast
      rw [← sq, add_comm]
    exact ⟨g, hg0, hg_eig⟩

/-- At `λ = 0`, `0` is an eigenvalue of `N.proj - M.proj` if and only if `0` or `2` is an
eigenvalue of `N.proj + M.proj`. -/
theorem exists_zero_eigenvalue_proj_sub_proj_iff {N M : ClosedSubmodule ℂ H} :
    (∃ g : H, g ≠ 0 ∧ (N.proj - M.proj) g = 0) ↔
      (∃ f₁ : H, f₁ ≠ 0 ∧ (N.proj + M.proj) f₁ = 0) ∨
      (∃ f₂ : H, f₂ ≠ 0 ∧ (N.proj + M.proj) f₂ = (2 : ℂ) • f₂) := by
  set P : H →L[ℂ] H := N.proj; set Q : H →L[ℂ] H := M.proj
  have hsum0 (A B : ClosedSubmodule ℂ H) {v : H} (hv : (A.proj + B.proj) v = 0) :
      A.proj v = 0 ∧ B.proj v = 0 := by
    have hnorm : ‖A.proj v‖ ^ 2 + ‖B.proj v‖ ^ 2 = 0 := by
      have hA : ⟪v, A.proj v⟫_ℂ = (‖A.proj v‖ : ℂ) ^ 2 := by
        calc ⟪v, A.proj v⟫_ℂ = ⟪A.proj v, A.proj v⟫_ℂ := inner_self_proj A v
          _ = (‖A.proj v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
      have hB : ⟪v, B.proj v⟫_ℂ = (‖B.proj v‖ : ℂ) ^ 2 := by
        calc ⟪v, B.proj v⟫_ℂ = ⟪B.proj v, B.proj v⟫_ℂ := inner_self_proj B v
          _ = (‖B.proj v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
      have hsum : ⟪v, (A.proj + B.proj) v⟫_ℂ = 0 := by rw [hv, inner_zero_right]
      rw [add_apply, inner_add_right, hA, hB] at hsum; exact_mod_cast hsum
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖B.proj v‖])),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A.proj v‖]))⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg0, hg⟩
    have hPg_eq : P g = Q g := sub_eq_zero.mp hg
    by_cases hPg0 : P g = 0
    · exact Or.inl ⟨g, hg0, by change P g + Q g = 0; rw [← hPg_eq, hPg0, add_zero]⟩
    · exact Or.inr ⟨P g, hPg0, by
        change P (P g) + Q (P g) = (2 : ℂ) • P g
        rw [N.proj_apply_idem, hPg_eq, M.proj_apply_idem, ← hPg_eq, two_smul]⟩
  · rintro (⟨f₁, hf₁, h0⟩ | ⟨f₂, hf₂, h2⟩)
    · obtain ⟨hP0, hQ0⟩ := hsum0 N M h0
      exact ⟨f₁, hf₁, by change P f₁ - Q f₁ = 0; rw [hP0, hQ0, sub_zero]⟩
    · have horth : (Nᗮ.proj + Mᗮ.proj) f₂ = 0 := by
        rw [add_apply, N.proj_orthogonal_apply, M.proj_orthogonal_apply]
        have h2' : P f₂ + Q f₂ = (2 : ℂ) • f₂ := h2; rw [two_smul] at h2'
        rw [show (f₂ - P f₂) + (f₂ - Q f₂) = (f₂ + f₂) - (P f₂ + Q f₂) by abel, h2', sub_self]
      obtain ⟨hP0, hQ0⟩ := hsum0 Nᗮ Mᗮ horth
      rw [N.proj_orthogonal_apply, sub_eq_zero] at hP0
      rw [M.proj_orthogonal_apply, sub_eq_zero] at hQ0
      exact ⟨f₂, hf₂, by change P f₂ - Q f₂ = 0; rw [← hP0, ← hQ0, sub_self]⟩

end EigenvalueRelations

/-! ### Part 4: Finite-Dimensional and Sharpness Witnesses -/

section Witnesses

/-- Witness on `EuclideanSpace ℂ (Fin 2)` separating `√(1 - λ)` from `√(1 - λ^2)`: for
`N = ℂ ∙ e₀` and `M = ℂ ∙ (e₀ + e₁)`, `(N.proj * M.proj * N.proj) e₀ = (1 / 2) • e₀`, so
`N.proj - M.proj` has eigenvalues `±√(1 - 1 / 2) = ±1 / √2` and does not have eigenvalue
`√(1 - (1 / 2)^2) = √3 / 2`. -/
theorem exists_finTwo_proj_mul_proj_mul_proj_half_witness :
    ∃ (N M : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2))) (f : EuclideanSpace ℂ (Fin 2)),
      f ≠ 0 ∧
      (N.proj * M.proj * N.proj) f = ((2⁻¹ : ℝ) : ℂ) • f ∧
      (∃ g₁ g₂ : EuclideanSpace ℂ (Fin 2), g₁ ≠ 0 ∧ g₂ ≠ 0 ∧
        (N.proj - M.proj) g₁ = (Real.sqrt (1 - 2⁻¹) : ℂ) • g₁ ∧
        (N.proj - M.proj) g₂ = (-(Real.sqrt (1 - 2⁻¹) : ℂ)) • g₂) ∧
      ¬ ∃ g : EuclideanSpace ℂ (Fin 2), g ≠ 0 ∧
        (N.proj - M.proj) g = (Real.sqrt (1 - (2⁻¹ : ℝ) ^ 2) : ℂ) • g := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let N : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    ⟨ℂ ∙ e₀, Submodule.isClosed_of_finiteDimensional _⟩
  let M : ClosedSubmodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    ⟨ℂ ∙ (e₀ + e₁), Submodule.isClosed_of_finiteDimensional _⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) 0; simp [e₀] at h
  have hNe₀ : N.proj e₀ = e₀ :=
    (N.proj_apply_eq_self_iff).mpr (Submodule.subset_span (Set.mem_singleton e₀))
  have hNe₁ : N.proj e₁ = 0 := by
    rw [N.proj_apply_eq_zero_iff, ClosedSubmodule.mem_orthogonal]
    intro v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp [e₀, e₁, inner_smul_left, EuclideanSpace.inner_single_left]
  have hMe₀ : M.proj e₀ = (2⁻¹ : ℂ) • (e₀ + e₁) := by
    rw [M.proj_def]; dsimp only [M]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [inner_smul_right]
      suffices hbase : ⟪e₀ - (2⁻¹ : ℂ) • (e₀ + e₁), e₀ + e₁⟫_ℂ = 0 by rw [hbase, mul_zero]
      simp only [e₀, e₁, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left,
        EuclideanSpace.inner_single_left, PiLp.single_apply, map_inv₀, map_ofNat]
      norm_num
  have heig : (N.proj * M.proj * N.proj) e₀ = ((2⁻¹ : ℝ) : ℂ) • e₀ := by
    change N.proj (M.proj (N.proj e₀)) = ((2⁻¹ : ℝ) : ℂ) • e₀
    rw [hNe₀, hMe₀, map_smul, map_add, hNe₀, hNe₁, add_zero]; norm_num
  obtain ⟨r, _, _, hr_eq, g₁, g₂, hg₁, hg₂, heig₁, heig₂⟩ :=
    eigenvalue_proj_sub_proj_of_proj_mul_proj_mul_proj he₀_ne (by norm_num) (by norm_num) heig
  have hr_real : r = 2⁻¹ := Complex.ofReal_injective (by simpa using hr_eq)
  rw [hr_real] at heig₁ heig₂
  refine ⟨N, M, e₀, he₀_ne, heig, ⟨g₁, g₂, hg₁, hg₂, heig₁, heig₂⟩, ?_⟩
  rintro ⟨g, hg0, hg_eig⟩
  set μ : ℂ := (Real.sqrt (1 - (2⁻¹ : ℝ) ^ 2) : ℂ)
  have hpos : 0 < Real.sqrt (1 - (2⁻¹ : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (1 - (2⁻¹ : ℝ) ^ 2) < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hμ0 : μ ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hμ1 : μ ≠ 1 := fun heq ↦ by
    have hre := congrArg Complex.re heq; simp only [μ, Complex.ofReal_re, Complex.one_re] at hre
    linarith
  have hμneg1 : μ ≠ -1 := fun heq ↦ by
    have hre := congrArg Complex.re heq
    simp only [μ, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre; linarith
  obtain ⟨hPg0, hPQP_Pg⟩ :=
    eigenvalue_proj_mul_proj_mul_proj_of_proj_sub_proj hg0 hμ0 hμ1 hμneg1 hg_eig
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (N.proj_apply_mem g)
  have hPQP_c : (N.proj * M.proj * N.proj) (N.proj g) = ((2⁻¹ : ℝ) : ℂ) • (N.proj g) := by
    rw [← hc]; change N.proj (M.proj (N.proj (c • e₀))) = ((2⁻¹ : ℝ) : ℂ) • (c • e₀)
    have heig' : N.proj (M.proj (N.proj e₀)) = ((2⁻¹ : ℝ) : ℂ) • e₀ := heig
    rw [map_smul, map_smul, map_smul, heig', smul_comm]
  have hscal : 1 - μ ^ 2 = ((2⁻¹ : ℝ) : ℂ) :=
    smul_left_injective ℂ hPg0 (hPQP_Pg.symm.trans hPQP_c)
  have hμ_sq : μ ^ 2 = ((1 - (2⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) := by
    dsimp only [μ]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  rw [hμ_sq] at hscal
  have hreal_eq := Complex.ofReal_injective (by
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub] using hscal)
  norm_num at hreal_eq

/-- Sharpness witness on `ℂ`: taking `N = M = ⊤` gives `(N.proj - M.proj) = 0` with nonzero
`0`-eigenvector, whereas `N.proj + M.proj = 2 • 1` has `2` as an eigenvalue and does not have `0`
as an eigenvalue. -/
theorem exists_complex_zero_eigenvalue_proj_sub_proj_not_zero_eigenvalue_add :
    ∃ (N M : ClosedSubmodule ℂ ℂ),
      (∃ g : ℂ, g ≠ 0 ∧ (N.proj - M.proj) g = 0) ∧
      (∃ f₂ : ℂ, f₂ ≠ 0 ∧ (N.proj + M.proj) f₂ = (2 : ℂ) • f₂) ∧
      ¬ (∃ f₁ : ℂ, f₁ ≠ 0 ∧ (N.proj + M.proj) f₁ = 0) := by
  refine ⟨⊤, ⊤, ⟨1, one_ne_zero, by simp⟩, ⟨1, one_ne_zero, ?_⟩, ?_⟩
  · rw [proj_top, add_apply, one_apply_eq_self, two_smul]
  · rintro ⟨f₁, hf₁, h0⟩
    rw [proj_top, add_apply, one_apply_eq_self, ← two_smul ℂ f₁] at h0
    exact hf₁ ((smul_eq_zero.mp h0).resolve_left two_ne_zero)

end Witnesses

end ClosedSubmodule
