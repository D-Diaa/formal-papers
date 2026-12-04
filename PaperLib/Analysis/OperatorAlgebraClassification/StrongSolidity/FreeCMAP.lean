module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TensorAlgebra

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Weak Compactness of Injectively Contained Subalgebras in $L(\mathbb{F}_2)$

This module proves the Ozawa–Popa weak compactness theorem (Ozawa–Popa 2010, Theorem 3.5) for
every injective von Neumann subalgebra $Q \le L(\mathbb{F}_2)$ (`exists_weaklyCompact_approx`).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal
open TauCeti

namespace VonNeumannAlgebra

open FreeTree

section FreeCMAP

/-! ### Normalizer Conjugation and Bilinear Difference Estimate -/

/-- Unitary operator $U_u = u \otimes R_{u^*} \in L(\mathbb{F}_2) \mathbin{\bar{\otimes}}
R_{L(\mathbb{F}_2)}$ implementing conjugation by a normalizer $u \in
\mathcal{N}_{L(\mathbb{F}_2)}(Q)$. -/
private noncomputable def normalizerTensorU
    {Q : VonNeumannAlgebra H2} {u : H2 →L[ℂ] H2}
    (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q) :
    H2x2 →L[ℂ] H2x2 :=
  tensorLeftOp F2 u * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)

private lemma normalizerTensorU_mem_vna
    {Q : VonNeumannAlgebra H2} {u : H2 →L[ℂ] H2}
    (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q) :
    normalizerTensorU hu ∈
      tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
  subset_adjoin _ ⟨⟨u, hu.1⟩, ⟨star u, star_mem hu.1⟩, rfl⟩

private lemma normalizerTensorU_unitary
    {Q : VonNeumannAlgebra H2} {u : H2 →L[ℂ] H2}
    (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q) :
    normalizerTensorU hu ∈ unitary (H2x2 →L[ℂ] H2x2) := by
  have huL : star u * u = 1 := (Unitary.mem_iff.mp hu.2.1).1
  have huR : u * star u = 1 := (Unitary.mem_iff.mp hu.2.1).2
  have hstar : star (normalizerTensorU hu) =
      tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by
    rw [normalizerTensorU, star_mul, tensorLeftOp_star, tensorRightOp_star, rightMulOp_star,
      ← tensorLeftOp_comm_tensorRightOp,
      show (star ⟨star u, star_mem hu.1⟩ : groupVonNeumannAlgebra F2) = ⟨u, hu.1⟩
        from Subtype.ext (star_star u)]
  rw [Unitary.mem_iff, hstar, normalizerTensorU]
  constructor
  · calc (tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩)) *
          (tensorLeftOp F2 u * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩))
        = tensorLeftOp F2 (star u) *
            (tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) * tensorLeftOp F2 u) *
            tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) := by simp only [mul_assoc]
      _ = tensorLeftOp F2 (star u) *
            (tensorLeftOp F2 u * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩)) *
            tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) := by
          rw [← tensorLeftOp_comm_tensorRightOp]
      _ = (tensorLeftOp F2 (star u) * tensorLeftOp F2 u) *
            (tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) *
              tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) := by simp only [mul_assoc]
      _ = tensorLeftOp F2 (star u * u) *
            tensorRightOp F2 (rightMulOp (⟨star u, star_mem hu.1⟩ * ⟨u, hu.1⟩)) := by
          rw [← tensorLeftOp_mul, ← tensorRightOp_mul, ← rightMulOp_mul]
      _ = 1 := by
          rw [huL,
            show (⟨star u, star_mem hu.1⟩ * ⟨u, hu.1⟩ : groupVonNeumannAlgebra F2) = 1
            from Subtype.ext huL, rightMulOp_one, tensorLeftOp_one, tensorRightOp_one, mul_one]
  · calc (tensorLeftOp F2 u * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) *
          (tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩))
        = tensorLeftOp F2 u *
            (tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) * tensorLeftOp F2 (star u)) *
            tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by simp only [mul_assoc]
      _ = tensorLeftOp F2 u *
            (tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) *
            tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by
          rw [← tensorLeftOp_comm_tensorRightOp]
      _ = (tensorLeftOp F2 u * tensorLeftOp F2 (star u)) *
            (tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) *
              tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩)) := by simp only [mul_assoc]
      _ = tensorLeftOp F2 (u * star u) *
            tensorRightOp F2 (rightMulOp (⟨u, hu.1⟩ * ⟨star u, star_mem hu.1⟩)) := by
          rw [← tensorLeftOp_mul, ← tensorRightOp_mul, ← rightMulOp_mul]
      _ = 1 := by
          rw [huR,
            show (⟨u, hu.1⟩ * ⟨star u, star_mem hu.1⟩ : groupVonNeumannAlgebra F2) = 1
            from Subtype.ext huR, rightMulOp_one, tensorLeftOp_one, tensorRightOp_one, mul_one]

private lemma normalizerTensorU_conj_gen
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    (a : groupVonNeumannAlgebra F2) (b : Q) :
    normalizerTensorU hu *
        (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
        star (normalizerTensorU hu) =
      tensorLeftOp F2 (u * a.1 * star u) *
        tensorRightOp F2 (rightMulOp ⟨u * b.1 * star u, hQM (hu.2.2 b.1 b.2).1⟩) := by
  have hstar : star (normalizerTensorU hu) =
      tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by
    rw [normalizerTensorU, star_mul, tensorLeftOp_star, tensorRightOp_star, rightMulOp_star,
      ← tensorLeftOp_comm_tensorRightOp,
      show (star ⟨star u, star_mem hu.1⟩ : groupVonNeumannAlgebra F2) = ⟨u, hu.1⟩
        from Subtype.ext (star_star u)]
  rw [hstar, normalizerTensorU]
  have hcomm1 := tensorLeftOp_comm_tensorRightOp a.1 (rightMulOp ⟨star u, star_mem hu.1⟩)
  have hcomm2 := tensorLeftOp_comm_tensorRightOp (star u) (rightMulOp ⟨b.1, hQM b.2⟩)
  have hcomm3 := tensorLeftOp_comm_tensorRightOp (star u) (rightMulOp ⟨star u, star_mem hu.1⟩)
  calc (tensorLeftOp F2 u * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) *
        (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
        (tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩))
      = (tensorLeftOp F2 u * tensorLeftOp F2 a.1 * tensorLeftOp F2 (star u)) *
          (tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) *
            tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) *
            tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩)) := by
        calc _ = tensorLeftOp F2 u *
                (tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) * tensorLeftOp F2 a.1) *
                (tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) * tensorLeftOp F2 (star u)) *
                tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by simp only [mul_assoc]
          _ = tensorLeftOp F2 u *
                (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) *
                (tensorLeftOp F2 (star u) * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
                tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by rw [← hcomm1, ← hcomm2]
          _ = tensorLeftOp F2 u * tensorLeftOp F2 a.1 *
                (tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) *
                  tensorLeftOp F2 (star u)) *
                tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) *
                tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by simp only [mul_assoc]
          _ = tensorLeftOp F2 u * tensorLeftOp F2 a.1 *
                (tensorLeftOp F2 (star u) *
                  tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)) *
                tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) *
                tensorRightOp F2 (rightMulOp ⟨u, hu.1⟩) := by rw [← hcomm3]
          _ = _ := by simp only [mul_assoc]
    _ = tensorLeftOp F2 (u * a.1 * star u) *
          tensorRightOp F2 (rightMulOp ⟨u * b.1 * star u, hQM (hu.2.2 b.1 b.2).1⟩) := by
        rw [← tensorLeftOp_mul, ← tensorLeftOp_mul, ← tensorRightOp_mul,
          ← tensorRightOp_mul,
          ← rightMulOp_mul, ← rightMulOp_mul]
        congr 2

private lemma normalizerTensorU_star_conj_gen
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    (a : groupVonNeumannAlgebra F2) (b : Q) :
    star (normalizerTensorU hu) *
        (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
        normalizerTensorU hu =
      tensorLeftOp F2 (star u * a.1 * u) *
        tensorRightOp F2 (rightMulOp ⟨star u * b.1 * u, hQM (hu.2.2 b.1 b.2).2⟩) := by
  have hu_star : star u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q := by
    refine ⟨star_mem hu.1, Unitary.mem_iff.mpr ?_, fun x hx ↦ ?_⟩
    · rw [star_star]; exact ⟨(Unitary.mem_iff.mp hu.2.1).2, (Unitary.mem_iff.mp hu.2.1).1⟩
    · rw [star_star]; exact ⟨(hu.2.2 x hx).2, (hu.2.2 x hx).1⟩
  have heq : normalizerTensorU hu_star = star (normalizerTensorU hu) := by
    rw [normalizerTensorU, normalizerTensorU, star_mul, tensorLeftOp_star, tensorRightOp_star,
      rightMulOp_star, ← tensorLeftOp_comm_tensorRightOp]
    congr 2
  have h := normalizerTensorU_conj_gen hQM hu_star a b
  rw [heq, star_star] at h
  simpa [star_star] using h

private lemma normalizerTensorU_conj_mem_vna
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    {X : H2x2 →L[ℂ] H2x2} (hX : X ∈ tensorVNA (groupVonNeumannAlgebra F2) Q hQM) :
    normalizerTensorU hu * X * star (normalizerTensorU hu) ∈
      tensorVNA (groupVonNeumannAlgebra F2) Q hQM := by
  let U := normalizerTensorU hu
  have hUL : star U * U = 1 := (Unitary.mem_iff.mp (normalizerTensorU_unitary hu)).1
  have hUR : U * star U = 1 := (Unitary.mem_iff.mp (normalizerTensorU_unitary hu)).2
  let V := tensorVNA (groupVonNeumannAlgebra F2) Q hQM
  have hsub : ∀ Y ∈ V.commutant, star U * Y * U ∈ V.commutant := by
    intro Y hY
    change star U * Y * U ∈ (tensorVNA (groupVonNeumannAlgebra F2) Q hQM).commutant
    rw [tensorVNA_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    rintro T (⟨a, b, rfl⟩ | hT)
    · have hconj : U * (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
          star U ∈ V := by
        rw [normalizerTensorU_conj_gen hQM hu a b]
        exact subset_adjoin _ ⟨⟨u * a.1 * star u, mul_mem (mul_mem hu.1 a.2) (star_mem hu.1)⟩,
          ⟨u * b.1 * star u, (hu.2.2 b.1 b.2).1⟩, rfl⟩
      have hcomm := mem_commutant_iff.mp hY _ hconj
      have h1 := congrArg (fun Z ↦ star U * Z * U) hcomm
      simpa only [mul_assoc, hUL, hUR, one_mul, mul_one, ← mul_assoc (star U) U,
        ← mul_assoc U (star U)] using h1
    · rw [Set.mem_star] at hT
      rcases tensorGen_star hT with ⟨a, b, hstar⟩
      have hTeq : T = tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) := by
        simpa [star_star] using hstar
      rw [hTeq]
      have hconj : U * (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
          star U ∈ V := by
        rw [normalizerTensorU_conj_gen hQM hu a b]
        exact subset_adjoin _ ⟨⟨u * a.1 * star u, mul_mem (mul_mem hu.1 a.2) (star_mem hu.1)⟩,
          ⟨u * b.1 * star u, (hu.2.2 b.1 b.2).1⟩, rfl⟩
      have hcomm := mem_commutant_iff.mp hY _ hconj
      have h1 := congrArg (fun Z ↦ star U * Z * U) hcomm
      simpa only [mul_assoc, hUL, hUR, one_mul, mul_one, ← mul_assoc (star U) U,
        ← mul_assoc U (star U)] using h1
  change U * X * star U ∈ V
  rw [← V.commutant_commutant]
  refine mem_commutant_iff.mpr fun Y hY ↦ ?_
  have hcomm := mem_commutant_iff.mp (hsub Y hY) X hX
  have h1 := congrArg (fun Z ↦ U * Z * star U) hcomm
  simpa only [mul_assoc, hUL, hUR, one_mul, mul_one, ← mul_assoc (star U) U,
    ← mul_assoc U (star U)] using h1.symm

private lemma normalizerTensorU_star_conj_mem_vna
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    {X : H2x2 →L[ℂ] H2x2} (hX : X ∈ tensorVNA (groupVonNeumannAlgebra F2) Q hQM) :
    star (normalizerTensorU hu) * X * normalizerTensorU hu ∈
      tensorVNA (groupVonNeumannAlgebra F2) Q hQM := by
  have hu_star : star u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q := by
    refine ⟨star_mem hu.1, Unitary.mem_iff.mpr ?_, fun x hx ↦ ?_⟩
    · rw [star_star]; exact ⟨(Unitary.mem_iff.mp hu.2.1).2, (Unitary.mem_iff.mp hu.2.1).1⟩
    · rw [star_star]; exact ⟨(hu.2.2 x hx).2, (hu.2.2 x hx).1⟩
  have heq : normalizerTensorU hu_star = star (normalizerTensorU hu) := by
    rw [normalizerTensorU, normalizerTensorU, star_mul, tensorLeftOp_star, tensorRightOp_star,
      rightMulOp_star, ← tensorLeftOp_comm_tensorRightOp]
    congr 2
  have h := normalizerTensorU_conj_mem_vna hQM hu_star hX
  rw [heq, star_star] at h
  exact h

private lemma unitary_conj_cfc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (f : ℝ → ℝ) (hf : Continuous f) {a : H →L[ℂ] H} (ha : IsSelfAdjoint a) :
    U * cfc f a * star U = cfc f (U * a * star U) := by
  have hUL : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUR : U * star U = 1 := (Unitary.mem_iff.mp hU).2
  let φ : (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun X ↦ U * X * star U
      map_one' := by rw [mul_one, hUR]
      map_mul' := fun X Y ↦ by
        simp only [mul_assoc, ← mul_assoc (star U) U, hUL, one_mul]
      map_zero' := by simp
      map_add' := fun X Y ↦ by rw [mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hUR]
      map_star' := fun X ↦ by simp only [star_mul, star_star, mul_assoc] }
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have hφa : IsSelfAdjoint (φ a) := by
    change star (U * a * star U) = U * a * star U
    rw [star_mul, star_mul, star_star, ha.star_eq, mul_assoc]
  exact φ.map_cfc f a hf.continuousOn hφ_cont ha hφa

private lemma norm_mul_normalizerTensorU_le {Q : VonNeumannAlgebra H2}
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    (X : H2x2 →L[ℂ] H2x2) :
    ‖star (normalizerTensorU hu) * X * normalizerTensorU hu‖ ≤ ‖X‖ := by
  have hU := normalizerTensorU_unitary hu
  have hnorm_U : ‖normalizerTensorU hu‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    have hsq : ‖normalizerTensorU hu ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      have h1 := congrArg Complex.re
        (show ⟪normalizerTensorU hu ξ, normalizerTensorU hu ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
            ← mul_apply_eq_comp, (Unitary.mem_iff.mp hU).1, one_apply_eq_self])
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at h1
      exact h1
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
  have hnorm_Us : ‖star (normalizerTensorU hu)‖ ≤ 1 := by
    rw [norm_star]; exact hnorm_U
  calc ‖star (normalizerTensorU hu) * X * normalizerTensorU hu‖
      ≤ ‖star (normalizerTensorU hu) * X‖ * ‖normalizerTensorU hu‖ := norm_mul_le _ _
    _ ≤ (‖star (normalizerTensorU hu)‖ * ‖X‖) * ‖normalizerTensorU hu‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖X‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnorm_Us (norm_nonneg X)) hnorm_U
          (norm_nonneg _) (by positivity)
    _ = ‖X‖ := by ring

private lemma haagMap_one_sub_trace_le
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {v : H2 →L[ℂ] H2} (hvM : v ∈ groupVonNeumannAlgebra F2)
    (hvL : star v * v = 1) :
    (1 - groupTrace F2 ⟨star v * haagMap r v,
      mul_mem (star_mem hvM) (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 hvM)⟩).re ≤
      ‖haagMap r v (groupDelta (1 : F2)) - v (groupDelta (1 : F2))‖ := by
  have hmem : star v * haagMap r v ∈ groupVonNeumannAlgebra F2 :=
    mul_mem (star_mem hvM) (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 hvM)
  have hδ : ⟪groupDelta (1 : F2), groupDelta (1 : F2)⟫_ℂ = 1 := by
    rw [inner_groupDelta_left, groupDelta_eq_single]; simp
  have hself : ⟪v (groupDelta (1 : F2)), v (groupDelta (1 : F2))⟫_ℂ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint v, ← mul_apply_eq_comp,
      hvL, one_apply_eq_self, hδ]
  have hcross : ⟪v (groupDelta (1 : F2)), haagMap r v (groupDelta (1 : F2))⟫_ℂ =
      groupTrace F2 ⟨star v * haagMap r v, hmem⟩ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint v, ← mul_apply_eq_comp, groupTrace_apply]
  have hsub : 1 - groupTrace F2 ⟨star v * haagMap r v, hmem⟩ =
      ⟪v (groupDelta (1 : F2)),
        v (groupDelta (1 : F2)) - haagMap r v (groupDelta (1 : F2))⟫_ℂ := by
    rw [inner_sub_right, hself, hcross]
  have hnorm_v : ‖v (groupDelta (1 : F2))‖ = 1 := by
    have hsq : ‖v (groupDelta (1 : F2))‖ ^ 2 = 1 := by
      have h := congrArg Complex.re hself
      simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using h
    nlinarith [norm_nonneg (v (groupDelta (1 : F2)))]
  calc (1 - groupTrace F2 ⟨star v * haagMap r v, hmem⟩).re
      ≤ ‖1 - groupTrace F2 ⟨star v * haagMap r v, hmem⟩‖ := Complex.re_le_norm _
    _ = ‖⟪v (groupDelta (1 : F2)),
          v (groupDelta (1 : F2)) - haagMap r v (groupDelta (1 : F2))⟫_ℂ‖ := by
        rw [hsub]
    _ ≤ ‖v (groupDelta (1 : F2))‖ *
          ‖v (groupDelta (1 : F2)) - haagMap r v (groupDelta (1 : F2))‖ :=
        norm_inner_le_norm _ _
    _ = ‖haagMap r v (groupDelta (1 : F2)) - v (groupDelta (1 : F2))‖ := by
        rw [hnorm_v, one_mul, norm_sub_rev]

private lemma haagMap_conj_term_eq
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {Φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ}
    (hΦ_tr : ∀ a : groupVonNeumannAlgebra F2, Φ a.1 = groupTrace F2 a)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    (x : groupVonNeumannAlgebra F2) (b : Q) :
    let V : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 := haagIso r
    let W : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 :=
      (tensorLeftOp EdgeSetF2 u).comp (V.comp (star u))
    groupTrace F2
      ⟨haagMap r (star u * x.1 * u) * (star u * b.1 * u),
        mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1
          (mul_mem (mul_mem (star_mem hu.1) x.2) hu.1))
          (hQM (hu.2.2 b.1 b.2).2)⟩ -
    groupTrace F2
      ⟨haagMap r x.1 * b.1,
        mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 x.2) (hQM b.2)⟩ =
    Φ ((W - V).adjoint.comp ((tensorLeftOp EdgeSetF2 x.1).comp (W.comp b.1))) +
      Φ (V.adjoint.comp ((tensorLeftOp EdgeSetF2 x.1).comp ((W - V).comp b.1))) := by
  intro V W
  have hW_adj : W.adjoint = u.comp (V.adjoint.comp (tensorLeftOp EdgeSetF2 (star u))) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (tensorLeftOp EdgeSetF2 u),
      ← ContinuousLinearMap.star_eq_adjoint (star u), star_star, tensorLeftOp_star,
      ContinuousLinearMap.comp_assoc]
  have hm1 : haagMap r (star u * x.1 * u) * (star u * b.1 * u) ∈
      groupVonNeumannAlgebra F2 :=
    mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1
      (mul_mem (mul_mem (star_mem hu.1) x.2) hu.1))
      (hQM (hu.2.2 b.1 b.2).2)
  have hm2 : (u * haagMap r (star u * x.1 * u) * star u) * b.1 ∈
      groupVonNeumannAlgebra F2 :=
    mul_mem (mul_mem (mul_mem hu.1
      (haagMap_mem_groupVonNeumannAlgebra hr0 hr1
        (mul_mem (mul_mem (star_mem hu.1) x.2) hu.1))) (star_mem hu.1))
      (hQM b.2)
  have hconj_tr :
      groupTrace F2 ⟨haagMap r (star u * x.1 * u) * (star u * b.1 * u), hm1⟩ =
      groupTrace F2 ⟨(u * haagMap r (star u * x.1 * u) * star u) * b.1, hm2⟩ := by
    let y : groupVonNeumannAlgebra F2 :=
      ⟨haagMap r (star u * x.1 * u), haagMap_mem_groupVonNeumannAlgebra hr0 hr1
        (mul_mem (mul_mem (star_mem hu.1) x.2) hu.1)⟩
    let uM : groupVonNeumannAlgebra F2 := ⟨u, hu.1⟩
    let bM : groupVonNeumannAlgebra F2 := ⟨b.1, hQM b.2⟩
    have h1 : (⟨haagMap r (star u * x.1 * u) * (star u * b.1 * u), hm1⟩ :
          groupVonNeumannAlgebra F2) = (y * star uM * bM) * uM :=
      Subtype.ext (by
        change haagMap r (star u * x.1 * u) * (star u * b.1 * u) =
          haagMap r (star u * x.1 * u) * star u * b.1 * u
        simp only [mul_assoc])
    have h2 : (⟨(u * haagMap r (star u * x.1 * u) * star u) * b.1, hm2⟩ :
          groupVonNeumannAlgebra F2) = uM * (y * star uM * bM) :=
      Subtype.ext (by
        change u * haagMap r (star u * x.1 * u) * star u * b.1 =
          u * (haagMap r (star u * x.1 * u) * star u * b.1)
        simp only [mul_assoc])
    rw [h1, h2, (isTracialState_groupTrace F2).map_mul_comm]
  have hW_sand :
      W.adjoint.comp ((tensorLeftOp EdgeSetF2 x.1).comp (W.comp b.1)) =
      (u * haagMap r (star u * x.1 * u) * star u) * b.1 := by
    rw [hW_adj]
    ext1 ξ
    simp only [W, V, ContinuousLinearMap.comp_apply, haagMap_def, mul_apply_eq_comp]
    rw [← mul_apply_eq_comp (tensorLeftOp EdgeSetF2 x.1),
      ← mul_apply_eq_comp (tensorLeftOp EdgeSetF2 (star u)),
      ← tensorLeftOp_mul, ← tensorLeftOp_mul, mul_assoc (star u)]
  have hV_sand :
      V.adjoint.comp ((tensorLeftOp EdgeSetF2 x.1).comp (V.comp b.1)) =
      haagMap r x.1 * b.1 := by
    ext1 ξ
    simp only [V, haagMap_def, ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  rw [hconj_tr, ← hΦ_tr, ← hΦ_tr, ← map_sub, ← map_add]
  congr 1
  change (u * haagMap r (star u * x.1 * u) * star u) * b.1 - haagMap r x.1 * b.1 = _
  rw [← hW_sand, ← hV_sand]
  ext1 ξ
  simp only [ContinuousLinearMap.comp_apply, map_sub, sub_apply, add_apply]
  abel

private lemma haagMap_conj_diff_op_le
    {Φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ}
    (hΦ_one : Φ 1 = 1)
    (hΦ_tr : ∀ a : groupVonNeumannAlgebra F2, Φ a.1 = groupTrace F2 a)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : H2 →L[ℂ] H2} (huM : u ∈ groupVonNeumannAlgebra F2)
    (huL : star u * u = 1) (huR : u * star u = 1) :
    let V : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 := haagIso r
    let W : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 :=
      (tensorLeftOp EdgeSetF2 u).comp (V.comp (star u))
    W.adjoint.comp W = 1 ∧
      (Φ ((W - V).adjoint.comp (W - V))).re ≤
        ‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
          ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖ := by
  intro V W
  have hW_adj : W.adjoint = u.comp (V.adjoint.comp (tensorLeftOp EdgeSetF2 (star u))) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint (tensorLeftOp EdgeSetF2 u),
      ← ContinuousLinearMap.star_eq_adjoint (star u), star_star, tensorLeftOp_star,
      ContinuousLinearMap.comp_assoc]
  have hVV : V.adjoint.comp V = 1 := haagIso_adjoint_comp_self r
  have hWW : W.adjoint.comp W = 1 := by
    rw [hW_adj]
    have hcomp :
        (u.comp (V.adjoint.comp (tensorLeftOp EdgeSetF2 (star u)))).comp
          ((tensorLeftOp EdgeSetF2 u).comp (V.comp (star u))) =
        u.comp ((V.adjoint.comp V).comp (star u)) := by
      ext1 ξ
      simp only [ContinuousLinearMap.comp_apply]
      rw [← mul_apply_eq_comp, ← tensorLeftOp_mul, huL, tensorLeftOp_one, one_apply_eq_self]
    rw [hcomp, hVV]
    ext1 ξ
    simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, ← mul_apply_eq_comp]
    rw [one_mul, huR, one_apply_eq_self]
  refine ⟨hWW, ?_⟩
  have hVW : V.adjoint.comp W = haagMap r u * star u := by
    ext1 ξ
    simp only [W, V, haagMap_def, ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  have hWV : W.adjoint.comp V = u * haagMap r (star u) := by
    rw [hW_adj]
    ext1 ξ
    simp only [V, haagMap_def, ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
  have hdiff_op :
      (W - V).adjoint.comp (W - V) =
        (1 : H2 →L[ℂ] H2) + 1 - u * haagMap r (star u) - haagMap r u * star u := by
    have h1 : (W - V).adjoint.comp (W - V) =
        W.adjoint.comp W + V.adjoint.comp V - W.adjoint.comp V - V.adjoint.comp W := by
      ext1 ξ
      simp only [ContinuousLinearMap.comp_apply, map_sub, sub_apply, add_apply]
      abel
    rw [h1, hWW, hVV, hWV, hVW]
  rw [hdiff_op]
  have hmem1 : u * haagMap r (star u) ∈ groupVonNeumannAlgebra F2 :=
    mul_mem huM (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (star_mem huM))
  have hmem2 : haagMap r u * star u ∈ groupVonNeumannAlgebra F2 :=
    mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 huM) (star_mem huM)
  have hΦ_eq :
      Φ ((1 : H2 →L[ℂ] H2) + 1 - u * haagMap r (star u) - haagMap r u * star u) =
      (1 - groupTrace F2 ⟨u * haagMap r (star u), hmem1⟩) +
        (1 - groupTrace F2 ⟨haagMap r u * star u, hmem2⟩) := by
    rw [map_sub, map_sub, map_add, hΦ_one,
      hΦ_tr ⟨u * haagMap r (star u), hmem1⟩, hΦ_tr ⟨haagMap r u * star u, hmem2⟩]
    ring
  have h1_le : (1 - groupTrace F2 ⟨u * haagMap r (star u), hmem1⟩).re ≤
      ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖ := by
    have h := haagMap_one_sub_trace_le hr0 hr1 (star_mem huM) (by rw [star_star]; exact huR)
    simpa only [star_star] using h
  have h2_le : (1 - groupTrace F2 ⟨haagMap r u * star u, hmem2⟩).re ≤
      ‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ := by
    have hcomm_tr : groupTrace F2 ⟨haagMap r u * star u, hmem2⟩ =
        groupTrace F2 ⟨star u * haagMap r u,
          mul_mem (star_mem huM) (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 huM)⟩ :=
      (isTracialState_groupTrace F2).map_mul_comm
        ⟨haagMap r u, haagMap_mem_groupVonNeumannAlgebra hr0 hr1 huM⟩
        ⟨star u, star_mem huM⟩
    rw [hcomm_tr]
    exact haagMap_one_sub_trace_le hr0 hr1 huM huL
  rw [hΦ_eq, Complex.add_re]
  linarith

private lemma haagMap_conj_diff_bilinear_bound
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    {n : ℕ} (x : Fin n → groupVonNeumannAlgebra F2) (b : Fin n → Q) :
    ‖(∑ i : Fin n, groupTrace F2
        ⟨haagMap r (star u * (x i).1 * u) * (star u * (b i).1 * u),
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1
            (mul_mem (mul_mem (star_mem hu.1) (x i).2) hu.1))
            (hQM (hu.2.2 (b i).1 (b i).2).2)⟩) -
      (∑ i : Fin n, groupTrace F2
        ⟨haagMap r (x i).1 * (b i).1,
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (x i).2) (hQM (b i).2)⟩)‖ ≤
      2 * ‖∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
        Real.sqrt (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
          ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) := by
  obtain ⟨Φ, hΦ_pos, hΦ_one, hΦ_Q, hΦ_tr⟩ := exists_centralState_of_isInjective hQM hQinj
  have huL : star u * u = 1 := (Unitary.mem_iff.mp hu.2.1).1
  have huR : u * star u = 1 := (Unitary.mem_iff.mp hu.2.1).2
  let V : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 := haagIso r
  let W : H2 →L[ℂ] lp (fun _ : F2 × EdgeSetF2 ↦ ℂ) 2 :=
    (tensorLeftOp EdgeSetF2 u).comp (V.comp (star u))
  have hVV : V.adjoint.comp V = 1 := haagIso_adjoint_comp_self r
  obtain ⟨hWW, hdiff_le⟩ := haagMap_conj_diff_op_le hΦ_one hΦ_tr hr0 hr1 hu.1 huL huR
  have hsum_eq :
      (∑ i : Fin n, groupTrace F2
        ⟨haagMap r (star u * (x i).1 * u) * (star u * (b i).1 * u),
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1
            (mul_mem (mul_mem (star_mem hu.1) (x i).2) hu.1))
            (hQM (hu.2.2 (b i).1 (b i).2).2)⟩) -
      (∑ i : Fin n, groupTrace F2
        ⟨haagMap r (x i).1 * (b i).1,
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1 (x i).2) (hQM (b i).2)⟩) =
      (∑ i : Fin n,
        Φ ((W - V).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp (W.comp (b i).1)))) +
      (∑ i : Fin n,
        Φ (V.adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp ((W - V).comp (b i).1)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      haagMap_conj_term_eq hQM hΦ_tr hr0 hr1 hu (x i) (b i)
  have h1 := centralState_bilinear_tensor_bound hQM hΦ_pos hΦ_one hΦ_Q Finset.univ
    (W - V) W (fun i ↦ (x i).1) b
  have h2 := centralState_bilinear_tensor_bound hQM hΦ_pos hΦ_one hΦ_Q Finset.univ
    V (W - V) (fun i ↦ (x i).1) b
  rw [hWW, hΦ_one, Complex.one_re, Real.sqrt_one, mul_one] at h1
  rw [hVV, hΦ_one, Complex.one_re, Real.sqrt_one, mul_one] at h2
  have hsqrt_le := Real.sqrt_le_sqrt hdiff_le
  rw [hsum_eq]
  calc ‖(∑ i : Fin n,
          Φ ((W - V).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp (W.comp (b i).1)))) +
        (∑ i : Fin n,
          Φ (V.adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp ((W - V).comp (b i).1))))‖
      ≤ ‖∑ i : Fin n,
          Φ ((W - V).adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp (W.comp (b i).1)))‖ +
        ‖∑ i : Fin n,
          Φ (V.adjoint.comp ((tensorLeftOp EdgeSetF2 (x i).1).comp ((W - V).comp (b i).1)))‖ :=
        norm_add_le _ _
    _ ≤ ‖∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
          Real.sqrt (Φ ((W - V).adjoint.comp (W - V))).re +
        ‖∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
          Real.sqrt (Φ ((W - V).adjoint.comp (W - V))).re := add_le_add h1 h2
    _ = 2 * ‖∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
          Real.sqrt (Φ ((W - V).adjoint.comp (W - V))).re := by ring
    _ ≤ 2 * ‖∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ *
          Real.sqrt (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
            ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

/-! ### Quantitative Weak-Compactness Vector Construction -/

private lemma cfc_mem_vna {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (f : ℝ → ℝ) {a : H →L[ℂ] H} (ha : a ∈ M) :
    cfc f a ∈ M :=
  M.cfc_mem f ha

private lemma haagKernel_Q_bimodule_estimate
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {hp : tensorVNA (groupVonNeumannAlgebra F2) Q hQM} {η : H2x2}
    (hhp_le : (tensorTrace (tensorVNA (groupVonNeumannAlgebra F2) Q hQM) hp).re ≤
      1 + haagTruncTail r N / 2)
    (hhp_diff : ∀ z : tensorVNA (groupVonNeumannAlgebra F2) Q hQM,
      ‖tensorTrace (tensorVNA (groupVonNeumannAlgebra F2) Q hQM)
        (z * (hp - ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
          (haagKernel_mem_starSubalg hQM r N)⟩))‖ ≤ haagTruncTail r N / 2 * ‖z.1‖)
    (hη_inner : ∀ X : tensorVNA (groupVonNeumannAlgebra F2) Q hQM,
      ⟪η, X.1 η⟫_ℂ = tensorTrace (tensorVNA (groupVonNeumannAlgebra F2) Q hQM) (X * hp))
    (hη_norm_sq : ‖η‖ ^ 2 = (tensorTrace (tensorVNA (groupVonNeumannAlgebra F2) Q hQM) hp).re)
    (q : Q) (hq_unit : q.1 ∈ unitary (H2 →L[ℂ] H2)) :
    ‖tensorLeftOp F2 q.1 η - tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ ^ 2 ≤
      2 * haagTruncTail r N + 2 * r ^ (N + 1) +
        2 * ‖haagMap r (star q.1) (groupDelta (1 : F2)) - star q.1 (groupDelta (1 : F2))‖ := by
  let δ : ℝ := haagTruncTail r N
  let V := tensorVNA (groupVonNeumannAlgebra F2) Q hQM
  let τ : V →ₗ[ℂ] ℂ := tensorTrace V
  let h : V := ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
    (haagKernel_mem_starSubalg hQM r N)⟩
  have hqL : star q.1 * q.1 = 1 := (Unitary.mem_iff.mp hq_unit).1
  have hqR : q.1 * star q.1 = 1 := (Unitary.mem_iff.mp hq_unit).2
  have hql_norm : ‖tensorLeftOp F2 q.1 η‖ ^ 2 = ‖η‖ ^ 2 := by
    have h1 := congrArg Complex.re
      (show ⟪tensorLeftOp F2 q.1 η, tensorLeftOp F2 q.1 η⟫_ℂ = ⟪η, η⟫_ℂ by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          tensorLeftOp_star, ← mul_apply_eq_comp, ← tensorLeftOp_mul, hqL,
          tensorLeftOp_one, one_apply_eq_self])
    simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using h1
  have hqr_norm :
      ‖tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ ^ 2 = ‖η‖ ^ 2 := by
    have h1 := congrArg Complex.re
      (show ⟪tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η,
          tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η⟫_ℂ = ⟪η, η⟫_ℂ by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          tensorRightOp_star, rightMulOp_star, ← mul_apply_eq_comp, ← tensorRightOp_mul,
          ← rightMulOp_mul,
          show (⟨q.1, hQM q.2⟩ * star ⟨q.1, hQM q.2⟩ : groupVonNeumannAlgebra F2) = 1
            from Subtype.ext hqR,
          rightMulOp_one, tensorRightOp_one, one_apply_eq_self])
    simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using h1
  let qV : V := ⟨tensorLeftOp F2 (star q.1) * tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩),
    subset_adjoin _ ⟨⟨star q.1, star_mem (hQM q.2)⟩, q, rfl⟩⟩
  have hcross :
      ⟪tensorLeftOp F2 q.1 η, tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η⟫_ℂ =
      τ (qV * hp) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      tensorLeftOp_star, ← mul_apply_eq_comp]
    exact hη_inner qV
  have hexpand :
      ‖tensorLeftOp F2 q.1 η - tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ ^ 2 =
      2 * ‖η‖ ^ 2 - 2 * (τ (qV * hp)).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hql_norm, hqr_norm, hcross]
    simp only [RCLike.re_to_complex]; ring
  have hqV_norm : ‖qV.1‖ ≤ 1 := by
    have h1 : ‖tensorLeftOp F2 (star q.1)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
      rw [one_mul]
      have hsq : ‖tensorLeftOp F2 (star q.1) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        have h := congrArg Complex.re
          (show ⟪tensorLeftOp F2 (star q.1) ξ, tensorLeftOp F2 (star q.1) ξ⟫_ℂ =
              ⟪ξ, ξ⟫_ℂ by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint,
              tensorLeftOp_star, star_star, ← mul_apply_eq_comp, ← tensorLeftOp_mul, hqR,
              tensorLeftOp_one, one_apply_eq_self])
        simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using h
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
    have h2 : ‖tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
      rw [one_mul]
      have hsq : ‖tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        have h := congrArg Complex.re
          (show ⟪tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) ξ,
              tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint,
              tensorRightOp_star, rightMulOp_star, ← mul_apply_eq_comp, ← tensorRightOp_mul,
              ← rightMulOp_mul,
              show (⟨q.1, hQM q.2⟩ * star ⟨q.1, hQM q.2⟩ : groupVonNeumannAlgebra F2) = 1
                from Subtype.ext hqR,
              rightMulOp_one, tensorRightOp_one, one_apply_eq_self])
        simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using h
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le
    exact (norm_mul_le _ _).trans
      ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hδ0 : 0 ≤ δ := haagTruncTail_nonneg hr0 hr1 N
  have hdiff_hp : ‖τ (qV * hp) - τ (qV * h)‖ ≤ δ / 2 := by
    rw [← map_sub, ← mul_sub]
    exact (hhp_diff qV).trans (by nlinarith)
  have hqVh : τ (qV * h) = groupTrace F2
      (⟨haagTrunc r N (star q.1),
        haagTrunc_mem_groupVonNeumannAlgebra r N (star_mem (hQM q.2))⟩ * ⟨q.1, hQM q.2⟩) :=
    tensorTraceFun_mul_haagKernel_gen hQM r N ⟨star q.1, star_mem (hQM q.2)⟩ q
  have hdiff_one :
      ‖1 - τ (qV * h)‖ ≤
        r ^ (N + 1) + ‖haagMap r (star q.1) (groupDelta (1 : F2)) -
          star q.1 (groupDelta (1 : F2))‖ := by
    have hcomm_tr := (isTracialState_groupTrace F2).map_mul_comm
      ⟨haagTrunc r N (star q.1),
        haagTrunc_mem_groupVonNeumannAlgebra r N (star_mem (hQM q.2))⟩
      ⟨q.1, hQM q.2⟩
    have hδ1 : ⟪groupDelta (1 : F2), groupDelta (1 : F2)⟫_ℂ = 1 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]; simp
    have hself : ⟪star q.1 (groupDelta (1 : F2)), star q.1 (groupDelta (1 : F2))⟫_ℂ = 1 := by
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint (star q.1), star_star, ← mul_apply_eq_comp,
        hqR, one_apply_eq_self, hδ1]
    have hcross1 : ⟪star q.1 (groupDelta (1 : F2)),
        haagTrunc r N (star q.1) (groupDelta (1 : F2))⟫_ℂ = τ (qV * h) := by
      rw [hqVh, hcomm_tr, groupTrace_apply, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint (star q.1), star_star, ← mul_apply_eq_comp]
      rfl
    have hsub1 : 1 - τ (qV * h) =
        ⟪star q.1 (groupDelta (1 : F2)),
          star q.1 (groupDelta (1 : F2)) -
            haagTrunc r N (star q.1) (groupDelta (1 : F2))⟫_ℂ := by
      rw [inner_sub_right, hself, hcross1]
    have hnorm_sq1 : ‖star q.1 (groupDelta (1 : F2))‖ = 1 := by
      have hsq : ‖star q.1 (groupDelta (1 : F2))‖ ^ 2 = 1 := by
        have h1 := congrArg Complex.re hself
        simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using h1
      nlinarith [norm_nonneg (star q.1 (groupDelta (1 : F2)))]
    have htri :
        ‖star q.1 (groupDelta (1 : F2)) - haagTrunc r N (star q.1) (groupDelta (1 : F2))‖ ≤
          ‖(haagMap r (star q.1) - haagTrunc r N (star q.1)) (groupDelta (1 : F2))‖ +
            ‖haagMap r (star q.1) (groupDelta (1 : F2)) -
              star q.1 (groupDelta (1 : F2))‖ := by
      have hsp :
          star q.1 (groupDelta (1 : F2)) - haagTrunc r N (star q.1) (groupDelta (1 : F2)) =
          (haagMap r (star q.1) - haagTrunc r N (star q.1)) (groupDelta (1 : F2)) -
            (haagMap r (star q.1) (groupDelta (1 : F2)) - star q.1 (groupDelta (1 : F2))) := by
        rw [sub_apply]; abel
      rw [hsp]; exact norm_sub_le _ _
    have htail := norm_haagMap_sub_haagTrunc_delta_one_le hr0 hr1.le N (star q.1)
    rw [hnorm_sq1, mul_one] at htail
    calc ‖1 - τ (qV * h)‖
        = ‖⟪star q.1 (groupDelta (1 : F2)),
            star q.1 (groupDelta (1 : F2)) -
              haagTrunc r N (star q.1) (groupDelta (1 : F2))⟫_ℂ‖ := by rw [hsub1]
      _ ≤ ‖star q.1 (groupDelta (1 : F2))‖ *
            ‖star q.1 (groupDelta (1 : F2)) -
              haagTrunc r N (star q.1) (groupDelta (1 : F2))‖ := norm_inner_le_norm _ _
      _ = ‖star q.1 (groupDelta (1 : F2)) -
            haagTrunc r N (star q.1) (groupDelta (1 : F2))‖ := by rw [hnorm_sq1, one_mul]
      _ ≤ r ^ (N + 1) + ‖haagMap r (star q.1) (groupDelta (1 : F2)) -
            star q.1 (groupDelta (1 : F2))‖ := by linarith
  have hre1 : (1 - τ (qV * hp)).re ≤
      δ / 2 + r ^ (N + 1) +
        ‖haagMap r (star q.1) (groupDelta (1 : F2)) - star q.1 (groupDelta (1 : F2))‖ := by
    have hsp : 1 - τ (qV * hp) = (1 - τ (qV * h)) - (τ (qV * hp) - τ (qV * h)) := by ring
    calc (1 - τ (qV * hp)).re
        ≤ ‖1 - τ (qV * hp)‖ := Complex.re_le_norm _
      _ = ‖(1 - τ (qV * h)) - (τ (qV * hp) - τ (qV * h))‖ := by rw [hsp]
      _ ≤ ‖1 - τ (qV * h)‖ + ‖τ (qV * hp) - τ (qV * h)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  rw [Complex.sub_re, Complex.one_re] at hre1
  rw [hexpand, hη_norm_sq]
  linarith

private lemma haagKernel_normalizer_trace_bound
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {u : H2 →L[ℂ] H2} (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    (Z : tensorVNA (groupVonNeumannAlgebra F2) Q hQM) (hZ_norm : ‖Z.1‖ ≤ 1) :
    let V := tensorVNA (groupVonNeumannAlgebra F2) Q hQM
    let h : V := ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
      (haagKernel_mem_starSubalg hQM r N)⟩
    let h_u : V := ⟨normalizerTensorU hu * h.1 * star (normalizerTensorU hu),
      normalizerTensorU_conj_mem_vna hQM hu h.2⟩
    ‖tensorTrace V (Z * (h_u - h))‖ ≤
      2 * haagTruncTail r N + 2 * Real.sqrt
        (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
          ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) := by
  intro V h h_u
  let δ : ℝ := haagTruncTail r N
  let U := normalizerTensorU hu
  have hVM : V ≤ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
    tensorVNA_mono le_rfl hQM
  have hδ0 : 0 ≤ δ := haagTruncTail_nonneg hr0 hr1 N
  let S := tensorStarSubalg (groupVonNeumannAlgebra F2) Q hQM
  have hkap := kaplansky_unitBall_bound S tensorVac ((h_u.1 - h.1) tensorVac)
    (2 * δ + 2 * Real.sqrt
      (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
        ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖))
    (fun A hAS hAnorm ↦ ?_) Z.1 (tensorVNA_subset_bicommutant _ _ hQM Z.2) hZ_norm
  · simpa [tensorTrace_apply, tensorTraceFun_def, mul_apply_eq_comp] using hkap
  · obtain ⟨n, x, b, rfl⟩ := exists_fin_sum_of_mem_tensorStarSubalg hAS
    let A_op : H2x2 →L[ℂ] H2x2 := ∑ i : Fin n,
      tensorLeftOp F2 (x i).1 * tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩)
    have hAu_eq :
        star U * A_op * U = ∑ i : Fin n,
          tensorLeftOp F2 (star u * (x i).1 * u) *
            tensorRightOp F2 (rightMulOp ⟨star u * (b i).1 * u,
              hQM (hu.2.2 (b i).1 (b i).2).2⟩) := by
      dsimp [A_op]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact normalizerTensorU_star_conj_gen hQM hu (x i) (b i)
    have hval_u :
        tensorTraceFun (A_op * h_u.1) =
        ∑ i : Fin n, groupTrace F2
          ⟨haagTrunc r N (star u * (x i).1 * u) * (star u * (b i).1 * u),
            mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N
              (mul_mem (mul_mem (star_mem hu.1) (x i).2) hu.1))
              (hQM (hu.2.2 (b i).1 (b i).2).2)⟩ := by
      have htr1 : tensorTraceFun (A_op * h_u.1) =
          tensorTraceFun ((star U * A_op * U) * h.1) := by
        have hA_vna : A_op ∈
            tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
          hVM (tensorStarSubalg_le_tensorVNA _ _ hQM _ hAS)
        have h1 : A_op * (U * h.1 * star U) = (A_op * U) * (h.1 * star U) := by noncomm_ring
        have h2 : (h.1 * star U) * (A_op * U) = h.1 * (star U * A_op * U) := by noncomm_ring
        change tensorTraceFun (A_op * (U * h.1 * star U)) = _
        rw [h1,
          tensorTraceFun_tracial (mul_mem hA_vna (normalizerTensorU_mem_vna hu))
            (mul_mem (hVM h.2) (star_mem (normalizerTensorU_mem_vna hu))),
          h2,
          tensorTraceFun_tracial (hVM h.2)
            (mul_mem (mul_mem (star_mem (normalizerTensorU_mem_vna hu)) hA_vna)
              (normalizerTensorU_mem_vna hu))]
      rw [htr1, hAu_eq, Finset.sum_mul]
      simp only [tensorTraceFun_def, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦
        tensorTraceFun_mul_haagKernel_gen hQM r N
          ⟨star u * (x i).1 * u, mul_mem (mul_mem (star_mem hu.1) (x i).2) hu.1⟩
          ⟨star u * (b i).1 * u, (hu.2.2 (b i).1 (b i).2).2⟩
    have hval_0 :
        tensorTraceFun (A_op * h.1) =
        ∑ i : Fin n, groupTrace F2
          ⟨haagTrunc r N (x i).1 * (b i).1,
            mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩ := by
      dsimp [A_op]
      rw [Finset.sum_mul]
      simp only [tensorTraceFun_def, sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦
        tensorTraceFun_mul_haagKernel_gen hQM r N (x i) (b i)
    have hinner_sub :
        ⟪tensorVac, A_op ((h_u.1 - h.1) tensorVac)⟫_ℂ =
        tensorTraceFun (A_op * h_u.1) - tensorTraceFun (A_op * h.1) := by
      rw [← mul_apply_eq_comp, mul_sub, sub_apply, inner_sub_right]; rfl
    rw [hinner_sub, hval_u, hval_0]
    let xu : Fin n → groupVonNeumannAlgebra F2 :=
      fun i ↦ ⟨star u * (x i).1 * u, mul_mem (mul_mem (star_mem hu.1) (x i).2) hu.1⟩
    let bu : Fin n → Q := fun i ↦ ⟨star u * (b i).1 * u, (hu.2.2 (b i).1 (b i).2).2⟩
    have htail_u := injective_haagMap_sub_haagTrunc_bilinear_bound hQM hQinj hr0 hr1 N
      Finset.univ xu bu
    have htail_0 := injective_haagMap_sub_haagTrunc_bilinear_bound hQM hQinj hr0 hr1 N
      Finset.univ x b
    have hmap_diff := haagMap_conj_diff_bilinear_bound hQM hQinj hr0 hr1.le hu x b
    have hnorm_Au : ‖∑ i : Fin n, tensorLeftOp F2 (xu i).1 *
        tensorRightOp F2 (rightMulOp ⟨(bu i).1, hQM (bu i).2⟩)‖ ≤ 1 := by
      rw [← hAu_eq]
      exact (norm_mul_normalizerTensorU_le hu A_op).trans hAnorm
    let T_u : ℂ := ∑ i : Fin n, groupTrace F2
      ⟨haagTrunc r N (xu i).1 * (bu i).1,
        mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (xu i).2) (hQM (bu i).2)⟩
    let M_u : ℂ := ∑ i : Fin n, groupTrace F2
      ⟨haagMap r (xu i).1 * (bu i).1,
        mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (xu i).2) (hQM (bu i).2)⟩
    let T_0 : ℂ := ∑ i : Fin n, groupTrace F2
      ⟨haagTrunc r N (x i).1 * (b i).1,
        mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩
    let M_0 : ℂ := ∑ i : Fin n, groupTrace F2
      ⟨haagMap r (x i).1 * (b i).1,
        mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (x i).2) (hQM (b i).2)⟩
    have hsp : T_u - T_0 = (M_u - M_0) - (M_u - T_u) + (M_0 - T_0) := by ring
    have h1 : ‖M_u - T_u‖ ≤ δ := htail_u.trans (by nlinarith)
    have h2 : ‖M_0 - T_0‖ ≤ δ := htail_0.trans (by nlinarith)
    have h3 : ‖M_u - M_0‖ ≤
        2 * Real.sqrt
          (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
            ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) :=
      hmap_diff.trans (by
        have hsq0 := Real.sqrt_nonneg
          (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
            ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖)
        nlinarith)
    change ‖T_u - T_0‖ ≤ _
    rw [hsp]
    have htri1 := norm_add_le ((M_u - M_0) - (M_u - T_u)) (M_0 - T_0)
    have htri2 := norm_sub_le (M_u - M_0) (M_u - T_u)
    linarith

private lemma haagKernel_normalizer_estimate
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {hp : tensorVNA (groupVonNeumannAlgebra F2) Q hQM}
    (hhp_pos : 0 ≤ hp.1)
    (hhp_diff : ∀ z : tensorVNA (groupVonNeumannAlgebra F2) Q hQM,
      ‖tensorTrace (tensorVNA (groupVonNeumannAlgebra F2) Q hQM)
        (z * (hp - ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
          (haagKernel_mem_starSubalg hQM r N)⟩))‖ ≤ haagTruncTail r N / 2 * ‖z.1‖)
    (u : H2 →L[ℂ] H2) (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q) :
    let V := tensorVNA (groupVonNeumannAlgebra F2) Q hQM
    let d : V := ⟨cfc Real.sqrt hp.1, cfc_mem_vna V Real.sqrt hp.2⟩
    let η : H2x2 := d.1 tensorVac
    ‖tensorLeftOp F2 u η -
      (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
        tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η‖ ^ 2 ≤
      3 * haagTruncTail r N +
        2 * Real.sqrt
          (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
            ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) := by
  intro V d η
  let δ : ℝ := haagTruncTail r N
  have hδ0 : 0 ≤ δ := haagTruncTail_nonneg hr0 hr1 N
  have hVM : V ≤ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
    tensorVNA_mono le_rfl hQM
  let τ : V →ₗ[ℂ] ℂ := tensorTrace V
  have hτ_pos : ∀ a : V, 0 ≤ a.1 → 0 ≤ τ a := fun a ha ↦ tensorTraceFun_nonneg ha
  have hτ_tr : ∀ a b : V, τ (a * b) = τ (b * a) := fun a b ↦
    tensorTraceFun_tracial (hVM a.2) (hVM b.2)
  let h : V := ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
    (haagKernel_mem_starSubalg hQM r N)⟩
  have hd_sa : star d.1 = d.1 := by
    change star (cfc Real.sqrt hp.1) = cfc Real.sqrt hp.1
    rw [← cfc_star]; simp
  let U := normalizerTensorU hu
  have hU_unit := normalizerTensorU_unitary hu
  have hUL : star U * U = 1 := (Unitary.mem_iff.mp hU_unit).1
  have huL : star u * u = 1 := (Unitary.mem_iff.mp hu.2.1).1
  have huR : u * star u = 1 := (Unitary.mem_iff.mp hu.2.1).2
  let hp_u : V := ⟨U * hp.1 * star U, normalizerTensorU_conj_mem_vna hQM hu hp.2⟩
  have hhp_u_pos : 0 ≤ hp_u.1 := by
    have heq : hp_u.1 = star (star U) * hp.1 * star U := by rw [star_star]
    rw [heq]; exact star_mul_mul_nonneg hhp_pos
  let d_u : V := ⟨cfc Real.sqrt hp_u.1, cfc_mem_vna V Real.sqrt hp_u.2⟩
  have hd_u_eq : d_u.1 = U * d.1 * star U :=
    (unitary_conj_cfc hU_unit Real.sqrt Real.continuous_sqrt hhp_pos.isSelfAdjoint).symm
  let V_u : H2x2 →L[ℂ] H2x2 :=
    tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) * tensorRightOp F2 (star u)
  have hVu_comm : V_u ∈
      (tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl).commutant :=
    mul_mem (rightMul_tensorLeft_mem_commutant ⟨u, hu.1⟩)
      (leftMul_tensorRight_mem_commutant ⟨star u, star_mem hu.1⟩)
  have hVu_vac : V_u tensorVac = U tensorVac := by
    dsimp [V_u, U, normalizerTensorU]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, tensorVac_def, tensorRightOp_lpTensorVec,
      tensorLeftOp_lpTensorVec, tensorRightOp_lpTensorVec, tensorLeftOp_lpTensorVec]
    have h1 := rightMulOp_apply_delta ⟨u, hu.1⟩ (1 : groupVonNeumannAlgebra F2)
    have h2 := rightMulOp_apply_delta ⟨star u, star_mem hu.1⟩ (1 : groupVonNeumannAlgebra F2)
    simp only [OneMemClass.coe_one, one_apply_eq_self, one_mul] at h1 h2
    rw [h1, h2]
  have hVu_apply : ∀ A : H2x2 →L[ℂ] H2x2,
      A ∈ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl →
      (A * U) tensorVac = V_u (A tensorVac) := fun A hA ↦ by
    have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hVu_comm A hA) tensorVac
    simp only [mul_apply_eq_comp] at hcomm ⊢
    rw [← hVu_vac, hcomm]
  have hVu_iso : ∀ ξ : H2x2, ‖V_u ξ‖ = ‖ξ‖ := fun ξ ↦ by
    have hVu_star : star V_u * V_u = 1 := by
      dsimp [V_u]
      rw [star_mul, tensorLeftOp_star, tensorRightOp_star, rightMulOp_star]
      calc (tensorRightOp F2 (star (star u)) *
              tensorLeftOp F2 (rightMulOp (star ⟨u, hu.1⟩))) *
            (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) * tensorRightOp F2 (star u))
          = (tensorLeftOp F2 (rightMulOp (star ⟨u, hu.1⟩)) * tensorRightOp F2 u) *
            (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) * tensorRightOp F2 (star u)) := by
            rw [star_star, ← tensorLeftOp_comm_tensorRightOp]
        _ = (tensorLeftOp F2 (rightMulOp (star ⟨u, hu.1⟩)) *
              (tensorRightOp F2 u * tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩))) *
              tensorRightOp F2 (star u) := by simp only [mul_assoc]
        _ = (tensorLeftOp F2 (rightMulOp (star ⟨u, hu.1⟩)) *
              (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) * tensorRightOp F2 u)) *
              tensorRightOp F2 (star u) := by rw [← tensorLeftOp_comm_tensorRightOp]
        _ = (tensorLeftOp F2 (rightMulOp (star ⟨u, hu.1⟩)) *
              tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩)) *
              (tensorRightOp F2 u * tensorRightOp F2 (star u)) := by simp only [mul_assoc]
        _ = 1 := by
            rw [← tensorLeftOp_mul, ← rightMulOp_mul, ← tensorRightOp_mul,
              show (⟨u, hu.1⟩ * star ⟨u, hu.1⟩ : groupVonNeumannAlgebra F2) = 1
                from Subtype.ext huR, huR,
              rightMulOp_one, tensorLeftOp_one, tensorRightOp_one, mul_one]
    have hsq : ‖V_u ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      have h1 := congrArg Complex.re
        (show ⟪V_u ξ, V_u ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint,
            ← mul_apply_eq_comp, hVu_star, one_apply_eq_self])
      simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hRsu_iso : ∀ ξ : H2x2,
      ‖tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) ξ‖ = ‖ξ‖ := fun ξ ↦ by
    have hsq :
        ‖tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      have h1 := congrArg Complex.re
        (show ⟪tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) ξ,
            tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint,
            tensorRightOp_star, rightMulOp_star, ← mul_apply_eq_comp, ← tensorRightOp_mul,
            ← rightMulOp_mul,
            show (⟨star u, star_mem hu.1⟩ * star ⟨star u, star_mem hu.1⟩ :
              groupVonNeumannAlgebra F2) = 1 from Subtype.ext (by
                change star u * star (star u) = 1; rw [star_star, huL]),
            rightMulOp_one, tensorRightOp_one, one_apply_eq_self])
      simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hnorm_eq :
      ‖tensorLeftOp F2 u η -
        (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
          tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η‖ ^ 2 =
      (τ ((d_u - d) * (d_u - d))).re := by
    have hshift :
        tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)
          (tensorLeftOp F2 u η -
            (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
              tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η) =
        V_u ((d_u.1 - d.1) tensorVac) := by
      rw [map_sub]
      have hterm1 :
          tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩) (tensorLeftOp F2 u η) =
          (U * d.1) tensorVac := by
        rw [← mul_apply_eq_comp, ← tensorLeftOp_comm_tensorRightOp]
        rfl
      have hcomm_su : rightMulOp ⟨star u, star_mem hu.1⟩ * star u =
          star u * rightMulOp ⟨star u, star_mem hu.1⟩ :=
        (mem_commutant_iff.mp (rightMulOp_mem_commutant ⟨star u, star_mem hu.1⟩)
          (star u) (star_mem hu.1)).symm
      have hterm2 :
          tensorRightOp F2 (rightMulOp ⟨star u, star_mem hu.1⟩)
            ((tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
              tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η) =
          V_u η := by
        rw [← mul_apply_eq_comp, ← mul_assoc, ← tensorLeftOp_comm_tensorRightOp, mul_assoc,
          ← tensorRightOp_mul, ← mul_assoc, hcomm_su, mul_assoc, ← rightMulOp_mul,
          show (⟨u, hu.1⟩ * ⟨star u, star_mem hu.1⟩ : groupVonNeumannAlgebra F2) = 1
            from Subtype.ext huR, rightMulOp_one, mul_one]
      have hduU : (d_u.1 - d.1) * U = U * d.1 - d.1 * U := by
        rw [sub_mul, hd_u_eq, mul_assoc (U * d.1), hUL, mul_one]
      rw [hterm1, hterm2, ← hVu_apply (d_u.1 - d.1) (sub_mem (hVM d_u.2) (hVM d.2)),
        hduU, sub_apply, hVu_apply d.1 (hVM d.2)]
    have hlen :
        ‖tensorLeftOp F2 u η -
          (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
            tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η‖ =
        ‖(d_u.1 - d.1) tensorVac‖ := by
      rw [← hRsu_iso, hshift, hVu_iso]
    have hdu_sa : star d_u.1 = d_u.1 := by
      rw [hd_u_eq, star_mul, star_mul, star_star, hd_sa, mul_assoc]
    have htr_sq : (τ ((d_u - d) * (d_u - d))).re = ‖(d_u.1 - d.1) tensorVac‖ ^ 2 := by
      have hinner : τ ((d_u - d) * (d_u - d)) =
          ⟪(d_u.1 - d.1) tensorVac, (d_u.1 - d.1) tensorVac⟫_ℂ := by
        change ⟪tensorVac, ((d_u.1 - d.1) * (d_u.1 - d.1)) tensorVac⟫_ℂ = _
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, star_sub, hdu_sa, hd_sa]
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re hinner
    rw [hlen, htr_sq]
  rw [hnorm_eq]
  let C : ℝ := 3 * δ +
    2 * Real.sqrt
      (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
        ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖)
  refine tracial_powers_stormer hτ_pos hτ_tr hhp_u_pos hhp_pos (C := C) fun Z hZ_norm ↦ ?_
  let h_u : V := ⟨U * h.1 * star U, normalizerTensorU_conj_mem_vna hQM hu h.2⟩
  have hsplit : Z * (hp_u - hp) =
      Z * (hp_u - h_u) + Z * (h_u - h) - Z * (hp - h) := by
    noncomm_ring
  have hterm_hp : ‖τ (Z * (hp - h))‖ ≤ δ / 2 :=
    (hhp_diff Z).trans (by nlinarith)
  have hterm_hpu : ‖τ (Z * (hp_u - h_u))‖ ≤ δ / 2 := by
    let Z_u : V := ⟨star U * Z.1 * U, normalizerTensorU_star_conj_mem_vna hQM hu Z.2⟩
    have heq_tr : τ (Z * (hp_u - h_u)) = τ (Z_u * (hp - h)) := by
      have h1 : Z.1 * (hp_u.1 - h_u.1) = (Z.1 * U) * ((hp.1 - h.1) * star U) := by
        dsimp [hp_u, h_u]; noncomm_ring
      have h2 : ((hp.1 - h.1) * star U) * (Z.1 * U) = (hp.1 - h.1) * Z_u.1 := by
        dsimp [Z_u]; noncomm_ring
      change tensorTraceFun (Z.1 * (hp_u.1 - h_u.1)) = tensorTraceFun (Z_u.1 * (hp.1 - h.1))
      rw [h1,
        tensorTraceFun_tracial (mul_mem (hVM Z.2) (normalizerTensorU_mem_vna hu))
          (mul_mem (sub_mem (hVM hp.2) (hVM h.2)) (star_mem (normalizerTensorU_mem_vna hu))),
        h2,
        tensorTraceFun_tracial (sub_mem (hVM hp.2) (hVM h.2)) (hVM Z_u.2)]
    rw [heq_tr]
    have hZu_norm : ‖Z_u.1‖ ≤ 1 := (norm_mul_normalizerTensorU_le hu Z.1).trans hZ_norm
    exact (hhp_diff Z_u).trans (by nlinarith)
  have hterm_hu := haagKernel_normalizer_trace_bound hQM hQinj hr0 hr1 N hu Z hZ_norm
  rw [hsplit, map_sub, map_add, Complex.sub_re, Complex.add_re]
  have hre1 : (τ (Z * (hp_u - h_u))).re ≤ δ / 2 := (Complex.re_le_norm _).trans hterm_hpu
  have hre2 : (τ (Z * (h_u - h))).re ≤ _ := (Complex.re_le_norm _).trans hterm_hu
  have hre3 : -(τ (Z * (hp - h))).re ≤ δ / 2 := by
    have h1 : (-(τ (Z * (hp - h)))).re ≤ δ / 2 :=
      (Complex.re_le_norm _).trans (by rw [norm_neg]; exact hterm_hp)
    simpa only [Complex.neg_re] using h1
  dsimp [C]
  linarith

private lemma haagKernel_vector_estimates
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    let δ : ℝ := haagTruncTail r N
    ∃ η : H2x2,
      ‖η‖ ^ 2 ≤ 1 + δ / 2 ∧
      (∀ x : groupVonNeumannAlgebra F2,
        ‖⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x‖ ≤ (δ / 2) * ‖x.1‖) ∧
      (∀ q : Q, q.1 ∈ unitary (H2 →L[ℂ] H2) →
        ‖tensorLeftOp F2 q.1 η - tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ ^ 2 ≤
          2 * δ + 2 * r ^ (N + 1) +
            2 * ‖haagMap r (star q.1) (groupDelta (1 : F2)) -
              star q.1 (groupDelta (1 : F2))‖) ∧
      (∀ (u : H2 →L[ℂ] H2) (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q),
        ‖tensorLeftOp F2 u η -
          (tensorLeftOp F2 (rightMulOp ⟨u, hu.1⟩) *
            tensorRightOp F2 (star u * rightMulOp ⟨u, hu.1⟩)) η‖ ^ 2 ≤
          3 * δ +
            2 * Real.sqrt
              (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
                ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖)) ∧
      (∀ s : groupVonNeumannAlgebra F2,
        ‖tensorLeftOp F2 (rightMulOp s) η‖ ^ 2 =
          (⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ).re) := by
  intro δ
  let V := tensorVNA (groupVonNeumannAlgebra F2) Q hQM
  have hVM : V ≤ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
    tensorVNA_mono le_rfl hQM
  let τ : V →ₗ[ℂ] ℂ := tensorTrace V
  have hτ_pos : ∀ a : V, 0 ≤ a.1 → 0 ≤ τ a := fun a ha ↦ tensorTraceFun_nonneg ha
  have hτ_one : τ 1 = 1 := tensorTraceFun_one
  have hτ_tr : ∀ a b : V, τ (a * b) = τ (b * a) := fun a b ↦
    tensorTraceFun_tracial (hVM a.2) (hVM b.2)
  let h : V := ⟨haagKernel hQM r N, tensorStarSubalg_le_tensorVNA _ _ hQM _
    (haagKernel_mem_starSubalg hQM r N)⟩
  have hh_sa : IsSelfAdjoint h.1 := haagKernel_isSelfAdjoint hQM r N
  have hh_tr : (τ h).re = 1 := by
    have h1 := tensorTraceFun_mul_haagKernel_left hQM r N 1
    simp only [OneMemClass.coe_one, tensorLeftOp_one, one_mul] at h1
    change (tensorTraceFun (haagKernel hQM r N)).re = 1
    rw [h1, (isTracialState_groupTrace F2).map_one, Complex.one_re]
  have hδ0 : 0 ≤ δ := haagTruncTail_nonneg hr0 hr1 N
  have hbound : ∀ z : V, ‖z.1‖ ≤ 1 → (τ (z * h)).re ≤ 1 + δ := fun z hz ↦
    (Complex.re_le_norm _).trans
      (tensorTraceFun_haagKernel_unitBall_bound hQM hQinj hr0 hr1 N z.2 hz)
  obtain ⟨_, hhp_pos, _, _, _, hhp_le, hhp_diff⟩ :=
    tracial_posPart_bound hτ_pos hτ_one hτ_tr hh_sa hh_tr hδ0 hbound
  let hp : V := ⟨cfc (fun t : ℝ ↦ max t 0) h.1, cfc_mem_vna V _ h.2⟩
  let d : V := ⟨cfc Real.sqrt hp.1, cfc_mem_vna V Real.sqrt hp.2⟩
  have hd_sa : star d.1 = d.1 := by
    change star (cfc Real.sqrt hp.1) = cfc Real.sqrt hp.1
    rw [← cfc_star]; simp
  have hd_sq : d * d = hp := by
    apply Subtype.ext
    change cfc Real.sqrt hp.1 * cfc Real.sqrt hp.1 = hp.1
    rw [← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := hp.1)
      (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)]
    have hcongr :
        cfc (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) hp.1 = cfc (fun t : ℝ ↦ t) hp.1 :=
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hhp_pos ht)
    rw [hcongr, cfc_id' ℝ hp.1 (ha := hhp_pos.isSelfAdjoint)]
  let η : H2x2 := d.1 tensorVac
  have hη_inner : ∀ X : V, ⟪η, X.1 η⟫_ℂ = τ (X * hp) := fun X ↦ by
    change ⟪d.1 tensorVac, X.1 (d.1 tensorVac)⟫_ℂ = tensorTraceFun (X.1 * hp.1)
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      hd_sa, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
    change τ (d * (X * d)) = τ (X * hp)
    rw [hτ_tr d (X * d), mul_assoc, hd_sq]
  have hη_norm_sq : ‖η‖ ^ 2 = (τ hp).re := by
    have h1 := congrArg Complex.re (hη_inner 1)
    rw [one_mul] at h1
    simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using h1
  refine ⟨η, by rw [hη_norm_sq]; exact hhp_le, ?_, ?_, ?_, ?_⟩
  · intro x
    let xV : V := ⟨tensorLeftOp F2 x.1, by
      have hmem : tensorLeftOp F2 x.1 *
          tensorRightOp F2 (rightMulOp (1 : groupVonNeumannAlgebra F2)) ∈ V :=
        subset_adjoin (tensorGen (groupVonNeumannAlgebra F2) Q hQM) ⟨x, 1, rfl⟩
      rwa [rightMulOp_one, tensorRightOp_one, mul_one] at hmem⟩
    rw [hη_inner xV]
    have hxh : τ (xV * h) = groupTrace F2 x := tensorTraceFun_mul_haagKernel_left hQM r N x
    rw [← hxh, ← map_sub, ← mul_sub]
    exact (hhp_diff xV).trans
      (mul_le_mul_of_nonneg_left (norm_tensorLeftOp_le F2 x.1) (by positivity))
  · exact haagKernel_Q_bimodule_estimate hQM hr0 hr1 N hhp_le hhp_diff hη_inner hη_norm_sq
  · exact haagKernel_normalizer_estimate hQM hQinj hr0 hr1 N hhp_pos hhp_diff
  · intro s
    exact norm_sq_rightMul_tensorLeft_apply (hVM d.2) hd_sa s

/-! ### Ozawa–Popa Weak Compactness Theorem -/

/-- **Ozawa–Popa weak compactness theorem for injective subalgebras of $L(\mathbb{F}_2)$**
(Ozawa–Popa 2010, Theorem 3.5): for every injective $Q \le L(\mathbb{F}_2)$, any finite sets
$F_M \subset L(\mathbb{F}_2)$, $F_Q \subset \mathcal{U}(Q)$, $F_N \subset
\mathcal{N}_{L(\mathbb{F}_2)}(Q)$, and $\varepsilon > 0$, there is a vector $\eta \in
\ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$ simultaneously realizing $\varepsilon$-trace
approximation on $F_M$, $\varepsilon$-bimodularity on $F_Q$, $\varepsilon$-normalizer
commutation on $F_N$, and exact right-multiplication $L^2$-symmetry. -/
theorem exists_weaklyCompact_approx
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    (FM : Finset (groupVonNeumannAlgebra F2))
    (FQ : Finset Q) (hFQ : ∀ q ∈ FQ, q.1 ∈ unitary (H2 →L[ℂ] H2))
    (FN : Finset (H2 →L[ℂ] H2))
    (hFN : ∀ u ∈ FN, u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : H2x2,
      ‖η‖ ^ 2 ≤ 2 ∧
      (∀ x ∈ FM, ‖⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x‖ < ε) ∧
      (∀ q ∈ FQ, ‖tensorLeftOp F2 q.1 η -
        tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ < ε) ∧
      (∀ u, (hu : u ∈ FN) →
        ‖tensorLeftOp F2 u η -
          (tensorLeftOp F2 (rightMulOp ⟨u, (hFN u hu).1⟩) *
            tensorRightOp F2 (star u * rightMulOp ⟨u, (hFN u hu).1⟩)) η‖ < ε) ∧
      (∀ s : groupVonNeumannAlgebra F2,
        ‖tensorLeftOp F2 (rightMulOp s) η‖ ^ 2 =
          (⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ).re) := by
  classical
  let Sops : Finset (H2 →L[ℂ] H2) :=
    (FQ.image fun q ↦ star q.1) ∪ FN ∪ (FN.image fun u ↦ star u)
  let θ : ℝ := min (ε ^ 2 / 8) (ε ^ 4 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  have hclose_each : ∀ T ∈ Sops,
      ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, r₀ ≤ r → r ≤ 1 →
        ‖haagMap r T (groupDelta (1 : F2)) - T (groupDelta (1 : F2))‖ < θ := fun T _ ↦
    exists_haagMap_delta_one_close T hθ
  choose r₀ hr₀_nonneg hr₀_lt hr₀_spec using fun T : Sops ↦ hclose_each T.1 T.2
  let r_lo : ℝ := Finset.fold max 0 r₀ Sops.attach
  have hr_lo_nonneg : 0 ≤ r_lo := by
    have h0 : (0 : ℝ) ≤ Finset.fold max 0 r₀ Sops.attach := by
      induction Sops.attach using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    exact h0
  have hr_lo_lt : r_lo < 1 := by
    have hlt : ∀ s : Finset Sops, Finset.fold max 0 r₀ s < 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact max_lt (hr₀_lt a) ih
    exact hlt Sops.attach
  have hr_lo_ge : ∀ T : Sops, r₀ T ≤ r_lo := fun T ↦ by
    have hge : ∀ s : Finset Sops, T ∈ s → r₀ T ≤ Finset.fold max 0 r₀ s := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => intro h; cases h
      | insert a s ha ih =>
        intro hmem
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih hs)
    exact hge Sops.attach (Finset.mem_attach _ T)
  let r : ℝ := (r_lo + 1) / 2
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr_ge : ∀ T : Sops, r₀ T ≤ r := fun T ↦ by dsimp only [r]; linarith [hr_lo_ge T]
  have hSops_lt : ∀ T ∈ Sops,
      ‖haagMap r T (groupDelta (1 : F2)) - T (groupDelta (1 : F2))‖ < θ := fun T hT ↦
    hr₀_spec ⟨T, hT⟩ r (hr_ge ⟨T, hT⟩) hr1.le
  let Mnorm : ℝ := FM.sum (fun x ↦ ‖x.1‖) + 1
  have hMnorm : 0 < Mnorm := by
    have h0 : 0 ≤ FM.sum (fun x ↦ ‖x.1‖) := Finset.sum_nonneg fun x _ ↦ norm_nonneg x.1
    linarith
  have hx_le_M : ∀ x ∈ FM, ‖x.1‖ ≤ Mnorm := fun x hx ↦ by
    have hle := Finset.single_le_sum (f := fun y : groupVonNeumannAlgebra F2 ↦ ‖y.1‖)
      (fun y _ ↦ norm_nonneg y.1) hx
    linarith
  let δ₀ : ℝ := min 1 (min (ε / Mnorm) (ε ^ 2 / 8))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (lt_min (div_pos hε hMnorm) (by positivity))
  have hrN_le_tail : ∀ N : ℕ, r ^ (N + 1) ≤ haagTruncTail r N := fun N ↦ by
    rw [haagTruncTail_def]
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_le : 1 - r ≤ 1 := by linarith
    have hge1 : 1 ≤ (2 * (N : ℝ) + 1) / (1 - r) + 2 / (1 - r) ^ 2 := by
      have h1 : 1 ≤ 1 / (1 - r) := (one_le_div h1r).mpr h1r_le
      have h2 : 1 / (1 - r) ≤ (2 * (N : ℝ) + 1) / (1 - r) :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) h1r.le
      have h3 : 0 ≤ 2 / (1 - r) ^ 2 := by positivity
      linarith
    calc r ^ (N + 1) = r ^ (N + 1) * 1 := (mul_one _).symm
      _ ≤ r ^ (N + 1) * ((2 * (N : ℝ) + 1) / (1 - r) + 2 / (1 - r) ^ 2) :=
          mul_le_mul_of_nonneg_left hge1 (pow_nonneg hr0 _)
  obtain ⟨N, hN⟩ := exists_haagTruncTail_lt hr0 hr1 hδ₀
  obtain ⟨η, hη_norm, hη_M, hη_Q, hη_N, hη_R⟩ :=
    haagKernel_vector_estimates hQM hQinj hr0 hr1 N
  have hδ_lt_1 : haagTruncTail r N < 1 := hN.trans_le (min_le_left _ _)
  have hδ_lt_M : haagTruncTail r N < ε / Mnorm :=
    hN.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lt_eps2 : haagTruncTail r N < ε ^ 2 / 8 :=
    hN.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, by linarith, ?_, ?_, ?_, hη_R⟩
  · intro x hx
    calc ‖⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x‖
        ≤ (haagTruncTail r N / 2) * ‖x.1‖ := hη_M x
      _ ≤ (haagTruncTail r N / 2) * Mnorm :=
          mul_le_mul_of_nonneg_left (hx_le_M x hx) (by linarith [haagTruncTail_nonneg hr0 hr1 N])
      _ < (ε / Mnorm / 2) * Mnorm :=
          mul_lt_mul_of_pos_right (by linarith) hMnorm
      _ = ε / 2 := by field_simp [hMnorm.ne']
      _ < ε := by linarith
  · intro q hq
    have hq_mem : star q.1 ∈ Sops :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
    have hq_lt : ‖haagMap r (star q.1) (groupDelta (1 : F2)) -
        star q.1 (groupDelta (1 : F2))‖ < ε ^ 2 / 8 :=
      (hSops_lt _ hq_mem).trans_le (min_le_left _ _)
    have hsq :
        ‖tensorLeftOp F2 q.1 η -
          tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η‖ ^ 2 < ε ^ 2 := by
      have h1 := hη_Q q (hFQ q hq)
      have h2 := hrN_le_tail N
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    nlinarith [norm_nonneg (tensorLeftOp F2 q.1 η -
      tensorRightOp F2 (rightMulOp ⟨q.1, hQM q.2⟩) η)]
  · intro u hu
    have hu_mem : u ∈ Sops :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hu)
    have hsu_mem : star u ∈ Sops :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    have hu_lt : ‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ < ε ^ 4 / 64 :=
      (hSops_lt _ hu_mem).trans_le (min_le_right _ _)
    have hsu_lt : ‖haagMap r (star u) (groupDelta (1 : F2)) -
        star u (groupDelta (1 : F2))‖ < ε ^ 4 / 64 :=
      (hSops_lt _ hsu_mem).trans_le (min_le_right _ _)
    have hsqrt_lt :
        Real.sqrt (‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
          ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖) <
        ε ^ 2 / 4 := by
      have hsum_lt :
          ‖haagMap r u (groupDelta (1 : F2)) - u (groupDelta (1 : F2))‖ +
            ‖haagMap r (star u) (groupDelta (1 : F2)) - star u (groupDelta (1 : F2))‖ <
          (ε ^ 2 / 4) ^ 2 := by
        have hε4 : 0 < ε ^ 4 := by positivity
        have : (ε ^ 2 / 4) ^ 2 = ε ^ 4 / 16 := by ring
        linarith
      calc Real.sqrt _ < Real.sqrt ((ε ^ 2 / 4) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsum_lt
        _ = ε ^ 2 / 4 := Real.sqrt_sq (by positivity)
    have hsq :
        ‖tensorLeftOp F2 u η -
          (tensorLeftOp F2 (rightMulOp ⟨u, (hFN u hu).1⟩) *
            tensorRightOp F2 (star u * rightMulOp ⟨u, (hFN u hu).1⟩)) η‖ ^ 2 < ε ^ 2 := by
      have h1 := hη_N u (hFN u hu)
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    nlinarith [norm_nonneg (tensorLeftOp F2 u η -
      (tensorLeftOp F2 (rightMulOp ⟨u, (hFN u hu).1⟩) *
        tensorRightOp F2 (star u * rightMulOp ⟨u, (hFN u hu).1⟩)) η)]

end FreeCMAP

end VonNeumannAlgebra
