module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

/-!
# Fredholm Compact Perturbations, Biorthogonal Duals, and the Bari–Kato Riesz Basis Theorem

Operator-theoretic Riesz basis theory over an arbitrary `RCLike` scalar field `𝕜` and index type
`ι` without countability or separability assumptions, combining Fredholm alternative isomorphisms
for injective compact perturbations of the identity, bounded-isomorphism stability and biorthogonal
duals of Riesz bases, `ω`-independence, Hilbert–Schmidt basis perturbation operators, and the
Bari–Kato and Paley–Wiener Riesz basis theorems with infinite-dimensional `ℓ²(ℕ, ℂ)` witnesses.

## Main declarations

- Fredholm compact-perturbation isomorphisms (`ContinuousLinearMap`):
  `bijective_one_sub_of_isCompactOperator`, `bijective_one_add_of_isCompactOperator`,
  `equivOfIsCompactOperatorSub`, `equivOfIsCompactOperatorAdd`.
- Isomorphism stability, synthesis equivalence, and biorthogonal duals (`InnerProductSpace`,
  `HilbertBasis`): `IsRieszBasis.isRieszSequence`, `IsRieszBasis.dense_span`,
  `IsRieszSequence.map_continuousLinearEquiv`, `IsRieszBasis.map_equiv`,
  `HilbertBasis.isRieszBasis_map_continuousLinearEquiv`, `IsRieszBasis.bijective_synthesisCLM`,
  `IsRieszBasis.rieszSynthesisEquiv`, `IsRieszBasis.inner_dualFamily_self`,
  `IsRieszBasis.inner_dualFamily_of_ne`, `IsRieszBasis.isRieszBasis_canonicalDualFamily`,
  `IsRieszBasis.eq_dualFamily_of_biorthogonal_offDiag`, `IsRieszBasis.isRieszBasis_of_biorthogonal`,
  `IsRieszBasis.hasSum_of_biorthogonal`.
- `ω`-independence and Bari–Kato perturbation theory (`InnerProductSpace`, `HilbertBasis`):
  `IsOmegaIndependent`, `IsRieszSequence.isOmegaIndependent`, `isOmegaIndependent_of_biorthogonal`,
  `HilbertBasis.perturbationCLM`, `HilbertBasis.hasSum_perturbationCLM`,
  `HilbertBasis.hasSum_one_add_perturbationCLM`, `HilbertBasis.perturbationCLM_apply_basis`,
  `HilbertBasis.norm_perturbationCLM_sq_le`, `HilbertBasis.isCompactOperator_perturbationCLM`,
  `HilbertBasis.equivOfSummableNormSubSq`, `isRieszBasis_of_summable_norm_sub_sq`,
  `isOmegaIndependent_iff_exists_isRieszBasis_of_summable_norm_sub_sq`,
  `isRieszBasis_of_tsum_norm_sub_sq_lt_one`, `isRieszBasis_of_summable_norm_sub_sq_of_biorthogonal`.
- Infinite-dimensional `ℓ²(ℕ, ℂ)` witnesses and sharpness (`InnerProductSpace`):
  `bariShearL2`, `tsum_norm_bariShearL2_sub_single_sq`, `inner_bariShearL2_zero_one_ne_zero`,
  `exists_isRieszBasis_bariShearL2`, `bariZeroHeadL2`, `tsum_norm_bariZeroHeadL2_sub_single_sq`,
  `not_isOmegaIndependent_bariZeroHeadL2`, `not_isRieszBasis_bariZeroHeadL2`,
  `exists_bari_rieszBasis_witness_and_sharpness`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace ContinuousLinearMap

/-! ### Fredholm alternative isomorphisms for compact perturbations of the identity -/

section FredholmIsomorphism

variable {𝕜 E : Type*} [NormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {K : E →L[𝕜] E}

omit [CompleteSpace E] in
/-- **Fredholm alternative bijectivity for `1 - K`**: on a normed space `E` over an `RCLike` normed
field `𝕜`, if `K : E →L[𝕜] E` is a compact operator and `1 - K` is injective, then `1 - K` is
bijective. -/
theorem bijective_one_sub_of_isCompactOperator (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 - K : E →L[𝕜] E)) :
    Function.Bijective (1 - K : E →L[𝕜] E) := by
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨n, hn⟩ := hK.exists_range_pow_succ_eq_one_sub
  set A : E →ₗ[𝕜] E := ((1 - K : E →L[𝕜] E) : E →ₗ[𝕜] E)
  have hinj_pow : ∀ m : ℕ, Function.Injective ((A ^ m : E →ₗ[𝕜] E)) := by
    intro m
    induction m with
    | zero => intro _ _ h; exact h
    | succ m ih =>
      intro u w huw
      rw [pow_succ', mul_apply_eq_comp] at huw
      exact ih (hinj huw)
  have hy : (A ^ n) y ∈ LinearMap.range (A ^ (n + 1)) := hn.symm ▸ LinearMap.mem_range_self _ y
  obtain ⟨z, hz⟩ := hy
  rw [pow_succ, mul_apply_eq_comp] at hz
  exact ⟨z, hinj_pow n hz⟩

omit [CompleteSpace E] in
/-- **Fredholm alternative bijectivity for `1 + K`**: on a normed space `E` over an `RCLike` normed
field `𝕜`, if `K : E →L[𝕜] E` is a compact operator and `1 + K` is injective, then `1 + K` is
bijective. -/
theorem bijective_one_add_of_isCompactOperator (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 + K : E →L[𝕜] E)) :
    Function.Bijective (1 + K : E →L[𝕜] E) := by
  have hbij := bijective_one_sub_of_isCompactOperator (K := -K) hK.neg
    (by simpa only [sub_neg_eq_add] using hinj)
  simpa only [sub_neg_eq_add] using hbij

/-- Topological linear automorphism `E ≃L[𝕜] E` lifting an injective compact perturbation `1 - K`
of the identity on a Banach space `E`. -/
def equivOfIsCompactOperatorSub (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 - K : E →L[𝕜] E)) : E ≃L[𝕜] E :=
  let _ : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (bijective_one_sub_of_isCompactOperator hK hinj).2)

@[simp, grind =] theorem equivOfIsCompactOperatorSub_apply (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 - K : E →L[𝕜] E)) (x : E) :
    equivOfIsCompactOperatorSub hK hinj x = (1 - K : E →L[𝕜] E) x := by rfl

@[simp] theorem coe_equivOfIsCompactOperatorSub (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 - K : E →L[𝕜] E)) :
    (equivOfIsCompactOperatorSub hK hinj : E →L[𝕜] E) = 1 - K := by
  ext x; rfl

/-- Topological linear automorphism `E ≃L[𝕜] E` lifting an injective compact perturbation `1 + K`
of the identity on a Banach space `E`. -/
def equivOfIsCompactOperatorAdd (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 + K : E →L[𝕜] E)) : E ≃L[𝕜] E :=
  equivOfIsCompactOperatorSub (K := -K) hK.neg (by simpa only [sub_neg_eq_add] using hinj)

@[simp, grind =] theorem equivOfIsCompactOperatorAdd_apply (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 + K : E →L[𝕜] E)) (x : E) :
    equivOfIsCompactOperatorAdd hK hinj x = (1 + K : E →L[𝕜] E) x := by
  simp [equivOfIsCompactOperatorAdd, sub_neg_eq_add]

@[simp] theorem coe_equivOfIsCompactOperatorAdd (hK : IsCompactOperator K)
    (hinj : Function.Injective (1 + K : E →L[𝕜] E)) :
    (equivOfIsCompactOperatorAdd hK hinj : E →L[𝕜] E) = 1 + K := by
  ext x; exact equivOfIsCompactOperatorAdd_apply hK hinj x

end FredholmIsomorphism

end ContinuousLinearMap

namespace InnerProductSpace

/-! ### Bounded linear isomorphism stability and biorthogonal dual Riesz bases -/

section RieszProjections

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {v : ι → H} {A B : ℝ}

/-- Every `(A, B)`-Riesz basis is an `(A, B)`-Riesz sequence. -/
theorem IsRieszBasis.isRieszSequence (hb : IsRieszBasis 𝕜 v A B) : IsRieszSequence 𝕜 v A B :=
  (isRieszBasis_iff.mp hb).1

/-- Every Riesz basis has dense `𝕜`-linear span in `H`. -/
theorem IsRieszBasis.dense_span (hb : IsRieszBasis 𝕜 v A B) :
    Dense (Submodule.span 𝕜 (Set.range v) : Set H) :=
  (isRieszBasis_iff.mp hb).2

end RieszProjections

section MapContinuousLinearEquiv

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H} {A B : ℝ}

/-- Bounded linear isomorphisms `T : H ≃L[𝕜] H'` preserve Riesz sequences, transforming `(A, B)` to
`(A * (max ‖T⁻¹‖ 1)⁻¹ ^ 2, B * max (‖T‖ ^ 2) 1)`. -/
theorem IsRieszSequence.map_continuousLinearEquiv (hr : IsRieszSequence 𝕜 v A B)
    (T : H ≃L[𝕜] H') :
    IsRieszSequence 𝕜 (fun i ↦ T (v i))
      (A * (max ‖(T.symm : H' →L[𝕜] H)‖ 1)⁻¹ ^ 2)
      (B * max (‖(T : H →L[𝕜] H')‖ ^ 2) 1) := by
  set M₁ : ℝ := max ‖(T.symm : H' →L[𝕜] H)‖ 1
  set M₂ : ℝ := max (‖(T : H →L[𝕜] H')‖ ^ 2) 1
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hr
  have hM₁_ge : 1 ≤ M₁ := le_max_right _ _
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge
  have hinv_le : M₁⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hM₁_pos.le)
    (inv_le_one_of_one_le₀ hM₁_ge)
  have hA' : 0 < A * M₁⁻¹ ^ 2 := by positivity
  have hAB' : A * M₁⁻¹ ^ 2 ≤ B * M₂ :=
    (mul_le_of_le_one_right hA.le hinv_le).trans
      (hAB.trans (le_mul_of_one_le_right (hA.trans_le hAB).le (le_max_right _ _)))
  refine isRieszSequence_iff_finset.mpr ⟨hA', hAB', fun s c ↦ ?_⟩
  set x : H := ∑ i ∈ s, c i • v i
  have hmap : ∑ i ∈ s, c i • T (v i) = T x := by
    simp [x, map_sum, map_smul]
  rw [hmap]
  refine ⟨?_, ?_⟩
  · have hx_le : ‖x‖ ≤ M₁ * ‖T x‖ := by
      calc ‖x‖ = ‖(T.symm : H' →L[𝕜] H) (T x)‖ := by simp
        _ ≤ ‖(T.symm : H' →L[𝕜] H)‖ * ‖T x‖ := (T.symm : H' →L[𝕜] H).le_opNorm (T x)
        _ ≤ M₁ * ‖T x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hlow : M₁⁻¹ * ‖x‖ ≤ ‖T x‖ := (inv_mul_le_iff₀ hM₁_pos).mpr hx_le
    calc (A * M₁⁻¹ ^ 2) * ∑ i ∈ s, ‖c i‖ ^ 2
        = M₁⁻¹ ^ 2 * (A * ∑ i ∈ s, ‖c i‖ ^ 2) := by ring
      _ ≤ M₁⁻¹ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hr.le_norm_sum_sq s c) (sq_nonneg _)
      _ = (M₁⁻¹ * ‖x‖) ^ 2 := by ring
      _ ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
  · calc ‖T x‖ ^ 2 ≤ (‖(T : H →L[𝕜] H')‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((T : H →L[𝕜] H').le_opNorm x) 2
      _ = ‖(T : H →L[𝕜] H')‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      _ ≤ M₂ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      _ ≤ M₂ * (B * ∑ i ∈ s, ‖c i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hr.norm_sum_sq_le s c) (zero_le_one.trans (le_max_right _ _))
      _ = (B * M₂) * ∑ i ∈ s, ‖c i‖ ^ 2 := by ring

private lemma dense_span_range_continuousLinearEquiv (T : H ≃L[𝕜] H')
    (hd : Dense (Submodule.span 𝕜 (Set.range v) : Set H)) :
    Dense (Submodule.span 𝕜 (Set.range fun i ↦ T (v i)) : Set H') := by
  refine (T.surjective.denseRange.dense_image T.continuous hd).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.span_induction (fun z ⟨i, hz⟩ ↦ hz ▸ Submodule.subset_span ⟨i, rfl⟩)
    (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx

/-- Bounded linear isomorphisms `T : H ≃L[𝕜] H'` preserve Riesz bases, transforming bounds `(A, B)`
to `(A * (max ‖T⁻¹‖ 1)⁻¹ ^ 2, B * max (‖T‖ ^ 2) 1)`. -/
theorem IsRieszBasis.map_equiv (hb : IsRieszBasis 𝕜 v A B) (T : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ T (v i))
      (A * (max ‖(T.symm : H' →L[𝕜] H)‖ 1)⁻¹ ^ 2)
      (B * max (‖(T : H →L[𝕜] H')‖ ^ 2) 1) :=
  isRieszBasis_iff.mpr ⟨hb.isRieszSequence.map_continuousLinearEquiv T,
    dense_span_range_continuousLinearEquiv T hb.dense_span⟩

end MapContinuousLinearEquiv

end InnerProductSpace

namespace HilbertBasis

open InnerProductSpace

section MapContinuousLinearEquiv

variable {𝕜 H H' ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-- Image of a `HilbertBasis` under any topological linear isomorphism `T : H ≃L[𝕜] H'` is a Riesz
basis of `H'`. -/
theorem isRieszBasis_map_continuousLinearEquiv (b : HilbertBasis ι 𝕜 H) (T : H ≃L[𝕜] H') :
    IsRieszBasis 𝕜 (fun i ↦ T (b i))
      ((max ‖(T.symm : H' →L[𝕜] H)‖ 1)⁻¹ ^ 2)
      (max (‖(T : H →L[𝕜] H')‖ ^ 2) 1) := by
  simpa only [one_mul] using b.isRieszBasis.map_equiv T

end MapContinuousLinearEquiv

end HilbertBasis

namespace InnerProductSpace

section DualRieszBasis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {A B : ℝ}

/-- The synthesis operator `ℓ²(ι, 𝕜) →L[𝕜] H` of an `(A, B)`-Riesz basis in a complete Hilbert
space is bijective. -/
theorem IsRieszBasis.bijective_synthesisCLM (hb : IsRieszBasis 𝕜 v A B) :
    Function.Bijective hb.isRieszSequence.isBesselFamily.synthesisCLM := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun x ↦
    ⟨hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x,
      hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM x⟩⟩
  have hsub : hb.isRieszSequence.isBesselFamily.synthesisCLM (c₁ - c₂) = 0 := by
    rw [map_sub, h, sub_self]
  have hle := hb.isRieszSequence.le_norm_synthesisCLM_sq (c₁ - c₂)
  rw [hsub, norm_zero, zero_pow two_ne_zero] at hle
  have hA : 0 < A := (isRieszSequence_iff.mp hb.isRieszSequence).1
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hA) (sq_nonneg _))))

/-- Topological linear isomorphism `ℓ²(ι, 𝕜) ≃L[𝕜] H` lifting the synthesis operator of a Riesz
basis in a complete Hilbert space. -/
def IsRieszBasis.rieszSynthesisEquiv (hb : IsRieszBasis 𝕜 v A B) :
    lp (fun _ : ι ↦ 𝕜) 2 ≃L[𝕜] H :=
  ContinuousLinearEquiv.ofBijective hb.isRieszSequence.isBesselFamily.synthesisCLM
    (LinearMap.ker_eq_bot.mpr hb.bijective_synthesisCLM.1)
    (LinearMap.range_eq_top.mpr hb.bijective_synthesisCLM.2)

@[simp, grind =] theorem IsRieszBasis.rieszSynthesisEquiv_apply (hb : IsRieszBasis 𝕜 v A B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hb.rieszSynthesisEquiv c = hb.isRieszSequence.isBesselFamily.synthesisCLM c := by rfl

@[simp] theorem IsRieszBasis.coe_rieszSynthesisEquiv (hb : IsRieszBasis 𝕜 v A B) :
    (hb.rieszSynthesisEquiv : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H) =
      hb.isRieszSequence.isBesselFamily.synthesisCLM := by
  ext c; rfl

@[simp] theorem IsRieszBasis.rieszSynthesisEquiv_symm_apply (hb : IsRieszBasis 𝕜 v A B) (x : H) :
    hb.rieszSynthesisEquiv.symm x =
      hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x :=
  hb.rieszSynthesisEquiv.injective (by
    rw [hb.rieszSynthesisEquiv.apply_symm_apply, hb.rieszSynthesisEquiv_apply]
    exact (hb.isHilbertFrame.synthesisCLM_dualFamily_analysisCLM x).symm)

/-- Diagonal biorthogonality `⟪\tilde{v}_i, v_i⟫_𝕜 = 1` between a Riesz basis and its canonical
dual family. -/
theorem IsRieszBasis.inner_dualFamily_self (hb : IsRieszBasis 𝕜 v A B) (i : ι) :
    ⟪hb.isHilbertFrame.dualFamily i, v i⟫_𝕜 = 1 := by
  classical
  have hsingle : hb.rieszSynthesisEquiv (lp.single 2 i (1 : 𝕜)) = v i := by
    rw [hb.rieszSynthesisEquiv_apply, IsBesselFamily.synthesisCLM_single, one_smul]
  have hcoord := congrArg (fun c : lp (fun _ : ι ↦ 𝕜) 2 ↦ (c : ι → 𝕜) i)
    (hb.rieszSynthesisEquiv.symm_apply_apply (lp.single 2 i (1 : 𝕜)))
  rw [hsingle, hb.rieszSynthesisEquiv_symm_apply, IsBesselFamily.analysisCLM_apply,
    lp.single_apply, Pi.single_eq_same] at hcoord
  exact hcoord

/-- Off-diagonal biorthogonality `⟪\tilde{v}_i, v_j⟫_𝕜 = 0` (`i ≠ j`) between a Riesz basis and its
canonical dual family. -/
theorem IsRieszBasis.inner_dualFamily_of_ne (hb : IsRieszBasis 𝕜 v A B) {i j : ι} (hij : i ≠ j) :
    ⟪hb.isHilbertFrame.dualFamily i, v j⟫_𝕜 = 0 := by
  classical
  have hsingle : hb.rieszSynthesisEquiv (lp.single 2 j (1 : 𝕜)) = v j := by
    rw [hb.rieszSynthesisEquiv_apply, IsBesselFamily.synthesisCLM_single, one_smul]
  have hcoord := congrArg (fun c : lp (fun _ : ι ↦ 𝕜) 2 ↦ (c : ι → 𝕜) i)
    (hb.rieszSynthesisEquiv.symm_apply_apply (lp.single 2 j (1 : 𝕜)))
  rw [hsingle, hb.rieszSynthesisEquiv_symm_apply, IsBesselFamily.analysisCLM_apply,
    lp.single_apply, Pi.single_eq_of_ne hij] at hcoord
  exact hcoord

/-- The canonical dual family `hb.isHilbertFrame.dualFamily` of an `(A, B)`-Riesz basis is a
`(B⁻¹, A⁻¹)`-Riesz basis of `H`. -/
theorem IsRieszBasis.isRieszBasis_canonicalDualFamily (hb : IsRieszBasis 𝕜 v A B) :
    IsRieszBasis 𝕜 hb.isHilbertFrame.dualFamily B⁻¹ A⁻¹ := by
  obtain ⟨hA, hAB, _⟩ := isRieszSequence_iff.mp hb.isRieszSequence
  have hB : 0 < B := hA.trans_le hAB
  refine isRieszBasis_iff.mpr ⟨(isRieszSequence_iff_bessel_and_moment (inv_pos.mpr hB)
      (inv_anti₀ hA hAB)).mpr
    ⟨hb.isHilbertFrame.isHilbertFrame_dualFamily.isBesselFamily, fun c ↦ ?_⟩, ?_⟩
  · refine ⟨hb.rieszSynthesisEquiv c, fun i ↦ ?_, ?_⟩
    · have h := congrArg (fun d : lp (fun _ : ι ↦ 𝕜) 2 ↦ (d : ι → 𝕜) i)
        (hb.rieszSynthesisEquiv.symm_apply_apply c)
      simpa only [hb.rieszSynthesisEquiv_symm_apply, IsBesselFamily.analysisCLM_apply] using h
    · rw [inv_inv, hb.rieszSynthesisEquiv_apply]
      calc ‖hb.isRieszSequence.isBesselFamily.synthesisCLM c‖ ^ 2
          ≤ (‖hb.isRieszSequence.isBesselFamily.synthesisCLM‖ * ‖c‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (hb.isRieszSequence.isBesselFamily.synthesisCLM.le_opNorm c) 2
        _ ≤ (√B * ‖c‖) ^ 2 := by
            gcongr; exact hb.isRieszSequence.isBesselFamily.norm_synthesisCLM_le
        _ = B * ‖c‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]
  · rw [hb.isHilbertFrame.dualFamily_def]
    exact dense_span_range_continuousLinearEquiv hb.isHilbertFrame.frameEquiv.symm hb.dense_span

/-- **Uniqueness of the biorthogonal dual of a Riesz basis**: any family `w : ι → H` biorthogonal
to an `(A, B)`-Riesz basis `v` coincides pointwise with `hb.isHilbertFrame.dualFamily`. -/
theorem IsRieszBasis.eq_dualFamily_of_biorthogonal_offDiag (hb : IsRieszBasis 𝕜 v A B) {w : ι → H}
    (hdiag : ∀ i, ⟪w i, v i⟫_𝕜 = 1) (hoff : ∀ i j, i ≠ j → ⟪w i, v j⟫_𝕜 = 0) (i : ι) :
    w i = hb.isHilbertFrame.dualFamily i := by
  refine sub_eq_zero.mp (hb.isHilbertFrame.eq_zero_of_forall_inner_eq_zero fun j ↦ ?_)
  rw [inner_sub_right, ← inner_conj_symm (v j) (w i),
    ← inner_conj_symm (v j) (hb.isHilbertFrame.dualFamily i)]
  by_cases hij : i = j
  · subst hij; rw [hdiag i, hb.inner_dualFamily_self i, sub_self]
  · rw [hoff i j hij, hb.inner_dualFamily_of_ne hij, sub_self]

/-- Any family `w : ι → H` biorthogonal to an `(A, B)`-Riesz basis `v` is a `(B⁻¹, A⁻¹)`-Riesz
basis of `H`. -/
theorem IsRieszBasis.isRieszBasis_of_biorthogonal (hb : IsRieszBasis 𝕜 v A B) {w : ι → H}
    (hdiag : ∀ i, ⟪w i, v i⟫_𝕜 = 1) (hoff : ∀ i j, i ≠ j → ⟪w i, v j⟫_𝕜 = 0) :
    IsRieszBasis 𝕜 w B⁻¹ A⁻¹ := by
  have hw : w = hb.isHilbertFrame.dualFamily :=
    funext (hb.eq_dualFamily_of_biorthogonal_offDiag hdiag hoff)
  exact hw ▸ hb.isRieszBasis_canonicalDualFamily

/-- Unconditional biorthogonal expansions `x = ∑' i, ⟪w i, x⟫_𝕜 • v i = ∑' i, ⟪v i, x⟫_𝕜 • w i`
for any family `w` biorthogonal to a Riesz basis `v`. -/
theorem IsRieszBasis.hasSum_of_biorthogonal (hb : IsRieszBasis 𝕜 v A B) {w : ι → H}
    (hdiag : ∀ i, ⟪w i, v i⟫_𝕜 = 1) (hoff : ∀ i j, i ≠ j → ⟪w i, v j⟫_𝕜 = 0) (x : H) :
    HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x ∧ HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := by
  have hw : w = hb.isHilbertFrame.dualFamily :=
    funext (hb.eq_dualFamily_of_biorthogonal_offDiag hdiag hoff)
  subst hw
  exact ⟨hb.isHilbertFrame.hasSum_inner_dualFamily_smul x,
    hb.isHilbertFrame.hasSum_inner_smul_dualFamily x⟩

end DualRieszBasis

/-! ### `ω`-independence, Hilbert–Schmidt perturbations, and the Bari–Kato theorem -/

section OmegaIndependent

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is `ω`-independent (`ℓ²`-independent) if the only
coefficient family `c : ℓ²(ι, 𝕜)` whose series `∑' i, c i • v i` converges unconditionally to `0`
is `c = 0`. -/
def IsOmegaIndependent (v : ι → H) : Prop :=
  ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ (c : ι → 𝕜) i • v i) 0 → c = 0

variable (𝕜) in
/-- Definitional equation for `InnerProductSpace.IsOmegaIndependent`. -/
theorem isOmegaIndependent_def (v : ι → H) : IsOmegaIndependent 𝕜 v =
    (∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ (c : ι → 𝕜) i • v i) 0 → c = 0) := by rfl

@[simp, grind =] theorem isOmegaIndependent_iff {v : ι → H} : IsOmegaIndependent 𝕜 v ↔
    ∀ c : lp (fun _ : ι ↦ 𝕜) 2, HasSum (fun i ↦ (c : ι → 𝕜) i • v i) 0 → c = 0 := by rfl

/-- Existence of a biorthogonal witness `w : ι → H` with nonvanishing diagonal pairings
`⟪w i, v i⟫_𝕜 ≠ 0` and vanishing off-diagonal pairings `⟪w i, v j⟫_𝕜 = 0` (`i ≠ j`) implies
`IsOmegaIndependent 𝕜 v`. -/
theorem isOmegaIndependent_of_biorthogonal {v w : ι → H} (hdiag : ∀ i, ⟪w i, v i⟫_𝕜 ≠ 0)
    (hoff : ∀ i j, i ≠ j → ⟪w i, v j⟫_𝕜 = 0) : IsOmegaIndependent 𝕜 v := by
  classical
  intro c hc
  ext i
  have hinner : HasSum (fun j ↦ (c : ι → 𝕜) j * ⟪w i, v j⟫_𝕜) 0 := by
    simpa [inner_smul_right] using (innerSL 𝕜 (w i)).hasSum hc
  have hfin : HasSum (fun j ↦ (c : ι → 𝕜) j * ⟪w i, v j⟫_𝕜) ((c : ι → 𝕜) i * ⟪w i, v i⟫_𝕜) := by
    simpa using hasSum_sum_of_ne_finset_zero (s := ({i} : Finset ι)) fun j hj ↦ by
      rw [hoff i j (Ne.symm (by simpa using hj)), mul_zero]
  exact (mul_eq_zero.mp (hfin.unique hinner)).resolve_right (hdiag i)

/-- Every Riesz sequence in a complete Hilbert space is `ω`-independent. -/
theorem IsRieszSequence.isOmegaIndependent [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsOmegaIndependent 𝕜 v := by
  intro c hc
  have hsyn : hr.isBesselFamily.synthesisCLM c = 0 :=
    (hr.isBesselFamily.hasSum_synthesisCLM c).unique hc
  have hle := hr.le_norm_synthesisCLM_sq c
  rw [hsyn, norm_zero, zero_pow two_ne_zero] at hle
  have hA : 0 < A := (isRieszSequence_iff.mp hr).1
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hA) (sq_nonneg _)))

end OmegaIndependent

end InnerProductSpace

namespace HilbertBasis

open InnerProductSpace

section Perturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma isBesselFamily_of_summable_norm_sq {u : ι → H}
    (hu : Summable (fun i ↦ ‖u i‖ ^ 2)) :
    IsBesselFamily 𝕜 u (∑' i, ‖u i‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨tsum_nonneg fun _ ↦ sq_nonneg _, fun x ↦ ?_⟩
  have hle : ∀ i, ‖⟪u i, x⟫_𝕜‖ ^ 2 ≤ ‖u i‖ ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
    calc ‖⟪u i, x⟫_𝕜‖ ^ 2 ≤ (‖u i‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖u i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
  have hsum := (hu.mul_right (‖x‖ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle
  exact ⟨hsum, (hsum.tsum_le_tsum hle (hu.mul_right (‖x‖ ^ 2))).trans_eq tsum_mul_right⟩

variable [CompleteSpace H]

/-- Hilbert–Schmidt perturbation operator `K : H →L[𝕜] H` associated to a `HilbertBasis` `b` and a
quadratically close family `v : ι → H` (`∑' i, ‖v i - b i‖ ^ 2 < ∞`), sending
`x ↦ ∑' i, ⟪b i, x⟫_𝕜 • (v i - b i)`. -/
def perturbationCLM (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) : H →L[𝕜] H :=
  (isBesselFamily_of_summable_norm_sq hv).synthesisCLM.comp b.orthonormal.isBesselFamily.analysisCLM

/-- Unconditional `HasSum` expansion `∑' i, ⟪b i, x⟫_𝕜 • (v i - b i) = b.perturbationCLM hv x`. -/
theorem hasSum_perturbationCLM (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (x : H) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • (v i - b i)) (b.perturbationCLM hv x) := by
  simpa [perturbationCLM, IsBesselFamily.analysisCLM_apply] using
    (isBesselFamily_of_summable_norm_sq hv).hasSum_synthesisCLM
      (b.orthonormal.isBesselFamily.analysisCLM x)

/-- Pointwise series formula `b.perturbationCLM hv x = ∑' i, ⟪b i, x⟫_𝕜 • (v i - b i)`. -/
theorem perturbationCLM_apply (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (x : H) :
    b.perturbationCLM hv x = ∑' i, ⟪b i, x⟫_𝕜 • (v i - b i) :=
  (b.hasSum_perturbationCLM hv x).tsum_eq.symm

/-- Unconditional `HasSum` expansion `∑' i, ⟪b i, x⟫_𝕜 • v i = (1 + b.perturbationCLM hv) x`. -/
theorem hasSum_one_add_perturbationCLM (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (x : H) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • v i) (((1 + b.perturbationCLM hv) : H →L[𝕜] H) x) := by
  have hb_sum : HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • b i) x := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr x
  simpa only [add_apply, one_apply_eq_self, ← smul_add, add_sub_cancel] using
    hb_sum.add (b.hasSum_perturbationCLM hv x)

/-- Evaluation of `b.perturbationCLM hv` on each basis element `b i` gives `v i - b i`. -/
@[simp] theorem perturbationCLM_apply_basis (b : HilbertBasis ι 𝕜 H)
    {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (i : ι) :
    b.perturbationCLM hv (b i) = v i - b i := by
  classical
  have hsingle : b.orthonormal.isBesselFamily.analysisCLM (b i) = lp.single 2 i 1 := by
    ext j
    rw [IsBesselFamily.analysisCLM_apply, ← b.repr_apply_apply, b.repr_self]
  change (isBesselFamily_of_summable_norm_sq hv).synthesisCLM
    (b.orthonormal.isBesselFamily.analysisCLM (b i)) = v i - b i
  rw [hsingle, IsBesselFamily.synthesisCLM_single, one_smul]

/-- The perturbed operator `1 + b.perturbationCLM hv` maps each basis vector `b i` to `v i`. -/
theorem one_add_perturbationCLM_apply_basis (b : HilbertBasis ι 𝕜 H)
    {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (i : ι) :
    ((1 + b.perturbationCLM hv) : H →L[𝕜] H) (b i) = v i := by
  simp [add_sub_cancel]

/-- Hilbert–Schmidt operator-norm bound `‖b.perturbationCLM hv‖ ^ 2 ≤ ∑' i, ‖v i - b i‖ ^ 2`. -/
theorem norm_perturbationCLM_sq_le (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) :
    ‖b.perturbationCLM hv‖ ^ 2 ≤ ∑' i, ‖v i - b i‖ ^ 2 := by
  set S : ℝ := ∑' i, ‖v i - b i‖ ^ 2
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ sq_nonneg _
  have hop : ‖b.perturbationCLM hv‖ ≤ √S := by
    calc ‖b.perturbationCLM hv‖
        ≤ ‖(isBesselFamily_of_summable_norm_sq hv).synthesisCLM‖ *
            ‖b.orthonormal.isBesselFamily.analysisCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ √S * √1 := mul_le_mul
          (isBesselFamily_of_summable_norm_sq hv).norm_synthesisCLM_le
          b.orthonormal.isBesselFamily.norm_analysisCLM_le
          (norm_nonneg _) (Real.sqrt_nonneg S)
      _ = √S := by simp
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hS_nn)

/-- Compactness of `b.perturbationCLM hv` as an operator-norm limit of finite-rank truncations. -/
theorem isCompactOperator_perturbationCLM (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) :
    IsCompactOperator (b.perturbationCLM hv) := by
  classical
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  let K_fin : Finset ι → H →L[𝕜] H := fun F ↦
    ∑ i ∈ F, (innerSL 𝕜 (b i)).smulRight (v i - b i)
  have hK_compact : ∀ F : Finset ι, IsCompactOperator (K_fin F) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      simpa [K_fin] using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
    | @insert j s hjs ih =>
      have hrank1 : IsCompactOperator ((innerSL 𝕜 (b j)).smulRight (v j - b j)) := by
        have hfac : (innerSL 𝕜 (b j)).smulRight (v j - b j) =
            ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (v j - b j)).comp (innerSL 𝕜 (b j)) := by
          ext x; simp
        rw [hfac, ContinuousLinearMap.coe_comp]
        exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b j))).clm_comp _
      have hsum_eq : K_fin (insert j s) =
          (innerSL 𝕜 (b j)).smulRight (v j - b j) + K_fin s := by
        simp [K_fin, Finset.sum_insert hjs]
      rw [hsum_eq, FunLike.coe_add]
      exact hrank1.add ih
  have htend : Tendsto K_fin atTop (𝓝 (b.perturbationCLM hv)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htail_bound : ∀ F : Finset ι, ‖K_fin F - b.perturbationCLM hv‖ ≤
        √((∑' i, ‖v i - b i‖ ^ 2) - ∑ i ∈ F, ‖v i - b i‖ ^ 2) := fun F ↦ by
      let u : ι → H := fun i ↦ if i ∈ F then b i else v i
      have hu_le : ∀ i, ‖u i - b i‖ ^ 2 ≤ ‖v i - b i‖ ^ 2 := fun i ↦ by
        dsimp only [u]; split_ifs <;> simp
      have hu : Summable (fun i ↦ ‖u i - b i‖ ^ 2) :=
        hv.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hu_le
      have hsub_eq : b.perturbationCLM hv - K_fin F = b.perturbationCLM hu := by
        ext x
        have hF_sum : HasSum (fun i ↦ if i ∈ F then ⟪b i, x⟫_𝕜 • (v i - b i) else 0)
            (K_fin F x) := by
          have hk : K_fin F x =
              ∑ i ∈ F, (if i ∈ F then ⟪b i, x⟫_𝕜 • (v i - b i) else 0) := by
            have hk0 : K_fin F x = ∑ i ∈ F, ⟪b i, x⟫_𝕜 • (v i - b i) := by simp [K_fin]
            rw [hk0]
            exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          rw [hk]
          exact hasSum_sum_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
        have hadd := hF_sum.add (b.hasSum_perturbationCLM hu x)
        have hterm : (fun i ↦ (if i ∈ F then ⟪b i, x⟫_𝕜 • (v i - b i) else 0) +
            ⟪b i, x⟫_𝕜 • (u i - b i)) = fun i ↦ ⟪b i, x⟫_𝕜 • (v i - b i) := by
          ext i; dsimp only [u]; split_ifs <;> simp
        rw [hterm] at hadd
        have heq := (b.hasSum_perturbationCLM hv x).unique hadd
        rw [sub_apply, heq, add_sub_cancel_left]
      have htsum_tail : (∑' i, ‖u i - b i‖ ^ 2) =
          (∑' i, ‖v i - b i‖ ^ 2) - ∑ i ∈ F, ‖v i - b i‖ ^ 2 := by
        have hF_norm : HasSum (fun i ↦ if i ∈ F then ‖v i - b i‖ ^ 2 else 0)
            (∑ i ∈ F, ‖v i - b i‖ ^ 2) := by
          have hsum_eq : ∑ i ∈ F, ‖v i - b i‖ ^ 2 =
              ∑ i ∈ F, (if i ∈ F then ‖v i - b i‖ ^ 2 else 0) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          rw [hsum_eq]
          exact hasSum_sum_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
        have hadd := hF_norm.add hu.hasSum
        have hterm : (fun i ↦ (if i ∈ F then ‖v i - b i‖ ^ 2 else 0) + ‖u i - b i‖ ^ 2) =
            fun i ↦ ‖v i - b i‖ ^ 2 := by
          ext i; dsimp only [u]; split_ifs <;> simp
        rw [hterm] at hadd
        linarith [hv.hasSum.unique hadd]
      rw [norm_sub_rev, hsub_eq, ← Real.sqrt_sq (norm_nonneg _), ← htsum_tail]
      exact Real.sqrt_le_sqrt (b.norm_perturbationCLM_sq_le hu)
    have hzero : Tendsto (fun F : Finset ι ↦
        √((∑' i, ‖v i - b i‖ ^ 2) - ∑ i ∈ F, ‖v i - b i‖ ^ 2)) atTop (𝓝 0) := by
      have hhas : Tendsto (fun F : Finset ι ↦ ∑ i ∈ F, ‖v i - b i‖ ^ 2) atTop
          (𝓝 (∑' i, ‖v i - b i‖ ^ 2)) := hv.hasSum
      have hsub := (tendsto_const_nhds (x := ∑' i, ‖v i - b i‖ ^ 2)).sub hhas
      rw [sub_self] at hsub
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsub
    exact squeeze_zero (fun _ ↦ norm_nonneg _) htail_bound hzero
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hK_compact)

private lemma injective_one_add_perturbationCLM (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (hω : IsOmegaIndependent 𝕜 v) :
    Function.Injective (1 + b.perturbationCLM hv : H →L[𝕜] H) := by
  intro x y hxy
  rw [← sub_eq_zero]
  set z : H := x - y
  have hz0 : ((1 + b.perturbationCLM hv) : H →L[𝕜] H) z = 0 := by
    simp [z, map_sub, hxy]
  have hsum : HasSum (fun i ↦ (b.repr z : ι → 𝕜) i • v i) 0 := by
    simpa only [b.repr_apply_apply, hz0] using b.hasSum_one_add_perturbationCLM hv z
  exact b.repr.injective (by rw [map_zero]; exact hω (b.repr z) hsum)

/-- **Bari–Kato basis perturbation isomorphism**: if `v : ι → H` is `ω`-independent and
quadratically close (`∑' i, ‖v i - b i‖ ^ 2 < ∞`) to a `HilbertBasis` `b`, then
`1 + b.perturbationCLM hv` lifts to a topological linear automorphism `H ≃L[𝕜] H` carrying each
`b i` to `v i`. -/
def equivOfSummableNormSubSq (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (hω : IsOmegaIndependent 𝕜 v) : H ≃L[𝕜] H :=
  ContinuousLinearMap.equivOfIsCompactOperatorAdd
    (b.isCompactOperator_perturbationCLM hv)
    (injective_one_add_perturbationCLM b hv hω)

@[simp, grind =] theorem equivOfSummableNormSubSq_apply
    (b : HilbertBasis ι 𝕜 H) {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2))
    (hω : IsOmegaIndependent 𝕜 v) (x : H) :
    b.equivOfSummableNormSubSq hv hω x = ((1 + b.perturbationCLM hv) : H →L[𝕜] H) x := by
  simp [equivOfSummableNormSubSq]

@[simp] theorem coe_equivOfSummableNormSubSq
    (b : HilbertBasis ι 𝕜 H) {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2))
    (hω : IsOmegaIndependent 𝕜 v) :
    (b.equivOfSummableNormSubSq hv hω : H →L[𝕜] H) = 1 + b.perturbationCLM hv := by
  ext x; exact b.equivOfSummableNormSubSq_apply hv hω x

/-- Evaluation of `b.equivOfSummableNormSubSq hv hω` on basis elements gives `v i`. -/
theorem equivOfSummableNormSubSq_apply_basis
    (b : HilbertBasis ι 𝕜 H) {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2))
    (hω : IsOmegaIndependent 𝕜 v) (i : ι) :
    b.equivOfSummableNormSubSq hv hω (b i) = v i := by
  rw [b.equivOfSummableNormSubSq_apply, b.one_add_perturbationCLM_apply_basis]

end Perturbation

end HilbertBasis

namespace InnerProductSpace

section BariKato

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Bari–Kato Riesz basis theorem**: if `b : HilbertBasis ι 𝕜 H`, `∑' i, ‖v i - b i‖ ^ 2 < ∞`,
and `v` is `ω`-independent, then `v` is a Riesz basis of `H`. -/
theorem isRieszBasis_of_summable_norm_sub_sq (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (hω : IsOmegaIndependent 𝕜 v) :
    ∃ A B : ℝ, IsRieszBasis 𝕜 v A B := by
  let T := b.equivOfSummableNormSubSq hv hω
  have hTv : (fun i ↦ T (b i)) = v := funext (b.equivOfSummableNormSubSq_apply_basis hv hω)
  exact ⟨_, _, hTv ▸ b.isRieszBasis_map_continuousLinearEquiv T⟩

/-- Under quadratic closeness `∑' i, ‖v i - b i‖ ^ 2 < ∞` to a `HilbertBasis` `b`, `v` is
`ω`-independent if and only if `v` is a Riesz basis of `H`. -/
theorem isOmegaIndependent_iff_exists_isRieszBasis_of_summable_norm_sub_sq
    (b : HilbertBasis ι 𝕜 H) {v : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) :
    IsOmegaIndependent 𝕜 v ↔ ∃ A B : ℝ, IsRieszBasis 𝕜 v A B :=
  ⟨isRieszBasis_of_summable_norm_sub_sq b hv,
    fun ⟨_, _, hb⟩ ↦ hb.isRieszSequence.isOmegaIndependent⟩

/-- **Paley–Wiener small-norm Riesz basis corollary**: if `b : HilbertBasis ι 𝕜 H` and
`(∑' i, ‖v i - b i‖ ^ 2) < 1`, then `v` is `ω`-independent and forms a Riesz basis of `H`. -/
theorem isRieszBasis_of_tsum_norm_sub_sq_lt_one (b : HilbertBasis ι 𝕜 H) {v : ι → H}
    (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2)) (hlt : (∑' i, ‖v i - b i‖ ^ 2) < 1) :
    IsOmegaIndependent 𝕜 v ∧ ∃ A B : ℝ, IsRieszBasis 𝕜 v A B := by
  have hω : IsOmegaIndependent 𝕜 v := by
    intro c hc
    set x : H := b.repr.symm c
    have hrepr : b.repr x = c := b.repr.apply_symm_apply c
    have hx_sum : HasSum (fun i ↦ (c : ι → 𝕜) i • v i)
        (((1 + b.perturbationCLM hv) : H →L[𝕜] H) x) := by
      simpa only [← hrepr, b.repr_apply_apply] using b.hasSum_one_add_perturbationCLM hv x
    have hKx : b.perturbationCLM hv x = -x := by
      have h0 : x + b.perturbationCLM hv x = 0 := by
        simpa [add_apply] using hx_sum.unique hc
      exact eq_neg_of_add_eq_zero_right h0
    have hnorm_lt : ‖b.perturbationCLM hv‖ < 1 := by
      have hsq : ‖b.perturbationCLM hv‖ ^ 2 < 1 ^ 2 :=
        (b.norm_perturbationCLM_sq_le hv).trans_lt (by simpa using hlt)
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hx0 : x = 0 := by
      by_contra hx_ne
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hle : 1 * ‖x‖ ≤ ‖b.perturbationCLM hv‖ * ‖x‖ := by
        calc 1 * ‖x‖ = ‖-x‖ := by rw [one_mul, norm_neg]
          _ = ‖b.perturbationCLM hv x‖ := by rw [hKx]
          _ ≤ ‖b.perturbationCLM hv‖ * ‖x‖ := (b.perturbationCLM hv).le_opNorm x
      exact hnorm_lt.not_ge (le_of_mul_le_mul_right hle hx_pos)
    rw [← hrepr, hx0, map_zero]
  exact ⟨hω, isRieszBasis_of_summable_norm_sub_sq b hv hω⟩

/-- **Biorthogonal Bari–Kato theorem**: if `v : ι → H` is quadratically close to a `HilbertBasis`
`b` (`∑' i, ‖v i - b i‖ ^ 2 < ∞`) and admits a biorthogonal family `w : ι → H`, then `v` and `w`
form dual `(A, B)`- and `(B⁻¹, A⁻¹)`-Riesz bases of `H` with unconditional dual expansions. -/
theorem isRieszBasis_of_summable_norm_sub_sq_of_biorthogonal (b : HilbertBasis ι 𝕜 H)
    {v w : ι → H} (hv : Summable (fun i ↦ ‖v i - b i‖ ^ 2))
    (hdiag : ∀ i, ⟪w i, v i⟫_𝕜 = 1) (hoff : ∀ i j, i ≠ j → ⟪w i, v j⟫_𝕜 = 0) :
    ∃ A B : ℝ, IsRieszBasis 𝕜 v A B ∧ IsRieszBasis 𝕜 w B⁻¹ A⁻¹ ∧
      ∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x ∧ HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x := by
  have hω : IsOmegaIndependent 𝕜 v :=
    isOmegaIndependent_of_biorthogonal (fun i ↦ by rw [hdiag i]; exact one_ne_zero) hoff
  obtain ⟨A, B, hb_riesz⟩ := isRieszBasis_of_summable_norm_sub_sq b hv hω
  exact ⟨A, B, hb_riesz, hb_riesz.isRieszBasis_of_biorthogonal hdiag hoff,
    hb_riesz.hasSum_of_biorthogonal hdiag hoff⟩

end BariKato

/-! ### Infinite-dimensional `ℓ²(ℕ, ℂ)` non-orthogonal witness and sharpness counterexample -/

section BariWitnesses

/-- Non-orthogonal rank-one shear of the standard basis of `ℓ²(ℕ, ℂ)`:
`bariShearL2 0 = e₀ + (1 / 2) e₁` and `bariShearL2 (n + 1) = e_{n + 1}`. -/
def bariShearL2 : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => lp.single 2 0 1 + lp.single 2 1 (1 / 2 : ℂ)
  | n + 1 => lp.single 2 (n + 1) 1

private lemma summable_norm_bariShearL2_sub_single_sq :
    Summable (fun n : ℕ ↦ ‖bariShearL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    match n with
    | 0 => simp at hn
    | n + 1 => simp [bariShearL2]

/-- Exact quadratic perturbation distance `∑' n, ‖bariShearL2 n - e_n‖ ^ 2 = 1 / 4`. -/
theorem tsum_norm_bariShearL2_sub_single_sq :
    (∑' n : ℕ, ‖bariShearL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2) = 1 / 4 := by
  have hsupp : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) →
      ‖bariShearL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2 = 0 := fun n hn ↦ by
    match n with
    | 0 => simp at hn
    | n + 1 => simp [bariShearL2]
  rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  have h0 : bariShearL2 0 - lp.single 2 0 (1 : ℂ) = lp.single 2 1 (1 / 2 : ℂ) :=
    add_sub_cancel_left _ _
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  rw [h0, lp.norm_single hp]
  norm_num

/-- `bariShearL2` is genuinely non-orthogonal (`⟪bariShearL2 0, bariShearL2 1⟫_ℂ ≠ 0`). -/
theorem inner_bariShearL2_zero_one_ne_zero :
    ⟪bariShearL2 0, bariShearL2 1⟫_ℂ ≠ 0 := by
  have hval : ⟪bariShearL2 0, bariShearL2 1⟫_ℂ = (1 / 2 : ℂ) := by
    simp [bariShearL2, inner_add_left, lp.inner_single_left, lp.single_apply, map_ofNat]
  rw [hval]; norm_num

/-- `bariShearL2` is an `ω`-independent Riesz basis of `ℓ²(ℕ, ℂ)`. -/
theorem exists_isRieszBasis_bariShearL2 :
    IsOmegaIndependent ℂ bariShearL2 ∧ ∃ A B : ℝ, IsRieszBasis ℂ bariShearL2 A B := by
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := HilbertBasis.ofRepr (.refl ℂ _)
  have hb_eq : ∀ n : ℕ, b n = lp.single 2 n (1 : ℂ) := fun n ↦ by
    rw [← b.repr_symm_single]; rfl
  have hv : Summable (fun n : ℕ ↦ ‖bariShearL2 n - b n‖ ^ 2) := by
    simpa only [hb_eq] using summable_norm_bariShearL2_sub_single_sq
  have hlt : (∑' n : ℕ, ‖bariShearL2 n - b n‖ ^ 2) < 1 := by
    simpa only [hb_eq, tsum_norm_bariShearL2_sub_single_sq] using (by norm_num : (1 / 4 : ℝ) < 1)
  exact isRieszBasis_of_tsum_norm_sub_sq_lt_one b hv hlt

/-- Zero-head rank-one perturbation of the standard basis of `ℓ²(ℕ, ℂ)`:
`bariZeroHeadL2 0 = 0` and `bariZeroHeadL2 (n + 1) = e_{n + 1}`. -/
def bariZeroHeadL2 : ℕ → lp (fun _ : ℕ ↦ ℂ) 2
  | 0 => 0
  | n + 1 => lp.single 2 (n + 1) 1

/-- `bariZeroHeadL2` is quadratically close to the standard basis (`Summable`). -/
theorem summable_norm_bariZeroHeadL2_sub_single_sq :
    Summable (fun n : ℕ ↦ ‖bariZeroHeadL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    match n with
    | 0 => simp at hn
    | n + 1 => simp [bariZeroHeadL2]

/-- At the critical Paley–Wiener threshold `1`, `∑' n, ‖bariZeroHeadL2 n - e_n‖ ^ 2 = 1`. -/
theorem tsum_norm_bariZeroHeadL2_sub_single_sq :
    (∑' n : ℕ, ‖bariZeroHeadL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2) = 1 := by
  have hsupp : ∀ n : ℕ, n ∉ ({0} : Finset ℕ) →
      ‖bariZeroHeadL2 n - lp.single 2 n (1 : ℂ)‖ ^ 2 = 0 := fun n hn ↦ by
    match n with
    | 0 => simp at hn
    | n + 1 => simp [bariZeroHeadL2]
  have hp : (0 : ℝ≥0∞) < 2 := by norm_num
  rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  simp [bariZeroHeadL2, lp.norm_single hp]

/-- `bariZeroHeadL2` is not `ω`-independent (`e₀` synthesizes `0`). -/
theorem not_isOmegaIndependent_bariZeroHeadL2 : ¬ IsOmegaIndependent ℂ bariZeroHeadL2 := by
  intro hω
  let c : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hterm : (fun n : ℕ ↦ (c : ℕ → ℂ) n • bariZeroHeadL2 n) = 0 := by
    ext n; cases n <;> simp [c, bariZeroHeadL2, lp.single_apply]
  have hc0 : c = 0 := hω c (hterm ▸ hasSum_zero)
  have h10 : (1 : ℂ) = 0 := by
    simpa [c, lp.single_apply] using congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ (f : ℕ → ℂ) 0) hc0
  exact one_ne_zero h10

/-- `bariZeroHeadL2` is not a Riesz basis of `ℓ²(ℕ, ℂ)` for any bounds `A, B`. -/
theorem not_isRieszBasis_bariZeroHeadL2 (A B : ℝ) :
    ¬ IsRieszBasis ℂ bariZeroHeadL2 A B :=
  fun hb ↦ not_isOmegaIndependent_bariZeroHeadL2 hb.isRieszSequence.isOmegaIndependent

/-- Combined infinite-dimensional witness and sharpness theorem on `ℓ²(ℕ, ℂ)` for the Bari–Kato and
Paley–Wiener Riesz basis theorems:
1. `bariShearL2` satisfies `∑' n, ‖v n - e_n‖ ^ 2 = 1 / 4`, is non-orthogonal, and is a Riesz basis;
2. `bariZeroHeadL2` satisfies `Summable (fun n ↦ ‖v n - e_n‖ ^ 2)` with sum `1`, yet fails
   `IsOmegaIndependent` and fails to be a Riesz basis (sharpness of both `IsOmegaIndependent` in
   Bari–Kato and strict inequality `< 1` in Paley–Wiener). -/
theorem exists_bari_rieszBasis_witness_and_sharpness :
    (∃ v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      (∑' n : ℕ, ‖v n - lp.single 2 n (1 : ℂ)‖ ^ 2) = 1 / 4 ∧
      ⟪v 0, v 1⟫_ℂ ≠ 0 ∧
      ∃ A B : ℝ, IsRieszBasis ℂ v A B) ∧
    (∃ w : ℕ → lp (fun _ : ℕ ↦ ℂ) 2,
      Summable (fun n : ℕ ↦ ‖w n - lp.single 2 n (1 : ℂ)‖ ^ 2) ∧
      (∑' n : ℕ, ‖w n - lp.single 2 n (1 : ℂ)‖ ^ 2) = 1 ∧
      ¬ IsOmegaIndependent ℂ w ∧
      ∀ A B : ℝ, ¬ IsRieszBasis ℂ w A B) :=
  ⟨⟨bariShearL2, tsum_norm_bariShearL2_sub_single_sq, inner_bariShearL2_zero_one_ne_zero,
      exists_isRieszBasis_bariShearL2.2⟩,
    ⟨bariZeroHeadL2, summable_norm_bariZeroHeadL2_sub_single_sq,
      tsum_norm_bariZeroHeadL2_sub_single_sq, not_isOmegaIndependent_bariZeroHeadL2,
      not_isRieszBasis_bariZeroHeadL2⟩⟩

end BariWitnesses

end InnerProductSpace
