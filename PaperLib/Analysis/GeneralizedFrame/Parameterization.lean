module

public import PaperLib.Analysis.GeneralizedFrame.Operators

/-!
# Frame-Operator Uniqueness and Orthonormal-Basis Parameterization of Generalized Frames

Uniqueness characterizations of the generalized frame operator and the complete operator
parameterization of g-Bessel families, g-complete families, g-frames, tight and Parseval g-frames,
g-Riesz sequences, g-Riesz bases, and g-orthonormal bases relative to a reference g-orthonormal
basis over an `RCLike` scalar field `𝕜` with arbitrary index type `ι` and dependent Hilbert-space
fibers `K : ι → Type*`.

## Main declarations

- Frame-operator and mixed-operator uniqueness (`InnerProductSpace`):
  `eq_gFrameCLM_of_forall_hasSum`, `existsUnique_forall_hasSum_adjoint_apply`,
  `existsUnique_gFrameCLM_of_isGFrame`, `existsUnique_gFrameCLM_of_isGFrameWithBounds`,
  `eq_gMixedFrameCLM_of_forall_hasSum`, `existsUnique_forall_hasSum_mixed_adjoint_apply`.
- Core mixed-operator identities relative to a reference g-orthonormal basis (`InnerProductSpace`):
  `gAnalysisCLM_comp_adjoint_gMixedFrameCLM`, `eq_comp_adjoint_gMixedFrameCLM`,
  `gFrameCLM_eq_gMixedFrameCLM_comp_adjoint`, `isGBesselWithBound_of_forall_eq_comp_adjoint`,
  `isGBessel_of_forall_eq_comp_adjoint`, `hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint`,
  `tsum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint`,
  `gAnalysisCLM_eq_comp_adjoint_of_eq_comp_adjoint`,
  `gSynthesisCLM_eq_comp_gSynthesisCLM_of_eq_comp_adjoint`,
  `gFrameCLM_eq_comp_adjoint_of_eq_comp_adjoint`, `eq_gMixedFrameCLM_of_forall_eq_comp_adjoint`.
- g-Bessel, g-complete, and g-frame parameterizations (`InnerProductSpace`):
  `isGBessel_iff_exists_eq_comp_adjoint`, `isGBessel_iff_existsUnique_eq_comp_adjoint`,
  `isGComplete_iff_dense_range_of_eq_comp_adjoint`, `isGComplete_iff_dense_range_gMixedFrameCLM`,
  `isGFrame_iff_surjective_of_eq_comp_adjoint`, `isGFrame_iff_surjective_gMixedFrameCLM`,
  `isGFrame_iff_existsUnique_surjective_eq_comp_adjoint`,
  `isTightGFrameWithBound_iff_comp_adjoint_eq_smul_of_eq_comp_adjoint`,
  `isParsevalGFrame_iff_comp_adjoint_eq_one_of_eq_comp_adjoint`.
- g-Riesz sequence, g-Riesz basis, g-orthonormal basis, and canonical-dual parameterizations
  (`InnerProductSpace`): `isGRieszSequence_iff_exists_pos_mul_norm_le_of_eq_comp_adjoint`,
  `isGRieszBasis_iff_isUnit_of_eq_comp_adjoint`, `isGRieszBasis_iff_isUnit_gMixedFrameCLM`,
  `isGRieszBasis_iff_existsUnique_isUnit_eq_comp_adjoint`,
  `isGOrthonormalBasis_gMixedFrameCLM_mul_adjoint_eq_one`,
  `isGOrthonormalBasis_adjoint_mul_gMixedFrameCLM_eq_one`, `gMixedFrameCLM_mem_unitary`,
  `isGOrthonormalBasis_iff_mem_unitary_of_eq_comp_adjoint`,
  `isGOrthonormalBasis_iff_gMixedFrameCLM_mem_unitary`,
  `isGOrthonormalBasis_iff_existsUnique_unitary_eq_comp_adjoint`,
  `gMixedFrameCLM_canonicalDualGFrame`, `canonicalDualGFrame_eq_comp_inv_of_eq_comp_adjoint`.
-/

public section

open ContinuousLinearMap
open scoped InnerProductSpace NNReal lp

namespace InnerProductSpace

/-! ### Uniqueness of the generalized frame and mixed frame operators -/

section FrameOperatorUniqueness

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B : ℝ}

/-- Any bounded operator `S : H →L[𝕜] H` represented pointwise by the unconditional series
`∑ i, (Λ i).adjoint (Λ i f)` of a g-Bessel family `Λ` coincides with `gFrameCLM Λ`. -/
theorem eq_gFrameCLM_of_forall_hasSum {S : H →L[𝕜] H} (hΛ : IsGBessel Λ)
    (hS : ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f)) :
    S = gFrameCLM Λ := by
  ext f
  exact (hS f).unique (hasSum_gFrameCLM hΛ f)

/-- For any g-Bessel family `Λ`, there exists a unique bounded operator `S : H →L[𝕜] H`
satisfying `HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f)` for every `f : H`. -/
theorem existsUnique_forall_hasSum_adjoint_apply (hΛ : IsGBessel Λ) :
    ∃! S : H →L[𝕜] H, ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f) :=
  ⟨gFrameCLM Λ, hasSum_gFrameCLM hΛ, fun _ hS ↦ eq_gFrameCLM_of_forall_hasSum hΛ hS⟩

/-- For any g-frame `Λ`, there exists a unique positive invertible bounded operator
`S : H →L[𝕜] H` satisfying `HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f)` for every `f : H`. -/
theorem existsUnique_gFrameCLM_of_isGFrame (hΛ : IsGFrame Λ) :
    ∃! S : H →L[𝕜] H, S.IsPositive ∧ IsUnit S ∧
      ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f) :=
  ⟨gFrameCLM Λ,
    ⟨isPositive_gFrameCLM Λ, isGFrame_iff_isUnit_gFrameCLM.mp hΛ,
      hasSum_gFrameCLM hΛ.isGBessel⟩,
    fun _ ⟨_, _, hS⟩ ↦ eq_gFrameCLM_of_forall_hasSum hΛ.isGBessel hS⟩

/-- For any `(A, B)`-g-frame `Λ`, there exists a unique positive invertible bounded operator
`S : H →L[𝕜] H` satisfying `(A : 𝕜) • id ≤ S ≤ (B : 𝕜) • id` and
`HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f)` for every `f : H`. -/
theorem existsUnique_gFrameCLM_of_isGFrameWithBounds (hΛ : IsGFrameWithBounds Λ A B) :
    ∃! S : H →L[𝕜] H, S.IsPositive ∧ IsUnit S ∧
      (A : 𝕜) • ContinuousLinearMap.id 𝕜 H ≤ S ∧ S ≤ (B : 𝕜) • ContinuousLinearMap.id 𝕜 H ∧
      ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Λ i f)) (S f) :=
  ⟨gFrameCLM Λ,
    ⟨isPositive_gFrameCLM Λ, isGFrame_iff_isUnit_gFrameCLM.mp hΛ.isGFrame,
      hΛ.smul_id_le_gFrameCLM, hΛ.gFrameCLM_le_smul_id, hasSum_gFrameCLM hΛ.isGBessel⟩,
    fun _ ⟨_, _, _, _, hS⟩ ↦ eq_gFrameCLM_of_forall_hasSum hΛ.isGBessel hS⟩

/-- Any bounded operator `T : H →L[𝕜] H` represented pointwise by the unconditional series
`∑ i, (Λ i).adjoint (Θ i f)` of g-Bessel families `Λ` and `Θ` coincides with
`gMixedFrameCLM Λ Θ`. -/
theorem eq_gMixedFrameCLM_of_forall_hasSum {T : H →L[𝕜] H} (hΛ : IsGBessel Λ) (hΘ : IsGBessel Θ)
    (hT : ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Θ i f)) (T f)) :
    T = gMixedFrameCLM Λ Θ := by
  ext f
  exact (hT f).unique (hasSum_gMixedFrameCLM hΛ hΘ f)

/-- For any two g-Bessel families `Λ` and `Θ`, there exists a unique bounded operator
`T : H →L[𝕜] H` satisfying `HasSum (fun i ↦ (Λ i).adjoint (Θ i f)) (T f)` for every `f : H`. -/
theorem existsUnique_forall_hasSum_mixed_adjoint_apply (hΛ : IsGBessel Λ) (hΘ : IsGBessel Θ) :
    ∃! T : H →L[𝕜] H, ∀ f : H, HasSum (fun i ↦ (Λ i).adjoint (Θ i f)) (T f) :=
  ⟨gMixedFrameCLM Λ Θ, hasSum_gMixedFrameCLM hΛ hΘ,
    fun _ hT ↦ eq_gMixedFrameCLM_of_forall_hasSum hΛ hΘ hT⟩

end FrameOperatorUniqueness

/-! ### Core mixed-operator identities relative to a reference g-orthonormal basis -/

section CoreMixedIdentities

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {V : H →L[𝕜] H}

/-- Relative to a reference g-orthonormal basis `Θ`, composing `gAnalysisCLM Θ` with the adjoint of
`gMixedFrameCLM Λ Θ` recovers `gAnalysisCLM Λ`. -/
theorem gAnalysisCLM_comp_adjoint_gMixedFrameCLM (hΘ : IsGOrthonormalBasis Θ) :
    (gAnalysisCLM Θ).comp (gMixedFrameCLM Λ Θ).adjoint = gAnalysisCLM Λ := by
  rw [adjoint_gMixedFrameCLM, gMixedFrameCLM_def, ← ContinuousLinearMap.comp_assoc,
    hΘ.gAnalysisCLM_comp_gSynthesisCLM, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Every g-Bessel family `Λ` factors fiberwise through a reference g-orthonormal basis `Θ` as
`Λ i = (Θ i).comp (gMixedFrameCLM Λ Θ).adjoint`. -/
theorem eq_comp_adjoint_gMixedFrameCLM (hΘ : IsGOrthonormalBasis Θ) (hΛ : IsGBessel Λ) (i : ι) :
    Λ i = (Θ i).comp (gMixedFrameCLM Λ Θ).adjoint := by
  ext f
  have h := congr_arg (fun c : lp K 2 ↦ (c : ∀ j, K j) i)
    (DFunLike.congr_fun (gAnalysisCLM_comp_adjoint_gMixedFrameCLM (Λ := Λ) hΘ) f)
  simpa [gAnalysisCLM_apply hΘ.isGFrame.isGBessel, gAnalysisCLM_apply hΛ] using h.symm

/-- Relative to a reference g-orthonormal basis `Θ`, the g-frame operator factors as
`gFrameCLM Λ = (gMixedFrameCLM Λ Θ).comp (gMixedFrameCLM Λ Θ).adjoint`. -/
theorem gFrameCLM_eq_gMixedFrameCLM_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    gFrameCLM Λ = (gMixedFrameCLM Λ Θ).comp (gMixedFrameCLM Λ Θ).adjoint := by
  rw [gFrameCLM_def, ← gAnalysisCLM_comp_adjoint_gMixedFrameCLM (Λ := Λ) hΘ,
    ← ContinuousLinearMap.comp_assoc, ← gMixedFrameCLM_def]

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖V.adjoint f‖ ^ 2)` for every `f : H`. -/
theorem hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) (f : H) :
    HasSum (fun i ↦ ‖Λ i f‖ ^ 2) (‖V.adjoint f‖ ^ 2) := by
  simpa only [hV, ContinuousLinearMap.comp_apply] using
    (isGOrthonormalBasis_iff.mp hΘ).2.2 (V.adjoint f)

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `(∑' i, ‖Λ i f‖ ^ 2) = ‖V.adjoint f‖ ^ 2` for every `f : H`. -/
theorem tsum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) (f : H) :
    (∑' i, ‖Λ i f‖ ^ 2) = ‖V.adjoint f‖ ^ 2 :=
  (hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f).tsum_eq

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `Λ` is a `‖V‖ ^ 2`-g-Bessel family. -/
theorem isGBesselWithBound_of_forall_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGBesselWithBound Λ (‖V‖ ^ 2) := by
  rw [isGBesselWithBound_iff]
  refine ⟨sq_nonneg ‖V‖, fun f ↦ ?_⟩
  have hsum := hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hnorm : ‖V.adjoint f‖ ≤ ‖V‖ * ‖f‖ := by
    calc ‖V.adjoint f‖ ≤ ‖V.adjoint‖ * ‖f‖ := V.adjoint.le_opNorm f
      _ = ‖V‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
  calc ‖V.adjoint f‖ ^ 2 ≤ (‖V‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = ‖V‖ ^ 2 * ‖f‖ ^ 2 := mul_pow ‖V‖ ‖f‖ 2

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `Λ` is a g-Bessel family. -/
theorem isGBessel_of_forall_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) : IsGBessel Λ :=
  (isGBesselWithBound_of_forall_eq_comp_adjoint hΘ hV).isGBessel

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `gAnalysisCLM Λ = (gAnalysisCLM Θ).comp V.adjoint`. -/
theorem gAnalysisCLM_eq_comp_adjoint_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    gAnalysisCLM Λ = (gAnalysisCLM Θ).comp V.adjoint := by
  have hΛ : IsGBessel Λ := isGBessel_of_forall_eq_comp_adjoint hΘ hV
  ext f i
  rw [gAnalysisCLM_apply hΛ, ContinuousLinearMap.comp_apply,
    gAnalysisCLM_apply hΘ.isGFrame.isGBessel, hV i, ContinuousLinearMap.comp_apply]

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `gSynthesisCLM Λ = V.comp (gSynthesisCLM Θ)`. -/
theorem gSynthesisCLM_eq_comp_gSynthesisCLM_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    gSynthesisCLM Λ = V.comp (gSynthesisCLM Θ) := by
  rw [gSynthesisCLM_def, gAnalysisCLM_eq_comp_adjoint_of_eq_comp_adjoint hΘ hV,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, ← gSynthesisCLM_def]

/-- If `Λ i = (Θ i).comp V.adjoint` for a reference g-orthonormal basis `Θ` and `V : H →L[𝕜] H`,
then `gFrameCLM Λ = V.comp V.adjoint`. -/
theorem gFrameCLM_eq_comp_adjoint_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    gFrameCLM Λ = V.comp V.adjoint := by
  rw [gFrameCLM_def, gSynthesisCLM_eq_comp_gSynthesisCLM_of_eq_comp_adjoint hΘ hV,
    gAnalysisCLM_eq_comp_adjoint_of_eq_comp_adjoint hΘ hV, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (gSynthesisCLM Θ), hΘ.gSynthesisCLM_comp_gAnalysisCLM,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Uniqueness of the parameterizing operator: if `Θ` is a g-orthonormal basis and
`Λ i = (Θ i).comp V.adjoint` for all `i`, then `V = gMixedFrameCLM Λ Θ`. -/
theorem eq_gMixedFrameCLM_of_forall_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    V = gMixedFrameCLM Λ Θ := by
  rw [gMixedFrameCLM_def, gSynthesisCLM_eq_comp_gSynthesisCLM_of_eq_comp_adjoint hΘ hV,
    ContinuousLinearMap.comp_assoc, hΘ.gSynthesisCLM_comp_gAnalysisCLM,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

end CoreMixedIdentities

/-! ### Parameterization of g-Bessel, g-complete, and g-frame families -/

section BesselCompleteFrameParameterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {V : H →L[𝕜] H} {A : ℝ}

/-- Banach open mapping / adjoint bounded-below equivalence on a Hilbert space `H`: a bounded
operator `V : H →L[𝕜] H` is surjective if and only if its adjoint `V.adjoint` is bounded below. -/
private lemma surjective_iff_exists_pos_mul_norm_le_norm_adjoint (V : H →L[𝕜] H) :
    Function.Surjective V ↔ ∃ c > 0, ∀ f : H, c * ‖f‖ ≤ ‖V.adjoint f‖ := by
  refine ⟨fun hsurj ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · obtain ⟨C, hC, hpre⟩ := ContinuousLinearMap.exists_preimage_norm_le V hsurj
    refine ⟨C⁻¹, inv_pos.mpr hC, fun f ↦ ?_⟩
    by_cases hf : f = 0
    · simp [hf]
    obtain ⟨x, hVx, hxnorm⟩ := hpre f
    have h1 : ‖f‖ * ‖f‖ ≤ ‖f‖ * (C * ‖V.adjoint f‖) := by
      calc ‖f‖ * ‖f‖ = ‖f‖ ^ 2 := (sq ‖f‖).symm
        _ = RCLike.re ⟪f, f⟫_𝕜 := (inner_self_eq_norm_sq f).symm
        _ = RCLike.re ⟪V x, f⟫_𝕜 := by rw [hVx]
        _ = RCLike.re ⟪x, V.adjoint f⟫_𝕜 := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖x‖ * ‖V.adjoint f‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm x _)
        _ ≤ (C * ‖f‖) * ‖V.adjoint f‖ :=
          mul_le_mul_of_nonneg_right hxnorm (norm_nonneg _)
        _ = ‖f‖ * (C * ‖V.adjoint f‖) := by ring
    exact (inv_mul_le_iff₀ hC).mpr (le_of_mul_le_mul_left h1 (norm_pos_iff.mpr hf))
  · have hunit : IsUnit (V.comp V.adjoint) := by
      refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (V.comp V.adjoint)
        (c := ⟨c ^ 2, sq_nonneg c⟩) (by exact_mod_cast sq_pos_of_pos hc) fun f ↦ ?_
      calc ‖f‖ ^ 2 * (⟨c ^ 2, sq_nonneg c⟩ : ℝ≥0) = (c * ‖f‖) ^ 2 := by
            change ‖f‖ ^ 2 * c ^ 2 = (c * ‖f‖) ^ 2; ring
        _ ≤ ‖V.adjoint f‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg f)) (hbound f) 2
        _ = RCLike.re ⟪V.adjoint f, V.adjoint f⟫_𝕜 := (inner_self_eq_norm_sq _).symm
        _ = RCLike.re ⟪(V.comp V.adjoint) f, f⟫_𝕜 := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖⟪(V.comp V.adjoint) f, f⟫_𝕜‖ := RCLike.re_le_norm _
    have hsurjS : Function.Surjective (V.comp V.adjoint) :=
      (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2
    intro y
    obtain ⟨x, hx⟩ := hsurjS y
    exact ⟨V.adjoint x, hx⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is g-Bessel if and only if
there exists `V : H →L[𝕜] H` with `Λ i = (Θ i).comp V.adjoint` for all `i`. -/
theorem isGBessel_iff_exists_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    IsGBessel Λ ↔ ∃ V : H →L[𝕜] H, ∀ i : ι, Λ i = (Θ i).comp V.adjoint :=
  ⟨fun hΛ ↦ ⟨gMixedFrameCLM Λ Θ, eq_comp_adjoint_gMixedFrameCLM hΘ hΛ⟩,
    fun ⟨_, hV⟩ ↦ isGBessel_of_forall_eq_comp_adjoint hΘ hV⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is g-Bessel if and only if
there exists a unique `V : H →L[𝕜] H` with `Λ i = (Θ i).comp V.adjoint` for all `i`. -/
theorem isGBessel_iff_existsUnique_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    IsGBessel Λ ↔ ∃! V : H →L[𝕜] H, ∀ i : ι, Λ i = (Θ i).comp V.adjoint :=
  ⟨fun hΛ ↦ ⟨gMixedFrameCLM Λ Θ, eq_comp_adjoint_gMixedFrameCLM hΘ hΛ,
      fun _ hV ↦ eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV⟩,
    fun ⟨_, hV, _⟩ ↦ isGBessel_of_forall_eq_comp_adjoint hΘ hV⟩

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is
g-complete if and only if `V` has dense range. -/
theorem isGComplete_iff_dense_range_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGComplete Λ ↔ Dense (Set.range V) := by
  have hker : IsGComplete Λ ↔ LinearMap.ker V.adjoint.toLinearMap = ⊥ := by
    rw [isGComplete_iff, Submodule.eq_bot_iff]
    refine ⟨fun h f hf ↦ h f fun i ↦ ?_, fun h f hf ↦ h f ?_⟩
    · have h0 : V.adjoint f = 0 := hf
      rw [hV i, ContinuousLinearMap.comp_apply, h0, map_zero]
    · rw [LinearMap.mem_ker]
      exact (isGComplete_iff.mp hΘ.isGComplete) (V.adjoint f) fun i ↦ by simpa [hV i] using hf i
  have hrange : Set.range V = (LinearMap.range V.toLinearMap : Set H) := by ext f; simp
  rw [hker, hrange, Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.orthogonal_eq_top_iff,
    ContinuousLinearMap.orthogonal_range]

/-- Relative to a reference g-orthonormal basis `Θ`, a g-Bessel family `Λ` is g-complete if and
only if `gMixedFrameCLM Λ Θ` has dense range. -/
theorem isGComplete_iff_dense_range_gMixedFrameCLM (hΘ : IsGOrthonormalBasis Θ)
    (hΛ : IsGBessel Λ) :
    IsGComplete Λ ↔ Dense (Set.range (gMixedFrameCLM Λ Θ)) :=
  isGComplete_iff_dense_range_of_eq_comp_adjoint hΘ (eq_comp_adjoint_gMixedFrameCLM hΘ hΛ)

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is a
g-frame if and only if `V` is surjective. -/
theorem isGFrame_iff_surjective_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGFrame Λ ↔ Function.Surjective V := by
  rw [surjective_iff_exists_pos_mul_norm_le_norm_adjoint]
  refine ⟨fun hΛ ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := isGFrame_iff.mp hΛ
    refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hAB.lower_pos, fun f ↦ ?_⟩
    have hsq : (Real.sqrt A * ‖f‖) ^ 2 ≤ ‖V.adjoint f‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hAB.lower_pos.le,
        ← tsum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f]
      exact hAB.lower_le f
    nlinarith [norm_nonneg (V.adjoint f), mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg f)]
  · let A : ℝ := c ^ 2
    let B : ℝ := max (‖V‖ ^ 2) A
    have hA_pos : 0 < A := sq_pos_of_pos hc
    have hAB : A ≤ B := le_max_right _ _
    have hBess : IsGBesselWithBound Λ (‖V‖ ^ 2) :=
      isGBesselWithBound_of_forall_eq_comp_adjoint hΘ hV
    refine isGFrame_iff.mpr ⟨A, B, isGFrameWithBounds_iff.mpr ⟨hA_pos, hAB, fun f ↦ ?_⟩⟩
    refine ⟨hBess.summable f, ?_, (hBess.tsum_le f).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖f‖))⟩
    rw [tsum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f]
    calc A * ‖f‖ ^ 2 = (c * ‖f‖) ^ 2 := (mul_pow c ‖f‖ 2).symm
      _ ≤ ‖V.adjoint f‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg f)) (hbound f) 2

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-frame if and only if
`Λ` is g-Bessel and `gMixedFrameCLM Λ Θ` is surjective. -/
theorem isGFrame_iff_surjective_gMixedFrameCLM (hΘ : IsGOrthonormalBasis Θ) :
    IsGFrame Λ ↔ IsGBessel Λ ∧ Function.Surjective (gMixedFrameCLM Λ Θ) :=
  ⟨fun hΛ ↦ ⟨hΛ.isGBessel,
      (isGFrame_iff_surjective_of_eq_comp_adjoint hΘ
        (eq_comp_adjoint_gMixedFrameCLM hΘ hΛ.isGBessel)).mp hΛ⟩,
    fun ⟨hB, hsurj⟩ ↦
      (isGFrame_iff_surjective_of_eq_comp_adjoint hΘ
        (eq_comp_adjoint_gMixedFrameCLM hΘ hB)).mpr hsurj⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-frame if and only if
there exists a unique surjective `V : H →L[𝕜] H` with `Λ i = (Θ i).comp V.adjoint` for all `i`. -/
theorem isGFrame_iff_existsUnique_surjective_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    IsGFrame Λ ↔
      ∃! V : H →L[𝕜] H, Function.Surjective V ∧ ∀ i : ι, Λ i = (Θ i).comp V.adjoint :=
  ⟨fun hΛ ↦ ⟨gMixedFrameCLM Λ Θ,
      ⟨((isGFrame_iff_surjective_gMixedFrameCLM hΘ).mp hΛ).2,
        eq_comp_adjoint_gMixedFrameCLM hΘ hΛ.isGBessel⟩,
      fun _ ⟨_, hV⟩ ↦ eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV⟩,
    fun ⟨_, ⟨hsurj, hV⟩, _⟩ ↦ (isGFrame_iff_surjective_of_eq_comp_adjoint hΘ hV).mpr hsurj⟩

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is an
`A`-tight g-frame if and only if `0 < A` and `V * V.adjoint = (A : 𝕜) • 1`. -/
theorem isTightGFrameWithBound_iff_comp_adjoint_eq_smul_of_eq_comp_adjoint
    (hΘ : IsGOrthonormalBasis Θ) (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsTightGFrameWithBound Λ A ↔ 0 < A ∧ V * V.adjoint = (A : 𝕜) • (1 : H →L[𝕜] H) := by
  refine ⟨fun hΛ ↦ ⟨(isTightGFrameWithBound_iff.mp hΛ).lower_pos, ?_⟩, fun ⟨hA, hmul⟩ ↦ ?_⟩
  · have hframe : V * V.adjoint = gFrameCLM Λ :=
      (gFrameCLM_eq_comp_adjoint_of_eq_comp_adjoint hΘ hV).symm
    rw [hframe]
    have hselfA : IsSelfAdjoint ((A : 𝕜) • (1 : H →L[𝕜] H)) := by
      rw [IsSelfAdjoint, star_smul, star_one, RCLike.star_def, RCLike.conj_ofReal]
    have hsym : ((gFrameCLM Λ - (A : 𝕜) • (1 : H →L[𝕜] H) : H →L[𝕜] H) : H →ₗ[𝕜] H).IsSymmetric :=
      ((isSelfAdjoint_gFrameCLM Λ).sub hselfA).isSymmetric
    have hzero : (gFrameCLM Λ - (A : 𝕜) • (1 : H →L[𝕜] H) : H →L[𝕜] H) = 0 := by
      rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
        ← hsym.inner_map_self_eq_zero]
      intro f
      change ⟪(gFrameCLM Λ - (A : 𝕜) • (1 : H →L[𝕜] H)) f, f⟫_𝕜 = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_gFrameCLM_left,
        inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        norm_gAnalysisCLM_apply_sq hΛ.isGFrame.isGBessel, hΛ.tsum_eq f, sub_self]
    exact sub_eq_zero.mp hzero
  · rw [isTightGFrameWithBound_iff, isGFrameWithBounds_iff]
    refine ⟨hA, le_rfl, fun f ↦ ?_⟩
    have hsum := hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f
    have hnorm : ‖V.adjoint f‖ ^ 2 = A * ‖f‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ContinuousLinearMap.adjoint_inner_right]
      have hmul' : V (V.adjoint f) = (A : 𝕜) • f := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul f
      rw [hmul', inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
    exact ⟨hsum.summable, by rw [hsum.tsum_eq, hnorm], by rw [hsum.tsum_eq, hnorm]⟩

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is a
Parseval g-frame if and only if `V * V.adjoint = 1` (i.e., `V` is a co-isometry). -/
theorem isParsevalGFrame_iff_comp_adjoint_eq_one_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsParsevalGFrame Λ ↔ V * V.adjoint = 1 := by
  simpa [isParsevalGFrame_iff, isTightGFrameWithBound_iff, zero_lt_one] using
    isTightGFrameWithBound_iff_comp_adjoint_eq_smul_of_eq_comp_adjoint (A := 1) hΘ hV

end BesselCompleteFrameParameterization

/-! ### Parameterization of g-Riesz sequences, g-Riesz bases, and g-orthonormal bases -/

section RieszAndOrthonormalParameterization

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable [CompleteSpace H] [∀ i, CompleteSpace (K i)]
variable {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {V : H →L[𝕜] H}

private lemma sum_adjoint_eq_apply_sum_adjoint (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint)
    (s : Finset ι) (g : ∀ i, K i) :
    ∑ i ∈ s, (Λ i).adjoint (g i) = V (∑ i ∈ s, (Θ i).adjoint (g i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hV i, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply]

private lemma norm_sum_adjoint_sq_of_isGOrthonormalBasis (hΘ : IsGOrthonormalBasis Θ)
    (s : Finset ι) (g : ∀ i, K i) :
    ‖∑ i ∈ s, (Θ i).adjoint (g i)‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  have h1 := hΘ.isGRieszSequenceWithBounds.lower_le s g
  have h2 := hΘ.isGRieszSequenceWithBounds.le_upper s g
  rw [one_mul] at h1 h2
  exact le_antisymm h2 h1

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is a
g-Riesz sequence if and only if `V` is bounded below. -/
theorem isGRieszSequence_iff_exists_pos_mul_norm_le_of_eq_comp_adjoint
    (hΘ : IsGOrthonormalBasis Θ) (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGRieszSequence Λ ↔ ∃ c > 0, ∀ f : H, c * ‖f‖ ≤ ‖V f‖ := by
  refine ⟨fun hΛ ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · obtain ⟨A, B, hAB⟩ := isGRieszSequence_iff.mp hΛ
    refine ⟨Real.sqrt A, Real.sqrt_pos.mpr hAB.lower_pos, fun f ↦ ?_⟩
    have hsyn : gSynthesisCLM Λ (gAnalysisCLM Θ f) = V f := by
      rw [gSynthesisCLM_eq_comp_gSynthesisCLM_of_eq_comp_adjoint hΘ hV,
        ContinuousLinearMap.comp_apply, ← gFrameCLM_apply, hΘ.gFrameCLM_eq_id, one_apply_eq_self]
    have hsq : (Real.sqrt A * ‖f‖) ^ 2 ≤ ‖V f‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hAB.lower_pos.le, ← hΘ.norm_gAnalysisCLM_apply f, ← hsyn]
      exact hAB.le_norm_gSynthesisCLM_sq (gAnalysisCLM Θ f)
    nlinarith [norm_nonneg (V f), mul_nonneg (Real.sqrt_nonneg A) (norm_nonneg f)]
  · let A : ℝ := c ^ 2
    let B : ℝ := max (‖V‖ ^ 2) A
    refine isGRieszSequence_iff.mpr ⟨A, B, isGRieszSequenceWithBounds_iff.mpr
      ⟨sq_pos_of_pos hc, le_max_right _ _, fun s g ↦ ?_⟩⟩
    rw [sum_adjoint_eq_apply_sum_adjoint hV s g,
      ← norm_sum_adjoint_sq_of_isGOrthonormalBasis hΘ s g]
    set w : H := ∑ i ∈ s, (Θ i).adjoint (g i)
    refine ⟨?_, ?_⟩
    · calc A * ‖w‖ ^ 2 = (c * ‖w‖) ^ 2 := (mul_pow c ‖w‖ 2).symm
        _ ≤ ‖V w‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg w)) (hbound w) 2
    · calc ‖V w‖ ^ 2 ≤ (‖V‖ * ‖w‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm w) 2
        _ = ‖V‖ ^ 2 * ‖w‖ ^ 2 := mul_pow ‖V‖ ‖w‖ 2
        _ ≤ B * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is a
g-Riesz basis if and only if `V` is a unit in `H →L[𝕜] H`. -/
theorem isGRieszBasis_iff_isUnit_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGRieszBasis Λ ↔ IsUnit V := by
  refine ⟨fun hΛ ↦ ?_, fun hu ↦ ?_⟩
  · rw [eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV, ContinuousLinearMap.isUnit_iff_bijective,
      gMixedFrameCLM_def]
    exact hΛ.bijective_gSynthesisCLM.comp hΘ.isGRieszBasis.bijective_gAnalysisCLM
  · obtain ⟨u, rfl⟩ := hu
    let Vinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
    have hmul : (u : H →L[𝕜] H).comp Vinv = 1 := u.mul_inv
    have hinv_mul : Vinv.comp (u : H →L[𝕜] H) = 1 := u.inv_mul
    have hcomp : IsGComplete Λ := by
      rw [isGComplete_iff]
      intro f hf
      have hadj0 : (u : H →L[𝕜] H).adjoint f = 0 :=
        (isGComplete_iff.mp hΘ.isGComplete) _ fun i ↦ by simpa [hV i] using hf i
      have hadj_inv : Vinv.adjoint.comp (u : H →L[𝕜] H).adjoint = 1 := by
        simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.one_def,
          ContinuousLinearMap.adjoint_id] using congr_arg ContinuousLinearMap.adjoint hmul
      calc f = (Vinv.adjoint.comp (u : H →L[𝕜] H).adjoint) f := by rw [hadj_inv, one_apply_eq_self]
        _ = Vinv.adjoint ((u : H →L[𝕜] H).adjoint f) := rfl
        _ = 0 := by rw [hadj0, map_zero]
    have hriesz : IsGRieszSequence Λ := by
      rw [isGRieszSequence_iff_exists_pos_mul_norm_le_of_eq_comp_adjoint hΘ hV]
      let c₁ : ℝ := max ‖Vinv‖ 1
      have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨c₁⁻¹, inv_pos.mpr hc₁_pos, fun f ↦ ?_⟩
      refine (inv_mul_le_iff₀ hc₁_pos).mpr ?_
      calc ‖f‖ = ‖(Vinv.comp (u : H →L[𝕜] H)) f‖ := by rw [hinv_mul, one_apply_eq_self]
        _ = ‖Vinv ((u : H →L[𝕜] H) f)‖ := rfl
        _ ≤ ‖Vinv‖ * ‖(u : H →L[𝕜] H) f‖ := Vinv.le_opNorm _
        _ ≤ c₁ * ‖(u : H →L[𝕜] H) f‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact isGRieszBasis_iff.mpr ⟨hcomp, hriesz⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-Riesz basis if and only
if `Λ` is g-Bessel and `gMixedFrameCLM Λ Θ` is a unit in `H →L[𝕜] H`. -/
theorem isGRieszBasis_iff_isUnit_gMixedFrameCLM (hΘ : IsGOrthonormalBasis Θ) :
    IsGRieszBasis Λ ↔ IsGBessel Λ ∧ IsUnit (gMixedFrameCLM Λ Θ) :=
  ⟨fun hΛ ↦ ⟨hΛ.isGRieszSequence.isGBessel,
      (isGRieszBasis_iff_isUnit_of_eq_comp_adjoint hΘ
        (eq_comp_adjoint_gMixedFrameCLM hΘ hΛ.isGRieszSequence.isGBessel)).mp hΛ⟩,
    fun ⟨hB, hu⟩ ↦
      (isGRieszBasis_iff_isUnit_of_eq_comp_adjoint hΘ
        (eq_comp_adjoint_gMixedFrameCLM hΘ hB)).mpr hu⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-Riesz basis if and only
if there exists a unique unit `V : H →L[𝕜] H` with `Λ i = (Θ i).comp V.adjoint` for all `i`. -/
theorem isGRieszBasis_iff_existsUnique_isUnit_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    IsGRieszBasis Λ ↔ ∃! V : H →L[𝕜] H, IsUnit V ∧ ∀ i : ι, Λ i = (Θ i).comp V.adjoint :=
  ⟨fun hΛ ↦ ⟨gMixedFrameCLM Λ Θ,
      ⟨((isGRieszBasis_iff_isUnit_gMixedFrameCLM hΘ).mp hΛ).2,
        eq_comp_adjoint_gMixedFrameCLM hΘ hΛ.isGRieszSequence.isGBessel⟩,
      fun _ ⟨_, hV⟩ ↦ eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV⟩,
    fun ⟨_, ⟨hu, hV⟩, _⟩ ↦ (isGRieszBasis_iff_isUnit_of_eq_comp_adjoint hΘ hV).mpr hu⟩

/-- For any two g-orthonormal bases `Λ` and `Θ`, their mixed g-frame operator satisfies
`gMixedFrameCLM Λ Θ * (gMixedFrameCLM Λ Θ).adjoint = 1`. -/
theorem isGOrthonormalBasis_gMixedFrameCLM_mul_adjoint_eq_one
    (hΛ : IsGOrthonormalBasis Λ) (hΘ : IsGOrthonormalBasis Θ) :
    gMixedFrameCLM Λ Θ * (gMixedFrameCLM Λ Θ).adjoint = 1 := by
  rw [ContinuousLinearMap.mul_def, ← gFrameCLM_eq_gMixedFrameCLM_comp_adjoint hΘ,
    hΛ.gFrameCLM_eq_id]

/-- For any two g-orthonormal bases `Λ` and `Θ`, their mixed g-frame operator satisfies
`(gMixedFrameCLM Λ Θ).adjoint * gMixedFrameCLM Λ Θ = 1`. -/
theorem isGOrthonormalBasis_adjoint_mul_gMixedFrameCLM_eq_one
    (hΛ : IsGOrthonormalBasis Λ) (hΘ : IsGOrthonormalBasis Θ) :
    (gMixedFrameCLM Λ Θ).adjoint * gMixedFrameCLM Λ Θ = 1 := by
  simpa only [adjoint_gMixedFrameCLM] using
    isGOrthonormalBasis_gMixedFrameCLM_mul_adjoint_eq_one hΘ hΛ

/-- For any two g-orthonormal bases `Λ` and `Θ`, `gMixedFrameCLM Λ Θ` is unitary. -/
theorem gMixedFrameCLM_mem_unitary (hΛ : IsGOrthonormalBasis Λ) (hΘ : IsGOrthonormalBasis Θ) :
    gMixedFrameCLM Λ Θ ∈ unitary (H →L[𝕜] H) :=
  Unitary.mem_iff.mpr
    ⟨by simpa only [ContinuousLinearMap.star_eq_adjoint] using
          isGOrthonormalBasis_adjoint_mul_gMixedFrameCLM_eq_one hΛ hΘ,
      by simpa only [ContinuousLinearMap.star_eq_adjoint] using
          isGOrthonormalBasis_gMixedFrameCLM_mul_adjoint_eq_one hΛ hΘ⟩

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp V.adjoint` for all `i`, then `Λ` is a
g-orthonormal basis if and only if `V` is unitary. -/
theorem isGOrthonormalBasis_iff_mem_unitary_of_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp V.adjoint) :
    IsGOrthonormalBasis Λ ↔ V ∈ unitary (H →L[𝕜] H) := by
  refine ⟨fun hΛ ↦ ?_, fun hU ↦ ?_⟩
  · rw [eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV]
    exact gMixedFrameCLM_mem_unitary hΛ hΘ
  · obtain ⟨hleft, hright⟩ := Unitary.mem_iff.mp hU
    rw [ContinuousLinearMap.star_eq_adjoint] at hleft hright
    have hinner (x y : H) : ⟪V x, V y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hx : V.adjoint (V x) = x := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hleft x
      rw [hx]
    have hadj (i : ι) (x : K i) : (Λ i).adjoint x = V ((Θ i).adjoint x) := by
      rw [hV i, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_apply]
    obtain ⟨hsame, hne, _⟩ := isGOrthonormalBasis_iff.mp hΘ
    rw [isGOrthonormalBasis_iff]
    refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_, fun f ↦ ?_⟩
    · rw [hadj, hadj, hinner, hsame i x y]
    · rw [hadj, hadj, hinner, hne i j hij x y]
    · have hnorm : ‖V.adjoint f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ContinuousLinearMap.adjoint_inner_right]
        have hf : V (V.adjoint f) = f := by
          simpa [mul_apply_eq_comp] using DFunLike.congr_fun hright f
        rw [hf, inner_self_eq_norm_sq]
      rw [← hnorm]
      exact hasSum_norm_sq_eq_norm_adjoint_sq_of_eq_comp_adjoint hΘ hV f

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-orthonormal basis if and
only if `Λ` is g-Bessel and `gMixedFrameCLM Λ Θ` is unitary. -/
theorem isGOrthonormalBasis_iff_gMixedFrameCLM_mem_unitary (hΘ : IsGOrthonormalBasis Θ) :
    IsGOrthonormalBasis Λ ↔ IsGBessel Λ ∧ gMixedFrameCLM Λ Θ ∈ unitary (H →L[𝕜] H) :=
  ⟨fun hΛ ↦ ⟨hΛ.isGFrame.isGBessel, gMixedFrameCLM_mem_unitary hΛ hΘ⟩,
    fun ⟨hB, hU⟩ ↦
      (isGOrthonormalBasis_iff_mem_unitary_of_eq_comp_adjoint hΘ
        (eq_comp_adjoint_gMixedFrameCLM hΘ hB)).mpr hU⟩

/-- Relative to a reference g-orthonormal basis `Θ`, a family `Λ` is a g-orthonormal basis if and
only if there exists a unique unitary `V : H →L[𝕜] H` with `Λ i = (Θ i).comp V.adjoint` for all
`i`. -/
theorem isGOrthonormalBasis_iff_existsUnique_unitary_eq_comp_adjoint (hΘ : IsGOrthonormalBasis Θ) :
    IsGOrthonormalBasis Λ ↔
      ∃! V : H →L[𝕜] H, V ∈ unitary (H →L[𝕜] H) ∧ ∀ i : ι, Λ i = (Θ i).comp V.adjoint :=
  ⟨fun hΛ ↦ ⟨gMixedFrameCLM Λ Θ,
      ⟨gMixedFrameCLM_mem_unitary hΛ hΘ,
        eq_comp_adjoint_gMixedFrameCLM hΘ hΛ.isGFrame.isGBessel⟩,
      fun _ ⟨_, hV⟩ ↦ eq_gMixedFrameCLM_of_forall_eq_comp_adjoint hΘ hV⟩,
    fun ⟨_, ⟨hU, hV⟩, _⟩ ↦ (isGOrthonormalBasis_iff_mem_unitary_of_eq_comp_adjoint hΘ hV).mpr hU⟩

/-- For a g-frame `Λ` and any family `Θ`, the mixed g-frame operator of the canonical dual
`canonicalDualGFrame Λ` with `Θ` equals `(Ring.inverse (gFrameCLM Λ)).comp (gMixedFrameCLM Λ Θ)`. -/
theorem gMixedFrameCLM_canonicalDualGFrame (hΛ : IsGFrame Λ) :
    gMixedFrameCLM (canonicalDualGFrame Λ) Θ =
      (Ring.inverse (gFrameCLM Λ)).comp (gMixedFrameCLM Λ Θ) := by
  have hsyn : gSynthesisCLM (canonicalDualGFrame Λ) =
      (Ring.inverse (gFrameCLM Λ)).comp (gSynthesisCLM Λ) := by
    rw [gSynthesisCLM_def, gAnalysisCLM_canonicalDualGFrame hΛ, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_ringInverse_gFrameCLM Λ).star_eq,
      ← gSynthesisCLM_def]
  rw [gMixedFrameCLM_def, hsyn, ContinuousLinearMap.comp_assoc, ← gMixedFrameCLM_def]

/-- If `Θ` is a g-orthonormal basis and `Λ i = (Θ i).comp (u : H →L[𝕜] H).adjoint` for a unit
`u : (H →L[𝕜] H)ˣ`, then the canonical dual g-frame satisfies
`canonicalDualGFrame Λ i = (Θ i).comp (↑u⁻¹ : H →L[𝕜] H)`. -/
theorem canonicalDualGFrame_eq_comp_inv_of_eq_comp_adjoint {u : (H →L[𝕜] H)ˣ}
    (hΘ : IsGOrthonormalBasis Θ)
    (hV : ∀ i : ι, Λ i = (Θ i).comp (u : H →L[𝕜] H).adjoint) (i : ι) :
    canonicalDualGFrame Λ i = (Θ i).comp ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := by
  let uVal : H →L[𝕜] H := (u : H →L[𝕜] H)
  let uInv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hS : gFrameCLM Λ = uVal.comp uVal.adjoint :=
    gFrameCLM_eq_comp_adjoint_of_eq_comp_adjoint hΘ hV
  have hadj_mul : uVal.adjoint * uInv.adjoint = 1 := by
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, u.inv_mul, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  have hmul_adj : uInv.adjoint * uVal.adjoint = 1 := by
    rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.mul_def, u.mul_inv, ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_id]
  let w : (H →L[𝕜] H)ˣ :=
    { val := gFrameCLM Λ
      inv := uInv.adjoint * uInv
      val_inv := by
        calc gFrameCLM Λ * (uInv.adjoint * uInv)
            = uVal * (uVal.adjoint * uInv.adjoint) * uInv := by
                rw [hS, ← ContinuousLinearMap.mul_def]; simp only [mul_assoc]
          _ = uVal * uInv := by rw [hadj_mul, mul_one]
          _ = 1 := u.mul_inv
      inv_val := by
        calc (uInv.adjoint * uInv) * gFrameCLM Λ
            = uInv.adjoint * (uInv * uVal) * uVal.adjoint := by
                rw [hS, ← ContinuousLinearMap.mul_def]; simp only [mul_assoc]
          _ = uInv.adjoint * uVal.adjoint := by rw [u.inv_mul, mul_one]
          _ = 1 := hmul_adj }
  have hSinv : Ring.inverse (gFrameCLM Λ) = uInv.adjoint * uInv := by
    simpa [w] using Ring.inverse_unit w
  rw [canonicalDualGFrame_def, hV i, hSinv, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← mul_assoc, hadj_mul, one_mul]

end RieszAndOrthonormalParameterization

end InnerProductSpace
