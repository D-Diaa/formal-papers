module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.ModelPhaseGeometry

import PaperLib.Analysis.HarmonicAnalysis.FlatDecoupling
import Mathlib.Analysis.Fourier.Inversion

/-!
# Fubini Slice Decoupling, Flat Slab Decoupling, and Global $C^2$ Curve Extension

standard Lean axioms Fubini/slicing and curve-extension infrastructure for Bourgain–Demeter
decoupling:

* Canonical Euclidean coordinate splitting `splitEuclideanCLE` with measure preservation.
* Schwartz slice restriction `sepSchSlice` via `SchwartzMap.compCLMOfAntilipschitz`, exact
  partial Fourier formula `fourier_schwartzSlice_apply`, and support projection closure.
* `fubini_slice_decoupling`: transferring uniform $\ell^p(L^p)$ decoupling bounds across slices
  `x₂ ∈ ℝ^{n₂}` to $\mathbb{R}^{n_1 + n_2}$.
* `flat_coord0_slab_lp_decoupling` and `flat_direction_slab_lp_decoupling`: unconditional flat
  $\ell^p(L^p)$ decoupling into parallel slabs along any unit vector $u \in S^m$.
* `exists_modelCurve_extension`: extending any `IsNonvanishingC2CurveOnUnitInterval η M c_eta` to
  a global `IsModelCurve` on $\mathbb{R}$ via quadratic continuation and sign normalization.

## Main declarations

* `MeasureTheory.splitEuclideanCLE`, `MeasureTheory.measurePreserving_splitEuclideanCLE`
* `MeasureTheory.sliceEmbed`, `MeasureTheory.sepSchSlice`,
  `MeasureTheory.fourier_schwartzSlice_apply`, `MeasureTheory.tsupp_four_sepSchSlice_sub`
* `MeasureTheory.fubini_slice_decoupling`, `MeasureTheory.flat_coord0_slab_lp_decoupling`,
  `MeasureTheory.flat_direction_slab_lp_decoupling`
* `MeasureTheory.exists_modelCurve_extension`
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace

/-! ### Section 1: Fubini Slice Decoupling and 1D Flat Slab Decoupling -/

section FubiniSliceDecoupling

/-- Canonical splitting equivalence `ℝ^{n₁ + n₂} ≃L[ℝ] ℝ^{n₁} × ℝ^{n₂}`. -/
noncomputable def splitEuclideanCLE (n₁ n₂ : ℕ) :
    EuclideanSpace ℝ (Fin (n₁ + n₂)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦
        (WithLp.toLp 2 fun i : Fin n₁ ↦ x (Fin.castAdd n₂ i),
          WithLp.toLp 2 fun j : Fin n₂ ↦ x (Fin.natAdd n₁ j)),
      invFun := fun p ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ p.1 i) (fun j ↦ p.2 j)),
      map_add' := fun x y ↦ by ext i <;> simp
      map_smul' := fun r x ↦ by ext i <;> simp
      left_inv := fun x ↦ by
        ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
      right_inv := fun p ↦ by ext i <;> simp }

/-- First-block coordinate evaluation of `splitEuclideanCLE n₁ n₂`. -/
@[simp]
lemma splitEuclideanCLE_apply_fst {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (i : Fin n₁) : (splitEuclideanCLE n₁ n₂ x).1 i = x (Fin.castAdd n₂ i) := rfl

/-- Second-block coordinate evaluation of `splitEuclideanCLE n₁ n₂`. -/
@[simp]
lemma splitEuclideanCLE_apply_snd {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin (n₁ + n₂)))
    (j : Fin n₂) : (splitEuclideanCLE n₁ n₂ x).2 j = x (Fin.natAdd n₁ j) := rfl

/-- First-block coordinate evaluation of `(splitEuclideanCLE n₁ n₂).symm`. -/
@[simp]
lemma splitEuclideanCLE_symm_castAdd {n₁ n₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (i : Fin n₁) :
    (splitEuclideanCLE n₁ n₂).symm (x₁, x₂) (Fin.castAdd n₂ i) = x₁ i := by
  simp [splitEuclideanCLE]

/-- Second-block coordinate evaluation of `(splitEuclideanCLE n₁ n₂).symm`. -/
@[simp]
lemma splitEuclideanCLE_symm_natAdd {n₁ n₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin n₁))
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (j : Fin n₂) :
    (splitEuclideanCLE n₁ n₂).symm (x₁, x₂) (Fin.natAdd n₁ j) = x₂ j := by
  simp [splitEuclideanCLE]

/-- Inner product splits orthogonally across the two blocks of
`(splitEuclideanCLE n₁ n₂).symm`. -/
lemma inner_splitEuclideanCLE_symm {n₁ n₂ : ℕ}
    (u₁ v₁ : EuclideanSpace ℝ (Fin n₁)) (u₂ v₂ : EuclideanSpace ℝ (Fin n₂)) :
    ⟪(splitEuclideanCLE n₁ n₂).symm (u₁, u₂), (splitEuclideanCLE n₁ n₂).symm (v₁, v₂)⟫ =
      ⟪u₁, v₁⟫ + ⟪u₂, v₂⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_add]
  simp

/-- Squared Euclidean norm splits additively across `(splitEuclideanCLE n₁ n₂).symm`. -/
lemma norm_sq_splitEuclideanCLE_symm {n₁ n₂ : ℕ}
    (x₁ : EuclideanSpace ℝ (Fin n₁)) (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    ‖(splitEuclideanCLE n₁ n₂).symm (x₁, x₂)‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp

/-- `splitEuclideanCLE n₁ n₂` is measure-preserving from `volume` to `volume.prod volume`. -/
lemma measurePreserving_splitEuclideanCLE (n₁ n₂ : ℕ) :
    MeasurePreserving (splitEuclideanCLE n₁ n₂) volume (volume.prod volume) := by
  let e1 := PiLp.volume_preserving_ofLp (Fin (n₁ + n₂))
  let e2 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ)
    (finSumFinEquiv (m := n₁) (n := n₂))).symm
  let e3 := (measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n₁ ⊕ Fin n₂ ↦ ℝ)
    (fun _ ↦ volume)).symm
  let e4 := (PiLp.volume_preserving_toLp (Fin n₁)).prod (PiLp.volume_preserving_toLp (Fin n₂))
  have hcomp : MeasurePreserving
      ((Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ) finSumFinEquiv).symm ∘
        WithLp.ofLp)
      volume (volume.prod volume) := e4.comp (e3.comp (e2.comp e1))
  have heq : (splitEuclideanCLE n₁ n₂ : EuclideanSpace ℝ (Fin (n₁ + n₂)) → _) =
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n₁ ⊕ Fin n₂ ↦ ℝ)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n₁ + n₂) ↦ ℝ) finSumFinEquiv).symm ∘
        WithLp.ofLp := by
    ext x i
    · rfl
    · rfl
  rwa [heq]

/-- Embedding a slice `x₁ ↦ splitEuclideanCLE.symm (x₁, x₂)` for fixed `x₂`. -/
noncomputable def sliceEmbed (n₁ : ℕ) {n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂))
    (x₁ : EuclideanSpace ℝ (Fin n₁)) : EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
  (splitEuclideanCLE n₁ n₂).symm (x₁, x₂)

/-- The affine slice embedding `sliceEmbed n₁ x₂` has temperate growth. -/
lemma sliceEmbed_hasTemperateGrowth (n₁ : ℕ) {n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    (sliceEmbed n₁ x₂).HasTemperateGrowth := by
  let L : EuclideanSpace ℝ (Fin n₁) →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) :=
    (splitEuclideanCLE n₁ n₂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n₁)) (EuclideanSpace ℝ (Fin n₂)))
  have heq : sliceEmbed n₁ x₂ = fun x₁ ↦ L x₁ + sliceEmbed n₁ x₂ 0 := by
    ext x₁ k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [sliceEmbed, L]
  rw [heq]
  exact L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)

/-- The slice embedding `sliceEmbed n₁ x₂` is an isometry into `ℝ^{n₁ + n₂}`. -/
lemma sliceEmbed_isometry (n₁ : ℕ) {n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂)) :
    Isometry (sliceEmbed n₁ x₂) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : sliceEmbed n₁ x₂ a - sliceEmbed n₁ x₂ b =
      (splitEuclideanCLE n₁ n₂).symm (a - b, 0) := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [sliceEmbed]
  rw [hsub]
  have hsq : ‖(splitEuclideanCLE n₁ n₂).symm (a - b, 0)‖ ^ 2 = ‖a - b‖ ^ 2 := by
    rw [norm_sq_splitEuclideanCLE_symm, norm_zero, zero_pow two_ne_zero, add_zero]
  nlinarith [norm_nonneg ((splitEuclideanCLE n₁ n₂).symm (a - b, 0)), norm_nonneg (a - b)]

/-- Slicing a Schwartz function `f ∈ 𝓢(ℝ^{n₁ + n₂}, ℂ)` at fixed second coordinate `x₂ ∈ ℝ^{n₂}`
gives a Schwartz function in `𝓢(ℝ^{n₁}, ℂ)`. -/
noncomputable def sepSchSlice {n₁ n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂))
    (f : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin n₁), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (sliceEmbed_hasTemperateGrowth n₁ x₂)
    (sliceEmbed_isometry n₁ x₂).antilipschitzWith f

/-- Pointwise evaluation formula for the Schwartz slice `sepSchSlice x₂ f`. -/
@[simp]
lemma sepSchSlice_apply {n₁ n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂))
    (f : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) (x₁ : EuclideanSpace ℝ (Fin n₁)) :
    sepSchSlice x₂ f x₁ = f ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂)) := rfl

/-- Exact partial Fourier transform formula for `sepSchSlice`:
`𝓕 (sepSchSlice x₂ f) ξ₁ = ∫ ξ₂, 𝐞 ⟪ξ₂, x₂⟫ • 𝓕 f (splitEquiv.symm (ξ₁, ξ₂))`. -/
lemma fourier_schwartzSlice_apply {n₁ n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂))
    (f : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) (ξ₁ : EuclideanSpace ℝ (Fin n₁)) :
    𝓕 (sepSchSlice x₂ f : EuclideanSpace ℝ (Fin n₁) → ℂ) ξ₁ =
      ∫ ξ₂ : EuclideanSpace ℝ (Fin n₂),
        𝐞 ⟪ξ₂, x₂⟫ • 𝓕 (f : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)
          ((splitEuclideanCLE n₁ n₂).symm (ξ₁, ξ₂)) := by
  let F : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ) := 𝓕 f
  let G : EuclideanSpace ℝ (Fin n₁) → ℂ := fun ζ₁ ↦
    ∫ ζ₂ : EuclideanSpace ℝ (Fin n₂), 𝐞 ⟪ζ₂, x₂⟫ • F ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  have hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
      F ((splitEuclideanCLE n₁ n₂).symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding).mpr
      F.integrable
  have hG_int : Integrable G volume := by
    have hjoint : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        𝐞 ⟪p.2, x₂⟫ • F ((splitEuclideanCLE n₁ n₂).symm p)) (volume.prod volume) := by
      refine hF_int.norm.mono ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const)).smul
          (F.continuous.comp (splitEuclideanCLE n₁ n₂).symm.continuous)).aestronglyMeasurable
      · rw [Circle.norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hjoint.integral_prod_left
  have hG_cont : Continuous G := by
    let k : ℕ := n₂ + 1
    let B : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup
      (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) F
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ _)
    let bound : EuclideanSpace ℝ (Fin n₂) → ℝ := fun ζ₂ ↦ B * sepPolyWt (k : ℝ) 0 1 ζ₂
    have hbound_int : Integrable bound volume := by
      have hlint : ∫⁻ ζ₂ : EuclideanSpace ℝ (Fin n₂),
          ENNReal.ofReal (sepPolyWt (k : ℝ) 0 1 ζ₂) < ⊤ := by
        have havg := lintegral_mul_decay_le_tsum_cube (n := n₂) (E := (k : ℝ)) (R := 1)
          (Nat.cast_nonneg k) zero_lt_one 0 (fun _ ↦ (1 : ℝ≥0∞))
        have hsum_fin : ∑' m : Fin n₂ → ℤ, ENNReal.ofReal ((1 + ‖sepIV m‖) ^ (-(k : ℝ))) < ⊤ := by
          obtain ⟨C, _, hC⟩ := tsum_polyWeight_intLattice_le (n := n₂) (E := (k : ℝ))
            (by exact_mod_cast Nat.lt_succ_self n₂)
          have hC0 := hC 0
          simp only [zero_sub, norm_neg] at hC0
          exact lt_of_le_of_lt hC0 ENNReal.ofReal_lt_top
        have hcube1 : ∫⁻ _ in hypersurfaceCube (0 : EuclideanSpace ℝ (Fin n₂)) 1, (1 : ℝ≥0∞) =
            1 := by
          rw [setLIntegral_one, volume_hypersurfaceCube 0 zero_le_one]
          simp
        simp_rw [one_mul, hcube1, mul_one] at havg
        exact lt_of_le_of_lt havg (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum_fin)
      have hpw_int : Integrable (fun ζ₂ ↦ sepPolyWt (k : ℝ) 0 1 ζ₂) volume :=
        ⟨(cont_sepPolyWt zero_lt_one 0).aestronglyMeasurable,
          by simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_eq_abs,
            abs_of_nonneg (sepPolyWt_nonneg zero_lt_one 0 _)] using hlint⟩
      exact hpw_int.const_mul B
    refine continuous_of_dominated (bound := bound) (fun ζ₁ ↦ ?_) (fun ζ₁ ↦ ?_) hbound_int
      (Filter.Eventually.of_forall fun ζ₂ ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        (F.continuous.comp ((splitEuclideanCLE n₁ n₂).symm.continuous.comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ζ₂ ↦ ?_
      rw [Circle.norm_smul]
      have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
        (k := k) (n := 0) le_rfl le_rfl F ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))
      rw [norm_iteratedFDeriv_zero] at hsem
      have hnorm_le : ‖ζ₂‖ ≤ ‖(splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂)‖ := by
        have hsq := norm_sq_splitEuclideanCLE_symm ζ₁ ζ₂
        exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by nlinarith [sq_nonneg ‖ζ₁‖])
      have hpow_le : (1 + ‖ζ₂‖) ^ k ≤ (1 + ‖(splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂)‖) ^ k :=
        pow_le_pow_left₀ (by positivity) (add_le_add_right hnorm_le 1) k
      have hpos : (0 : ℝ) < (1 + ‖ζ₂‖) ^ k := pow_pos (by positivity) k
      have hmul : (1 + ‖ζ₂‖) ^ k * ‖F ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))‖ ≤ B :=
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans hsem
      change ‖F ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))‖ ≤ B * sepPolyWt (k : ℝ) 0 1 ζ₂
      rw [sepPolyWt_apply, sub_zero, div_one, Real.rpow_neg (by positivity), Real.rpow_natCast,
        ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hmul
    · exact (Real.continuous_fourierChar.comp continuous_const).smul
        (F.continuous.comp ((splitEuclideanCLE n₁ n₂).symm.continuous.comp
          (continuous_id.prodMk continuous_const)))
  have hfinv_G : 𝓕⁻ G = (sepSchSlice x₂ f : EuclideanSpace ℝ (Fin n₁) → ℂ) := by
    ext x₁
    rw [Real.fourierInv_eq]
    have hjoint : Integrable (fun p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        𝐞 ⟪p.1, x₁⟫ • (𝐞 ⟪p.2, x₂⟫ • F ((splitEuclideanCLE n₁ n₂).symm p)))
        (volume.prod volume) := by
      refine hF_int.norm.mono ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_fst.inner continuous_const)).smul
          ((Real.continuous_fourierChar.comp (continuous_snd.inner continuous_const)).smul
            (F.continuous.comp (splitEuclideanCLE n₁ n₂).symm.continuous))).aestronglyMeasurable
      · rw [Circle.norm_smul, Circle.norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hsmul_int : ∀ ζ₁ : EuclideanSpace ℝ (Fin n₁),
        𝐞 ⟪ζ₁, x₁⟫ • G ζ₁ =
          ∫ ζ₂ : EuclideanSpace ℝ (Fin n₂),
            𝐞 ⟪ζ₁, x₁⟫ • (𝐞 ⟪ζ₂, x₂⟫ • F ((splitEuclideanCLE n₁ n₂).symm (ζ₁, ζ₂))) :=
      fun ζ₁ ↦ by
        simp only [Circle.smul_def, smul_eq_mul]
        exact (integral_const_mul ((𝐞 ⟪ζ₁, x₁⟫ : Circle) : ℂ) _).symm
    simp_rw [hsmul_int]
    rw [← integral_prod _ hjoint]
    have hcomb : ∀ p : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂),
        𝐞 ⟪p.1, x₁⟫ • (𝐞 ⟪p.2, x₂⟫ • F ((splitEuclideanCLE n₁ n₂).symm p)) =
          𝐞 ⟪(splitEuclideanCLE n₁ n₂).symm p, (splitEuclideanCLE n₁ n₂).symm (x₁, x₂)⟫ •
            F ((splitEuclideanCLE n₁ n₂).symm p) := fun p ↦ by
      rw [inner_splitEuclideanCLE_symm, Circle.smul_def, Circle.smul_def, Circle.smul_def,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply,
        Real.fourierChar_apply, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hcomb]
    rw [hmp.integral_comp (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding
      (fun ξ ↦ 𝐞 ⟪ξ, (splitEuclideanCLE n₁ n₂).symm (x₁, x₂)⟫ • F ξ),
      ← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe]
    have heq : (𝓕⁻ F : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) = f :=
      FourierTransform.fourierInv_fourier_eq f
    rw [heq]; rfl
  have hFG_int : Integrable (𝓕 G) volume := by
    have heq : 𝓕 G = fun y ↦ (sepSchSlice x₂ f : _ → ℂ) (-y) := by
      ext y
      have h1 : 𝓕 G y = 𝓕⁻ G (-y) := by
        rw [Real.fourier_eq, Real.fourierInv_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ₁ ↦ ?_)
        simp only [inner_neg_right]
      rw [h1, hfinv_G]
    rw [heq]
    exact (sepSchSlice x₂ f).integrable.comp_neg
  have hinv := hG_cont.fourier_fourierInv_eq hG_int hFG_int
  have hval := congr_fun (hfinv_G ▸ hinv) ξ₁
  simpa [G, F, SchwartzMap.fourier_coe] using hval

/-- Partial Fourier support preservation under slicing: if `tsupport (𝓕 f)` projects into a closed
set `S ⊆ ℝ^{n₁}`, then `tsupport (𝓕 (sepSchSlice x₂ f)) ⊆ S`. -/
lemma tsupp_four_sepSchSlice_sub {n₁ n₂ : ℕ} (x₂ : EuclideanSpace ℝ (Fin n₂))
    (f : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ))
    {S : Set (EuclideanSpace ℝ (Fin n₁))} (hS : IsClosed S)
    (hsupp : ∀ ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)),
      (splitEuclideanCLE n₁ n₂ ξ).1 ∈ S) :
    tsupport (𝓕 (sepSchSlice x₂ f : EuclideanSpace ℝ (Fin n₁) → ℂ)) ⊆ S := by
  refine closure_minimal (fun ξ₁ hξ₁ ↦ ?_) hS
  by_contra hnot
  have hzero : 𝓕 (sepSchSlice x₂ f : EuclideanSpace ℝ (Fin n₁) → ℂ) ξ₁ = 0 := by
    rw [fourier_schwartzSlice_apply]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ₂ ↦ ?_)
    have hnot_mem : (splitEuclideanCLE n₁ n₂).symm (ξ₁, ξ₂) ∉
        tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)) := fun hmem ↦ by
      have h1 := hsupp _ hmem
      simp only [ContinuousLinearEquiv.apply_symm_apply] at h1
      exact hnot h1
    simp [image_eq_zero_of_notMem_tsupport hnot_mem]
  exact hξ₁ hzero

/-- **Fubini slice $\ell^p(L^p)$ decoupling**: if for every fixed slice `x₂ ∈ ℝ^{n₂}` the sliced
family `fun c ↦ sepSchSlice x₂ (f c)` satisfies $\ell^p(L^p)$ decoupling with constant `C`, then
`f` satisfies $\ell^p(L^p)$ decoupling on `ℝ^{n₁ + n₂}` with the same constant `C`. -/
theorem fubini_slice_decoupling {ι : Type*} {n₁ n₂ : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) {p C : ℝ} (hp : 0 < p)
    (hslice : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      HypersurfaceDecouplingBound 𝓣 (fun c ↦ sepSchSlice x₂ (f c)) p p C) :
    HypersurfaceDecouplingBound 𝓣 f p p C := by
  rw [hypersurfaceDecouplingBound_iff]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hlhs_pow : ∀ g : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ),
      eLpNorm (g : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ x₂ : EuclideanSpace ℝ (Fin n₂),
          eLpNorm (sepSchSlice x₂ g : EuclideanSpace ℝ (Fin n₁) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        g.continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (n₁ + n₂)) ↦ ‖g x‖ₑ ^ p) :=
      g.continuous.eNorm.measurable.pow_const p
    rw [← hmp.lintegral_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding]
    rw [lintegral_prod_symm (fun z ↦ ‖g ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ ^ p)
      (hmeas.comp (splitEuclideanCLE n₁ n₂).symm.continuous.measurable).aemeasurable]
    refine lintegral_congr fun x₂ ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (sepSchSlice x₂ g).continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    rfl
  have hsum_coe : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)) =
      ((∑ c ∈ 𝓣, f c : 𝓢(_, ℂ)) : _ → ℂ) := by ext x; simp
  have hslice_pow : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      eLpNorm (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
          (ENNReal.ofReal p) volume ^ p ≤
        ENNReal.ofReal C ^ p *
          ∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
            (ENNReal.ofReal p) volume ^ p := fun x₂ ↦ by
    have hs := (hypersurfaceDecouplingBound_iff).mp (hslice x₂)
    have hsc : (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : EuclideanSpace ℝ (Fin n₁) → ℂ) =
        ∑ c ∈ 𝓣, (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ) := by
      ext x₁; simp [sepSchSlice_apply]
    rw [hsc]
    calc eLpNorm (∑ c ∈ 𝓣, (sepSchSlice x₂ (f c) : _ → ℂ)) (ENNReal.ofReal p) volume ^ p
        ≤ (ENNReal.ofReal C *
            (∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hs hp.le
      _ = ENNReal.ofReal C ^ p *
            ∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hmeas_piece : ∀ c ∈ 𝓣, Measurable fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
      eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
        (ENNReal.ofReal p) volume ^ p := fun c _ ↦ by
    have heq : (fun x₂ : EuclideanSpace ℝ (Fin n₂) ↦
        eLpNorm (sepSchSlice x₂ (f c) : EuclideanSpace ℝ (Fin n₁) → ℂ)
          (ENNReal.ofReal p) volume ^ p) =
        fun x₂ ↦ ∫⁻ x₁, ‖f c ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))‖ₑ ^ p := by
      ext x₂
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
          (sepSchSlice x₂ (f c)).continuous.aestronglyMeasurable, htoReal,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      rfl
    rw [heq]
    exact (((f c).continuous.comp
      (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable.pow_const p).lintegral_prod_left'
  have hpow : eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ))
        (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal C ^ p *
        ∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ)
          (ENNReal.ofReal p) volume ^ p := by
    rw [hsum_coe, hlhs_pow]
    calc ∫⁻ x₂, eLpNorm (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : _ → ℂ) (ENNReal.ofReal p) volume ^ p
        ≤ ∫⁻ x₂, ENNReal.ofReal C ^ p *
            ∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume ^ p :=
          lintegral_mono hslice_pow
      _ = ENNReal.ofReal C ^ p *
            ∫⁻ x₂, ∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ p :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal C ^ p *
            ∑ c ∈ 𝓣, ∫⁻ x₂, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ p := by
          rw [lintegral_finsetSum _ hmeas_piece]
      _ = ENNReal.ofReal C ^ p *
            ∑ c ∈ 𝓣, eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ p := by
          congr 1; exact Finset.sum_congr rfl fun c _ ↦ (hlhs_pow (f c)).symm
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  exact hroot

/-- **Flat 1D slab $\ell^p(L^p)$ decoupling** in coordinate `0` of `ℝ^{1 + n}`: for any uniform
grid of `N` intervals of width `r`, pieces supported in `{ξ | |ξ 0 - (a₀ + i * r)| ≤ r / 2}`
satisfy $\ell^p(L^p)$ decoupling with constant
`cubeCutoffL1Norm 1 * √5 ^ (2 / p) * N ^ (1 - 2 / p)`. -/
theorem flat_coord0_slab_lp_decoupling {N n : ℕ} (a₀ : ℝ) {r : ℝ} (hr : 0 < r)
    {p : ℝ} (hp2 : 2 ≤ p) (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin (1 + n)), ℂ))
    (hsupp : ∀ i : Fin N, ∀ ξ ∈ tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin (1 + n)) → ℂ)),
      |ξ 0 - (a₀ + (i : ℝ) * r)| ≤ r / 2) :
    HypersurfaceDecouplingBound Finset.univ f p p
      (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) := by
  have hp_pos : 0 < p := by linarith
  refine fubini_slice_decoupling Finset.univ f hp_pos fun x₂ ↦ ?_
  let center : Fin N → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ a₀ + (i : ℝ) * r
  let m : Fin N → 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := fun i ↦ cubeCutoff (center i) hr
  have hov : ∀ ξ₁ : EuclideanSpace ℝ (Fin 1),
      (Finset.univ.filter fun i : Fin N ↦ m i ξ₁ ≠ 0).card ≤ 5 := fun ξ₁ ↦ by
    let t : ℝ := (ξ₁ 0 - a₀) / r
    let lo : ℤ := ⌈t - 2⌉
    have hsub : (Finset.univ.filter fun i : Fin N ↦ m i ξ₁ ≠ 0).image (fun i : Fin N ↦ (i : ℤ)) ⊆
        Finset.Icc lo (lo + 4) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
      have hne : m i ξ₁ ≠ 0 := (Finset.mem_filter.mp hi).2
      have hmem := tsupport_cubeCutoff_subset (center i) hr (subset_tsupport _ hne)
      have habs0 : |ξ₁ 0 - (a₀ + (i : ℝ) * r)| ≤ (3 / 2 * r) / 2 := by
        simpa [center] using mem_hypersurfaceCube_iff.mp hmem 0
      have habs : |ξ₁ 0 - (a₀ + (i : ℝ) * r)| ≤ r := by linarith
      have hdiff : |(i : ℝ) - t| ≤ 1 := by
        have h1 : (i : ℝ) - t = -((ξ₁ 0 - (a₀ + (i : ℝ) * r)) / r) := by
          dsimp [t]; field_simp [hr.ne']; ring
        rw [h1, abs_neg, abs_div, abs_of_pos hr]
        exact (div_le_one hr).mpr habs
      have hlo1 : t - 2 ≤ (lo : ℝ) := Int.le_ceil _
      have hlo2 : (lo : ℝ) < t - 1 := by
        have := Int.ceil_lt_add_one (t - 2); linarith
      rw [Finset.mem_Icc]
      have hbounds := abs_le.mp hdiff
      constructor
      · exact_mod_cast (show (lo : ℝ) ≤ (i : ℝ) by linarith)
      · have hlt : ((i : ℤ) : ℝ) < ((lo + 5 : ℤ) : ℝ) := by push_cast; linarith
        have hlt_z : (i : ℤ) < lo + 5 := by exact_mod_cast hlt
        omega
    have hinj : Function.Injective (fun i : Fin N ↦ (i : ℤ)) := fun i j hij ↦
      Fin.ext (Int.ofNat.inj hij)
    calc (Finset.univ.filter fun i : Fin N ↦ m i ξ₁ ≠ 0).card
        = ((Finset.univ.filter fun i : Fin N ↦ m i ξ₁ ≠ 0).image (fun i : Fin N ↦ (i : ℤ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.Icc lo (lo + 4)).card := Finset.card_le_card hsub
      _ = 5 := by rw [Int.card_Icc]; omega
  have hker : ∀ i : Fin N,
      ∫ z, ‖(𝓕⁻ (m i) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) z‖ ≤ cubeCutoffL1Norm 1 := fun i ↦
    (integral_norm_fourierInv_cubeCutoff (center i) hr).le
  have hsupp_slice : ∀ i : Fin N,
      ∀ ξ₁ ∈ tsupport (𝓕 (sepSchSlice x₂ (f i) : EuclideanSpace ℝ (Fin 1) → ℂ)),
        m i ξ₁ = 1 := fun i ξ₁ hξ₁ ↦ by
    have hsub := tsupp_four_sepSchSlice_sub x₂ (f i)
      (isClosed_hypersurfaceCube (center i) r) fun ξ hξ ↦ by
        rw [mem_hypersurfaceCube_iff]
        intro j; fin_cases j
        have h0 : Fin.castAdd n (0 : Fin 1) = (0 : Fin (1 + n)) := Fin.ext rfl
        simpa [center, h0] using hsupp i ξ hξ
    exact cubeCutoff_eq_one_of_mem hr (hsub hξ₁)
  exact flat_lp_decoupling m (by omega : 1 ≤ 5) (cubeCutoffL1Norm_pos 1) hov hker hp2
    (fun i ↦ sepSchSlice x₂ (f i)) hsupp_slice

/-- **Flat 1D slab $\ell^p(L^p)$ decoupling along an arbitrary unit direction** `u ∈ S^m`:
conjugates `flat_coord0_slab_lp_decoupling` by a Householder reflection sending `u` to `e₀`. -/
theorem flat_direction_slab_lp_decoupling {N m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1)))
    (hu : ‖u‖ = 1) (a₀ : ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ} (hp2 : 2 ≤ p)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ i : Fin N, ∀ ξ ∈ tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)),
      |⟪ξ, u⟫ - (a₀ + (i : ℝ) * r)| ≤ r / 2) :
    HypersurfaceDecouplingBound Finset.univ f p p
      (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) := by
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let H : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    if h : u = e₀ then ContinuousLinearEquiv.refl ℝ _
    else
      let v : EuclideanSpace ℝ (Fin (m + 1)) := u - e₀
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
      let reflMap : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
        LinearMap.id - (2 / ‖v‖ ^ 2) • (innerSL ℝ v).toLinearMap.smulRight v
      have hinv : ∀ x, reflMap (reflMap x) = x := fun x ↦ by
        have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
        have hr1 : ∀ y, reflMap y = y - (2 / ‖v‖ ^ 2 * ⟪v, y⟫) • v := fun y ↦ by
          simp only [reflMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
            LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
            smul_smul]
        rw [hr1, hr1, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hcoef : 2 / ‖v‖ ^ 2 * (⟪v, x⟫ - 2 / ‖v‖ ^ 2 * ⟪v, x⟫ * ‖v‖ ^ 2) =
            -(2 / ‖v‖ ^ 2 * ⟪v, x⟫) := by field_simp [hv2]; ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
      LinearEquiv.toContinuousLinearEquiv
        { toLinearMap := reflMap, invFun := reflMap, left_inv := hinv, right_inv := hinv }
  have hH_symm : ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)), H ξ 0 = ⟪ξ, u⟫ := fun ξ ↦ by
    by_cases h : u = e₀
    · simp only [H, dite_eq_left, h, ContinuousLinearEquiv.refl_apply, e₀,
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    · simp only [H, h, ↓reduceDIte]
      let v : EuclideanSpace ℝ (Fin (m + 1)) := u - e₀
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
      have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      have hv_sq : ‖v‖ ^ 2 = 2 - 2 * ⟪u, e₀⟫ := by
        rw [show v = u - e₀ from rfl, norm_sub_sq_real, hu, he₀_norm]; ring
      have hv_e₀ : ⟪v, e₀⟫ = ⟪u, e₀⟫ - 1 := by
        rw [show v = u - e₀ from rfl, inner_sub_left, real_inner_self_eq_norm_sq, he₀_norm]; ring
      have hcoord : (ξ - (2 / ‖v‖ ^ 2) • (⟪v, ξ⟫ • v)) 0 =
          ⟪ξ - (2 / ‖v‖ ^ 2 * ⟪v, ξ⟫) • v, e₀⟫ := by
        rw [smul_smul, EuclideanSpace.inner_single_right]; simp
      change (ξ - (2 / ‖v‖ ^ 2) • (⟪v, ξ⟫ • v)) 0 = ⟪ξ, u⟫
      rw [hcoord, inner_sub_left, inner_smul_left, hv_e₀]
      simp only [starRingEnd_apply, star_trivial]
      have hfrac : 2 / ‖v‖ ^ 2 * (⟪u, e₀⟫ - 1) = -1 := by
        have hden : 1 - ⟪u, e₀⟫ ≠ 0 := by intro h0; apply hv2; rw [hv_sq]; linarith
        rw [hv_sq]; field_simp [hden]; ring
      have hv_ξ : ⟪v, ξ⟫ = ⟪ξ, u⟫ - ⟪ξ, e₀⟫ := by
        rw [show v = u - e₀ from rfl, inner_sub_left, real_inner_comm ξ u, real_inner_comm ξ e₀]
      calc ⟪ξ, e₀⟫ - 2 / ‖v‖ ^ 2 * ⟪v, ξ⟫ * (⟪u, e₀⟫ - 1)
          = ⟪ξ, e₀⟫ - ⟪v, ξ⟫ * (2 / ‖v‖ ^ 2 * (⟪u, e₀⟫ - 1)) := by ring
        _ = ⟪ξ, e₀⟫ - (⟪ξ, u⟫ - ⟪ξ, e₀⟫) * (-1) := by rw [hfrac, hv_ξ]
        _ = ⟪ξ, u⟫ := by ring
  let eIdx : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + m)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin (1 + m) ↦ x (j.cast (Nat.add_comm 1 m)),
        invFun := fun y ↦ WithLp.toLp 2 fun j : Fin (m + 1) ↦ y (j.cast (Nat.add_comm m 1)),
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        left_inv := fun x ↦ by ext j; simp
        right_inv := fun y ↦ by ext j; simp }
  have hmp_eIdx : MeasurePreserving eIdx.symm volume volume := by
    have h1 := PiLp.volume_preserving_ofLp (Fin (1 + m))
    have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ)
      (finCongr (Nat.add_comm 1 m))
    have h3 := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hcomp := h3.comp (h2.comp h1)
    have heq : (eIdx.symm : EuclideanSpace ℝ (Fin (1 + m)) → _) =
        WithLp.toLp 2 ∘
          MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ)
            (finCongr (Nat.add_comm 1 m)) ∘ WithLp.ofLp := by
      ext x j
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
      have hj : j = finCongr (Nat.add_comm 1 m) (j.cast (Nat.add_comm m 1)) := by
        ext; simp
      conv_rhs => rw [hj]
      rw [Equiv.piCongrLeft_apply]
      rfl
    rwa [heq]
  let L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := H.symm
  refine hypersurfaceDecouplingBound_freqAffine L 0 f (by linarith) ?_
  let g : Fin N → 𝓢(EuclideanSpace ℝ (Fin (1 + m)), ℂ) := fun i ↦
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ eIdx.symm (sepSchFreqAff L 0 (f i))
  have hg_supp : ∀ i : Fin N,
      ∀ ζ ∈ tsupport (𝓕 (g i : EuclideanSpace ℝ (Fin (1 + m)) → ℂ)),
        |ζ 0 - (a₀ + (i : ℝ) * r)| ≤ r / 2 := fun i ζ hζ ↦ by
    have hF : ∀ ξ : EuclideanSpace ℝ (Fin (1 + m)),
        𝓕 (g i : EuclideanSpace ℝ (Fin (1 + m)) → ℂ) ξ =
          𝓕 (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (eIdx.symm ξ) :=
      fun ξ ↦ by
        rw [Real.fourier_eq, Real.fourier_eq]
        have hinner : ∀ x : EuclideanSpace ℝ (Fin (1 + m)),
            ⟪x, ξ⟫ = ⟪eIdx.symm x, eIdx.symm ξ⟫ := fun x ↦ by
          rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
            dotProduct, dotProduct]
          exact (Equiv.sum_comp (finCongr (Nat.add_comm 1 m)).symm
            (fun j : Fin (1 + m) ↦ ξ j * x j)).symm
        simp_rw [hinner]
        exact hmp_eIdx.integral_comp eIdx.symm.toHomeomorph.measurableEmbedding
          (fun y ↦ 𝐞 (-⟪y, eIdx.symm ξ⟫) • sepSchFreqAff L 0 (f i) y)
    have hmem : eIdx.symm ζ ∈
        tsupport (𝓕 (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
      have hsub : tsupport (𝓕 (g i : _ → ℂ)) ⊆
          eIdx.symm ⁻¹' tsupport (𝓕 (sepSchFreqAff L 0 (f i) : _ → ℂ)) := by
        rw [show 𝓕 (g i : _ → ℂ) =
            (𝓕 (sepSchFreqAff L 0 (f i) : _ → ℂ)) ∘ eIdx.symm from funext hF]
        exact closure_minimal (fun x hx ↦ subset_tsupport _ hx)
          ((isClosed_tsupport _).preimage eIdx.symm.continuous)
      exact hsub hζ
    have hmem2 := tsupport_fourier_schwartzFreqAffine_subset L 0 (f i) hmem
    simp only [Set.mem_preimage, add_zero] at hmem2
    have hbound := hsupp i _ hmem2
    have h0 : H (L (eIdx.symm ζ)) 0 = ⟪L (eIdx.symm ζ), u⟫ := hH_symm _
    have hHL : H (L (eIdx.symm ζ)) = eIdx.symm ζ := by simp [L]
    rw [hHL] at h0
    have hζ0 : (eIdx.symm ζ) 0 = ζ 0 := rfl
    rw [← hζ0, h0]
    exact hbound
  have hgb := flat_coord0_slab_lp_decoupling a₀ hr hp2 g hg_supp
  rw [hypersurfaceDecouplingBound_iff] at hgb ⊢
  have hel_eq : ∀ h : EuclideanSpace ℝ (Fin (m + 1)) → ℂ,
      Continuous h →
      eLpNorm (h ∘ eIdx.symm) (ENNReal.ofReal p) volume = eLpNorm h (ENNReal.ofReal p) volume :=
    fun h hc ↦ eLpNorm_comp_measurePreserving hc.aestronglyMeasurable hmp_eIdx
  have hsum_eq : (∑ i : Fin N, (g i : EuclideanSpace ℝ (Fin (1 + m)) → ℂ)) =
      (∑ i : Fin N, (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) ∘
        eIdx.symm := by
    ext x; simp [g]
  have hcont_sum : Continuous
      (∑ i : Fin N, (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
    have hterm : ∀ i : Fin N,
        Continuous (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) :=
      fun i ↦ (sepSchFreqAff L 0 (f i)).continuous
    have heq : (∑ i : Fin N, (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        fun x ↦ ∑ i : Fin N, sepSchFreqAff L 0 (f i) x := by ext x; simp
    rw [heq]; fun_prop
  rw [hsum_eq, hel_eq _ hcont_sum] at hgb
  refine hgb.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg_coe : (g i : EuclideanSpace ℝ (Fin (1 + m)) → ℂ) =
      (sepSchFreqAff L 0 (f i) : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ∘ eIdx.symm := rfl
  rw [hg_coe, hel_eq _ (sepSchFreqAff L 0 (f i)).continuous]

end FubiniSliceDecoupling

/-! ### Section 2: Global $C^2(\mathbb{R})$ Extension of Nonvanishing Unit-Interval Curves -/

section CurveExtension

/-- Every `IsNonvanishingC2CurveOnUnitInterval η M c_eta` admits a sign `s ∈ {1, -1}`, affine
terms `a₀, a₁`, and a global model curve `η_model` with `IsModelCurve η_model M c_eta` agreeing
with `s * η - a₀ - a₁ * t` on `[-1, 1]`. -/
theorem exists_modelCurve_extension {η : ℝ → ℝ} {M c_eta : ℝ}
    (hη : IsNonvanishingC2CurveOnUnitInterval η M c_eta) :
    ∃ (s : ℝ) (a₀ a₁ : ℝ) (η_model : ℝ → ℝ),
      (s = 1 ∨ s = -1) ∧ IsModelCurve η_model M c_eta ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) 1, s * η t = η_model t + a₀ + a₁ * t := by
  have hIcc_u : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hη_sm : ContDiffOn ℝ 2 η (Set.Icc (-1) 1) := hη.2.2.1
  let g : ℝ → ℝ := iteratedDerivWithin 2 η (Set.Icc (-1) 1)
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) :=
    hη_sm.continuousOn_iteratedDerivWithin (by norm_num) hIcc_u
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg0_ne : g 0 ≠ 0 := by
    have h : c_eta ≤ |g 0| := (hη.2.2.2 0 h0_mem).2.2.1
    intro h0; rw [h0, abs_zero] at h; linarith [hη.2.1]
  let s : ℝ := if 0 < g 0 then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs_abs : |s| = 1 := by rcases hs with h | h <;> simp [h]
  have hs_g_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, c_eta ≤ s * g t ∧ s * g t ≤ M := by
    have hsg0 : 0 < s * g 0 := by
      dsimp [s]; split_ifs with h
      · simpa using h
      · have hlt : g 0 < 0 := lt_of_le_of_ne (not_lt.mp h) hg0_ne
        linarith
    have hsg_ne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, s * g t ≠ 0 := fun t ht h0 ↦ by
      have h : c_eta ≤ |g t| := (hη.2.2.2 t ht).2.2.1
      have hgt : g t = 0 := by
        rcases mul_eq_zero.mp h0 with hs0 | hgt
        · rcases hs with h1 | h1 <;> linarith
        · exact hgt
      rw [hgt, abs_zero] at h; linarith [hη.2.1]
    have hsg_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < s * g t := fun t ht ↦ by
      by_contra hle
      push Not at hle
      have hlt : s * g t < 0 := lt_of_le_of_ne hle (hsg_ne t ht)
      have hcont' : ContinuousOn (fun u ↦ s * g u) (Set.Icc (-1) 1) :=
        continuousOn_const.mul hg_cont
      have hmem0 : (0 : ℝ) ∈ (fun u ↦ s * g u) '' Set.Icc (-1) 1 :=
        (isPreconnected_Icc.image _ hcont').Icc_subset
          ⟨t, ht, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hlt.le, hsg0.le⟩
      rcases hmem0 with ⟨u, hu, hu0⟩
      exact hsg_ne u hu hu0
    intro t ht
    have habs : |s * g t| = |g t| := by rw [abs_mul, hs_abs, one_mul]
    rw [← abs_of_pos (hsg_pos t ht), habs]
    exact ⟨(hη.2.2.2 t ht).2.2.1, (hη.2.2.2 t ht).2.2.2⟩
  let η₁ : ℝ → ℝ := fun t ↦ s * η t
  let d₁ : ℝ → ℝ := fun t ↦ s * derivWithin η (Set.Icc (-1) 1) t
  let d₂ : ℝ → ℝ := fun t ↦ s * g t
  have hη₁_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt η₁ (d₁ t) (Set.Icc (-1) 1) t := fun t ht ↦ by
    have hd : DifferentiableWithinAt ℝ η (Set.Icc (-1) 1) t :=
      (hη_sm.differentiableOn (by norm_num)) t ht
    exact hd.hasDerivWithinAt.const_mul s
  have hd₁_deriv : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt d₁ (d₂ t) (Set.Icc (-1) 1) t := fun t ht ↦ by
    have hdiff : DifferentiableOn ℝ (derivWithin η (Set.Icc (-1) 1)) (Set.Icc (-1) 1) := by
      have h1 := hη_sm.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hIcc_u
      simpa only [iteratedDerivWithin_one] using h1
    have hhas : HasDerivWithinAt (derivWithin η (Set.Icc (-1) 1))
        (derivWithin (derivWithin η (Set.Icc (-1) 1)) (Set.Icc (-1) 1) t)
        (Set.Icc (-1) 1) t := (hdiff t ht).hasDerivWithinAt
    have heq : derivWithin (derivWithin η (Set.Icc (-1) 1)) (Set.Icc (-1) 1) t = g t := by
      dsimp [g]; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ,
        iteratedDerivWithin_one]
    rw [heq] at hhas
    exact hhas.const_mul s
  let pL : ℝ → ℝ := fun t ↦ η₁ (-1) + d₁ (-1) * (t + 1) + (1 / 2 : ℝ) * d₂ (-1) * (t + 1) ^ 2
  let pR : ℝ → ℝ := fun t ↦ η₁ 1 + d₁ 1 * (t - 1) + (1 / 2 : ℝ) * d₂ 1 * (t - 1) ^ 2
  let qL : ℝ → ℝ := fun t ↦ d₁ (-1) + d₂ (-1) * (t + 1)
  let qR : ℝ → ℝ := fun t ↦ d₁ 1 + d₂ 1 * (t - 1)
  let η_ext : ℝ → ℝ := fun t ↦
    if t < -1 then pL t else if t ≤ 1 then η₁ t else pR t
  let g₁ : ℝ → ℝ := fun t ↦
    if t < -1 then qL t else if t ≤ 1 then d₁ t else qR t
  let g₂ : ℝ → ℝ := fun t ↦ d₂ (max (-1) (min 1 t))
  have hg₂_cont : Continuous g₂ := by
    have hclamp : Continuous (fun t : ℝ ↦ max (-1 : ℝ) (min 1 t)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hmaps : ∀ t : ℝ, max (-1 : ℝ) (min 1 t) ∈ Set.Icc (-1 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact (continuousOn_const.mul hg_cont).comp_continuous hclamp hmaps
  have hg₂_bounds : ∀ t : ℝ, c_eta ≤ g₂ t ∧ g₂ t ≤ M := fun t ↦
    hs_g_pos _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpL_deriv : ∀ t, HasDerivAt pL (qL t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ 2) (2 * (t + 1)) t := by
      have h := h1.pow 2
      have hval : (2 : ℕ) * (t + 1) ^ (2 - 1) * 1 = 2 * (t + 1) := by norm_num
      rwa [hval] at h
    have h3 : HasDerivAt pL (d₁ (-1) * 1 + (1 / 2 : ℝ) * d₂ (-1) * (2 * (t + 1))) t :=
      ((h1.const_mul (d₁ (-1))).const_add (η₁ (-1))).add (h2.const_mul ((1 / 2 : ℝ) * d₂ (-1)))
    have hval : d₁ (-1) * 1 + (1 / 2 : ℝ) * d₂ (-1) * (2 * (t + 1)) = qL t := by
      dsimp [qL]; ring
    rwa [hval] at h3
  have hpR_deriv : ∀ t, HasDerivAt pR (qR t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2) (2 * (t - 1)) t := by
      have h := h1.pow 2
      have hval : (2 : ℕ) * (t - 1) ^ (2 - 1) * 1 = 2 * (t - 1) := by norm_num
      rwa [hval] at h
    have h3 : HasDerivAt pR (d₁ 1 * 1 + (1 / 2 : ℝ) * d₂ 1 * (2 * (t - 1))) t :=
      ((h1.const_mul (d₁ 1)).const_add (η₁ 1)).add (h2.const_mul ((1 / 2 : ℝ) * d₂ 1))
    have hval : d₁ 1 * 1 + (1 / 2 : ℝ) * d₂ 1 * (2 * (t - 1)) = qR t := by
      dsimp [qR]; ring
    rwa [hval] at h3
  have hqL_deriv : ∀ t, HasDerivAt qL (d₂ (-1)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h2 := (h1.const_mul (d₂ (-1))).const_add (d₁ (-1))
    rwa [mul_one] at h2
  have hqR_deriv : ∀ t, HasDerivAt qR (d₂ 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 := (h1.const_mul (d₂ 1)).const_add (d₁ 1)
    rwa [mul_one] at h2
  have hη_ext_lt : ∀ u : ℝ, u < -1 → η_ext u = pL u := fun u hu ↦ by simp [η_ext, hu]
  have hη_ext_mid : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → η_ext u = η₁ u := fun u h1 h2 ↦ by
    have hnot : ¬ u < -1 := not_lt.mpr h1
    simp [η_ext, hnot, h2]
  have hη_ext_gt : ∀ u : ℝ, 1 < u → η_ext u = pR u := fun u hu ↦ by
    have h1 : ¬ u < -1 := by linarith
    have h2 : ¬ u ≤ 1 := not_le.mpr hu
    simp [η_ext, h1, h2]
  have hg₁_lt : ∀ u : ℝ, u < -1 → g₁ u = qL u := fun u hu ↦ by simp [g₁, hu]
  have hg₁_mid : ∀ u : ℝ, -1 ≤ u → u ≤ 1 → g₁ u = d₁ u := fun u h1 h2 ↦ by
    have hnot : ¬ u < -1 := not_lt.mpr h1
    simp [g₁, hnot, h2]
  have hg₁_gt : ∀ u : ℝ, 1 < u → g₁ u = qR u := fun u hu ↦ by
    have h1 : ¬ u < -1 := by linarith
    have h2 : ¬ u ≤ 1 := not_le.mpr hu
    simp [g₁, h1, h2]
  have hη_ext_deriv : ∀ t : ℝ, HasDerivAt η_ext (g₁ t) t := fun t ↦ by
    by_cases hlt : t < -1
    · have hev : η_ext =ᶠ[nhds t] pL :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ hη_ext_lt u hu
      rw [hg₁_lt t hlt]; exact (hpL_deriv t).congr_of_eventuallyEq hev
    · by_cases hgt : 1 < t
      · have hev : η_ext =ᶠ[nhds t] pR :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ hη_ext_gt u hu
        rw [hg₁_gt t hgt]; exact (hpR_deriv t).congr_of_eventuallyEq hev
      · push Not at hlt hgt
        rw [hg₁_mid t hlt hgt]
        rcases eq_or_lt_of_le hlt with rfl | hgt_m1
        · have hpL_m1 : pL (-1) = η₁ (-1) := by simp [pL]
          have hqL_m1 : qL (-1) = d₁ (-1) := by simp [qL]
          have hleft : HasDerivWithinAt η_ext (d₁ (-1)) (Set.Iic (-1)) (-1) := by
            have h0 := (hpL_deriv (-1)).hasDerivWithinAt (s := Set.Iic (-1))
            rw [hqL_m1] at h0
            refine h0.congr (fun u hu ↦ ?_) (by rw [hη_ext_mid (-1) le_rfl (by norm_num), hpL_m1])
            rcases eq_or_lt_of_le hu with rfl | hlt'
            · rw [hη_ext_mid (-1) le_rfl (by norm_num), hpL_m1]
            · exact hη_ext_lt u hlt'
          have hright : HasDerivWithinAt η_ext (d₁ (-1)) (Set.Ici (-1)) (-1) := by
            have h1 := (hη₁_deriv (-1) ⟨le_rfl, by norm_num⟩).congr
              (fun u hu ↦ hη_ext_mid u hu.1 hu.2) (hη_ext_mid (-1) le_rfl (by norm_num))
            exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          exact hunion
        · rcases eq_or_lt_of_le hgt with rfl | hlt_1
          · have hpR_1 : pR 1 = η₁ 1 := by simp [pR]
            have hqR_1 : qR 1 = d₁ 1 := by simp [qR]
            have hleft : HasDerivWithinAt η_ext (d₁ 1) (Set.Iic 1) 1 := by
              have h1 := (hη₁_deriv 1 ⟨by norm_num, le_rfl⟩).congr
                (fun u hu ↦ hη_ext_mid u hu.1 hu.2) (hη_ext_mid 1 (by norm_num) le_rfl)
              exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
            have hright : HasDerivWithinAt η_ext (d₁ 1) (Set.Ici 1) 1 := by
              have h0 := (hpR_deriv 1).hasDerivWithinAt (s := Set.Ici 1)
              rw [hqR_1] at h0
              refine h0.congr (fun u hu ↦ ?_) (by rw [hη_ext_mid 1 (by norm_num) le_rfl, hpR_1])
              rcases eq_or_lt_of_le hu with rfl | hgt'
              · rw [hη_ext_mid 1 (by norm_num) le_rfl, hpR_1]
              · exact hη_ext_gt u hgt'
            have hunion := hleft.union hright
            rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
            exact hunion
          · have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds t := Icc_mem_nhds hgt_m1 hlt_1
            have h1 := (hη₁_deriv t ⟨hgt_m1.le, hlt_1.le⟩).hasDerivAt hnhds
            have hev : η_ext =ᶠ[nhds t] η₁ :=
              Filter.eventually_of_mem hnhds fun u hu ↦ hη_ext_mid u hu.1 hu.2
            exact h1.congr_of_eventuallyEq hev
  have hg₁_deriv : ∀ t : ℝ, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    by_cases hlt : t < -1
    · have hev : g₁ =ᶠ[nhds t] qL :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu ↦ hg₁_lt u hu
      have hclamp : max (-1 : ℝ) (min 1 t) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left hlt.le]
      change HasDerivAt g₁ (d₂ (max (-1) (min 1 t))) t
      rw [hclamp]; exact (hqL_deriv t).congr_of_eventuallyEq hev
    · by_cases hgt : 1 < t
      · have hev : g₁ =ᶠ[nhds t] qR :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu ↦ hg₁_gt u hu
        have hclamp : max (-1 : ℝ) (min 1 t) = 1 := by
          rw [min_eq_left hgt.le, max_eq_right (by norm_num)]
        change HasDerivAt g₁ (d₂ (max (-1) (min 1 t))) t
        rw [hclamp]; exact (hqR_deriv t).congr_of_eventuallyEq hev
      · push Not at hlt hgt
        have hclamp : max (-1 : ℝ) (min 1 t) = t := by
          rw [min_eq_right hgt, max_eq_right hlt]
        change HasDerivAt g₁ (d₂ (max (-1) (min 1 t))) t
        rw [hclamp]
        rcases eq_or_lt_of_le hlt with rfl | hgt_m1
        · have hqL_m1 : qL (-1) = d₁ (-1) := by simp [qL]
          have hleft : HasDerivWithinAt g₁ (d₂ (-1)) (Set.Iic (-1)) (-1) := by
            refine (hqL_deriv (-1)).hasDerivWithinAt.congr (fun u hu ↦ ?_)
              (by rw [hg₁_mid (-1) le_rfl (by norm_num), hqL_m1])
            rcases eq_or_lt_of_le hu with rfl | hlt'
            · rw [hg₁_mid (-1) le_rfl (by norm_num), hqL_m1]
            · exact hg₁_lt u hlt'
          have hright : HasDerivWithinAt g₁ (d₂ (-1)) (Set.Ici (-1)) (-1) := by
            have h1 := (hd₁_deriv (-1) ⟨le_rfl, by norm_num⟩).congr
              (fun u hu ↦ hg₁_mid u hu.1 hu.2) (hg₁_mid (-1) le_rfl (by norm_num))
            exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by norm_num))
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
          exact hunion
        · rcases eq_or_lt_of_le hgt with rfl | hlt_1
          · have hqR_1 : qR 1 = d₁ 1 := by simp [qR]
            have hleft : HasDerivWithinAt g₁ (d₂ 1) (Set.Iic 1) 1 := by
              have h1 := (hd₁_deriv 1 ⟨by norm_num, le_rfl⟩).congr
                (fun u hu ↦ hg₁_mid u hu.1 hu.2) (hg₁_mid 1 (by norm_num) le_rfl)
              exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
            have hright : HasDerivWithinAt g₁ (d₂ 1) (Set.Ici 1) 1 := by
              refine (hqR_deriv 1).hasDerivWithinAt.congr (fun u hu ↦ ?_)
                (by rw [hg₁_mid 1 (by norm_num) le_rfl, hqR_1])
              rcases eq_or_lt_of_le hu with rfl | hgt'
              · rw [hg₁_mid 1 (by norm_num) le_rfl, hqR_1]
              · exact hg₁_gt u hgt'
            have hunion := hleft.union hright
            rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
            exact hunion
          · have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds t := Icc_mem_nhds hgt_m1 hlt_1
            have h1 := (hd₁_deriv t ⟨hgt_m1.le, hlt_1.le⟩).hasDerivAt hnhds
            have hev : g₁ =ᶠ[nhds t] d₁ :=
              Filter.eventually_of_mem hnhds fun u hu ↦ hg₁_mid u hu.1 hu.2
            exact h1.congr_of_eventuallyEq hev
  have hd_ext : deriv η_ext = g₁ := funext fun t ↦ (hη_ext_deriv t).deriv
  have hd_g₁ : deriv g₁ = g₂ := funext fun t ↦ (hg₁_deriv t).deriv
  have hsm_g₁ : ContDiff ℝ 1 g₁ := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hg₁_deriv t).differentiableAt, by simp, by
      rw [hd_g₁]; exact contDiff_zero.mpr hg₂_cont⟩
  have hsm_ext : ContDiff ℝ 2 η_ext := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun t ↦ (hη_ext_deriv t).differentiableAt, by simp, by rw [hd_ext]; exact hsm_g₁⟩
  let a₀ : ℝ := η_ext 0
  let a₁ : ℝ := deriv η_ext 0
  let η_model : ℝ → ℝ := fun t ↦ η_ext t - a₀ - a₁ * t
  have hsm_model : ContDiff ℝ 2 η_model :=
    (hsm_ext.sub contDiff_const).sub (contDiff_const.mul contDiff_id)
  have hd1_model : deriv η_model = fun t ↦ g₁ t - a₁ := by
    ext t
    have hlin : HasDerivAt (fun u : ℝ ↦ a₁ * u) a₁ t := by
      have h1 := (hasDerivAt_id t).const_mul a₁
      rwa [mul_one] at h1
    exact (((hη_ext_deriv t).sub_const a₀).sub hlin).deriv
  have hd2_model : ∀ t, iteratedDeriv 2 η_model t = g₂ t := fun t ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1_model]
    exact ((hg₁_deriv t).sub_const a₁).deriv
  refine ⟨s, a₀, a₁, η_model, hs, ?_, fun t ht ↦ ?_⟩
  · refine ⟨hη.1, hη.2.1, hsm_model, by simp [η_model, a₀], ?_, fun t ↦ ?_⟩
    · simp [hd1_model, a₁, hd_ext]
    · rw [hd2_model t]; exact hg₂_bounds t
  · have heq : η_ext t = s * η t := hη_ext_mid t ht.1 ht.2
    dsimp [η_model]; linarith

end CurveExtension

end MeasureTheory
