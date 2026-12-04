module

public import PaperLib.Analysis.HomogeneousGroup.RocklandSpectral
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Unconditional Euclidean Rockland Spectral Theory and Separation Witnesses

Unconditional (under standard Lean axioms) instantiation of the Rockland spectral framework on the
Euclidean
homogeneous group `Multiplicative (Fin d → ℝ)` with Plancherel Lebesgue measure, unitary character
representations $\pi_\xi(x) = e^{-2\pi i \langle x, \xi\rangle} \mathrm{id}$, and point-mass
spectral resolutions $E_\xi = \delta_{\|\xi\|_2^2}$ of the Euclidean Laplacian $\mathcal{R} =
-\Delta$ ($\nu = 2$), together with nontrivial positive and negative separation witnesses.

## Main declarations

- `HomogeneousGroup.euclideanPlancherelMeasure`, `HomogeneousGroup.euclideanRep`,
  `HomogeneousGroup.euclideanRep_apply`,
  `HomogeneousGroup.isStronglyContinuousUnitary_euclideanRep`,
  `HomogeneousGroup.euclideanLaplacianSpectral`, `HomogeneousGroup.integral_dirac_pvm`.
- `HomogeneousGroup.isPlancherelFamily_euclidean`,
  `HomogeneousGroup.isRocklandSpectralFamily_euclidean`,
  `HomogeneousGroup.satisfiesRocklandPowerBound_euclidean_iff`,
  `HomogeneousGroup.satisfiesRocklandPowerBound_adjoint_euclidean_of_left`.
- `HomogeneousGroup.exists_not_isStronglyContinuousUnitary`,
  `HomogeneousGroup.not_isPlancherelFamily_zero_measure`,
  `HomogeneousGroup.not_isRocklandSpectralFamily_neg_degree`,
  `HomogeneousGroup.not_isRocklandSpectralFamily_euclidean_zero`,
  `HomogeneousGroup.not_satisfiesRocklandPowerBound_dirac_zero_bound`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace FourierTransform

namespace HomogeneousGroup

/-! ### Unconditional standard Lean axioms Euclidean Instantiation -/

section EuclideanInstantiation

/-- Plancherel measure on $\mathbb{R}^d$: standard Lebesgue measure `volume`. -/
noncomputable def euclideanPlancherelMeasure (d : ℕ) : Measure (Fin d → ℝ) := volume

/-- Definitional unfolding of `euclideanPlancherelMeasure`. -/
theorem euclideanPlancherelMeasure_def (d : ℕ) :
    euclideanPlancherelMeasure d = (volume : Measure (Fin d → ℝ)) := rfl

/-- The Euclidean Plancherel measure is $\sigma$-finite. -/
instance instSigmaFiniteEuclideanPlancherelMeasure (d : ℕ) :
    SigmaFinite (euclideanPlancherelMeasure d) := by
  change SigmaFinite (volume : Measure (Fin d → ℝ)); infer_instance

/-- Unitary character representation $\pi_\xi(x) = e^{-2\pi i \langle x, \xi \rangle} \mathrm{id}$
of `Multiplicative (Fin d → ℝ)` on $\mathbb{C}$. -/
noncomputable def euclideanRep (d : ℕ) (ξ : Fin d → ℝ) :
    Multiplicative (Fin d → ℝ) →* (ℂ →L[ℂ] ℂ) where
  toFun x :=
    Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (coords x i : ℂ) * (ξ i : ℂ)) •
      ContinuousLinearMap.id ℂ ℂ
  map_one' := by
    ext
    have h0 : ∀ i : Fin d, coords (1 : Multiplicative (Fin d → ℝ)) i = 0 := fun _ ↦ rfl
    simp [h0]
  map_mul' x y := by
    ext
    simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    have hcoord : ∀ i : Fin d, coords (x * y) i = coords x i + coords y i := fun _ ↦ rfl
    simp_rw [hcoord, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add]

@[simp, grind =]
theorem euclideanRep_apply (d : ℕ) (ξ : Fin d → ℝ) (x : Multiplicative (Fin d → ℝ)) (z : ℂ) :
    euclideanRep d ξ x z =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (coords x i : ℂ) * (ξ i : ℂ)) * z := rfl

/-- Point-mass spectral resolution $E_\xi = \delta_{\|\xi\|_2^2}$ of $-\Delta$ on $\mathbb{R}^d$. -/
noncomputable def euclideanLaplacianSpectral (d : ℕ) (ξ : Fin d → ℝ) :
    TauCeti.ProjValMeasure ℝ ℂ :=
  TauCeti.ProjValMeasure.dirac (∑ i : Fin d, (ξ i) ^ 2) ℂ

/-- Definitional unfolding of `euclideanLaplacianSpectral`. -/
theorem euclideanLaplacianSpectral_def (d : ℕ) (ξ : Fin d → ℝ) :
    euclideanLaplacianSpectral d ξ = TauCeti.ProjValMeasure.dirac (∑ i : Fin d, (ξ i) ^ 2) ℂ := rfl

/-- Every Euclidean character representation `euclideanRep d ξ` is strongly continuous and
unitary. -/
theorem isStronglyContinuousUnitary_euclideanRep (d : ℕ) (ξ : Fin d → ℝ) :
    IsStronglyContinuousUnitary (euclideanRep d ξ) := by
  refine ⟨fun x ↦ ?_, fun _ ↦ ?_⟩
  · ext
    have hadj : ContinuousLinearMap.adjoint (euclideanRep d ξ x) 1 =
        starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I *
          ∑ i : Fin d, (coords x i : ℂ) * (ξ i : ℂ))) := by
      dsimp only [euclideanRep, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one]
    rw [hadj, euclideanRep_apply, mul_one, ← Complex.exp_conj]; congr 1
    have hinv : ∀ i : Fin d, coords x⁻¹ i = -coords x i := fun _ ↦ rfl
    simp_rw [hinv, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_sum, map_mul,
      Complex.conj_ofReal, map_ofNat, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]; ring
  · have hc : ∀ i : Fin d, Continuous (fun x : Multiplicative (Fin d → ℝ) ↦
        (coords x i : ℂ) * (ξ i : ℂ)) := fun i ↦
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp coords.continuous)).mul
        continuous_const
    exact (Complex.continuous_exp.comp (continuous_const.mul (by fun_prop))).mul continuous_const

/-- Evaluation of the spectral integral against `TauCeti.ProjValMeasure.dirac`. -/
theorem integral_dirac_pvm (x₀ : ℝ) (m : TauCeti.BoundedBorelFunction ℝ) :
    (TauCeti.ProjValMeasure.dirac x₀ ℂ).integral m = m x₀ • ContinuousLinearMap.id ℂ ℂ := by
  have heval : Continuous (fun f : TauCeti.BoundedBorelFunction ℝ ↦ f x₀) :=
    continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun g hg ↦ by
        rw [dist_eq_norm] at hg ⊢
        exact (TauCeti.BoundedBorelFunction.norm_coe_le_norm (g - f) x₀).trans_lt hg⟩
  induction m using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq (TauCeti.ProjValMeasure.dirac x₀ ℂ).continuous_integral
      (heval.smul continuous_const)
  | ih s =>
    induction s using SimpleFunc.induction with
    | @const a B hB =>
      rw [SimpleFunc.const_zero, TauCeti.BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
        map_smul, (TauCeti.ProjValMeasure.dirac x₀ ℂ).integral_indicator hB]
      by_cases hx : x₀ ∈ B
      · simp [TauCeti.ProjValMeasure.dirac_proj_of_mem hB hx, hx]
      · simp [TauCeti.ProjValMeasure.dirac_proj_of_notMem hB hx, hx]
    | add _ hs₁ hs₂ => simp [map_add, add_smul, hs₁, hs₂]

private noncomputable def euclideanToGroupEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ᵐ Multiplicative (Fin d → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.trans
    ((coords (G := Multiplicative (Fin d → ℝ))).symm.toMeasurableEquiv)

private theorem measurePreserving_euclideanToGroupEquiv (d : ℕ) :
    MeasurePreserving (euclideanToGroupEquiv d) volume
      (haarMeasure (Multiplicative (Fin d → ℝ))) := by
  have h1 : MeasurePreserving (coords (G := Multiplicative (Fin d → ℝ))).symm volume
      (haarMeasure (Multiplicative (Fin d → ℝ))) :=
    ⟨(coords (G := Multiplicative (Fin d → ℝ))).symm.continuous.measurable,
      (haarMeasure_def (G := Multiplicative (Fin d → ℝ))).symm⟩
  exact h1.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))

private theorem euclidean_fourier_eq_groupFourierTransform (d : ℕ)
    {f : Multiplicative (Fin d → ℝ) → ℂ} (hf : Integrable f (haarMeasure _)) (ξ : Fin d → ℝ) :
    groupFourierTransform (euclideanRep d ξ) f 1 =
      𝓕 (f ∘ euclideanToGroupEquiv d) (WithLp.toLp 2 (-ξ)) := by
  rw [groupFourierTransform_apply (isStronglyContinuousUnitary_euclideanRep d ξ) hf,
    Real.fourier_eq, ← (measurePreserving_euclideanToGroupEquiv d).integral_comp']
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [euclideanRep_apply, mul_one, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]; congr 2
  have hinner : inner ℝ u (WithLp.toLp 2 (-ξ)) = -∑ i : Fin d, u i * ξ i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hinv : ∀ i : Fin d, coords (euclideanToGroupEquiv d u)⁻¹ i = -u i := fun _ ↦ rfl
  rw [hinner, neg_neg, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum]
  simp_rw [hinv, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, neg_neg,
    Complex.ofReal_mul]; ring

/-- **Unconditional Euclidean Plancherel theorem**: `euclideanPlancherelMeasure d` and
`euclideanRep d` form a Plancherel family on `Multiplicative (Fin d → ℝ)`. -/
theorem isPlancherelFamily_euclidean (d : ℕ) :
    IsPlancherelFamily (euclideanPlancherelMeasure d) (euclideanRep d) := by
  refine ⟨inferInstance, isStronglyContinuousUnitary_euclideanRep d, fun f hf hf2 ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin d) → ℂ := f ∘ euclideanToGroupEquiv d
  have hmp := measurePreserving_euclideanToGroupEquiv d
  have hg_int : Integrable g volume :=
    (hmp.integrable_comp_emb (euclideanToGroupEquiv d).measurableEmbedding).mpr hf
  have hg_2 : MemLp g 2 volume := hf2.comp_measurePreserving hmp
  have hfg_2 := hg_int.memLp_fourier_two hg_2
  let flip := (MeasurableEquiv.neg (Fin d → ℝ)).trans (MeasurableEquiv.toLp 2 (Fin d → ℝ))
  have hflip := (PiLp.volume_preserving_toLp (Fin d)).comp (Measure.measurePreserving_neg volume)
  have hhs_eq : (fun ξ ↦ (groupFourierTransform (euclideanRep d ξ) f).hilbertSchmidtNorm ^ 2) =
      fun ξ ↦ ‖𝓕 g (flip ξ)‖ ^ 2 := funext fun ξ ↦ by
    rw [ContinuousLinearMap.hilbertSchmidtNorm_complex_eq_norm_apply_one,
      euclidean_fourier_eq_groupFourierTransform d hf ξ]; rfl
  refine ⟨.of_forall fun _ ↦ ContinuousLinearMap.isHilbertSchmidt_complex _, ?_, ?_⟩
  · rw [hhs_eq]; exact (hflip.integrable_comp_emb flip.measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq_norm hfg_2.aestronglyMeasurable).mp hfg_2)
  · rw [hhs_eq, show euclideanPlancherelMeasure d = volume from rfl,
      hflip.integral_comp' (g := fun u ↦ ‖𝓕 g u‖ ^ 2)]
    have hsq_eq : ∀ {h : EuclideanSpace ℝ (Fin d) → ℂ}, MemLp h 2 volume →
        ∫ u, ‖h u‖ ^ 2 = (eLpNorm h 2 volume).toReal ^ 2 := fun {h} hh ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hh.aestronglyMeasurable]; simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
        show ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) = ∫⁻ x, ‖‖h x‖ ^ 2‖ₑ from lintegral_congr fun u ↦ by
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)],
        ← ofReal_integral_norm_eq_lintegral_eNorm
          ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh),
        show (fun u ↦ ‖‖h u‖ ^ 2‖) = fun u ↦ ‖h u‖ ^ 2 from funext fun u ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)],
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [hsq_eq hfg_2, hg_int.eLpNorm_fourier_two_eq hg_2, ← hsq_eq hg_2, ← hmp.integral_comp']; rfl

private theorem isSmoothRapidDecay_of_schwartz (d : ℕ)
    (φS : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    IsSmoothRapidDecay (G := Multiplicative (Fin d → ℝ))
      (fun x ↦ φS (WithLp.toLp 2 (coords x))) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have hcomp : (fun x : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords x))) ∘
      (coords (G := Multiplicative (Fin d → ℝ))).symm =
      (φS : EuclideanSpace ℝ (Fin d) → ℂ) ∘ L.toContinuousLinearMap := rfl
  refine ⟨hcomp ▸ (φS.smooth ⊤).comp L.toContinuousLinearMap.contDiff, fun k Lexp ↦ ?_⟩
  let n := ⌈max 0 Lexp⌉₊; obtain ⟨C₀, hC₀⟩ := φS.decay' 0 k; obtain ⟨Cn, hCn⟩ := φS.decay' n k
  let K := max 0 C₀ + max 0 Cn; let B := 1 + (d : ℝ) * ‖L.symm.toContinuousLinearMap‖
  refine ⟨(2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k, by positivity, fun x ↦ ?_⟩
  have hderiv_le : ‖iteratedFDeriv ℝ k
      ((fun y : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords y))) ∘
        (coords (G := Multiplicative (Fin d → ℝ))).symm) (coords x)‖ ≤
      ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ *
        ‖L.toContinuousLinearMap‖ ^ k := by
    rw [hcomp, L.toContinuousLinearMap.iteratedFDeriv_comp_right (φS.smooth ⊤) (coords x) (by simp)]
    simpa [Finset.prod_const, Finset.card_univ] using
      (iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ)
        (L (coords x))).norm_compContinuousLinearMap_le (fun _ ↦ L.toContinuousLinearMap)
  have hhn : homNorm x ≤ (d : ℝ) * ‖L.symm.toContinuousLinearMap‖ * ‖L (coords x)‖ := by
    have hraw : rawHomNorm x = ∑ i : Fin d, |coords x i| := by
      rw [rawHomNorm_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        change |coords x i| ^ ((1 : ℝ)⁻¹) = |coords x i|; simp
    have hinv : rawHomNorm x⁻¹ = rawHomNorm x := by
      rw [rawHomNorm_def, rawHomNorm_def]; exact Finset.sum_congr rfl fun i _ ↦ by
        change |-coords x i| ^ ((1 : ℝ)⁻¹) = |coords x i| ^ ((1 : ℝ)⁻¹); simp
    rw [homNorm_def, hinv, show (rawHomNorm x + rawHomNorm x) / 2 = rawHomNorm x by ring, hraw]
    refine (Finset.sum_le_sum fun i _ ↦ (show |coords x i| ≤ ‖coords x‖ by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (coords x) i).trans
        ((show ‖coords x‖ = ‖L.symm (L (coords x))‖ by simp) ▸
          L.symm.toContinuousLinearMap.le_opNorm _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]; rfl
  have h1x_le : 1 + homNorm x ≤ B * (1 + ‖L (coords x)‖) := by
    have : 0 ≤ (d : ℝ) * ‖L.symm.toContinuousLinearMap‖ := by positivity
    dsimp [B]; nlinarith [norm_nonneg (L (coords x))]
  have hpow_le : (1 + homNorm x) ^ (n : ℝ) ≤ (2 * B) ^ n * (1 + ‖L (coords x)‖ ^ n) := by
    rw [Real.rpow_natCast]
    have h2 : (1 + ‖L (coords x)‖) ^ n ≤ 2 ^ n * (1 + ‖L (coords x)‖ ^ n) := by
      refine (pow_le_pow_left₀ (by positivity)
        (show 1 + ‖L (coords x)‖ ≤ 2 * max 1 ‖L (coords x)‖ by
          linarith [le_max_left 1 ‖L (coords x)‖, le_max_right 1 ‖L (coords x)‖]) n).trans ?_
      rw [mul_pow]; gcongr; rcases le_total 1 ‖L (coords x)‖ with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg (L (coords x))) n]
    have h1 := pow_le_pow_left₀ (by linarith [homNorm_nonneg x]) h1x_le n
    rw [mul_pow] at h1 ⊢; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ B) n]
  have hdecay : (1 + ‖L (coords x)‖ ^ n) *
      ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ K := by
    have h0' : ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ C₀ := by
      have h := hC₀ (L (coords x)); rw [pow_zero, one_mul] at h; exact h
    have hn' : ‖L (coords x)‖ ^ n *
        ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖ ≤ Cn :=
      hCn (L (coords x))
    dsimp [K]; linarith [le_max_right 0 C₀, le_max_right 0 Cn]
  have h1x_pos : 0 < 1 + homNorm x := by linarith [homNorm_nonneg x]
  have hmul : (1 + homNorm x) ^ (n : ℝ) * ‖iteratedFDeriv ℝ k
      ((fun y : Multiplicative (Fin d → ℝ) ↦ φS (WithLp.toLp 2 (coords y))) ∘
        (coords (G := Multiplicative (Fin d → ℝ))).symm) (coords x)‖ ≤
      (2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k :=
    (mul_le_mul hpow_le hderiv_le (norm_nonneg _) (by positivity)).trans
      (by calc _ = (2 * B) ^ n * ((1 + ‖L (coords x)‖ ^ n) *
            ‖iteratedFDeriv ℝ k (φS : EuclideanSpace ℝ (Fin d) → ℂ) (L (coords x))‖) *
            ‖L.toContinuousLinearMap‖ ^ k := by ring
          _ ≤ _ := by gcongr)
  have hexp : (1 + homNorm x) ^ (-((n : ℝ))) ≤ (1 + homNorm x) ^ (-Lexp) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [homNorm_nonneg x])
      (neg_le_neg ((le_max_right 0 Lexp).trans (Nat.le_ceil _)))
  calc ‖iteratedFDeriv ℝ k _ (coords x)‖
    _ = (1 + homNorm x) ^ (-((n : ℝ))) * ((1 + homNorm x) ^ (n : ℝ) *
          ‖iteratedFDeriv ℝ k _ (coords x)‖) := by
        rw [← mul_assoc, ← Real.rpow_add h1x_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ ((2 * B) ^ n * K * ‖L.toContinuousLinearMap‖ ^ k) * (1 + homNorm x) ^ (-Lexp) :=
        ((mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg h1x_pos.le _)).trans
          (mul_le_mul_of_nonneg_right hexp (by positivity))).trans_eq (mul_comm _ _)

/-- **Unconditional (under standard Lean axioms) Euclidean Rockland spectral family**: for `[NeZero
d]`, on
`Multiplicative (Fin d → ℝ)`, Lebesgue Plancherel measure, `euclideanRep d`, and
`euclideanLaplacianSpectral d` form a positive Rockland spectral family of degree $\nu = 2$. -/
theorem isRocklandSpectralFamily_euclidean (d : ℕ) [NeZero d] :
    IsRocklandSpectralFamily (G := Multiplicative (Fin d → ℝ))
      (euclideanPlancherelMeasure d) (euclideanRep d) (euclideanLaplacianSpectral d) 2 := by
  have hzero : ∀ᵐ ξ ∂euclideanPlancherelMeasure d,
      (euclideanLaplacianSpectral d ξ).proj {0} (measurableSet_singleton (0 : ℝ)) = 0 := by
    have hae : ∀ᵐ ξ ∂euclideanPlancherelMeasure d, ξ ≠ 0 := by
      rw [ae_iff]; simp [euclideanPlancherelMeasure]
    filter_upwards [hae] with ξ hξ
    have hpos : 0 < ∑ i : Fin d, (ξ i) ^ 2 :=
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦
        hξ <| funext fun i ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i))
    exact TauCeti.ProjValMeasure.dirac_proj_of_notMem (measurableSet_singleton (0 : ℝ))
      (by simp [hpos.ne'])
  refine ⟨by norm_num, isPlancherelFamily_euclidean d, fun ξ ↦
    TauCeti.ProjValMeasure.dirac_proj_of_notMem measurableSet_Iio (by
      simp only [Set.mem_Iio, not_lt]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    hzero, ?_, ?_⟩
  · intro ξ r _
    refine ⟨r • ξ, LinearIsometryEquiv.refl ℂ ℂ, fun x ↦ ?_, fun s hs ↦ ?_⟩
    · ext; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_refl, id_eq,
        euclideanRep_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((r ^ (1 : ℝ) * coords x i : ℝ) : ℂ) * (ξ i : ℂ) =
        (coords x i : ℂ) * ((r * ξ i : ℝ) : ℂ); rw [Real.rpow_one]; push_cast; ring
    · ext; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_refl, id_eq,
        euclideanLaplacianSpectral]
      have hsum_eq : ∑ i : Fin d, ((r • ξ) i) ^ 2 = r ^ (2 : ℝ) * ∑ i : Fin d, (ξ i) ^ 2 := by
        rw [Real.rpow_two, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_pow]
      by_cases hmem : ∑ i : Fin d, ((r • ξ) i) ^ 2 ∈ s
      · rw [TauCeti.ProjValMeasure.dirac_proj_of_mem _
            (by change r ^ (2 : ℝ) * _ ∈ s; rwa [← hsum_eq]),
          TauCeti.ProjValMeasure.dirac_proj_of_mem hs hmem]
      · rw [TauCeti.ProjValMeasure.dirac_proj_of_notMem _
            (by change r ^ (2 : ℝ) * _ ∉ s; rwa [← hsum_eq]),
          TauCeti.ProjValMeasure.dirac_proj_of_notMem hs hmem]
  · intro m hm_cd hm_supp _
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ (m (‖u‖ ^ 2) : ℂ)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      (Complex.ofRealCLM.contDiff.comp hm_cd).comp (contDiff_norm_sq ℝ)
    have hg_supp : HasCompactSupport g := by
      obtain ⟨R, hR⟩ := hm_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt (max 0 R))) fun u hu ↦ ?_
      have habs : ‖‖u‖ ^ 2‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hR (subset_tsupport m
            (show ‖u‖ ^ 2 ∈ Function.support m from fun h0 ↦ hu (by simp [g, h0])))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at habs
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt (norm_nonneg u) (le_max_left 0 R)).mpr (habs.trans (le_max_right 0 R))
    let gS := hg_supp.toSchwartzMap hg_cd; let φS := 𝓕 gS
    refine ⟨fun x ↦ φS (WithLp.toLp 2 (coords x)), isSmoothRapidDecay_of_schwartz d φS, fun ξ ↦ ?_⟩
    ext
    rw [euclideanLaplacianSpectral, integral_dirac_pvm, smul_apply, ContinuousLinearMap.id_apply,
      boundedBorelOfCompactContinuous_apply, smul_eq_mul, mul_one,
      euclidean_fourier_eq_groupFourierTransform d
        (isSmoothRapidDecay_of_schwartz d φS).integrable ξ,
      show (fun x ↦ φS (WithLp.toLp 2 (coords x))) ∘ euclideanToGroupEquiv d =
        (φS : EuclideanSpace ℝ (Fin d) → ℂ) from rfl,
      show WithLp.toLp 2 (-ξ) = -(WithLp.toLp 2 ξ) from rfl,
      ← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe]
    have hinv : (𝓕⁻ φS) (WithLp.toLp 2 ξ) = g (WithLp.toLp 2 ξ) := by
      rw [FourierTransform.fourierInv_fourier_eq gS]; rfl
    rw [hinv]; simp [g, EuclideanSpace.norm_sq_eq]

/-- **Exact Euclidean equivalence**: on `Multiplicative (Fin d → ℝ)`, the two-sided spectral
Rockland power bound with $\mathcal{R} = -\Delta$ ($\nu = 2$) is equivalent to
$|\widehat{\sigma}(\xi)| \le M \min(\|\xi\|_2^a, \|\xi\|_2^{-a})$ for all $\xi \ne 0$. -/
theorem satisfiesRocklandPowerBound_euclidean_iff (d : ℕ) (ξ : Fin d → ℝ)
    (σ : ComplexMeasure (Multiplicative (Fin d → ℝ))) {a M : ℝ} (hM : 0 ≤ M) :
    (SatisfiesRocklandPowerBound (euclideanLaplacianSpectral d ξ) (a / 2) M
        (measureFourierTransform (euclideanRep d ξ) σ) ∧
      SatisfiesRocklandPowerBound (euclideanLaplacianSpectral d ξ) (-(a / 2)) M
        (measureFourierTransform (euclideanRep d ξ) σ)) ↔
      (ξ ≠ 0 →
        ‖complexIntegral σ (fun x : Multiplicative (Fin d → ℝ) ↦
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin d, (coords x i : ℂ) * (ξ i : ℂ)))‖ ≤
          M * min ((Real.sqrt (∑ i : Fin d, (ξ i) ^ 2)) ^ a)
            ((Real.sqrt (∑ i : Fin d, (ξ i) ^ 2)) ^ (-a))) := by
  let r₀ : ℝ := ∑ i : Fin d, (ξ i) ^ 2
  have hr₀_nn : 0 ≤ r₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA1 : measureFourierTransform (euclideanRep d ξ) σ 1 =
      complexIntegral σ (fun x : Multiplicative (Fin d → ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (coords x i : ℂ) * (ξ i : ℂ))) := by
    rw [measureFourierTransform_apply (isStronglyContinuousUnitary_euclideanRep d ξ)]
    congr 1; ext x; simp only [euclideanRep_apply, mul_one]
    have hinv : ∀ i : Fin d, coords x⁻¹ i = -coords x i := fun _ ↦ rfl
    simp_rw [hinv, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]; congr 1; ring
  have hop_eq : ∀ (α ε R : ℝ) (hε : 0 < ε),
      ‖((euclideanLaplacianSpectral d ξ).integral (truncPow α hε R)).comp
          (measureFourierTransform (euclideanRep d ξ) σ)‖ =
        ‖truncPow α hε R r₀‖ * ‖measureFourierTransform (euclideanRep d ξ) σ 1‖ := fun α ε R hε ↦ by
    rw [euclideanLaplacianSpectral, integral_dirac_pvm, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, norm_smul]
    congr 1; exact le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
        have hsm := (measureFourierTransform (euclideanRep d ξ) σ).map_smul z (1 : ℂ)
        rw [smul_eq_mul, mul_one] at hsm; rw [hsm, smul_eq_mul, norm_mul, mul_comm])
      (by simpa using (measureFourierTransform (euclideanRep d ξ) σ).le_opNorm (1 : ℂ))
  have hsqrt : ∀ s : ℝ, (Real.sqrt r₀) ^ s = r₀ ^ (s / 2) := fun s ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr₀_nn]; congr 1; ring
  have hne_iff : ξ ≠ 0 ↔ 0 < r₀ :=
    ⟨fun hne ↦ hr₀_nn.lt_of_ne' fun h0 ↦ hne <| funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)),
      fun hpos h0 ↦ by subst h0; simp [r₀] at hpos⟩
  constructor
  · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ hne
    have hr₀_pos := hne_iff.mp hne; have hhalf : 0 < r₀ / 2 := half_pos hr₀_pos
    have hb : ∀ α : ℝ, (‖((euclideanLaplacianSpectral d ξ).integral
        (truncPow α hhalf r₀)).comp (measureFourierTransform (euclideanRep d ξ) σ)‖ ≤ M) →
        ‖measureFourierTransform (euclideanRep d ξ) σ 1‖ ≤ M * r₀ ^ (-α) := fun α hα ↦ by
      rw [hop_eq, truncPow_apply_of_mem _ hhalf ⟨by linarith, le_rfl⟩, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr₀_nn _)] at hα
      have hmul := (mul_le_mul_of_nonneg_left hα (Real.rpow_nonneg hr₀_nn (-α))).trans_eq
        (mul_comm _ _)
      rwa [← mul_assoc, ← Real.rpow_add hr₀_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    rw [← hA1, mul_min_of_nonneg _ _ hM, le_min_iff, hsqrt, hsqrt, neg_div]
    exact ⟨by simpa using hb (-(a / 2)) (h2 hhalf), hb (a / 2) (h1 hhalf)⟩
  · intro hbound
    have hstep : ∀ α : ℝ, (0 < r₀ → ‖measureFourierTransform (euclideanRep d ξ) σ 1‖ ≤
        M * r₀ ^ (-α)) → SatisfiesRocklandPowerBound (euclideanLaplacianSpectral d ξ) α M
          (measureFourierTransform (euclideanRep d ξ) σ) := fun α hα ↦
      ⟨hM, fun {ε R} hε ↦ by
        rw [hop_eq]; by_cases hmem : r₀ ∈ Set.Icc ε R
        · have hr₀_pos := hε.trans_le hmem.1
          rw [truncPow_apply_of_mem _ hε hmem, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hr₀_nn _)]
          exact (mul_le_mul_of_nonneg_left (hα hr₀_pos) (Real.rpow_nonneg hr₀_nn _)).trans_eq
            (by rw [mul_left_comm, ← Real.rpow_add hr₀_pos, add_neg_cancel, Real.rpow_zero,
              mul_one])
        · rw [truncPow_apply_of_notMem _ hε hmem, norm_zero, zero_mul]; exact hM⟩
    refine ⟨hstep (a / 2) fun hpos ↦ ?_, hstep (-(a / 2)) fun hpos ↦ ?_⟩
    · have := (hbound (hne_iff.mpr hpos)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM)
      rwa [hsqrt, neg_div, ← hA1] at this
    · have := (hbound (hne_iff.mpr hpos)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM)
      rw [neg_neg]; rwa [hsqrt, ← hA1] at this

/-- On $\mathbb{C}$, every bounded linear operator is scalar multiplication, so a left Rockland
power bound for `euclideanLaplacianSpectral d ξ` automatically implies the same bound for the
adjoint operator. -/
theorem satisfiesRocklandPowerBound_adjoint_euclidean_of_left (d : ℕ) (ξ : Fin d → ℝ)
    {α M : ℝ} {A : ℂ →L[ℂ] ℂ}
    (hA : SatisfiesRocklandPowerBound (euclideanLaplacianSpectral d ξ) α M A) :
    SatisfiesRocklandPowerBound (euclideanLaplacianSpectral d ξ) α M
      (ContinuousLinearMap.adjoint A) := by
  refine ⟨hA.1, fun {ε R} hε ↦ ?_⟩
  have hle := hA.2 (R := R) hε
  rw [euclideanLaplacianSpectral, integral_dirac_pvm, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp, norm_smul] at hle ⊢
  rwa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

/-- Negative witness for `IsStronglyContinuousUnitary`: $x \mapsto e^{x_0} \mathrm{id}$ on
`Multiplicative (Fin 1 → ℝ)` is strongly continuous but not unitary. -/
theorem exists_not_isStronglyContinuousUnitary :
    ∃ π : Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ), ¬ IsStronglyContinuousUnitary π := by
  let π : Multiplicative (Fin 1 → ℝ) →* (ℂ →L[ℂ] ℂ) :=
    { toFun := fun x ↦ (Real.exp (coords x 0) : ℂ) • ContinuousLinearMap.id ℂ ℂ
      map_one' := by ext; change (Real.exp 0 : ℂ) * 1 = 1; simp
      map_mul' := fun x y ↦ by
        ext; simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
          mul_one]; change (Real.exp (coords x 0 + coords y 0) : ℂ) = _
        rw [Real.exp_add, Complex.ofReal_mul] }
  refine ⟨π, fun h ↦ ?_⟩
  let x₁ : Multiplicative (Fin 1 → ℝ) := Multiplicative.ofAdd (fun _ ↦ (1 : ℝ))
  have hadj := DFunLike.congr_fun (h.adjoint_eq x₁) 1
  have hL : (ContinuousLinearMap.adjoint (π x₁)) 1 = (Real.exp 1 : ℂ) := by
    change (ContinuousLinearMap.adjoint ((Real.exp 1 : ℂ) • ContinuousLinearMap.id ℂ ℂ)) 1 = _
    rw [map_smulₛₗ, ContinuousLinearMap.adjoint_id, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, Complex.conj_ofReal]
  exact (by norm_num : (1 : ℝ) ≠ -1) (Real.exp_injective (Complex.ofReal_injective
    (hL.symm.trans (hadj.trans (by change (Real.exp (-1) : ℂ) * 1 = _; rw [mul_one])))))

/-- Negative witness for `IsPlancherelFamily`: the zero measure on `Fin 1 → ℝ` fails Plancherel on
`Multiplicative (Fin 1 → ℝ)`. -/
theorem not_isPlancherelFamily_zero_measure :
    ¬ IsPlancherelFamily (G := Multiplicative (Fin 1 → ℝ))
        (0 : Measure (Fin 1 → ℝ)) (euclideanRep 1) := fun hPl ↦ by
  obtain ⟨⟨f, hf_srd, hf1⟩, _⟩ := exists_isSmoothRapidDecay_multiplicative_pi (d := 1) zero_lt_one
  have hpl := (hPl.2.2 f hf_srd.integrable (hf_srd.memLp 2)).2.2
  rw [integral_zero_measure] at hpl
  have hpos : 0 < ∫ x : Multiplicative (Fin 1 → ℝ), ‖f x‖ ^ 2 ∂haarMeasure _ :=
    (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hf_srd.memLp 2).aestronglyMeasurable).mp
        (hf_srd.memLp 2))).mpr
      (IsOpen.measure_pos (haarMeasure _)
        (isOpen_ne_fun (hf_srd.continuous.norm.pow 2) continuous_const) ⟨1, by simp [hf1]⟩)
  linarith

/-- Negative witness for `IsRocklandSpectralFamily`: negative degree $\nu = -2$. -/
theorem not_isRocklandSpectralFamily_neg_degree :
    ¬ IsRocklandSpectralFamily (G := Multiplicative (Fin 1 → ℝ))
        (euclideanPlancherelMeasure 1) (euclideanRep 1) (euclideanLaplacianSpectral 1) (-2) :=
  fun h ↦ by linarith [h.1]

/-- Sharpness witness for `[NeZero d]` in `isRocklandSpectralFamily_euclidean`: at $d = 0$, the
point-mass measure at $0$ charges the zero eigenvalue, violating Plancherel-a.e. injectivity. -/
theorem not_isRocklandSpectralFamily_euclidean_zero :
    ¬ IsRocklandSpectralFamily (G := Multiplicative (Fin 0 → ℝ))
        (euclideanPlancherelMeasure 0) (euclideanRep 0) (euclideanLaplacianSpectral 0) 2 := by
  intro hR
  have h0 : ∀ᵐ ξ ∂(volume : Measure (Fin 0 → ℝ)),
      (euclideanLaplacianSpectral 0 ξ).proj {0} (measurableSet_singleton (0 : ℝ)) = 0 := hR.2.2.2.1
  have hne : ∀ ξ : Fin 0 → ℝ,
      (euclideanLaplacianSpectral 0 ξ).proj {0} (measurableSet_singleton (0 : ℝ)) ≠ 0 := by
    intro ξ h
    have heq : (euclideanLaplacianSpectral 0 ξ).proj {0} (measurableSet_singleton (0 : ℝ)) =
        ContinuousLinearMap.id ℂ ℂ :=
      TauCeti.ProjValMeasure.dirac_proj_of_mem (measurableSet_singleton (0 : ℝ)) (by simp)
    have := DFunLike.congr_fun (heq.symm.trans h) 1
    simp at this
  have hfalse : ∀ᵐ ξ ∂(volume : Measure (Fin 0 → ℝ)), False :=
    h0.mono fun ξ hξ ↦ hne ξ hξ
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true] at hfalse
  have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) by ext; simp]
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) _ = 1
    rw [Measure.pi_pi]; simp
  rw [huniv] at hfalse
  exact one_ne_zero hfalse

/-- Negative witness for `SatisfiesRocklandPowerBound`: Dirac mass at $1$ fails bound $M = 0$ at
$\xi = (1)$. -/
theorem not_satisfiesRocklandPowerBound_dirac_zero_bound :
    ¬ SatisfiesRocklandPowerBound (euclideanLaplacianSpectral 1 (fun _ ↦ 1)) (1 / 2) 0
        (measureFourierTransform (euclideanRep 1 (fun _ ↦ 1))
          (ofFiniteMeasure (Measure.dirac (1 : Multiplicative (Fin 1 → ℝ))))) := fun h ↦ by
  have h1 := h.2 (ε := 1 / 2) (R := 2) (by norm_num)
  have hval : ((euclideanLaplacianSpectral 1 (fun _ ↦ 1)).integral
      (truncPow (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) 2)).comp
      (measureFourierTransform (euclideanRep 1 (fun _ ↦ 1))
        (ofFiniteMeasure (Measure.dirac (1 : Multiplicative (Fin 1 → ℝ))))) 1 = 1 := by
    rw [ContinuousLinearMap.comp_apply, measureFourierTransform_apply
      (isStronglyContinuousUnitary_euclideanRep 1 _), complexIntegral_ofFiniteMeasure,
      integral_dirac, euclideanLaplacianSpectral, integral_dirac_pvm, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul,
      show (∑ i : Fin 1, ((fun _ : Fin 1 ↦ (1 : ℝ)) i) ^ 2) = 1 by simp,
      truncPow_apply_of_mem _ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]; simp
  have hle := (ContinuousLinearMap.le_opNorm _ (1 : ℂ)).trans
    (by simpa only [norm_one, mul_one] using h1)
  rw [hval, norm_one] at hle; linarith

end EuclideanInstantiation

end HomogeneousGroup
