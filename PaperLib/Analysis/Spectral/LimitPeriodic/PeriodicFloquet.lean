module

public import PaperLib.Analysis.Spectral.LimitPeriodic.PeriodicFloquetBase
public import PaperLib.Analysis.Spectral.Reflectionless.LastDecay

import PaperLib.Analysis.Spectral.JacobiOperator.Cyclicity
import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Periodic Floquet Theory and Purely Absolutely Continuous Spectrum

Floquet–Bloch spectral theory (proved under standard Lean axioms) for $p$-periodic ($1 \le p$)
whole-line discrete Schrödinger operators $H_V = \text{`JacobiOperator.discreteSchrodinger`} \; V$
on $\ell^2(\mathbb{Z}; \mathbb{C})$ (building on
`PaperLib.Analysis.Spectral.LimitPeriodic.PeriodicFloquetBase`):

- Chambers' band-spectrum characterization
  $\mathrm{Spec}_{\mathbb{R}}(H_V) = \{E \in \mathbb{R} : |\Delta_p(E)| \le 2\}$.
- Uniform Poisson smoothing and Stieltjes interval bounds on compact subsets of band interiors.
- Global pure absolute continuity
  (`isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_univ_of_periodic`,
  `absolutelyContinuousSubspace_schrodingerSpectralPVM_eq_top_of_periodic`), and concrete
  free-Laplacian ($p = 1$) and gapped alternating ($p = 2$) witnesses.

## Main declarations

- `JacobiOperator.exists_poissonSmooth_le_and_measure_Ioo_le_of_subset_bandInterior`,
  `JacobiOperator.spectrum_real_discreteSchrodinger_eq_of_periodic`,
  `JacobiOperator.schrodingerScalarMeasure_absolutelyContinuous_volume_of_periodic`,
  `JacobiOperator.isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_univ_of_periodic`,
  `JacobiOperator.absolutelyContinuousSubspace_schrodingerSpectralPVM_eq_top_of_periodic`
- `JacobiOperator.absolutelyContinuousSubspace_and_spectrum_discreteSchrodinger_zero`,
  `JacobiOperator.alternatingPotential`,
  `JacobiOperator.zero_notMem_spectrum_alternatingPotential_and_purelyAC`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped ENNReal InnerProductSpace

namespace JacobiOperator

open PaperLib.JacobiOperator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ℓ²ℤ" => lp (fun _ : ℤ ↦ ℂ) 2
local notation "ℓ∞ℤ" => lp (fun _ : ℤ ↦ ℝ) ⊤

/-! ### 1. Resolvent Transform, Band Interiors, and Spectral Gaps -/

private lemma inner_neg_resolvent_eq_resolventTransform (V : ℓ∞ℤ) {z : ℂ} (hz : z.im ≠ 0)
    (ψ : ℓ²ℤ) :
    ⟪ψ, (-resolvent (discreteSchrodinger V) z) ψ⟫_ℂ =
      MeasureTheory.resolventTransform (schrodingerScalarMeasure V ψ) z := by
  rw [discreteSchrodinger_def]
  let T := jacobiOperator 1 V
  have hT : IsSelfAdjoint T := isSelfAdjoint_jacobiOperator 1 V
  have := hT.isStarNormal
  have hnotMem : z ∉ spectrum ℂ T := fun hm ↦
    hz (by simpa using congrArg Complex.im (hT.mem_spectrum_eq_re hm))
  have hne : ∀ w ∈ spectrum ℂ T, w - z ≠ 0 := fun w hw h0 ↦ hnotMem (sub_eq_zero.mp h0 ▸ hw)
  have hcont_sub : ContinuousOn (fun w : ℂ ↦ w - z) (spectrum ℂ T) :=
    continuousOn_id.sub continuousOn_const
  have hcont_inv : ContinuousOn (fun w : ℂ ↦ (w - z)⁻¹) (spectrum ℂ T) := hcont_sub.inv₀ hne
  have hcfc : -resolvent T z = cfc (fun w : ℂ ↦ (w - z)⁻¹) T := by
    have hu : IsUnit (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - T) := spectrum.notMem_iff.mp hnotMem
    have hmul_sub : (-resolvent T z) * (T - z • ContinuousLinearMap.id ℂ ℓ²ℤ) = 1 := by
      rw [resolvent, neg_mul,
        show T - z • ContinuousLinearMap.id ℂ ℓ²ℤ = -(algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - T) by
          rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def, neg_sub],
        mul_neg, neg_neg]
      exact Ring.inverse_mul_cancel _ hu
    have hlin : cfc (fun w : ℂ ↦ w - z) T = T - z • ContinuousLinearMap.id ℂ ℓ²ℤ := by
      rw [cfc_sub (f := fun w : ℂ ↦ w) (g := fun _ : ℂ ↦ z) (a := T) continuousOn_id
        continuousOn_const, cfc_id' ℂ T, cfc_const z T, Algebra.algebraMap_eq_smul_one,
        ContinuousLinearMap.one_def]
    have hprod : (T - z • ContinuousLinearMap.id ℂ ℓ²ℤ) * cfc (fun w : ℂ ↦ (w - z)⁻¹) T = 1 := by
      rw [← hlin, ← cfc_mul (f := fun w : ℂ ↦ w - z) (g := fun w : ℂ ↦ (w - z)⁻¹) (a := T)
        hcont_sub hcont_inv]
      rw [cfc_congr (fun w hw ↦ mul_inv_cancel₀ (hne w hw)), cfc_const (1 : ℂ) T, map_one]
    calc -resolvent T z = (-resolvent T z) * 1 := (mul_one _).symm
      _ = (-resolvent T z) *
            ((T - z • ContinuousLinearMap.id ℂ ℓ²ℤ) * cfc (fun w : ℂ ↦ (w - z)⁻¹) T) := by
          rw [hprod]
      _ = ((-resolvent T z) * (T - z • ContinuousLinearMap.id ℂ ℓ²ℤ)) *
            cfc (fun w : ℂ ↦ (w - z)⁻¹) T := (mul_assoc _ _ _).symm
      _ = cfc (fun w : ℂ ↦ (w - z)⁻¹) T := by rw [hmul_sub, one_mul]
  have hmeas_eq : schrodingerScalarMeasure V ψ =
      Measure.map (fun w : spectrum ℂ T ↦ (w : ℂ).re) (T.diagMeasure ψ) := by
    rw [schrodingerScalarMeasure_def, jacobiScalarMeasure_def, jacobiSpectralPVM_def]
    exact T.realSpectralPVM_diag hT ψ
  have hcont_r : Continuous (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t h0 ↦
      hz (by simpa using (congrArg Complex.im (sub_eq_zero.mp h0)).symm)
  have hκ : Measurable (fun w : spectrum ℂ T ↦ (w : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtype_coe
  rw [MeasureTheory.resolventTransform_apply, hmeas_eq,
    show (fun x : ℝ ↦ resolvent (R := ℝ) z x) = fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ from
      funext fun x ↦ by simp [resolvent, Ring.inverse_eq_inv'],
    integral_map hκ.aemeasurable hcont_r.aestronglyMeasurable]
  have hcongr : (fun w : spectrum ℂ T ↦ (((w : ℂ).re : ℂ) - z)⁻¹) =
      fun w : spectrum ℂ T ↦ ((w : ℂ) - z)⁻¹ := by ext w; rw [← hT.mem_spectrum_eq_re w.2]
  rw [hcongr, T.integral_diagMeasure_eq_inner_cfc ψ (fun w : ℂ ↦ (w - z)⁻¹) hcont_inv, ← hcfc]

private lemma poissonSmooth_schrodinger_eq_im_resolvent (V : ℓ∞ℤ) (ψ : ℓ²ℤ) (E : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    Reflectionless.poissonSmooth (schrodingerScalarMeasure V ψ) ε E =
      Real.pi⁻¹ *
        (⟪ψ, (-resolvent (discreteSchrodinger V) ((E : ℂ) + (ε : ℂ) * Complex.I)) ψ⟫_ℂ).im := by
  have hz : ((E : ℂ) + (ε : ℂ) * Complex.I).im ≠ 0 := by simp [hε.ne']
  rw [inner_neg_resolvent_eq_resolventTransform V hz ψ, MeasureTheory.im_resolventTransform,
    Reflectionless.poissonSmooth_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [Reflectionless.poissonKernel_def, show (E - t) ^ 2 = (t - E) ^ 2 by ring]

private lemma im_resolventTransform_eq_pi_mul_poissonSmooth (μ : Measure ℝ) [IsFiniteMeasure μ]
    (x η : ℝ) :
    (MeasureTheory.resolventTransform μ ((x : ℂ) + (η : ℂ) * Complex.I)).im =
      Real.pi * Reflectionless.poissonSmooth μ η x := by
  rw [MeasureTheory.im_resolventTransform, Reflectionless.poissonSmooth_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [Reflectionless.poissonKernel_def, show (x - t) ^ 2 = (t - x) ^ 2 by ring, Real.pi_ne_zero]

private lemma schrodingerScalarMeasure_single_one_eq_translate (V : ℓ∞ℤ) :
    schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) (1 : ℂ)) =
      schrodingerScalarMeasure (translatePotential 1 V) (lp.single 2 (0 : ℤ) (1 : ℂ)) := by
  refine MeasureTheory.Measure.ext_of_resolventTransform fun z hz ↦ ?_
  rw [← inner_neg_resolvent_eq_resolventTransform V hz.ne',
    ← inner_neg_resolvent_eq_resolventTransform (translatePotential 1 V) hz.ne']
  let S := bilateralShift.toLinearIsometry.toContinuousLinearMap
  have hcov : discreteSchrodinger (translatePotential 1 V) ∘L S = S ∘L discreteSchrodinger V := by
    simpa [S] using discreteSchrodinger_translatePotential_comp_shift 1 V
  have hcov_sub :
      (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger (translatePotential 1 V)) * S =
        S * (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) := by
    ext ψ n
    have h1 := congr($hcov ψ n)
    simp only [ContinuousLinearMap.comp_apply] at h1
    change z * S ψ n - discreteSchrodinger (translatePotential 1 V) (S ψ) n =
      S (z • ψ - discreteSchrodinger V ψ) n
    rw [map_sub, map_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      h1]
  have hnotMem : ∀ W : ℓ∞ℤ, z ∉ spectrum ℂ (discreteSchrodinger W) := fun W hm ↦ by
    have hT : IsSelfAdjoint (discreteSchrodinger W) := by
      rw [discreteSchrodinger_def]; exact isSelfAdjoint_jacobiOperator 1 W
    exact hz.ne' (by simpa using congrArg Complex.im (hT.mem_spectrum_eq_re hm))
  have huV := spectrum.notMem_iff.mp (hnotMem V)
  have huTV := spectrum.notMem_iff.mp (hnotMem (translatePotential 1 V))
  have hres_comm : resolvent (discreteSchrodinger (translatePotential 1 V)) z * S =
      S * resolvent (discreteSchrodinger V) z := by
    have hR1 : (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) *
        resolvent (discreteSchrodinger V) z = 1 := by
      rw [resolvent]; exact Ring.mul_inverse_cancel _ huV
    have hL1 : resolvent (discreteSchrodinger (translatePotential 1 V)) z *
        (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger (translatePotential 1 V)) = 1 := by
      rw [resolvent]; exact Ring.inverse_mul_cancel _ huTV
    calc resolvent (discreteSchrodinger (translatePotential 1 V)) z * S
        = resolvent (discreteSchrodinger (translatePotential 1 V)) z * (S * 1) := by rw [mul_one]
      _ = resolvent (discreteSchrodinger (translatePotential 1 V)) z *
            (S * ((algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger V) *
              resolvent (discreteSchrodinger V) z)) := by rw [hR1]
      _ = (resolvent (discreteSchrodinger (translatePotential 1 V)) z *
            (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) z - discreteSchrodinger (translatePotential 1 V))) *
            (S * resolvent (discreteSchrodinger V) z) := by
          rw [← mul_assoc S, ← hcov_sub, mul_assoc, mul_assoc]
      _ = S * resolvent (discreteSchrodinger V) z := by rw [hL1, one_mul]
  have hSδ1 : S (lp.single 2 (1 : ℤ) (1 : ℂ)) = lp.single 2 (0 : ℤ) (1 : ℂ) := by
    ext n
    change bilateralShift (lp.single 2 (1 : ℤ) (1 : ℂ)) n = _
    rw [bilateralShift_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [lp.single_apply, hn, show n + 1 ≠ 1 by omega]
  rw [← hSδ1, neg_apply, neg_apply, inner_neg_right, inner_neg_right]
  congr 1
  have happly : resolvent (discreteSchrodinger (translatePotential 1 V)) z
      (S (lp.single 2 (1 : ℤ) (1 : ℂ))) =
      S (resolvent (discreteSchrodinger V) z (lp.single 2 (1 : ℤ) (1 : ℂ))) := by
    simpa [ContinuousLinearMap.mul_def] using congr($hres_comm (lp.single 2 (1 : ℤ) (1 : ℂ)))
  rw [happly]
  exact (bilateralShift.inner_map_map (lp.single 2 (1 : ℤ) (1 : ℂ))
    (resolvent (discreteSchrodinger V) z (lp.single 2 (1 : ℤ) (1 : ℂ)))).symm

private lemma exists_poissonSmooth_bound_of_disc_ne_four {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {a b : ℝ}
    (hne4 : ∀ E ∈ Icc a b, (floquetDiscriminant p V).eval E ^ 2 - 4 ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ E ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) 1,
      |Reflectionless.poissonSmooth (schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)) ε E| ≤
        K := by
  let μ₀ := schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)
  let rect : Set ℂ := Icc a b ×ℂ Icc (0 : ℝ) 1
  have hrect_comp : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  let P_num : ℂ → ℂ := fun z ↦ Polynomial.aeval z (transferProdPoly V p 0 1)
  let P_den : ℂ → ℂ := fun z ↦ Polynomial.aeval z (floquetDiscriminant p V) ^ 2 - 4
  have hP_num_cont : Continuous P_num := by
    have heq : P_num = fun z ↦
        (Polynomial.map (algebraMap ℝ ℂ) (transferProdPoly V p 0 1)).eval z :=
      funext fun z ↦ by simp [P_num, Polynomial.eval_map_algebraMap]
    rw [heq]; exact (Polynomial.map (algebraMap ℝ ℂ) (transferProdPoly V p 0 1)).continuous
  have hP_den_cont : Continuous P_den := by
    have heq : P_den = fun z ↦
        (Polynomial.map (algebraMap ℝ ℂ) (floquetDiscriminant p V)).eval z ^ 2 - 4 :=
      funext fun z ↦ by simp [P_den, Polynomial.eval_map_algebraMap]
    rw [heq]
    exact (((Polynomial.map (algebraMap ℝ ℂ) (floquetDiscriminant p V)).continuous).pow 2).sub
      continuous_const
  have hden_ne : ∀ z ∈ rect, P_den z ≠ 0 := fun z hz ↦ by
    rcases eq_or_ne z.im 0 with him0 | him_ne
    · have hzR : z = Complex.ofReal z.re := Complex.ext rfl (by simp [him0])
      have hval : P_den z = Complex.ofReal ((floquetDiscriminant p V).eval z.re ^ 2 - 4) := by
        dsimp only [P_den]; rw [hzR, aeval_floquetDiscriminant, ← coe_eval_floquetDiscriminant]
        push_cast; rfl
      rw [hval, ne_eq, Complex.ofReal_eq_zero]
      exact hne4 z.re hz.1
    · obtain ⟨μ, ⟨_, hμ_root⟩, _⟩ := exists_contracting_floquet_eigenvalue hV him_ne
      have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_root
      have htr : Polynomial.aeval z (floquetDiscriminant p V) = μ + μ⁻¹ := by
        rw [aeval_floquetDiscriminant]
        have h1 : (transferProd 1 V z p).trace * μ = μ ^ 2 + 1 := by linear_combination -hμ_root
        calc (transferProd 1 V z p).trace = ((transferProd 1 V z p).trace * μ) * μ⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hμ_ne, mul_one]
          _ = (μ ^ 2 + 1) * μ⁻¹ := by rw [h1]
          _ = μ + μ⁻¹ := by field_simp [hμ_ne]
      have hdiff_sq : P_den z = (μ⁻¹ - μ) ^ 2 := by
        dsimp only [P_den]; rw [htr]
        have : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ_ne
        linear_combination 4 * this
      rw [hdiff_sq]
      refine pow_ne_zero 2 (sub_ne_zero.mpr fun heq ↦ ?_)
      have h1 : μ * μ = 1 := by
        calc μ * μ = μ * μ⁻¹ := by conv_rhs => rw [heq]
          _ = 1 := mul_inv_cancel₀ hμ_ne
      have hnorm : ‖μ‖ * ‖μ‖ = 1 := by rw [← norm_mul, h1, norm_one]
      nlinarith [norm_nonneg μ]
  let g : ℂ → ℝ := fun z ↦ Real.pi⁻¹ * (‖P_num z‖ / Real.sqrt ‖P_den z‖)
  have hg_cont : ContinuousOn g rect :=
    continuousOn_const.mul (hP_num_cont.norm.continuousOn.div
      (Real.continuous_sqrt.comp hP_den_cont.norm).continuousOn fun z hz ↦
        (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hden_ne z hz))).ne')
  obtain ⟨M₀, hM₀⟩ := hrect_comp.exists_bound_of_continuousOn hg_cont
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun E hE ε hε ↦ ?_⟩
  let z : ℂ := (E : ℂ) + (ε : ℂ) * Complex.I
  have hz_ne : z.im ≠ 0 := by simp [z, hε.1.ne']
  have hz_mem : z ∈ rect := ⟨by simpa [z] using hE, by simpa [z] using ⟨hε.1.le, hε.2⟩⟩
  obtain ⟨μ, ⟨hμ_lt, hμ_root⟩, _⟩ := exists_contracting_floquet_eigenvalue hV hz_ne
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_root
  have hres := inner_single_zero_resolvent_discreteSchrodinger_of_periodic hV hz_ne hμ_lt hμ_root
  have htr : Polynomial.aeval z (floquetDiscriminant p V) = μ + μ⁻¹ := by
    rw [aeval_floquetDiscriminant]
    have h1 : (transferProd 1 V z p).trace * μ = μ ^ 2 + 1 := by linear_combination -hμ_root
    calc (transferProd 1 V z p).trace = ((transferProd 1 V z p).trace * μ) * μ⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hμ_ne, mul_one]
      _ = (μ ^ 2 + 1) * μ⁻¹ := by rw [h1]
      _ = μ + μ⁻¹ := by field_simp [hμ_ne]
  have hden_norm : ‖μ⁻¹ - μ‖ = Real.sqrt ‖P_den z‖ := by
    have hdiff_sq : P_den z = (μ⁻¹ - μ) ^ 2 := by
      dsimp only [P_den]; rw [htr]
      have : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ_ne
      linear_combination 4 * this
    rw [hdiff_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hPnum_eq : P_num z = transferProd 1 V z p 0 1 := aeval_transferProdPoly V p z 0 1
  have hle_g : |Reflectionless.poissonSmooth μ₀ ε E| ≤ g z := by
    rw [poissonSmooth_schrodinger_eq_im_resolvent V _ E hε.1, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    change Real.pi⁻¹ * |(⟪lp.single 2 (0 : ℤ) (1 : ℂ),
      (-resolvent (discreteSchrodinger V) z) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ).im| ≤ g z
    rw [hres]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    calc |(transferProd 1 V z p 0 1 / (μ⁻¹ - μ)).im|
        ≤ ‖transferProd 1 V z p 0 1 / (μ⁻¹ - μ)‖ := Complex.abs_im_le_norm _
      _ = ‖P_num z‖ / Real.sqrt ‖P_den z‖ := by rw [norm_div, hPnum_eq, hden_norm]
  exact (hle_g.trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ z hz_mem))).trans
    (le_max_left _ _)

/-- Uniform Poisson smoothing and Stieltjes interval-measure bounds on compact subsets of the
band interior $\{E \in \mathbb{R} : |\Delta_p(E; V)| < 2\}$. -/
theorem exists_poissonSmooth_le_and_measure_Ioo_le_of_subset_bandInterior {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {a b : ℝ}
    (hsub : Icc a b ⊆ {E : ℝ | |(floquetDiscriminant p V).eval E| < 2}) :
    ∃ K : ℝ, 0 < K ∧
      (∀ E ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) 1,
        Reflectionless.poissonSmooth (schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)) ε E ≤
          K) ∧
      (∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
        (schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) (Ioo c d)).toReal ≤ K * (d - c)) := by
  let μ₀ := schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)
  obtain ⟨K, hK_pos, hpoiss_abs⟩ := exists_poissonSmooth_bound_of_disc_ne_four hV fun E hE ↦ by
    have hlt2 : |(floquetDiscriminant p V).eval E| < 2 := hsub hE
    have hsq : (floquetDiscriminant p V).eval E ^ 2 < 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((floquetDiscriminant p V).eval E)]
    linarith
  have hpoiss_le : ∀ E ∈ Icc a b, ∀ ε ∈ Ioc (0 : ℝ) 1,
      Reflectionless.poissonSmooth μ₀ ε E ≤ K := fun E hE ε hε ↦
    (le_abs_self _).trans (hpoiss_abs E hE ε hε)
  refine ⟨K, hK_pos, hpoiss_le, fun c d hac hcd hdb ↦ ?_⟩
  have hstieltjes := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ₀) hcd
  have hbound_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      Real.pi⁻¹ * ∫ x in c..d,
        (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤
        K * (d - c) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
    have hcont_im : Continuous (fun x : ℝ ↦
        (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im) := by
      simp_rw [im_resolventTransform_eq_pi_mul_poissonSmooth]
      exact continuous_const.mul (Reflectionless.continuous_poissonSmooth μ₀ hη.1)
    have hint_le : ∫ x in c..d,
        (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im ≤
        ∫ _ in c..d, Real.pi * K := by
      refine intervalIntegral.integral_mono_on hcd.le (hcont_im.intervalIntegrable c d)
        intervalIntegrable_const fun x hx ↦ ?_
      rw [im_resolventTransform_eq_pi_mul_poissonSmooth]
      exact mul_le_mul_of_nonneg_left (hpoiss_le x ⟨hac.trans hx.1, hx.2.trans hdb⟩ η
        ⟨hη.1, hη.2.le⟩) Real.pi_pos.le
    calc Real.pi⁻¹ * ∫ x in c..d,
            (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im
        ≤ Real.pi⁻¹ * ∫ _ in c..d, Real.pi * K :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.pi_pos.le)
      _ = K * (d - c) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [Real.pi_ne_zero]
  have hlim_le : μ₀.real (Ioo c d) + (μ₀.real {c} + μ₀.real {d}) / 2 ≤ K * (d - c) :=
    le_of_tendsto hstieltjes hbound_ev
  have hc0 : μ₀.real {c} = 0 := by
    simp [Measure.real_def, μ₀, schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV]
  have hd0 : μ₀.real {d} = 0 := by
    simp [Measure.real_def, μ₀, schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV]
  rw [hc0, hd0, add_zero, zero_div, add_zero, Measure.real_def] at hlim_le
  exact hlim_le

private lemma measure_Ioo_eq_zero_of_subset_gap {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) {c d : ℝ} (hcd : c < d)
    (hsub : Icc c d ⊆ {E : ℝ | 2 < |(floquetDiscriminant p V).eval E|}) :
    schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1) (Ioo c d) = 0 := by
  let μ₀ := schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) 1)
  obtain ⟨K, _, hpoiss_abs⟩ := exists_poissonSmooth_bound_of_disc_ne_four hV fun E hE ↦ by
    have hgt : 2 < |(floquetDiscriminant p V).eval E| := hsub hE
    have hsq : 4 < (floquetDiscriminant p V).eval E ^ 2 := by rw [← sq_abs]; nlinarith
    linarith
  have hpt_lim : ∀ x ∈ Icc c d,
      Tendsto (fun η : ℝ ↦ Reflectionless.poissonSmooth μ₀ η x) (𝓝[>] 0) (𝓝 0) := fun x hx ↦ by
    let Rx : ℝ := (floquetDiscriminant p V).eval x ^ 2 - 4
    have hRx_pos : 0 < Rx := by
      have hgt : 2 < |(floquetDiscriminant p V).eval x| := hsub hx
      have hsq : 4 < (floquetDiscriminant p V).eval x ^ 2 := by rw [← sq_abs]; nlinarith
      dsimp only [Rx]; linarith
    let Qx : ℝ := (transferProdPoly V p 0 1).eval x
    let zf : ℝ → ℂ := fun η ↦ (x : ℂ) + (η : ℂ) * Complex.I
    have hzf_lim : Tendsto zf (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have h0 : Tendsto (fun η : ℝ ↦ (x : ℂ) + (η : ℂ) * Complex.I) (𝓝 0)
          (𝓝 ((x : ℂ) + (0 : ℂ) * Complex.I)) :=
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul tendsto_const_nhds)
      simpa using h0.mono_left nhdsWithin_le_nhds
    let P_num : ℂ → ℂ := fun z ↦ Polynomial.aeval z (transferProdPoly V p 0 1)
    let P_den : ℂ → ℂ := fun z ↦ Polynomial.aeval z (floquetDiscriminant p V) ^ 2 - 4
    have hP_num_lim : Tendsto (fun η ↦ P_num (zf η)) (𝓝[>] 0) (𝓝 (Qx : ℂ)) := by
      have hcont : Continuous P_num := by
        have heq : P_num = fun z ↦
            (Polynomial.map (algebraMap ℝ ℂ) (transferProdPoly V p 0 1)).eval z :=
          funext fun z ↦ by simp [P_num, Polynomial.eval_map_algebraMap]
        rw [heq]; exact (Polynomial.map (algebraMap ℝ ℂ) (transferProdPoly V p 0 1)).continuous
      have hval : P_num (x : ℂ) = (Qx : ℂ) :=
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x _
      rw [← hval]; exact (hcont.tendsto _).comp hzf_lim
    have hP_den_lim : Tendsto (fun η ↦ P_den (zf η)) (𝓝[>] 0) (𝓝 (Rx : ℂ)) := by
      have hcont : Continuous P_den := by
        have heq : P_den = fun z ↦
            (Polynomial.map (algebraMap ℝ ℂ) (floquetDiscriminant p V)).eval z ^ 2 - 4 :=
          funext fun z ↦ by simp [P_den, Polynomial.eval_map_algebraMap]
        rw [heq]
        exact (((Polynomial.map (algebraMap ℝ ℂ) (floquetDiscriminant p V)).continuous).pow 2).sub
          continuous_const
      have hval : P_den (x : ℂ) = (Rx : ℂ) := by
        dsimp only [P_den, Rx]
        have hev : Polynomial.aeval (algebraMap ℝ ℂ x) (floquetDiscriminant p V) =
            algebraMap ℝ ℂ ((floquetDiscriminant p V).eval x) :=
          Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval x (floquetDiscriminant p V)
        change Polynomial.aeval (algebraMap ℝ ℂ x) (floquetDiscriminant p V) ^ 2 - 4 = _
        rw [hev]; push_cast; rfl
      rw [← hval]; exact (hcont.tendsto _).comp hzf_lim
    have hre_den_ev : ∀ᶠ η : ℝ in 𝓝[>] 0, Rx / 2 < (P_den (zf η)).re :=
      ((Complex.continuous_re.tendsto _).comp hP_den_lim).eventually
        (Ioi_mem_nhds (by simp [hRx_pos]))
    have him_den_lim : Tendsto (fun η : ℝ ↦ |(P_den (zf η)).im|) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (Complex.continuous_im.tendsto (Rx : ℂ)).comp hP_den_lim
      rw [Complex.ofReal_im] at h1
      simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp h1
    have him_num_lim : Tendsto (fun η : ℝ ↦ |(P_num (zf η)).im|) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (Complex.continuous_im.tendsto (Qx : ℂ)).comp hP_num_lim
      rw [Complex.ofReal_im] at h1
      simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp h1
    have hnorm_num_lim : Tendsto (fun η : ℝ ↦ ‖P_num (zf η)‖) (𝓝[>] 0) (𝓝 |(Qx : ℝ)|) := by
      simpa [Complex.norm_real, Function.comp_def] using
        (continuous_norm.tendsto (Qx : ℂ)).comp hP_num_lim
    have hnorm_den_lim : Tendsto (fun η : ℝ ↦ ‖P_den (zf η)‖) (𝓝[>] 0) (𝓝 Rx) := by
      simpa [Complex.norm_real, abs_of_pos hRx_pos, Function.comp_def] using
        (continuous_norm.tendsto (Rx : ℂ)).comp hP_den_lim
    let B_fn : ℝ → ℝ := fun η ↦ Real.pi⁻¹ *
      ((|(P_num (zf η)).im| * Real.sqrt ‖P_den (zf η)‖ +
        ‖P_num (zf η)‖ * (|(P_den (zf η)).im| / Real.sqrt (2 * Rx))) / ‖P_den (zf η)‖)
    have hB_lim : Tendsto B_fn (𝓝[>] 0) (𝓝 0) := by
      have hsub := ((him_num_lim.mul ((Real.continuous_sqrt.tendsto Rx).comp hnorm_den_lim)).add
        (hnorm_num_lim.mul (him_den_lim.div_const (Real.sqrt (2 * Rx))))).div
        hnorm_den_lim hRx_pos.ne'
      have hB' : Tendsto B_fn (𝓝[>] 0) (𝓝 (Real.pi⁻¹ *
          ((0 * Real.sqrt Rx + |Qx| * (0 / Real.sqrt (2 * Rx))) / Rx))) :=
        tendsto_const_nhds.mul hsub
      simpa using hB'
    refine squeeze_zero' ?_ ?_ hB_lim
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact Reflectionless.poissonSmooth_nonneg μ₀ hη.le x
    · filter_upwards [self_mem_nhdsWithin, hre_den_ev] with η (hη : 0 < η) hre_gt
      let z : ℂ := zf η
      have hz_ne : z.im ≠ 0 := by simp [z, zf, hη.ne']
      obtain ⟨μ, ⟨hμ_lt, hμ_root⟩, _⟩ := exists_contracting_floquet_eigenvalue hV hz_ne
      have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_root
      have hres :=
        inner_single_zero_resolvent_discreteSchrodinger_of_periodic hV hz_ne hμ_lt hμ_root
      let δ : ℂ := μ⁻¹ - μ
      have htr : Polynomial.aeval z (floquetDiscriminant p V) = μ + μ⁻¹ := by
        rw [aeval_floquetDiscriminant]
        have h1 : (transferProd 1 V z p).trace * μ = μ ^ 2 + 1 := by linear_combination -hμ_root
        calc (transferProd 1 V z p).trace = ((transferProd 1 V z p).trace * μ) * μ⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hμ_ne, mul_one]
          _ = (μ ^ 2 + 1) * μ⁻¹ := by rw [h1]
          _ = μ + μ⁻¹ := by field_simp [hμ_ne]
      have hδ_sq : δ ^ 2 = P_den z := by
        dsimp only [δ, P_den]; rw [htr]
        have : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ_ne
        linear_combination -4 * this
      have hnormSq_δ : Complex.normSq δ = ‖P_den z‖ := by
        rw [Complex.normSq_eq_norm_sq, ← norm_pow, hδ_sq]
      have hnorm_δ : ‖δ‖ = Real.sqrt ‖P_den z‖ := by
        rw [← Real.sqrt_sq (norm_nonneg δ), ← Complex.normSq_eq_norm_sq, hnormSq_δ]
      have hre_sq : (P_den z).re = δ.re ^ 2 - δ.im ^ 2 := by
        rw [← hδ_sq, sq, Complex.mul_re]; ring
      have him_sq : (P_den z).im = 2 * δ.re * δ.im := by
        rw [← hδ_sq, sq, Complex.mul_im]; ring
      have hδ_re_lb : Real.sqrt (2 * Rx) ≤ |2 * δ.re| := by
        have hsq_lb : 2 * Rx ≤ (2 * δ.re) ^ 2 := by
          have : Rx / 2 < δ.re ^ 2 - δ.im ^ 2 := by rwa [← hre_sq]
          nlinarith [sq_nonneg δ.im]
        calc Real.sqrt (2 * Rx) ≤ Real.sqrt ((2 * δ.re) ^ 2) := Real.sqrt_le_sqrt hsq_lb
          _ = |2 * δ.re| := Real.sqrt_sq_eq_abs _
      have hδ_im_ub : |δ.im| ≤ |(P_den z).im| / Real.sqrt (2 * Rx) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        calc |δ.im| * Real.sqrt (2 * Rx)
            ≤ |δ.im| * |2 * δ.re| := mul_le_mul_of_nonneg_left hδ_re_lb (abs_nonneg _)
          _ = |(P_den z).im| := by
              rw [him_sq, abs_mul, abs_mul, abs_mul]
              ring
      have hden_pos : 0 < ‖P_den z‖ :=
        lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have hPnum_eq : transferProd 1 V z p 0 1 = P_num z := (aeval_transferProdPoly V p z 0 1).symm
      rw [poissonSmooth_schrodinger_eq_im_resolvent V _ x hη]
      change Real.pi⁻¹ * (⟪lp.single 2 (0 : ℤ) (1 : ℂ),
        (-resolvent (discreteSchrodinger V) z) (lp.single 2 (0 : ℤ) (1 : ℂ))⟫_ℂ).im ≤ B_fn η
      rw [hres, hPnum_eq]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      change (P_num z / δ).im ≤ _
      rw [Complex.div_im, hnormSq_δ, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      calc (P_num z).im * δ.re - (P_num z).re * δ.im
          ≤ |(P_num z).im * δ.re - (P_num z).re * δ.im| := le_abs_self _
        _ ≤ |(P_num z).im * δ.re| + |(P_num z).re * δ.im| := abs_sub _ _
        _ = |(P_num z).im| * |δ.re| + |(P_num z).re| * |δ.im| := by rw [abs_mul, abs_mul]
        _ ≤ |(P_num z).im| * Real.sqrt ‖P_den z‖ +
              ‖P_num z‖ * (|(P_den z).im| / Real.sqrt (2 * Rx)) := by
            gcongr
            · exact (Complex.abs_re_le_norm δ).trans_eq hnorm_δ
            · exact Complex.abs_re_le_norm _
  have hint_zero : Tendsto
      (fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in c..d,
        (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im)
      (𝓝[>] 0) (𝓝 0) := by
    have hcongr : (fun η : ℝ ↦ ∫ x in c..d, Reflectionless.poissonSmooth μ₀ η x) =ᶠ[𝓝[>] 0]
        fun η : ℝ ↦ Real.pi⁻¹ * ∫ x in c..d,
          (MeasureTheory.resolventTransform μ₀ ((x : ℂ) + (η : ℂ) * Complex.I)).im := by
      filter_upwards [self_mem_nhdsWithin] with η _
      simp_rw [im_resolventTransform_eq_pi_mul_poissonSmooth,
        intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    refine Tendsto.congr' hcongr ?_
    have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := c) (b := d) (F := fun η x ↦ Reflectionless.poissonSmooth μ₀ η x)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun _ ↦ K) (l := 𝓝[>] 0)
      (by filter_upwards [self_mem_nhdsWithin] with η hη
          exact (Reflectionless.continuous_poissonSmooth μ₀
            (Set.mem_Ioi.mp hη)).aestronglyMeasurable)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with η hη
          refine ae_of_all _ fun x hx ↦ ?_
          rw [uIoc_of_le hcd.le] at hx
          rw [Real.norm_eq_abs]
          exact hpoiss_abs x ⟨hx.1.le, hx.2⟩ η ⟨hη.1, hη.2.le⟩)
      intervalIntegrable_const
      (ae_of_all _ fun x hx ↦ by
        rw [uIoc_of_le hcd.le] at hx
        exact hpt_lim x ⟨hx.1.le, hx.2⟩)
    simpa only [intervalIntegral.integral_zero] using hdom
  have hstieltjes := MeasureTheory.tendsto_intervalIntegral_im_resolventTransform (μ := μ₀) hcd
  have hlim_eq := tendsto_nhds_unique hstieltjes hint_zero
  have hc0 : μ₀.real {c} = 0 := by
    simp [Measure.real_def, μ₀, schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV]
  have hd0 : μ₀.real {d} = 0 := by
    simp [Measure.real_def, μ₀, schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV]
  rw [hc0, hd0, add_zero, zero_div, add_zero, Measure.real_def] at hlim_eq
  exact (ENNReal.toReal_eq_zero_iff _).mp hlim_eq |>.resolve_right (measure_ne_top μ₀ _)

private lemma schrodingerScalarMeasure_gap_eq_zero {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (ψ : ℓ²ℤ) :
    schrodingerScalarMeasure V ψ {E : ℝ | 2 < |(floquetDiscriminant p V).eval E|} = 0 := by
  let B_out : Set ℝ := {E : ℝ | 2 < |(floquetDiscriminant p V).eval E|}
  have hzero_single : ∀ {W : ℓ∞ℤ}, IsPeriodicPotential p W →
      schrodingerScalarMeasure W (lp.single 2 (0 : ℤ) (1 : ℂ))
        {E : ℝ | 2 < |(floquetDiscriminant p W).eval E|} = 0 := fun {W} hW ↦ by
    let U : Set ℝ := {E : ℝ | 2 < |(floquetDiscriminant p W).eval E|}
    have hU_open : IsOpen U := isOpen_lt continuous_const (floquetDiscriminant p W).continuous.abs
    let G_idx : Type := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
    have hcov : U = ⋃ q : G_idx, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
      ext x; constructor
      · intro hx
        obtain ⟨l, u, ⟨hlx, hxu⟩, hlu_sub⟩ :=
          mem_nhds_iff_exists_Ioo_subset.mp (hU_open.mem_nhds hx)
        obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hlx
        obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hxu
        exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_hi.trans hq₂_lo, fun y hy ↦
          hlu_sub ⟨hq₁_lo.trans_le hy.1, hy.2.trans_lt hq₂_hi⟩⟩, ⟨hq₁_hi, hq₂_lo⟩⟩
      · intro hx
        obtain ⟨⟨_, _, hsub⟩, hx'⟩ := mem_iUnion.mp hx
        exact hsub (Ioo_subset_Icc_self hx')
    change schrodingerScalarMeasure W (lp.single 2 (0 : ℤ) (1 : ℂ)) U = 0
    rw [hcov]
    exact measure_iUnion_null fun q ↦ measure_Ioo_eq_zero_of_subset_gap hW q.2.1 q.2.2
  have h0 : schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) (1 : ℂ)) B_out = 0 :=
    hzero_single hV
  have h1 : schrodingerScalarMeasure V (lp.single 2 (1 : ℤ) (1 : ℂ)) B_out = 0 := by
    rw [schrodingerScalarMeasure_single_one_eq_translate]
    have hshift := hzero_single (hV.shift 1)
    rwa [floquetDiscriminant_translatePotential_one hV] at hshift
  refine schrodingerScalarMeasure_absolutelyContinuous V ψ ?_
  rw [add_apply, h0, h1, add_zero]

/-! ### 2. Chambers' Band-Spectrum Characterization -/

/-- Chambers' band-spectrum characterization for $p$-periodic discrete Schrödinger operators:
$\mathrm{Spec}_{\mathbb{R}}(H_V) = \{E \in \mathbb{R} : |\Delta_p(E; V)| \le 2\}$. -/
theorem spectrum_real_discreteSchrodinger_eq_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    spectrum ℝ (discreteSchrodinger V) =
      {E : ℝ | |(floquetDiscriminant p V).eval E| ≤ 2} := by
  ext E
  simp only [mem_ofPred_eq]
  constructor
  · intro hE
    by_contra hgt; push Not at hgt
    let B_out : Set ℝ := {x : ℝ | 2 < |(floquetDiscriminant p V).eval x|}
    have hB_open : IsOpen B_out :=
      isOpen_lt continuous_const (floquetDiscriminant p V).continuous.abs
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_open E hgt
    let f : ℝ → ℝ := fun x ↦ max 0 (1 - |x - E| / δ)
    have hf_cont : Continuous f := continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
    let g : ℂ → ℂ := fun w ↦ Complex.ofReal (f w.re)
    have hg_cont : Continuous g :=
      Complex.continuous_ofReal.comp (hf_cont.comp Complex.continuous_re)
    let T := jacobiOperator 1 V
    have hT : IsSelfAdjoint T := isSelfAdjoint_jacobiOperator 1 V
    have := hT.isStarNormal
    have hwE : (E : ℂ) ∈ spectrum ℂ T := by
      rw [spectrum_complex_jacobiOperator_eq_image_real]
      exact ⟨E, by rwa [← discreteSchrodinger_def], rfl⟩
    have h1_le : (1 : ℝ) ≤ ‖cfc g T‖ := by
      have hle := norm_apply_le_norm_cfc g T hwE hg_cont.continuousOn
      have hgE : g (E : ℂ) = 1 := by simp [g, f]
      simpa [hgE] using hle
    have hcfc_zero : cfc g T = 0 := by
      ext ψ : 1
      have hsq : ‖cfc g T ψ‖ ^ 2 =
          ∫ w : spectrum ℂ T, ‖g w‖ ^ 2 ∂(T.diagMeasure ψ) := by
        rw [cfc_apply g T]
        exact (T.integral_norm_sq_diagMeasure ψ
          (ContinuousMap.restrict (spectrum ℂ T) ⟨g, hg_cont⟩)).symm
      have hmeas_eq : schrodingerScalarMeasure V ψ =
          Measure.map (fun w : spectrum ℂ T ↦ (w : ℂ).re) (T.diagMeasure ψ) := by
        rw [schrodingerScalarMeasure_def, jacobiScalarMeasure_def, jacobiSpectralPVM_def]
        exact T.realSpectralPVM_diag hT ψ
      have hint_map : ∫ x : ℝ, |f x| ^ 2 ∂(schrodingerScalarMeasure V ψ) =
          ∫ w : spectrum ℂ T, ‖g w‖ ^ 2 ∂(T.diagMeasure ψ) := by
        rw [hmeas_eq]
        have hcomp_int : ∫ x : ℝ, |f x| ^ 2 ∂(Measure.map (fun w : spectrum ℂ T ↦ (w : ℂ).re)
            (T.diagMeasure ψ)) =
            ∫ w : spectrum ℂ T, |f (w : ℂ).re| ^ 2 ∂(T.diagMeasure ψ) :=
          integral_map (Complex.continuous_re.measurable.comp measurable_subtype_coe).aemeasurable
            (hf_cont.abs.pow 2).aestronglyMeasurable
        rw [hcomp_int]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by simp [g])
      have hae0 : (fun x : ℝ ↦ |f x| ^ 2) =ᵐ[schrodingerScalarMeasure V ψ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (schrodingerScalarMeasure_gap_eq_zero hV ψ)
        simp only [Pi.zero_apply, sq_eq_zero_iff, abs_eq_zero] at hx
        have hfx_pos : 0 < 1 - |x - E| / δ := by
          by_contra hle; push Not at hle; exact hx (max_eq_left hle)
        have hlt_δ : |x - E| < δ := (div_lt_one hδ_pos).mp (by linarith)
        exact hball (Metric.mem_ball.mpr (by rwa [Real.dist_eq]))
      have hzero_int : ∫ _x : ℝ, (0 : ℝ) ∂(schrodingerScalarMeasure V ψ) = 0 := integral_zero _ _
      have hae0' : ∫ x : ℝ, |f x| ^ 2 ∂(schrodingerScalarMeasure V ψ) = 0 :=
        (integral_congr_ae hae0).trans hzero_int
      rw [← hint_map, hae0'] at hsq
      have h0 : ‖(cfc g T) ψ‖ ^ 2 = (0 : ℝ) := hsq
      change (cfc g T) ψ = 0
      rw [← norm_eq_zero]
      exact sq_eq_zero_iff.mp h0
    rw [hcfc_zero, norm_zero] at h1_le; linarith
  · intro hle
    by_contra hnotMem
    have hunit : IsUnit (algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) (E : ℂ) - discreteSchrodinger V) := by
      refine spectrum.notMem_iff.mp ?_
      rw [discreteSchrodinger_def, spectrum_complex_jacobiOperator_eq_image_real]
      rintro ⟨r, hr, hrE⟩
      exact hnotMem (Complex.ofReal_injective hrE ▸ by rwa [← discreteSchrodinger_def] at hr)
    obtain ⟨R, _, hRS⟩ := isUnit_iff_exists.mp hunit
    set t : ℝ := (floquetDiscriminant p V).eval E
    have h4t : 0 ≤ 4 - t ^ 2 := by nlinarith [abs_le.mp hle]
    let μ : ℂ := ((t / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - t ^ 2) / 2 : ℝ) : ℂ) * Complex.I
    have hμ_norm : ‖μ‖ = 1 := by
      rw [Complex.norm_def, show Complex.normSq μ = 1 by
        rw [Complex.normSq_apply, show μ.re = t / 2 by simp [μ],
          show μ.im = Real.sqrt (4 - t ^ 2) / 2 by simp [μ]]
        nlinarith [Real.mul_self_sqrt h4t], Real.sqrt_one]
    have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ_norm]; exact one_ne_zero)
    have hμ_root : μ ^ 2 - (transferProd 1 V (E : ℂ) p).trace * μ + 1 = 0 := by
      rw [← coe_eval_floquetDiscriminant p V E]
      have hsq : (Complex.ofReal (Real.sqrt (4 - t ^ 2))) ^ 2 = 4 - (t : ℂ) ^ 2 := by
        exact_mod_cast Real.sq_sqrt h4t
      calc μ ^ 2 - (t : ℂ) * μ + 1
          = (4 - (t : ℂ) ^ 2 - (Complex.ofReal (Real.sqrt (4 - t ^ 2))) ^ 2) / 4 := by
            dsimp only [μ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [hsq]; ring
    let M : SL2ℂ := transferProdSL V (E : ℂ) p
    obtain ⟨v, hv_ne, hMv⟩ := exists_eigenvector_sl2 M μ hμ_root
    let u : ℤ → ℂ := fun n ↦ (transferZSL V (E : ℂ) n : Mat2ℂ).mulVec v 0
    obtain ⟨_, hu_sol⟩ := transferZSL_mulVec_sol V (E : ℂ) v
    have hu_per : ∀ (n m : ℤ), u (n + m * (p : ℤ)) = μ ^ m * u n := fun n m ↦ by
      change (transferZSL V (E : ℂ) (n + m * (p : ℤ)) : Mat2ℂ).mulVec v 0 = _
      rw [transferZSL_add_int_mul hV (E : ℂ) n m, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, sl2_zpow_mulVec_eigenvector M hμ_ne hMv m,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hu_norm_per : ∀ (n m : ℤ), ‖u (n + m * (p : ℤ))‖ = ‖u n‖ := fun n m ↦ by
      rw [hu_per n m, norm_mul, norm_zpow, hμ_norm, one_zpow, one_mul]
    set S₀ : ℝ := ∑ r ∈ Finset.range p, ‖u (r : ℤ)‖ ^ 2
    have hS₀_pos : 0 < S₀ := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm fun h0 ↦ hv_ne (u_zero_eq_zero_of_period_sum_sq_eq_zero hV v hMv h0))
    set B₀ : ℝ := ‖u 0‖ ^ 2 + ‖u (-1)‖ ^ 2 + ‖u ((p : ℤ) - 1)‖ ^ 2 + ‖u 0‖ ^ 2
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖R‖ ^ 2 * B₀ / S₀)
    let N : ℕ := max N₀ 2
    have hN : ‖R‖ ^ 2 * B₀ / S₀ < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_max_left N₀ 2)
    have hN_ge2 : 2 ≤ N := le_max_right N₀ 2
    let fN : ℤ → ℂ := fun n ↦ if 0 ≤ n ∧ n < (N * p : ℕ) then u n else 0
    have hfN_in : ∀ m : ℤ, 0 ≤ m → m < ((N * p : ℕ) : ℤ) → fN m = u m := fun m h1 h2 ↦
      ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨h1, h2⟩ hnot
    have hfN_out : ∀ m : ℤ, ¬ (0 ≤ m ∧ m < ((N * p : ℕ) : ℤ)) → fN m = 0 := fun m hnot ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hfN_fin : (Function.support fN).Finite :=
      ((Set.finite_Ico (0 : ℤ) ((N * p : ℕ) : ℤ)).subset fun n hn ↦ by
        simp only [Function.mem_support] at hn
        by_contra hnot; exact hn (hfN_out n hnot))
    have hfN_mem : Memℓp fN 2 := memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        summable_of_ne_finset_zero (s := hfN_fin.toFinset) fun n hn ↦ by
          have : fN n = 0 := by by_contra hne; exact hn (hfN_fin.mem_toFinset.mpr hne)
          simp [this])
    let ψN : ℓ²ℤ := ⟨fN, hfN_mem⟩
    have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hnorm_ψN : ‖ψN‖ ^ 2 = (N : ℝ) * S₀ := by
      have hts := lp.norm_rpow_eq_tsum hp2 ψN
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts; rw [hts]
      let sI : Finset ℤ := Finset.Ico (0 : ℤ) ((N * p : ℕ) : ℤ)
      have hts_fin : ∑' n : ℤ, ‖ψN n‖ ^ 2 = ∑ n ∈ sI, ‖u n‖ ^ 2 := by
        rw [tsum_eq_sum (s := sI) fun n hn ↦ by
          simp only [sI, Finset.mem_Ico] at hn
          change ‖fN n‖ ^ 2 = 0; rw [hfN_out n hn, norm_zero, sq, zero_mul]]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        simp only [sI, Finset.mem_Ico] at hn
        change ‖fN n‖ ^ 2 = ‖u n‖ ^ 2
        rw [hfN_in n hn.1 hn.2]
      rw [hts_fin]
      have hbi : ∑ n ∈ sI, ‖u n‖ ^ 2 = ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range p,
          ‖u ((r : ℤ) + (j : ℤ) * (p : ℤ))‖ ^ 2 := by
        have hnat : ∑ n ∈ sI, ‖u n‖ ^ 2 = ∑ k ∈ Finset.range (N * p), ‖u (k : ℤ)‖ ^ 2 := by
          refine Finset.sum_bij (fun n _ ↦ n.toNat) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
            (fun k hk ↦ ⟨(k : ℤ), ?_, by simp⟩) (fun n hn ↦ ?_)
          · simp only [sI, Finset.mem_Ico] at hn; simp only [Finset.mem_range]; omega
          · simp only [sI, Finset.mem_Ico] at hn₁ hn₂; omega
          · simp only [Finset.mem_range] at hk; simp only [sI, Finset.mem_Ico]; omega
          · simp only [sI, Finset.mem_Ico] at hn; rw [Int.toNat_of_nonneg hn.1]
        rw [hnat, ← Finset.sum_product']
        refine Finset.sum_bij (fun k _ ↦ (k / p, k % p)) (fun k hk ↦ ?_)
          (fun k₁ _ k₂ _ h ↦ ?_) (fun ⟨j, r⟩ hjr ↦ ?_) (fun k _ ↦ ?_)
        · simp only [Finset.mem_range] at hk; simp only [Finset.mem_product, Finset.mem_range]
          exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt k hV.pos⟩
        · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2; rw [← Nat.div_add_mod k₁ p, ← Nat.div_add_mod k₂ p, h1, h2]
        · simp only [Finset.mem_product, Finset.mem_range] at hjr
          refine ⟨j * p + r, Finset.mem_range.mpr ?_, ?_⟩
          · calc j * p + r < j * p + p := Nat.add_lt_add_left hjr.2 _
              _ = (j + 1) * p := by ring
              _ ≤ N * p := Nat.mul_le_mul_right p hjr.1
          · ext
            · dsimp only
              rw [Nat.add_div_of_dvd_right (dvd_mul_left p j),
                Nat.mul_div_cancel j hV.pos, Nat.div_eq_of_lt hjr.2, add_zero]
            · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjr.2]
        · have hdiv : (k % p) + (k / p) * p = k := by
            rw [add_comm, mul_comm]; exact Nat.div_add_mod k p
          have hdivZ : ((k % p : ℕ) : ℤ) + ((k / p : ℕ) : ℤ) * (p : ℤ) = (k : ℤ) := by
            exact_mod_cast hdiv
          dsimp only
          rw [hdivZ]
      rw [hbi]; simp_rw [hu_norm_per]; simp [S₀]
    set S_op : ℓ²ℤ →L[ℂ] ℓ²ℤ := algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) (E : ℂ) - discreteSchrodinger V
    have hS_norm_sq : ‖S_op ψN‖ ^ 2 ≤ B₀ := by
      have hts := lp.norm_rpow_eq_tsum hp2 (S_op ψN)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hts; rw [hts]
      let K : ℤ := (N * p : ℕ)
      have hK_ge2 : (2 : ℤ) ≤ K := by
        have h2 : 2 ≤ N * p := Nat.mul_le_mul hN_ge2 hV.one_le
        change (2 : ℤ) ≤ ((N * p : ℕ) : ℤ)
        exact_mod_cast h2
      let bdry : Finset ℤ := {-1, 0, K - 1, K}
      have hS_eval : ∀ n : ℤ,
          S_op ψN n = ((E : ℂ) - (V n : ℂ)) * fN n - fN (n + 1) - fN (n - 1) := fun n ↦ by
        change ((algebraMap ℂ (ℓ²ℤ →L[ℂ] ℓ²ℤ) (E : ℂ)) ψN - discreteSchrodinger V ψN) n = _
        simp only [lp.coeFn_sub, Pi.sub_apply, discreteSchrodinger_apply]
        change (E : ℂ) * fN n - (fN (n + 1) + (V n : ℂ) * fN n + fN (n - 1)) = _; ring
      have hzero_out : ∀ n : ℤ, n ∉ bdry → ‖S_op ψN n‖ ^ 2 = 0 := fun n hn ↦ by
        simp only [bdry, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [hS_eval n]
        by_cases h1 : 0 ≤ n ∧ n < K
        · rw [hfN_in n h1.1 h1.2, hfN_in (n + 1) (by omega) (by omega),
            hfN_in (n - 1) (by omega) (by omega),
            show ((E : ℂ) - (V n : ℂ)) * u n - u (n + 1) - u (n - 1) = 0 by
              linear_combination -(hu_sol n)]
          simp
        · rw [hfN_out n h1, hfN_out (n + 1) (by omega), hfN_out (n - 1) (by omega)]; simp
      rw [tsum_eq_sum hzero_out]
      have hbd_m1 : ‖S_op ψN (-1)‖ ^ 2 = ‖u 0‖ ^ 2 := by
        rw [hS_eval (-1), hfN_out (-1) (by omega), show (-1 : ℤ) + 1 = 0 by omega,
          hfN_in 0 le_rfl (by omega), hfN_out ((-1 : ℤ) - 1) (by omega)]
        simp
      have hbd_0 : ‖S_op ψN 0‖ ^ 2 = ‖u (-1)‖ ^ 2 := by
        rw [hS_eval 0, show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl,
          hfN_in 0 le_rfl (by omega), hfN_in 1 (by omega) (by omega), hfN_out (-1) (by omega)]
        have hs0 := hu_sol 0
        change (transferZSL V (E : ℂ) (0 + 1) : Mat2ℂ).mulVec v 0 +
            (transferZSL V (E : ℂ) (0 - 1) : Mat2ℂ).mulVec v 0 +
            (V 0 : ℂ) * (transferZSL V (E : ℂ) 0 : Mat2ℂ).mulVec v 0 =
          (E : ℂ) * (transferZSL V (E : ℂ) 0 : Mat2ℂ).mulVec v 0 at hs0
        rw [show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl] at hs0
        have hval : ((E : ℂ) - (V 0 : ℂ)) * u 0 - u 1 - 0 = u (-1) := by
          linear_combination -hs0
        rw [hval]
      have hbd_Km1 : ‖S_op ψN (K - 1)‖ ^ 2 = ‖u 0‖ ^ 2 := by
        rw [hS_eval (K - 1), hfN_in (K - 1) (by omega) (by omega),
          hfN_out (K - 1 + 1) (by omega), hfN_in (K - 1 - 1) (by omega) (by omega)]
        have hs := hu_sol (K - 1); rw [sub_add_cancel] at hs
        have hval : ((E : ℂ) - (V (K - 1) : ℂ)) * u (K - 1) - 0 - u (K - 1 - 1) = u K := by
          change ((E : ℂ) - (V (K - 1) : ℂ)) * (transferZSL V (E : ℂ) (K - 1) : Mat2ℂ).mulVec v 0 -
              0 - (transferZSL V (E : ℂ) (K - 1 - 1) : Mat2ℂ).mulVec v 0 =
            (transferZSL V (E : ℂ) K : Mat2ℂ).mulVec v 0
          linear_combination -hs
        rw [hval, show K = 0 + (N : ℤ) * (p : ℤ) by dsimp only [K]; push_cast; ring, hu_norm_per]
      have hbd_K : ‖S_op ψN K‖ ^ 2 = ‖u ((p : ℤ) - 1)‖ ^ 2 := by
        rw [hS_eval K, hfN_out K (by omega), hfN_out (K + 1) (by omega),
          hfN_in (K - 1) (by omega) (by omega)]
        simp only [mul_zero, sub_zero, zero_sub, norm_neg]
        have hshift : K - 1 = ((p : ℤ) - 1) + ((N - 1 : ℕ) : ℤ) * (p : ℤ) := by
          have : (N : ℤ) = ((N - 1 : ℕ) : ℤ) + 1 := by omega
          dsimp only [K]; push_cast; rw [this]; ring
        rw [hshift, hu_norm_per]
      have hdistinct : (-1 : ℤ) ∉ ({0, K - 1, K} : Finset ℤ) ∧
          (0 : ℤ) ∉ ({K - 1, K} : Finset ℤ) ∧ (K - 1 : ℤ) ∉ ({K} : Finset ℤ) := by
        refine ⟨?_, ?_, ?_⟩ <;> simp <;> omega
      dsimp only [bdry]
      rw [Finset.sum_insert hdistinct.1, Finset.sum_insert hdistinct.2.1,
        Finset.sum_insert hdistinct.2.2, Finset.sum_singleton, hbd_m1, hbd_0, hbd_Km1, hbd_K]
      dsimp only [B₀]; linarith
    have hRψ : R (S_op ψN) = ψN := by simpa [ContinuousLinearMap.mul_def] using congr($hRS ψN)
    have hle_op : ‖ψN‖ ≤ ‖R‖ * ‖S_op ψN‖ := by
      calc ‖ψN‖ = ‖R (S_op ψN)‖ := congrArg norm hRψ.symm
        _ ≤ ‖R‖ * ‖S_op ψN‖ := R.le_opNorm (S_op ψN)
    have hsq_le : ‖ψN‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖S_op ψN‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hle_op 2
      rwa [mul_pow] at this
    have hcontra : (N : ℝ) * S₀ ≤ ‖R‖ ^ 2 * B₀ := by
      rw [← hnorm_ψN]; exact hsq_le.trans (mul_le_mul_of_nonneg_left hS_norm_sq (sq_nonneg _))
    linarith [(div_lt_iff₀ hS₀_pos).mp hN]

/-! ### 3. Pure Absolute Continuity of Periodic Discrete Schrödinger Operators -/

private lemma restrict_Ioo_absolutelyContinuous_of_Ioo_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hatom : ∀ x : ℝ, μ {x} = 0) {a b K : ℝ} (hK : 0 < K)
    (hbd : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → (μ (Ioo c d)).toReal ≤ K * (d - c)) :
    μ.restrict (Ioo a b) ≪ volume := by
  let μ' : Measure ℝ := μ.restrict (Ioo a b)
  have hbes := Besicovitch.ae_tendsto_rnDeriv (volume : Measure ℝ) μ'
  have hmem := ae_restrict_mem (μ := μ) (s := Ioo a b) measurableSet_Ioo
  have h_ae : ∀ᵐ x ∂μ', (ENNReal.ofReal K)⁻¹ ≤ volume.rnDeriv μ' x := by
    filter_upwards [hbes, hmem] with x hx_lim hx_mem
    have hδ : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx_mem.1) (sub_pos.mpr hx_mem.2)
    refine ge_of_tendsto hx_lim ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hxa : a ≤ x - r := by linarith [hr.2.trans_le (min_le_left _ _)]
    have hxb : x + r ≤ b := by linarith [hr.2.trans_le (min_le_right _ _)]
    have hlt : x - r < x + r := by linarith [hr.1]
    have hball_sub : Metric.closedBall x r ⊆ Ioo a b := fun y hy ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
      exact ⟨by linarith [hr.2.trans_le (min_le_left _ _)],
        by linarith [hr.2.trans_le (min_le_right _ _)]⟩
    have hμ'_ball : μ' (Metric.closedBall x r) = μ (Ioo (x - r) (x + r)) := by
      rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_self_of_subset_left hball_sub,
        Real.closedBall_eq_Icc]
      have hsplit : Icc (x - r) (x + r) = Ioo (x - r) (x + r) ∪ ({x - r} ∪ {x + r}) := by
        ext y; simp only [mem_Icc, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases h1.eq_or_lt with rfl | h1'
          · exact Or.inr (Or.inl rfl)
          · rcases h2.eq_or_lt with rfl | h2'
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl ⟨h1', h2'⟩
        · rintro (⟨h1, h2⟩ | rfl | rfl) <;> constructor <;> linarith
      rw [hsplit]
      have hend0 : μ ({x - r} ∪ {x + r}) = 0 :=
        measure_union_null (hatom (x - r)) (hatom (x + r))
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hend0, add_zero]))
        (measure_mono subset_union_left)
    have hvol_ball : volume (Metric.closedBall x r) = ENNReal.ofReal (2 * r) :=
      Real.volume_closedBall x r
    have hle_meas : μ' (Metric.closedBall x r) ≤
        ENNReal.ofReal K * volume (Metric.closedBall x r) := by
      rw [hμ'_ball, hvol_ball, ← ENNReal.ofReal_mul hK.le,
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have hreal := hbd (x - r) (x + r) hxa hlt hxb
      rw [show x + r - (x - r) = 2 * r by ring] at hreal
      exact ENNReal.ofReal_le_ofReal hreal
    have hvol_ne : volume (Metric.closedBall x r) ≠ 0 := by
      rw [hvol_ball, ne_eq, ENNReal.ofReal_eq_zero]; linarith [hr.1]
    rw [ENNReal.le_div_iff_mul_le (Or.inr hvol_ne) (Or.inl (measure_ne_top μ' _))]
    calc (ENNReal.ofReal K)⁻¹ * μ' (Metric.closedBall x r)
        ≤ (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * volume (Metric.closedBall x r)) :=
          mul_le_mul_right hle_meas _
      _ = volume (Metric.closedBall x r) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hK).ne'
            ENNReal.ofReal_ne_top, one_mul]
  refine Measure.AbsolutelyContinuous.mk fun B hB hvolB ↦ ?_
  have h1 : (ENNReal.ofReal K)⁻¹ * μ' B ≤ ∫⁻ x in B, volume.rnDeriv μ' x ∂μ' := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' hB (by filter_upwards [h_ae] with x hx _; exact hx)
  have h2 : ∫⁻ x in B, volume.rnDeriv μ' x ∂μ' ≤ volume B := by
    rw [← withDensity_apply _ hB]; exact Measure.withDensity_rnDeriv_le volume μ' B
  have hmul0 : (ENNReal.ofReal K)⁻¹ * μ' B = 0 :=
    le_antisymm (h1.trans (h2.trans_eq hvolB)) bot_le
  exact (mul_eq_zero.mp hmul0).resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)

private lemma schrodingerScalarMeasure_single_zero_ac_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) (1 : ℂ)) ≪ volume := by
  let μ₀ := schrodingerScalarMeasure V (lp.single 2 (0 : ℤ) (1 : ℂ))
  let B_in : Set ℝ := {E : ℝ | |(floquetDiscriminant p V).eval E| < 2}
  let B_edge : Set ℝ := {E : ℝ | (floquetDiscriminant p V).eval E ^ 2 - 4 = 0}
  let B_out : Set ℝ := {E : ℝ | 2 < |(floquetDiscriminant p V).eval E|}
  have hB_in_open : IsOpen B_in :=
    isOpen_lt (floquetDiscriminant p V).continuous.abs continuous_const
  let I_idx : Type := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ B_in}
  have hB_in_cov : B_in = ⋃ q : I_idx, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
    ext x; constructor
    · intro hx
      obtain ⟨l, u, ⟨hlx, hxu⟩, hlu_sub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (hB_in_open.mem_nhds hx)
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn hlx
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn hxu
      exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_hi.trans hq₂_lo, fun y hy ↦
        hlu_sub ⟨hq₁_lo.trans_le hy.1, hy.2.trans_lt hq₂_hi⟩⟩, ⟨hq₁_hi, hq₂_lo⟩⟩
    · intro hx
      obtain ⟨⟨_, _, hsub⟩, hx'⟩ := mem_iUnion.mp hx
      exact hsub (Ioo_subset_Icc_self hx')
  refine Measure.AbsolutelyContinuous.mk fun S hS hvolS ↦ ?_
  have hcov : S ⊆ (S ∩ B_in) ∪ B_edge ∪ B_out := fun x hx ↦ by
    rcases lt_trichotomy |(floquetDiscriminant p V).eval x| 2 with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hx, hlt⟩)
    · refine Or.inl (Or.inr ?_)
      change (floquetDiscriminant p V).eval x ^ 2 - 4 = 0
      rw [← sq_abs, heq]; norm_num
    · exact Or.inr hgt
  refine measure_mono_null hcov (measure_union_null (measure_union_null ?_
    (schrodingerScalarMeasure_floquetDiscriminant_sq_sub_four_eq_zero hV _))
    (schrodingerScalarMeasure_gap_eq_zero hV _))
  rw [hB_in_cov, inter_iUnion]
  refine measure_iUnion_null fun q ↦ ?_
  obtain ⟨K, hK, _, hIoo_bd⟩ :=
    exists_poissonSmooth_le_and_measure_Ioo_le_of_subset_bandInterior hV q.2.2
  have hac_q : μ₀.restrict (Ioo (q.1.1 : ℝ) (q.1.2 : ℝ)) ≪ volume :=
    restrict_Ioo_absolutelyContinuous_of_Ioo_bound μ₀
      (schrodingerScalarMeasure_singleton_eq_zero_of_periodic hV _) hK hIoo_bd
  have h0 := hac_q hvolS
  rwa [Measure.restrict_apply hS] at h0

/-- **Pure absolute continuity on `Set.univ`** for every $p$-periodic discrete Schrödinger operator
$H_V$: `(schrodingerSpectralPVM V).IsPurelyAbsolutelyContinuousOn Set.univ`. -/
theorem isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_univ_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    (schrodingerSpectralPVM V).IsPurelyAbsolutelyContinuousOn Set.univ := by
  rw [isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_iff V MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_univ, schrodingerScalarMeasure_single_one_eq_translate]
  exact ⟨schrodingerScalarMeasure_single_zero_ac_of_periodic hV,
    schrodingerScalarMeasure_single_zero_ac_of_periodic (hV.shift 1)⟩

/-- Every diagonal scalar spectral measure $\mu_\psi$ of a $p$-periodic discrete Schrödinger
operator is absolutely continuous with respect to Lebesgue measure `volume`. -/
theorem schrodingerScalarMeasure_absolutelyContinuous_volume_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) (ψ : ℓ²ℤ) :
    schrodingerScalarMeasure V ψ ≪ volume := by
  have h := (TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_iff _ _).mp
    (isPurelyAbsolutelyContinuousOn_schrodingerSpectralPVM_univ_of_periodic hV) ψ
  rwa [Measure.restrict_univ, schrodingerSpectralPVM_diag] at h

/-- **Global pure absolute continuity** for every $p$-periodic discrete Schrödinger operator $H_V$:
its absolutely continuous spectral subspace is all of $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem absolutelyContinuousSubspace_schrodingerSpectralPVM_eq_top_of_periodic {p : ℕ} {V : ℓ∞ℤ}
    (hV : IsPeriodicPotential p V) :
    (schrodingerSpectralPVM V).absolutelyContinuousSubspace = ⊤ := by
  rw [eq_top_iff]
  intro ψ _
  rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, schrodingerSpectralPVM_diag]
  exact schrodingerScalarMeasure_absolutelyContinuous_volume_of_periodic hV ψ

/-! ### 4. Concrete Witnesses: Free Laplacian ($p = 1$) and Alternating Potential ($p = 2$) -/

/-- Witness ($p = 1$): the free discrete Laplacian `discreteSchrodinger 0` has purely absolutely
continuous spectrum on $\ell^2(\mathbb{Z}; \mathbb{C})$ and real spectrum $[-2, 2]$. -/
theorem absolutelyContinuousSubspace_and_spectrum_discreteSchrodinger_zero :
    (schrodingerSpectralPVM 0).absolutelyContinuousSubspace = ⊤ ∧
      spectrum ℝ (discreteSchrodinger 0) = Icc (-2) 2 := by
  have hper : IsPeriodicPotential 1 0 := isPeriodicPotential_zero le_rfl
  refine ⟨absolutelyContinuousSubspace_schrodingerSpectralPVM_eq_top_of_periodic hper, ?_⟩
  rw [spectrum_real_discreteSchrodinger_eq_of_periodic hper]
  ext E
  have hΔ : (floquetDiscriminant 1 0).eval E = E := by
    rw [eval_floquetDiscriminant_one]; simp
  rw [mem_ofPred_eq, hΔ, abs_le, mem_Icc]

/-- The period-$2$ alternating potential $V_c(n) = (-1)^n c$ in
$\ell^\infty(\mathbb{Z}; \mathbb{R})$ ($V_c(n) = c$ for even $n$ and $-c$ for odd $n$). -/
def alternatingPotential (c : ℝ) : ℓ∞ℤ :=
  ⟨fun n : ℤ ↦ if Even n then c else -c, memℓp_infty ⟨|c|, by
    rintro _ ⟨n, rfl⟩
    by_cases hn : Even n <;> simp [hn, Real.norm_eq_abs]⟩⟩

lemma alternatingPotential_def (c : ℝ) :
    (alternatingPotential c : ℤ → ℝ) = fun n : ℤ ↦ if Even n then c else -c := rfl

@[simp, grind =]
lemma alternatingPotential_apply (c : ℝ) (n : ℤ) :
    alternatingPotential c n = if Even n then c else -c := rfl

/-- The alternating potential `alternatingPotential c` is $2$-periodic. -/
theorem isPeriodicPotential_alternatingPotential (c : ℝ) :
    IsPeriodicPotential 2 (alternatingPotential c) := by
  refine ⟨by norm_num, fun n ↦ ?_⟩
  simp only [alternatingPotential_apply]
  have hev : Even (n + (2 : ℤ)) ↔ Even n :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
  simp [hev]

/-- Floquet discriminant of the period-$2$ alternating potential:
$\Delta_2(E; V_c) = E^2 - c^2 - 2$. -/
theorem eval_floquetDiscriminant_alternatingPotential (c E : ℝ) :
    (floquetDiscriminant 2 (alternatingPotential c)).eval E = E ^ 2 - c ^ 2 - 2 := by
  have h0 : alternatingPotential c 0 = c := by simp
  have h1 : alternatingPotential c 1 = -c := by simp [show ¬ Even (1 : ℤ) by decide]
  rw [eval_floquetDiscriminant_two, h0, h1]
  ring

/-- Gapped period-$2$ witness: for every $c \ne 0$, the alternating discrete Schrödinger operator
`discreteSchrodinger (alternatingPotential c)` has an open spectral gap containing $0$
($0 \notin \mathrm{Spec}_{\mathbb{R}}(H_{V_c})$) and purely absolutely continuous spectrum
($\mathcal{H}_{\mathrm{ac}} = \top$). -/
theorem zero_notMem_spectrum_alternatingPotential_and_purelyAC {c : ℝ} (hc : c ≠ 0) :
    (0 : ℝ) ∉ spectrum ℝ (discreteSchrodinger (alternatingPotential c)) ∧
      (schrodingerSpectralPVM (alternatingPotential c)).absolutelyContinuousSubspace = ⊤ := by
  have hper := isPeriodicPotential_alternatingPotential c
  refine ⟨?_, absolutelyContinuousSubspace_schrodingerSpectralPVM_eq_top_of_periodic hper⟩
  rw [spectrum_real_discreteSchrodinger_eq_of_periodic hper, mem_ofPred_eq,
    eval_floquetDiscriminant_alternatingPotential]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [show (0 : ℝ) ^ 2 - c ^ 2 - 2 = -(c ^ 2 + 2) by ring, abs_neg,
    abs_of_nonneg (by linarith)]
  linarith

end JacobiOperator
