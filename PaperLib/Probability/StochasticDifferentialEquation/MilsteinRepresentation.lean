module

public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticDifferentialEquation.Milstein

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticDifferentialEquation.EulerMaruyama
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Itô Integral Representation for the Milstein Scheme

Establishes the exact Itô stochastic integral representation for elementary double Itô
increments (`PaperLib.ProbabilityTheory.doubleItoIncrement`) and one-step Milstein increments
(`PaperLib.ProbabilityTheory.milsteinGrid`) over strongly predictable filtered Brownian motion
(`TauCeti.Probability.IsFilteredPreBrownianReal`) under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianIntegrable_ite_Ioc_sub_itoIntegral_one`
* `ProbabilityTheory.doubleItoIncrement_ae_eq_itoIntegral`
* `ProbabilityTheory.milsteinGrid_sub_ae_eq_itoIntegral_one`
* `ProbabilityTheory.milsteinGrid_sub_ae_eq_itoIntegral`
-/

public section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

private lemma brownianIntegrable_sub {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hK : BrownianIntegrable ℱ P K) : BrownianIntegrable ℱ P (H - K) := by
  convert hH.add (hK.const_mul (-1)) using 1
  ext t ω; simp [sub_eq_add_neg]

private lemma isStronglyPredictable_ite_Ioc_mul {s t : ℝ≥0} {a : Ω → ℝ}
    (ha : StronglyMeasurable[ℱ s] a) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsStronglyPredictable ℱ Z) :
    IsStronglyPredictable ℱ (fun u ω ↦ if u ∈ Ioc s t then a ω * Z u ω else 0) := by
  let τ' : ℕ → ℝ≥0 := fun j ↦ if j = 0 then s else t
  have heq : (fun u ω ↦ if u ∈ Ioc s t then a ω * Z u ω else 0) =
      simpleHolding τ' 1 (fun _ ↦ a) * Z := by
    ext u ω; rw [Pi.mul_apply, Pi.mul_apply, simpleHolding_def, Finset.sum_range_one]
    have hI : Ioc (τ' 0) (τ' (0 + 1)) = Ioc s t := by simp [τ']
    rw [hI]; split_ifs with hu <;> simp [indicator_of_mem, indicator_of_notMem, hu]
  rw [heq]
  exact (isStronglyPredictable_simpleHolding fun j hj ↦ by
    obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ'] using ha).mul hZ

private lemma brownianIntegrable_itoIntegral_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    BrownianIntegrable ℱ P (hW.itoIntegral 1) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hp := hW.isStronglyPredictable_itoIntegral hc h1
  refine ⟨hp, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm := (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
  refine (setLIntegral_mono (g := fun _ ↦ (T : ℝ≥0∞)) measurable_const fun s hs ↦ ?_).trans_lt
    (by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
  change (∫⁻ ω, ENNReal.ofReal ((hW.itoIntegral 1 s ω) ^ 2) ∂P) ≤ (T : ℝ≥0∞)
  rw [← ofReal_integral_eq_lintegral_ofReal (hW.memLp_itoIntegral hc h1 s).integrable_sq
    (.of_forall fun _ ↦ sq_nonneg _), hW.integral_sq_itoIntegral hc h1 s]
  have huniv : ((timeMeasure s).prod P) univ = (s : ℝ≥0∞) := by
    rw [← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
  rw [show (fun p : ℝ≥0 × Ω ↦ (1 : ℝ≥0 → Ω → ℝ) p.1 p.2 ^ 2) = fun _ ↦ (1 : ℝ) by ext; simp,
    integral_const, Measure.real, huniv, ENNReal.coe_toReal, smul_eq_mul, mul_one,
    ENNReal.ofReal_coe_nnreal]
  exact ENNReal.coe_le_coe.mpr hs.2

private lemma isItoProcess_itoIntegral_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsItoProcess ℱ W P (hW.itoIntegral 1) 0 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨hW, hc, hW.isStronglyPredictable_itoIntegral hc h1,
    hW.ae_continuous_itoIntegral hc h1, stronglyMeasurable_const,
    .of_forall fun _ _ ↦ integrableOn_zero, h1.locallyBrownianIntegrable, ?_⟩
  filter_upwards [hW.itoIntegral_zero_ae_eq hc h1,
    hW.localItoIntegral_eq_itoIntegral_indist hc h1] with ω h0 hloc t
  simp [h0, hloc t]

/-- `BrownianIntegrable` for the truncated canonical Brownian increment
`u ↦ 1_{(s, t]}(u) * (∫₀^u 1 dW - ∫₀^s 1 dW)`. -/
theorem brownianIntegrable_ite_Ioc_sub_itoIntegral_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (s t : ℝ≥0) :
    BrownianIntegrable ℱ P
      (fun u ω ↦ if u ∈ Ioc s t then hW.itoIntegral 1 u ω - hW.itoIntegral 1 s ω else 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hA : BrownianIntegrable ℱ P
      (fun u ω ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ) * hW.itoIntegral 1 u ω) u) :=
    brownianIntegrable_indicator_Ioc_mul t stronglyMeasurable_const zero_le_one (fun _ ↦ by simp)
      (brownianIntegrable_itoIntegral_one hW hc)
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then s else t
  have hB : BrownianIntegrable ℱ P (simpleHolding τ 1 (fun _ ω ↦ hW.itoIntegral 1 s ω)) :=
    brownianIntegrable_simpleHolding
      (fun j hj ↦ by
        obtain rfl := Nat.lt_one_iff.mp hj
        simpa [τ] using (hW.isStronglyPredictable_itoIntegral hc h1).stronglyAdapted s)
      (fun _ _ ↦ hW.memLp_itoIntegral hc h1 s)
  convert brownianIntegrable_sub hA hB using 1
  ext u ω; rw [Pi.sub_apply, Pi.sub_apply, simpleHolding_def, Finset.sum_range_one]
  rw [show Ioc (τ 0) (τ (0 + 1)) = Ioc s t by simp [τ]]
  split_ifs with hu <;> simp [indicator_of_mem, indicator_of_notMem, hu]

private lemma doubleItoIncrement_ae_eq_itoIntegral_raw (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) =ᵐ[P]
      fun ω ↦ hW.itoIntegral
        (fun u ω' ↦ if u ∈ Ioc s t then hW.itoIntegral 1 u ω' - hW.itoIntegral 1 s ω' else 0)
        t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let W' := hW.itoIntegral 1
  have h1 : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hW'_bi := brownianIntegrable_itoIntegral_one hW hc
  let F : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
  have hdF (x : ℝ) : deriv F x = x := by
    have hd : HasDerivAt F ((1 / 2 : ℝ) * (2 * x ^ (2 - 1) * 1)) x :=
      ((hasDerivAt_id' x).pow 2).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]; ring
  have hddF : deriv (deriv F) = fun _ ↦ (1 : ℝ) := by
    ext x; rw [show deriv F = id from funext hdF]; simp
  have hito_eq := ((isItoProcess_itoIntegral_one hW hc).comp_contDiff
    (show ContDiff ℝ 2 F from contDiff_const.mul (contDiff_id.pow 2))).eq_indist
  simp only [F, hdF, hddF, Pi.zero_apply, Pi.one_apply, mul_zero, one_pow, mul_one,
    zero_add] at hito_eq
  let H₁ : ℝ≥0 → Ω → ℝ := fun u ω ↦ (Ioc s t).indicator (fun _ ↦ (1 : ℝ) * W' u ω) u
  have hH₁_bi : BrownianIntegrable ℱ P H₁ := brownianIntegrable_indicator_Ioc_mul t
    stronglyMeasurable_const zero_le_one (fun _ ↦ by simp) hW'_bi
  let τ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then s else t
  have hτ : MonotoneOn τ (Iic 1) := fun i _ j _ hij ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · by_cases hj : j = 0 <;> simp [τ, hj, hst]
    · simp [τ, hi, show j ≠ 0 from fun h ↦ hi (Nat.le_zero.mp (h ▸ hij))]
  let H₂ : ℝ≥0 → Ω → ℝ := simpleHolding τ 1 (fun _ ω ↦ W' s ω)
  have hH₂_sm (j : ℕ) (hj : j < 1) : StronglyMeasurable[ℱ (τ j)] (W' s) := by
    obtain rfl := Nat.lt_one_iff.mp hj
    simpa [τ] using (hW.isStronglyPredictable_itoIntegral hc h1).stronglyAdapted s
  have hH₂_bi : BrownianIntegrable ℱ P H₂ :=
    brownianIntegrable_simpleHolding hH₂_sm (fun _ _ ↦ hW.memLp_itoIntegral hc h1 s)
  have hH₁_ae : hW.itoIntegral H₁ t =ᵐ[P]
      fun ω ↦ hW.itoIntegral W' t ω - hW.itoIntegral W' s ω := by
    simpa [H₁] using hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hst le_rfl
      (a := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by simp) hW'_bi
  have hH₂_ae : hW.itoIntegral H₂ t =ᵐ[P] fun ω ↦ W' s ω * (W t ω - W s ω) := by
    filter_upwards [(hW.itoIntegral_simpleHolding_indist hc hτ hH₂_sm
      (fun _ _ ↦ hW.memLp_itoIntegral hc h1 s)).ae_eq_eval t] with ω hω
    rw [hω, simpleGains_def, Finset.sum_range_one]; simp [τ, min_eq_left hst]
  have hsub_ae := (hW.itoIntegral_sub_indist hc hH₁_bi hH₂_bi).ae_eq_eval t
  have hHeq : H₁ - H₂ = fun u ω ↦ if u ∈ Ioc s t then W' u ω - W' s ω else 0 := by
    ext u ω; rw [Pi.sub_apply, Pi.sub_apply]; dsimp only [H₁, H₂]
    rw [simpleHolding_def, Finset.sum_range_one, show Ioc (τ 0) (τ (0 + 1)) = Ioc s t by simp [τ]]
    split_ifs with hu <;> simp [indicator_of_mem, indicator_of_notMem, hu]
  rw [hHeq] at hsub_ae
  have hInt (r : ℝ≥0) : ∫ _ in Ioc 0 r, (1 / 2 : ℝ) ∂nnvolume = (1 / 2 : ℝ) * (r : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal]; ring
  filter_upwards [hito_eq, hW.localItoIntegral_eq_itoIntegral_indist hc hW'_bi,
    hW.itoIntegral_one_indist hc, hH₁_ae, hH₂_ae, hsub_ae] with ω hitoω hlocω h1ω h1_i h2_i hsubω
  have ht_eq := hitoω t; have hs_eq := hitoω s
  rw [hlocω t, hInt t] at ht_eq; rw [hlocω s, hInt s] at hs_eq
  have h1s := h1ω s; have h1t := h1ω t
  dsimp only [W'] at h1s h1t ht_eq hs_eq h1_i h2_i hsubω ⊢
  change doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω) = _
  rw [hsubω]; change _ = hW.itoIntegral H₁ t ω - hW.itoIntegral H₂ t ω
  rw [h1_i, h2_i, doubleItoIncrement_apply, ← h1s, ← h1t]; linarith

/-- **Double Itô integral identity**: for a strongly predictable a.s. continuous filtered
Brownian motion `W` and `s ≤ t`, the elementary double Itô increment
$\frac{1}{2}((W_t - W_s)^2 - (t - s))$ agrees almost surely with the Brownian Itô integral
$\int_s^t (W_u - W_s)\,dW_u$. -/
theorem doubleItoIncrement_ae_eq_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ doubleItoIncrement ((t : ℝ) - s) (W t ω - W s ω)) =ᵐ[P]
      fun ω ↦ hW.itoIntegral (fun u ω' ↦ if u ∈ Ioc s t then W u ω' - W s ω' else 0) t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpred : IsStronglyPredictable ℱ
      (fun u ω' ↦ if u ∈ Ioc s t then W u ω' - W s ω' else 0) := by
    have heq : (fun u ω' ↦ if u ∈ Ioc s t then W u ω' - W s ω' else 0) =
        (fun u ω' ↦ if u ∈ Ioc s t then (1 : ℝ) * W u ω' else 0) -
          (fun u ω' ↦ if u ∈ Ioc s t then W s ω' * (1 : ℝ≥0 → Ω → ℝ) u ω' else 0) := by
      ext u ω; rw [Pi.sub_apply, Pi.sub_apply]; split_ifs <;> simp
    rw [heq]
    exact (isStronglyPredictable_ite_Ioc_mul (s := s) (t := t) stronglyMeasurable_const hWp).sub
      (isStronglyPredictable_ite_Ioc_mul (s := s) (t := t) (hWp.stronglyAdapted s)
        (Z := 1) stronglyMeasurable_const)
  refine (doubleItoIncrement_ae_eq_itoIntegral_raw hW hc hst).trans
    ((hW.itoIntegral_congr_indist hc (brownianIntegrable_ite_Ioc_sub_itoIntegral_one hW hc s t)
      hpred fun _ ↦
        (Measure.quasiMeasurePreserving_snd.ae (hW.itoIntegral_one_indist hc)).mono
          fun ⟨u, _⟩ hω ↦ by dsimp only [Function.uncurry]; rw [hω u, hω s]).ae_eq_eval t)

/-- **Canonical-Brownian step representation of one Milstein step** (without requiring
`IsStronglyPredictable ℱ W`): for bounded `b` and `deriv b` and `τ (k + 1) ≤ S`, both
Brownian integrability of the integrand (with $W' = \int_0^\cdot 1\,\mathrm{d}W$) and the
almost-sure increment identity at time `S` hold. -/
theorem milsteinGrid_sub_ae_eq_itoIntegral_one (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {μ b : ℝ → ℝ} (hμ : Measurable μ)
    (hb : Measurable b) (hb' : Measurable (deriv b)) {M : ℝ} (hM : 0 ≤ M)
    (hb_bdd : ∀ x, |b x| ≤ M) (hb'_bdd : ∀ x, |deriv b x| ≤ M)
    {τ : ℕ → ℝ≥0} {N k : ℕ} (hτ : MonotoneOn τ (Iic N)) (hk : k < N)
    {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ (τ 0)] Y₀) {S : ℝ≥0} (hS : τ (k + 1) ≤ S) :
    BrownianIntegrable ℱ P (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
        b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') +
          b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
            deriv b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
            (hW.itoIntegral 1 s ω' - hW.itoIntegral 1 (τ k) ω')
        else 0) ∧
      (fun ω ↦ milsteinGrid μ b (deriv b) τ W Y₀ (k + 1) ω -
          milsteinGrid μ b (deriv b) τ W Y₀ k ω) =ᵐ[P]
        fun ω ↦ μ (milsteinGrid μ b (deriv b) τ W Y₀ k ω) * ((τ (k + 1) : ℝ) - τ k) +
          hW.itoIntegral (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
            b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') +
              b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
                deriv b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
                (hW.itoIntegral 1 s ω' - hW.itoIntegral 1 (τ k) ω')
            else 0) S ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep : τ k ≤ τ (k + 1) := hτ hk.le hk (Nat.le_succ k)
  let Yk := milsteinGrid μ b (deriv b) τ W Y₀ k
  have hYk_sm := stronglyMeasurable_milsteinGrid hμ hb hb' hτ hW.adapted hY₀ hk.le
  have hbY_sm : StronglyMeasurable[ℱ (τ k)] (fun ω ↦ b (Yk ω)) :=
    hb.stronglyMeasurable.comp_measurable hYk_sm.measurable
  have hbb'Y_sm : StronglyMeasurable[ℱ (τ k)] (fun ω ↦ b (Yk ω) * deriv b (Yk ω)) :=
    hbY_sm.mul (hb'.stronglyMeasurable.comp_measurable hYk_sm.measurable)
  have hbb'_bdd (ω : Ω) : |b (Yk ω) * deriv b (Yk ω)| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul (hb_bdd _) (hb'_bdd _) (abs_nonneg _) hM
  have h1_bi : BrownianIntegrable ℱ P 1 :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let K₁' : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ b (Yk ω) * (1 : ℝ≥0 → Ω → ℝ) s ω) s
  have hK₁_bi : BrownianIntegrable ℱ P K₁' :=
    brownianIntegrable_indicator_Ioc_mul (τ (k + 1)) hbY_sm hM (fun _ ↦ hb_bdd _) h1_bi
  have hK₁_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hstep hS hbY_sm hM
    (fun _ ↦ hb_bdd _) h1_bi
  let σ₂ : ℝ≥0 → Ω → ℝ := fun u ω ↦
    if u ∈ Ioc (τ k) (τ (k + 1)) then hW.itoIntegral 1 u ω - hW.itoIntegral 1 (τ k) ω else 0
  have hσ₂_bi := brownianIntegrable_ite_Ioc_sub_itoIntegral_one hW hc (τ k) (τ (k + 1))
  let K₂ : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ (b (Yk ω) * deriv b (Yk ω)) * σ₂ s ω) s
  have hK₂_bi : BrownianIntegrable ℱ P K₂ :=
    brownianIntegrable_indicator_Ioc_mul (τ (k + 1)) hbb'Y_sm (sq_nonneg M) hbb'_bdd hσ₂_bi
  have hK₂_ae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc hstep hS hbb'Y_sm
    (sq_nonneg M) hbb'_bdd hσ₂_bi
  have hσ₂_zero : hW.itoIntegral σ₂ (τ k) =ᵐ[P] 0 := by
    filter_upwards [hW.itoIntegral_eq_zero_on_event_ae hc hσ₂_bi (τ k)] with ω hω
    exact hω fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ (hs.2.not_gt h.1).elim
  have hK_eq : K₁' + K₂ = fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
      b (Yk ω') + b (Yk ω') * deriv b (Yk ω') *
        (hW.itoIntegral 1 s ω' - hW.itoIntegral 1 (τ k) ω') else 0 := by
    ext s ω; rw [Pi.add_apply, Pi.add_apply]; dsimp only [K₁', K₂, σ₂]
    split_ifs with hs <;> simp [indicator_of_mem, indicator_of_notMem, hs]
  refine ⟨hK_eq ▸ hK₁_bi.add hK₂_bi, ?_⟩
  filter_upwards [hW.itoIntegral_one_indist hc, hK₁_ae, hK₂_ae, hσ₂_zero,
    doubleItoIncrement_ae_eq_itoIntegral_raw hW hc hstep,
    (hW.itoIntegral_add_indist hc hK₁_bi hK₂_bi).ae_eq_eval S]
    with ω h1ω hk1 hk2 h0 hdbl hadd
  change milsteinGrid μ b (deriv b) τ W Y₀ (k + 1) ω - Yk ω = _
  rw [← hK_eq, hadd]; change _ = _ + (hW.itoIntegral K₁' S ω + hW.itoIntegral K₂ S ω)
  rw [hk1, hk2, h1ω (τ (k + 1)), h1ω (τ k), h0, Pi.zero_apply,
    sub_zero, ← hdbl, milsteinGrid_succ, milsteinStep_apply, eulerMaruyamaStep_apply]
  dsimp only [Yk]; ring

/-- **Exact stochastic integral representation of one Milstein step**: for a strongly
predictable a.s. continuous filtered Brownian motion `W`, bounded `b` and `deriv b`, and
`k < N`, the step increment `Y_{k+1} - Y_k` of `milsteinGrid` equals
$\int_{\tau_k}^{\tau_{k+1}} \mu(Y_k)\,ds +
\int_{\tau_k}^{\tau_{k+1}} (b(Y_k) + b(Y_k)b'(Y_k)(W_s - W_{\tau_k}))\,dW_s$ almost surely. -/
theorem milsteinGrid_sub_ae_eq_itoIntegral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hWp : IsStronglyPredictable ℱ W)
    {μ b : ℝ → ℝ} (hμ : Measurable μ) (hb : Measurable b) (hb' : Measurable (deriv b))
    {M : ℝ} (hM : 0 ≤ M) (hb_bdd : ∀ x, |b x| ≤ M) (hb'_bdd : ∀ x, |deriv b x| ≤ M)
    {τ : ℕ → ℝ≥0} {N k : ℕ} (hτ : MonotoneOn τ (Iic N)) (hk : k < N)
    {Y₀ : Ω → ℝ} (hY₀ : StronglyMeasurable[ℱ (τ 0)] Y₀) :
    (fun ω ↦ milsteinGrid μ b (deriv b) τ W Y₀ (k + 1) ω -
        milsteinGrid μ b (deriv b) τ W Y₀ k ω) =ᵐ[P]
      fun ω ↦ (∫ _ in Ioc (τ k) (τ (k + 1)),
          μ (milsteinGrid μ b (deriv b) τ W Y₀ k ω) ∂(timeMeasure (τ (k + 1)))) +
        hW.itoIntegral (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
          b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') +
            b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
              deriv b (milsteinGrid μ b (deriv b) τ W Y₀ k ω') *
              (W s ω' - W (τ k) ω')
          else 0) (τ (k + 1)) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hstep : τ k ≤ τ (k + 1) := hτ hk.le hk (Nat.le_succ k)
  obtain ⟨hraw_bi, hraw⟩ :=
    milsteinGrid_sub_ae_eq_itoIntegral_one hW hc hμ hb hb' hM hb_bdd hb'_bdd hτ hk hY₀ le_rfl
  let Yk := milsteinGrid μ b (deriv b) τ W Y₀ k
  have hYk_sm := stronglyMeasurable_milsteinGrid hμ hb hb' hτ hW.adapted hY₀ hk.le
  have hbY_sm : StronglyMeasurable[ℱ (τ k)] (fun ω ↦ b (Yk ω)) :=
    hb.stronglyMeasurable.comp_measurable hYk_sm.measurable
  have hbb'Y_sm : StronglyMeasurable[ℱ (τ k)] (fun ω ↦ b (Yk ω) * deriv b (Yk ω)) :=
    hbY_sm.mul (hb'.stronglyMeasurable.comp_measurable hYk_sm.measurable)
  have hpred : IsStronglyPredictable ℱ (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
      b (Yk ω') + b (Yk ω') * deriv b (Yk ω') * (W s ω' - W (τ k) ω') else 0) := by
    have heq : (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
          b (Yk ω') + b (Yk ω') * deriv b (Yk ω') * (W s ω' - W (τ k) ω') else 0) =
        (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then b (Yk ω') * (1 : ℝ≥0 → Ω → ℝ) s ω' else 0) +
          ((fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
              (b (Yk ω') * deriv b (Yk ω')) * W s ω' else 0) -
            (fun s ω' ↦ if s ∈ Ioc (τ k) (τ (k + 1)) then
              (b (Yk ω') * deriv b (Yk ω') * W (τ k) ω') * (1 : ℝ≥0 → Ω → ℝ) s ω' else 0)) := by
      ext s ω; rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
      split_ifs <;> simp [mul_sub, mul_assoc]
    rw [heq]
    exact (isStronglyPredictable_ite_Ioc_mul hbY_sm (Z := 1) stronglyMeasurable_const).add
      ((isStronglyPredictable_ite_Ioc_mul hbb'Y_sm hWp).sub
        (isStronglyPredictable_ite_Ioc_mul (hbb'Y_sm.mul (hWp.stronglyAdapted (τ k)))
          (Z := 1) stronglyMeasurable_const))
  have hdt (ω : Ω) : ∫ _ in Ioc (τ k) (τ (k + 1)), μ (Yk ω) ∂(timeMeasure (τ (k + 1))) =
      μ (Yk ω) * ((τ (k + 1) : ℝ) - τ k) := by
    rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc zero_le le_rfl), ← nnvolume_def, setIntegral_const,
      smul_eq_mul, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hstep, mul_comm]
  filter_upwards [hraw, (hW.itoIntegral_congr_indist hc hraw_bi hpred fun _ ↦
    (Measure.quasiMeasurePreserving_snd.ae (hW.itoIntegral_one_indist hc)).mono
      fun ⟨u, _⟩ hω ↦ by
        dsimp only [Function.uncurry]; rw [hω u, hω (τ k)]).ae_eq_eval (τ (k + 1))]
    with ω h1 h2
  rw [hdt]; exact h1.trans (congrArg _ h2)

end ProbabilityTheory

end
