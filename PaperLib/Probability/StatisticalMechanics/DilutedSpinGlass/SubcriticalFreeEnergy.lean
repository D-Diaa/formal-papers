module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.FreeEnergySplit

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Subcritical Second Moment, Variance Concentration, and Analyticity of the Diluted EA Free Energy

High-temperature second-moment bound via Hubbard–Stratonovich Gaussian decoupling, Efron–Stein
log-partition variance concentration, equality of the quenched free energy with the paramagnetic
replica-symmetric formula $\Phi_{\mathrm{RS}, 0}(\beta, d)$, and real-analyticity below the
Edwards–Anderson Kesten–Stigum threshold $\Delta_{\mathrm{EA}}(\beta)$ under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.integral_sq_spinGlassNormPartition_le`: annealed second-moment bound
  $\mathbb{E}_{G, J}[\widetilde{Z}_{G, J, \beta}^2] \le (1 - d
  \mathbb{E}[\theta_\beta(J)^2])^{-1/2}$
  for $\beta > 0$, $0 < d < \Delta_{\mathrm{EA}}(\beta)$, $n \ge 1$, and $d \le n$.
- `PaperLib.ProbabilityTheory.variance_log_spinGlassNormPartition_le`: $O(1/n)$ Efron–Stein
  variance concentration bound for $\frac{1}{n} \ln \widetilde{Z}_{G, J, \beta}$.
- `PaperLib.ProbabilityTheory.eaQuenchedFreeEnergy_eq_phiRS0_of_lt_eaThreshold`: identification
  $f_{\mathrm{EA}}(\beta, d) = \Phi_{\mathrm{RS}, 0}(\beta, d)$ throughout the subcritical regime
  $0 < d < \Delta_{\mathrm{EA}}(\beta)$.
- `PaperLib.ProbabilityTheory.analyticAt_eaQuenchedFreeEnergy_of_lt_eaThreshold`: real-analyticity
  of $d \mapsto f_{\mathrm{EA}}(\beta, d)$ for $0 < d < \Delta_{\mathrm{EA}}(\beta)$.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Second-moment bound via Hubbard–Stratonovich Gaussian decoupling -/

section SubcriticalSecondMoment

private lemma cosh_le_exp_sq_div_two (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  have hsinh_deriv : ∀ s : ℝ, HasDerivAt Real.sinh (Real.cosh s) s := fun s ↦ by
    rw [show Real.sinh = fun t ↦ (Real.exp t - Real.exp (-t)) / 2 from funext Real.sinh_eq,
      Real.cosh_eq]
    refine (((hasDerivAt_id s).exp.fun_sub (hasDerivAt_id s).neg.exp).div_const 2).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, mul_one, mul_neg]; ring
  have hcosh_deriv : ∀ s : ℝ, HasDerivAt Real.cosh (Real.sinh s) s := fun s ↦ by
    rw [show Real.cosh = fun t ↦ (Real.exp t + Real.exp (-t)) / 2 from funext Real.cosh_eq,
      Real.sinh_eq]
    refine (((hasDerivAt_id s).exp.fun_add (hasDerivAt_id s).neg.exp).div_const 2).congr_deriv ?_
    simp only [id_eq, Pi.neg_apply, mul_one, mul_neg]; ring
  have hsinh_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.sinh s := fun s hs ↦ by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
    have hderiv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := fun s ↦ by
      refine (((hasDerivAt_id s).mul (hcosh_deriv s)).sub (hsinh_deriv s)).congr_deriv ?_
      simp only [id_eq, one_mul]; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
      · exact fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hderiv s).deriv]
        exact mul_nonneg hs.le (hsinh_nonneg s hs.le)
    have hg0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, zero_mul, Real.sinh_zero, sub_zero] at hg0
    linarith
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := fun x hx ↦ by
    let f : ℝ → ℝ := fun s ↦ Real.exp (-s ^ 2 / 2) * Real.cosh s
    have hderiv : ∀ s : ℝ, HasDerivAt f
        (Real.exp (-s ^ 2 / 2) * (Real.sinh s - s * Real.cosh s)) s := fun s ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
          (-s * Real.exp (-s ^ 2 / 2)) s := by
        have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-s) s := by
          convert (((hasDerivAt_pow 2 s).neg).div_const 2) using 1; ring
        simpa [mul_comm] using hq.exp
      refine (hexp.mul (hcosh_deriv s)).congr_deriv ?_
      ring
    have hanti : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_exp.comp
          ((continuous_neg.comp (continuous_pow 2)).div_const 2)).mul
          Real.continuous_cosh).continuousOn
      · exact fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hderiv s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hsinh s hs.le))
    have hfx : f x ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) hx hx
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0] at hfx
    have hmul : Real.cosh x = Real.exp (x ^ 2 / 2) * f x := by
      dsimp only [f]
      rw [← mul_assoc, ← Real.exp_add]
      have h0 : x ^ 2 / 2 + -x ^ 2 / 2 = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rw [hmul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hfx
  rcases le_or_gt 0 u with hu | hu
  · exact hnonneg u hu
  · rw [← Real.cosh_neg u, ← neg_sq u]
    exact hnonneg (-u) (by linarith)

private lemma integral_exp_mul_sq_gaussianReal {a : ℝ} (ha : a < 1) :
    Integrable (fun z : ℝ ↦ Real.exp ((a / 2) * z ^ 2)) (gaussianReal 0 1) ∧
      ∫ z : ℝ, Real.exp ((a / 2) * z ^ 2) ∂gaussianReal 0 1 = Real.sqrt ((1 - a)⁻¹) := by
  let b : ℝ := (1 - a) / 2
  have hb : 0 < b := by dsimp only [b]; linarith
  have hid : ∀ z : ℝ, gaussianPDFReal 0 1 z * Real.exp ((a / 2) * z ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * z ^ 2) := fun z ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one z, mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [b]; ring
  have hint_gauss : Integrable (fun z : ℝ ↦ Real.exp (-b * z ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hint_smul : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 z • Real.exp ((a / 2) * z ^ 2)) := by
    simpa only [smul_eq_mul, hid] using hint_gauss.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hint : Integrable (fun z : ℝ ↦ Real.exp ((a / 2) * z ^ 2)) (gaussianReal 0 1) :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero).mpr hint_smul
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero]
  simp_rw [smul_eq_mul, hid]
  rw [integral_const_mul, integral_gaussian b]
  have hdiv : Real.pi / b = (2 * Real.pi) * (1 - a)⁻¹ := by
    have h1a : 1 - a ≠ 0 := by linarith
    dsimp only [b]; field_simp [h1a]
  have hmul : Real.sqrt ((2 * Real.pi) * (1 - a)⁻¹) =
      Real.sqrt (2 * Real.pi) * Real.sqrt ((1 - a)⁻¹) := Real.sqrt_mul (by positivity) _
  rw [hdiv, hmul, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma measurableSingletonClass_simpleGraph (V : Type*) [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image, Set.image_singleton]
    exact MeasurableSet.singleton _

private lemma edgeFinset_subset_nonDiagPairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset ⊆ nonDiagPairs (V := V) := fun e he ↦ by
  rw [mem_nonDiagPairs_iff, ← Sym2.mem_diagSet]
  exact SimpleGraph.edgeSet_subset_compl_diagSet G (SimpleGraph.mem_edgeFinset.mp he)

private lemma isingSpin_mul_eq_beq (a b : Bool) :
    isingSpin a * isingSpin b = isingSpin (a == b) := by
  cases a <;> cases b <;> norm_num

private lemma edgeSpinProd_mul_eq_beq {V : Type*} (σ τ : V → Bool) (e : Sym2 V) :
    edgeSpinProd σ e * edgeSpinProd τ e = edgeSpinProd (fun u ↦ (σ u == τ u)) e := by
  induction e using Sym2.ind with | _ u v =>
  simp only [edgeSpinProd_mk, ← isingSpin_mul_eq_beq]
  ring

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma integral_sq_spinGlassNormPartition_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (β : ℝ) :
    ∫ J : Sym2 V → ℝ, spinGlassNormPartition G J β ^ 2
        ∂treeSpinGlassMeasure V (gaussianReal 0 1) =
      (2 : ℝ)⁻¹ ^ Fintype.card V * ∑ ρ : V → Bool, ∏ e ∈ G.edgeFinset,
        (1 + (∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) * edgeSpinProd ρ e) := by
  classical
  let μ := treeSpinGlassMeasure V (gaussianReal 0 1)
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  have hq_int : Integrable (fun x : ℝ ↦ tanhHalf β x ^ 2) (gaussianReal 0 1) := by
    simp_rw [tanhHalf_sq_eq]; exact integrable_ksIntegrand β (gaussianReal 0 1)
  have hfn : (fun J : Sym2 V → ℝ ↦ spinGlassNormPartition G J β ^ 2) = fun J ↦
      ((2 : ℝ)⁻¹ ^ Fintype.card V * (2 : ℝ)⁻¹ ^ Fintype.card V) *
        ∑ σ : V → Bool, ∑ τ : V → Bool, ∏ e : Sym2 V, if e ∈ G.edgeFinset then
          (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
            (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1 := funext fun J ↦ by
    rw [spinGlassNormPartition_def]; dsimp only
    rw [sq, mul_mul_mul_comm, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr (by ext; simp) fun σ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr (by ext; simp) fun τ _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [← Finset.univ_inter G.edgeFinset]
    rw [Finset.prod_ite_mem]
  have hint_prod : ∀ σ τ : V → Bool, Integrable (fun J : Sym2 V → ℝ ↦ ∏ e : Sym2 V,
      if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
        (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) μ := fun σ τ ↦ by
    refine Integrable.of_bound ?_ ((4 : ℝ) ^ Fintype.card (Sym2 V)) (ae_of_all _ fun J ↦ ?_)
    · exact (Finset.measurable_prod Finset.univ fun e _ ↦ by
        by_cases he : e ∈ G.edgeFinset
        · simp only [he, ↓reduceIte]
          exact (measurable_const.add (((measurable_tanhHalf β).comp
            (measurable_pi_apply e)).mul measurable_const)).mul
            (measurable_const.add (((measurable_tanhHalf β).comp
              (measurable_pi_apply e)).mul measurable_const))
        · simp [he]).aestronglyMeasurable
    · have hfac : ∀ e : Sym2 V,
          0 ≤ (if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
            (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) ∧
          (if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
            (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) ≤ 4 := fun e ↦ by
        by_cases he : e ∈ G.edgeFinset
        · simp only [he, ↓reduceIte]
          have hσ1 : |tanhHalf β (J e) * edgeSpinProd σ e| ≤ 1 := by
            rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (J e)
          have hτ1 : |tanhHalf β (J e) * edgeSpinProd τ e| ≤ 1 := by
            rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (J e)
          have hσ0 : 0 ≤ 1 + tanhHalf β (J e) * edgeSpinProd σ e := by linarith [(abs_le.mp hσ1).1]
          have hτ0 : 0 ≤ 1 + tanhHalf β (J e) * edgeSpinProd τ e := by linarith [(abs_le.mp hτ1).1]
          exact ⟨mul_nonneg hσ0 hτ0, by nlinarith [(abs_le.mp hσ1).2, (abs_le.mp hτ1).2]⟩
        · simp only [he, ↓reduceIte]; norm_num
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ ↦ (hfac e).1)]
      calc ∏ e : Sym2 V, (if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
              (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1)
          ≤ ∏ _e : Sym2 V, (4 : ℝ) :=
            prod_le_prod_nonneg Finset.univ (fun e _ ↦ (hfac e).1) (fun e _ ↦ (hfac e).2)
        _ = (4 : ℝ) ^ Fintype.card (Sym2 V) := by simp
  have hint_sum_τ : ∀ σ : V → Bool, Integrable (fun J : Sym2 V → ℝ ↦ ∑ τ : V → Bool,
      ∏ e : Sym2 V, if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
        (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) μ :=
    fun σ ↦ integrable_finsetSum Finset.univ fun τ _ ↦ hint_prod σ τ
  have hprod_eq : ∀ σ τ : V → Bool,
      ∫ J : Sym2 V → ℝ, (∏ e : Sym2 V, if e ∈ G.edgeFinset then
        (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
          (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) ∂μ =
      ∏ e ∈ G.edgeFinset, (1 + q * edgeSpinProd (fun u ↦ (σ u == τ u)) e) := fun σ τ ↦ by
    change ∫ J : Sym2 V → ℝ, (∏ e : Sym2 V, if e ∈ G.edgeFinset then
        (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
          (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1)
      ∂(Measure.pi fun _ : Sym2 V ↦ gaussianReal 0 1) = _
    rw [integral_fintype_prod_eq_prod (f := fun e (x : ℝ) ↦ if e ∈ G.edgeFinset then
        (1 + tanhHalf β x * edgeSpinProd σ e) *
          (1 + tanhHalf β x * edgeSpinProd τ e) else 1)]
    conv_rhs => rw [← Finset.univ_inter G.edgeFinset, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ G.edgeFinset
    · simp only [he, ↓reduceIte]
      have hexp : (fun x : ℝ ↦ (1 + tanhHalf β x * edgeSpinProd σ e) *
            (1 + tanhHalf β x * edgeSpinProd τ e)) =
          fun x ↦ (1 + (edgeSpinProd σ e + edgeSpinProd τ e) * tanhHalf β x) +
            (edgeSpinProd σ e * edgeSpinProd τ e) * tanhHalf β x ^ 2 := funext fun x ↦ by ring
      have h12 : Integrable
          (fun x : ℝ ↦ 1 + (edgeSpinProd σ e + edgeSpinProd τ e) * tanhHalf β x)
          (gaussianReal 0 1) :=
        (integrable_const 1).add ((integrable_tanhHalf β).const_mul _)
      have h3 : Integrable
          (fun x : ℝ ↦ (edgeSpinProd σ e * edgeSpinProd τ e) * tanhHalf β x ^ 2)
          (gaussianReal 0 1) := hq_int.const_mul _
      rw [hexp, integral_add h12 h3, integral_add (integrable_const 1)
          ((integrable_tanhHalf β).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_tanhHalf_gaussianReal, mul_zero, add_zero, integral_const_mul,
        edgeSpinProd_mul_eq_beq, mul_comm (edgeSpinProd _ e)]
    · simp [he]
  change ∫ J : Sym2 V → ℝ, spinGlassNormPartition G J β ^ 2 ∂μ = _
  rw [hfn, integral_const_mul, integral_finsetSum Finset.univ fun σ _ ↦ hint_sum_τ σ]
  have hreindex : ∀ σ : V → Bool, (∫ J : Sym2 V → ℝ, (∑ τ : V → Bool, ∏ e : Sym2 V,
      if e ∈ G.edgeFinset then (1 + tanhHalf β (J e) * edgeSpinProd σ e) *
        (1 + tanhHalf β (J e) * edgeSpinProd τ e) else 1) ∂μ) =
      ∑ ρ : V → Bool, ∏ e ∈ G.edgeFinset, (1 + q * edgeSpinProd ρ e) := fun σ ↦ by
    rw [integral_finsetSum Finset.univ fun τ _ ↦ hint_prod σ τ]
    simp_rw [hprod_eq σ]
    let e_bij : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun τ u ↦ (σ u == τ u)
        invFun := fun ρ u ↦ (σ u == ρ u)
        left_inv := fun τ ↦ funext fun u ↦ by cases h1 : σ u <;> cases h2 : τ u <;> simp [h1, h2]
        right_inv := fun ρ ↦ funext fun u ↦ by cases h1 : σ u <;> cases h2 : ρ u <;> simp [h1, h2] }
    exact Equiv.sum_comp e_bij (fun ρ ↦ ∏ e ∈ G.edgeFinset, (1 + q * edgeSpinProd ρ e))
  rw [Finset.sum_congr rfl fun σ _ ↦ hreindex σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, show Nat.card Bool = 2 from by simp,
      ← Fintype.card_eq_nat_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, ← mul_assoc, mul_assoc ((2 : ℝ)⁻¹ ^ Fintype.card V), ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]

private lemma integral_prod_edgeInd_binomialRandom {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (a : Sym2 V → ℝ) :
    ∫ G : SimpleGraph V, (∏ e ∈ nonDiagPairs (V := V),
        if @decide (e ∈ G.edgeSet) (Classical.propDecidable _) then a e else 1)
        ∂SimpleGraph.binomialRandom V p =
      ∏ e ∈ nonDiagPairs (V := V), (1 + (p : ℝ) * (a e - 1)) := by
  let w : Sym2 V → Bool → ℝ := fun e b ↦ if b then a e else 1
  have hrewrite : ∀ G : SimpleGraph V, (∏ e ∈ nonDiagPairs (V := V),
        if @decide (e ∈ G.edgeSet) (Classical.propDecidable _) then a e else 1) =
      ∏ e ∈ nonDiagPairs (V := V),
        w e (@decide (e ∈ G.edgeSet) (Classical.propDecidable _)) := fun G ↦
    Finset.prod_congr rfl fun e _ ↦ by
      by_cases he : @decide (e ∈ G.edgeSet) (Classical.propDecidable _) = true <;> simp [w, he]
  simp_rw [hrewrite, integral_prod_binomialRandom p w]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  dsimp only [w]; simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- **Subcritical second-moment bound**: below the Edwards–Anderson Kesten–Stigum threshold
$\Delta_{\mathrm{EA}}(\beta)$, for $1 \le n$ and $d \le n$, the annealed second moment of the
normalized high-temperature partition function satisfies
$\mathbb{E}_{G, J}[\widetilde{Z}_{G, J, \beta}^2] \le
(1 - d \mathbb{E}[\tanh(\beta J_0 / 2)^2])^{-1/2}$. -/
theorem integral_sq_spinGlassNormPartition_le {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hlt : ENNReal.ofReal d < eaThreshold β) {n : ℕ} (hn : 1 ≤ n) (hdn : d ≤ (n : ℝ)) :
    ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        spinGlassNormPartition G J β ^ 2 ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) ≤
      Real.sqrt ((1 - d * ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1)⁻¹) := by
  classical
  let _ := measurableSingletonClass_simpleGraph (Fin n)
  let _ : Finite (SimpleGraph (Fin n)) := Finite.of_equiv _ (graphEquivBool (Fin n)).symm
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  have hq_nonneg : 0 ≤ q := integral_nonneg fun _ ↦ sq_nonneg _
  have hq_eq : q = (eaThreshold β).toReal⁻¹ := integral_tanhHalf_sq_gaussianReal hβ
  have hea_pos : 0 < (eaThreshold β).toReal :=
    ENNReal.toReal_pos (lt_trans (ENNReal.ofReal_pos.mpr hd) hlt).ne' (eaThreshold_lt_top hβ).ne
  have hd_lt_ea : d < (eaThreshold β).toReal := by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal hd.le (eaThreshold_lt_top hβ).ne]; exact hlt
  have hdq_lt : d * q < 1 := by
    rw [hq_eq, ← div_eq_mul_inv, div_lt_one hea_pos]; exact hd_lt_ea
  have hdq_nonneg : 0 ≤ d * q := mul_nonneg hd.le hq_nonneg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprob : (eaEdgeProb d n : ℝ) = d / (n : ℝ) := by
    rw [eaEdgeProb_coe, min_eq_left ((div_le_one hn_pos).mpr hdn),
      max_eq_right (div_nonneg hd.le hn_pos.le)]
  have hinner_rewrite : ∀ G : SimpleGraph (Fin n),
      (∫ J : Sym2 (Fin n) → ℝ, spinGlassNormPartition G J β ^ 2
        ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)) =
      (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool, ∏ e ∈ nonDiagPairs (V := Fin n),
        if @decide (e ∈ G.edgeSet) (Classical.propDecidable _) then
          (1 + q * edgeSpinProd ρ e) else 1 := fun G ↦ by
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    rw [integral_sq_spinGlassNormPartition_eq G β, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hsub := edgeFinset_subset_nonDiagPairs G
    have hcongr : (∏ e ∈ nonDiagPairs (V := Fin n),
          if @decide (e ∈ G.edgeSet) (Classical.propDecidable _) then
            (1 + q * edgeSpinProd ρ e) else 1) =
        ∏ e ∈ nonDiagPairs (V := Fin n),
          if e ∈ G.edgeFinset then (1 + q * edgeSpinProd ρ e) else 1 :=
      Finset.prod_congr rfl fun e _ ↦ by
        by_cases he : e ∈ G.edgeFinset
        · have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          simp [he, he']
        · have he' : e ∉ G.edgeSet := fun hmem ↦ he (SimpleGraph.mem_edgeFinset.mpr hmem)
          simp [he, he']
    rw [hcongr, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
  have hexpand : ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
        spinGlassNormPartition G J β ^ 2 ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) =
      (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool, ∏ e ∈ nonDiagPairs (V := Fin n),
        (1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e) := by
    simp_rw [hinner_rewrite]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [integral_prod_edgeInd_binomialRandom]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [hprob]; ring
  have hterm_le : ∀ ρ : Fin n → Bool,
      ∏ e ∈ nonDiagPairs (V := Fin n), (1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e) ≤
        Real.exp ((1 / 2 : ℝ) * (d * q / (n : ℝ)) * (∑ u : Fin n, isingSpin (ρ u)) ^ 2) :=
    fun ρ ↦ by
      have hfac_nonneg : ∀ e ∈ nonDiagPairs (V := Fin n),
          0 ≤ 1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e := fun e _ ↦ by
        have hstep1 : -(1 : ℝ) ≤ edgeSpinProd ρ e := (abs_le.mp (abs_edgeSpinProd ρ e).le).1
        have hdqn : d * q / (n : ℝ) ≤ 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          exact div_le_one_of_le₀ (hdq_lt.le.trans this) hn_pos.le
        nlinarith [div_nonneg hdq_nonneg hn_pos.le]
      have hprod_le : ∏ e ∈ nonDiagPairs (V := Fin n),
            (1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e) ≤
          ∏ e ∈ nonDiagPairs (V := Fin n),
            Real.exp ((d * q / (n : ℝ)) * edgeSpinProd ρ e) :=
        prod_le_prod_nonneg (nonDiagPairs (V := Fin n)) hfac_nonneg
          (fun e _ ↦ by rw [add_comm]; exact Real.add_one_le_exp _)
      refine hprod_le.trans ?_
      rw [← Real.exp_sum, ← Finset.mul_sum, sum_nonDiagPairs_edgeSpinProd, Fintype.card_fin]
      refine Real.exp_le_exp.mpr ?_
      have hsub : (d * q / (n : ℝ)) * ((1 / 2 : ℝ) * ((∑ u : Fin n, isingSpin (ρ u)) ^ 2 -
          (n : ℝ))) = (1 / 2 : ℝ) * (d * q / (n : ℝ)) * (∑ u : Fin n, isingSpin (ρ u)) ^ 2 -
          d * q / 2 := by
        field_simp [hn_pos.ne']
      linarith
  have hsum_le : (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool,
        ∏ e ∈ nonDiagPairs (V := Fin n), (1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e) ≤
      (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool,
        Real.exp ((1 / 2 : ℝ) * (d * q / (n : ℝ)) * (∑ u : Fin n, isingSpin (ρ u)) ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ ↦ hterm_le ρ) (by positivity)
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhs_lhs : (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool,
        Real.exp ((1 / 2 : ℝ) * (d * q / (n : ℝ)) * (∑ u : Fin n, isingSpin (ρ u)) ^ 2) =
      ∫ ρ : Fin n → Bool, Real.exp ((1 / 2 : ℝ) * (∑ _m : Unit, (d * q / (n : ℝ)) *
        (∑ u : Fin n, (1 : ℝ) * isingSpin (ρ u)) ^ 2) + ∑ u : Fin n, (0 : ℝ) * isingSpin (ρ u))
        ∂bernoulliHomMeasure (Fin n) half := by
    rw [integral_fintype Integrable.of_finite]
    have hw : ∀ ρ : Fin n → Bool, (bernoulliHomMeasure (Fin n) half).real {ρ} =
        (2 : ℝ)⁻¹ ^ n := fun ρ ↦ by
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
      have hconst : ∀ i : Fin n, (if ρ i then (half : ℝ) else 1 - (half : ℝ)) = (2 : ℝ)⁻¹ :=
        fun i ↦ by cases ρ i <;> norm_num [half]
      simp_rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [smul_eq_mul, hw, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ by simp [one_mul, zero_mul, mul_assoc]
  have hhs := hubbard_stratonovich_partition (V := Fin n) (M := Unit)
    (c := fun _ ↦ d * q / (n : ℝ)) (fun _ ↦ div_nonneg hdq_nonneg hn_pos.le)
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
  have hunit : (∫ z : Unit → ℝ, (∏ _i : Fin n, Real.cosh (0 + ∑ _m : Unit,
        √(d * q / (n : ℝ)) * z () * 1)) ∂Measure.pi fun _ : Unit ↦ gaussianReal 0 1) =
      ∫ z : ℝ, Real.cosh (√(d * q / (n : ℝ)) * z) ^ n ∂gaussianReal 0 1 := by
    have hmp : MeasurePreserving (fun z : Unit → ℝ ↦ z ())
        (Measure.pi fun _ : Unit ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_eval _ ()
    have hcont : Continuous (fun y : ℝ ↦ Real.cosh (√(d * q / (n : ℝ)) * y) ^ n) :=
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow n
    have hmap_int : ∫ y : ℝ, Real.cosh (√(d * q / (n : ℝ)) * y) ^ n ∂gaussianReal 0 1 =
        ∫ z : Unit → ℝ, Real.cosh (√(d * q / (n : ℝ)) * z ()) ^ n
          ∂Measure.pi fun _ : Unit ↦ gaussianReal 0 1 := by
      nth_rw 1 [← hmp.map_eq]
      rw [integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
    rw [hmap_int]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcosh_le : ∀ z : ℝ, Real.cosh (√(d * q / (n : ℝ)) * z) ^ n ≤
      Real.exp ((d * q / 2) * z ^ 2) := fun z ↦ by
    have h1 := pow_le_pow_left₀ (Real.cosh_pos _).le
      (cosh_le_exp_sq_div_two (√(d * q / (n : ℝ)) * z)) n
    refine h1.trans_eq ?_
    rw [← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (div_nonneg hdq_nonneg hn_pos.le)]
    congr 1
    field_simp [hn_pos.ne']
  obtain ⟨hint_exp, heval_exp⟩ := integral_exp_mul_sq_gaussianReal hdq_lt
  have hint_cosh : Integrable (fun z : ℝ ↦ Real.cosh (√(d * q / (n : ℝ)) * z) ^ n)
      (gaussianReal 0 1) := by
    have hmeas_cosh : Measurable (fun z : ℝ ↦ Real.cosh (√(d * q / (n : ℝ)) * z) ^ n) :=
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow n).measurable
    refine hint_exp.mono' hmeas_cosh.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Real.cosh_pos _).le n)]
    exact hcosh_le z
  calc ∫ G : SimpleGraph (Fin n), (∫ J : Sym2 (Fin n) → ℝ,
          spinGlassNormPartition G J β ^ 2 ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
          ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)
      = (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool, ∏ e ∈ nonDiagPairs (V := Fin n),
          (1 + (d * q / (n : ℝ)) * edgeSpinProd ρ e) := hexpand
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ ρ : Fin n → Bool,
          Real.exp ((1 / 2 : ℝ) * (d * q / (n : ℝ)) * (∑ u : Fin n, isingSpin (ρ u)) ^ 2) :=
        hsum_le
    _ = ∫ z : ℝ, Real.cosh (√(d * q / (n : ℝ)) * z) ^ n ∂gaussianReal 0 1 := by
        rw [hhs_lhs, hhs, hunit]
    _ ≤ ∫ z : ℝ, Real.exp ((d * q / 2) * z ^ 2) ∂gaussianReal 0 1 :=
        integral_mono hint_cosh hint_exp hcosh_le
    _ = Real.sqrt ((1 - d * q)⁻¹) := heval_exp

end SubcriticalSecondMoment

/-! ### 2. Efron–Stein variance concentration for the normalized free energy -/

section VarianceConcentration

private lemma nat_cast_choose_two_le (n : ℕ) :
    (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 : 2 * n.choose 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le (n * (n - 1)) 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h2 : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast h1
  linarith

private lemma evariance_le_lintegral_sub_const {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ} (hg : MemLp g 2 ν) (c : ℝ) :
    evariance g ν ≤ ∫⁻ y, ‖g y - c‖ₑ ^ 2 ∂ν := by
  have hsub : MemLp (fun y ↦ g y - c) 2 ν := hg.sub (memLp_const c)
  have hle : variance (fun y ↦ g y - c) ν ≤ ∫ y, (g y - c) ^ 2 ∂ν :=
    variance_le_expectation_sq hsub.aestronglyMeasurable
  have hint : Integrable (fun y ↦ (g y - c) ^ 2) ν := hsub.integrable_sq
  have heq : ENNReal.ofReal (∫ y, (g y - c) ^ 2 ∂ν) = ∫⁻ y, ‖g y - c‖ₑ ^ 2 ∂ν := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1 with y
    rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [← ofReal_variance hg, ← variance_sub_const hg.aestronglyMeasurable c]
  exact (ENNReal.ofReal_le_ofReal hle).trans heq.le

private def spinGlassNormPartitionCoords (n : ℕ) (β : ℝ)
    (x : nonDiagPairs (V := Fin n) → Bool × ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
    ∏ e : nonDiagPairs (V := Fin n),
      if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1

private lemma spinGlassNormPartitionCoords_pos (n : ℕ) (β : ℝ)
    (x : nonDiagPairs (V := Fin n) → Bool × ℝ) :
    0 < spinGlassNormPartitionCoords n β x := by
  refine mul_pos (pow_pos (by norm_num) n) (Finset.sum_pos (fun σ _ ↦ ?_) Finset.univ_nonempty)
  refine Finset.prod_pos fun e _ ↦ ?_
  by_cases hb : (x e).1 = true
  · simp only [hb, ↓reduceIte]
    have h1 : |tanhHalf β (x e).2 * edgeSpinProd σ e.1| < 1 := by
      rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_lt_one β (x e).2
    linarith [(abs_lt.mp h1).1]
  · simp [hb]

private lemma spinGlassNormPartitionCoords_comp_eq (n : ℕ) (β : ℝ)
    (q : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ)) :
    spinGlassNormPartitionCoords n β (fun e ↦ (graphEquivBool (Fin n) q.1 e, q.2 e.1)) =
      spinGlassNormPartition q.1 q.2 β := by
  classical
  let _ : Fintype q.1.edgeSet := Fintype.ofFinite q.1.edgeSet
  rw [spinGlassNormPartitionCoords, spinGlassNormPartition_def, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun σ _ ↦ ?_
  let g : Sym2 (Fin n) → ℝ := fun e ↦
    if e ∈ q.1.edgeFinset then 1 + tanhHalf β (q.2 e) * edgeSpinProd σ e else 1
  have h1 : (∏ e : nonDiagPairs (V := Fin n),
      if graphEquivBool (Fin n) q.1 e = true then
        1 + tanhHalf β (q.2 e.1) * edgeSpinProd σ e.1 else 1) =
      ∏ e ∈ nonDiagPairs (V := Fin n), g e := by
    rw [← Finset.prod_coe_sort (nonDiagPairs (V := Fin n)) g]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    dsimp only [g]
    simp only [graphEquivBool_apply_eq_true, SimpleGraph.mem_edgeFinset]
  rw [h1, Finset.prod_ite_mem, Finset.inter_eq_right.mpr (edgeFinset_subset_nonDiagPairs q.1)]

private lemma measurable_spinGlassNormPartitionCoords (n : ℕ) (β : ℝ) :
    Measurable (spinGlassNormPartitionCoords n β) := by
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ ?_)
  refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have hm_set : MeasurableSet {x : nonDiagPairs (V := Fin n) → Bool × ℝ | (x e).1 = true} :=
    (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_pi_apply e))
  exact Measurable.ite hm_set (measurable_const.add (((measurable_tanhHalf β).comp
    (measurable_snd.comp (measurable_pi_apply e))).mul measurable_const)) measurable_const

private lemma abs_log_spinGlassNormPartitionCoords_le (n : ℕ) (β : ℝ)
    (x : nonDiagPairs (V := Fin n) → Bool × ℝ) :
    |Real.log (spinGlassNormPartitionCoords n β x)| ≤
      (n.choose 2 : ℝ) * Real.log 2 + ∑ e : nonDiagPairs (V := Fin n), |β| * |(x e).2| := by
  have hpos := spinGlassNormPartitionCoords_pos n β x
  have hcard_bool : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, show Nat.card Bool = 2 from by simp,
      Nat.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hhi : spinGlassNormPartitionCoords n β x ≤ (2 : ℝ) ^ (n.choose 2) := by
    rw [spinGlassNormPartitionCoords]
    have hterm : ∀ σ : Fin n → Bool, (∏ e : nonDiagPairs (V := Fin n),
        if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1) ≤
        (2 : ℝ) ^ (n.choose 2) := fun σ ↦ by
      calc (∏ e : nonDiagPairs (V := Fin n),
            if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1)
          ≤ ∏ _e : nonDiagPairs (V := Fin n), (2 : ℝ) := by
            refine prod_le_prod_nonneg Finset.univ (fun e _ ↦ ?_) (fun e _ ↦ ?_)
            · by_cases hb : (x e).1 = true
              · simp only [hb, ↓reduceIte]
                have h1 : |tanhHalf β (x e).2 * edgeSpinProd σ e.1| ≤ 1 := by
                  rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (x e).2
                linarith [(abs_le.mp h1).1]
              · simp [hb]
            · by_cases hb : (x e).1 = true
              · simp only [hb, ↓reduceIte]
                have h1 : |tanhHalf β (x e).2 * edgeSpinProd σ e.1| ≤ 1 := by
                  rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β (x e).2
                linarith [(abs_le.mp h1).2]
              · simp [hb]
        _ = (2 : ℝ) ^ (n.choose 2) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_nonDiagPairs,
              Fintype.card_fin]
    calc (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ∏ e : nonDiagPairs (V := Fin n),
          (if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1)
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool, (2 : ℝ) ^ (n.choose 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
      _ = (2 : ℝ) ^ (n.choose 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool, ← mul_assoc,
            ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have hlo : (∏ e : nonDiagPairs (V := Fin n), Real.exp (-|β * (x e).2|)) ≤
      spinGlassNormPartitionCoords n β x := by
    rw [spinGlassNormPartitionCoords]
    have hfac : ∀ (e : nonDiagPairs (V := Fin n)) (σ : Fin n → Bool),
        Real.exp (-|β * (x e).2|) ≤
          if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1 := fun e σ ↦ by
      by_cases hb : (x e).1 = true
      · simp only [hb, ↓reduceIte]
        have h1 : |tanhHalf β (x e).2 * edgeSpinProd σ e.1| = |tanhHalf β (x e).2| := by
          rw [abs_mul, abs_edgeSpinProd, mul_one]
        have h2 : 1 - |tanhHalf β (x e).2| ≤ 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 := by
          linarith [(abs_le.mp h1.le).1]
        exact (exp_neg_abs_le_one_sub_abs_tanhHalf β (x e).2).trans h2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Real.exp_le_one_iff, neg_nonpos]
        positivity
    have hterm : ∀ σ : Fin n → Bool,
        (∏ e : nonDiagPairs (V := Fin n), Real.exp (-|β * (x e).2|)) ≤
        ∏ e : nonDiagPairs (V := Fin n),
          if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1 := fun σ ↦
      prod_le_prod_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun e _ ↦ hfac e σ
    calc (∏ e : nonDiagPairs (V := Fin n), Real.exp (-|β * (x e).2|))
        = (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n *
            ∏ e : nonDiagPairs (V := Fin n), Real.exp (-|β * (x e).2|)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool,
            ∏ e : nonDiagPairs (V := Fin n), Real.exp (-|β * (x e).2|) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_bool]
      _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, ∏ e : nonDiagPairs (V := Fin n),
            (if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
  have hlog_hi : Real.log (spinGlassNormPartitionCoords n β x) ≤ (n.choose 2 : ℝ) * Real.log 2 := by
    have := Real.log_le_log hpos hhi
    rwa [Real.log_pow] at this
  have hlog_lo : -(∑ e : nonDiagPairs (V := Fin n), |β| * |(x e).2|) ≤
      Real.log (spinGlassNormPartitionCoords n β x) := by
    have := Real.log_le_log (Finset.prod_pos fun _ _ ↦ Real.exp_pos _) hlo
    rwa [Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne'),
      Finset.sum_congr rfl fun e _ ↦ Real.log_exp (-|β * (x e).2|), Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun e _ ↦ abs_mul β (x e).2] at this
  have hnonneg1 : 0 ≤ (n.choose 2 : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hnonneg2 : 0 ≤ ∑ e : nonDiagPairs (V := Fin n), |β| * |(x e).2| :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma spinGlassNormPartitionCoords_update_diff (n : ℕ) (β : ℝ)
    (x : nonDiagPairs (V := Fin n) → Bool × ℝ) (e₀ : nonDiagPairs (V := Fin n)) (y : Bool × ℝ) :
    |Real.log (spinGlassNormPartitionCoords n β (Function.update x e₀ y)) -
        Real.log (spinGlassNormPartitionCoords n β (Function.update x e₀ (false, 0)))| ≤
      if y.1 then Real.log 2 + |β| * |y.2| else 0 := by
  classical
  let x₀ := Function.update x e₀ (false, 0)
  let x₁ := Function.update x e₀ y
  have hZ₀_pos := spinGlassNormPartitionCoords_pos n β x₀
  have hZ₁_pos := spinGlassNormPartitionCoords_pos n β x₁
  let P_rem : (Fin n → Bool) → ℝ := fun σ ↦ ∏ e ∈ Finset.univ.erase e₀,
    if (x e).1 then 1 + tanhHalf β (x e).2 * edgeSpinProd σ e.1 else 1
  have hP_pos : ∀ σ : Fin n → Bool, 0 < P_rem σ := fun σ ↦
    Finset.prod_pos fun e _ ↦ by
      by_cases hb : (x e).1 = true
      · simp only [hb, ↓reduceIte]
        have h1 : |tanhHalf β (x e).2 * edgeSpinProd σ e.1| < 1 := by
          rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_lt_one β (x e).2
        linarith [(abs_lt.mp h1).1]
      · simp [hb]
  have hZ₀_eq : spinGlassNormPartitionCoords n β x₀ =
      (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool, P_rem σ := by
    rw [spinGlassNormPartitionCoords]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have he₀ : (if (x₀ e₀).1 then 1 + tanhHalf β (x₀ e₀).2 * edgeSpinProd σ e₀.1 else 1) = 1 := by
      simp [x₀]
    rw [he₀, one_mul]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp [x₀, Function.update_of_ne hne]
  have hZ₁_eq : spinGlassNormPartitionCoords n β x₁ = (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
      (if y.1 then 1 + tanhHalf β y.2 * edgeSpinProd σ e₀.1 else 1) * P_rem σ := by
    rw [spinGlassNormPartitionCoords]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    have he₀ : x₁ e₀ = y := Function.update_self e₀ y x
    rw [he₀]
    congr 1
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
    simp [x₁, Function.update_of_ne hne]
  cases hy : y.1
  · have hsame : spinGlassNormPartitionCoords n β x₁ = spinGlassNormPartitionCoords n β x₀ := by
      rw [hZ₁_eq, hZ₀_eq]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ by simp [hy]
    simp only [x₁, x₀] at hsame
    rw [hsame, sub_self, abs_zero]
    simp
  · simp only [↓reduceIte]
    have hup : spinGlassNormPartitionCoords n β x₁ ≤ 2 * spinGlassNormPartitionCoords n β x₀ := by
      rw [hZ₁_eq, hZ₀_eq, mul_left_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simp only [hy, ↓reduceIte]
      have h1 : |tanhHalf β y.2 * edgeSpinProd σ e₀.1| ≤ 1 := by
        rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_le_one β y.2
      have hle2 : 1 + tanhHalf β y.2 * edgeSpinProd σ e₀.1 ≤ 2 := by linarith [(abs_le.mp h1).2]
      exact mul_le_mul_of_nonneg_right hle2 (hP_pos σ).le
    have hlo : Real.exp (-|β * y.2|) * spinGlassNormPartitionCoords n β x₀ ≤
        spinGlassNormPartitionCoords n β x₁ := by
      rw [hZ₁_eq, hZ₀_eq, mul_left_comm (Real.exp (-|β * y.2|))]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) n)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      simp only [hy, ↓reduceIte]
      have h1 : |tanhHalf β y.2 * edgeSpinProd σ e₀.1| = |tanhHalf β y.2| := by
        rw [abs_mul, abs_edgeSpinProd, mul_one]
      have h2 : Real.exp (-|β * y.2|) ≤ 1 + tanhHalf β y.2 * edgeSpinProd σ e₀.1 :=
        (exp_neg_abs_le_one_sub_abs_tanhHalf β y.2).trans (by linarith [(abs_le.mp h1.le).1])
      exact mul_le_mul_of_nonneg_right h2 (hP_pos σ).le
    have hlog_hi : Real.log (spinGlassNormPartitionCoords n β x₁) -
        Real.log (spinGlassNormPartitionCoords n β x₀) ≤ Real.log 2 := by
      have := Real.log_le_log hZ₁_pos hup
      rw [Real.log_mul two_ne_zero hZ₀_pos.ne'] at this
      linarith
    have hlog_lo : -(|β| * |y.2|) ≤ Real.log (spinGlassNormPartitionCoords n β x₁) -
        Real.log (spinGlassNormPartitionCoords n β x₀) := by
      have := Real.log_le_log (mul_pos (Real.exp_pos _) hZ₀_pos) hlo
      rw [Real.log_mul (Real.exp_pos _).ne' hZ₀_pos.ne', Real.log_exp, abs_mul] at this
      linarith
    have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ |β| * |y.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma measurePreserving_graphCouplingToCoords (n : ℕ) (p : unitInterval) :
    MeasurePreserving (fun q : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        (fun e : nonDiagPairs (V := Fin n) ↦ (graphEquivBool (Fin n) q.1 e, q.2 e.1)))
      ((SimpleGraph.binomialRandom (Fin n) p).prod
        (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)))
      (Measure.pi fun _ : nonDiagPairs (V := Fin n) ↦
        (Ber((true : Bool), false, p)).prod (gaussianReal 0 1)) := by
  let P := nonDiagPairs (V := Fin n)
  let q : Sym2 (Fin n) → Prop := fun e ↦ e ∈ (P : Set (Sym2 (Fin n)))
  let μ_B : Measure (P → Bool) := Measure.pi fun _ : P ↦ Ber((true : Bool), false, p)
  have hmp_G : MeasurePreserving (graphEquivBool (Fin n))
      (SimpleGraph.binomialRandom (Fin n) p) μ_B := measurePreserving_graphEquivBool p
  have hpi_eq : (Measure.pi fun _ : P ↦ gaussianReal 0 1) =
      @Measure.pi (Subtype q) _ (Subtype.fintype q) _ (fun _ ↦ gaussianReal 0 1) := by
    congr; exact Subsingleton.elim _ _
  have hmp_J : MeasurePreserving (fun (J : Sym2 (Fin n) → ℝ) (e : P) ↦ J e.1)
      (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
      (Measure.pi fun _ : P ↦ gaussianReal 0 1) := by
    rw [treeSpinGlassMeasure_def, hpi_eq]
    exact measurePreserving_fst.comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Sym2 (Fin n) ↦ gaussianReal 0 1) q)
  have hmp_prod := hmp_G.prod hmp_J
  have hmp_arrow := (measurePreserving_arrowProdEquivProdArrow Bool ℝ P
    (fun _ ↦ Ber((true : Bool), false, p)) (fun _ ↦ gaussianReal 0 1)).symm
  exact hmp_arrow.comp hmp_prod

private lemma memLp_log_spinGlassNormPartitionCoords (n : ℕ) (β : ℝ) (p : unitInterval) :
    MemLp (fun x : nonDiagPairs (V := Fin n) → Bool × ℝ ↦
        (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β x)) 2
      (Measure.pi fun _ : nonDiagPairs (V := Fin n) ↦
        (Ber((true : Bool), false, p)).prod (gaussianReal 0 1)) := by
  let P := nonDiagPairs (V := Fin n)
  let ν : Measure (Bool × ℝ) := (Ber((true : Bool), false, p)).prod (gaussianReal 0 1)
  let μ_pi : Measure (P → Bool × ℝ) := Measure.pi fun _ : P ↦ ν
  have hcoord : ∀ e : P, MemLp (fun x : P → Bool × ℝ ↦ |β| * |(x e).2|) 2 μ_pi := fun e ↦ by
    have hmp : MeasurePreserving (fun x : P → Bool × ℝ ↦ (x e).2) μ_pi (gaussianReal 0 1) :=
      measurePreserving_snd.comp (measurePreserving_eval (fun _ : P ↦ ν) e)
    have hid : MemLp (fun z : ℝ ↦ |β| * |z|) 2 (gaussianReal 0 1) := by
      have h1 : MemLp (fun z : ℝ ↦ ‖z‖) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' 2 (by simp)).norm
      simpa only [Real.norm_eq_abs] using h1.const_mul |β|
    exact hid.comp_measurePreserving hmp
  have hmaj : MemLp (fun x : P → Bool × ℝ ↦
      (1 / (n : ℝ)) * ((n.choose 2 : ℝ) * Real.log 2 + ∑ e : P, |β| * |(x e).2|)) 2 μ_pi := by
    have hsum : MemLp (fun x : P → Bool × ℝ ↦ ∑ e : P, |β| * |(x e).2|) 2 μ_pi :=
      memLp_finsetSum Finset.univ fun e _ ↦ hcoord e
    have heq : (fun x : P → Bool × ℝ ↦ (n.choose 2 : ℝ) * Real.log 2 +
          ∑ e : P, |β| * |(x e).2|) =
        (fun _ ↦ (n.choose 2 : ℝ) * Real.log 2) + fun x ↦ ∑ e : P, |β| * |(x e).2| := rfl
    exact (heq ▸ (memLp_const ((n.choose 2 : ℝ) * Real.log 2)).add hsum).const_mul (1 / (n : ℝ))
  have hm : AEStronglyMeasurable (fun x : P → Bool × ℝ ↦
      (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β x)) μ_pi :=
    (measurable_const.mul (measurable_spinGlassNormPartitionCoords n β).log).aestronglyMeasurable
  refine hmaj.mono' hm (ae_of_all μ_pi fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
  exact mul_le_mul_of_nonneg_left (abs_log_spinGlassNormPartitionCoords_le n β x) (by positivity)

/-- **Efron–Stein log-partition variance bound**: for every $\beta \in \mathbb{R}$, $d > 0$,
and $n \ge 1$, the variance of $\frac{1}{n} \ln \widetilde{Z}_{G, J, \beta}$ under
$G(n, p_n(d)) \otimes \mathcal{N}(0, 1)^{\otimes \mathrm{Sym}^2(\mathrm{Fin}\,n)}$ is at most
$(d \, \mathbb{E}[(\ln 2 + |\beta J_0|)^2] / 2) / n$. -/
theorem variance_log_spinGlassNormPartition_le (β : ℝ) {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    variance (fun p : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        (1 / (n : ℝ)) * Real.log (spinGlassNormPartition p.1 p.2 β))
      ((SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)).prod
        (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))) ≤
      (d * (∫ x : ℝ, (Real.log 2 + |β| * |x|) ^ 2 ∂gaussianReal 0 1) / 2) / (n : ℝ) := by
  let P := nonDiagPairs (V := Fin n)
  let p_n := eaEdgeProb d n
  let ν : Measure (Bool × ℝ) := (Ber((true : Bool), false, p_n)).prod (gaussianReal 0 1)
  let μ_pi : Measure (P → Bool × ℝ) := Measure.pi fun _ : P ↦ ν
  let f : (P → Bool × ℝ) → ℝ := fun x ↦
    (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β x)
  have hf_meas : Measurable f :=
    measurable_const.mul (measurable_spinGlassNormPartitionCoords n β).log
  have hf_lp : MemLp f 2 μ_pi := memLp_log_spinGlassNormPartitionCoords n β p_n
  have hmp := measurePreserving_graphCouplingToCoords n p_n
  have hvar_eq : variance (fun p : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        (1 / (n : ℝ)) * Real.log (spinGlassNormPartition p.1 p.2 β))
      ((SimpleGraph.binomialRandom (Fin n) p_n).prod
        (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))) = variance f μ_pi := by
    have hcomp : (fun q : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
          (1 / (n : ℝ)) * Real.log (spinGlassNormPartition q.1 q.2 β)) =
        fun q ↦ f (fun e ↦ (graphEquivBool (Fin n) q.1 e, q.2 e.1)) := funext fun q ↦ by
      dsimp only [f]; rw [spinGlassNormPartitionCoords_comp_eq]
    rw [hcomp, hmp.variance_fun_comp hf_meas.aemeasurable]
  let I : ℝ := ∫ x : ℝ, (Real.log 2 + |β| * |x|) ^ 2 ∂gaussianReal 0 1
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_int : Integrable (fun x : ℝ ↦ (Real.log 2 + |β| * |x|) ^ 2) (gaussianReal 0 1) := by
    have h1 : MemLp (fun z : ℝ ↦ Real.log 2 + |β| * |z|) 2 (gaussianReal 0 1) := by
      have hz : MemLp (fun z : ℝ ↦ ‖z‖) 2 (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' 2 (by simp)).norm
      have hz' : MemLp (fun z : ℝ ↦ |β| * |z|) 2 (gaussianReal 0 1) := by
        simpa only [Real.norm_eq_abs] using hz.const_mul |β|
      have heq : (fun z : ℝ ↦ Real.log 2 + |β| * |z|) =
          (fun _ ↦ Real.log 2) + fun z ↦ |β| * |z| := rfl
      exact heq ▸ (memLp_const (Real.log 2)).add hz'
    exact h1.integrable_sq
  let B : Bool × ℝ → ℝ := fun y ↦
    (if y.1 then (1 / (n : ℝ)) ^ 2 else 0) * (Real.log 2 + |β| * |y.2|) ^ 2
  have hB_int : Integrable B ν := by
    dsimp only [B, ν]
    exact (Integrable.of_finite (f := fun b : Bool ↦ if b then (1 / (n : ℝ)) ^ 2 else 0)
      (μ := Ber((true : Bool), false, p_n))).mul_prod hI_int
  have hB_integral : ∫ y : Bool × ℝ, B y ∂ν = (p_n : ℝ) * (1 / (n : ℝ)) ^ 2 * I := by
    change ∫ y : Bool × ℝ, (if y.1 then (1 / (n : ℝ)) ^ 2 else 0) *
      (Real.log 2 + |β| * |y.2|) ^ 2 ∂(Ber((true : Bool), false, p_n)).prod (gaussianReal 0 1) = _
    rw [integral_prod_mul (f := fun b : Bool ↦ if b then (1 / (n : ℝ)) ^ 2 else 0)
        (g := fun z : ℝ ↦ (Real.log 2 + |β| * |z|) ^ 2),
      integral_bernoulliMeasure (true : Bool) false p_n
        (fun b ↦ if b then (1 / (n : ℝ)) ^ 2 else 0)]
    simp [smul_eq_mul, I, mul_assoc]
  have hslice_bound : ∀ (e₀ : P) (x : P → Bool × ℝ),
      evariance (fun y ↦ f (Function.update x e₀ y)) ν ≤
        ENNReal.ofReal ((p_n : ℝ) * (1 / (n : ℝ)) ^ 2 * I) := fun e₀ x ↦ by
    let c := f (Function.update x e₀ (false, 0))
    have hdiff : ∀ y : Bool × ℝ, ‖f (Function.update x e₀ y) - c‖ ≤
        if y.1 then (1 / (n : ℝ)) * (Real.log 2 + |β| * |y.2|) else 0 := fun y ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [f, c]
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
      have hupd := spinGlassNormPartitionCoords_update_diff n β x e₀ y
      cases hy : y.1
      · simp only [hy] at hupd ⊢
        simp [le_antisymm hupd (abs_nonneg _)]
      · simp only [hy, ↓reduceIte] at hupd ⊢
        exact mul_le_mul_of_nonneg_left hupd (by positivity)
    have hmem_slice : MemLp (fun y : Bool × ℝ ↦ f (Function.update x e₀ y)) 2 ν := by
      have hm_upd : Measurable (fun y : Bool × ℝ ↦ Function.update x e₀ y) :=
        measurable_pi_iff.mpr fun e ↦ by
          by_cases he : e = e₀
          · subst he; simp only [Function.update_self]; exact measurable_id
          · simp [Function.update_of_ne he]
      have hm_slice : AEStronglyMeasurable (fun y : Bool × ℝ ↦ f (Function.update x e₀ y) - c) ν :=
        ((hf_meas.comp hm_upd).sub measurable_const).aestronglyMeasurable
      have hmaj_lp : MemLp (fun y : Bool × ℝ ↦ (1 / (n : ℝ)) * (Real.log 2 + |β| * |y.2|)) 2 ν := by
        have hz : MemLp (fun y : Bool × ℝ ↦ ‖y.2‖) 2 ν :=
          ((memLp_id_gaussianReal' 2 (by simp)).norm).comp_measurePreserving measurePreserving_snd
        have hz' : MemLp (fun y : Bool × ℝ ↦ |β| * |y.2|) 2 ν := by
          simpa only [Real.norm_eq_abs] using hz.const_mul |β|
        have heq : (fun y : Bool × ℝ ↦ Real.log 2 + |β| * |y.2|) =
            (fun _ ↦ Real.log 2) + fun y ↦ |β| * |y.2| := rfl
        exact (heq ▸ (memLp_const (Real.log 2)).add hz').const_mul (1 / (n : ℝ))
      have hsub_lp : MemLp (fun y : Bool × ℝ ↦ f (Function.update x e₀ y) - c) 2 ν := by
        refine hmaj_lp.mono' hm_slice (ae_of_all ν fun y ↦ ?_)
        have h0 := hdiff y
        by_cases hy : y.1 = true
        · simpa [hy] using h0
        · simp only [hy] at h0
          have hnn : 0 ≤ (1 / (n : ℝ)) * (Real.log 2 + |β| * |y.2|) := by
            have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            positivity
          exact h0.trans hnn
      have hadd : (fun y : Bool × ℝ ↦ f (Function.update x e₀ y)) =
          (fun y ↦ f (Function.update x e₀ y) - c) + fun _ ↦ c := by ext y; simp
      rw [hadd]
      exact hsub_lp.add (memLp_const c)
    have hev1 := evariance_le_lintegral_sub_const hmem_slice c
    have hev2 : ∫⁻ y : Bool × ℝ, ‖f (Function.update x e₀ y) - c‖ₑ ^ 2 ∂ν ≤
        ∫⁻ y : Bool × ℝ, ENNReal.ofReal (B y) ∂ν := by
      refine lintegral_mono fun y ↦ ?_
      rw [← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 := hdiff y
      cases hy : y.1
      · simp only [hy, B] at h0 ⊢
        have hzero : |f (Function.update x e₀ y) - c| = 0 := by
          simpa [Real.norm_eq_abs] using h0
        rw [abs_eq_zero.mp hzero]; simp
      · simp only [hy, ↓reduceIte, B] at h0 ⊢
        rw [Real.norm_eq_abs] at h0
        have hsq := sq_le_sq' (by linarith [abs_nonneg (f (Function.update x e₀ y) - c)]) h0
        rw [sq_abs] at hsq
        rwa [mul_pow] at hsq
    have hev3 : ∫⁻ y : Bool × ℝ, ENNReal.ofReal (B y) ∂ν =
        ENNReal.ofReal ((p_n : ℝ) * (1 / (n : ℝ)) ^ 2 * I) := by
      have hB_nn : ∀ y : Bool × ℝ, 0 ≤ B y := fun y ↦ by
        dsimp only [B]; exact mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hB_int (ae_of_all ν hB_nn), hB_integral]
    exact hev1.trans (hev2.trans hev3.le)
  have hef := TauCeti.Probability.efronStein (fun _ : P ↦ ν) hf_meas hf_lp
  have hsum_ev : evariance f μ_pi ≤
      ENNReal.ofReal (((n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2) * I) := by
    calc evariance f μ_pi
        ≤ ∑ e₀ : P, ∫⁻ x, evariance (fun y ↦ f (Function.update x e₀ y)) ν ∂μ_pi := hef
      _ ≤ ∑ _e₀ : P, ∫⁻ _x, ENNReal.ofReal ((p_n : ℝ) * (1 / (n : ℝ)) ^ 2 * I) ∂μ_pi :=
          Finset.sum_le_sum fun e₀ _ ↦ lintegral_mono fun x ↦ hslice_bound e₀ x
      _ = (Fintype.card P : ℝ≥0∞) * ENNReal.ofReal ((p_n : ℝ) * (1 / (n : ℝ)) ^ 2 * I) := by
          simp [lintegral_const, measure_univ]
      _ = ENNReal.ofReal (((n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2) * I) := by
          have hcard : Fintype.card P = n.choose 2 := by
            dsimp only [P]; rw [Fintype.card_coe, card_nonDiagPairs, Fintype.card_fin]
          rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hvar_le_ev : variance f μ_pi ≤ ((n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2) * I := by
    have hnn : 0 ≤ ((n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2) * I :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p_n))
        (sq_nonneg _)) hI_nonneg
    rw [variance]
    exact ENNReal.toReal_le_of_le_ofReal hnn hsum_ev
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_le : (p_n : ℝ) ≤ d / (n : ℝ) := by
    dsimp only [p_n]; rw [eaEdgeProb_coe]; exact max_le (div_nonneg hd.le hn_pos.le)
      (min_le_left _ _)
  have hcoef : (n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2 ≤ (d / 2) / (n : ℝ) := by
    have hp_nn : 0 ≤ (p_n : ℝ) := unitInterval.nonneg p_n
    calc (n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2
        ≤ ((n : ℝ) ^ 2 / 2) * (d / (n : ℝ)) / (n : ℝ) ^ 2 := by
          gcongr; exact nat_cast_choose_two_le n
      _ = (d / 2) / (n : ℝ) := by field_simp [hn_pos.ne']
  rw [hvar_eq]
  calc variance f μ_pi
      ≤ ((n.choose 2 : ℝ) * (p_n : ℝ) / (n : ℝ) ^ 2) * I := hvar_le_ev
    _ ≤ ((d / 2) / (n : ℝ)) * I := mul_le_mul_of_nonneg_right hcoef hI_nonneg
    _ = (d * I / 2) / (n : ℝ) := by ring

end VarianceConcentration

/-! ### 3. Subcritical free energy evaluation and analyticity -/

section SubcriticalFreeEnergyAndAnalyticity

private lemma measurable_prod_spinGlassNormPartition (n : ℕ) (β : ℝ) :
    Measurable (fun p : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
      spinGlassNormPartition p.1 p.2 β) := by
  let _ := measurableSingletonClass_simpleGraph (Fin n)
  have heq : (fun p : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        spinGlassNormPartition p.1 p.2 β) =
      fun p ↦ spinGlassNormPartitionCoords n β
        (fun e ↦ (graphEquivBool (Fin n) p.1 e, p.2 e.1)) := funext fun p ↦ by
    rw [spinGlassNormPartitionCoords_comp_eq]
  rw [heq]
  refine (measurable_spinGlassNormPartitionCoords n β).comp ?_
  refine measurable_pi_iff.mpr fun e ↦ ?_
  exact ((measurable_of_countable (fun G : SimpleGraph (Fin n) ↦
      graphEquivBool (Fin n) G e)).comp measurable_fst).prodMk
    ((measurable_pi_apply e.1).comp measurable_snd)

private lemma integrable_prod_log_spinGlassNormPartition (n : ℕ) (β : ℝ) (p : unitInterval) :
    Integrable (fun q : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        (1 / (n : ℝ)) * Real.log (spinGlassNormPartition q.1 q.2 β))
      ((SimpleGraph.binomialRandom (Fin n) p).prod
        (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))) := by
  let P := nonDiagPairs (V := Fin n)
  let ν : Measure (Bool × ℝ) := (Ber((true : Bool), false, p)).prod (gaussianReal 0 1)
  let μ_pi : Measure (P → Bool × ℝ) := Measure.pi fun _ : P ↦ ν
  have hint_pi : Integrable (fun x : P → Bool × ℝ ↦
      (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β x)) μ_pi :=
    (memLp_log_spinGlassNormPartitionCoords n β p).integrable one_le_two
  have heq : (fun q : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) ↦
        (1 / (n : ℝ)) * Real.log (spinGlassNormPartition q.1 q.2 β)) =
      fun q ↦ (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β
        (fun e ↦ (graphEquivBool (Fin n) q.1 e, q.2 e.1))) := funext fun q ↦ by
    rw [spinGlassNormPartitionCoords_comp_eq]
  rw [heq]
  exact (measurePreserving_graphCouplingToCoords n p).integrable_comp_of_integrable hint_pi

private lemma measureReal_ge_half_of_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ_int : Integrable Z μ)
    (hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) μ)
    (hZ_mean : ∫ ω, Z ω ∂μ = 1) {C : ℝ} (hC : 0 < C)
    (hZ_sq_le : ∫ ω, Z ω ^ 2 ∂μ ≤ C) :
    1 / (4 * C) ≤ μ.real {ω | (1 / 2 : ℝ) ≤ Z ω} := by
  let E : Set Ω := {ω | (1 / 2 : ℝ) ≤ Z ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hZ_meas
  have hZ_split : ∀ ω, Z ω = E.indicator Z ω + Eᶜ.indicator Z ω := fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [hω]
  have hE_int : Integrable (E.indicator Z) μ := hZ_int.indicator hE_meas
  have hEc_int : Integrable (Eᶜ.indicator Z) μ := hZ_int.indicator hE_meas.compl
  have hEc_le : ∫ ω, Eᶜ.indicator Z ω ∂μ ≤ 1 / 2 := by
    have hpt : ∀ ω, Eᶜ.indicator Z ω ≤ (1 / 2 : ℝ) := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp [hω]
      · simp only [Set.mem_compl_iff, hω, not_false_eq_true, Set.indicator_of_mem]
        exact le_of_not_ge (by simpa [E] using hω)
    exact (integral_mono hEc_int (integrable_const _) hpt).trans (by simp)
  have hE_ge : 1 / 2 ≤ ∫ ω, E.indicator Z ω ∂μ := by
    have h1 : ∫ ω, Z ω ∂μ = ∫ ω, E.indicator Z ω ∂μ + ∫ ω, Eᶜ.indicator Z ω ∂μ := by
      conv_lhs => rw [funext hZ_split]
      exact integral_add hE_int hEc_int
    linarith
  have hpt_amgm : ∀ ω, E.indicator Z ω ≤ Z ω ^ 2 / (4 * C) + E.indicator (fun _ ↦ C) ω :=
    fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω]
        have hsub : Z ω ^ 2 / (4 * C) + C - Z ω = (Z ω - 2 * C) ^ 2 / (4 * C) := by
          field_simp [hC.ne']; ring
        have hnn : 0 ≤ (Z ω - 2 * C) ^ 2 / (4 * C) := div_nonneg (sq_nonneg _) (by positivity)
        linarith
      · simp only [Set.indicator_of_notMem hω, add_zero]
        exact div_nonneg (sq_nonneg _) (by positivity)
  have hC_int : Integrable (E.indicator (fun _ ↦ C)) μ := (integrable_const C).indicator hE_meas
  have hsum_int : Integrable (fun ω ↦ Z ω ^ 2 / (4 * C) + E.indicator (fun _ ↦ C) ω) μ :=
    (hZ_sq_int.div_const (4 * C)).add hC_int
  have hmono := integral_mono hE_int hsum_int hpt_amgm
  rw [integral_add (hZ_sq_int.div_const (4 * C)) hC_int, integral_div,
    integral_indicator_const C hE_meas, smul_eq_mul] at hmono
  have hsq_bound : (∫ ω, Z ω ^ 2 ∂μ) / (4 * C) ≤ 1 / 4 := by
    calc (∫ ω, Z ω ^ 2 ∂μ) / (4 * C) ≤ C / (4 * C) :=
          div_le_div_of_nonneg_right hZ_sq_le (by positivity)
      _ = 1 / 4 := by field_simp [hC.ne']
  have hfinal : 1 / 4 ≤ μ.real E * C := by linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * C)]
  linarith

private lemma tendsto_eaNormFreeEnergy_zero {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hlt : ENNReal.ofReal d < eaThreshold β) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n),
        (∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassNormPartition G J β)
          ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n))
      Filter.atTop (𝓝 0) := by
  let v : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n),
    (∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassNormPartition G J β)
      ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
    ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)
  have hv_nonpos : ∀ n : ℕ, v n ≤ 0 := fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (integral_nonpos fun G ↦ integral_log_spinGlassNormPartition_nonpos G β)
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  let C : ℝ := max 1 (Real.sqrt ((1 - d * q)⁻¹))
  have hC_ge : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge
  let C₁ : ℝ := d * (∫ x : ℝ, (Real.log 2 + |β| * |x|) ^ 2 ∂gaussianReal 0 1) / 2
  have hC₁_nonneg : 0 ≤ C₁ := by
    have : 0 ≤ ∫ x : ℝ, (Real.log 2 + |β| * |x|) ^ 2 ∂gaussianReal 0 1 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [C₁]; positivity
  have h_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, -ε ≤ v n := fun ε hε ↦ by
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge d
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.log 2 / (ε / 2))
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (C₁ / ((ε / 2) ^ 2 * (1 / (4 * C))))
    refine Filter.eventually_atTop.mpr ⟨max 1 (max N₁ (max N₂ N₃)), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hdn : d ≤ (n : ℝ) := hN₁.trans (Nat.cast_le.mpr
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
    have hN₂_lt : Real.log 2 / (ε / 2) < n := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hn))))
    have hN₃_lt : C₁ / ((ε / 2) ^ 2 * (1 / (4 * C))) < n := lt_of_lt_of_le hN₃ (Nat.cast_le.mpr
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hn))))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog2_lt : Real.log 2 / (n : ℝ) < ε / 2 := (div_lt_comm₀ hn_pos (by linarith)).mpr hN₂_lt
    have hvar_lt : C₁ / (n : ℝ) / (ε / 2) ^ 2 < 1 / (4 * C) := by
      have h1 : C₁ / ((ε / 2) ^ 2 * (1 / (4 * C))) < (n : ℝ) := hN₃_lt
      have hden : 0 < (ε / 2) ^ 2 * (1 / (4 * C)) := by positivity
      have h2 : C₁ < (n : ℝ) * ((ε / 2) ^ 2 * (1 / (4 * C))) := (div_lt_iff₀ hden).mp h1
      rw [div_div, div_lt_iff₀ (by positivity)]
      linarith
    by_contra hlt_neg
    push Not at hlt_neg
    let μ_n := (SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n)).prod
      (treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
    let Z_n : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) → ℝ := fun p ↦
      spinGlassNormPartition p.1 p.2 β
    let F_n : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ) → ℝ := fun p ↦
      (1 / (n : ℝ)) * Real.log (spinGlassNormPartition p.1 p.2 β)
    have hZ_meas : Measurable Z_n := measurable_prod_spinGlassNormPartition n β
    have hZ_bound : ∀ p : SimpleGraph (Fin n) × (Sym2 (Fin n) → ℝ),
        0 ≤ Z_n p ∧ Z_n p ≤ (2 : ℝ) ^ (n.choose 2) := fun p ↦ by
      classical
      let _ : Fintype p.1.edgeSet := Fintype.ofFinite p.1.edgeSet
      refine ⟨(spinGlassNormPartition_pos p.1 p.2 β).le, ?_⟩
      have hle := spinGlassNormPartition_le_two_pow p.1 p.2 β
      have hcard : p.1.edgeFinset.card ≤ n.choose 2 := by
        have := Finset.card_le_card (edgeFinset_subset_nonDiagPairs p.1)
        rwa [card_nonDiagPairs, Fintype.card_fin] at this
      exact hle.trans (pow_le_pow_right₀ (by norm_num) hcard)
    have hZ_int : Integrable Z_n μ_n :=
      Integrable.of_bound hZ_meas.aestronglyMeasurable ((2 : ℝ) ^ (n.choose 2))
        (ae_of_all μ_n fun p ↦ by
          rw [Real.norm_of_nonneg (hZ_bound p).1]; exact (hZ_bound p).2)
    have hZ_sq_int : Integrable (fun p ↦ Z_n p ^ 2) μ_n :=
      Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable
        (((2 : ℝ) ^ (n.choose 2)) ^ 2) (ae_of_all μ_n fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hZ_bound p).1 (hZ_bound p).2 2)
    have hZ_mean : ∫ p, Z_n p ∂μ_n = 1 := by
      rw [integral_prod Z_n hZ_int]
      simp_rw [Z_n, integral_spinGlassNormPartition_eq_one]
      simp
    have hZ_sq_le : ∫ p, Z_n p ^ 2 ∂μ_n ≤ C := by
      rw [integral_prod (fun p ↦ Z_n p ^ 2) hZ_sq_int]
      exact (integral_sq_spinGlassNormPartition_le hβ hd hlt hn1 hdn).trans (le_max_right _ _)
    have hPZ : 1 / (4 * C) ≤ μ_n.real {p | (1 / 2 : ℝ) ≤ Z_n p} :=
      measureReal_ge_half_of_second_moment hZ_meas hZ_int hZ_sq_int hZ_mean hC_pos hZ_sq_le
    have hF_int : Integrable F_n μ_n :=
      integrable_prod_log_spinGlassNormPartition n β (eaEdgeProb d n)
    have hF_mean : ∫ p, F_n p ∂μ_n = v n := by
      rw [integral_prod F_n hF_int]
      simp_rw [F_n, integral_const_mul]
      rfl
    have hF_lp : MemLp F_n 2 μ_n := by
      have hcomp : F_n = fun q ↦ (1 / (n : ℝ)) * Real.log (spinGlassNormPartitionCoords n β
          (fun e ↦ (graphEquivBool (Fin n) q.1 e, q.2 e.1))) := funext fun q ↦ by
        dsimp only [F_n]; rw [spinGlassNormPartitionCoords_comp_eq]
      rw [hcomp]
      exact (memLp_log_spinGlassNormPartitionCoords n β (eaEdgeProb d n)).comp_measurePreserving
        (measurePreserving_graphCouplingToCoords n (eaEdgeProb d n))
    have hsub : {p | (1 / 2 : ℝ) ≤ Z_n p} ⊆ {p | ε / 2 ≤ |F_n p - ∫ q, F_n q ∂μ_n|} :=
      fun p hp ↦ by
        have hlog_ge : -Real.log 2 ≤ Real.log (Z_n p) := by
          have := Real.log_le_log (by norm_num) hp
          rwa [one_div, Real.log_inv] at this
        have hF_ge : -(Real.log 2 / (n : ℝ)) ≤ F_n p := by
          dsimp only [F_n]
          rw [show -(Real.log 2 / (n : ℝ)) = (1 / (n : ℝ)) * (-Real.log 2) by ring]
          exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        rw [hF_mean]
        have hdiff_ge : ε / 2 ≤ F_n p - v n := by linarith
        exact hdiff_ge.trans (le_abs_self _)
    have hcheb : μ_n {p | ε / 2 ≤ |F_n p - ∫ q, F_n q ∂μ_n|} ≤
        ENNReal.ofReal (variance F_n μ_n / (ε / 2) ^ 2) :=
      meas_ge_le_variance_div_sq hF_lp (by linarith)
    have hvar_bound := variance_log_spinGlassNormPartition_le β hd hn1
    have hle_enn : ENNReal.ofReal (1 / (4 * C)) ≤ ENNReal.ofReal (C₁ / (n : ℝ) / (ε / 2) ^ 2) := by
      calc ENNReal.ofReal (1 / (4 * C))
          ≤ ENNReal.ofReal (μ_n.real {p | (1 / 2 : ℝ) ≤ Z_n p}) := ENNReal.ofReal_le_ofReal hPZ
        _ = μ_n {p | (1 / 2 : ℝ) ≤ Z_n p} := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ μ_n {p | ε / 2 ≤ |F_n p - ∫ q, F_n q ∂μ_n|} := measure_mono hsub
        _ ≤ ENNReal.ofReal (variance F_n μ_n / (ε / 2) ^ 2) := hcheb
        _ ≤ ENNReal.ofReal (C₁ / (n : ℝ) / (ε / 2) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar_bound (by positivity))
    have hle_real : 1 / (4 * C) ≤ C₁ / (n : ℝ) / (ε / 2) ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h_lower (ε / 2) (by linarith)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (hv_nonpos n)]
  linarith

/-- **Subcritical quenched free energy formula**: throughout the subcritical regime
$0 < d < \Delta_{\mathrm{EA}}(\beta)$ with $\beta > 0$, the quenched free energy density of the
diluted Edwards–Anderson model equals the paramagnetic replica-symmetric free energy
$\Phi_{\mathrm{RS}, 0}(\beta, d)$. -/
theorem eaQuenchedFreeEnergy_eq_phiRS0_of_lt_eaThreshold {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hlt : ENNReal.ofReal d < eaThreshold β) :
    eaQuenchedFreeEnergy β d = phiRS0 β d := by
  rw [eaQuenchedFreeEnergy_eq_phiRS0_add β hd, (tendsto_eaNormFreeEnergy_zero hβ hd hlt).limsup_eq,
    add_zero]

/-- **Subcritical analyticity of the quenched free energy**: for $\beta > 0$, the map
$d \mapsto f_{\mathrm{EA}}(\beta, d)$ is real-analytic at every $d \in (0,
  \Delta_{\mathrm{EA}}(\beta))$. -/
theorem analyticAt_eaQuenchedFreeEnergy_of_lt_eaThreshold {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hlt : ENNReal.ofReal d < eaThreshold β) :
    AnalyticAt ℝ (eaQuenchedFreeEnergy β) d := by
  have hlt_real : d < (eaThreshold β).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hd.le (eaThreshold_lt_top hβ).ne).mp hlt
  have hU : Set.Ioo (0 : ℝ) (eaThreshold β).toReal ∈ 𝓝 d := isOpen_Ioo.mem_nhds ⟨hd, hlt_real⟩
  have hcongr : eaQuenchedFreeEnergy β =ᶠ[𝓝 d] phiRS0 β := by
    refine Filter.eventually_of_mem hU fun d' hd' ↦ ?_
    have hlt' : ENNReal.ofReal d' < eaThreshold β :=
      (ENNReal.ofReal_lt_iff_lt_toReal hd'.1.le (eaThreshold_lt_top hβ).ne).mpr hd'.2
    exact eaQuenchedFreeEnergy_eq_phiRS0_of_lt_eaThreshold hβ hd'.1 hlt'
  exact (analyticAt_phiRS0 β d).congr hcongr.symm

end SubcriticalFreeEnergyAndAnalyticity

end PaperLib.ProbabilityTheory
