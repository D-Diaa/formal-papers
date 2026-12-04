module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.InterpolationCarrier

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Small-$r$ Taylor Expansion Upper Bound for Diluted Edwards–Anderson Interpolation

Second-order compensator bound, cubic single-site cavity Taylor expansion, and asymptotic
negativity of the Guerra interpolating free energy at $t = 0$ above the Kesten–Stigum
threshold $\Delta_{\mathrm{EA}}(\beta)$ for the diluted Edwards–Anderson model on $G(n, d/n)$
under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.eaInterpCompensator_neg_le`: quadratic-plus-quartic upper bound on
  $-C_{\beta, r}$ for $0 \le r \le 1/2$.
- `PaperLib.ProbabilityTheory.eaSingleSiteCavityMean_le`: sixth-order upper bound on the
  single-site cavity log-mean $\Psi_{n, \beta, d, r}^{\mathrm{cav}}$ via orthogonal Ising spin
  expansion and the cubic logarithmic bound.
- `PaperLib.ProbabilityTheory.eaInterpFreeEnergy_zero_limsup_lt_zero`: existence of $r \in
  (0, 1/2]$ with $\limsup_{n \to \infty} \Phi_{n, \beta, d, r}(0) < 0$ whenever $\beta > 0$ and
  $d > \Delta_{\mathrm{EA}}(\beta)$.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Second-order upper bound on the negative compensator -/

section CompensatorUpperBound

private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

private lemma integrable_tanhHalf_sq (β : ℝ) :
    Integrable (fun x : ℝ ↦ tanhHalf β x ^ 2) (gaussianReal 0 1) := by
  refine Integrable.of_bound ((measurable_tanhHalf β).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_one_of_abs_le_one (abs_tanhHalf_le_one β x)

/-- Quadratic-plus-quartic upper bound on `-eaInterpCompensator β r` for `0 ≤ r ≤ 1 / 2`. -/
theorem eaInterpCompensator_neg_le (β : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    -eaInterpCompensator β r ≤
      (1 / 2 : ℝ) * ((∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) * r ^ 4 + r ^ 8) := by
  have hr_abs : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; linarith
  have hint_comp := (integrable_eaInterpCompensator β hr_abs).neg
  have hint_rhs : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * (tanhHalf β x ^ 2 * r ^ 4 + r ^ 8))
      (gaussianReal 0 1) :=
    (((integrable_tanhHalf_sq β).mul_const (r ^ 4)).add (integrable_const (r ^ 8))).const_mul _
  have hpt : ∀ x : ℝ, -((1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2)) ≤
      (1 / 2 : ℝ) * (tanhHalf β x ^ 2 * r ^ 4 + r ^ 8) := fun x ↦ by
    set u : ℝ := (tanhHalf β x * r ^ 2) ^ 2
    have hth_sq : tanhHalf β x ^ 2 ≤ 1 := sq_le_one_of_abs_le_one (abs_tanhHalf_le_one β x)
    have hr4 : r ^ 4 ≤ 1 / 2 := (pow_le_pow_left₀ hr0 hr1 4).trans (by norm_num)
    have hu_eq : u = tanhHalf β x ^ 2 * r ^ 4 := by dsimp only [u]; ring
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu_le : u ≤ r ^ 4 := by rw [hu_eq]; exact mul_le_of_le_one_left (by positivity) hth_sq
    have hu_sq : u ^ 2 ≤ r ^ 8 := by
      rw [hu_eq, mul_pow, show (r ^ 4) ^ 2 = r ^ 8 by ring]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (sq_nonneg _) hth_sq)
    have hlog := neg_log_one_sub_le hu0 (hu_le.trans hr4)
    have hlog' : -Real.log (1 - u) ≤ tanhHalf β x ^ 2 * r ^ 4 + r ^ 8 := by linarith [hu_eq, hu_sq]
    linarith
  rw [eaInterpCompensator_def, ← integral_neg]
  calc ∫ x : ℝ, -((1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2)) ∂gaussianReal 0 1
      ≤ ∫ x : ℝ, (1 / 2 : ℝ) * (tanhHalf β x ^ 2 * r ^ 4 + r ^ 8) ∂gaussianReal 0 1 :=
        integral_mono hint_comp hint_rhs hpt
    _ = (1 / 2 : ℝ) * ((∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) * r ^ 4 + r ^ 8) := by
        rw [integral_const_mul, integral_add ((integrable_tanhHalf_sq β).mul_const (r ^ 4))
          (integrable_const (r ^ 8)), integral_mul_const, integral_const, probReal_univ, one_smul]

end CompensatorUpperBound

/-! ### 2. Single-site cavity Taylor upper bound -/

section SingleSiteCavityUpperBound

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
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

private lemma prod_subset_eq_prod_univ {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∏ k ∈ S, f k) = ∏ k : Fin n, if k ∈ S then f k else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private def cavityEvenNonempty (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S : Finset (Fin n) ↦ S.Nonempty ∧ Even S.card

private def cavityWeightCoeff (β r : ℝ) {n : ℕ} (b : Fin n → Bool) (J' : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  if b k then tanhHalf β (J' k) * r else 0

private def cavityExpandTerm (β r : ℝ) {n : ℕ} (b : Fin n → Bool) (J' : Fin n → ℝ)
    (ξ : Fin n → Bool) : ℝ :=
  ∑ S ∈ cavityEvenNonempty n, (∏ k ∈ S, cavityWeightCoeff β r b J' k) * isingSpinProd S ξ

private lemma one_add_cavityExpandTerm_eq (β r : ℝ) {n : ℕ} (b : Fin n → Bool)
    (J' : Fin n → ℝ) (ξ : Fin n → Bool) :
    (1 / 2 : ℝ) * ∑ s : Bool, ∏ k : Fin n,
        (if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin s else 1) =
      1 + cavityExpandTerm β r b J' ξ := by
  let y : Fin n → ℝ := fun k ↦ cavityWeightCoeff β r b J' k * isingSpin (ξ k)
  have htrue : (∏ k : Fin n,
      (if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin true else 1)) =
      ∑ S : Finset (Fin n), ∏ k ∈ S, y k := by
    simp_rw [show ∀ k : Fin n,
      (if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin true else 1) = 1 + y k
      from fun k ↦ by cases hbk : b k <;> simp [y, cavityWeightCoeff, hbk]]
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hfalse : (∏ k : Fin n,
      (if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin false else 1)) =
      ∑ S : Finset (Fin n), (-1 : ℝ) ^ S.card * ∏ k ∈ S, y k := by
    simp_rw [show ∀ k : Fin n,
      (if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin false else 1) =
        1 + (-y k) from fun k ↦ by cases hbk : b k <;> simp [y, cavityWeightCoeff, hbk]]
    rw [Finset.prod_one_add, Finset.powerset_univ]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [Finset.prod_neg]
  have hP : ∀ S : Finset (Fin n),
      (∏ k ∈ S, y k) = (∏ k ∈ S, cavityWeightCoeff β r b J' k) * isingSpinProd S ξ := fun S ↦ by
    rw [Finset.prod_mul_distrib, isingSpinProd_def]
  rw [Fintype.sum_bool, htrue, hfalse, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hterm : (∑ S : Finset (Fin n), (1 / 2 : ℝ) *
      ((∏ k ∈ S, y k) + (-1 : ℝ) ^ S.card * ∏ k ∈ S, y k)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ Even S.card),
        (∏ k ∈ S, cavityWeightCoeff β r b J' k) * isingSpinProd S ξ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : Even S.card
    · simp only [hS, ↓reduceIte, hS.neg_one_pow, one_mul, ← hP S]; ring
    · have hodd : Odd S.card := Nat.not_even_iff_odd.mp hS
      simp only [hS, ↓reduceIte, hodd.neg_one_pow, neg_one_mul, add_neg_cancel, mul_zero]
  have he : (∅ : Finset (Fin n)) ∈
      Finset.univ.filter (fun S : Finset (Fin n) ↦ Even S.card) := by simp
  rw [hterm, ← Finset.add_sum_erase _ _ he]
  have herase : (Finset.univ.filter (fun S : Finset (Fin n) ↦ Even S.card)).erase ∅ =
      cavityEvenNonempty n := by
    ext S; simp [cavityEvenNonempty, Finset.nonempty_iff_ne_empty]
  rw [herase, Finset.prod_empty, isingSpinProd_empty, mul_one, cavityExpandTerm]

private lemma cavityFactor_bounds_local (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (b₀ : Bool) (x : ℝ)
    (ξ₀ s : Bool) :
    (if b₀ then Real.exp (-|β * x|) else 1) ≤
        (if b₀ then 1 + tanhHalf β x * r * isingSpin ξ₀ * isingSpin s else 1) ∧
      (if b₀ then 1 + tanhHalf β x * r * isingSpin ξ₀ * isingSpin s else 1) ≤ 2 := by
  cases b₀
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨le_rfl, by norm_num⟩
  · simp only [↓reduceIte]
    have habs : |tanhHalf β x * r * isingSpin ξ₀ * isingSpin s| ≤ |tanhHalf β x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg _) hr
    have hth := abs_tanhHalf_le_one β x
    exact ⟨(exp_neg_abs_le_one_sub_abs_tanhHalf β x).trans (by linarith [(abs_le.mp habs).1]),
      by linarith [(abs_le.mp habs).2]⟩

private lemma singleSite_bounds_local (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) (ξ₀ : Fin n → Bool) :
    (∏ k : Fin n, Real.exp (if b₀ k then -|β * J₀ k| else 0)) ≤
        1 + cavityExpandTerm β r b₀ J₀ ξ₀ ∧
      1 + cavityExpandTerm β r b₀ J₀ ξ₀ ≤ (2 : ℝ) ^ n := by
  rw [← one_add_cavityExpandTerm_eq]
  have hlo : ∀ s : Bool, (∏ k : Fin n, Real.exp (if b₀ k then -|β * J₀ k| else 0)) ≤
      ∏ k : Fin n, if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s
        else 1 := fun s ↦ prod_le_prod_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le)
    fun k _ ↦ by
      have hb := (cavityFactor_bounds_local β hr (b₀ k) (J₀ k) (ξ₀ k) s).1
      cases hbk : b₀ k
      · simp
      · simpa [hbk] using hb
  have hhi : ∀ s : Bool, (∏ k : Fin n,
      if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s else 1) ≤
      (2 : ℝ) ^ n := fun s ↦
    (prod_le_prod_nonneg Finset.univ (fun k _ ↦ le_trans (by cases b₀ k <;> positivity)
      (cavityFactor_bounds_local β hr (b₀ k) (J₀ k) (ξ₀ k) s).1) fun k _ ↦
      (cavityFactor_bounds_local β hr (b₀ k) (J₀ k) (ξ₀ k) s).2).trans (by simp)
  refine ⟨?_, ?_⟩
  · calc (∏ k : Fin n, Real.exp (if b₀ k then -|β * J₀ k| else 0))
        = (1 / 2 : ℝ) * ∑ _s : Bool, (∏ k : Fin n, Real.exp (if b₀ k then -|β * J₀ k| else 0)) :=
          by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hlo s) (by norm_num)
  · calc (1 / 2 : ℝ) * ∑ s : Bool, _
        ≤ (1 / 2 : ℝ) * ∑ _s : Bool, (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hhi s) (by norm_num)
      _ = (2 : ℝ) ^ n := by simp

private lemma neg_sum_ite_abs_le_log_one_add (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) (ξ₀ : Fin n → Bool) :
    -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0) ≤
      Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) := by
  have h1 := Real.log_le_log (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (singleSite_bounds_local β hr b₀ J₀ ξ₀).1
  rw [Real.log_prod fun _ _ ↦ (Real.exp_pos _).ne'] at h1
  have hsum : (∑ k : Fin n, Real.log (Real.exp (if b₀ k then -|β * J₀ k| else 0))) =
      -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.log_exp]; cases b₀ k <;> simp
  exact hsum ▸ h1

private lemma measurable_cavityExpandTerm (β r : ℝ) {n : ℕ} (b₀ : Fin n → Bool)
    (ξ₀ : Fin n → Bool) : Measurable (fun J₀ : Fin n → ℝ ↦ cavityExpandTerm β r b₀ J₀ ξ₀) := by
  simp_rw [cavityExpandTerm]
  refine Finset.measurable_sum _ fun S _ ↦ (Finset.measurable_prod S fun k _ ↦ ?_).mul
    measurable_const
  by_cases hbk : b₀ k
  · simp only [cavityWeightCoeff, hbk, ↓reduceIte]
    exact ((measurable_tanhHalf β).comp (measurable_pi_apply k)).mul measurable_const
  · simp only [cavityWeightCoeff, hbk, Bool.false_eq_true, ↓reduceIte]; exact measurable_const

private lemma integrable_log_singleSite_local (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b₀ : Fin n → Bool) :
    Integrable (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
        Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let μJ₀ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmeas : Measurable (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
      Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀) := by
    rw [show (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
        Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀) = fun J₀ ↦
        ∑ ξ₀ : Fin n → Bool, μξ₀.real {ξ₀} *
          Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) from funext fun J₀ ↦ by
      rw [integral_fintype Integrable.of_finite]; rfl]
    exact Finset.measurable_sum Finset.univ fun ξ₀ _ ↦ measurable_const.mul
      ((measurable_const.add (measurable_cavityExpandTerm β r b₀ ξ₀)).log)
  have hint_eval (k : Fin n) : Integrable (fun J₀ : Fin n → ℝ ↦ |β| * |J₀ k|) μJ₀ := by
    have h1 : Integrable (fun y : ℝ ↦ |β| * |y|) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
        h1
  have hmaj : Integrable (fun J₀ : Fin n → ℝ ↦ (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k|)
      μJ₀ :=
    (integrable_const _).add (integrable_finsetSum Finset.univ fun k _ ↦ hint_eval k)
  refine hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun J₀ ↦ ?_)
  have hpt : ∀ ξ₀ : Fin n → Bool, |Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀)| ≤
      (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k| := fun ξ₀ ↦ by
    have hb := singleSite_bounds_local β hr b₀ J₀ ξ₀
    have hpos_lo : 0 < ∏ k : Fin n, Real.exp (if b₀ k then -|β * J₀ k| else 0) :=
      Finset.prod_pos fun _ _ ↦ Real.exp_pos _
    have hlo : -(∑ k : Fin n, |β| * |J₀ k|) ≤ Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) := by
      refine le_trans ?_ (neg_sum_ite_abs_le_log_one_add β hr b₀ J₀ ξ₀)
      rw [neg_le_neg_iff]
      exact Finset.sum_le_sum fun k _ ↦ by
        cases b₀ k
        · simp [mul_nonneg (abs_nonneg β) (abs_nonneg (J₀ k))]
        · simp [abs_mul]
    have hhi : Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ≤ (n : ℝ) * Real.log 2 := by
      have h1 := Real.log_le_log (lt_of_lt_of_le hpos_lo hb.1) hb.2
      rwa [Real.log_pow] at h1
    have hn2 : 0 ≤ (n : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hs : 0 ≤ ∑ k : Fin n, |β| * |J₀ k| := Finset.sum_nonneg fun k _ ↦ by positivity
    rw [abs_le]; constructor <;> linarith
  calc ‖∫ ξ₀ : Fin n → Bool, Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀‖
      ≤ ∫ ξ₀ : Fin n → Bool, ‖Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀)‖ ∂μξ₀ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ₀ : Fin n → Bool, ((n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k|) ∂μξ₀ :=
          integral_mono Integrable.of_finite (integrable_const _) fun ξ₀ ↦ by
            rw [Real.norm_eq_abs]; exact hpt ξ₀
    _ = (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k| := by simp

private lemma integral_isingSpinProd_eaFairBool (n : ℕ) (A : Finset (Fin n)) :
    (∫ ξ : Fin n → Bool, isingSpinProd A ξ ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)) =
      if A = ∅ then 1 else 0 := by
  have hfn : (fun ξ : Fin n → Bool ↦ isingSpinProd A ξ) = fun ξ ↦
      ∏ k : Fin n, (if k ∈ A then isingSpin (ξ k) else 1) := funext fun ξ ↦ by
    rw [isingSpinProd_def, prod_subset_eq_prod_univ A]
  rw [hfn, integral_fintype_prod_eq_prod
    (f := fun k (s : Bool) ↦ if k ∈ A then isingSpin s else 1)]
  by_cases hA : A = ∅
  · subst hA
    simp only [↓reduceIte, Finset.notMem_empty, integral_const, probReal_univ, one_smul,
      Finset.prod_const_one]
  · simp only [hA, ↓reduceIte]
    obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
    simp [hk₀]

private lemma integral_xi_cavityExpandTerm (β r : ℝ) {n : ℕ} (b₀ : Fin n → Bool)
    (J₀ : Fin n → ℝ) :
    ∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀
      ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) = 0 := by
  simp_rw [cavityExpandTerm]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [integral_const_mul, integral_isingSpinProd_eaFairBool]
  simp [(Finset.mem_filter.mp hS).2.1.ne_empty]

private lemma integral_xi_cavityExpandTerm_sq_ge (β r : ℝ) {n : ℕ} (b₀ : Fin n → Bool)
    (J₀ : Fin n → ℝ) :
    ∑ S ∈ Finset.univ.powersetCard 2, (∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2) ≤
      ∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let w := cavityWeightCoeff β r b₀ J₀
  have hsq : ∀ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 =
      ∑ S₁ ∈ cavityEvenNonempty n, ∑ S₂ ∈ cavityEvenNonempty n,
        ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k)) * isingSpinProd (symmDiff S₁ S₂) ξ₀ := fun ξ₀ ↦ by
    rw [cavityExpandTerm, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S₂ _ ↦ by rw [← isingSpinProd_mul S₁ S₂ ξ₀]; ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hint_inner : ∀ S₁ ∈ cavityEvenNonempty n,
      (∫ ξ₀ : Fin n → Bool, ∑ S₂ ∈ cavityEvenNonempty n,
          ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k)) * isingSpinProd (symmDiff S₁ S₂) ξ₀ ∂μξ₀) =
        ∏ k ∈ S₁, w k ^ 2 := fun S₁ hS₁ ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ S₂ ∈ cavityEvenNonempty n,
        (∫ ξ₀ : Fin n → Bool, ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k)) *
            isingSpinProd (symmDiff S₁ S₂) ξ₀ ∂μξ₀) =
          if S₂ = S₁ then (∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) else 0 := fun S₂ _ ↦ by
      rw [integral_const_mul, integral_isingSpinProd_eaFairBool]
      have hsd : symmDiff S₁ S₂ = ∅ ↔ S₂ = S₁ := by rw [Finset.symmDiff_eq_empty, eq_comm]
      by_cases heq : S₂ = S₁
      · simp [heq]
      · simp [mt hsd.mp heq, heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (cavityEvenNonempty n) S₁ _]
    simp only [hS₁, ↓reduceIte, ← sq, ← Finset.prod_pow]
  rw [Finset.sum_congr rfl hint_inner]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_)
    fun S _ _ ↦ Finset.prod_nonneg fun k _ ↦ sq_nonneg _
  rw [Finset.mem_powersetCard] at hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.card_pos.mp (by omega),
    by rw [hS.2]; exact even_two⟩

private lemma prod_symmDiff_sq_eq {n : ℕ} (w : Fin n → ℝ) (S₁ S₂ : Finset (Fin n)) :
    (∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ symmDiff S₁ S₂, w k) =
      ∏ k ∈ S₁ ∪ S₂, w k ^ 2 := by
  let f : Finset (Fin n) → Fin n → ℝ := fun S k ↦ if k ∈ S then w k else 1
  have hf : ∀ S : Finset (Fin n), (∏ k ∈ S, w k) = ∏ k : Fin n, f S k :=
    fun S ↦ prod_subset_eq_prod_univ S w
  rw [hf S₁, hf S₂, hf (symmDiff S₁ S₂), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    prod_subset_eq_prod_univ (S₁ ∪ S₂)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases h1 : k ∈ S₁ <;> by_cases h2 : k ∈ S₂ <;> simp [f, h1, h2, Finset.mem_symmDiff, sq]

private lemma card_union_ge_three {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (h1 : S₁ ∈ cavityEvenNonempty n) (h2 : S₂ ∈ cavityEvenNonempty n)
    (h3 : symmDiff S₁ S₂ ∈ cavityEvenNonempty n) : 3 ≤ (S₁ ∪ S₂).card := by
  have hcard_ge2 : ∀ S ∈ cavityEvenNonempty n, 2 ≤ S.card := fun S hS ↦ by
    obtain ⟨hne, ⟨m, hm⟩⟩ := (Finset.mem_filter.mp hS).2
    have hpos := Finset.card_pos.mpr hne; omega
  by_contra hlt
  have hle : (S₁ ∪ S₂).card ≤ 2 := by omega
  have heq1 : S₁ = S₁ ∪ S₂ :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (hle.trans (hcard_ge2 S₁ h1))
  have heq2 : S₂ = S₁ ∪ S₂ :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (hle.trans (hcard_ge2 S₂ h2))
  have hne3 := (Finset.mem_filter.mp h3).2.1
  rw [heq1.trans heq2.symm, symmDiff_self] at hne3
  exact Finset.not_nonempty_empty hne3

private lemma integral_xi_cavityExpandTerm_cube_le (β r : ℝ) {n : ℕ} (b₀ : Fin n → Bool)
    (J₀ : Fin n → ℝ) :
    ∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) ≤
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
        (4 : ℝ) ^ U.card * ∏ k ∈ U, cavityWeightCoeff β r b₀ J₀ k ^ 2 := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let w := cavityWeightCoeff β r b₀ J₀
  have hcube : ∀ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3 =
      ∑ S₁ ∈ cavityEvenNonempty n, ∑ S₂ ∈ cavityEvenNonempty n, ∑ S₃ ∈ cavityEvenNonempty n,
        ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ S₃, w k)) *
          isingSpinProd (symmDiff (symmDiff S₁ S₂) S₃) ξ₀ := fun ξ₀ ↦ by
    rw [cavityExpandTerm, show (∑ S ∈ cavityEvenNonempty n, (∏ k ∈ S,
      w k) * isingSpinProd S ξ₀) ^ 3 =
        (∑ S₁ ∈ cavityEvenNonempty n, (∏ k ∈ S₁, w k) * isingSpinProd S₁ ξ₀) *
          ((∑ S₂ ∈ cavityEvenNonempty n, (∏ k ∈ S₂, w k) * isingSpinProd S₂ ξ₀) *
            (∑ S₃ ∈ cavityEvenNonempty n, (∏ k ∈ S₃, w k) * isingSpinProd S₃ ξ₀)) by ring]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₁ _ ↦ Finset.sum_congr rfl fun S₂ _ ↦
      Finset.sum_congr rfl fun S₃ _ ↦ ?_
    calc (∏ k ∈ S₁, w k) * isingSpinProd S₁ ξ₀ *
          ((∏ k ∈ S₂, w k) * isingSpinProd S₂ ξ₀ * ((∏ k ∈ S₃, w k) * isingSpinProd S₃ ξ₀))
        = ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ S₃, w k)) *
            ((isingSpinProd S₁ ξ₀ * isingSpinProd S₂ ξ₀) * isingSpinProd S₃ ξ₀) := by ring
      _ = _ := by rw [isingSpinProd_mul, isingSpinProd_mul]
  simp_rw [hcube]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hint12 : ∀ S₁ ∈ cavityEvenNonempty n,
      (∫ ξ₀ : Fin n → Bool, ∑ S₂ ∈ cavityEvenNonempty n, ∑ S₃ ∈ cavityEvenNonempty n,
          ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ S₃, w k)) *
            isingSpinProd (symmDiff (symmDiff S₁ S₂) S₃) ξ₀ ∂μξ₀) =
        ∑ S₂ ∈ cavityEvenNonempty n, if symmDiff S₁ S₂ ∈ cavityEvenNonempty n then
          ∏ k ∈ S₁ ∪ S₂, w k ^ 2 else 0 := fun S₁ _ ↦ by
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ S₃ ∈ cavityEvenNonempty n,
        (∫ ξ₀ : Fin n → Bool, ((∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ S₃, w k)) *
            isingSpinProd (symmDiff (symmDiff S₁ S₂) S₃) ξ₀ ∂μξ₀) =
          if S₃ = symmDiff S₁ S₂ then
            (∏ k ∈ S₁, w k) * (∏ k ∈ S₂, w k) * (∏ k ∈ S₃, w k) else 0 := fun S₃ _ ↦ by
      rw [integral_const_mul, integral_isingSpinProd_eaFairBool]
      have hsd : symmDiff (symmDiff S₁ S₂) S₃ = ∅ ↔ S₃ = symmDiff S₁ S₂ := by
        rw [Finset.symmDiff_eq_empty, eq_comm]
      by_cases heq : S₃ = symmDiff S₁ S₂
      · simp [heq]
      · simp [mt hsd.mp heq, heq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (cavityEvenNonempty n) (symmDiff S₁ S₂) _]
    split_ifs with hmem
    · exact prod_symmDiff_sq_eq w S₁ S₂
    · rfl
  rw [Finset.sum_congr rfl hint12]
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (cavityEvenNonempty n ×ˢ cavityEvenNonempty n).filter fun p ↦
      symmDiff p.1 p.2 ∈ cavityEvenNonempty n
  have hrewrite : (∑ S₁ ∈ cavityEvenNonempty n, ∑ S₂ ∈ cavityEvenNonempty n,
      if symmDiff S₁ S₂ ∈ cavityEvenNonempty n then ∏ k ∈ S₁ ∪ S₂, w k ^ 2 else 0) =
      ∑ p ∈ P, ∏ k ∈ p.1 ∪ p.2, w k ^ 2 := by
    rw [← Finset.sum_product']; simp only [P, Finset.sum_filter]
  rw [hrewrite, ← Finset.sum_fiberwise_of_maps_to (s := P)
      (t := Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card))
      (g := fun p ↦ p.1 ∪ p.2) (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          card_union_ge_three hp.1.1 hp.1.2 hp.2⟩)]
  refine Finset.sum_le_sum fun U hU ↦ ?_
  have hfib_eq : (∑ p ∈ P.filter (fun p ↦ p.1 ∪ p.2 = U), ∏ k ∈ p.1 ∪ p.2, w k ^ 2) =
      ((P.filter (fun p ↦ p.1 ∪ p.2 = U)).card : ℝ) * ∏ k ∈ U, w k ^ 2 := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
  have hcard : (P.filter (fun p ↦ p.1 ∪ p.2 = U)).card ≤ 4 ^ U.card := by
    have hsub : P.filter (fun p ↦ p.1 ∪ p.2 = U) ⊆ U.powerset ×ˢ U.powerset := fun p hp ↦ by
      have hpU : p.1 ∪ p.2 = U := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset, ← hpU]
      exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
    calc (P.filter (fun p ↦ p.1 ∪ p.2 = U)).card
        ≤ (U.powerset ×ˢ U.powerset).card := Finset.card_le_card hsub
      _ = 2 ^ U.card * 2 ^ U.card := by simp [Finset.card_product, Finset.card_powerset]
      _ = 4 ^ U.card := by rw [← mul_pow]; norm_num
  rw [hfib_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
    (Finset.prod_nonneg fun k _ ↦ sq_nonneg _)

private lemma integral_b_J'_prod_cavityWeightCoeff_sq (n : ℕ) (β d r : ℝ) (U : Finset (Fin n)) :
    (∫ b : Fin n → Bool, ∫ J' : Fin n → ℝ,
        (∏ k ∈ U, cavityWeightCoeff β r b J' k ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n))) =
      ((eaCavityProb d n : ℝ) * (∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) * r ^ 2) ^
        U.card := by
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  have hJ' : ∀ b : Fin n → Bool,
      (∫ J' : Fin n → ℝ, (∏ k ∈ U, cavityWeightCoeff β r b J' k ^ 2)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
        ∏ k ∈ U, (if b k then q * r ^ 2 else 0) := fun b ↦ by
    have hfn : (fun J' : Fin n → ℝ ↦ ∏ k ∈ U, cavityWeightCoeff β r b J' k ^ 2) = fun J' ↦
        ∏ k : Fin n, if k ∈ U then
          (if b k then tanhHalf β (J' k) ^ 2 * r ^ 2 else 0) else 1 := funext fun J' ↦ by
      rw [prod_subset_eq_prod_univ U]
      exact Finset.prod_congr rfl fun k _ ↦ by
        by_cases hk : k ∈ U <;> cases hbk : b k <;> simp [hk, cavityWeightCoeff, hbk, mul_pow]
    rw [hfn, integral_fintype_prod_eq_prod
      (f := fun k (x : ℝ) ↦ if k ∈ U then (if b k then tanhHalf β x ^ 2 * r ^ 2 else 0) else 1)]
    have hfac : ∀ k : Fin n,
        (∫ x : ℝ, (if k ∈ U then (if b k then tanhHalf β x ^ 2 * r ^ 2 else 0) else 1)
            ∂gaussianReal 0 1) =
          if k ∈ U then (if b k then q * r ^ 2 else 0) else 1 := fun k ↦ by
      by_cases hk : k ∈ U
      · cases hbk : b k
        · simp [hk]
        · simp [hk, integral_mul_const, q]
      · simp [hk]
    simp_rw [hfac]; rw [← prod_subset_eq_prod_univ U]
  simp_rw [hJ']
  rw [show (fun b : Fin n → Bool ↦ ∏ k ∈ U, (if b k then q * r ^ 2 else 0)) = fun b ↦
      ∏ k : Fin n, if k ∈ U then (if b k then q * r ^ 2 else 0) else 1 from funext fun b ↦ by
    rw [prod_subset_eq_prod_univ U]]
  rw [integral_fintype_prod_eq_prod
    (f := fun k (b₀ : Bool) ↦ if k ∈ U then (if b₀ then q * r ^ 2 else 0) else 1)]
  have hbfac : ∀ k : Fin n,
      (∫ b₀ : Bool, (if k ∈ U then (if b₀ then q * r ^ 2 else 0) else 1)
          ∂Ber((true : Bool), false, eaCavityProb d n)) =
        if k ∈ U then (eaCavityProb d n : ℝ) * q * r ^ 2 else 1 := fun k ↦ by
    by_cases hk : k ∈ U
    · simp only [hk, ↓reduceIte, integral_bernoulliMeasure, Bool.false_eq_true, smul_eq_mul]; ring
    · simp [hk]
  simp_rw [hbfac]; rw [← prod_subset_eq_prod_univ U, Finset.prod_const]

private lemma n_mul_eaCavityProb_le {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 ≤ d) :
    (n : ℝ) * (eaCavityProb d n : ℝ) ≤ d := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hprob : (eaEdgeProb d n : ℝ) ≤ d / (n : ℝ) := by
    rw [eaEdgeProb_coe]; exact max_le (div_nonneg hd hnpos.le) (min_le_left _ _)
  rw [eaCavityProb_coe_of_pos hn, mul_div_cancel₀ _ hnpos.ne']
  calc ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)
      ≤ ((n : ℝ) - 1) * (d / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hprob (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    _ = (((n : ℝ) - 1) / (n : ℝ)) * d := by ring
    _ ≤ 1 * d := mul_le_mul_of_nonneg_right ((div_le_one hnpos).mpr (by linarith)) hd
    _ = d := one_mul d

private lemma sum_filter_card_ge_three_le {n : ℕ} (hn : 1 ≤ n) (d q r : ℝ)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
        (4 : ℝ) ^ U.card * ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ U.card) ≤
      (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6 := by
  let A : ℝ := 4 * d * q * r ^ 2
  let B : ℝ := d * q
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := mul_nonneg hd hq
  have hqn0 : 0 ≤ (eaCavityProb d n : ℝ) := (eaCavityProb d n).2.1
  have hAB : A ≤ B := by
    have hr2 : 4 * r ^ 2 ≤ 1 := by nlinarith
    calc A = B * (4 * r ^ 2) := by dsimp only [A, B]; ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hr2 hB0
      _ = B := mul_one B
  have hgroup : (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
        (4 : ℝ) ^ U.card * ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ U.card) =
      ∑ m ∈ Finset.Icc 3 n, (n.choose m : ℝ) * (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m := by
    simp_rw [show ∀ U : Finset (Fin n),
        (4 : ℝ) ^ U.card * ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ U.card =
          (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ U.card from fun U ↦ by
      rw [← mul_pow]; congr 1; ring]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun U : Finset (Fin n) ↦
        3 ≤ U.card)) (t := Finset.Icc 3 n) (g := Finset.card) (fun U hU ↦ by
          rw [Finset.mem_Icc]
          exact ⟨(Finset.mem_filter.mp hU).2,
            (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)⟩)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
    have hfib : (Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card)).filter
        (fun U ↦ U.card = m) = Finset.univ.powersetCard m := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun ⟨_, hcm⟩ ↦ hcm, fun hcm ↦ ⟨hcm ▸ hm3, hcm⟩⟩
    rw [hfib, Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_powersetCard.mp hU).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm : ∀ m ∈ Finset.Icc 3 n,
      (n.choose m : ℝ) * (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m ≤
        A ^ m / (m.factorial : ℝ) := fun m _ ↦ by
    have hdesc : (m.factorial : ℝ) * (n.choose m : ℝ) ≤ (n : ℝ) ^ m := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m).symm.le.trans
        (Nat.descFactorial_le_pow n m)
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hch : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) :=
      (le_div_iff₀ hmf).mpr (by linarith)
    have hbase : 4 * ((n : ℝ) * (eaCavityProb d n : ℝ)) * q * r ^ 2 ≤ A := by
      have hnq := n_mul_eaCavityProb_le hn hd
      dsimp only [A]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnq (by norm_num)) hq) (sq_nonneg r)
    have hprod0 : 0 ≤ (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m :=
      pow_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hqn0) hq) (sq_nonneg r)) m
    have hbase0 : 0 ≤ 4 * ((n : ℝ) * (eaCavityProb d n : ℝ)) * q * r ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hqn0)) hq)
        (sq_nonneg r)
    calc (n.choose m : ℝ) * (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m
        ≤ ((n : ℝ) ^ m / (m.factorial : ℝ)) * (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m :=
          mul_le_mul_of_nonneg_right hch hprod0
      _ = (4 * ((n : ℝ) * (eaCavityProb d n : ℝ)) * q * r ^ 2) ^ m / (m.factorial : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]; congr 1; ring
      _ ≤ A ^ m / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase m) hmf.le
  rw [hgroup]
  calc ∑ m ∈ Finset.Icc 3 n, (n.choose m : ℝ) * (4 * (eaCavityProb d n : ℝ) * q * r ^ 2) ^ m
      ≤ ∑ m ∈ Finset.Icc 3 n, A ^ m / (m.factorial : ℝ) := Finset.sum_le_sum hterm
    _ ≤ A ^ 3 * Real.exp B := by
        rcases lt_or_ge n 3 with hn3 | hn3
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          exact mul_nonneg (pow_nonneg hA0 3) (Real.exp_pos B).le
        · have himg : Finset.Icc 3 n = (Finset.range (n - 2)).image (· + 3) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h3, hm⟩ ↦ ⟨m -
              3, by omega, by omega⟩, fun ⟨k, hk, _⟩ ↦ ⟨by omega, by omega⟩⟩
          rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
          have hshift : ∀ k ∈ Finset.range (n - 2),
              A ^ (k + 3) / ((k + 3).factorial : ℝ) ≤ A ^ 3 * (B ^ k / (k.factorial : ℝ)) :=
            fun k _ ↦ by
              have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
              calc A ^ (k + 3) / ((k + 3).factorial : ℝ)
                  = A ^ 3 * (A ^ k / ((k + 3).factorial : ℝ)) := by rw [pow_add]; ring
                _ ≤ A ^ 3 * (B ^ k / (k.factorial : ℝ)) := mul_le_mul_of_nonneg_left
                    (div_le_div₀ (pow_nonneg hB0 k) (pow_le_pow_left₀ hA0 hAB k) hkf hfac)
                    (pow_nonneg hA0 3)
          calc ∑ k ∈ Finset.range (n - 2), A ^ (k + 3) / ((k + 3).factorial : ℝ)
              ≤ ∑ k ∈ Finset.range (n - 2), A ^ 3 * (B ^ k / (k.factorial : ℝ)) :=
                Finset.sum_le_sum hshift
            _ = A ^ 3 * ∑ k ∈ Finset.range (n - 2), B ^ k / (k.factorial : ℝ) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ A ^ 3 * Real.exp B :=
                mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hB0 (n - 2))
                  (pow_nonneg hA0 3)
    _ = (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6 := by dsimp only [A, B]; ring

private lemma eaSingleSiteCavityMean_xi_le {n : ℕ} (β : ℝ) {r : ℝ} (hr_abs : |r| ≤ 1)
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) :
    (∫ ξ₀ : Fin n → Bool, Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)) ≤
      -(1 / 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          ∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2) +
        (1 / 3 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
          (4 : ℝ) ^ U.card * ∏ k ∈ U, cavityWeightCoeff β r b₀ J₀ k ^ 2) := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  have hcubic : ∀ ξ₀ : Fin n → Bool,
      Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ≤
        cavityExpandTerm β r b₀ J₀ ξ₀ - cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 / 2 +
          cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3 / 3 := fun ξ₀ ↦ by
    have hpos : 0 < 1 + cavityExpandTerm β r b₀ J₀ ξ₀ :=
      lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
        (singleSite_bounds_local β hr_abs b₀ J₀ ξ₀).1
    exact log_one_add_le_cubic (by linarith)
  have hint1 : Integrable (fun ξ₀ : Fin n → Bool ↦ cavityExpandTerm β r b₀ J₀ ξ₀) μξ₀ :=
    Integrable.of_finite
  have hint2 : Integrable (fun ξ₀ : Fin n → Bool ↦ cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 / 2) μξ₀ :=
    Integrable.of_finite
  have hint12 : Integrable (fun ξ₀ : Fin n → Bool ↦
      cavityExpandTerm β r b₀ J₀ ξ₀ - cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 / 2) μξ₀ :=
    hint1.sub hint2
  have hint3 : Integrable (fun ξ₀ : Fin n → Bool ↦ cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3 / 3) μξ₀ :=
    Integrable.of_finite
  calc (∫ ξ₀ : Fin n → Bool, Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀)
      ≤ ∫ ξ₀ : Fin n → Bool, (cavityExpandTerm β r b₀ J₀ ξ₀ -
          cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 / 2 + cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3 / 3) ∂μξ₀ :=
        integral_mono Integrable.of_finite (hint12.add hint3) hcubic
    _ = (∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ∂μξ₀) -
          (1 / 2 : ℝ) * (∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 2 ∂μξ₀) +
          (1 / 3 : ℝ) * (∫ ξ₀ : Fin n → Bool, cavityExpandTerm β r b₀ J₀ ξ₀ ^ 3 ∂μξ₀) := by
        rw [integral_add hint12 hint3, integral_sub hint1 hint2]
        simp_rw [div_eq_mul_inv, integral_mul_const]; ring
    _ ≤ _ := by
        rw [integral_xi_cavityExpandTerm, zero_sub]
        have h2 := integral_xi_cavityExpandTerm_sq_ge β r b₀ J₀
        have h3 := integral_xi_cavityExpandTerm_cube_le β r b₀ J₀
        linarith

/-- Sixth-order upper bound on `eaSingleSiteCavityMean n β d r` for `1 ≤ n`, `0 ≤ d`,
`0 < r ≤ 1 / 2`. -/
theorem eaSingleSiteCavityMean_le {n : ℕ} (hn : 1 ≤ n) (β d : ℝ) (hd : 0 ≤ d) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    eaSingleSiteCavityMean n β d r ≤
      -(1 / 2 : ℝ) * ((n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2) *
          (∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) ^ 2 * r ^ 4 +
        (1 / 3 : ℝ) * (4 * d * (∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1)) ^ 3 *
          Real.exp (d * ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1) * r ^ 6 := by
  have hr_abs : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let μJ₀ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μb₀ := Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n)
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  have hq0 : 0 ≤ q := integral_nonneg fun x ↦ sq_nonneg _
  have hint_prod : ∀ (b₀ : Fin n → Bool) (S : Finset (Fin n)),
      Integrable (fun J₀ : Fin n → ℝ ↦ ∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2) μJ₀ :=
    fun b₀ S ↦ by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun J₀ ↦ ?_)
      · refine (Finset.measurable_prod S fun k _ ↦ ?_).aestronglyMeasurable
        by_cases hbk : b₀ k
        · simp only [cavityWeightCoeff, hbk, ↓reduceIte]
          exact (((measurable_tanhHalf β).comp (measurable_pi_apply k)).mul
            measurable_const).pow_const 2
        · simp only [cavityWeightCoeff, hbk, Bool.false_eq_true, ↓reduceIte]; exact measurable_const
      · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ ↦ sq_nonneg _)]
        refine (prod_le_prod_nonneg S (fun k _ ↦ sq_nonneg _) fun k _ ↦ ?_).trans_eq
          Finset.prod_const_one
        by_cases hbk : b₀ k
        · simp only [cavityWeightCoeff, hbk, ↓reduceIte, mul_pow]
          have hth : tanhHalf β (J₀ k) ^ 2 ≤ 1 :=
            sq_le_one_of_abs_le_one (abs_tanhHalf_le_one β (J₀ k))
          have hr2 : r ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hr_abs
          exact (mul_le_mul hth hr2 (sq_nonneg r) zero_le_one).trans_eq (one_mul 1)
        · simp [cavityWeightCoeff, hbk]
  have hint_J'_rhs : ∀ b₀ : Fin n → Bool,
      Integrable (fun J₀ : Fin n → ℝ ↦
        -(1 / 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2) +
          (1 / 3 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
            (4 : ℝ) ^ U.card * ∏ k ∈ U, cavityWeightCoeff β r b₀ J₀ k ^ 2)) μJ₀ := fun b₀ ↦
    ((integrable_finsetSum _ fun S _ ↦ hint_prod b₀ S).const_mul _).add
      ((integrable_finsetSum _ fun U _ ↦ (hint_prod b₀ U).const_mul _).const_mul _)
  have hpt_b : ∀ b₀ : Fin n → Bool,
      (∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
          Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀ ∂μJ₀) ≤
        -(1 / 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∫ J₀ : Fin n → ℝ, ∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2 ∂μJ₀) +
          (1 / 3 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
            (4 : ℝ) ^ U.card * ∫ J₀ : Fin n → ℝ,
              ∏ k ∈ U, cavityWeightCoeff β r b₀ J₀ k ^ 2 ∂μJ₀) := fun b₀ ↦ by
    calc (∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
            Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀ ∂μJ₀)
        ≤ ∫ J₀ : Fin n → ℝ, _ ∂μJ₀ :=
          integral_mono (integrable_log_singleSite_local β hr_abs b₀) (hint_J'_rhs b₀)
            (fun J₀ ↦ eaSingleSiteCavityMean_xi_le β hr_abs b₀ J₀)
      _ = _ := by
          rw [integral_add ((integrable_finsetSum _ fun S _ ↦ hint_prod b₀ S).const_mul _)
              ((integrable_finsetSum _ fun U _ ↦ (hint_prod b₀ U).const_mul _).const_mul _),
            integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun S _ ↦ hint_prod b₀ S,
            integral_finsetSum _ fun U _ ↦ (hint_prod b₀ U).const_mul _]
          congr 2; exact Finset.sum_congr rfl fun U _ ↦ integral_const_mul _ _
  have hsum2 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ S.card) =
      (n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2 * q ^ 2 * r ^ 4 := by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [eaSingleSiteCavityMean_def]
  simp only [one_add_cavityExpandTerm_eq]
  calc ∫ b₀ : Fin n → Bool, ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
          Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀ ∂μJ₀ ∂μb₀
      ≤ ∫ b₀ : Fin n → Bool, (-(1 / 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∫ J₀ : Fin n → ℝ, ∏ k ∈ S, cavityWeightCoeff β r b₀ J₀ k ^ 2 ∂μJ₀) +
          (1 / 3 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
            (4 : ℝ) ^ U.card * ∫ J₀ : Fin n → ℝ,
              ∏ k ∈ U, cavityWeightCoeff β r b₀ J₀ k ^ 2 ∂μJ₀)) ∂μb₀ :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt_b
    _ = -(1 / 2 : ℝ) * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ S.card) +
          (1 / 3 : ℝ) * (∑ U ∈ Finset.univ.filter (fun U : Finset (Fin n) ↦ 3 ≤ U.card),
            (4 : ℝ) ^ U.card * ((eaCavityProb d n : ℝ) * q * r ^ 2) ^ U.card) := by
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
          integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        dsimp only [μJ₀, μb₀]
        simp_rw [integral_const_mul, integral_b_J'_prod_cavityWeightCoeff_sq n β d r]; rfl
    _ ≤ -(1 / 2 : ℝ) * ((n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2) * q ^ 2 * r ^ 4 +
          (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6 := by
        rw [hsum2]
        have htail := mul_le_mul_of_nonneg_left
          (sum_filter_card_ge_three_le hn d q r hd hq0 hr0.le hr1) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        calc -(1 / 2 : ℝ) * ((n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2 * q ^ 2 * r ^ 4) + _
            ≤ -(1 / 2 : ℝ) * ((n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2 * q ^ 2 * r ^ 4) +
                (1 / 3 : ℝ) * ((4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6) :=
              add_le_add le_rfl htail
          _ = _ := by ring

end SingleSiteCavityUpperBound

/-! ### 3. Supercritical small-`r` negativity of the `t = 0` interpolating free energy -/

section InterpFreeEnergyZeroLimsup

private lemma eaInterpCompensator_nonpos (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    eaInterpCompensator β r ≤ 0 := by
  rw [eaInterpCompensator_def]
  refine integral_nonpos fun x ↦ mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
  have h1 := abs_tanhHalf_lt_one β x
  have hsq : (tanhHalf β x * r ^ 2) ^ 2 < 1 := by
    rw [← sq_abs (tanhHalf β x * r ^ 2), abs_mul, abs_of_nonneg (sq_nonneg r)]
    have hr2 : r ^ 2 ≤ 1 := sq_le_one_of_abs_le_one hr
    exact pow_lt_one₀ (by positivity) (by nlinarith [abs_nonneg (tanhHalf β x)]) (by norm_num)
  exact Real.log_nonpos (by linarith) (by linarith [sq_nonneg (tanhHalf β x * r ^ 2)])

private lemma neg_d_mul_integral_abs_le_eaInterpFreeEnergy_zero {n : ℕ} (hn : 1 ≤ n)
    (β : ℝ) {d : ℝ} (hd : 0 ≤ d) {r : ℝ} (hr : |r| ≤ 1) :
    -(d * ∫ x : ℝ, |β * x| ∂gaussianReal 0 1) ≤ eaInterpFreeEnergy n β d r 0 := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let μJ₀ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μb₀ := Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n)
  let Cβ : ℝ := ∫ x : ℝ, |β * x| ∂gaussianReal 0 1
  have hCβ0 : 0 ≤ Cβ := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_abs : Integrable (fun x : ℝ ↦ |β * x|) (gaussianReal 0 1) := by
    simpa [abs_mul] using
      ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
  have hint_ite : ∀ (b₀ : Fin n → Bool) (k : Fin n),
      Integrable (fun J₀ : Fin n → ℝ ↦ if b₀ k then |β * J₀ k| else 0) μJ₀ := fun b₀ k ↦ by
    by_cases hbk : b₀ k
    · simp only [hbk, ↓reduceIte]
      simpa [Function.comp_def] using
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
          hint_abs
    · simp only [hbk, Bool.false_eq_true, ↓reduceIte]; exact integrable_const 0
  have hpt_J' : ∀ b₀ : Fin n → Bool,
      -(∑ k : Fin n, if b₀ k then Cβ else 0) ≤
        ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
          Real.log (1 + cavityExpandTerm β r b₀ J₀ ξ₀) ∂μξ₀ ∂μJ₀ := fun b₀ ↦ by
    have heval : (∫ J₀ : Fin n → ℝ, -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0) ∂μJ₀) =
        -(∑ k : Fin n, if b₀ k then Cβ else 0) := by
      rw [integral_neg, integral_finsetSum Finset.univ fun k _ ↦ hint_ite b₀ k]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hbk : b₀ k
      · simp only [hbk, ↓reduceIte]
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) k
        have hmap : (∫ x : ℝ, |β * x| ∂(μJ₀.map fun J₀ : Fin n → ℝ ↦ J₀ k)) =
            ∫ J₀ : Fin n → ℝ, |β * J₀ k| ∂μJ₀ :=
          integral_map (measurable_pi_apply k).aemeasurable
            (continuous_abs.measurable.comp
              (measurable_const.mul measurable_id)).aestronglyMeasurable
        rw [hmp.map_eq] at hmap; exact hmap.symm
      · simp [hbk]
    calc -(∑ k : Fin n, if b₀ k then Cβ else 0)
        = ∫ J₀ : Fin n → ℝ, -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0) ∂μJ₀ := heval.symm
      _ ≤ _ := integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hint_ite b₀ k).neg
          (integrable_log_singleSite_local β hr b₀) fun J₀ ↦
            calc -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0)
                = ∫ _ξ₀ : Fin n → Bool, -(∑ k : Fin n, if b₀ k then |β * J₀ k| else 0) ∂μξ₀ :=
                  by simp
              _ ≤ _ := integral_mono (integrable_const _) Integrable.of_finite
                  (neg_sum_ite_abs_le_log_one_add β hr b₀ J₀)
  have hsum_b : (∫ b₀ : Fin n → Bool, -(∑ k : Fin n, if b₀ k then Cβ else 0) ∂μb₀) =
      -((n : ℝ) * (eaCavityProb d n : ℝ) * Cβ) := by
    rw [integral_neg, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ k : Fin n, (∫ b₀ : Fin n → Bool, (if b₀ k then Cβ else 0) ∂μb₀) =
        (eaCavityProb d n : ℝ) * Cβ := fun k ↦ by
      have hmp := measurePreserving_eval
        (fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n)) k
      have hmap : (∫ s : Bool, (if s then Cβ else 0) ∂(μb₀.map fun b₀ : Fin n → Bool ↦ b₀ k)) =
          ∫ b₀ : Fin n → Bool, (if b₀ k then Cβ else 0) ∂μb₀ :=
        integral_map (measurable_pi_apply k).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable
      rw [hmp.map_eq] at hmap
      rw [← hmap, integral_bernoulliMeasure]; simp only [↓reduceIte, Bool.false_eq_true,
        smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hsingle : -(d * Cβ) ≤ eaSingleSiteCavityMean n β d r := by
    rw [eaSingleSiteCavityMean_def]; simp only [one_add_cavityExpandTerm_eq]
    calc -(d * Cβ) ≤ -((n : ℝ) * (eaCavityProb d n : ℝ) * Cβ) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (n_mul_eaCavityProb_le hn hd) hCβ0)
      _ = ∫ b₀ : Fin n → Bool, -(∑ k : Fin n, if b₀ k then Cβ else 0) ∂μb₀ := hsum_b.symm
      _ ≤ _ := integral_mono Integrable.of_finite Integrable.of_finite hpt_J'
  rw [eaInterpFreeEnergy_zero_eq hn β d hr]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcomp_nonpos : (1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) *
      eaInterpCompensator β r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (eaEdgeProb d n).2.1))
      (eaInterpCompensator_nonpos β hr)
  linarith

/-- Above the Kesten–Stigum threshold `eaThreshold β < ENNReal.ofReal d` with `β > 0`, there
exists `r ∈ (0, 1 / 2]` such that `Filter.limsup (fun n ↦ eaInterpFreeEnergy n β d r 0) atTop < 0`.
-/
theorem eaInterpFreeEnergy_zero_limsup_lt_zero {β d : ℝ} (hβ : 0 < β)
    (hd : eaThreshold β < ENNReal.ofReal d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      Filter.limsup (fun n : ℕ ↦ eaInterpFreeEnergy n β d r 0) Filter.atTop < 0 := by
  have h1_lt_ea : 1 < eaThreshold β := one_lt_eaThreshold β
  have hea_lt_top : eaThreshold β < ⊤ := eaThreshold_lt_top hβ
  have hd0 : 0 < d := by
    by_contra hdle
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hdle)] at hd
    exact not_lt_zero (h1_lt_ea.trans hd)
  have htoReal_lt_d : (eaThreshold β).toReal < d := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hd
    rwa [ENNReal.toReal_ofReal hd0.le] at h
  have htoReal_pos : 0 < (eaThreshold β).toReal := by
    have h := ENNReal.toReal_strict_mono hea_lt_top.ne h1_lt_ea
    linarith [show (1 : ℝ) = (1 : ℝ≥0∞).toReal by simp]
  let q : ℝ := ∫ x : ℝ, tanhHalf β x ^ 2 ∂gaussianReal 0 1
  have hq_eq : q = (eaThreshold β).toReal⁻¹ := integral_tanhHalf_sq_gaussianReal hβ
  have hq0 : 0 < q := by rw [hq_eq]; positivity
  have hdq_gt_one : 1 < d * q := by
    rw [hq_eq, ← div_eq_mul_inv, one_lt_div htoReal_pos]; exact htoReal_lt_d
  let A : ℝ := (1 / 4 : ℝ) * d * q * (d * q - 1)
  let B : ℝ := (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) + (1 / 16 : ℝ) * d
  have hA0 : 0 < A := mul_pos (mul_pos (mul_pos (by norm_num) hd0) hq0) (sub_pos.mpr hdq_gt_one)
  have hB0 : 0 < B := by dsimp only [B]; positivity
  let r : ℝ := min (1 / 2 : ℝ) (A / (2 * B))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr_abs : |r| ≤ 1 := by rw [abs_of_pos hr0]; linarith
  let L : ℝ := (1 / 4 : ℝ) * d * (q * r ^ 4 + r ^ 8) -
    (1 / 2 : ℝ) * (d ^ 2 / 2) * q ^ 2 * r ^ 4 +
    (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6
  have hL_neg : L < 0 := by
    have hr2_le_r : r ^ 2 ≤ r := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_left (hr1.trans (by norm_num)) hr0.le).trans_eq (mul_one r)
    have hBr2 : B * r ^ 2 < A := by
      have h1 : B * r ^ 2 ≤ B * (A / (2 * B)) :=
        mul_le_mul_of_nonneg_left (hr2_le_r.trans (min_le_right _ _)) hB0.le
      have h2 : B * (A / (2 * B)) = A / 2 := by field_simp [hB0.ne']
      linarith
    have hr8 : r ^ 8 ≤ (1 / 4 : ℝ) * r ^ 6 := by
      have hr2 : r ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hr0.le hr1 2).trans (by norm_num)
      calc r ^ 8 = r ^ 6 * r ^ 2 := by ring
        _ ≤ r ^ 6 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hr2 (by positivity)
        _ = (1 / 4 : ℝ) * r ^ 6 := by ring
    have hL_le : L ≤ r ^ 4 * (-A + B * r ^ 2) := by
      calc L = r ^ 4 * (-A + (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 2) +
            (1 / 4 : ℝ) * d * r ^ 8 := by dsimp only [L, A]; ring
        _ ≤ r ^ 4 * (-A + (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 2) +
            (1 / 4 : ℝ) * d * ((1 / 4 : ℝ) * r ^ 6) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hr8 (by positivity))
        _ = r ^ 4 * (-A + B * r ^ 2) := by dsimp only [B]; ring
    exact lt_of_le_of_lt hL_le (mul_neg_of_pos_of_neg (pow_pos hr0 4) (by linarith))
  let u : ℕ → ℝ := fun n ↦
    (1 / 4 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * (q * r ^ 4 + r ^ 8) -
      (1 / 2 : ℝ) * ((n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2) * q ^ 2 * r ^ 4 +
      (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6
  have hu_ge : ∀ᶠ n : ℕ in Filter.atTop, eaInterpFreeEnergy n β d r 0 ≤ u n :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [eaInterpFreeEnergy_zero_eq hn β d hr_abs]
      have hcoeff : 0 ≤ (1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) :=
        mul_nonneg (by norm_num) (mul_nonneg
          (by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]) (eaEdgeProb d n).2.1)
      have hcomp_mul : -((1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) *
            eaInterpCompensator β r) ≤
          (1 / 4 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * (q * r ^ 4 + r ^ 8) := by
        calc -((1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * eaInterpCompensator β r)
            = ((1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ))) *
                (-eaInterpCompensator β r) := by ring
          _ ≤ ((1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ))) *
                ((1 / 2 : ℝ) * (q * r ^ 4 + r ^ 8)) :=
              mul_le_mul_of_nonneg_left (eaInterpCompensator_neg_le β hr0.le hr1) hcoeff
          _ = (1 / 4 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * (q * r ^ 4 + r ^ 8) := by ring
      calc eaSingleSiteCavityMean n β d r -
            (1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * eaInterpCompensator β r
          = eaSingleSiteCavityMean n β d r +
              (-((1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) *
                eaInterpCompensator β r)) := by ring
        _ ≤ _ := add_le_add (eaSingleSiteCavityMean_le hn β d hd0.le hr0 hr1) hcomp_mul
        _ = u n := by dsimp only [u]; ring⟩
  obtain ⟨N, hN⟩ := exists_nat_ge d
  have hu_tendsto : Tendsto u Filter.atTop (𝓝 L) := by
    let v : ℕ → ℝ := fun n ↦
      (1 / 4 : ℝ) * ((1 - (n : ℝ)⁻¹) * d) * (q * r ^ 4 + r ^ 8) -
        (1 / 2 : ℝ) * ((1 - (n : ℝ)⁻¹) ^ 3 * (d ^ 2 / 2)) * q ^ 2 * r ^ 4 +
        (1 / 3 : ℝ) * (4 * d * q) ^ 3 * Real.exp (d * q) * r ^ 6
    have hcongr : ∀ᶠ n : ℕ in Filter.atTop, u n = v n :=
      Filter.eventually_atTop.mpr ⟨max 1 N, fun n hn ↦ by
        have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
        have hprob : (eaEdgeProb d n : ℝ) = d / (n : ℝ) := by
          have hdn : d ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr ((le_max_right 1 N).trans hn))
          rw [eaEdgeProb_coe, min_eq_left ((div_le_one hn_pos).mpr hdn),
            max_eq_right (div_nonneg hd0.le hn_pos.le)]
        dsimp only [u, v]
        rw [show ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) = (1 - (n : ℝ)⁻¹) * d by
            rw [hprob]; field_simp [hn_pos.ne'],
          show (n.choose 2 : ℝ) * (eaCavityProb d n : ℝ) ^ 2 = (1 - (n : ℝ)⁻¹) ^ 3 * (d ^ 2 / 2) by
            rw [eaCavityProb_coe_of_pos hn1, hprob, Nat.cast_choose_two]; field_simp [hn_pos.ne']]⟩
    have hone_sub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hv_tendsto : Tendsto v Filter.atTop (𝓝 L) := by
      dsimp only [v, L]
      have hterm1 : Tendsto (fun n : ℕ ↦
          (1 / 4 : ℝ) * ((1 - (n : ℝ)⁻¹) * d) * (q * r ^ 4 + r ^ 8)) Filter.atTop
          (𝓝 ((1 / 4 : ℝ) * d * (q * r ^ 4 + r ^ 8))) := by
        simpa using ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
          (hone_sub.mul tendsto_const_nhds)).mul tendsto_const_nhds
      have hterm2 : Tendsto (fun n : ℕ ↦
          (1 / 2 : ℝ) * ((1 - (n : ℝ)⁻¹) ^ 3 * (d ^ 2 / 2)) * q ^ 2 * r ^ 4) Filter.atTop
          (𝓝 ((1 / 2 : ℝ) * (d ^ 2 / 2) * q ^ 2 * r ^ 4)) := by
        simpa using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          ((hone_sub.pow 3).mul tendsto_const_nhds)).mul tendsto_const_nhds).mul
          tendsto_const_nhds
      exact (hterm1.sub hterm2).add tendsto_const_nhds
    exact hv_tendsto.congr' (hcongr.mono fun n hn ↦ hn.symm)
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·)
      (fun n : ℕ ↦ eaInterpFreeEnergy n β d r 0) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
        neg_d_mul_integral_abs_le_eaInterpFreeEnergy_zero hn β hd0.le hr_abs⟩)
  have hf_half : ∀ᶠ n : ℕ in Filter.atTop, eaInterpFreeEnergy n β d r 0 ≤ L / 2 :=
    (hu_ge.and (hu_tendsto.eventually_lt_const (by linarith))).mono fun n ⟨h1, h2⟩ ↦ h1.trans h2.le
  exact ⟨r, hr0, hr1, lt_of_le_of_lt (Filter.limsup_le_of_le hcobdd hf_half) (by linarith)⟩

end InterpFreeEnergyZeroLimsup

end PaperLib.ProbabilityTheory
