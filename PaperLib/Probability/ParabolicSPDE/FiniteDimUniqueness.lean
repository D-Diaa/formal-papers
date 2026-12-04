module

public import PaperLib.Probability.ParabolicSPDE.SuperprocessProblem
public import PaperLib.Probability.ParabolicSPDE.TrotterDuality
import PaperLib.Probability.ParabolicSPDE.CovarianceModes
import PaperLib.Probability.ParabolicSPDE.HeatFlowBounds
import PaperLib.Probability.ParabolicSPDE.SuperprocessCalculus
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Finite-Dimensional Law Uniqueness for Random-Environment Superprocesses

This module completes Part 2 (uniqueness in finite-dimensional bounded Borel pairing laws across
arbitrary sample-space universes `Type u` and `Type v`) of the Mytnik–Xiong martingale problem
(`ProbabilityTheory.mytnikXiong_superprocess_martingaleProblem`):

1. **Covariance smoothing in `covApproxErr`**: using `exists_covariance_modes` and the heat
   semigroup `heatSemigroupApply`, we construct smooth finite-rank mode approximations whose
   combined `covApproxErr` for two solutions `X₁`, `X₂` is arbitrarily small.
2. **One-step exponential transfer**: combining `abs_integral_mul_exp_neg_sub_le_covApproxErr`
   with covariance smoothing shows that equality of weighted exponential Laplace functionals at
   time `a` propagates to every `b ≥ a`.
3. **Multivariate Laplace equality**: induction along monotone time grids yields equality of all
   joint exponential Laplace functionals against nonnegative `IsBoundedC2` test functions, extended
   coordinate-by-coordinate to bounded continuous functions via `heatSemigroupApply`, and then to
   bounded measurable functions via `L¹` density under the sum of Borel intensity measures.
4. **Finite-dimensional law uniqueness**: splitting bounded measurable test functions into positive
   and negative parts, sorting the time tuple via `Tuple.sort`, and invoking
   `TauCeti.Probability.identDistrib_iff_forall_lintegral_exp_sum_eq` yields
   `HasSameFiniteDimLaws P₁ P₂ X₁ X₂`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

section FiniteDimUniqueness

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBoundedC2_add {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : IsBoundedC2 f₁) (hf₂ : IsBoundedC2 f₂) :
    IsBoundedC2 (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨M₀, hM₀⟩ := hf₁.2.1
  obtain ⟨M₁, hM₁⟩ := hf₁.2.2.1
  obtain ⟨M₂, hM₂⟩ := hf₁.2.2.2
  obtain ⟨N₀, hN₀⟩ := hf₂.2.1
  obtain ⟨N₁, hN₁⟩ := hf₂.2.2.1
  obtain ⟨N₂, hN₂⟩ := hf₂.2.2.2
  refine ⟨hf₁.1.add hf₂.1,
    ⟨M₀ + N₀, fun x ↦ (abs_add_le _ _).trans (add_le_add (hM₀ x) (hN₀ x))⟩,
    ⟨M₁ + N₁, fun x ↦ ?_⟩, ⟨M₂ + N₂, fun x ↦ ?_⟩⟩
  · have hfd : fderiv ℝ (fun y ↦ f₁ y + f₂ y) x = fderiv ℝ f₁ x + fderiv ℝ f₂ x :=
      fderiv_add (hf₁.1.differentiable (by decide) x) (hf₂.1.differentiable (by decide) x)
    rw [hfd]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ x) (hN₁ x))
  · have hfun : (fun y ↦ f₁ y + f₂ y) = f₁ + f₂ := rfl
    rw [hfun, (hf₁.1.contDiffAt (x := x)).laplacian_add (hf₂.1.contDiffAt (x := x))]
    exact (abs_add_le _ _).trans (add_le_add (hM₂ x) (hN₂ x))

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x :=
    fun {x y} hx hxy ↦ by
      have hexp : 1 - (y - x) ≤ Real.exp (-(y - x)) := by linarith [Real.add_one_le_exp (-(y - x))]
      have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : 0 ≤ 1 - Real.exp (-(y - x)) := by
        linarith [Real.exp_le_one_iff.mpr (show -(y - x) ≤ 0 by linarith)]
      rw [hfac]
      nlinarith [Real.exp_pos (-x)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hle ha hab
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hle hb hba

private lemma tendsto_doubleIntegral_prod_of_tendsto
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {F : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {F₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ∀ k, Continuous (F k)) (hF₀_cont : Continuous F₀)
    {B : ℝ} (hF_bdd : ∀ k p, |F k p| ≤ B) (hF₀_bdd : ∀ p, |F₀ p| ≤ B)
    (hpt : ∀ p, Tendsto (fun k ↦ F k p) atTop (𝓝 (F₀ p))) (a b : ℝ≥0) :
    Tendsto
      (fun k ↦ ∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y, F k (x, y) ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume)
      atTop
      (𝓝 (∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y, F₀ (x, y) ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume)) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let Φ : ℕ → ℝ≥0 × Ω → ℝ := fun k p ↦ ∫ x, (∫ y, F k (x, y) ∂(X p.1 p.2)) ∂(X p.1 p.2)
  let Φ₀ : ℝ≥0 × Ω → ℝ := fun p ↦ ∫ x, (∫ y, F₀ (x, y) ∂(X p.1 p.2)) ∂(X p.1 p.2)
  have hΦ_int : ∀ k, Integrable (Φ k) ((nnvolume.restrict (Ioc a b)).prod P) := fun k ↦
    hX.integrable_doubleIntegral_prod (hF_cont k) ⟨B, hF_bdd k⟩ a b
  have hΦ₀_int : Integrable Φ₀ ((nnvolume.restrict (Ioc a b)).prod P) :=
    hX.integrable_doubleIntegral_prod hF₀_cont ⟨B, hF₀_bdd⟩ a b
  have hrew : ∀ k, ∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y, F k (x, y) ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume =
      ∫ p, Φ k p ∂((nnvolume.restrict (Ioc a b)).prod P) := fun k ↦
    (integral_prod (Φ k) (hΦ_int k)).symm
  have hrew₀ : ∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y, F₀ (x, y) ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume =
      ∫ p, Φ₀ p ∂((nnvolume.restrict (Ioc a b)).prod P) :=
    (integral_prod Φ₀ hΦ₀_int).symm
  simp_rw [hrew, hrew₀]
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ B * ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) :=
    (integrable_totalMass_and_sq_prod hX a b).2.const_mul B
  refine tendsto_integral_of_dominated_convergence
    (fun p : ℝ≥0 × Ω ↦ B * ((X p.1 p.2).real Set.univ) ^ 2)
    (fun k ↦ (hΦ_int k).aestronglyMeasurable) hdom (fun k ↦ ae_of_all _ fun p ↦ ?_)
    (ae_of_all _ fun p ↦ ?_)
  · have : IsFiniteMeasure (X p.1 p.2) := hX.2.2.1 p.1 p.2
    have hY_nn : 0 ≤ (X p.1 p.2).real Set.univ := ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs]
    have hinner : ∀ x, |∫ y, F k (x, y) ∂(X p.1 p.2)| ≤ B * (X p.1 p.2).real Set.univ := fun x ↦
      Real.norm_eq_abs _ ▸ (norm_integral_le_of_norm_le (integrable_const B)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k (x, y))).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm])
    exact Real.norm_eq_abs _ ▸ (norm_integral_le_of_norm_le
      (integrable_const (B * (X p.1 p.2).real Set.univ))
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hinner x)).trans_eq
      (by rw [integral_const, smul_eq_mul]; ring)
  · have : IsFiniteMeasure (X p.1 p.2) := hX.2.2.1 p.1 p.2
    have hinner_tend : ∀ x, Tendsto (fun k ↦ ∫ y, F k (x, y) ∂(X p.1 p.2)) atTop
        (𝓝 (∫ y, F₀ (x, y) ∂(X p.1 p.2))) := fun x ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun k ↦ ((hF_cont k).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (integrable_const B)
        (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k (x, y))
        (ae_of_all _ fun y ↦ hpt (x, y))
    have hinner_meas : ∀ k, AEStronglyMeasurable (fun x ↦ ∫ y, F k (x, y) ∂(X p.1 p.2))
        (X p.1 p.2) := fun k ↦ by
      have hint : Integrable (F k) ((X p.1 p.2).prod (X p.1 p.2)) :=
        (integrable_const B).mono' (hF_cont k).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k q)
      exact hint.integral_prod_left.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B * (X p.1 p.2).real Set.univ)
      hinner_meas (integrable_const _) (fun k ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ hinner_tend x)
    exact (norm_integral_le_of_norm_le (integrable_const B)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k (x, y))).trans_eq
      (by rw [integral_const, smul_eq_mul, mul_comm])

private lemma exists_smooth_modes_covApproxErr_lt.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g) {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g) (hh_cont : ∀ k, Continuous (h k))
    (hh_sum_sq : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (hh_sum_bdd : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    (hh_pt : ∀ x y, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, h k x * h k y) atTop (𝓝 (g (x, y))))
    (a b : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (h_sm : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, IsBoundedC2 (h_sm i)) ∧
      (∀ x, ∑ i : Fin (N + 1), (h_sm i x) ^ 2 ≤ C_g) ∧
      covApproxErr g h_sm X₁ P₁ a b + covApproxErr g h_sm X₂ P₂ a b < ε := by
  let F_un : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun N p ↦ |g p - ∑ i : Fin (N + 1), h i.1 p.1 * h i.1 p.2|
  have hF_un_cont : ∀ N, Continuous (F_un N) := fun N ↦
    continuous_abs.comp (hg.1.sub (continuous_finsetSum _ fun i _ ↦
      ((hh_cont i.1).comp continuous_fst).mul ((hh_cont i.1).comp continuous_snd)))
  have hF_un_bdd : ∀ N p, |F_un N p| ≤ 2 * C_g := fun N p ↦ by
    dsimp only [F_un]
    rw [abs_abs, Fin.sum_univ_eq_sum_range (fun k ↦ h k p.1 * h k p.2)]
    linarith [abs_sub (g p) (∑ k ∈ Finset.range (N + 1), h k p.1 * h k p.2),
      hCg p, hh_sum_bdd (N + 1) p.1 p.2]
  have hF_un_pt : ∀ p, Tendsto (fun N ↦ F_un N p) atTop (𝓝 0) := fun p ↦ by
    have h1 : Tendsto (fun N ↦ ∑ i : Fin (N + 1), h i.1 p.1 * h i.1 p.2) atTop (𝓝 (g p)) := by
      have hrew : (fun N ↦ ∑ i : Fin (N + 1), h i.1 p.1 * h i.1 p.2) =
          fun N ↦ ∑ k ∈ Finset.range (N + 1), h k p.1 * h k p.2 :=
        funext fun N ↦ Fin.sum_univ_eq_sum_range (fun k ↦ h k p.1 * h k p.2) (N + 1)
      rw [hrew]
      exact (hh_pt p.1 p.2).comp (tendsto_add_atTop_nat 1)
    simpa only [F_un, sub_self, abs_zero] using (tendsto_const_nhds (x := g p) |>.sub h1).abs
  have hlim1 : Tendsto (fun N ↦ covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₁ P₁ a b)
      atTop (𝓝 0) := by
    simpa only [covApproxErr_def, integral_zero] using
      tendsto_doubleIntegral_prod_of_tendsto hX₁ hF_un_cont continuous_const
        hF_un_bdd (fun _ ↦ by rw [abs_zero]; positivity) hF_un_pt a b
  have hlim2 : Tendsto (fun N ↦ covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₂ P₂ a b)
      atTop (𝓝 0) := by
    simpa only [covApproxErr_def, integral_zero] using
      tendsto_doubleIntegral_prod_of_tendsto hX₂ hF_un_cont continuous_const
        hF_un_bdd (fun _ ↦ by rw [abs_zero]; positivity) hF_un_pt a b
  have hlim_sum : Tendsto (fun N ↦ covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₁ P₁ a b +
      covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₂ P₂ a b) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  obtain ⟨N, hN⟩ : ∃ N, covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₁ P₁ a b +
      covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₂ P₂ a b < ε / 2 :=
    (hlim_sum.eventually (Iio_mem_nhds (half_pos hε))).exists
  let η : ℕ → ℝ≥0 := fun k ↦ ⟨1 / ((k : ℝ) + 1), by positivity⟩
  have hη_pos : ∀ k, (0 : ℝ≥0) < η k := fun k ↦ by
    change (0 : ℝ) < 1 / ((k : ℝ) + 1); positivity
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh_bdd : ∀ j, ∃ C, ∀ x, |h j x| ≤ C := fun j ↦ by
    refine ⟨Real.sqrt C_g, fun x ↦ ?_⟩
    have hsq : (h j x) ^ 2 ≤ C_g :=
      (Finset.single_le_sum (f := fun m ↦ (h m x) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans (hh_sum_sq (j + 1) x)
    have hsq' : |h j x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]; exact hsq
    nlinarith [abs_nonneg (h j x), Real.sqrt_nonneg C_g]
  let h_sm : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k i ↦ heatSemigroupApply (η k) (h i.1)
  have h_sm_c2 : ∀ k i, IsBoundedC2 (h_sm k i) := fun k i ↦
    isBoundedC2_heatSemigroupApply (hη_pos k) (hh_cont i.1).measurable (hh_bdd i.1)
  have h_sm_sq : ∀ k x, ∑ i : Fin (N + 1), (h_sm k i x) ^ 2 ≤ C_g := fun k x ↦ by
    dsimp only [h_sm]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (heatSemigroupApply (η k) (h m) x) ^ 2)]
    exact (abs_sum_heatSemigroupApply_modes_le hh_cont hh_sum_sq hCg_nn (N + 1) (η k) x x).1
  let F_sm : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k p ↦ |g p - ∑ i : Fin (N + 1), h_sm k i p.1 * h_sm k i p.2|
  have hF_sm_cont : ∀ k, Continuous (F_sm k) := fun k ↦
    continuous_abs.comp (hg.1.sub (continuous_finsetSum _ fun i _ ↦
      ((h_sm_c2 k i).continuous.comp continuous_fst).mul
        ((h_sm_c2 k i).continuous.comp continuous_snd)))
  have hF_sm_bdd : ∀ k p, |F_sm k p| ≤ 2 * C_g := fun k p ↦ by
    dsimp only [F_sm, h_sm]
    rw [abs_abs, Fin.sum_univ_eq_sum_range
      (fun m ↦ heatSemigroupApply (η k) (h m) p.1 * heatSemigroupApply (η k) (h m) p.2)]
    have h2 := (abs_sum_heatSemigroupApply_modes_le hh_cont hh_sum_sq hCg_nn (N + 1) (η k)
      p.1 p.2).2
    linarith [abs_sub (g p) (∑ m ∈ Finset.range (N + 1),
      heatSemigroupApply (η k) (h m) p.1 * heatSemigroupApply (η k) (h m) p.2), hCg p]
  have hF_sm_pt : ∀ p, Tendsto (fun k ↦ F_sm k p) atTop (𝓝 (F_un N p)) := fun p ↦ by
    refine ((tendsto_const_nhds (x := g p)).sub
      (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_)).abs
    have h1 := (tendsto_heatSemigroupApply_zero (hh_cont i.1) (hh_bdd i.1) p.1).comp hη_lim
    have h2 := (tendsto_heatSemigroupApply_zero (hh_cont i.1) (hh_bdd i.1) p.2).comp hη_lim
    exact h1.mul h2
  have hsm1 : Tendsto (fun k ↦ covApproxErr g (h_sm k) X₁ P₁ a b) atTop
      (𝓝 (covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₁ P₁ a b)) :=
    tendsto_doubleIntegral_prod_of_tendsto hX₁ hF_sm_cont (hF_un_cont N)
      hF_sm_bdd (hF_un_bdd N) hF_sm_pt a b
  have hsm2 : Tendsto (fun k ↦ covApproxErr g (h_sm k) X₂ P₂ a b) atTop
      (𝓝 (covApproxErr g (fun i : Fin (N + 1) ↦ h i.1) X₂ P₂ a b)) :=
    tendsto_doubleIntegral_prod_of_tendsto hX₂ hF_sm_cont (hF_un_cont N)
      hF_sm_bdd (hF_un_bdd N) hF_sm_pt a b
  have hsm_sum := hsm1.add hsm2
  obtain ⟨k, hk⟩ : ∃ k, covApproxErr g (h_sm k) X₁ P₁ a b +
      covApproxErr g (h_sm k) X₂ P₂ a b < ε :=
    (hsm_sum.eventually (Iio_mem_nhds (hN.trans (half_lt_self hε)))).exists
  exact ⟨N, h_sm k, h_sm_c2 k, h_sm_sq k, hk⟩

private lemma integral_mul_exp_neg_eq_of_eq_at.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    {a b : ℝ≥0} (hab : a ≤ b)
    {Z₁ : Ω₁ → ℝ} {Z₂ : Ω₂ → ℝ}
    (hZ₁ : StronglyMeasurable[ℱ₁ a] Z₁) (hZ₂ : StronglyMeasurable[ℱ₂ a] Z₂)
    {C_Z : ℝ} (hCZ₁ : ∀ ω, |Z₁ ω| ≤ C_Z) (hCZ₂ : ∀ ω, |Z₂ ω| ≤ C_Z)
    (heq_a : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, IsBoundedC2 w → (∀ x, 0 ≤ w x) →
      ∫ ω, Z₁ ω * Real.exp (-measurePairing w (X₁ a ω)) ∂P₁ =
        ∫ ω, Z₂ ω * Real.exp (-measurePairing w (X₂ a ω)) ∂P₂) :
    ∫ ω, Z₁ ω * Real.exp (-measurePairing u (X₁ b ω)) ∂P₁ =
      ∫ ω, Z₂ ω * Real.exp (-measurePairing u (X₂ b ω)) ∂P₂ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact heq_a u hu hu_nn
  · obtain ⟨C_g, h, hCg_nn, hCg, hh_cont, hh_sum_sq, hh_sum_bdd, hh_pt, _, _⟩ :=
      exists_covariance_modes hg
    have hh_sum_sq' : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g := fun N x ↦
      (hh_sum_sq N x).trans ((le_abs_self _).trans (hCg (x, x)))
    obtain ⟨M, hM⟩ := hu.2.1
    have hdiff_le : |∫ ω, Z₁ ω * Real.exp (-measurePairing u (X₁ b ω)) ∂P₁ -
        ∫ ω, Z₂ ω * Real.exp (-measurePairing u (X₂ b ω)) ∂P₂| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set c₀ : ℝ := (1 / 2 : ℝ) * C_Z * (M ^ 2 * Real.exp (C_g * ((b : ℝ) - (a : ℝ))))
      set K : ℝ := max c₀ 0 + 1
      have hK_pos : 0 < K := by dsimp only [K]; linarith [le_max_right c₀ 0]
      obtain ⟨N, h_sm, hh_c2, hsum_sq, herr⟩ := exists_smooth_modes_covApproxErr_lt hX₁ hX₂ hg
        hCg_nn hCg hh_cont hh_sum_sq' hh_sum_bdd hh_pt a b (div_pos hε hK_pos)
      have hcmp := abs_integral_mul_exp_neg_sub_le_covApproxErr hX₁ hX₂ hg hCg_nn hCg hh_c2 hsum_sq
        hu hu_nn hM hlt hZ₁ hZ₂ hCZ₁ hCZ₂ heq_a
      have hcov_nn : 0 ≤ covApproxErr g h_sm X₁ P₁ a b + covApproxErr g h_sm X₂ P₂ a b :=
        add_nonneg (covApproxErr_nonneg _ _ _ _ _ _) (covApproxErr_nonneg _ _ _ _ _ _)
      have hfac_le : c₀ ≤ K := by dsimp only [K]; linarith [le_max_left c₀ 0]
      calc |∫ ω, Z₁ ω * Real.exp (-measurePairing u (X₁ b ω)) ∂P₁ -
              ∫ ω, Z₂ ω * Real.exp (-measurePairing u (X₂ b ω)) ∂P₂|
          ≤ K * (covApproxErr g h_sm X₁ P₁ a b + covApproxErr g h_sm X₂ P₂ a b) :=
            hcmp.trans (mul_le_mul_of_nonneg_right hfac_le hcov_nn)
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left herr.le hK_pos.le
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff_le)

private lemma laplace_monotone_c2_extra_eq.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t →
      ∀ (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, IsBoundedC2 (f i)) → (∀ i x, 0 ≤ f i x) →
        ∀ (s : ℝ≥0), (∀ i, t i ≤ s) →
        ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ), IsBoundedC2 u → (∀ x, 0 ≤ u x) →
        ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₁ (t i) ω))) *
            Real.exp (-measurePairing u (X₁ s ω)) ∂P₁ =
          ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₂ (t i) ω))) *
            Real.exp (-measurePairing u (X₂ s ω)) ∂P₂ := by
  have : IsProbabilityMeasure P₁ := hX₁.1
  have : IsProbabilityMeasure P₂ := hX₂.1
  intro m
  induction m with
  | zero =>
    intro t _ f _ _ s _ u hu hu_nn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Real.exp_zero]
    refine integral_mul_exp_neg_eq_of_eq_at hX₁ hX₂ hg hu hu_nn (show (0 : ℝ≥0) ≤ s from zero_le)
      stronglyMeasurable_const stronglyMeasurable_const
      (C_Z := 1) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun w _ _ ↦ ?_)
    have h1 : (fun ω ↦ (1 : ℝ) * Real.exp (-measurePairing w (X₁ 0 ω))) =ᵐ[P₁]
        fun _ ↦ Real.exp (-measurePairing w μ) := by
      filter_upwards [hX₁.2.2.2.1] with ω hω; rw [one_mul, hω]
    have h2 : (fun ω ↦ (1 : ℝ) * Real.exp (-measurePairing w (X₂ 0 ω))) =ᵐ[P₂]
        fun _ ↦ Real.exp (-measurePairing w μ) := by
      filter_upwards [hX₂.2.2.2.1] with ω hω; rw [one_mul, hω]
    rw [integral_congr_ae h1, integral_congr_ae h2, integral_const, integral_const,
      probReal_univ, probReal_univ]
  | succ m ih =>
    intro t ht f hf_c2 hf_nn s hs u hu hu_nn
    let a : ℝ≥0 := t (Fin.last m)
    let Z₁ : Ω₁ → ℝ := fun ω ↦ Real.exp (-(∑ i : Fin (m + 1), measurePairing (f i) (X₁ (t i) ω)))
    let Z₂ : Ω₂ → ℝ := fun ω ↦ Real.exp (-(∑ i : Fin (m + 1), measurePairing (f i) (X₂ (t i) ω)))
    have hZ₁_sm : StronglyMeasurable[ℱ₁ a] Z₁ := by
      refine Real.continuous_exp.comp_stronglyMeasurable (StronglyMeasurable.neg ?_)
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (((hX₁.2.2.2.2.1 (f i) (hf_c2 i).measurable (hf_c2 i).2.1).1 (t i)).mono
          (ℱ₁.mono (ht (Fin.le_last i))) le_rfl).stronglyMeasurable
    have hZ₂_sm : StronglyMeasurable[ℱ₂ a] Z₂ := by
      refine Real.continuous_exp.comp_stronglyMeasurable (StronglyMeasurable.neg ?_)
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (((hX₂.2.2.2.2.1 (f i) (hf_c2 i).measurable (hf_c2 i).2.1).1 (t i)).mono
          (ℱ₂.mono (ht (Fin.le_last i))) le_rfl).stronglyMeasurable
    have hCZ₁ : ∀ ω, |Z₁ ω| ≤ 1 := fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
        measurePairing_nonneg (hf_nn i)))
    have hCZ₂ : ∀ ω, |Z₂ ω| ≤ 1 := fun ω ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
        measurePairing_nonneg (hf_nn i)))
    refine integral_mul_exp_neg_eq_of_eq_at hX₁ hX₂ hg hu hu_nn (hs (Fin.last m))
      hZ₁_sm hZ₂_sm hCZ₁ hCZ₂ fun w hw hw_nn ↦ ?_
    have hrew₁ : ∀ ω, Z₁ ω * Real.exp (-measurePairing w (X₁ a ω)) =
        Real.exp (-(∑ j : Fin m, measurePairing (f j.castSucc) (X₁ (t j.castSucc) ω))) *
          Real.exp (-measurePairing (fun x ↦ f (Fin.last m) x + w x) (X₁ a ω)) := fun ω ↦ by
      have : IsFiniteMeasure (X₁ a ω) := hX₁.2.2.1 a ω
      dsimp only [Z₁]
      rw [Fin.sum_univ_castSucc, ← Real.exp_add, ← Real.exp_add,
        measurePairing_add (hf_c2 (Fin.last m)).measurable (hf_c2 (Fin.last m)).2.1
          hw.measurable hw.2.1]
      congr 1; ring
    have hrew₂ : ∀ ω, Z₂ ω * Real.exp (-measurePairing w (X₂ a ω)) =
        Real.exp (-(∑ j : Fin m, measurePairing (f j.castSucc) (X₂ (t j.castSucc) ω))) *
          Real.exp (-measurePairing (fun x ↦ f (Fin.last m) x + w x) (X₂ a ω)) := fun ω ↦ by
      have : IsFiniteMeasure (X₂ a ω) := hX₂.2.2.1 a ω
      dsimp only [Z₂]
      rw [Fin.sum_univ_castSucc, ← Real.exp_add, ← Real.exp_add,
        measurePairing_add (hf_c2 (Fin.last m)).measurable (hf_c2 (Fin.last m)).2.1
          hw.measurable hw.2.1]
      congr 1; ring
    change (∫ ω, Z₁ ω * Real.exp (-measurePairing w (X₁ a ω)) ∂P₁) =
      ∫ ω, Z₂ ω * Real.exp (-measurePairing w (X₂ a ω)) ∂P₂
    simp_rw [hrew₁, hrew₂]
    exact ih (t ∘ Fin.castSucc) (fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij))
      (f ∘ Fin.castSucc) (fun j ↦ hf_c2 j.castSucc) (fun j ↦ hf_nn j.castSucc)
      a (fun j ↦ ht (Fin.le_last j.castSucc)) (fun x ↦ f (Fin.last m) x + w x)
      (isBoundedC2_add (hf_c2 (Fin.last m)) hw)
      (fun x ↦ add_nonneg (hf_nn (Fin.last m) x) (hw_nn x))

private lemma laplace_monotone_c2_eq.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g) {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_c2 : ∀ i, IsBoundedC2 (f i)) (hf_nn : ∀ i x, 0 ≤ f i x) :
    ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₁ (t i) ω))) ∂P₁ =
      ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₂ (t i) ω))) ∂P₂ := by
  have h := laplace_monotone_c2_extra_eq hX₁ hX₂ hg m t ht f hf_c2 hf_nn (Finset.univ.sup t)
    (fun i ↦ Finset.le_sup (f := t) (Finset.mem_univ i)) 0 (isBoundedC2_zero d) (fun _ ↦ le_rfl)
  simpa only [measurePairing_apply, Pi.zero_apply, integral_zero, neg_zero, Real.exp_zero,
    mul_one] using h

private lemma tendsto_laplace_update_heat
    {Ω' : Type*} [m' : MeasurableSpace Ω'] {ℱ' : Filtration ℝ≥0 m'}
    {P' : Measure Ω'} {X' : ℝ≥0 → Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    (hX' : IsSuperprocessMartingaleSolution ℱ' P' μ g X')
    {m : ℕ} (t : Fin m → ℝ≥0) (f' : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf'_cont : ∀ i, Continuous (f' i)) (hf'_bdd : ∀ i, ∃ C, ∀ x, |f' i x| ≤ C)
    (hf'_nn : ∀ i x, 0 ≤ f' i x) (j : Fin m) {M : ℝ} (hM : ∀ x, |f' j x| ≤ M)
    {η : ℕ → ℝ≥0} (hη_pos : ∀ n, (0 : ℝ≥0) < η n) (hη_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-(∑ i : Fin m,
        measurePairing (Function.update f' j (heatSemigroupApply (η n) (f' j)) i)
          (X' (t i) ω))) ∂P') atTop
      (𝓝 (∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X' (t i) ω))) ∂P')) := by
  have : IsProbabilityMeasure P' := hX'.1
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ ?_)
    (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · refine Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.neg ?_)
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ by
      by_cases hij : i = j
      · subst i
        have hc2 := isBoundedC2_heatSemigroupApply (hη_pos n) (hf'_cont j).measurable ⟨M, hM⟩
        simpa only [Function.update_self] using
          (hX'.stronglyMeasurable_measurePairing hc2.measurable hc2.2.1
            (t j)).aestronglyMeasurable
      · simpa only [Function.update_of_ne hij] using
          (hX'.stronglyMeasurable_measurePairing (hf'_cont i).measurable (hf'_bdd i)
            (t i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ by
      by_cases hij : i = j
      · subst i
        simpa only [Function.update_self] using
          measurePairing_nonneg (heatSemigroupApply_nonneg (hf'_nn j) (η n))
      · simpa only [Function.update_of_ne hij] using measurePairing_nonneg (hf'_nn i)))
  · refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    refine tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_
    by_cases hij : i = j
    · subst i
      have : IsFiniteMeasure (X' (t j) ω) := hX'.2.2.1 (t j) ω
      simp only [Function.update_self, measurePairing_apply]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) (fun n ↦ ?_)
        (integrable_const M) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · exact (isBoundedC2_heatSemigroupApply (hη_pos n) (hf'_cont j).measurable
          ⟨M, hM⟩).continuous.aestronglyMeasurable
      · rw [Real.norm_eq_abs]; exact abs_heatSemigroupApply_le hM (η n) x
      · exact (tendsto_heatSemigroupApply_zero (hf'_cont j) ⟨M, hM⟩ x).comp hη_lim
    · simp only [Function.update_of_ne hij]
      exact tendsto_const_nhds

private lemma laplace_monotone_cont_eq.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g) {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ i, Continuous (f i)) (hf_bdd : ∀ i, ∃ C, ∀ x, |f i x| ≤ C)
    (hf_nn : ∀ i x, 0 ≤ f i x) :
    ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₁ (t i) ω))) ∂P₁ =
      ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₂ (t i) ω))) ∂P₂ := by
  suffices hstep : ∀ k ≤ m, ∀ f' : Fin m → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, Continuous (f' i)) → (∀ i, ∃ C, ∀ x, |f' i x| ≤ C) → (∀ i x, 0 ≤ f' i x) →
      (∀ i, k ≤ i.1 → IsBoundedC2 (f' i)) →
      ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₁ (t i) ω))) ∂P₁ =
        ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂ from
    hstep m le_rfl f hf_cont hf_bdd hf_nn (fun i hi ↦ absurd i.2 (not_lt.mpr hi))
  intro k
  induction k with
  | zero =>
    intro _ f' _ _ hf'_nn hf'_c2
    exact laplace_monotone_c2_eq hX₁ hX₂ hg ht (fun i ↦ hf'_c2 i (Nat.zero_le _)) hf'_nn
  | succ k ih =>
    intro hk f' hf'_cont hf'_bdd hf'_nn hf'_c2
    let j : Fin m := ⟨k, hk⟩
    obtain ⟨M, hM⟩ := hf'_bdd j
    let η : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
    have hη_pos : ∀ n, (0 : ℝ≥0) < η n := fun n ↦ by
      change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe, NNReal.coe_zero]
      exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hseq_eq : ∀ n,
        ∫ ω, Real.exp (-(∑ i : Fin m,
          measurePairing (Function.update f' j (heatSemigroupApply (η n) (f' j)) i)
            (X₁ (t i) ω))) ∂P₁ =
        ∫ ω, Real.exp (-(∑ i : Fin m,
          measurePairing (Function.update f' j (heatSemigroupApply (η n) (f' j)) i)
            (X₂ (t i) ω))) ∂P₂ := fun n ↦ by
      have hc2 : IsBoundedC2 (heatSemigroupApply (η n) (f' j)) :=
        isBoundedC2_heatSemigroupApply (hη_pos n) (hf'_cont j).measurable ⟨M, hM⟩
      refine ih (Nat.le_of_succ_le hk) _ (fun i ↦ ?_) (fun i ↦ ?_) (fun i x ↦ ?_)
        (fun i hi ↦ ?_)
      · by_cases hij : i = j
        · subst hij; simpa only [Function.update_self] using hc2.continuous
        · simpa only [Function.update_of_ne hij] using hf'_cont i
      · by_cases hij : i = j
        · subst hij; simpa only [Function.update_self] using hc2.2.1
        · simpa only [Function.update_of_ne hij] using hf'_bdd i
      · by_cases hij : i = j
        · subst hij; simpa only [Function.update_self] using
            heatSemigroupApply_nonneg (hf'_nn j) (η n) x
        · simpa only [Function.update_of_ne hij] using hf'_nn i x
      · by_cases hij : i = j
        · subst hij; simpa only [Function.update_self] using hc2
        · have hgt : k + 1 ≤ i.1 := by
            have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
            omega
          simpa only [Function.update_of_ne hij] using hf'_c2 i hgt
    have h1 := tendsto_laplace_update_heat hX₁ t f' hf'_cont hf'_bdd hf'_nn j hM hη_pos hη_lim
    have h2 := tendsto_laplace_update_heat hX₂ t f' hf'_cont hf'_bdd hf'_nn j hM hη_pos hη_lim
    simp_rw [hseq_eq] at h1
    exact tendsto_nhds_unique h1 h2

private noncomputable def intensityMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.ofMeasurable
    (fun s _ ↦ ∫⁻ ω, X t ω s ∂P)
    (by simp)
    (fun s hs hdisj ↦ by
      have hmeas : ∀ i, Measurable (fun ω ↦ X t ω (s i)) := fun i ↦ by
        have h1 := (hX.2.2.2.2.1 ((s i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
          (measurable_const.indicator (hs i))
          ⟨1, fun x ↦ by by_cases hx : x ∈ s i <;> simp [hx]⟩).1.measurable (i := t)
        have heq : (fun ω ↦ X t ω (s i)) = fun ω ↦
            ENNReal.ofReal (measurePairing ((s i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
              (X t ω)) := by
          ext ω
          have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
          rw [measurePairing_apply, integral_indicator_one (hs i), Measure.real_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [heq]; exact h1.ennreal_ofReal
      simp_rw [measure_iUnion hdisj hs]
      exact lintegral_tsum fun i ↦ (hmeas i).aemeasurable)

private lemma intensityMeasure_apply
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s) :
    intensityMeasure hX t s = ∫⁻ ω, X t ω s ∂P :=
  Measure.ofMeasurable_apply s hs

private lemma isFiniteMeasure_intensityMeasure
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0) :
    IsFiniteMeasure (intensityMeasure hX t) := by
  have : IsProbabilityMeasure P := hX.1
  refine ⟨?_⟩
  rw [intensityMeasure_apply hX t MeasurableSet.univ]
  have hint := ((hX.2.2.2.2.1 (fun _ ↦ (1 : ℝ)) measurable_const
    ⟨1, fun _ ↦ by norm_num⟩).2 t).integrable one_le_two
  have heq : (fun ω ↦ X t ω Set.univ) =
      fun ω ↦ ENNReal.ofReal (measurePairing (fun _ ↦ (1 : ℝ)) (X t ω)) := by
    ext ω
    have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
    rw [measurePairing_const_one, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun ω ↦ measurePairing_nonneg fun _ ↦ zero_le_one)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_intensityMeasure_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, ψ x ∂(intensityMeasure hX t) = ∫⁻ ω, ∫⁻ x, ψ x ∂(X t ω) ∂P := by
  have hmeas_set : ∀ {s : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet s →
      Measurable (fun ω ↦ X t ω s) := fun {s} hs ↦ by
    have h1 := (hX.2.2.2.2.1 (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
      (measurable_const.indicator hs)
      ⟨1, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩).1.measurable (i := t)
    have heq : (fun ω ↦ X t ω s) = fun ω ↦
        ENNReal.ofReal (measurePairing (s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
          (X t ω)) := by
      ext ω
      have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
      rw [measurePairing_apply, integral_indicator_one hs, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq]; exact h1.ennreal_ofReal
  have hsf : ∀ s : SimpleFunc (EuclideanSpace ℝ (Fin d)) ℝ≥0∞,
      Measurable (fun ω ↦ ∫⁻ x, s x ∂(X t ω)) ∧
      ∫⁻ x, s x ∂(intensityMeasure hX t) = ∫⁻ ω, ∫⁻ x, s x ∂(X t ω) ∂P := fun s ↦ by
    induction s using SimpleFunc.induction with
    | @const c A hA =>
      have h1 : ∀ ω, ∫⁻ x, (SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0) x
          ∂(X t ω) = c * X t ω A := fun ω ↦ by
        simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
        exact lintegral_indicator_const hA c
      have h2 : ∫⁻ x, (SimpleFunc.const _ c).piecewise A hA (SimpleFunc.const _ 0) x
          ∂(intensityMeasure hX t) = c * intensityMeasure hX t A := by
        simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const]
        exact lintegral_indicator_const hA c
      simp_rw [h1]
      refine ⟨(hmeas_set hA).const_mul c, ?_⟩
      rw [h2, intensityMeasure_apply hX t hA, lintegral_const_mul c (hmeas_set hA)]
    | @add s₁ s₂ _ ih₁ ih₂ =>
      have h1 : ∀ ω, ∫⁻ x, (s₁ + s₂) x ∂(X t ω) =
          (∫⁻ x, s₁ x ∂(X t ω)) + ∫⁻ x, s₂ x ∂(X t ω) := fun ω ↦
        lintegral_add_left s₁.measurable _
      have h2 : ∫⁻ x, (s₁ + s₂) x ∂(intensityMeasure hX t) =
          (∫⁻ x, s₁ x ∂(intensityMeasure hX t)) + ∫⁻ x, s₂ x ∂(intensityMeasure hX t) :=
        lintegral_add_left s₁.measurable _
      simp_rw [h1]
      exact ⟨ih₁.1.add ih₂.1, by rw [h2, ih₁.2, ih₂.2, lintegral_add_left ih₁.1]⟩
  have heq_lhs : ∫⁻ x, ψ x ∂(intensityMeasure hX t) =
      ⨆ n, ∫⁻ x, SimpleFunc.eapprox ψ n x ∂(intensityMeasure hX t) := by
    rw [← lintegral_iSup (fun n ↦ (SimpleFunc.eapprox ψ n).measurable)
      (SimpleFunc.monotone_eapprox ψ)]
    exact lintegral_congr fun x ↦ (SimpleFunc.iSup_eapprox_apply hψ x).symm
  have heq_rhs : ∀ ω, ∫⁻ x, ψ x ∂(X t ω) =
      ⨆ n, ∫⁻ x, SimpleFunc.eapprox ψ n x ∂(X t ω) := fun ω ↦ by
    rw [← lintegral_iSup (fun n ↦ (SimpleFunc.eapprox ψ n).measurable)
      (SimpleFunc.monotone_eapprox ψ)]
    exact lintegral_congr fun x ↦ (SimpleFunc.iSup_eapprox_apply hψ x).symm
  rw [heq_lhs]
  simp_rw [heq_rhs]
  rw [lintegral_iSup (fun n ↦ (hsf (SimpleFunc.eapprox ψ n)).1)
    (fun m n hmn ω ↦ lintegral_mono fun x ↦ SimpleFunc.monotone_eapprox ψ hmn x)]
  congr 1; ext n
  exact (hsf (SimpleFunc.eapprox ψ n)).2

private lemma integral_intensityMeasure_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C, ∀ x, |φ x| ≤ C) (hφ_nn : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂(intensityMeasure hX t) = ∫ ω, measurePairing φ (X t ω) ∂P := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (intensityMeasure hX t) := isFiniteMeasure_intensityMeasure hX t
  obtain ⟨C, hC⟩ := hφ_bdd
  have hφ_int : Integrable φ (intensityMeasure hX t) :=
    (integrable_const C).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hpair_int : Integrable (fun ω ↦ measurePairing φ (X t ω)) P :=
    ((hX.2.2.2.2.1 φ hφ_meas ⟨C, hC⟩).2 t).integrable one_le_two
  have hl := lintegral_intensityMeasure_eq hX t hφ_meas.ennreal_ofReal
  have hl_lhs : ∫⁻ x, ENNReal.ofReal (φ x) ∂(intensityMeasure hX t) =
      ENNReal.ofReal (∫ x, φ x ∂(intensityMeasure hX t)) :=
    (ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ hφ_nn)).symm
  have hl_rhs : ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (φ x) ∂(X t ω) ∂P =
      ENNReal.ofReal (∫ ω, measurePairing φ (X t ω) ∂P) := by
    have hinner : ∀ ω, ∫⁻ x, ENNReal.ofReal (φ x) ∂(X t ω) =
        ENNReal.ofReal (measurePairing φ (X t ω)) := fun ω ↦ by
      have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
      have hint : Integrable φ (X t ω) :=
        (integrable_const C).mono' hφ_meas.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
      exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hφ_nn)).symm
    simp_rw [hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hpair_int
      (ae_of_all _ fun _ ↦ measurePairing_nonneg hφ_nn)).symm
  rw [hl_lhs, hl_rhs] at hl
  have h1 := congrArg ENNReal.toReal hl
  rwa [ENNReal.toReal_ofReal (integral_nonneg hφ_nn),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measurePairing_nonneg hφ_nn)] at h1

private lemma abs_laplace_sub_update_le
    {Ω' : Type*} [m' : MeasurableSpace Ω'] {ℱ' : Filtration ℝ≥0 m'}
    {P' : Measure Ω'} {X' : ℝ≥0 → Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    (hX' : IsSuperprocessMartingaleSolution ℱ' P' μ g X')
    {m : ℕ} (t : Fin m → ℝ≥0) (f' : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf'_meas : ∀ i, Measurable (f' i)) (hf'_bdd : ∀ i, ∃ C, ∀ x, |f' i x| ≤ C)
    (hf'_nn : ∀ i x, 0 ≤ f' i x) (j : Fin m) {M : ℝ} (hM : ∀ x, |f' j x| ≤ M)
    {h_cl : EuclideanSpace ℝ (Fin d) → ℝ} (hh_meas : Measurable h_cl)
    (hh_nn : ∀ x, 0 ≤ h_cl x) (hh_le_M : ∀ x, |h_cl x| ≤ M) :
    |∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X' (t i) ω))) ∂P' -
      ∫ ω, Real.exp (-(∑ i : Fin m,
        measurePairing (Function.update f' j h_cl i) (X' (t i) ω))) ∂P'| ≤
      ∫ x, |h_cl x - f' j x| ∂(intensityMeasure hX' (t j)) := by
  have : IsProbabilityMeasure P' := hX'.1
  let f_ap := Function.update f' j h_cl
  have hint_exp : ∀ (q : Fin m → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ i, Measurable (q i)) → (∀ i, ∃ C, ∀ x, |q i x| ≤ C) → (∀ i x, 0 ≤ q i x) →
      Integrable (fun ω ↦ Real.exp (-(∑ i : Fin m, measurePairing (q i) (X' (t i) ω)))) P' :=
    fun q hqm hqb hqnn ↦ (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.neg
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hX'.stronglyMeasurable_measurePairing (hqm i) (hqb i) (t i)).aestronglyMeasurable)))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
          measurePairing_nonneg (hqnn i))))
  have h1_int := hint_exp f' hf'_meas hf'_bdd hf'_nn
  have h2_int : Integrable (fun ω ↦ Real.exp (-(∑ i : Fin m,
      measurePairing (f_ap i) (X' (t i) ω)))) P' := by
    refine hint_exp f_ap (fun i ↦ ?_) (fun i ↦ ?_) (fun i x ↦ ?_)
    · by_cases hij : i = j
      · subst i; simpa only [f_ap, Function.update_self] using hh_meas
      · simpa only [f_ap, Function.update_of_ne hij] using hf'_meas i
    · by_cases hij : i = j
      · subst i; simpa only [f_ap, Function.update_self] using ⟨M, hh_le_M⟩
      · simpa only [f_ap, Function.update_of_ne hij] using hf'_bdd i
    · by_cases hij : i = j
      · subst i; simpa only [f_ap, Function.update_self] using hh_nn x
      · simpa only [f_ap, Function.update_of_ne hij] using hf'_nn i x
  have hd_meas : Measurable (fun x ↦ |h_cl x - f' j x|) :=
    continuous_abs.measurable.comp (hh_meas.sub (hf'_meas j))
  have hd_bdd : ∃ C, ∀ x, |(|h_cl x - f' j x|)| ≤ C :=
    ⟨2 * M, fun x ↦ by rw [abs_abs]; linarith [abs_sub (h_cl x) (f' j x), hh_le_M x, hM x]⟩
  have hdom_int : Integrable (fun ω ↦ measurePairing (fun x ↦ |h_cl x - f' j x|)
      (X' (t j) ω)) P' :=
    ((hX'.2.2.2.2.1 _ hd_meas hd_bdd).2 (t j)).integrable one_le_two
  rw [← integral_sub h1_int h2_int,
    integral_intensityMeasure_eq hX' (t j) hd_meas hd_bdd (fun _ ↦ abs_nonneg _)]
  refine Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hdom_int (ae_of_all _ fun ω ↦ ?_)
  have : IsFiniteMeasure (X' (t j) ω) := hX'.2.2.1 (t j) ω
  rw [Real.norm_eq_abs]
  have hsum1 : 0 ≤ ∑ i : Fin m, measurePairing (f' i) (X' (t i) ω) :=
    Finset.sum_nonneg fun i _ ↦ measurePairing_nonneg (hf'_nn i)
  have hsum2 : 0 ≤ ∑ i : Fin m, measurePairing (f_ap i) (X' (t i) ω) :=
    Finset.sum_nonneg fun i _ ↦ by
      by_cases hij : i = j
      · subst i; simpa only [f_ap, Function.update_self] using measurePairing_nonneg hh_nn
      · simpa only [f_ap, Function.update_of_ne hij] using measurePairing_nonneg (hf'_nn i)
  have hlip := abs_exp_neg_sub_exp_neg_le hsum1 hsum2
  have hsum_diff : (∑ i : Fin m, measurePairing (f' i) (X' (t i) ω)) -
      (∑ i : Fin m, measurePairing (f_ap i) (X' (t i) ω)) =
      measurePairing (f' j) (X' (t j) ω) - measurePairing h_cl (X' (t j) ω) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [f_ap]
    · intro i _ hij; simp [f_ap, hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine hlip.trans ?_
  rw [hsum_diff, abs_sub_comm, ← measurePairing_sub hh_meas ⟨M, hh_le_M⟩ (hf'_meas j) ⟨M, hM⟩]
  exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _

private lemma laplace_monotone_meas_eq.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂)
    (hg : IsEnvironmentCovariance g) {m : ℕ} {t : Fin m → ℝ≥0} (ht : Monotone t)
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_bdd : ∀ i, ∃ C, ∀ x, |f i x| ≤ C)
    (hf_nn : ∀ i x, 0 ≤ f i x) :
    ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₁ (t i) ω))) ∂P₁ =
      ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f i) (X₂ (t i) ω))) ∂P₂ := by
  suffices hstep : ∀ k ≤ m, ∀ f' : Fin m → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ i, Measurable (f' i)) → (∀ i, ∃ C, ∀ x, |f' i x| ≤ C) → (∀ i x, 0 ≤ f' i x) →
      (∀ i, k ≤ i.1 → Continuous (f' i)) →
      ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₁ (t i) ω))) ∂P₁ =
        ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂ from
    hstep m le_rfl f hf_meas hf_bdd hf_nn (fun i hi ↦ absurd i.2 (not_lt.mpr hi))
  intro k
  induction k with
  | zero =>
    intro _ f' _ hf'_bdd hf'_nn hf'_cont
    exact laplace_monotone_cont_eq hX₁ hX₂ hg ht (fun i ↦ hf'_cont i (Nat.zero_le _)) hf'_bdd hf'_nn
  | succ k ih =>
    intro hk f' hf'_meas hf'_bdd hf'_nn hf'_cont
    let j : Fin m := ⟨k, hk⟩
    obtain ⟨M, hM⟩ := hf'_bdd j
    have hM_nn : 0 ≤ M := (abs_nonneg (f' j 0)).trans (hM 0)
    let ν₁ := intensityMeasure hX₁ (t j)
    let ν₂ := intensityMeasure hX₂ (t j)
    have : IsFiniteMeasure ν₁ := isFiniteMeasure_intensityMeasure hX₁ (t j)
    have : IsFiniteMeasure ν₂ := isFiniteMeasure_intensityMeasure hX₂ (t j)
    let ν := ν₁ + ν₂
    have hfj_int : Integrable (f' j) ν :=
      (integrable_const M).mono' (hf'_meas j).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    have hdiff_le : |∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₁ (t i) ω))) ∂P₁ -
        ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂| ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨g_bc, hg_err, _⟩ := hfj_int.exists_boundedContinuous_integral_sub_le (half_pos hε)
      let h_cl : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min (max (g_bc x) 0) M
      have hh_cont : Continuous h_cl :=
        (g_bc.continuous.max continuous_const).min continuous_const
      have hh_nn : ∀ x, 0 ≤ h_cl x := fun x ↦ le_min (le_max_right _ _) hM_nn
      have hh_le_M : ∀ x, |h_cl x| ≤ M := fun x ↦ by
        rw [abs_of_nonneg (hh_nn x)]; exact min_le_right _ _
      have hclamp_le : ∀ x, |h_cl x - f' j x| ≤ ‖f' j x - g_bc x‖ := fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm (f' j x)]
        have hfx_le : f' j x ≤ M := (le_abs_self _).trans (hM x)
        have hfx_nn : 0 ≤ f' j x := hf'_nn j x
        have hle1 : h_cl x - f' j x ≤ |g_bc x - f' j x| := by
          dsimp only [h_cl]
          rcases le_total (g_bc x) 0 with hg0 | hg0
          · rw [max_eq_right hg0, min_eq_left hM_nn]; linarith [abs_nonneg (g_bc x - f' j x)]
          · rw [max_eq_left hg0]
            exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
        have hle2 : -(h_cl x - f' j x) ≤ |g_bc x - f' j x| := by
          dsimp only [h_cl]
          rcases le_total (max (g_bc x) 0) M with hgM | hgM
          · rw [min_eq_left hgM]
            have : f' j x - max (g_bc x) 0 ≤ f' j x - g_bc x :=
              sub_le_sub_left (le_max_left _ _) _
            linarith [neg_le_abs (g_bc x - f' j x)]
          · rw [min_eq_right hgM]; linarith [abs_nonneg (g_bc x - f' j x)]
        exact abs_le.mpr ⟨by linarith, hle1⟩
      let f_ap := Function.update f' j h_cl
      have hap_eq : ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f_ap i) (X₁ (t i) ω))) ∂P₁ =
          ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f_ap i) (X₂ (t i) ω))) ∂P₂ := by
        refine ih (Nat.le_of_succ_le hk) f_ap (fun i ↦ ?_) (fun i ↦ ?_) (fun i x ↦ ?_)
          (fun i hi ↦ ?_)
        · by_cases hij : i = j
          · subst hij; simpa only [f_ap, Function.update_self] using hh_cont.measurable
          · simpa only [f_ap, Function.update_of_ne hij] using hf'_meas i
        · by_cases hij : i = j
          · subst hij; simpa only [f_ap, Function.update_self] using ⟨M, hh_le_M⟩
          · simpa only [f_ap, Function.update_of_ne hij] using hf'_bdd i
        · by_cases hij : i = j
          · subst hij; simpa only [f_ap, Function.update_self] using hh_nn x
          · simpa only [f_ap, Function.update_of_ne hij] using hf'_nn i x
        · by_cases hij : i = j
          · subst hij; simpa only [f_ap, Function.update_self] using hh_cont
          · have hgt : k + 1 ≤ i.1 := by
              have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
              omega
            simpa only [f_ap, Function.update_of_ne hij] using hf'_cont i hgt
      have hd_meas : Measurable (fun x ↦ |h_cl x - f' j x|) :=
        continuous_abs.measurable.comp (hh_cont.measurable.sub (hf'_meas j))
      have hd_int : Integrable (fun x ↦ |h_cl x - f' j x|) ν :=
        (integrable_const (2 * M)).mono' hd_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          linarith [abs_sub (h_cl x) (f' j x), hh_le_M x, hM x])
      have hsum_ν : (∫ x, |h_cl x - f' j x| ∂ν₁) + (∫ x, |h_cl x - f' j x| ∂ν₂) =
          ∫ x, |h_cl x - f' j x| ∂ν :=
        (integral_add_measure hd_int.left_of_add_measure hd_int.right_of_add_measure).symm
      have hν_le : ∫ x, |h_cl x - f' j x| ∂ν ≤ ε / 2 :=
        (integral_mono hd_int (hfj_int.sub ((integrable_const ‖g_bc‖).mono'
          g_bc.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ g_bc.norm_coe_le_norm x))).norm
          hclamp_le).trans hg_err
      have htri := abs_sub_le
        (∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₁ (t i) ω))) ∂P₁)
        (∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f_ap i) (X₁ (t i) ω))) ∂P₁)
        (∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂)
      have hc1 := abs_laplace_sub_update_le hX₁ t f' hf'_meas hf'_bdd hf'_nn j hM
        hh_cont.measurable hh_nn hh_le_M
      have hc2 := abs_laplace_sub_update_le hX₂ t f' hf'_meas hf'_bdd hf'_nn j hM
        hh_cont.measurable hh_nn hh_le_M
      have hterm2 : |∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f_ap i) (X₁ (t i) ω))) ∂P₁ -
            ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂| =
          |∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f' i) (X₂ (t i) ω))) ∂P₂ -
            ∫ ω, Real.exp (-(∑ i : Fin m, measurePairing (f_ap i) (X₂ (t i) ω))) ∂P₂| := by
        rw [hap_eq, abs_sub_comm]
      rw [hterm2] at htri
      dsimp only [f_ap, ν₁, ν₂] at htri hsum_ν
      linarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hdiff_le)

private lemma coe_finset_sum_ereal {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_erealExp_split_eq
    {Ω' : Type*} [m' : MeasurableSpace Ω'] {ℱ' : Filtration ℝ≥0 m'}
    {P' : Measure Ω'} {X' : ℝ≥0 → Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    (hX' : IsSuperprocessMartingaleSolution ℱ' P' μ g X')
    {n : ℕ} (t : Fin n → ℝ≥0)
    (fPos fNeg : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hfPos_m : ∀ i, Measurable (fPos i)) (hfNeg_m : ∀ i, Measurable (fNeg i))
    (hfPos_b : ∀ i, ∃ C, ∀ x, |fPos i x| ≤ C) (hfNeg_b : ∀ i, ∃ C, ∀ x, |fNeg i x| ≤ C)
    (hfPos_nn : ∀ i x, 0 ≤ fPos i x) (hfNeg_nn : ∀ i x, 0 ≤ fNeg i x)
    (c : Fin n × Bool → ℕ) :
    ∫⁻ ω, EReal.exp (∑ p : Fin n × Bool, (c p : EReal) *
      -(ENNReal.ofReal (measurePairing (if p.2 then fPos p.1 else fNeg p.1)
        (X' (t p.1) ω)) : EReal)) ∂P' =
    ENNReal.ofReal (∫ ω, Real.exp (-(∑ i : Fin n,
      measurePairing (fun x ↦ (c (i, true) : ℝ) * fPos i x + (c (i, false) : ℝ) * fNeg i x)
        (X' (t i) ω))) ∂P') := by
  have : IsProbabilityMeasure P' := hX'.1
  let fB : Fin n × Bool → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ if p.2 then fPos p.1 else fNeg p.1
  let g_c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
    (c (i, true) : ℝ) * fPos i x + (c (i, false) : ℝ) * fNeg i x
  have hfB_nn : ∀ p x, 0 ≤ fB p x := fun ⟨i, b⟩ x ↦ by
    cases b
    · simpa [fB] using hfNeg_nn i x
    · simpa [fB] using hfPos_nn i x
  have hgc_m : ∀ i, Measurable (g_c i) := fun i ↦
    ((hfPos_m i).const_mul _).add ((hfNeg_m i).const_mul _)
  have hgc_nn : ∀ i x, 0 ≤ g_c i x := fun i x ↦
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hfPos_nn i x))
      (mul_nonneg (Nat.cast_nonneg _) (hfNeg_nn i x))
  have hgc_b : ∀ i, ∃ C, ∀ x, |g_c i x| ≤ C := fun i ↦ by
    obtain ⟨C₁, hC₁⟩ := hfPos_b i
    obtain ⟨C₂, hC₂⟩ := hfNeg_b i
    refine ⟨(c (i, true) : ℝ) * C₁ + (c (i, false) : ℝ) * C₂, fun x ↦ ?_⟩
    rw [abs_of_nonneg (hgc_nn i x)]
    have h1 : fPos i x ≤ C₁ := (le_abs_self _).trans (hC₁ x)
    have h2 : fNeg i x ≤ C₂ := (le_abs_self _).trans (hC₂ x)
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hpt : ∀ ω, EReal.exp (∑ p : Fin n × Bool, (c p : EReal) *
        -(ENNReal.ofReal (measurePairing (fB p) (X' (t p.1) ω)) : EReal)) =
      ENNReal.ofReal (Real.exp (-(∑ i : Fin n, measurePairing (g_c i) (X' (t i) ω)))) :=
    fun ω ↦ by
      have hterm : ∀ p : Fin n × Bool, (c p : EReal) *
          -(ENNReal.ofReal (measurePairing (fB p) (X' (t p.1) ω)) : EReal) =
          (((c p : ℝ) * -(measurePairing (fB p) (X' (t p.1) ω)) : ℝ) : EReal) := fun p ↦ by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (measurePairing_nonneg (hfB_nn p)),
          ← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_mul]
      simp_rw [hterm]
      rw [← coe_finset_sum_ereal, EReal.exp_coe]
      congr 2
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : IsFiniteMeasure (X' (t i) ω) := hX'.2.2.1 (t i) ω
      rw [Fintype.sum_bool]
      simp only [fB, g_c, ↓reduceIte, Bool.false_eq_true]
      rw [measurePairing_add ((hfPos_m i).const_mul _)
          (by obtain ⟨C₁, hC₁⟩ := hfPos_b i
              exact ⟨(c (i, true) : ℝ) * C₁, fun x ↦ by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hC₁ x) (Nat.cast_nonneg _)⟩)
          ((hfNeg_m i).const_mul _)
          (by obtain ⟨C₂, hC₂⟩ := hfNeg_b i
              exact ⟨(c (i, false) : ℝ) * C₂, fun x ↦ by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul_of_nonneg_left (hC₂ x) (Nat.cast_nonneg _)⟩),
        measurePairing_const_mul, measurePairing_const_mul]
      ring
  change ∫⁻ ω, EReal.exp (∑ p : Fin n × Bool, (c p : EReal) *
    -(ENNReal.ofReal (measurePairing (fB p) (X' (t p.1) ω)) : EReal)) ∂P' = _
  simp_rw [hpt]
  have hint : Integrable (fun ω ↦ Real.exp (-(∑ i : Fin n,
      measurePairing (g_c i) (X' (t i) ω)))) P' :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.neg
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hX'.stronglyMeasurable_measurePairing (hgc_m i) (hgc_b i)
            (t i)).aestronglyMeasurable)))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦
          measurePairing_nonneg (hgc_nn i))))
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm

/-- **Uniqueness in finite-dimensional bounded Borel pairing laws** for solutions of the
Mytnik–Xiong random-environment super-Brownian motion martingale problem across arbitrary
sample-space universes `Type u` and `Type v`. -/
theorem hasSameFiniteDimLaws_of_isSuperprocessMartingaleSolution_proof.{u, v}
    {Ω₁ : Type u} {Ω₂ : Type v} [m₁ : MeasurableSpace Ω₁] [m₂ : MeasurableSpace Ω₂]
    {ℱ₁ : Filtration ℝ≥0 m₁} {ℱ₂ : Filtration ℝ≥0 m₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
    {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
    (hg : IsEnvironmentCovariance g)
    (hX₁ : IsSuperprocessMartingaleSolution ℱ₁ P₁ μ g X₁)
    (hX₂ : IsSuperprocessMartingaleSolution ℱ₂ P₂ μ g X₂) :
    HasSameFiniteDimLaws P₁ P₂ X₁ X₂ := by
  have : IsProbabilityMeasure P₁ := hX₁.1
  have : IsProbabilityMeasure P₂ := hX₂.1
  have hmono : ∀ (n : ℕ) (t : Fin n → ℝ≥0), Monotone t →
      ∀ (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, Measurable (f i)) → (∀ i, ∃ C, ∀ x, |f i x| ≤ C) →
        P₁.map (fun ω i ↦ measurePairing (f i) (X₁ (t i) ω)) =
          P₂.map (fun ω i ↦ measurePairing (f i) (X₂ (t i) ω)) := by
    intro n t ht f hf_meas hf_bdd
    let fPos : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ max (f i x) 0
    let fNeg : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ max (-f i x) 0
    have hfPos_m : ∀ i, Measurable (fPos i) := fun i ↦ (hf_meas i).max measurable_const
    have hfNeg_m : ∀ i, Measurable (fNeg i) := fun i ↦ (hf_meas i).neg.max measurable_const
    have hfPos_nn : ∀ i x, 0 ≤ fPos i x := fun _ _ ↦ le_max_right _ _
    have hfNeg_nn : ∀ i x, 0 ≤ fNeg i x := fun _ _ ↦ le_max_right _ _
    have hfPos_b : ∀ i, ∃ C, ∀ x, |fPos i x| ≤ C := fun i ↦ by
      obtain ⟨C, hC⟩ := hf_bdd i
      refine ⟨max C 0, fun x ↦ ?_⟩
      rw [abs_of_nonneg (hfPos_nn i x)]
      exact max_le (((le_abs_self _).trans (hC x)).trans (le_max_left _ _)) (le_max_right _ _)
    have hfNeg_b : ∀ i, ∃ C, ∀ x, |fNeg i x| ≤ C := fun i ↦ by
      obtain ⟨C, hC⟩ := hf_bdd i
      refine ⟨max C 0, fun x ↦ ?_⟩
      rw [abs_of_nonneg (hfNeg_nn i x)]
      exact max_le (((neg_le_abs _).trans (hC x)).trans (le_max_left _ _)) (le_max_right _ _)
    let fB : Fin n × Bool → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ if p.2 then fPos p.1 else fNeg p.1
    have hfB_m : ∀ p, Measurable (fB p) := fun ⟨i, b⟩ ↦ by
      cases b
      · simpa [fB] using hfNeg_m i
      · simpa [fB] using hfPos_m i
    have hfB_b : ∀ p, ∃ C, ∀ x, |fB p x| ≤ C := fun ⟨i, b⟩ ↦ by
      cases b
      · simpa [fB] using hfNeg_b i
      · simpa [fB] using hfPos_b i
    let Y₁ : Ω₁ → (Fin n × Bool) → ℝ≥0∞ :=
      fun ω p ↦ ENNReal.ofReal (measurePairing (fB p) (X₁ (t p.1) ω))
    let Y₂ : Ω₂ → (Fin n × Bool) → ℝ≥0∞ :=
      fun ω p ↦ ENNReal.ofReal (measurePairing (fB p) (X₂ (t p.1) ω))
    have hY₁_m : Measurable Y₁ := measurable_pi_iff.mpr fun p ↦
      ((hX₁.2.2.2.2.1 (fB p) (hfB_m p) (hfB_b p)).1.measurable (i := t p.1)).ennreal_ofReal
    have hY₂_m : Measurable Y₂ := measurable_pi_iff.mpr fun p ↦
      ((hX₂.2.2.2.2.1 (fB p) (hfB_m p) (hfB_b p)).1.measurable (i := t p.1)).ennreal_ofReal
    have hident : IdentDistrib Y₁ Y₂ P₁ P₂ := by
      rw [TauCeti.Probability.identDistrib_iff_forall_lintegral_exp_sum_eq
        hY₁_m.aemeasurable hY₂_m.aemeasurable]
      intro c
      let g_c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦
        (c (i, true) : ℝ) * fPos i x + (c (i, false) : ℝ) * fNeg i x
      have hgc_m : ∀ i, Measurable (g_c i) := fun i ↦
        ((hfPos_m i).const_mul _).add ((hfNeg_m i).const_mul _)
      have hgc_nn : ∀ i x, 0 ≤ g_c i x := fun i x ↦
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hfPos_nn i x))
          (mul_nonneg (Nat.cast_nonneg _) (hfNeg_nn i x))
      have hgc_b : ∀ i, ∃ C, ∀ x, |g_c i x| ≤ C := fun i ↦ by
        obtain ⟨C₁, hC₁⟩ := hfPos_b i
        obtain ⟨C₂, hC₂⟩ := hfNeg_b i
        refine ⟨(c (i, true) : ℝ) * C₁ + (c (i, false) : ℝ) * C₂, fun x ↦ ?_⟩
        rw [abs_of_nonneg (hgc_nn i x)]
        have h1 : fPos i x ≤ C₁ := (le_abs_self _).trans (hC₁ x)
        have h2 : fNeg i x ≤ C₂ := (le_abs_self _).trans (hC₂ x)
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      have hl1 := lintegral_erealExp_split_eq hX₁ t fPos fNeg hfPos_m hfNeg_m hfPos_b hfNeg_b
        hfPos_nn hfNeg_nn c
      have hl2 := lintegral_erealExp_split_eq hX₂ t fPos fNeg hfPos_m hfNeg_m hfPos_b hfNeg_b
        hfPos_nn hfNeg_nn c
      change (∫⁻ ω, EReal.exp (∑ p : Fin n × Bool, (c p : EReal) *
        -(ENNReal.ofReal (measurePairing (if p.2 then fPos p.1 else fNeg p.1)
          (X₁ (t p.1) ω)) : EReal)) ∂P₁) =
        ∫⁻ ω, EReal.exp (∑ p : Fin n × Bool, (c p : EReal) *
        -(ENNReal.ofReal (measurePairing (if p.2 then fPos p.1 else fNeg p.1)
          (X₂ (t p.1) ω)) : EReal)) ∂P₂
      rw [hl1, hl2, laplace_monotone_meas_eq hX₁ hX₂ hg ht hgc_m hgc_b hgc_nn]
    let Φ : ((Fin n × Bool) → ℝ≥0∞) → (Fin n → ℝ) :=
      fun v i ↦ (v (i, true)).toReal - (v (i, false)).toReal
    have hΦ_m : Measurable Φ := measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply (i, true)).ennreal_toReal).sub
        ((measurable_pi_apply (i, false)).ennreal_toReal)
    have hcomp := (hident.comp hΦ_m).map_eq
    have heq₁ : Φ ∘ Y₁ = fun ω i ↦ measurePairing (f i) (X₁ (t i) ω) := by
      ext ω i
      have : IsFiniteMeasure (X₁ (t i) ω) := hX₁.2.2.1 (t i) ω
      dsimp only [Function.comp_def, Φ, Y₁, fB]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [ENNReal.toReal_ofReal (measurePairing_nonneg (hfPos_nn i)),
        ENNReal.toReal_ofReal (measurePairing_nonneg (hfNeg_nn i)),
        ← measurePairing_sub (hfPos_m i) (hfPos_b i) (hfNeg_m i) (hfNeg_b i)]
      congr 1; ext x; dsimp only [fPos, fNeg]
      rcases le_total (f i x) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    have heq₂ : Φ ∘ Y₂ = fun ω i ↦ measurePairing (f i) (X₂ (t i) ω) := by
      ext ω i
      have : IsFiniteMeasure (X₂ (t i) ω) := hX₂.2.2.1 (t i) ω
      dsimp only [Function.comp_def, Φ, Y₂, fB]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [ENNReal.toReal_ofReal (measurePairing_nonneg (hfPos_nn i)),
        ENNReal.toReal_ofReal (measurePairing_nonneg (hfNeg_nn i)),
        ← measurePairing_sub (hfPos_m i) (hfPos_b i) (hfNeg_m i) (hfNeg_b i)]
      congr 1; ext x; dsimp only [fPos, fNeg]
      rcases le_total (f i x) 0 with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    rwa [heq₁, heq₂] at hcomp
  intro n t f hf_meas hf_bdd
  let σ : Equiv.Perm (Fin n) := Tuple.sort t
  have hsorted := hmono n (t ∘ σ) (Tuple.monotone_sort t) (f ∘ σ)
    (fun i ↦ hf_meas (σ i)) (fun i ↦ hf_bdd (σ i))
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun v i ↦ v (σ.symm i)
  have hΨ_m : Measurable Ψ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ.symm i)
  have hmap₁ : Measurable (fun ω i ↦ measurePairing ((f ∘ σ) i) (X₁ ((t ∘ σ) i) ω)) :=
    measurable_pi_iff.mpr fun i ↦
      (hX₁.2.2.2.2.1 (f (σ i)) (hf_meas (σ i)) (hf_bdd (σ i))).1.measurable (i := t (σ i))
  have hmap₂ : Measurable (fun ω i ↦ measurePairing ((f ∘ σ) i) (X₂ ((t ∘ σ) i) ω)) :=
    measurable_pi_iff.mpr fun i ↦
      (hX₂.2.2.2.2.1 (f (σ i)) (hf_meas (σ i)) (hf_bdd (σ i))).1.measurable (i := t (σ i))
  have hpush := congrArg (Measure.map Ψ) hsorted
  rw [Measure.map_map hΨ_m hmap₁, Measure.map_map hΨ_m hmap₂] at hpush
  have hrew₁ : Ψ ∘ (fun ω i ↦ measurePairing ((f ∘ σ) i) (X₁ ((t ∘ σ) i) ω)) =
      fun ω i ↦ measurePairing (f i) (X₁ (t i) ω) := by
    ext ω i; simp [Ψ]
  have hrew₂ : Ψ ∘ (fun ω i ↦ measurePairing ((f ∘ σ) i) (X₂ ((t ∘ σ) i) ω)) =
      fun ω i ↦ measurePairing (f i) (X₂ (t i) ω) := by
    ext ω i; simp [Ψ]
  rwa [hrew₁, hrew₂] at hpush

end FiniteDimUniqueness

end ProbabilityTheory
