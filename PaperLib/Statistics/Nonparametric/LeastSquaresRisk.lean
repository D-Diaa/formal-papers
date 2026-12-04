module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension

/-!
# Least-Squares Risk Functionals, Approximate ERM, and Pseudo-Dimension Combinators

Nonparametric least-squares empirical and population squared-error risk functionals, approximate
empirical risk minimization (ERM), elementary log-ratio and finite covering extraction helpers,
pseudo-dimension preservation under monotone post-composition and finite multi-head indexing, and
pointwise-separability combinators.

## Main declarations

- `ProbabilityTheory.sampleSqError`, `ProbabilityTheory.popSqError`,
  `ProbabilityTheory.empiricalSqLoss`, `ProbabilityTheory.IsApproxLeastSquaresERM`,
  `ProbabilityTheory.sampleSqError_le_of_isApproxLeastSquaresERM`,
  `ProbabilityTheory.tendsto_popSqError_of_bdd`,
  `ProbabilityTheory.mul_log_exp_one_mul_div_le`,
  `ProbabilityTheory.exists_finset_cover_evalSet`: empirical and population squared-error risks,
  approximate least-squares ERM predicate, dominated convergence for population squared error, and
  finite $L^\infty$ covering-net extraction under bounded pseudo-dimension.
- `ProbabilityTheory.hasPseudoDimLe_comp_mono`,
  `ProbabilityTheory.hasPseudoDimLe_comp_continuous_mono`,
  `ProbabilityTheory.hasPseudoDimLe_comp_clip`,
  `ProbabilityTheory.hasPseudoDimLe_indexedHeads`,
  `ProbabilityTheory.HasCountablePointwiseDense.of_countable_domain`,
  `ProbabilityTheory.HasCountablePointwiseDense.comp_continuous`,
  `ProbabilityTheory.HasCountablePointwiseDense.comp_clip`,
  `ProbabilityTheory.hasCountablePointwiseDense_indexedHeads`: pseudo-dimension and pointwise
  separability combinators for monotone/clipped compositions and finite indexed head classes.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Least-Squares Risk Functionals, Approximate ERM, and Covering Extraction -/

section LeastSquaresRisk
variable {α : Type*}

private lemma sq_sub_le_four_mul_sq {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (a - b) ^ 2 ≤ 4 * B ^ 2 := by
  have : |a - b| ≤ 2 * B := by linarith [abs_sub a b]
  nlinarith [sq_abs (a - b), abs_nonneg (a - b)]

/-- Empirical squared error $\frac{1}{n}\sum_{i=1}^n (q(x_i) - \gamma(x_i))^2$. -/
def sampleSqError {n : ℕ} (x : Fin n → α) (q γ : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (q (x i) - γ (x i)) ^ 2

/-- Definitional expansion of `sampleSqError`. -/
lemma sampleSqError_def {n : ℕ} (x : Fin n → α) (q γ : α → ℝ) :
    sampleSqError x q γ = (n : ℝ)⁻¹ * ∑ i : Fin n, (q (x i) - γ (x i)) ^ 2 := by rfl

/-- The empirical squared error of a function against itself vanishes. -/
@[simp, grind =] theorem sampleSqError_self {n : ℕ} (x : Fin n → α) (q : α → ℝ) :
    sampleSqError x q q = 0 := by simp [sampleSqError_def]

/-- On an empty sample (`n = 0`), `sampleSqError` vanishes. -/
@[simp, grind =] theorem sampleSqError_zero (x : Fin 0 → α) (q γ : α → ℝ) :
    sampleSqError x q γ = 0 := by simp [sampleSqError_def]

/-- Nonnegativity of `sampleSqError`. -/
theorem sampleSqError_nonneg {n : ℕ} (x : Fin n → α) (q γ : α → ℝ) :
    0 ≤ sampleSqError x q γ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of `sampleSqError` in its two function arguments. -/
theorem sampleSqError_comm {n : ℕ} (x : Fin n → α) (q γ : α → ℝ) :
    sampleSqError x q γ = sampleSqError x γ q := by
  simp only [sampleSqError_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic triangle inequality for `sampleSqError`. -/
theorem sampleSqError_le_two_mul_add {n : ℕ} (x : Fin n → α) (f g h : α → ℝ) :
    sampleSqError x f h ≤ 2 * sampleSqError x f g + 2 * sampleSqError x g h := by
  simp only [sampleSqError_def]
  have hsum : ∑ i : Fin n, (f (x i) - h (x i)) ^ 2 ≤
      2 * ∑ i : Fin n, (f (x i) - g (x i)) ^ 2 + 2 * ∑ i : Fin n, (g (x i) - h (x i)) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      nlinarith [sq_nonneg ((f (x i) - g (x i)) - (g (x i) - h (x i)))]
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))]

/-- Product measurability of `x ↦ sampleSqError x q γ` for measurable `q` and `γ`. -/
theorem measurable_sampleSqError [MeasurableSpace α] {n : ℕ} {q γ : α → ℝ}
    (hq : Measurable q) (hγ : Measurable γ) :
    Measurable (fun x : Fin n → α ↦ sampleSqError x q γ) := by
  simp_rw [sampleSqError_def]
  exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
    ((hq.comp (measurable_pi_apply i)).sub (hγ.comp (measurable_pi_apply i))).pow_const 2

/-- Population squared error $\int_\alpha (q(a) - \gamma(a))^2 \, \mathrm{d}P(a)$. -/
def popSqError [MeasurableSpace α] (P : Measure α) (q γ : α → ℝ) : ℝ :=
  ∫ a, (q a - γ a) ^ 2 ∂P

/-- Definitional expansion of `popSqError`. -/
lemma popSqError_def [MeasurableSpace α] (P : Measure α) (q γ : α → ℝ) :
    popSqError P q γ = ∫ a, (q a - γ a) ^ 2 ∂P := by rfl

/-- The population squared error of a function against itself vanishes. -/
@[simp, grind =] theorem popSqError_self [MeasurableSpace α] (P : Measure α) (q : α → ℝ) :
    popSqError P q q = 0 := by simp [popSqError_def]

/-- Population squared error vanishes under the zero measure. -/
@[simp, grind =] theorem popSqError_zero_measure [MeasurableSpace α] (q γ : α → ℝ) :
    popSqError (0 : Measure α) q γ = 0 := by simp [popSqError_def]

/-- Nonnegativity of `popSqError`. -/
theorem popSqError_nonneg [MeasurableSpace α] (P : Measure α) (q γ : α → ℝ) :
    0 ≤ popSqError P q γ := integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of `popSqError` in its two function arguments. -/
theorem popSqError_comm [MeasurableSpace α] (P : Measure α) (q γ : α → ℝ) :
    popSqError P q γ = popSqError P γ q := by
  simp only [popSqError_def]; congr 1; funext a; ring

/-- Uniform bound `popSqError P q γ ≤ 4 * B ^ 2` when `|q| ≤ B` and `|γ| ≤ B`. -/
theorem popSqError_le_four_mul_sq [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {q γ : α → ℝ} (hq : Measurable q) (hγ : Measurable γ) {B : ℝ}
    (hqB : ∀ a, |q a| ≤ B) (hγB : ∀ a, |γ a| ≤ B) : popSqError P q γ ≤ 4 * B ^ 2 := by
  have hint : Integrable (fun a ↦ (q a - γ a) ^ 2) P :=
    Integrable.of_bound ((hq.sub hγ).pow_const 2).aestronglyMeasurable (4 * B ^ 2)
      (ae_of_all P fun a ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four_mul_sq (hqB a) (hγB a))
  exact (integral_mono hint (integrable_const _) fun a ↦
    sq_sub_le_four_mul_sq (hqB a) (hγB a)).trans_eq (by simp)

/-- Expectation of `sampleSqError` over an i.i.d. sample equals `popSqError` for `n ≥ 1`. -/
theorem integral_sampleSqError_pi [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {q γ : α → ℝ} (hint : Integrable (fun a ↦ (q a - γ a) ^ 2) P) :
    ∫ x : Fin n → α, sampleSqError x q γ ∂(Measure.pi fun _ : Fin n ↦ P) = popSqError P q γ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [show (fun x : Fin n → α ↦ sampleSqError x q γ) =
      fun x ↦ empiricalExpectation x (fun a ↦ (q a - γ a) ^ 2) by
    ext x; simp [sampleSqError_def, empiricalExpectation_def],
    integral_empiricalExpectation_pi (κ := Fin n) hint, popSqError_def]

/-- Dominated convergence for population squared error along a uniformly bounded pointwise
convergent sequence of measurable functions. -/
theorem tendsto_popSqError_of_bdd [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {B : ℝ} {γ f : α → ℝ} {u : ℕ → α → ℝ} (hγ : Measurable γ) (hγB : ∀ a, |γ a| ≤ B)
    (hm : ∀ k, Measurable (u k)) (hB : ∀ k a, |u k a| ≤ B)
    (hlim : ∀ a, Tendsto (fun k ↦ u k a) atTop (𝓝 (f a))) :
    Tendsto (fun k ↦ popSqError P (u k) γ) atTop (𝓝 (popSqError P f γ)) := by
  simp_rw [popSqError_def]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * B ^ 2)
    (fun k ↦ ((hm k).sub hγ).pow_const 2 |>.aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_of_all P fun a ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_sub_le_four_mul_sq (hB k a) (hγB a))
    (ae_of_all P fun a ↦ ((hlim a).sub_const (γ a)).pow 2)

/-- Empirical squared loss $\frac{1}{n}\sum_{i=1}^n (y_i - f(x_i))^2$. -/
def empiricalSqLoss {n : ℕ} (x : Fin n → α) (y : Fin n → ℝ) (f : α → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2

/-- Definitional expansion of `empiricalSqLoss`. -/
lemma empiricalSqLoss_def {n : ℕ} (x : Fin n → α) (y : Fin n → ℝ) (f : α → ℝ) :
    empiricalSqLoss x y f = (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - f (x i)) ^ 2 := by rfl

/-- On an empty sample (`n = 0`), `empiricalSqLoss` vanishes. -/
@[simp, grind =] theorem empiricalSqLoss_zero (x : Fin 0 → α) (y : Fin 0 → ℝ) (f : α → ℝ) :
    empiricalSqLoss x y f = 0 := by simp [empiricalSqLoss_def]

/-- Nonnegativity of `empiricalSqLoss`. -/
theorem empiricalSqLoss_nonneg {n : ℕ} (x : Fin n → α) (y : Fin n → ℝ) (f : α → ℝ) :
    0 ≤ empiricalSqLoss x y f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Approximate least-squares empirical risk minimizer predicate with optimization slack
$\delta_{\mathrm{opt}}$. -/
def IsApproxLeastSquaresERM {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) (y : Fin n → ℝ)
    (δ_opt : ℝ) (f_hat : α → ℝ) : Prop :=
  f_hat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalSqLoss x y f_hat ≤ empiricalSqLoss x y f + δ_opt

/-- Definitional expansion of `IsApproxLeastSquaresERM`. -/
lemma isApproxLeastSquaresERM_def {n : ℕ} (ℱ : Set (α → ℝ)) (x : Fin n → α) (y : Fin n → ℝ)
    (δ_opt : ℝ) (f_hat : α → ℝ) :
    IsApproxLeastSquaresERM ℱ x y δ_opt f_hat =
      (f_hat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalSqLoss x y f_hat ≤ empiricalSqLoss x y f + δ_opt) := by rfl

/-- Equivalence characterization of `IsApproxLeastSquaresERM`. -/
@[simp, grind =] theorem isApproxLeastSquaresERM_iff {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {y : Fin n → ℝ} {δ_opt : ℝ} {f_hat : α → ℝ} :
    IsApproxLeastSquaresERM ℱ x y δ_opt f_hat ↔
      f_hat ∈ ℱ ∧ ∀ f ∈ ℱ, empiricalSqLoss x y f_hat ≤ empiricalSqLoss x y f + δ_opt := by
  exact Iff.rfl

/-- An approximate least-squares ERM belongs to the hypothesis class $\mathcal{F}$. -/
theorem IsApproxLeastSquaresERM.mem {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α} {y : Fin n → ℝ}
    {δ_opt : ℝ} {f_hat : α → ℝ} (h : IsApproxLeastSquaresERM ℱ x y δ_opt f_hat) :
    f_hat ∈ ℱ := h.1

/-- Optimality inequality for an approximate least-squares ERM against any
$f \in \mathcal{F}$. -/
theorem IsApproxLeastSquaresERM.empiricalSqLoss_le {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {y : Fin n → ℝ} {δ_opt : ℝ} {f_hat : α → ℝ} (h : IsApproxLeastSquaresERM ℱ x y δ_opt f_hat)
    {f : α → ℝ} (hf : f ∈ ℱ) :
    empiricalSqLoss x y f_hat ≤ empiricalSqLoss x y f + δ_opt := h.2 f hf

/-- Any approximate least-squares ERM automatically forces $\delta_{\mathrm{opt}} \ge 0$. -/
theorem IsApproxLeastSquaresERM.nonneg_tol {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {y : Fin n → ℝ} {δ_opt : ℝ} {f_hat : α → ℝ} (h : IsApproxLeastSquaresERM ℱ x y δ_opt f_hat) :
    0 ≤ δ_opt := by linarith [h.2 f_hat h.1]

/-- Enlarging the optimization tolerance preserves `IsApproxLeastSquaresERM`. -/
theorem IsApproxLeastSquaresERM.mono_tol {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {y : Fin n → ℝ} {δ₁ δ₂ : ℝ} {f_hat : α → ℝ} (h : IsApproxLeastSquaresERM ℱ x y δ₁ f_hat)
    (hle : δ₁ ≤ δ₂) : IsApproxLeastSquaresERM ℱ x y δ₂ f_hat :=
  ⟨h.1, fun f hf ↦ (h.2 f hf).trans (by linarith)⟩

/-- Basic algebraic inequality for approximate least-squares ERM under additive noise
$y_i = \gamma(x_i) + e_i$. -/
theorem sampleSqError_le_of_isApproxLeastSquaresERM {n : ℕ} {ℱ : Set (α → ℝ)} {x : Fin n → α}
    {γ : α → ℝ} {e : Fin n → ℝ} {δ_opt : ℝ} {f_hat : α → ℝ}
    (herm : IsApproxLeastSquaresERM ℱ x (fun i ↦ γ (x i) + e i) δ_opt f_hat)
    {f : α → ℝ} (hf : f ∈ ℱ) :
    sampleSqError x f_hat γ ≤ sampleSqError x f γ +
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, e i * (f_hat (x i) - f (x i)) + δ_opt := by
  have hloss := herm.2 f hf
  simp only [empiricalSqLoss_def, sampleSqError_def] at hloss ⊢
  have hexp : ∀ g : α → ℝ, ∑ i : Fin n, (γ (x i) + e i - g (x i)) ^ 2 =
      ∑ i : Fin n, (g (x i) - γ (x i)) ^ 2 -
        2 * ∑ i : Fin n, e i * (g (x i) - γ (x i)) + ∑ i : Fin n, (e i) ^ 2 := fun g ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp f_hat, hexp f] at hloss
  have hdiff : ∑ i : Fin n, e i * (f_hat (x i) - f (x i)) =
      ∑ i : Fin n, e i * (f_hat (x i) - γ (x i)) - ∑ i : Fin n, e i * (f (x i) - γ (x i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff]; linarith

/-- Elementary log-ratio inequality $p \log(e n / p) \le n$ for $1 \le p$ and $0 < n$. -/
theorem mul_log_exp_one_mul_div_le {p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n) :
    (p : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (p : ℝ)) ≤ (n : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hdiv_pos : 0 < (n : ℝ) / (p : ℝ) := div_pos (Nat.cast_pos.mpr hn) hp_pos
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' hdiv_pos.ne', Real.log_exp]
  exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hdiv_pos])
    hp_pos.le).trans_eq (mul_div_cancel₀ _ hp_pos.ne')

/-- Finite $\ell^\infty$ covering-net extraction on the sample evaluation set `evalSet ℱ z`
satisfying the Anthony–Bartlett cardinality bound under `HasPseudoDimLe ℱ p`. -/
theorem exists_finset_cover_evalSet {m p : ℕ} {B : ℝ} {τ : ℝ≥0}
    {ℱ : Set (α → ℝ)} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hp : 1 ≤ p) (hpm : p ≤ m)
    (hτ_pos : 0 < (τ : ℝ)) (hτ_le : (τ : ℝ) ≤ 2 * B) (hpdim : HasPseudoDimLe ℱ p)
    (z : Fin m → α) :
    ∃ S : Finset (Fin m → ℝ),
      (∀ u ∈ S, u ∈ evalSet ℱ z) ∧
      (∀ f ∈ ℱ, ∃ u ∈ S, ∀ i : Fin m, |f (z i) - u i| ≤ (τ : ℝ)) ∧
      (S.card : ℝ) ≤ (2 * Real.exp 1 * (m : ℝ) * B / ((τ : ℝ) * (p : ℝ))) ^ p := by
  have hcov_ne := hpdim.coveringNumber_evalSet_ne_top hbdd hτ_pos z
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_enc⟩ := Metric.exists_set_encard_eq_coveringNumber hcov_ne
  refine ⟨hC_fin.toFinset, fun u hu ↦ hC_sub (hC_fin.mem_toFinset.mp hu), fun f hf ↦ ?_, ?_⟩
  · obtain ⟨u, huC, hed⟩ := hC_cov (mem_evalSet_iff.mpr ⟨f, hf, rfl⟩)
    have hdist : dist (fun i ↦ f (z i)) u ≤ (τ : ℝ) := by
      simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hed
    exact ⟨u, hC_fin.mem_toFinset.mpr huC, fun i ↦ by
      simpa [Real.dist_eq] using ((dist_pi_le_iff (NNReal.coe_nonneg τ)).mp hdist) i⟩
  · have hcard : hC_fin.toFinset.card = (Metric.coveringNumber τ (evalSet ℱ z)).toNat :=
      Nat.cast_injective <| by
        rw [← Set.encard_coe_eq_coe_finsetCard, hC_fin.coe_toFinset, hC_enc,
          ENat.natCast_toNat hcov_ne]
    rw [hcard]
    exact hpdim.coveringNumber_evalSet_le_exp_mul_div_pow hbdd hp hpm hτ_pos hτ_le z

end LeastSquaresRisk

/-! ### 2. Pseudo-Dimension and Pointwise-Separability Combinators -/

section Combinators

/-- Monotone post-composition does not increase pseudo-dimension. -/
theorem hasPseudoDimLe_comp_mono {α : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {φ : ℝ → ℝ} (hmono : Monotone φ) :
    HasPseudoDimLe ((fun f a ↦ φ (f a)) '' ℱ) d := by
  classical
  refine hasPseudoDimLe_iff.mpr fun x y hshat ↦ ?_
  have hex_f : ∀ γ : Fin (d + 1) → Bool, ∃ f ∈ ℱ,
      ∀ i : Fin (d + 1), (y i < φ (f (x i))) ↔ γ i = true := fun γ ↦ by
    obtain ⟨_, ⟨f, hf, rfl⟩, hiff⟩ := hshat γ; exact ⟨f, hf, hiff⟩
  choose F hF_mem hF_iff using hex_f
  let S : Fin (d + 1) → Finset (Fin (d + 1) → Bool) :=
    fun i ↦ Finset.univ.filter fun γ ↦ γ i = false
  let T : Fin (d + 1) → Finset (Fin (d + 1) → Bool) :=
    fun i ↦ Finset.univ.filter fun γ ↦ γ i = true
  have hS : ∀ i, (S i).Nonempty := fun i ↦ ⟨fun _ ↦ false, by simp [S]⟩
  have hT : ∀ i, (T i).Nonempty := fun i ↦ ⟨fun _ ↦ true, by simp [T]⟩
  let y' : Fin (d + 1) → ℝ := fun i ↦
    ((S i).sup' (hS i) (fun γ ↦ F γ (x i)) + (T i).inf' (hT i) (fun γ ↦ F γ (x i))) / 2
  refine hasPseudoDimLe_iff.mp hpdim x y' fun γ ↦ ⟨F γ, hF_mem γ, fun i ↦ ?_⟩
  have hsep : ∀ δ₁ ∈ S i, ∀ δ₂ ∈ T i, F δ₁ (x i) < F δ₂ (x i) := fun δ₁ h1 δ₂ h2 ↦ by
    have hle : φ (F δ₁ (x i)) ≤ y i :=
      not_lt.mp ((hF_iff δ₁ i).not.mpr (by simp [(Finset.mem_filter.mp h1).2]))
    have hgt : y i < φ (F δ₂ (x i)) := (hF_iff δ₂ i).mpr (Finset.mem_filter.mp h2).2
    by_contra! hge; exact hgt.not_ge ((hmono hge).trans hle)
  have hlt : (S i).sup' (hS i) (fun δ ↦ F δ (x i)) < (T i).inf' (hT i) (fun δ ↦ F δ (x i)) :=
    (Finset.sup'_lt_iff (hS i)).mpr fun δ₁ h1 ↦ (Finset.lt_inf'_iff (hT i)).mpr (hsep δ₁ h1)
  dsimp only [y']; cases hγi : γ i
  · have := Finset.le_sup' (fun δ ↦ F δ (x i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγi⟩ : γ ∈ S i)
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd h Bool.false_ne_true⟩
  · have := Finset.inf'_le (fun δ ↦ F δ (x i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγi⟩ : γ ∈ T i)
    exact ⟨fun _ ↦ rfl, fun _ ↦ by linarith⟩

/-- Continuous monotone post-composition does not increase pseudo-dimension. -/
theorem hasPseudoDimLe_comp_continuous_mono {α : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {φ : ℝ → ℝ} (_hcont : Continuous φ) (hmono : Monotone φ) :
    HasPseudoDimLe ((fun f a ↦ φ (f a)) '' ℱ) d := hasPseudoDimLe_comp_mono hpdim hmono

/-- Symmetric clipping $u \mapsto \max(-B, \min(B, u))$ does not increase pseudo-dimension. -/
theorem hasPseudoDimLe_comp_clip {α : Type*} {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) (B : ℝ) :
    HasPseudoDimLe ((fun f a ↦ max (-B) (min B (f a))) '' ℱ) d :=
  hasPseudoDimLe_comp_mono hpdim fun _ _ hab ↦ max_le_max_left (-B) (min_le_min_left B hab)

/-- Finite indexed multi-head classes sum their head pseudo-dimension bounds. -/
theorem hasPseudoDimLe_indexedHeads {α β κ : Type*} [Fintype κ] (sel : α → κ) (feat : α → β)
    (𝒢 : κ → Set (β → ℝ)) (d : κ → ℕ) (hpdim : ∀ k, HasPseudoDimLe (𝒢 k) (d k)) :
    HasPseudoDimLe {f : α → ℝ | ∃ h : κ → β → ℝ, (∀ k, h k ∈ 𝒢 k) ∧
      ∀ a, f a = h (sel a) (feat a)} (∑ k : κ, d k) := by
  classical
  refine hasPseudoDimLe_iff.mpr fun x y hshat ↦ ?_
  let fib : κ → Finset (Fin ((∑ k : κ, d k) + 1)) :=
    fun k ↦ Finset.univ.filter fun i ↦ sel (x i) = k
  have hsum_card : ∑ k : κ, (fib k).card = (∑ k : κ, d k) + 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset κ) fib := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj,
      show Finset.univ.biUnion fib = Finset.univ by ext i; simp [fib], Finset.card_fin]
  have hex_k : ∃ k : κ, d k + 1 ≤ (fib k).card := by
    by_contra! hall
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ Nat.lt_succ_iff.mp (hall k)
    omega
  obtain ⟨k, hk_card⟩ := hex_k
  let e : Fin (fib k).card ≃ fib k := (Fintype.equivFinOfCardEq (by simp)).symm
  let idx : Fin (d k + 1) → Fin ((∑ j : κ, d j) + 1) := fun j ↦ (e (Fin.castLE hk_card j)).1
  have hidx_inj : Function.Injective idx := fun _ _ hEq ↦
    Fin.castLE_injective hk_card (e.injective (Subtype.ext hEq))
  have hidx_sel : ∀ j, sel (x (idx j)) = k := fun j ↦
    (Finset.mem_filter.mp (e (Fin.castLE hk_card j)).2).2
  refine hasPseudoDimLe_iff.mp (hpdim k) (fun j ↦ feat (x (idx j))) (fun j ↦ y (idx j))
    fun γ ↦ ?_
  let γ' : Fin ((∑ j : κ, d j) + 1) → Bool := fun i ↦
    if h : ∃ j : Fin (d k + 1), idx j = i then γ h.choose else false
  obtain ⟨f, ⟨h, hh_mem, hf_eq⟩, hiff⟩ := hshat γ'
  refine ⟨h k, hh_mem k, fun j ↦ ?_⟩
  have hγ'_eq : γ' (idx j) = γ j := by
    dsimp [γ']; split_ifs with hex
    · exact congrArg γ (hidx_inj hex.choose_spec)
    · exact (hex ⟨j, rfl⟩).elim
  simpa [hf_eq (x (idx j)), hidx_sel j, hγ'_eq] using hiff (idx j)

/-- On any countable domain, every function class admits a countable pointwise-dense subclass. -/
theorem HasCountablePointwiseDense.of_countable_domain {α : Type*} [Countable α]
    (ℱ : Set (α → ℝ)) : HasCountablePointwiseDense ℱ := by
  obtain ⟨ℱ₀, hℱ₀_cnt, hℱ₀_sub, hℱ₀_cl⟩ := TopologicalSpace.exists_countable_dense_subset ℱ
  refine ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, fun f hf ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hℱ₀_cl hf)
  exact ⟨u, hu_mem, fun a ↦ (continuous_apply a).continuousAt.tendsto.comp hu_tend⟩

/-- Continuous post-composition preserves `HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.comp_continuous {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    HasCountablePointwiseDense ((fun f a ↦ φ (f a)) '' ℱ) := by
  obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hℱ
  refine ⟨(fun f a ↦ φ (f a)) '' ℱ₀, image_mono hℱ₀_sub, hℱ₀_cnt.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := hℱ₀_lim f hf
  exact ⟨fun k a ↦ φ (u k a), fun k ↦ mem_image_of_mem _ (hu_mem k),
    fun a ↦ hφ.continuousAt.tendsto.comp (hu_lim a)⟩

/-- Symmetric clipping preserves `HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.comp_clip {α : Type*} {ℱ : Set (α → ℝ)}
    (hℱ : HasCountablePointwiseDense ℱ) (B : ℝ) :
    HasCountablePointwiseDense ((fun f a ↦ max (-B) (min B (f a))) '' ℱ) :=
  hℱ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))

/-- Finite indexed multi-head classes preserve `HasCountablePointwiseDense`. -/
theorem hasCountablePointwiseDense_indexedHeads {α β κ : Type*} [Finite κ] (sel : α → κ)
    (feat : α → β) (𝒢 : κ → Set (β → ℝ)) (h𝒢 : ∀ k, HasCountablePointwiseDense (𝒢 k)) :
    HasCountablePointwiseDense {f : α → ℝ | ∃ h : κ → β → ℝ, (∀ k, h k ∈ 𝒢 k) ∧
      ∀ a, f a = h (sel a) (feat a)} := by
  choose 𝒢₀ h𝒢₀_sub h𝒢₀_cnt h𝒢₀_lim using h𝒢
  let assemble : (κ → β → ℝ) → α → ℝ := fun h a ↦ h (sel a) (feat a)
  refine ⟨assemble '' (Set.univ.pi 𝒢₀), ?_, (Set.countable_univ_pi h𝒢₀_cnt).image assemble, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩; exact ⟨h, fun k ↦ h𝒢₀_sub k (hh k (Set.mem_univ k)), fun _ ↦ rfl⟩
  · rintro f ⟨h, hh_mem, hf_eq⟩
    choose u hu_mem hu_lim using fun k ↦ h𝒢₀_lim k (h k) (hh_mem k)
    exact ⟨fun m ↦ assemble (fun k ↦ u k m),
      fun m ↦ ⟨fun k ↦ u k m, fun k _ ↦ hu_mem k m, rfl⟩,
      fun a ↦ by simpa [assemble, hf_eq a] using hu_lim (sel a) (feat a)⟩

end Combinators

end ProbabilityTheory
