module

public import PaperLib.Probability.LargeDeviations.Variational.HeatSemigroup
public import PaperLib.Probability.LargeDeviations.Variational.ColeHopf
public import PaperLib.Probability.LargeDeviations.Variational.LowerBound
public import PaperLib.Probability.LargeDeviations.Variational.OneStepIto
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Cylindrical Mollified Upper Bound for the Budhiraja–Dupuis Representation

This module constructs an explicit bounded-energy predictable control achieving exact equality in
the Budhiraja–Dupuis variational formula for any heat-mollified cylindrical functional of Brownian
increments on a uniform partition of `[0, T]`.

## Main definitions

* `PaperLib.coordHeat`, `PaperLib.mollifyPrefix`, `PaperLib.tailAt`, `PaperLib.cylPhi`,
  `PaperLib.cylStepPsi`: coordinate-wise heat mollification and backward Gaussian tail averaging
  for cylindrical functionals of `n` increments in `ℝ^m`.
* `PaperLib.uniformGridPt`, `PaperLib.pathIncrements`: uniform grid points `t_j = j (T / n)`
  and path increments on `[0, T]`.

## Main results

* `PaperLib.cylPhi_bounds`, `PaperLib.cylPhi_measurable`: uniform bounds and Borel measurability
  of the dynamic-programming value function.
* `PaperLib.heatSemigroup_cylStepPsi_delta`, `PaperLib.heatSemigroup_cylStepPsi_step`:
  one-step backward recursion identities relating `cylStepPsi` and `cylPhi`.
* `PaperLib.integral_cylPhi_eq_cylPhi_zero`: partition function identity for independent
  Brownian increments.
* `PaperLib.exists_control_for_mollified_cylindrical`: existence of a bounded-energy predictable
  control attaining exact equality in the variational representation for mollified cylindrical
  functionals, with energy bounded by `2 C`.

## References

* M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*,
  Ann. Probab. **26** (1998), no. 4, 1641–1659, doi:10.1214/aop/1022855876.
* A. Budhiraja and P. Dupuis, *A variational representation for positive functionals of infinite
  dimensional Brownian motion*, Probab. Math. Statist. **20** (2000), no. 1, 39–61.
* P. Dupuis and R. S. Ellis, *A Weak Convergence Approach to the Theory of Large Deviations*,
  Wiley, New York, 1997.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open PaperLib.MeasureTheory.Filtration
open scoped NNReal ENNReal

namespace PaperLib

/-! ### 1. Parametric Measurability and Fubini Swap for the Heat Semigroup -/

private lemma measurable_update {α : Type*} {mα : MeasurableSpace α} {m n : ℕ}
    {f : α → Fin n → Fin m → ℝ} {g : α → Fin m → ℝ} (hf : Measurable f) (hg : Measurable g)
    (i : Fin n) : Measurable (fun a ↦ Function.update (f a) i (g a)) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hg
  · simp only [Function.update_of_ne hji]; exact (measurable_pi_apply j).comp hf

/-- Jointly measurable kernels yield measurable parameterized heat semigroups. -/
theorem measurable_heatSemigroup_param {α : Type*} {mα : MeasurableSpace α}
    (m : ℕ) {F : α → (Fin m → ℝ) → ℝ} (hF : Measurable (Function.uncurry F))
    {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    Measurable (fun a ↦ heatSemigroup m (F a) s x) := by
  simp_rw [heatSemigroup_def]
  have hsm : StronglyMeasurable (fun p : α × (Fin m → ℝ) ↦
      F p.1 p.2 * heatKernel m s (p.2 - x)) :=
    (hF.mul ((measurable_heatKernel hs).comp
      (measurable_snd.sub measurable_const))).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := (volume : Measure (Fin m → ℝ)))).measurable

/-- Jointly measurable kernels yield measurable parameterized weighted heat integrals. -/
theorem measurable_heatWeighted_param {α : Type*} {mα : MeasurableSpace α}
    (m : ℕ) {F : α → (Fin m → ℝ) → ℝ} (hF : Measurable (Function.uncurry F))
    {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) (W : ℝ → (Fin m → ℝ) → ℝ)
    (hW : Measurable (W s)) :
    Measurable (fun a ↦ heatWeighted m (F a) W s x) := by
  simp_rw [heatWeighted_def]
  have hsm : StronglyMeasurable (fun p : α × (Fin m → ℝ) ↦
      F p.1 p.2 * W s (p.2 - x) * heatKernel m s (p.2 - x)) :=
    ((hF.mul (hW.comp (measurable_snd.sub measurable_const))).mul
      ((measurable_heatKernel hs).comp
        (measurable_snd.sub measurable_const))).stronglyMeasurable
  exact (hsm.integral_prod_right' (ν := (volume : Measure (Fin m → ℝ)))).measurable

/-- Jointly measurable kernels yield measurable parameterized Cole–Hopf potentials and
gradients. -/
theorem measurable_coleHopf_param {α : Type*} {mα : MeasurableSpace α}
    (m : ℕ) {F : α → (Fin m → ℝ) → ℝ} (hF : Measurable (Function.uncurry F))
    {s : ℝ} (hs : 0 < s) (x : Fin m → ℝ) :
    Measurable (fun a ↦ coleHopfPotential m (F a) s x) ∧
    ∀ k : Fin m, Measurable (fun a ↦ coleHopfGrad m (F a) s x k) := by
  have hP : Measurable (fun a ↦ heatSemigroup m (F a) s x) :=
    measurable_heatSemigroup_param m hF hs x
  constructor
  · simp_rw [coleHopfPotential_def]
    exact (Real.measurable_log.comp hP).neg
  · intro k
    let W : ℝ → (Fin m → ℝ) → ℝ := fun r z ↦ z k / r
    have hW : Measurable (W s) := (measurable_pi_apply k).div measurable_const
    have hG : Measurable (fun a ↦ heatWeighted m (F a) W s x) :=
      measurable_heatWeighted_param m hF hs x W hW
    simp_rw [coleHopfGrad_def]
    exact hG.neg.div hP

/-- Fubini swap for two heat semigroups applied to different arguments of a bounded measurable
function. -/
theorem heatSemigroup_swap {m : ℕ} {F : (Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) {B : ℝ}
    (hF_bdd : ∀ u v, |F u v| ≤ B) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (x₁ x₂ : Fin m → ℝ) :
    heatSemigroup m (fun u ↦ heatSemigroup m (fun v ↦ F u v) s₂ x₂) s₁ x₁ =
      heatSemigroup m (fun v ↦ heatSemigroup m (fun u ↦ F u v) s₁ x₁) s₂ x₂ := by
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 ⟨s₁, hs₁.le⟩) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨s₁, hs₁.le⟩
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 ⟨s₂, hs₂.le⟩) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 ⟨s₂, hs₂.le⟩
  let μ₁ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 ⟨s₁, hs₁.le⟩
  let μ₂ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 ⟨s₂, hs₂.le⟩
  let _ : IsProbabilityMeasure μ₁ := inferInstance
  let _ : IsProbabilityMeasure μ₂ := inferInstance
  let _ : IsFiniteMeasure (μ₁.prod μ₂) := inferInstance
  have hL : heatSemigroup m (fun u ↦ heatSemigroup m (fun v ↦ F u v) s₂ x₂) s₁ x₁ =
      ∫ z₁, (∫ z₂, F (x₁ + z₁) (x₂ + z₂) ∂μ₂) ∂μ₁ := by
    rw [heatSemigroup_eq_integral_gaussianPi hs₁ x₁]
    refine integral_congr_ae (.of_forall fun z₁ ↦ ?_)
    exact heatSemigroup_eq_integral_gaussianPi hs₂ x₂
  have hR : heatSemigroup m (fun v ↦ heatSemigroup m (fun u ↦ F u v) s₁ x₁) s₂ x₂ =
      ∫ z₂, (∫ z₁, F (x₁ + z₁) (x₂ + z₂) ∂μ₁) ∂μ₂ := by
    rw [heatSemigroup_eq_integral_gaussianPi hs₂ x₂]
    refine integral_congr_ae (.of_forall fun z₂ ↦ ?_)
    exact heatSemigroup_eq_integral_gaussianPi hs₁ x₁
  rw [hL, hR]
  have hint : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ F (x₁ + p.1) (x₂ + p.2))
      (μ₁.prod μ₂) := by
    have hm : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ F (x₁ + p.1) (x₂ + p.2)) :=
      hF_meas.comp ((measurable_const.add measurable_fst).prodMk
        (measurable_const.add measurable_snd))
    exact Integrable.of_bound hm.aestronglyMeasurable B
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _ _)
  exact integral_integral_swap hint

/-! ### 2. Coordinate-Wise Heat Mollification and Backward Tail Averaging -/

/-- Apply the `m`-dimensional heat semigroup of variance `s` to coordinate `i` of a cylindrical
function `f : (Fin n → Fin m → ℝ) → ℝ`. -/
noncomputable def coordHeat (m n : ℕ) (i : Fin n) (s : ℝ)
    (f : (Fin n → Fin m → ℝ) → ℝ) (y : Fin n → Fin m → ℝ) : ℝ :=
  heatSemigroup m (fun w ↦ f (Function.update y i w)) s (y i)

/-- Apply `coordHeat` to the first `k` coordinates `0, 1, ..., k - 1`. -/
noncomputable def mollifyPrefix (m n : ℕ) (s : ℝ) :
    ℕ → ((Fin n → Fin m → ℝ) → ℝ) → (Fin n → Fin m → ℝ) → ℝ
  | 0, f => f
  | k + 1, f =>
      if hk : k < n then coordHeat m n ⟨k, hk⟩ s (mollifyPrefix m n s k f)
      else mollifyPrefix m n s k f

/-- Recursively average out the last `r` coordinates with centered Gaussian variance `u`. -/
noncomputable def tailEval (m n : ℕ) (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) :
    ℕ → (Fin n → Fin m → ℝ) → ℝ
  | 0 => φ
  | r + 1 =>
      if hr : n - (r + 1) < n then
        fun y ↦ heatSemigroup m
          (fun w ↦ tailEval m n u φ r (Function.update y ⟨n - (r + 1), hr⟩ w)) u 0
      else tailEval m n u φ r

/-- Tail expectation after step `j`: averages coordinates `j, j + 1, ..., n - 1` with centered
Gaussian variance `u`. -/
noncomputable def tailAt (m n : ℕ) (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) (j : ℕ) :
    (Fin n → Fin m → ℝ) → ℝ :=
  tailEval m n u φ (n - j)

/-- Dynamic-programming value function at step `j`: mollifies the first `j` coordinates at
variance `δ` after averaging out the tail coordinates `j, ..., n - 1` at variance `h + δ`. -/
noncomputable def cylPhi (m n : ℕ) (h δ : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) (j : ℕ) :
    (Fin n → Fin m → ℝ) → ℝ :=
  mollifyPrefix m n δ j (tailAt m n (h + δ) φ j)

/-- One-step terminal function at step `j : Fin n`, parametrized by the prefix coordinates
`y` and evaluated at the `j`-th increment `w`. -/
noncomputable def cylStepPsi (m n : ℕ) (h δ : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ)
    (j : Fin n) (y : Fin n → Fin m → ℝ) (w : Fin m → ℝ) : ℝ :=
  mollifyPrefix m n δ j.1 (fun y' ↦ tailAt m n (h + δ) φ (j.1 + 1) (Function.update y' j w)) y

lemma coordHeat_apply (m n : ℕ) (i : Fin n) (s : ℝ) (f : (Fin n → Fin m → ℝ) → ℝ)
    (y : Fin n → Fin m → ℝ) :
    coordHeat m n i s f y = heatSemigroup m (fun w ↦ f (Function.update y i w)) s (y i) := by
  rfl

@[simp]
lemma mollifyPrefix_zero (m n : ℕ) (s : ℝ) (f : (Fin n → Fin m → ℝ) → ℝ) :
    mollifyPrefix m n s 0 f = f := by
  rfl

lemma mollifyPrefix_succ (m n : ℕ) (s : ℝ) (k : ℕ) (f : (Fin n → Fin m → ℝ) → ℝ) :
    mollifyPrefix m n s (k + 1) f =
      if hk : k < n then coordHeat m n ⟨k, hk⟩ s (mollifyPrefix m n s k f)
      else mollifyPrefix m n s k f := by
  rfl

lemma cylPhi_n (m n : ℕ) (h δ : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) :
    cylPhi m n h δ φ n = mollifyPrefix m n δ n φ := by
  simp [cylPhi, tailAt, tailEval]

lemma measurable_coordHeat {m n : ℕ} (i : Fin n) {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Fin m → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (coordHeat m n i s f) := by
  have heq : coordHeat m n i s f =
      fun y ↦ heatSemigroup m (fun w ↦ f (Function.update y i (y i + w))) s 0 := by
    ext y
    dsimp only [coordHeat]
    rw [heatSemigroup_eq_integral_gaussianPi hs (y i), heatSemigroup_eq_integral_gaussianPi hs 0]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only; rw [zero_add]
  rw [heq]
  have hF : Measurable (Function.uncurry
      (fun (y : Fin n → Fin m → ℝ) (w : Fin m → ℝ) ↦ f (Function.update y i (y i + w)))) :=
    hf.comp (measurable_update measurable_fst
      (((measurable_pi_apply i).comp measurable_fst).add measurable_snd) i)
  exact measurable_heatSemigroup_param m hF hs 0

lemma coordHeat_bounds {m n : ℕ} (i : Fin n) {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Fin m → ℝ) → ℝ} (hf_m : Measurable f) {a b : ℝ}
    (hf_b : ∀ y, a ≤ f y ∧ f y ≤ b) (y : Fin n → Fin m → ℝ) :
    a ≤ coordHeat m n i s f y ∧ coordHeat m n i s f y ≤ b := by
  have hup : Measurable (fun w : Fin m → ℝ ↦ f (Function.update y i w)) :=
    hf_m.comp (measurable_update measurable_const measurable_id i)
  exact heatSemigroup_bounds hup.aestronglyMeasurable (fun w ↦ hf_b _) hs (y i)

lemma measurable_mollifyPrefix {m n : ℕ} {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Fin m → ℝ) → ℝ} (hf : Measurable f) :
    ∀ k, Measurable (mollifyPrefix m n s k f)
  | 0 => hf
  | k + 1 => by
      dsimp only [mollifyPrefix]
      split_ifs with hk
      · exact measurable_coordHeat ⟨k, hk⟩ hs (measurable_mollifyPrefix hs hf k)
      · exact measurable_mollifyPrefix hs hf k

lemma mollifyPrefix_bounds {m n : ℕ} {s : ℝ} (hs : 0 < s)
    {f : (Fin n → Fin m → ℝ) → ℝ} (hf_m : Measurable f) {a b : ℝ}
    (hf_b : ∀ y, a ≤ f y ∧ f y ≤ b) :
    ∀ k y, a ≤ mollifyPrefix m n s k f y ∧ mollifyPrefix m n s k f y ≤ b
  | 0, y => hf_b y
  | k + 1, y => by
      dsimp only [mollifyPrefix]
      split_ifs with hk
      · exact coordHeat_bounds ⟨k, hk⟩ hs (measurable_mollifyPrefix hs hf_m k)
          (mollifyPrefix_bounds hs hf_m hf_b k) y
      · exact mollifyPrefix_bounds hs hf_m hf_b k y

lemma measurable_tailEval {m n : ℕ} {u : ℝ} (hu : 0 < u)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ : Measurable φ) :
    ∀ r, Measurable (tailEval m n u φ r)
  | 0 => hφ
  | r + 1 => by
      dsimp only [tailEval]
      split_ifs with hr
      · have hF : Measurable (Function.uncurry
            (fun (y : Fin n → Fin m → ℝ) (w : Fin m → ℝ) ↦
              tailEval m n u φ r (Function.update y ⟨n - (r + 1), hr⟩ w))) :=
          (measurable_tailEval hu hφ r).comp
            (measurable_update measurable_fst measurable_snd ⟨n - (r + 1), hr⟩)
        exact measurable_heatSemigroup_param m hF hu 0
      · exact measurable_tailEval hu hφ r

lemma tailEval_bounds {m n : ℕ} {u : ℝ} (hu : 0 < u)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) {a b : ℝ}
    (hφ_b : ∀ y, a ≤ φ y ∧ φ y ≤ b) :
    ∀ r y, a ≤ tailEval m n u φ r y ∧ tailEval m n u φ r y ≤ b
  | 0, y => hφ_b y
  | r + 1, y => by
      dsimp only [tailEval]
      split_ifs with hr
      · have hup : Measurable (fun w : Fin m → ℝ ↦
            tailEval m n u φ r (Function.update y ⟨n - (r + 1), hr⟩ w)) :=
          (measurable_tailEval hu hφ_m r).comp
            (measurable_update measurable_const measurable_id ⟨n - (r + 1), hr⟩)
        exact heatSemigroup_bounds hup.aestronglyMeasurable
          (fun w ↦ tailEval_bounds hu hφ_m hφ_b r _) hu 0
      · exact tailEval_bounds hu hφ_m hφ_b r y

lemma tailAt_n (m n : ℕ) (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) :
    tailAt m n u φ n = φ := by
  simp [tailAt, tailEval]

lemma tailAt_step {m n : ℕ} (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ)
    {j : ℕ} (hj : j < n) (y : Fin n → Fin m → ℝ) :
    tailAt m n u φ j y =
      heatSemigroup m (fun w ↦ tailAt m n u φ (j + 1) (Function.update y ⟨j, hj⟩ w)) u 0 := by
  have hsub : n - j = (n - (j + 1)) + 1 := by omega
  have hidx : n - ((n - (j + 1)) + 1) = j := by omega
  dsimp only [tailAt]
  rw [hsub]
  dsimp only [tailEval]
  have hr : n - (n - (j + 1) + 1) < n := by omega
  rw [dite_eq_left hr]
  have hfin : (⟨n - (n - (j + 1) + 1), hr⟩ : Fin n) = ⟨j, hj⟩ := Fin.ext hidx
  rw [hfin]

lemma measurable_tailAt {m n : ℕ} {u : ℝ} (hu : 0 < u)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ : Measurable φ) (j : ℕ) :
    Measurable (tailAt m n u φ j) :=
  measurable_tailEval hu hφ (n - j)

lemma tailAt_bounds {m n : ℕ} {u : ℝ} (hu : 0 < u)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) {a b : ℝ}
    (hφ_b : ∀ y, a ≤ φ y ∧ φ y ≤ b) (j : ℕ) (y : Fin n → Fin m → ℝ) :
    a ≤ tailAt m n u φ j y ∧ tailAt m n u φ j y ≤ b :=
  tailEval_bounds hu hφ_m hφ_b (n - j) y

/-- `cylPhi` is Borel measurable. -/
theorem cylPhi_measurable {m n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ : Measurable φ) (j : ℕ) :
    Measurable (cylPhi m n h δ φ j) :=
  measurable_mollifyPrefix hδ (measurable_tailAt (add_pos hh hδ) hφ j) j

/-- `cylPhi` preserves uniform lower and upper bounds. -/
theorem cylPhi_bounds {m n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) {a b : ℝ}
    (hφ_b : ∀ y, a ≤ φ y ∧ φ y ≤ b) (j : ℕ) (y : Fin n → Fin m → ℝ) :
    a ≤ cylPhi m n h δ φ j y ∧ cylPhi m n h δ φ j y ≤ b :=
  mollifyPrefix_bounds hδ (measurable_tailAt (add_pos hh hδ) hφ_m j)
    (tailAt_bounds (add_pos hh hδ) hφ_m hφ_b j) j y

lemma measurable_mollifyPrefix_param {α : Type*} {mα : MeasurableSpace α}
    {m n : ℕ} {s : ℝ} (hs : 0 < s)
    {F : α → (Fin n → Fin m → ℝ) → ℝ} (hF : Measurable (Function.uncurry F)) :
    ∀ k, Measurable (Function.uncurry fun a y ↦ mollifyPrefix m n s k (F a) y)
  | 0 => hF
  | k + 1 => by
      have ih := measurable_mollifyPrefix_param hs hF k
      dsimp only [mollifyPrefix]
      split_ifs with hk
      · have heq : Function.uncurry (fun a y ↦
            coordHeat m n ⟨k, hk⟩ s (mollifyPrefix m n s k (F a)) y) =
            fun p : α × (Fin n → Fin m → ℝ) ↦
              heatSemigroup m (fun w ↦
                mollifyPrefix m n s k (F p.1) (Function.update p.2 ⟨k, hk⟩ (p.2 ⟨k, hk⟩ + w)))
                s 0 := by
          ext ⟨a, y⟩
          dsimp only [Function.uncurry, coordHeat]
          rw [heatSemigroup_eq_integral_gaussianPi hs (y ⟨k, hk⟩),
            heatSemigroup_eq_integral_gaussianPi hs 0]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          dsimp only; rw [zero_add]
        rw [heq]
        have hG : Measurable (Function.uncurry fun (p : α × (Fin n → Fin m → ℝ))
            (w : Fin m → ℝ) ↦
            mollifyPrefix m n s k (F p.1) (Function.update p.2 ⟨k, hk⟩ (p.2 ⟨k, hk⟩ + w))) := by
          have hpair : Measurable (fun q : (α × (Fin n → Fin m → ℝ)) × (Fin m → ℝ) ↦
              (q.1.1, Function.update q.1.2 ⟨k, hk⟩ (q.1.2 ⟨k, hk⟩ + q.2))) :=
            (measurable_fst.comp measurable_fst).prodMk
              (measurable_update (measurable_snd.comp measurable_fst)
                (((measurable_pi_apply ⟨k, hk⟩).comp
                  (measurable_snd.comp measurable_fst)).add measurable_snd) ⟨k, hk⟩)
          exact ih.comp hpair
        exact measurable_heatSemigroup_param m hG hs 0
      · exact ih

lemma measurable_cylStepPsi {m n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ : Measurable φ) (j : Fin n) :
    Measurable (Function.uncurry (cylStepPsi m n h δ φ j)) := by
  let F : (Fin m → ℝ) → (Fin n → Fin m → ℝ) → ℝ :=
    fun w y' ↦ tailAt m n (h + δ) φ (j.1 + 1) (Function.update y' j w)
  have hF : Measurable (Function.uncurry F) :=
    (measurable_tailAt (add_pos hh hδ) hφ (j.1 + 1)).comp
      (measurable_update measurable_snd measurable_fst j)
  exact (measurable_mollifyPrefix_param hδ hF j.1).comp measurable_swap

lemma cylStepPsi_bounds {m n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) {a b : ℝ}
    (hφ_b : ∀ y, a ≤ φ y ∧ φ y ≤ b) (j : Fin n) (y : Fin n → Fin m → ℝ) (w : Fin m → ℝ) :
    a ≤ cylStepPsi m n h δ φ j y w ∧ cylStepPsi m n h δ φ j y w ≤ b := by
  have hm : Measurable (fun y' ↦ tailAt m n (h + δ) φ (j.1 + 1) (Function.update y' j w)) :=
    (measurable_tailAt (add_pos hh hδ) hφ_m (j.1 + 1)).comp
      (measurable_update measurable_id measurable_const j)
  exact mollifyPrefix_bounds hδ hm
    (fun y' ↦ tailAt_bounds (add_pos hh hδ) hφ_m hφ_b (j.1 + 1) _) j.1 y

/-! ### 3. Prefix Dependence and Dynamic-Programming Recursion Identities -/

lemma mollifyPrefix_update_ge {m n : ℕ} (s : ℝ) (f : (Fin n → Fin m → ℝ) → ℝ)
    (j : Fin n) (w : Fin m → ℝ) :
    ∀ k, k ≤ j.1 → ∀ y,
      mollifyPrefix m n s k f (Function.update y j w) =
        mollifyPrefix m n s k (fun y' ↦ f (Function.update y' j w)) y
  | 0, _, _ => rfl
  | k + 1, hk, y => by
      have hkn : k < n := lt_of_lt_of_le (Nat.lt_of_succ_le hk) j.isLt.le
      have hne : (⟨k, hkn⟩ : Fin n) ≠ j := fun heq ↦ by
        have : k = j.1 := congrArg Fin.val heq; omega
      dsimp only [mollifyPrefix]
      rw [dite_eq_left hkn, dite_eq_left hkn]
      dsimp only [coordHeat]
      rw [Function.update_of_ne hne]
      refine congrArg (fun g ↦ heatSemigroup m g s (y ⟨k, hkn⟩)) (funext fun u ↦ ?_)
      rw [Function.update_comm hne.symm, mollifyPrefix_update_ge s f j w k (Nat.le_of_succ_le hk)]

lemma tailEval_depends_only_on_prefix {m n : ℕ} (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ) :
    ∀ r (y₁ y₂ : Fin n → Fin m → ℝ),
      (∀ i : Fin n, i.1 < n - r → y₁ i = y₂ i) →
      tailEval m n u φ r y₁ = tailEval m n u φ r y₂
  | 0, y₁, y₂, h => congrArg φ (funext fun i ↦ h i (by simp))
  | r + 1, y₁, y₂, h => by
      dsimp only [tailEval]
      split_ifs with hr
      · refine congrArg (fun g ↦ heatSemigroup m g u 0) (funext fun w ↦ ?_)
        refine tailEval_depends_only_on_prefix u φ r _ _ fun i hi ↦ ?_
        by_cases heq : i = ⟨n - (r + 1), hr⟩
        · subst heq; simp only [Function.update_self]
        · rw [Function.update_of_ne heq, Function.update_of_ne heq]
          have hne : i.1 ≠ n - (r + 1) := fun h' ↦ heq (Fin.ext h')
          exact h i (by omega)
      · exact tailEval_depends_only_on_prefix u φ r y₁ y₂ fun i hi ↦ h i (by omega)

lemma tailAt_depends_only_on_prefix {m n : ℕ} (u : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ)
    {j : ℕ} (hj : j ≤ n) {y₁ y₂ : Fin n → Fin m → ℝ}
    (h : ∀ i : Fin n, i.1 < j → y₁ i = y₂ i) :
    tailAt m n u φ j y₁ = tailAt m n u φ j y₂ :=
  tailEval_depends_only_on_prefix u φ (n - j) y₁ y₂ fun i hi ↦ h i (by omega)

lemma mollifyPrefix_depends_only_on_prefix {m n : ℕ} (s : ℝ) {f : (Fin n → Fin m → ℝ) → ℝ} :
    ∀ k, (∀ y₁ y₂, (∀ i : Fin n, i.1 < k → y₁ i = y₂ i) → f y₁ = f y₂) →
      ∀ y₁ y₂, (∀ i : Fin n, i.1 < k → y₁ i = y₂ i) →
        mollifyPrefix m n s k f y₁ = mollifyPrefix m n s k f y₂ := by
  intro k hf y₁ y₂ hy
  suffices ∀ l ≤ k, ∀ z₁ z₂, (∀ i : Fin n, i.1 < k → z₁ i = z₂ i) →
      mollifyPrefix m n s l f z₁ = mollifyPrefix m n s l f z₂ from
    this k le_rfl y₁ y₂ hy
  intro l hl
  induction l with
  | zero => intro z₁ z₂ hz; exact hf z₁ z₂ hz
  | succ l ih =>
      intro z₁ z₂ hz
      dsimp only [mollifyPrefix]
      split_ifs with hln
      · dsimp only [coordHeat]
        rw [hz ⟨l, hln⟩ (Nat.lt_of_succ_le hl)]
        refine congrArg (fun g ↦ heatSemigroup m g s (z₂ ⟨l, hln⟩)) (funext fun w ↦ ?_)
        refine ih (Nat.le_of_succ_le hl) _ _ fun i hi ↦ ?_
        by_cases hli : i = ⟨l, hln⟩
        · subst hli; simp only [Function.update_self]
        · rw [Function.update_of_ne hli, Function.update_of_ne hli]; exact hz i hi
      · exact ih (Nat.le_of_succ_le hl) z₁ z₂ hz

/-- `cylStepPsi j y` depends only on coordinates `i < j` of `y`. -/
lemma cylStepPsi_depends_only_on_prefix {m n : ℕ} (h δ : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ)
    (j : Fin n) {y₁ y₂ : Fin n → Fin m → ℝ}
    (hy : ∀ i : Fin n, i.1 < j.1 → y₁ i = y₂ i) (w : Fin m → ℝ) :
    cylStepPsi m n h δ φ j y₁ w = cylStepPsi m n h δ φ j y₂ w := by
  dsimp only [cylStepPsi]
  refine mollifyPrefix_depends_only_on_prefix δ j.1 ?_ y₁ y₂ hy
  intro z₁ z₂ hz
  refine tailAt_depends_only_on_prefix (h + δ) φ j.isLt fun i hi ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Function.update_self]
  · rw [Function.update_of_ne hij, Function.update_of_ne hij]
    have hne : i.1 ≠ j.1 := fun h' ↦ hij (Fin.ext h')
    exact hz i (by omega)

/-- **Identity 1**: Applying `P_δ` to `cylStepPsi j y` at `y j` recovers `cylPhi (j + 1) y`. -/
theorem heatSemigroup_cylStepPsi_delta {m n : ℕ} (h δ : ℝ) (φ : (Fin n → Fin m → ℝ) → ℝ)
    (j : Fin n) (y : Fin n → Fin m → ℝ) :
    heatSemigroup m (cylStepPsi m n h δ φ j y) δ (y j) = cylPhi m n h δ φ (j.1 + 1) y := by
  dsimp only [cylPhi, mollifyPrefix]
  rw [dite_eq_left j.isLt]
  dsimp only [coordHeat, cylStepPsi]
  refine congrArg (fun g ↦ heatSemigroup m g δ (y j)) (funext fun w ↦ ?_)
  exact (mollifyPrefix_update_ge δ (tailAt m n (h + δ) φ (j.1 + 1)) j w j.1 le_rfl y).symm

private lemma heatSemigroup_mollifyPrefix_swap {m n : ℕ} {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    {F : (Fin n → Fin m → ℝ) → (Fin m → ℝ) → ℝ}
    (hF_m : Measurable (Function.uncurry F)) {B : ℝ} (hF_b : ∀ y w, |F y w| ≤ B) :
    ∀ k (y : Fin n → Fin m → ℝ),
      heatSemigroup m (fun w ↦ mollifyPrefix m n s k (fun y' ↦ F y' w) y) u 0 =
        mollifyPrefix m n s k (fun y' ↦ heatSemigroup m (fun w ↦ F y' w) u 0) y
  | 0, _ => rfl
  | k + 1, y => by
      dsimp only [mollifyPrefix]
      split_ifs with hk
      · dsimp only [coordHeat]
        let G : (Fin m → ℝ) → (Fin m → ℝ) → ℝ :=
          fun v w ↦ mollifyPrefix m n s k (fun y' ↦ F y' w) (Function.update y ⟨k, hk⟩ v)
        have hG_m : Measurable (Function.uncurry G) := by
          have hF_sw : Measurable (Function.uncurry fun w y' ↦ F y' w) :=
            hF_m.comp measurable_swap
          have hm := measurable_mollifyPrefix_param hs hF_sw k
          have hpair : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
              (p.2, Function.update y ⟨k, hk⟩ p.1)) :=
            measurable_snd.prodMk (measurable_update measurable_const measurable_fst ⟨k, hk⟩)
          exact hm.comp hpair
        have hG_b (v w : Fin m → ℝ) : |G v w| ≤ B := by
          have hFw : Measurable (fun y' ↦ F y' w) :=
            hF_m.comp (measurable_id.prodMk measurable_const)
          exact abs_le.mpr (mollifyPrefix_bounds hs hFw
            (fun y' ↦ abs_le.mp (hF_b y' w)) k (Function.update y ⟨k, hk⟩ v))
        rw [← heatSemigroup_swap hG_m hG_b hs hu (y ⟨k, hk⟩) 0]
        refine congrArg (fun g ↦ heatSemigroup m g s (y ⟨k, hk⟩)) (funext fun v ↦ ?_)
        exact heatSemigroup_mollifyPrefix_swap hs hu hF_m hF_b k (Function.update y ⟨k, hk⟩ v)
      · exact heatSemigroup_mollifyPrefix_swap hs hu hF_m hF_b k y

/-- **Identity 2**: Applying `P_{h + δ}` to `cylStepPsi j y` at `0` recovers `cylPhi j y`. -/
theorem heatSemigroup_cylStepPsi_step {m n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ) {B : ℝ}
    (hφ_b : ∀ y, |φ y| ≤ B) (j : Fin n) (y : Fin n → Fin m → ℝ) :
    heatSemigroup m (cylStepPsi m n h δ φ j y) (h + δ) 0 = cylPhi m n h δ φ j.1 y := by
  let F : (Fin n → Fin m → ℝ) → (Fin m → ℝ) → ℝ :=
    fun y' w ↦ tailAt m n (h + δ) φ (j.1 + 1) (Function.update y' j w)
  have hF_m : Measurable (Function.uncurry F) :=
    (measurable_tailAt (add_pos hh hδ) hφ_m (j.1 + 1)).comp
      (measurable_update measurable_fst measurable_snd j)
  have hF_b (y' : Fin n → Fin m → ℝ) (w : Fin m → ℝ) : |F y' w| ≤ B :=
    abs_le.mpr (tailAt_bounds (add_pos hh hδ) hφ_m (fun z ↦ abs_le.mp (hφ_b z)) (j.1 + 1) _)
  change heatSemigroup m (fun w ↦ mollifyPrefix m n δ j.1 (fun y' ↦ F y' w) y) (h + δ) 0 =
    mollifyPrefix m n δ j.1 (tailAt m n (h + δ) φ j.1) y
  rw [heatSemigroup_mollifyPrefix_swap hδ (add_pos hh hδ) hF_m hF_b j.1 y]
  have heq : (fun y' ↦ heatSemigroup m (fun w ↦ F y' w) (h + δ) 0) =
      tailAt m n (h + δ) φ j.1 := funext fun y' ↦ (tailAt_step (h + δ) φ j.isLt y').symm
  rw [heq]

/-! ### 4. Uniform Grid, Path Increments, and Partition Function Identity -/

/-- Uniform partition point `t_j = j • (T / n)` on `[0, T]`. -/
noncomputable def uniformGridPt (T : ℝ≥0) (n : ℕ) (j : ℕ) : ℝ≥0 :=
  j • (T / (n : ℝ≥0))

lemma uniformGridPt_coe (T : ℝ≥0) (n : ℕ) (j : ℕ) :
    (uniformGridPt T n j : ℝ) = (j : ℝ) * ((T : ℝ) / (n : ℝ)) := by
  simp [uniformGridPt]

lemma uniformGridPt_zero (T : ℝ≥0) (n : ℕ) : uniformGridPt T n 0 = 0 := by
  simp [uniformGridPt]

lemma uniformGridPt_n (T : ℝ≥0) {n : ℕ} (hn : 0 < n) : uniformGridPt T n n = T := by
  apply NNReal.eq
  rw [uniformGridPt_coe]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn']

lemma uniformGridPt_le {T : ℝ≥0} {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    uniformGridPt T n j ≤ T := by
  have : ((uniformGridPt T n j : ℝ)) ≤ (T : ℝ) := by
    rw [uniformGridPt_coe]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    calc (j : ℝ) * ((T : ℝ) / (n : ℝ))
        ≤ (n : ℝ) * ((T : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hjn (div_nonneg T.coe_nonneg hn'.le)
      _ = (T : ℝ) := by field_simp [hn'.ne']
  exact_mod_cast this

lemma uniformGridPt_lt_succ {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    uniformGridPt T n j < uniformGridPt T n (j + 1) := by
  have : (uniformGridPt T n j : ℝ) < (uniformGridPt T n (j + 1) : ℝ) := by
    rw [uniformGridPt_coe, uniformGridPt_coe]
    have hstep : (0 : ℝ) < (T : ℝ) / (n : ℝ) :=
      div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
    push_cast; linarith
  exact_mod_cast this

lemma uniformGridPt_sub_coe (T : ℝ≥0) (n : ℕ) (j : ℕ) :
    (uniformGridPt T n (j + 1) : ℝ) - (uniformGridPt T n j : ℝ) = (T : ℝ) / (n : ℝ) := by
  rw [uniformGridPt_coe, uniformGridPt_coe]; push_cast; ring

/-- Vector of `n` increments of a continuous path `w ∈ C([0, T], ℝ^m)` on the uniform grid. -/
noncomputable def pathIncrements {m : ℕ} (T : ℝ≥0) (n : ℕ) (hn : 0 < n)
    (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) (j : Fin n) (k : Fin m) : ℝ :=
  (w ⟨uniformGridPt T n (j.1 + 1), bot_le, uniformGridPt_le hn j.isLt⟩).ofLp k -
    (w ⟨uniformGridPt T n j.1, bot_le, uniformGridPt_le hn j.isLt.le⟩).ofLp k

lemma pathIncrements_apply {m : ℕ} (T : ℝ≥0) (n : ℕ) (hn : 0 < n)
    (w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m))) (j : Fin n) (k : Fin m) :
    pathIncrements T n hn w j k =
      (w ⟨uniformGridPt T n (j.1 + 1), bot_le, uniformGridPt_le hn j.isLt⟩).ofLp k -
        (w ⟨uniformGridPt T n j.1, bot_le, uniformGridPt_le hn j.isLt.le⟩).ofLp k := by
  rfl

lemma continuous_pathIncrements {m : ℕ} (T : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    Continuous (pathIncrements (m := m) T n hn) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  have hev (t : Set.Icc (0 : ℝ≥0) T) :
      Continuous (fun w : C(Set.Icc (0 : ℝ≥0) T, EuclideanSpace ℝ (Fin m)) ↦ (w t).ofLp k) :=
    (EuclideanSpace.proj k).continuous.comp (continuous_eval_const t)
  exact (hev _).sub (hev _)

/-- Conditional expectation of a bounded measurable function of an `ℱ s`-measurable random
variable and an independent Brownian increment over `[s, t]` equals the heat semigroup at
variance `t - s`. -/
lemma integral_comp_indep_incr_eq_heatSemigroup {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {mα : MeasurableSpace α} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m : ℕ} {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {s t : ℝ≥0} (hst : s < t) {X : Ω → α} (hX : Measurable[ℱ s] X)
    {F : α × (Fin m → ℝ) → ℝ} (hF_m : Measurable F) {C : ℝ}
    (hF_b : ∀ p, |F p| ≤ C) :
    ∫ ω, F (X ω, fun k ↦ B k t ω - B k s ω) ∂P =
      ∫ ω, heatSemigroup m (fun w ↦ F (X ω, w)) ((t : ℝ) - (s : ℝ)) 0 ∂P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Δ : Ω → (Fin m → ℝ) := fun ω k ↦ B k t ω - B k s ω
  have hst_le : s ≤ t := hst.le
  have hΔ_meas : Measurable Δ :=
    Measurable.of_eval fun k ↦
      (((hB.coord_isFilteredPreBrownianReal k).adapted t).mono (ℱ.le t) le_rfl).sub
        (((hB.coord_isFilteredPreBrownianReal k).adapted s).mono (ℱ.le s) le_rfl)
  have hX_m : Measurable X := hX.mono (ℱ.le s) le_rfl
  have hind : IndepFun X Δ P := by
    have hσ : Indep (MeasurableSpace.comap Δ inferInstance) (ℱ s) P := (hB.2.2.2 hst_le).2
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hσ.symm hX.comap_le
  have hmap_Δ : P.map Δ = Measure.pi (fun _ : Fin m ↦ gaussianReal 0 (t - s)) := by
    have hi : iIndepFun (fun k ω ↦ B k t ω - B k s ω) P := (hB.2.2.2 hst_le).1
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      ((((hB.coord_isFilteredPreBrownianReal k).adapted t).mono (ℱ.le t) le_rfl).sub
        (((hB.coord_isFilteredPreBrownianReal k).adapted s).mono (ℱ.le s) le_rfl)).aemeasurable).mp
      hi
    have hΔ_eq : Δ = fun ω k ↦ (B k t - B k s) ω := rfl
    rw [hΔ_eq, hpi]
    congr 1
    funext k
    have hlaw : HasLaw (B k t - B k s) (gaussianReal 0 (t - s)) P := by
      have h : HasLaw (B k t - B k s) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
        (hB.2.1 k).hasLaw_sub t s
      have hnd : nndist (t : ℝ) (s : ℝ) = t - s := by
        apply NNReal.eq
        rw [coe_nndist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst_le)),
          NNReal.coe_sub hst_le]
      rwa [hnd] at h
    exact hlaw.map_eq
  have hmap_pair : P.map (fun ω ↦ (X ω, Δ ω)) =
      (P.map X).prod (Measure.pi fun _ : Fin m ↦ gaussianReal 0 (t - s)) := by
    rw [← hmap_Δ]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_m.aemeasurable hΔ_meas.aemeasurable).mp hind
  let _ : ∀ _ : Fin m, IsProbabilityMeasure (gaussianReal 0 (t - s)) :=
    fun _ ↦ instIsProbabilityMeasureGaussianReal 0 (t - s)
  let μX : Measure α := P.map X
  let μΔ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 (t - s)
  let _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX_m.aemeasurable).mpr hB.isProbabilityMeasure
  let _ : IsProbabilityMeasure μΔ := inferInstance
  let _ : IsFiniteMeasure (μX.prod μΔ) := inferInstance
  have h1 : ∫ ω, F (X ω, Δ ω) ∂P = ∫ p, F p ∂(P.map (fun ω ↦ (X ω, Δ ω))) :=
    (integral_map (hX_m.prodMk hΔ_meas).aemeasurable hF_m.aestronglyMeasurable).symm
  rw [h1, hmap_pair]
  have hF_int : Integrable F (μX.prod μΔ) :=
    Integrable.of_bound hF_m.aestronglyMeasurable C
      (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hF_b p)
  rw [integral_prod F hF_int]
  have hts : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hst)
  have hts_nn : (⟨(t : ℝ) - (s : ℝ), hts.le⟩ : ℝ≥0) = t - s := by
    apply NNReal.eq; exact (NNReal.coe_sub hst_le).symm
  have hinner (a : α) : ∫ w, F (a, w) ∂μΔ =
      heatSemigroup m (fun w ↦ F (a, w)) ((t : ℝ) - (s : ℝ)) 0 := by
    rw [heatSemigroup_eq_integral_gaussianPi hts 0]
    simp only [zero_add, hts_nn, μΔ]
  have hG_m : Measurable (fun a ↦ heatSemigroup m (fun w ↦ F (a, w)) ((t : ℝ) - (s : ℝ)) 0) :=
    measurable_heatSemigroup_param m (show Measurable (Function.uncurry fun a w ↦ F (a, w)) from
      hF_m) hts 0
  calc ∫ a, (∫ w, F (a, w) ∂μΔ) ∂μX
      = ∫ a, heatSemigroup m (fun w ↦ F (a, w)) ((t : ℝ) - (s : ℝ)) 0 ∂(P.map X) :=
        integral_congr_ae (.of_forall fun a ↦ hinner a)
    _ = ∫ ω, heatSemigroup m (fun w ↦ F (X ω, w)) ((t : ℝ) - (s : ℝ)) 0 ∂P :=
        integral_map hX_m.aemeasurable hG_m.aestronglyMeasurable

/-- **Identity 3 (Partition Function)**: For Brownian increments `ΔB` on the uniform grid of
`[0, T]` with step `h = T / n`, `E[cylPhi n (ΔB)] = cylPhi 0 0`. -/
theorem integral_cylPhi_eq_cylPhi_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {m n : ℕ} (hn : 0 < n) {T : ℝ≥0} (hT : 0 < T)
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {δ : ℝ} (hδ : 0 < δ) {φ : (Fin n → Fin m → ℝ) → ℝ} (hφ_m : Measurable φ)
    {B₀ : ℝ} (hφ_b : ∀ y, |φ y| ≤ B₀) :
    ∫ ω, cylPhi m n ((T : ℝ) / (n : ℝ)) δ φ n
        (fun j k ↦ B k (uniformGridPt T n (j.1 + 1)) ω -
          B k (uniformGridPt T n j.1) ω) ∂P =
      cylPhi m n ((T : ℝ) / (n : ℝ)) δ φ 0 0 := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let h : ℝ := (T : ℝ) / (n : ℝ)
  have hh : 0 < h := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
  let ΔB (ω : Ω) (j : Fin n) (k : Fin m) : ℝ :=
    B k (uniformGridPt T n (j.1 + 1)) ω - B k (uniformGridPt T n j.1) ω
  let pref (k : ℕ) (ω : Ω) (j : Fin n) (i : Fin m) : ℝ :=
    if j.1 < k then ΔB ω j i else 0
  have hpref_meas (k : ℕ) : Measurable[ℱ (uniformGridPt T n k)] (pref k) := by
    let _ : MeasurableSpace Ω := ℱ (uniformGridPt T n k)
    refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
    dsimp only [pref, ΔB]
    split_ifs with hjk
    · have h1 : uniformGridPt T n (j.1 + 1) ≤ uniformGridPt T n k :=
        smul_le_smul_of_nonneg_right hjk (bot_le : (0 : ℝ≥0) ≤ _)
      have h2 : uniformGridPt T n j.1 ≤ uniformGridPt T n k :=
        (uniformGridPt_lt_succ hT hn j.1).le.trans h1
      exact (((hB.coord_isFilteredPreBrownianReal i).adapted _).mono (ℱ.mono h1) le_rfl).sub
        (((hB.coord_isFilteredPreBrownianReal i).adapted _).mono (ℱ.mono h2) le_rfl)
    · exact measurable_const
  have hstep : ∀ k (hk : k < n),
      ∫ ω, cylPhi m n h δ φ (k + 1) (pref (k + 1) ω) ∂P =
        ∫ ω, cylPhi m n h δ φ k (pref k ω) ∂P := by
    intro k hk
    let j : Fin n := ⟨k, hk⟩
    have hupd (ω : Ω) :
        pref (k + 1) ω = Function.update (pref k ω) j (ΔB ω j) := by
      ext i l
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, pref, j, Nat.lt_succ_self, ite_true]
      · rw [Function.update_of_ne hij]
        have hne : i.1 ≠ k := fun h' ↦ hij (Fin.ext h')
        have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
        simp only [pref, hiff]
    let F : (Fin n → Fin m → ℝ) × (Fin m → ℝ) → ℝ :=
      fun p ↦ cylPhi m n h δ φ (k + 1) (Function.update p.1 j p.2)
    have hF_m : Measurable F :=
      (cylPhi_measurable hh hδ hφ_m (k + 1)).comp
        (measurable_update measurable_fst measurable_snd j)
    have hF_b (p : (Fin n → Fin m → ℝ) × (Fin m → ℝ)) : |F p| ≤ B₀ :=
      abs_le.mpr (cylPhi_bounds hh hδ hφ_m (fun y ↦ abs_le.mp (hφ_b y)) (k + 1) _)
    have h1 : ∫ ω, cylPhi m n h δ φ (k + 1) (pref (k + 1) ω) ∂P =
        ∫ ω, F (pref k ω, ΔB ω j) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only [F]; rw [hupd ω])
    rw [h1, integral_comp_indep_incr_eq_heatSemigroup hB (uniformGridPt_lt_succ hT hn k)
      (hpref_meas k) hF_m hF_b, uniformGridPt_sub_coe]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hpsi_eq (w : Fin m → ℝ) :
        F (pref k ω, w) = heatSemigroup m (cylStepPsi m n h δ φ j (pref k ω)) δ w := by
      dsimp only [F]
      have h1' := heatSemigroup_cylStepPsi_delta h δ φ j (Function.update (pref k ω) j w)
      rw [Function.update_self] at h1'
      rw [← h1']
      refine congrArg (fun g ↦ heatSemigroup m g δ w) (funext fun u ↦ ?_)
      exact (cylStepPsi_depends_only_on_prefix h δ φ j (fun i hi ↦ by
        have hne : i ≠ j := fun heq ↦ (Nat.ne_of_lt hi) (congrArg Fin.val heq)
        exact (Function.update_of_ne hne w (pref k ω)).symm) u).symm
    have hpsi_m : Measurable (cylStepPsi m n h δ φ j (pref k ω)) :=
      (measurable_cylStepPsi hh hδ hφ_m j).comp (measurable_const.prodMk measurable_id)
    have hpsi_b (w : Fin m → ℝ) : |cylStepPsi m n h δ φ j (pref k ω) w| ≤ B₀ :=
      abs_le.mpr (cylStepPsi_bounds hh hδ hφ_m (fun y ↦ abs_le.mp (hφ_b y)) j (pref k ω) w)
    have hfun : (fun w ↦ F (pref k ω, w)) =
        heatSemigroup m (cylStepPsi m n h δ φ j (pref k ω)) δ := funext hpsi_eq
    rw [hfun, heatSemigroup_comp hpsi_m hpsi_b hδ hh 0, add_comm δ h,
      heatSemigroup_cylStepPsi_step hh hδ hφ_m hφ_b j (pref k ω)]
  have hind : ∀ k ≤ n,
      ∫ ω, cylPhi m n h δ φ k (pref k ω) ∂P =
        ∫ ω, cylPhi m n h δ φ 0 (pref 0 ω) ∂P := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k hk, ih (Nat.le_of_succ_le hk)]
  have hpref_n : pref n = ΔB := by ext ω j i; simp [pref, j.isLt]
  have hpref_0 : pref 0 = fun _ ↦ 0 := by ext ω j i; simp [pref]
  have hfinal := hind n le_rfl
  rw [hpref_n, hpref_0, integral_const] at hfinal
  simpa only [probReal_univ, one_smul] using hfinal

/-! ### 5. Predictable Gluing Lemma -/

/-- A process continuous on `[a, b]` and adapted on `[a, b]` yields a strongly predictable
process when restricted to `(a, b]`. -/
theorem isStronglyPredictable_Ioc_of_continuousOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {a b : ℝ≥0} (hab : a < b) {v : ℝ≥0 → Ω → ℝ}
    (hv_cont : ∀ ω, ContinuousOn (fun s ↦ v s ω) (Set.Icc a b))
    (hv_meas : ∀ s ∈ Set.Icc a b, Measurable[ℱ s] (fun ω ↦ v s ω)) :
    IsStronglyPredictable ℱ (fun s ω ↦ if a < s ∧ s ≤ b then v s ω else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hstep_meas (c d : ℝ≥0) (hc : c ∈ Set.Icc a b) :
      Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        if c < p.1 ∧ p.1 ≤ d then v c p.2 else 0) := by
    have hset : MeasurableSet[ℱ.predictable] (Set.Ioc c d ×ˢ (Set.univ : Set Ω)) := by
      have heq : (Set.Ioc c d ×ˢ (Set.univ : Set Ω)) =
          (Set.Ioi c ×ˢ (Set.univ : Set Ω)) \ (Set.Ioi d ×ˢ (Set.univ : Set Ω)) := by
        ext ⟨s, ω⟩; simp [Set.Ioc, Set.Ioi, not_lt]
      rw [heq]
      exact (measurableSet_predictable_Ioi_prod (i := c) MeasurableSet.univ).diff
        (measurableSet_predictable_Ioi_prod (i := d) MeasurableSet.univ)
    have hm_snd : Measurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ if c < p.1 then v c p.2 else 0) := by
      classical
      intro U hU
      by_cases h0 : (0 : ℝ) ∈ U
      · have hpre : (fun p : ℝ≥0 × Ω ↦ if c < p.1 then v c p.2 else 0) ⁻¹' U =
            (Set.Ioi c ×ˢ (v c ⁻¹' U)) ∪ (Set.Ioi c ×ˢ (Set.univ : Set Ω))ᶜ := by
          ext ⟨s, ω⟩
          by_cases hs : c < s <;> simp [hs, h0]
        rw [hpre]
        exact (measurableSet_predictable_Ioi_prod (i := c) (hv_meas c hc hU)).union
          (measurableSet_predictable_Ioi_prod (i := c) MeasurableSet.univ).compl
      · have hpre : (fun p : ℝ≥0 × Ω ↦ if c < p.1 then v c p.2 else 0) ⁻¹' U =
            Set.Ioi c ×ˢ (v c ⁻¹' U) := by
          ext ⟨s, ω⟩
          by_cases hs : c < s <;> simp [hs, h0]
        rw [hpre]
        exact measurableSet_predictable_Ioi_prod (i := c) (hv_meas c hc hU)
    have heq2 : (fun p : ℝ≥0 × Ω ↦ if c < p.1 ∧ p.1 ≤ d then v c p.2 else 0) =
        (Set.Ioc c d ×ˢ (Set.univ : Set Ω)).indicator
          (fun p ↦ if c < p.1 then v c p.2 else 0) := by
      ext ⟨s, ω⟩
      by_cases hs : c < s ∧ s ≤ d <;> simp [Set.indicator, Set.Ioc, hs]
    rw [heq2]
    exact hm_snd.indicator hset
  let pt (M : ℕ) (j : ℕ) : ℝ≥0 := a + j • ((b - a) / ((M + 1 : ℕ) : ℝ≥0))
  have hpt_coe (M j : ℕ) :
      (pt M j : ℝ) = (a : ℝ) + (j : ℝ) * (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) := by
    simp [pt, NNReal.coe_sub hab.le]
  have hpt_mem (M : ℕ) {j : ℕ} (hj : j ≤ M + 1) : pt M j ∈ Set.Icc a b := by
    refine ⟨le_self_add, ?_⟩
    have : (pt M j : ℝ) ≤ (b : ℝ) := by
      rw [hpt_coe]
      have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hjr : (j : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hj
      have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab.le)
      calc (a : ℝ) + (j : ℝ) * (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ))
          ≤ (a : ℝ) + ((M + 1 : ℕ) : ℝ) * (((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ)) := by gcongr
        _ = (b : ℝ) := by field_simp [hM.ne']; ring
    exact_mod_cast this
  have hpt0 (M : ℕ) : pt M 0 = a := by simp [pt]
  have hptN (M : ℕ) : pt M (M + 1) = b := by
    apply NNReal.eq; rw [hpt_coe]
    have hM : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hM]; ring
  let approx (M : ℕ) (p : ℝ≥0 × Ω) : ℝ :=
    ∑ j : Fin (M + 1), if pt M j.1 < p.1 ∧ p.1 ≤ pt M (j.1 + 1) then v (pt M j.1) p.2 else 0
  have happrox_m (M : ℕ) : Measurable[ℱ.predictable] (approx M) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      hstep_meas (pt M j.1) (pt M (j.1 + 1)) (hpt_mem M j.isLt.le)
  have htend (p : ℝ≥0 × Ω) :
      Tendsto (fun M ↦ approx M p) atTop
        (𝓝 (if a < p.1 ∧ p.1 ≤ b then v p.1 p.2 else 0)) := by
    by_cases hp : a < p.1 ∧ p.1 ≤ b
    · rw [ite_eq_left hp]
      have hunique (M : ℕ) : ∃ j : Fin (M + 1),
          pt M j.1 < p.1 ∧ p.1 ≤ pt M (j.1 + 1) ∧ approx M p = v (pt M j.1) p.2 := by
        have hex : ∃ j : Fin (M + 1), pt M j.1 < p.1 ∧ p.1 ≤ pt M (j.1 + 1) := by
          by_contra hno
          push Not at hno
          have hdown : ∀ r ≤ M + 1, p.1 ≤ pt M (M + 1 - r) := by
            intro r hr
            induction r with
            | zero => simpa only [Nat.sub_zero, hptN M] using hp.2
            | succ r ih =>
                have hr' : M + 1 - (r + 1) < M + 1 := by omega
                have hle := ih (Nat.le_of_succ_le hr)
                have hsucc : M + 1 - (r + 1) + 1 = M + 1 - r := by omega
                by_contra hgt
                have hgt2 := hno ⟨M + 1 - (r + 1), hr'⟩ (not_le.mp hgt)
                rw [hsucc] at hgt2
                exact not_lt.mpr hle hgt2
          have h0 := hdown (M + 1) le_rfl
          rw [Nat.sub_self, hpt0 M] at h0
          exact not_lt.mpr h0 hp.1
        obtain ⟨j, hj1, hj2⟩ := hex
        refine ⟨j, hj1, hj2, ?_⟩
        dsimp only [approx]
        rw [Finset.sum_eq_single j]
        · simp [hj1, hj2]
        · intro i _ hij
          have hdisj : ¬ (pt M i.1 < p.1 ∧ p.1 ≤ pt M (i.1 + 1)) := by
            intro ⟨hi1, hi2⟩
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have : pt M (i.1 + 1) ≤ pt M j.1 :=
                add_le_add_right (smul_le_smul_of_nonneg_right hlt (bot_le : (0 : ℝ≥0) ≤ _)) a
              exact not_lt.mpr (hi2.trans this) hj1
            · have : pt M (j.1 + 1) ≤ pt M i.1 :=
                add_le_add_right (smul_le_smul_of_nonneg_right hgt (bot_le : (0 : ℝ≥0) ≤ _)) a
              exact not_lt.mpr (hj2.trans this) hi1
          simp [hdisj]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      choose jM hjM1 hjM2 hjM_eq using hunique
      have hpt_tend : Tendsto (fun M ↦ pt M (jM M).1) atTop (𝓝 p.1) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / ε)
        refine ⟨M₀, fun M hM ↦ ?_⟩
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr
          (by exact_mod_cast (hjM1 M).le)), neg_sub]
        have hstep : (p.1 : ℝ) - (pt M (jM M).1 : ℝ) ≤
            ((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
          have hle : (p.1 : ℝ) ≤ (pt M ((jM M).1 + 1) : ℝ) := by exact_mod_cast hjM2 M
          have hsub : (pt M ((jM M).1 + 1) : ℝ) - (pt M (jM M).1 : ℝ) =
              ((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
            rw [hpt_coe, hpt_coe]; push_cast; ring
          linarith
        have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hM_gt : ((b : ℝ) - (a : ℝ)) / ε < ((M + 1 : ℕ) : ℝ) := by
          have h1 : (M₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
          push_cast; linarith
        have hdiv : ((b : ℝ) - (a : ℝ)) / ((M + 1 : ℕ) : ℝ) < ε := by
          rw [div_lt_iff₀ hM_pos]; linarith [(div_lt_iff₀ hε).mp hM_gt]
        exact hstep.trans_lt hdiv
      have hc : ContinuousWithinAt (fun s ↦ v s p.2) (Set.Icc a b) p.1 :=
        hv_cont p.2 p.1 ⟨hp.1.le, hp.2⟩
      exact (hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_tend
        (.of_forall fun M ↦ hpt_mem M (jM M).isLt.le))).congr fun M ↦ (hjM_eq M).symm
    · rw [ite_eq_right hp]
      have hzero (M : ℕ) : approx M p = 0 := by
        dsimp only [approx]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hno : ¬ (pt M j.1 < p.1 ∧ p.1 ≤ pt M (j.1 + 1)) := fun ⟨h1, h2⟩ ↦
          hp ⟨(hpt_mem M j.isLt.le).1.trans_lt h1, h2.trans (hpt_mem M j.isLt).2⟩
        simp [hno]
      simpa only [hzero] using tendsto_const_nhds
  exact (measurable_of_tendsto_metrizable happrox_m (tendsto_pi_nhds.mpr htend)).stronglyMeasurable

/-! ### 6. Main Theorem: Optimal Control for Mollified Cylindrical Functionals -/

private lemma norm_toLp_sq_eq_sum_sq {m : ℕ} (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ k : Fin m, (x k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma integrable_energy_Ioc_of_pred_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {a b : ℝ≥0} (hab : a ≤ b) {K : ℝ} (_hK : 0 ≤ K)
    {u : ℝ≥0 → Ω → (Fin m → ℝ)}
    (hu_pred : ∀ i : Fin m, IsStronglyPredictable ℱ (fun s ω ↦ u s ω i))
    (hu_bdd : ∀ s ω i, |u s ω i| ≤ K) :
    Integrable (fun ω ↦ ∫ r in Set.Ioc a b, (∑ i : Fin m, (u r ω i) ^ 2) ∂nnvolume) P := by
  have hm_prod : Measurable (fun p : Ω × ℝ≥0 ↦ ∑ i : Fin m, (u p.2 p.1 i) ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hp : Measurable[@Prod.instMeasurableSpace ℝ≥0 Ω _ mΩ]
        (Function.uncurry fun s ω ↦ u s ω i) :=
      (hu_pred i).measurable.mono (ℱ.predictable_le_prod) le_rfl
    exact (hp.comp measurable_swap).pow_const 2
  have hm : Measurable (fun ω ↦ ∫ r in Set.Ioc a b, (∑ i : Fin m, (u r ω i) ^ 2) ∂nnvolume) :=
    hm_prod.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound hm.aestronglyMeasurable
    (((b : ℝ) - (a : ℝ)) * ((m : ℝ) * K ^ 2)) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hbd_r (r : ℝ≥0) : ∑ i : Fin m, (u r ω i) ^ 2 ≤ (m : ℝ) * K ^ 2 := by
    calc ∑ i : Fin m, (u r ω i) ^ 2
        ≤ ∑ _i : Fin m, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu_bdd r ω i) 2
      _ = (m : ℝ) * K ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∫ r in Set.Ioc a b, (∑ i : Fin m, (u r ω i) ^ 2) ∂nnvolume
      ≤ ∫ _r in Set.Ioc a b, ((m : ℝ) * K ^ 2) ∂nnvolume :=
        integral_mono (Integrable.of_bound
          (hm_prod.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          ((m : ℝ) * K ^ 2) (.of_forall fun r ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hbd_r r))
          (integrable_const _) hbd_r
    _ = ((b : ℝ) - (a : ℝ)) * ((m : ℝ) * K ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real,
          TauCeti.nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]

/-- **Exact Variational Equality for Mollified Cylindrical Functionals**: for `T > 0`, `n ≥ 1`,
`δ > 0`, and any bounded measurable cylindrical functional `g : (Fin n → Fin m → ℝ) → ℝ` with
`|g y| ≤ C`, let `g_δ y := -log (cylPhi m n (T/n) δ (exp ∘ (-g)) n y)`. Then `g_δ` is measurable
and bounded by `C`, and there exists a bounded-energy predictable control `v` attaining exact
equality in the Budhiraja–Dupuis formula for `g_δ`, with total expected energy at most `2 C`. -/
theorem exists_control_for_mollified_cylindrical {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hℱ : SatisfiesUsualConditions ℱ P)
    {m n : ℕ} (hn : 0 < n) {T : ℝ≥0} (hT : 0 < T)
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {δ C : ℝ} (hδ : 0 < δ) (_hC : 0 ≤ C)
    {g : (Fin n → Fin m → ℝ) → ℝ} (hg_m : Measurable g) (hg_b : ∀ y, |g y| ≤ C) :
    let h : ℝ := (T : ℝ) / (n : ℝ)
    let φ : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ Real.exp (-g y)
    let g_δ : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ -Real.log (cylPhi m n h δ φ n y)
    Measurable g_δ ∧
    (∀ y, |g_δ y| ≤ C) ∧
    ∃ (N : ℝ) (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)),
      0 ≤ N ∧
      IsBoundedPredictableControl ℱ P m T N v ∧
      (1 / 2 : ℝ) * ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P ≤ 2 * C ∧
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          g_δ (pathIncrements T n hn (continuousPathOnIcc T
            (fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T) ω))) ∂P =
        -Real.log (∫ ω, Real.exp (-g_δ (pathIncrements T n hn
          (continuousPathOnIcc T B ω))) ∂P) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let h : ℝ := (T : ℝ) / (n : ℝ)
  have hh : 0 < h := div_pos (NNReal.coe_pos.mpr hT) (Nat.cast_pos.mpr hn)
  let φ : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ Real.exp (-g y)
  let g_δ : (Fin n → Fin m → ℝ) → ℝ := fun y ↦ -Real.log (cylPhi m n h δ φ n y)
  have hφ_m : Measurable φ := Real.measurable_exp.comp hg_m.neg
  have hφ_b (y : Fin n → Fin m → ℝ) : Real.exp (-C) ≤ φ y ∧ φ y ≤ Real.exp C := by
    have ⟨h1, h2⟩ := abs_le.mp (hg_b y)
    exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩
  have hφ_abs (y : Fin n → Fin m → ℝ) : |φ y| ≤ Real.exp C := by
    rw [abs_of_pos (Real.exp_pos _)]; exact (hφ_b y).2
  have hgδ_m : Measurable g_δ := (Real.measurable_log.comp (cylPhi_measurable hh hδ hφ_m n)).neg
  have hgδ_b (y : Fin n → Fin m → ℝ) : |g_δ y| ≤ C := by
    have ⟨hlo, hhi⟩ := cylPhi_bounds hh hδ hφ_m hφ_b n y
    have hpos : 0 < cylPhi m n h δ φ n y := (Real.exp_pos _).trans_le hlo
    have h1 : -C ≤ Real.log (cylPhi m n h δ φ n y) := by
      rw [← Real.log_exp (-C)]; exact Real.log_le_log (Real.exp_pos _) hlo
    have h2 : Real.log (cylPhi m n h δ φ n y) ≤ C := by
      rw [← Real.log_exp C]; exact Real.log_le_log hpos hhi
    rw [abs_le]; exact ⟨by dsimp only [g_δ]; linarith, by dsimp only [g_δ]; linarith⟩
  have hind : ∀ k (hk : k ≤ n),
      ∃ (K : ℝ) (v : ℝ≥0 → Ω → (Fin m → ℝ)) (Y : Ω → (Fin n → Fin m → ℝ)),
        0 ≤ K ∧
        (∀ s ω i, |v s ω i| ≤ K) ∧
        (∀ s ω i, uniformGridPt T n k < s → v s ω i = 0) ∧
        (∀ i, IsStronglyPredictable ℱ (fun s ω ↦ v s ω i)) ∧
        (∀ ω i, Measurable (fun s : ℝ≥0 ↦ v s ω i)) ∧
        (∀ j : Fin n, j.1 < k → ∀ ω i,
          Y ω j i = (∫ r in Set.Ioc (uniformGridPt T n j.1) (uniformGridPt T n (j.1 + 1)),
            v r ω i ∂nnvolume) +
            (B i (uniformGridPt T n (j.1 + 1)) ω - B i (uniformGridPt T n j.1) ω)) ∧
        (∀ j : Fin n, k ≤ j.1 → ∀ ω, Y ω j = 0) ∧
        Measurable[ℱ (uniformGridPt T n k)] Y ∧
        (∫ ω, (-Real.log (cylPhi m n h δ φ k (Y ω))) ∂P -
            (-Real.log (cylPhi m n h δ φ 0 0)) =
          -(1 / 2 : ℝ) * ∫ ω, (∫ r in Set.Ioc 0 (uniformGridPt T n k),
            (∑ i : Fin m, (v r ω i) ^ 2) ∂nnvolume) ∂P) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨0, fun _ _ _ ↦ 0, fun _ ↦ 0, le_rfl,
          fun _ _ _ ↦ by simp only [abs_zero, le_refl], fun _ _ _ _ ↦ rfl,
          fun _ ↦ stronglyMeasurable_const, fun _ _ ↦ measurable_const,
          fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim, fun _ _ _ ↦ rfl,
          @measurable_const _ _ _ (ℱ (uniformGridPt T n 0)) _, ?_⟩
        simp [uniformGridPt_zero]
    | succ k ih =>
        have hk_lt : k < n := hk
        obtain ⟨Kk, vk, Yk, hKk, hvk_bdd, hvk_zero, hvk_pred, hvk_ms, hYk_lt, hYk_ge, hYk_meas,
          heq_k⟩ := ih (Nat.le_of_succ_le hk)
        let a : ℝ≥0 := uniformGridPt T n k
        let b : ℝ≥0 := uniformGridPt T n (k + 1)
        have hab : a < b := uniformGridPt_lt_succ hT hn k
        have hba : (b : ℝ) - (a : ℝ) = h := uniformGridPt_sub_coe T n k
        let jk : Fin n := ⟨k, hk_lt⟩
        let ψk : Ω → (Fin m → ℝ) → ℝ := fun ω w ↦ cylStepPsi m n h δ φ jk (Yk ω) w
        have hψk_aesm (ω : Ω) : AEStronglyMeasurable (ψk ω) volume :=
          ((measurable_cylStepPsi hh hδ hφ_m jk).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        have hψk_bdd (ω : Ω) (w : Fin m → ℝ) :
            Real.exp (-C) ≤ ψk ω w ∧ ψk ω w ≤ Real.exp C :=
          cylStepPsi_bounds hh hδ hφ_m hφ_b jk (Yk ω) w
        have hψk_meas (u : ℝ) (hu : u ∈ Set.Icc δ ((b : ℝ) - (a : ℝ) + δ)) (x : Fin m → ℝ) :
            Measurable[ℱ a] (fun ω ↦ coleHopfPotential m (ψk ω) u x) ∧
            ∀ i : Fin m, Measurable[ℱ a] (fun ω ↦ coleHopfGrad m (ψk ω) u x i) := by
          have hcm := measurable_coleHopf_param m (measurable_cylStepPsi hh hδ hφ_m jk)
            (hδ.trans_le hu.1) x
          exact ⟨hcm.1.comp hYk_meas, fun i ↦ (hcm.2 i).comp hYk_meas⟩
        obtain ⟨Ks, vs, zs, hKs, hvs_bdd, hvs_cont, hvs_meas, hzs_eq, _, hzs_meas, hstep_eq⟩ :=
          expectation_coleHopf_ito_step hℱ hB hB_cont hab hδ (Real.exp_pos (-C))
            (Real.exp_le_exp.mpr (by linarith)) hψk_aesm hψk_bdd hψk_meas
        let K1 : ℝ := max Kk Ks
        let vs_cut : ℝ≥0 → Ω → (Fin m → ℝ) :=
          fun s ω i ↦ if a < s ∧ s ≤ b then vs s ω i else 0
        let v1 : ℝ≥0 → Ω → (Fin m → ℝ) :=
          fun s ω i ↦ if a < s ∧ s ≤ b then vs s ω i else vk s ω i
        let Y1 : Ω → (Fin n → Fin m → ℝ) :=
          fun ω ↦ Function.update (Yk ω) jk (fun i ↦ zs b ω i + (B i b ω - B i a ω))
        have hK1 : 0 ≤ K1 := hKk.trans (le_max_left _ _)
        have hvs_cut_pred (i : Fin m) : IsStronglyPredictable ℱ (fun s ω ↦ vs_cut s ω i) :=
          isStronglyPredictable_Ioc_of_continuousOn hab
            (fun ω ↦ continuousOn_pi.mp (hvs_cont ω) i) (fun s hs ↦ hvs_meas s hs i)
        have hvs_cut_bdd (s : ℝ≥0) (ω : Ω) (i : Fin m) : |vs_cut s ω i| ≤ Ks := by
          dsimp only [vs_cut]
          split_ifs with hs
          · exact hvs_bdd s ⟨hs.1.le, hs.2⟩ ω i
          · simpa only [abs_zero] using hKs
        have hv1_bdd (s : ℝ≥0) (ω : Ω) (i : Fin m) : |v1 s ω i| ≤ K1 := by
          dsimp only [v1]
          split_ifs with hs
          · exact (hvs_bdd s ⟨hs.1.le, hs.2⟩ ω i).trans (le_max_right _ _)
          · exact (hvk_bdd s ω i).trans (le_max_left _ _)
        have hv1_zero (s : ℝ≥0) (ω : Ω) (i : Fin m) (hs : b < s) : v1 s ω i = 0 := by
          dsimp only [v1]
          rw [ite_eq_right (fun h' ↦ not_lt.mpr h'.2 hs)]
          exact hvk_zero s ω i (hab.trans hs)
        have hv1_eq_sum (s : ℝ≥0) (ω : Ω) (i : Fin m) :
            v1 s ω i = vs_cut s ω i + vk s ω i := by
          dsimp only [v1, vs_cut]
          split_ifs with hs
          · rw [hvk_zero s ω i hs.1, add_zero]
          · rw [zero_add]
        have hv1_pred (i : Fin m) : IsStronglyPredictable ℱ (fun s ω ↦ v1 s ω i) := by
          have hfun : (fun s ω ↦ v1 s ω i) = fun s ω ↦ vs_cut s ω i + vk s ω i := by
            ext s ω; exact hv1_eq_sum s ω i
          rw [hfun]
          exact (hvs_cut_pred i).add (hvk_pred i)
        have hv1_ms (ω : Ω) (i : Fin m) : Measurable (fun s : ℝ≥0 ↦ v1 s ω i) := by
          have hfun : (fun s : ℝ≥0 ↦ v1 s ω i) = fun s ↦ vs_cut s ω i + vk s ω i :=
            funext fun s ↦ hv1_eq_sum s ω i
          rw [hfun]
          have hm_cut : Measurable (fun s : ℝ≥0 ↦ vs_cut s ω i) := by
            have hp : Measurable[@Prod.instMeasurableSpace ℝ≥0 Ω _ mΩ]
                (Function.uncurry fun s ω' ↦ vs_cut s ω' i) :=
              (hvs_cut_pred i).measurable.mono (ℱ.predictable_le_prod) le_rfl
            exact hp.comp (measurable_id.prodMk measurable_const)
          exact hm_cut.add (hvk_ms ω i)
        have hY1_lt (j : Fin n) (hj : j.1 < k + 1) (ω : Ω) (i : Fin m) :
            Y1 ω j i =
              (∫ r in Set.Ioc (uniformGridPt T n j.1) (uniformGridPt T n (j.1 + 1)),
                v1 r ω i ∂nnvolume) +
              (B i (uniformGridPt T n (j.1 + 1)) ω - B i (uniformGridPt T n j.1) ω) := by
          by_cases hjk : j = jk
          · subst hjk
            dsimp only [Y1]
            rw [Function.update_self, hzs_eq b ⟨hab.le, le_rfl⟩ ω i]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            simp [v1, a, b, hr.1, hr.2]
          · dsimp only [Y1]
            rw [Function.update_of_ne hjk]
            have hjlt : j.1 < k := by
              have hne : j.1 ≠ k := fun h' ↦ hjk (Fin.ext h')
              omega
            rw [hYk_lt j hjlt ω i]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
            have hle_a : r ≤ a :=
              hr.2.trans (smul_le_smul_of_nonneg_right hjlt (bot_le : (0 : ℝ≥0) ≤ _))
            simp [v1, not_lt.mpr hle_a]
        have hY1_ge (j : Fin n) (hj : k + 1 ≤ j.1) (ω : Ω) : Y1 ω j = 0 := by
          have hne : j ≠ jk := fun h' ↦ by
            have : j.1 = k := congrArg Fin.val h'; omega
          dsimp only [Y1]; rw [Function.update_of_ne hne]; exact hYk_ge j (Nat.le_of_succ_le hj) ω
        have hY1_meas : Measurable[ℱ b] Y1 := by
          let _ : MeasurableSpace Ω := ℱ b
          refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
          by_cases hjk : j = jk
          · subst hjk
            have hfun : (fun ω ↦ Y1 ω jk i) = fun ω ↦ zs b ω i + (B i b ω - B i a ω) := by
              ext ω; simp [Y1]
            rw [hfun]
            exact (hzs_meas b ⟨hab.le, le_rfl⟩ i).add
              (((hB.coord_isFilteredPreBrownianReal i).adapted b).sub
                (((hB.coord_isFilteredPreBrownianReal i).adapted a).mono (ℱ.mono hab.le) le_rfl))
          · have hfun : (fun ω ↦ Y1 ω j i) = fun ω ↦ Yk ω j i := by
              ext ω; simp [Y1, Function.update_of_ne hjk]
            rw [hfun]
            exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hYk_meas)).mono
              (ℱ.mono hab.le) le_rfl
        have hpot_eq (ω : Ω) :
            coleHopfPotential m (ψk ω) δ (fun i ↦ zs b ω i + (B i b ω - B i a ω)) -
              coleHopfPotential m (ψk ω) ((b : ℝ) - (a : ℝ) + δ) 0 =
            (-Real.log (cylPhi m n h δ φ (k + 1) (Y1 ω))) -
              (-Real.log (cylPhi m n h δ φ k (Yk ω))) := by
          rw [coleHopfPotential_def, coleHopfPotential_def, hba]
          have h1 : heatSemigroup m (ψk ω) δ (fun i ↦ zs b ω i + (B i b ω - B i a ω)) =
              cylPhi m n h δ φ (k + 1) (Y1 ω) := by
            have h1' := heatSemigroup_cylStepPsi_delta h δ φ jk (Y1 ω)
            have hY1_jk : Y1 ω jk = fun i ↦ zs b ω i + (B i b ω - B i a ω) := by simp [Y1]
            rw [hY1_jk] at h1'
            rw [← h1']
            refine congrArg (fun g ↦ heatSemigroup m g δ _) (funext fun w ↦ ?_)
            exact cylStepPsi_depends_only_on_prefix h δ φ jk (fun i hi ↦ by
              have hne : i ≠ jk := fun heq ↦ (Nat.ne_of_lt hi) (congrArg Fin.val heq)
              exact (Function.update_of_ne hne _ (Yk ω)).symm) w
          rw [h1, heatSemigroup_cylStepPsi_step hh hδ hφ_m hφ_abs jk (Yk ω)]
        have hV_int (j : ℕ) (Z : Ω → Fin n → Fin m → ℝ) (hZ : Measurable Z) :
            Integrable (fun ω ↦ -Real.log (cylPhi m n h δ φ j (Z ω))) P := by
          refine Integrable.of_bound
            ((Real.measurable_log.comp
              ((cylPhi_measurable hh hδ hφ_m j).comp hZ)).neg).aestronglyMeasurable C
            (.of_forall fun ω ↦ ?_)
          have ⟨hlo, hhi⟩ := cylPhi_bounds hh hδ hφ_m hφ_b j (Z ω)
          have hpos : 0 < cylPhi m n h δ φ j (Z ω) := (Real.exp_pos _).trans_le hlo
          rw [Real.norm_eq_abs, abs_le]
          have h1 : -C ≤ Real.log (cylPhi m n h δ φ j (Z ω)) := by
            rw [← Real.log_exp (-C)]; exact Real.log_le_log (Real.exp_pos _) hlo
          have h2 : Real.log (cylPhi m n h δ φ j (Z ω)) ≤ C := by
            rw [← Real.log_exp C]; exact Real.log_le_log hpos hhi
          exact ⟨by linarith, by linarith⟩
        have hstep_tele :
            ∫ ω, (-Real.log (cylPhi m n h δ φ (k + 1) (Y1 ω))) ∂P -
              ∫ ω, (-Real.log (cylPhi m n h δ φ k (Yk ω))) ∂P =
            -(1 / 2 : ℝ) *
              ∫ ω, (∫ r in Set.Ioc a b, (∑ i : Fin m, (vs_cut r ω i) ^ 2) ∂nnvolume) ∂P := by
          rw [← integral_sub
            (hV_int (k + 1) Y1 (hY1_meas.mono (ℱ.le b) le_rfl))
            (hV_int k Yk (hYk_meas.mono (ℱ.le a) le_rfl))]
          calc _ = ∫ ω, (coleHopfPotential m (ψk ω) δ (fun i ↦ zs b ω i + (B i b ω - B i a ω)) -
                    coleHopfPotential m (ψk ω) ((b : ℝ) - (a : ℝ) + δ) 0) ∂P :=
                  integral_congr_ae (.of_forall fun ω ↦ (hpot_eq ω).symm)
            _ = -(1 / 2 : ℝ) *
                  ∫ ω, (∫ r in Set.Ioc a b, (∑ i : Fin m, (vs r ω i) ^ 2) ∂nnvolume) ∂P :=
                  hstep_eq
            _ = _ := by
                  congr 1
                  refine integral_congr_ae (.of_forall fun ω ↦
                    setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
                      Finset.sum_congr rfl fun i _ ↦ by simp [vs_cut, hr.1, hr.2])
        have henergy_split (ω : Ω) :
            ∫ r in Set.Ioc 0 b, (∑ i : Fin m, (v1 r ω i) ^ 2) ∂nnvolume =
              (∫ r in Set.Ioc 0 a, (∑ i : Fin m, (vk r ω i) ^ 2) ∂nnvolume) +
              (∫ r in Set.Ioc a b, (∑ i : Fin m, (vs_cut r ω i) ^ 2) ∂nnvolume) := by
          have hunion : Set.Ioc (0 : ℝ≥0) b = Set.Ioc 0 a ∪ Set.Ioc a b :=
            (Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ a from bot_le) hab.le).symm
          have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) a) (Set.Ioc a b) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
          have hint_on (s : Set ℝ≥0) (hs : nnvolume s ≠ ⊤) :
              IntegrableOn (fun r ↦ ∑ i : Fin m, (v1 r ω i) ^ 2) s nnvolume := by
            have : IsFiniteMeasure (nnvolume.restrict s) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
            exact Integrable.of_bound
              (Finset.measurable_sum Finset.univ fun i _ ↦
                (hv1_ms ω i).pow_const 2).aestronglyMeasurable ((m : ℝ) * K1 ^ 2)
              (.of_forall fun r ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
                calc ∑ i : Fin m, (v1 r ω i) ^ 2
                    ≤ ∑ _i : Fin m, K1 ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv1_bdd r ω i) 2
                  _ = (m : ℝ) * K1 ^ 2 := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                        nsmul_eq_mul])
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hint_on _ (measure_Ioc_lt_top (μ := nnvolume)).ne)
            (hint_on _ (measure_Ioc_lt_top (μ := nnvolume)).ne)]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
              Finset.sum_congr rfl fun i _ ↦ by simp [v1, not_lt.mpr hr.2]
          · exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
              Finset.sum_congr rfl fun i _ ↦ by simp [v1, vs_cut, hr.1, hr.2]
        have heq_k1 :
            ∫ ω, (-Real.log (cylPhi m n h δ φ (k + 1) (Y1 ω))) ∂P -
              (-Real.log (cylPhi m n h δ φ 0 0)) =
            -(1 / 2 : ℝ) * ∫ ω, (∫ r in Set.Ioc 0 b,
              (∑ i : Fin m, (v1 r ω i) ^ 2) ∂nnvolume) ∂P := by
          have hE_split :
              ∫ ω, (∫ r in Set.Ioc 0 b, (∑ i : Fin m, (v1 r ω i) ^ 2) ∂nnvolume) ∂P =
                (∫ ω, (∫ r in Set.Ioc 0 a, (∑ i : Fin m, (vk r ω i) ^ 2) ∂nnvolume) ∂P) +
                (∫ ω, (∫ r in Set.Ioc a b, (∑ i : Fin m, (vs_cut r ω i) ^ 2) ∂nnvolume) ∂P) := by
            rw [← integral_add
              (integrable_energy_Ioc_of_pred_bdd (show (0 : ℝ≥0) ≤ a from bot_le) hKk
                hvk_pred hvk_bdd)
              (integrable_energy_Ioc_of_pred_bdd hab.le hKs hvs_cut_pred hvs_cut_bdd)]
            exact integral_congr_ae (.of_forall henergy_split)
          rw [hE_split]; linarith [heq_k, hstep_tele]
        exact ⟨K1, v1, Y1, hK1, hv1_bdd, hv1_zero, hv1_pred, hv1_ms, hY1_lt, hY1_ge, hY1_meas,
          heq_k1⟩
  obtain ⟨Kn, vn, Yn, hKn, hvn_bdd, _, hvn_pred, hvn_ms, hYn_lt, _, _, heq_n⟩ := hind n le_rfl
  let v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m) := fun s ω ↦ WithLp.toLp 2 (vn s ω)
  let N : ℝ := (T : ℝ) * ((m : ℝ) * Kn ^ 2)
  have hN_nn : 0 ≤ N := by positivity
  have hv_memLp (ω : Ω) : MemLp (fun s ↦ v s ω) 2 (nnvolume.restrict (Set.Icc 0 T)) := by
    have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Icc (0 : ℝ≥0) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hm : Measurable (fun s : ℝ≥0 ↦ v s ω) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun i ↦ hvn_ms ω i)
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt ((m : ℝ) * Kn ^ 2))
      (.of_forall fun s ↦ ?_)
    have hsq : ‖v s ω‖ ^ 2 ≤ (m : ℝ) * Kn ^ 2 := by
      rw [norm_toLp_sq_eq_sum_sq]
      calc ∑ i : Fin m, (vn s ω i) ^ 2
          ≤ ∑ _i : Fin m, Kn ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hvn_bdd s ω i) 2
        _ = (m : ℝ) * Kn ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact Real.le_sqrt_of_sq_le hsq
  have hv_energy_le (ω : Ω) : ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume ≤ N := by
    have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Icc (0 : ℝ≥0) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hm : Measurable (fun s : ℝ≥0 ↦ ‖v s ω‖ ^ 2) := by
      dsimp only [v]
      simp_rw [norm_toLp_sq_eq_sum_sq]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (hvn_ms ω i).pow_const 2
    have hbd (s : ℝ≥0) : ‖v s ω‖ ^ 2 ≤ (m : ℝ) * Kn ^ 2 := by
      rw [norm_toLp_sq_eq_sum_sq]
      calc ∑ i : Fin m, (vn s ω i) ^ 2
          ≤ ∑ _i : Fin m, Kn ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hvn_bdd s ω i) 2
        _ = (m : ℝ) * Kn ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume
        ≤ ∫ _s in Set.Icc 0 T, ((m : ℝ) * Kn ^ 2) ∂nnvolume :=
          integral_mono (Integrable.of_bound hm.aestronglyMeasurable ((m : ℝ) * Kn ^ 2)
            (.of_forall fun s ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd s))
            (integrable_const _) hbd
      _ = N := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            TauCeti.nnvolume_Icc, ENNReal.coe_toReal]
          simp [N]
  have hv_ctrl : IsBoundedPredictableControl ℱ P m T N v :=
    ⟨fun k ↦ hvn_pred k, .of_forall hv_memLp, .of_forall hv_energy_le⟩
  let Btilde : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k ↦ girsanovDrift (B k) (fun s ω' ↦ if s ≤ T then -v s ω' k else 0) T
  have hBtilde_ae_cont : ∀ k : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ Btilde k t ω) := fun k ↦
    ae_continuous_girsanovDrift (hB_cont k)
      (brownianIntegrable_stoppedControl hv_ctrl k).locallyBrownianIntegrable T
  have hB_inc_ae : ∀ᵐ ω ∂P,
      pathIncrements T n hn (continuousPathOnIcc T B ω) =
        fun j k ↦ B k (uniformGridPt T n (j.1 + 1)) ω - B k (uniformGridPt T n j.1) ω := by
    filter_upwards [ae_all_iff.mpr hB_cont] with ω hω
    ext j k
    dsimp only [pathIncrements]
    rw [continuousPathOnIcc_apply_of_continuous T hω,
      continuousPathOnIcc_apply_of_continuous T hω]
  have hBt_inc_ae : ∀ᵐ ω ∂P,
      pathIncrements T n hn (continuousPathOnIcc T Btilde ω) = Yn ω := by
    filter_upwards [ae_all_iff.mpr hBtilde_ae_cont] with ω hω
    ext j k
    dsimp only [pathIncrements]
    rw [continuousPathOnIcc_apply_of_continuous T hω,
      continuousPathOnIcc_apply_of_continuous T hω]
    rw [hYn_lt j j.isLt ω k]
    have h1 : uniformGridPt T n (j.1 + 1) ≤ T := uniformGridPt_le hn j.isLt
    have h2 : uniformGridPt T n j.1 ≤ T := uniformGridPt_le hn j.isLt.le
    have h3 : uniformGridPt T n j.1 ≤ uniformGridPt T n (j.1 + 1) :=
      (uniformGridPt_lt_succ hT hn j.1).le
    change Btilde k (uniformGridPt T n (j.1 + 1)) ω - Btilde k (uniformGridPt T n j.1) ω = _
    dsimp only [Btilde]
    rw [girsanovDrift_apply, girsanovDrift_apply, min_eq_left h1, min_eq_left h2]
    have hint_on (s : Set ℝ≥0) (hs : nnvolume s ≠ ⊤) :
        IntegrableOn (fun r ↦ vn r ω k) s nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict s) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩
      exact Integrable.of_bound (hvn_ms ω k).aestronglyMeasurable Kn
        (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact hvn_bdd r ω k)
    have hcongr (t : ℝ≥0) (ht : t ≤ T) :
        ∫ s in Set.Ioc 0 t, (if s ≤ T then -v s ω k else 0) ∂nnvolume =
          -(∫ s in Set.Ioc 0 t, vn s ω k ∂nnvolume) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans ht
      simp [hsT, v]
    rw [hcongr _ h1, hcongr _ h2]
    have hunion : Set.Ioc (0 : ℝ≥0) (uniformGridPt T n (j.1 + 1)) =
        Set.Ioc 0 (uniformGridPt T n j.1) ∪
          Set.Ioc (uniformGridPt T n j.1) (uniformGridPt T n (j.1 + 1)) :=
      (Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ _ from bot_le) h3).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (uniformGridPt T n j.1))
        (Set.Ioc (uniformGridPt T n j.1) (uniformGridPt T n (j.1 + 1))) :=
      Set.disjoint_left.mpr fun _ ha hb ↦ not_lt.mpr ha.2 hb.1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint_on _ (measure_Ioc_lt_top (μ := nnvolume)).ne)
      (hint_on _ (measure_Ioc_lt_top (μ := nnvolume)).ne)]
    ring
  have henergy_eq (ω : Ω) :
      ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume =
        ∫ r in Set.Ioc 0 (uniformGridPt T n n), (∑ i : Fin m, (vn r ω i) ^ 2) ∂nnvolume := by
    rw [uniformGridPt_n T hn, ← restrict_Ioc_eq_restrict_Icc]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ norm_toLp_sq_eq_sum_sq (vn s ω)
  have henergy_int :
      Integrable (fun ω ↦ (1 / 2 : ℝ) * ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) P := by
    have heq_f : (fun ω ↦ ∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) =
        fun ω ↦ ∫ r in Set.Ioc 0 (uniformGridPt T n n),
          (∑ i : Fin m, (vn r ω i) ^ 2) ∂nnvolume := funext henergy_eq
    have hi := integrable_energy_Ioc_of_pred_bdd (P := P)
      (show (0 : ℝ≥0) ≤ uniformGridPt T n n from bot_le) hKn hvn_pred hvn_bdd
    rw [← heq_f] at hi
    exact hi.const_mul (1 / 2 : ℝ)
  have hgδ_Bt_int :
      Integrable (fun ω ↦ g_δ (pathIncrements T n hn (continuousPathOnIcc T Btilde ω))) P := by
    have hBt_meas : Measurable (continuousPathOnIcc T Btilde) :=
      measurable_continuousPathOnIcc hℱ T
        (fun k ↦ (stronglyAdapted_girsanovDrift
          ((hB.coord_isFilteredPreBrownianReal k).adapted.stronglyAdapted)
          (brownianIntegrable_stoppedControl
            hv_ctrl k).locallyBrownianIntegrable.isStronglyPredictable T).adapted)
        hBtilde_ae_cont
    exact Integrable.of_bound
      (hgδ_m.comp
        ((continuous_pathIncrements T n hn).measurable.comp hBt_meas)).aestronglyMeasurable
      C (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hgδ_b _)
  have hpart :
      ∫ ω, Real.exp (-g_δ (pathIncrements T n hn (continuousPathOnIcc T B ω))) ∂P =
        cylPhi m n h δ φ 0 0 := by
    have hcongr :
        ∫ ω, Real.exp (-g_δ (pathIncrements T n hn (continuousPathOnIcc T B ω))) ∂P =
          ∫ ω, cylPhi m n h δ φ n
            (fun j k ↦ B k (uniformGridPt T n (j.1 + 1)) ω -
              B k (uniformGridPt T n j.1) ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hB_inc_ae] with ω hω
      rw [hω]
      dsimp only [g_δ]
      rw [neg_neg, Real.exp_log
        ((Real.exp_pos (-C)).trans_le (cylPhi_bounds hh hδ hφ_m hφ_b n _).1)]
    rw [hcongr]
    exact integral_cylPhi_eq_cylPhi_zero hn hT hB hδ hφ_m hφ_abs
  have hexact :
      ∫ ω, ((1 / 2 : ℝ) * (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) +
          g_δ (pathIncrements T n hn (continuousPathOnIcc T Btilde ω))) ∂P =
        -Real.log (∫ ω, Real.exp (-g_δ (pathIncrements T n hn
          (continuousPathOnIcc T B ω))) ∂P) := by
    rw [integral_add henergy_int hgδ_Bt_int, integral_const_mul, hpart]
    have hg_eq : ∫ ω, g_δ (pathIncrements T n hn (continuousPathOnIcc T Btilde ω)) ∂P =
        ∫ ω, (-Real.log (cylPhi m n h δ φ n (Yn ω))) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hBt_inc_ae] with ω hω
      rw [hω]
    have he_eq : ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P =
        ∫ ω, (∫ r in Set.Ioc 0 (uniformGridPt T n n),
          (∑ i : Fin m, (vn r ω i) ^ 2) ∂nnvolume) ∂P :=
      integral_congr_ae (.of_forall henergy_eq)
    rw [hg_eq, he_eq]
    linarith [heq_n]
  have henergy_bd :
      (1 / 2 : ℝ) * ∫ ω, (∫ s in Set.Icc 0 T, ‖v s ω‖ ^ 2 ∂nnvolume) ∂P ≤ 2 * C := by
    have hE_ge : -C ≤ ∫ ω, g_δ (pathIncrements T n hn (continuousPathOnIcc T Btilde ω)) ∂P := by
      calc -C = ∫ _ω, (-C) ∂P := by rw [integral_const]; simp
        _ ≤ _ := integral_mono (integrable_const _) hgδ_Bt_int fun ω ↦ (abs_le.mp (hgδ_b _)).1
    have hlog_le : -Real.log (cylPhi m n h δ φ 0 0) ≤ C := by
      have hlo := (cylPhi_bounds hh hδ hφ_m hφ_b 0 0).1
      have h1 : -C ≤ Real.log (cylPhi m n h δ φ 0 0) := by
        rw [← Real.log_exp (-C)]; exact Real.log_le_log (Real.exp_pos _) hlo
      linarith
    have h1 := hexact
    rw [integral_add henergy_int hgδ_Bt_int, integral_const_mul, hpart] at h1
    linarith
  exact ⟨hgδ_m, hgδ_b, N, v, hN_nn, hv_ctrl, henergy_bd, hexact⟩

end PaperLib
