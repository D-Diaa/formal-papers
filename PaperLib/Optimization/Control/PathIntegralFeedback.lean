module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Path-Integral Control Realization and Euler Discretization

Continuous-time path-integral feedback synthesis along $C^1$ state curves on
`EuclideanSpace ℝ (Fin n)`: the integral control curve `pathIntegralControlPath`, endpoint
feedback `pathIntegralFeedback`, straight-line realization `straightLineFeedback`, and
uniform $N$-step forward-Euler discretization `eulerPathIntegralFeedback` with quantitative
$O(1 / N)$ convergence bounds under standard Lean axioms.

## Main declarations

- **Path-integral control curve and endpoint feedback**:
  `Dynamics.pathIntegralControlPath`, `Dynamics.pathIntegralControlPath_def`,
  `Dynamics.pathIntegralControlPath_zero`, `Dynamics.pathIntegralControlPath_eq_toLp_integral`,
  `Dynamics.contDiffOn_pathIntegralControlPath`,
  `Dynamics.hasDerivWithinAt_pathIntegralControlPath`,
  `Dynamics.derivWithin_pathIntegralControlPath`, `Dynamics.pathIntegralFeedback`,
  `Dynamics.pathIntegralFeedback_def`, `Dynamics.pathIntegralControlPath_one`,
  `Dynamics.pathIntegralFeedback_const`.
- **Straight-line specialization and Euler discretization**:
  `Dynamics.straightLineFeedback`, `Dynamics.straightLineFeedback_def`,
  `Dynamics.straightLineFeedback_self`, `Dynamics.pathIntegralFeedback_lineMap`,
  `Dynamics.pathIntegralControlPath_lineMap_one`, `Dynamics.eulerPathIntegralFeedback`,
  `Dynamics.eulerPathIntegralFeedback_def`, `Dynamics.eulerPathIntegralFeedback_zero_steps`,
  `Dynamics.norm_eulerPathIntegralFeedback_sub_le`, `Dynamics.tendsto_eulerPathIntegralFeedback`,
  `Dynamics.norm_eulerPathIntegralFeedback_lineMap_sub_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

namespace Dynamics

private lemma continuousOn_finsetSum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    exact ((hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma derivWithin_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun r : ℝ ↦ p + r • (q - p)) (Icc 0 1) s = q - p :=
  (by simpa using (((hasFDerivAt_id s).smul_const (q - p)).const_add p).hasDerivAt :
    HasDerivAt (fun r : ℝ ↦ p + r • (q - p)) (q - p) s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc (μ := volume) hab

private lemma ftc_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c : ℝ → E} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, derivWithin c (Icc 0 1) s = c b - c a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hc.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun s hs ↦ ((hc.differentiableOn one_ne_zero s
      ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hb)))
    (intervalIntegrable_Icc hab
      ((hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
        (Icc_subset_Icc ha hb)))

private lemma clampedIcc_continuous {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [TopologicalSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun u : ℝ ↦ f (max a (min b u))) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ τ in a..s, f τ) (Icc a b) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt (fun u ↦ ∫ τ in a..u, f τ) (f s) (Icc a b) s := by
  let f_ext := fun u ↦ f (max a (min b u)); have hf_ext := clampedIcc_continuous hab hf
  have hF_deriv := fun u ↦ (hf_ext.integral_hasStrictDerivAt a u).hasDerivAt
  have hF_c1 := contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hF_deriv u).differentiableAt,
    by simpa only [funext fun u ↦ (hF_deriv u).deriv] using hf_ext⟩
  have heq_f : EqOn f_ext f (Icc a b) := fun u hu ↦ by
    dsimp only [f_ext]; rw [min_eq_right hu.2, max_eq_right hu.1]
  have heq_F : EqOn (fun r ↦ ∫ τ in a..r, f_ext τ) (fun r ↦ ∫ τ in a..r, f τ) (Icc a b) :=
    fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ; exact heq_f ⟨hτ.1, hτ.2.trans hr.2⟩
  refine ⟨hF_c1.contDiffOn.congr heq_F.symm, fun s hs ↦ ?_⟩
  rw [← heq_f hs]; exact (hF_deriv s).hasDerivWithinAt.congr heq_F.symm (heq_F hs).symm

private lemma continuousOn_toLp_mulVec {n m : ℕ} {S : Set ℝ}
    {K : ℝ → Matrix (Fin m) (Fin n) ℝ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hK : ContinuousOn K S) (hv : ContinuousOn v S) :
    ContinuousOn (fun τ ↦ WithLp.toLp 2 (K τ *ᵥ (v τ).ofLp)) S :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm).continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ (continuousOn_finsetSum Finset.univ fun j _ ↦
      (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hK).mul
        ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).congr fun _ _ ↦ rfl)

/-- Path-integral control curve `ν(s) = μStar + ∫₀ˢ K(γ(τ)) γ'(τ) dτ` along `γ`. -/
def pathIntegralControlPath {n m : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  μStar + ∫ τ in (0 : ℝ)..s, WithLp.toLp 2 (K (γ τ) *ᵥ (derivWithin γ (Icc 0 1) τ).ofLp)

/-- Definitional unfolding of `Dynamics.pathIntegralControlPath`. -/
theorem pathIntegralControlPath_def {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    pathIntegralControlPath K γ μStar s = μStar + ∫ τ in (0 : ℝ)..s,
      WithLp.toLp 2 (K (γ τ) *ᵥ (derivWithin γ (Icc 0 1) τ).ofLp) := by
  rw [pathIntegralControlPath]

/-- At `s = 0`, `pathIntegralControlPath K γ μStar 0 = μStar`. -/
@[simp, grind =] theorem pathIntegralControlPath_zero {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) :
    pathIntegralControlPath K γ μStar 0 = μStar := by simp [pathIntegralControlPath_def]

/-- Coordinate integral representation of `pathIntegralControlPath` via `WithLp.toLp 2`. -/
theorem pathIntegralControlPath_eq_toLp_integral {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    pathIntegralControlPath K γ μStar s =
      μStar + WithLp.toLp 2 (∫ τ in (0 : ℝ)..s, K (γ τ) *ᵥ (derivWithin γ (Icc 0 1) τ).ofLp) :=
  pathIntegralControlPath_def K γ μStar s ▸ congrArg (μStar + ·)
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm).intervalIntegral_comp_comm _)

private lemma pathIntegralControlPath_pair {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hK : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) :
    ContDiffOn ℝ 1 (pathIntegralControlPath K γ μStar) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (pathIntegralControlPath K γ μStar)
        (WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp)) (Icc 0 1) s := by
  have h := hasDerivWithinAt_integral_of_continuousOn_Icc zero_le_one
    (continuousOn_toLp_mulVec (hK.comp_continuousOn hγ.continuousOn)
      (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))
  rw [show pathIntegralControlPath K γ μStar = fun u ↦ μStar + ∫ τ in (0 : ℝ)..u,
      WithLp.toLp 2 (K (γ τ) *ᵥ (derivWithin γ (Icc 0 1) τ).ofLp) from
    funext fun u ↦ pathIntegralControlPath_def K γ μStar u]
  exact ⟨contDiffOn_const.add h.1, fun s hs ↦ (h.2 s hs).const_add μStar⟩

/-- When `K` is continuous and `γ` is `C¹` on `[0, 1]`,
`pathIntegralControlPath K γ μStar` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_pathIntegralControlPath {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hK : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) :
    ContDiffOn ℝ 1 (pathIntegralControlPath K γ μStar) (Icc 0 1) :=
  (pathIntegralControlPath_pair hK hγ μStar).1

/-- Fundamental theorem of calculus for `pathIntegralControlPath`: at every `s ∈ [0, 1]`,
`ν'(s) = K(γ(s)) γ'(s)` within `[0, 1]`. -/
theorem hasDerivWithinAt_pathIntegralControlPath {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hK : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (pathIntegralControlPath K γ μStar)
      (WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp)) (Icc 0 1) s :=
  (pathIntegralControlPath_pair hK hγ μStar).2 s hs

/-- Explicit `derivWithin` of `pathIntegralControlPath` on `[0, 1]`. -/
theorem derivWithin_pathIntegralControlPath {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hK : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (pathIntegralControlPath K γ μStar) (Icc 0 1) s =
      WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) :=
  (hasDerivWithinAt_pathIntegralControlPath hK hγ μStar hs).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)

/-- Integrated feedback increment `∫₀¹ K(γ(s)) γ'(s) ds` along `γ`. -/
def pathIntegralFeedback {n m : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ s in (0 : ℝ)..1, WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp)

/-- Definitional unfolding of `Dynamics.pathIntegralFeedback`. -/
theorem pathIntegralFeedback_def {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    pathIntegralFeedback K γ =
      ∫ s in (0 : ℝ)..1, WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) := by
  rw [pathIntegralFeedback]

/-- At `s = 1`, `pathIntegralControlPath K γ μStar 1 = μStar + pathIntegralFeedback K γ`. -/
theorem pathIntegralControlPath_one {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) :
    pathIntegralControlPath K γ μStar 1 = μStar + pathIntegralFeedback K γ := by
  rw [pathIntegralControlPath_def, pathIntegralFeedback_def]

/-- Along a constant curve at `χStar`, `pathIntegralFeedback` vanishes. -/
@[simp] theorem pathIntegralFeedback_const {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (χStar : EuclideanSpace ℝ (Fin n)) :
    pathIntegralFeedback K (fun _ ↦ χStar) = 0 := by simp [pathIntegralFeedback_def]

/-- Straight-line path-integral feedback
`(Matrix.of fun i j ↦ ∫ s in 0..1, K(χStar + s • (χ - χStar)) i j) *ᵥ (χ - χStar)`. -/
def straightLineFeedback {n m : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (χStar χ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 ((Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, K (χStar + s • (χ - χStar)) i j) *ᵥ
    (χ - χStar).ofLp)

/-- Definitional unfolding of `Dynamics.straightLineFeedback`. -/
theorem straightLineFeedback_def {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (χStar χ : EuclideanSpace ℝ (Fin n)) :
    straightLineFeedback K χStar χ = WithLp.toLp 2
      ((Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, K (χStar + s • (χ - χStar)) i j) *ᵥ
        (χ - χStar).ofLp) := by rw [straightLineFeedback]

/-- When `χ = χStar`, `straightLineFeedback K χStar χStar = 0`. -/
@[simp, grind =] theorem straightLineFeedback_self {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (χStar : EuclideanSpace ℝ (Fin n)) :
    straightLineFeedback K χStar χStar = 0 := by simp [straightLineFeedback_def]

/-- When `K` is continuous and `γ(s) = χStar + s • (χ - χStar)`, `pathIntegralFeedback K γ`
coincides with `straightLineFeedback K χStar χ`. -/
theorem pathIntegralFeedback_lineMap {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ} (hK : Continuous K)
    (χStar χ : EuclideanSpace ℝ (Fin n)) :
    pathIntegralFeedback K (fun s ↦ χStar + s • (χ - χStar)) =
      straightLineFeedback K χStar χ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ χStar + s • (χ - χStar)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  rw [pathIntegralFeedback_def, straightLineFeedback_def, show ∫ s in (0 : ℝ)..1,
      WithLp.toLp 2 (K (γ s) *ᵥ (derivWithin γ (Icc 0 1) s).ofLp) =
      WithLp.toLp 2 (∫ s in (0 : ℝ)..1, K (γ s) *ᵥ (χ - χStar).ofLp) from
    (intervalIntegral.integral_congr (g := fun s ↦ e (K (γ s) *ᵥ (χ - χStar).ofLp))
      fun s hs ↦ by rw [derivWithin_lineMap χStar χ (by rwa [uIcc_of_le zero_le_one] at hs)]; rfl
      ).trans (e.intervalIntegral_comp_comm _)]
  congr 1; have hKγ : Continuous (fun s : ℝ ↦ K (γ s)) :=
    hK.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint := intervalIntegrable_Icc zero_le_one (continuousOn_pi.mpr fun j ↦
    (continuousOn_finsetSum Finset.univ fun k _ ↦ (((continuous_apply k).comp
      (continuous_apply j) |>.comp hKγ).mul continuous_const).continuousOn).congr fun _ _ ↦ rfl :
      ContinuousOn (fun s : ℝ ↦ K (γ s) *ᵥ (χ - χStar).ofLp) (Icc 0 1))
  ext i
  rw [show (∫ s in (0 : ℝ)..1, K (γ s) *ᵥ (χ - χStar).ofLp) i =
      ∫ s in (0 : ℝ)..1, ∑ j : Fin n, K (γ s) i j * (χ - χStar).ofLp j from
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
      i).intervalIntegral_comp_comm hint).symm,
    intervalIntegral.integral_finsetSum (μ := volume) (a := (0 : ℝ)) (b := 1)
      (s := Finset.univ) (f := fun j s ↦ K (γ s) i j * (χ - χStar).ofLp j) fun j _ ↦
        (((continuous_apply j).comp (continuous_apply i) |>.comp hKγ).mul
          continuous_const).intervalIntegrable 0 1]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_mul_const _ _

/-- Endpoint control value along a straight line equals
`μStar + straightLineFeedback K χStar χ`. -/
theorem pathIntegralControlPath_lineMap_one {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ} (hK : Continuous K)
    (χStar χ : EuclideanSpace ℝ (Fin n)) (μStar : EuclideanSpace ℝ (Fin m)) :
    pathIntegralControlPath K (fun s ↦ χStar + s • (χ - χStar)) μStar 1 =
      μStar + straightLineFeedback K χStar χ := by
  rw [pathIntegralControlPath_one, pathIntegralFeedback_lineMap hK]

/-- Uniform `N`-step forward-Euler approximation of `pathIntegralFeedback K γ`. -/
def eulerPathIntegralFeedback {n m : ℕ} (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (N : ℕ) : EuclideanSpace ℝ (Fin m) :=
  ∑ k ∈ Finset.range N,
    WithLp.toLp 2 (K (γ ((k : ℝ) / N)) *ᵥ (γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N)).ofLp)

/-- Definitional unfolding of `Dynamics.eulerPathIntegralFeedback`. -/
theorem eulerPathIntegralFeedback_def {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (N : ℕ) :
    eulerPathIntegralFeedback K γ N = ∑ k ∈ Finset.range N, WithLp.toLp 2
      (K (γ ((k : ℝ) / N)) *ᵥ (γ (((k : ℝ) + 1) / N) - γ ((k : ℝ) / N)).ofLp) := by
  rw [eulerPathIntegralFeedback]

/-- With `N = 0` subintervals, `eulerPathIntegralFeedback` is `0`. -/
@[simp, grind =] theorem eulerPathIntegralFeedback_zero_steps {n m : ℕ}
    (K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    eulerPathIntegralFeedback K γ 0 = 0 := by simp [eulerPathIntegralFeedback_def]

/-- **Quantitative `O(1 / N)` Euler Discretization Error Bound**: if `γ` is `C¹` on `[0, 1]` with
`‖derivWithin γ (Icc 0 1) s‖ ≤ V` and `K` is `L_K`-Lipschitz along `γ([0, 1])`, then for
`N ≥ 1`, `‖eulerPathIntegralFeedback K γ N - pathIntegralFeedback K γ‖ ≤ L_K * V ^ 2 / (2 * N)`.
-/
theorem norm_eulerPathIntegralFeedback_sub_le {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {L_K V : ℝ}
    (hK_cont : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hL_nonneg : 0 ≤ L_K) (hV_nonneg : 0 ≤ V)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, ‖derivWithin γ (Icc 0 1) s‖ ≤ V)
    (hLip : ∀ x ∈ γ '' Icc 0 1, ∀ y ∈ γ '' Icc 0 1, ∀ w : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 ((K x - K y) *ᵥ w.ofLp)‖ ≤ L_K * ‖x - y‖ * ‖w‖)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖eulerPathIntegralFeedback K γ N - pathIntegralFeedback K γ‖ ≤
      L_K * V ^ 2 / (2 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let dγ := derivWithin γ (Icc 0 1); let τ : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have hdγ_cont := hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hg_cont := continuousOn_toLp_mulVec (hK_cont.comp_continuousOn hγ.continuousOn) hdγ_cont
  have hτ_mem : ∀ k ≤ N, τ k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
  have hτ_le : ∀ k : ℕ, τ k ≤ τ (k + 1) := fun k ↦
    div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
  have hsum_int : pathIntegralFeedback K γ = ∑ k ∈ Finset.range N, ∫ s in τ k..τ (k + 1),
      WithLp.toLp 2 (K (γ s) *ᵥ (dγ s).ofLp) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := τ) (n := N)
      fun k hk ↦ intervalIntegrable_Icc (hτ_le k)
        (hg_cont.mono (Icc_subset_Icc (hτ_mem k (by omega)).1 (hτ_mem (k + 1) hk).2))
    rw [show τ 0 = 0 from by simp [τ], show τ N = 1 from div_self hN_pos.ne'] at hadj
    exact pathIntegralFeedback_def K γ ▸ hadj.symm
  have hdiff : eulerPathIntegralFeedback K γ N - pathIntegralFeedback K γ =
      ∑ k ∈ Finset.range N, ∫ s in τ k..τ (k + 1),
        WithLp.toLp 2 ((K (γ (τ k)) - K (γ s)) *ᵥ (dγ s).ofLp) := by
    rw [eulerPathIntegralFeedback_def, hsum_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have ha := (hτ_mem k hk_lt.le).1; have hb := (hτ_mem (k + 1) hk_lt).2
    let L_k := (Matrix.toEuclideanLin (K (γ (τ k)))).toContinuousLinearMap
    have hLk : ∀ w, L_k w = WithLp.toLp 2 (K (γ (τ k)) *ᵥ w.ofLp) := fun w ↦ by
      ext i; simp [L_k, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hcomm := L_k.intervalIntegral_comp_comm
      (intervalIntegrable_Icc (hτ_le k) (hdγ_cont.mono (Icc_subset_Icc ha hb)))
    rw [ftc_subinterval hγ ha (hτ_le k) hb] at hcomm
    have hintL := intervalIntegrable_Icc (hτ_le k)
      ((continuousOn_toLp_mulVec (continuousOn_const (c := K (γ (τ k)))) hdγ_cont).mono
        (Icc_subset_Icc ha hb))
    have hτk1 : ((k : ℝ) + 1) / N = τ (k + 1) := by dsimp only [τ]; push_cast; ring
    have hterm_eq : WithLp.toLp 2 (K (γ (τ k)) *ᵥ (γ (τ (k + 1)) - γ (τ k)).ofLp) =
        ∫ s in τ k..τ (k + 1), WithLp.toLp 2 (K (γ (τ k)) *ᵥ (dγ s).ofLp) := by
      simpa only [hLk, Function.comp_def, dγ] using hcomm.symm
    change WithLp.toLp 2 (K (γ (τ k)) *ᵥ (γ (((k : ℝ) + 1) / N) - γ (τ k)).ofLp) -
        ∫ s in τ k..τ (k + 1), WithLp.toLp 2 (K (γ s) *ᵥ (dγ s).ofLp) =
      ∫ s in τ k..τ (k + 1), WithLp.toLp 2 ((K (γ (τ k)) - K (γ s)) *ᵥ (dγ s).ofLp)
    have hintR : IntervalIntegrable
        (fun τ_1 ↦ WithLp.toLp 2 (K (γ τ_1) *ᵥ (dγ τ_1).ofLp)) volume (τ k) (τ (k + 1)) :=
      intervalIntegrable_Icc (hτ_le k) (hg_cont.mono (Icc_subset_Icc ha hb))
    rw [hτk1, hterm_eq, ← intervalIntegral.integral_sub hintL hintR]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp only [dγ]; ext i; simp [Matrix.sub_mulVec]
  rw [hdiff]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ L_K * V ^ 2 / (2 * (N : ℝ) ^ 2)) fun k hk ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']))
  have hk_lt := Finset.mem_range.mp hk
  have ha := (hτ_mem k hk_lt.le).1; have hb := (hτ_mem (k + 1) hk_lt).2
  have hlin_int : ∫ s in τ k..τ (k + 1), L_K * V ^ 2 * (s - τ k) =
      L_K * V ^ 2 / (2 * (N : ℝ) ^ 2) := by
    have hanti : ∀ s, HasDerivAt (fun r ↦ L_K * V ^ 2 * (r - τ k) ^ 2 / 2)
        (L_K * V ^ 2 * (s - τ k)) s := fun s ↦ by
      convert (((hasDerivAt_pow 2 (s - τ k)).comp s ((hasDerivAt_id s).sub_const (τ k))).const_mul
        (L_K * V ^ 2)).div_const 2 using 1
      · simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s)
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _),
      show τ (k + 1) - τ k = 1 / (N : ℝ) from by dsimp only [τ]; push_cast; ring, sub_self]; ring
  refine (intervalIntegral.norm_integral_le_integral_norm (hτ_le k)).trans <|
    (intervalIntegral.integral_mono_on (hτ_le k) (intervalIntegrable_Icc (hτ_le k)
      (((continuousOn_toLp_mulVec ((continuousOn_const (c := K (γ (τ k)))).sub
        (hK_cont.comp_continuousOn hγ.continuousOn)) hdγ_cont).norm).mono (Icc_subset_Icc ha hb)))
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      fun s hs ↦ ?_).trans_eq hlin_int
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hdist_s : ‖γ (τ k) - γ s‖ ≤ V * (s - τ k) := by
    rw [norm_sub_rev, ← ftc_subinterval hγ ha hs.1 hs01.2]
    exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans <|
      (intervalIntegral.integral_mono_on hs.1
        (intervalIntegrable_Icc hs.1 (hdγ_cont.norm.mono (Icc_subset_Icc ha hs01.2)))
        intervalIntegrable_const fun r hr ↦ hV r ⟨ha.trans hr.1, hr.2.trans hs01.2⟩).trans_eq
        (by simp [mul_comm])
  calc ‖WithLp.toLp 2 ((K (γ (τ k)) - K (γ s)) *ᵥ (dγ s).ofLp)‖
      ≤ L_K * ‖γ (τ k) - γ s‖ * ‖dγ s‖ :=
        hLip (γ (τ k)) ⟨τ k, ⟨ha, (hτ_le k).trans hb⟩, rfl⟩ (γ s) ⟨s, hs01, rfl⟩ (dγ s)
    _ ≤ L_K * (V * (s - τ k)) * V := mul_le_mul (mul_le_mul_of_nonneg_left hdist_s hL_nonneg)
        (hV s hs01) (norm_nonneg _)
        (mul_nonneg hL_nonneg (mul_nonneg hV_nonneg (sub_nonneg.mpr hs.1)))
    _ = L_K * V ^ 2 * (s - τ k) := by ring

/-- Convergence `eulerPathIntegralFeedback K γ N → pathIntegralFeedback K γ` as `N → ∞`. -/
theorem tendsto_eulerPathIntegralFeedback {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {L_K V : ℝ}
    (hK_cont : Continuous K) (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (hL_nonneg : 0 ≤ L_K) (hV_nonneg : 0 ≤ V)
    (hV : ∀ s ∈ Icc (0 : ℝ) 1, ‖derivWithin γ (Icc 0 1) s‖ ≤ V)
    (hLip : ∀ x ∈ γ '' Icc 0 1, ∀ y ∈ γ '' Icc 0 1, ∀ w : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 ((K x - K y) *ᵥ w.ofLp)‖ ≤ L_K * ‖x - y‖ * ‖w‖) :
    Tendsto (eulerPathIntegralFeedback K γ) atTop (𝓝 (pathIntegralFeedback K γ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_inv : Tendsto (fun N : ℕ ↦ L_K * V ^ 2 / (2 * (N : ℝ))) atTop (𝓝 0) :=
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (L_K * V ^ 2 / 2)).congr' (Eventually.of_forall fun N ↦ by
        simp only [Function.comp_def]; ring) |>.trans (by simp)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun _ hN ↦ norm_eulerPathIntegralFeedback_sub_le
      hK_cont hγ hL_nonneg hV_nonneg hV hLip hN⟩) h_inv

/-- Straight-line specialization of the `O(1 / N)` Euler discretization bound. -/
theorem norm_eulerPathIntegralFeedback_lineMap_sub_le {n m : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ} {L_K : ℝ}
    (hK_cont : Continuous K) (hL_nonneg : 0 ≤ L_K) (χStar χ : EuclideanSpace ℝ (Fin n))
    (hLip : ∀ x ∈ (fun s : ℝ ↦ χStar + s • (χ - χStar)) '' Icc 0 1,
      ∀ y ∈ (fun s : ℝ ↦ χStar + s • (χ - χStar)) '' Icc 0 1, ∀ w : EuclideanSpace ℝ (Fin n),
        ‖WithLp.toLp 2 ((K x - K y) *ᵥ w.ofLp)‖ ≤ L_K * ‖x - y‖ * ‖w‖)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖eulerPathIntegralFeedback K (fun s ↦ χStar + s • (χ - χStar)) N -
        straightLineFeedback K χStar χ‖ ≤ L_K * ‖χ - χStar‖ ^ 2 / (2 * (N : ℝ)) := by
  rw [← pathIntegralFeedback_lineMap hK_cont χStar χ]
  exact norm_eulerPathIntegralFeedback_sub_le hK_cont
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hL_nonneg (norm_nonneg _)
    (fun s hs ↦ by
      change ‖derivWithin (fun r : ℝ ↦ χStar + r • (χ - χStar)) (Icc 0 1) s‖ ≤ ‖χ - χStar‖
      rw [derivWithin_lineMap χStar χ hs]) hLip hN

end Dynamics

end
