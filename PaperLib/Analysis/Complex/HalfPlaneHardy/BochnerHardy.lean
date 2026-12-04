module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.Analysis.Complex.PoissonKernelUHP
import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vector-Valued Upper-Half-Plane Hardy Spaces, Fourier–Laplace Transform, and Cauchy Transform

This module develops the vector-valued upper-half-plane Hardy spaces $H^p_+(\mathbb{H}_+; E)$ on
$\mathbb{H}_+ = \{z \in \mathbb{C} : 0 < \mathrm{Im}\, z\}$, the upper-half-plane Fourier–Laplace
transform, and the vector-valued Cauchy transform over complex normed spaces:

1. **Vector-valued upper-half-plane Hardy space (`Complex.uhpHardyENorm`, `Complex.uhpHardyNorm`,
   `Complex.MemUHPHardy`)**: horizontal-slice $L^p(\mathbb{R}; E)$ supremum seminorms,
   holomorphicity and analyticity on $\mathbb{H}_+$, vector-space closure for $1 \le p \le \infty$,
   functoriality under continuous linear maps, and finite-dimensional coordinate/functional
   characterizations with explicit norm equivalence.
2. **Upper-half-plane Fourier–Laplace transform (`Complex.uhpFourierLaplace`)**: exact scalar
   Laplace kernel evaluation on $(0, \infty)$, vertical-decay and holomorphicity estimates for
   essentially bounded positive-half-line profiles, and $L^1(0, \infty)$ boundary continuity.
3. **Vector-valued Cauchy transform (`Complex.uhpCauchyTransform`)**: holomorphicity on
   $\mathbb{H}_+$, Riemann–Lebesgue decay of Fourier integral kernels, Fubini Laplace-to-Cauchy
   identity, $L^1 \cap L^{p_0}$ exponent interpolation, and M. Riesz Hardy-space placement in
   $H^p_+(\mathbb{H}_+; E)$ for all $1 < p \le p_0 < \infty$ when $E$ is finite-dimensional.
4. **Benchmark witnesses**: $(z + i)^{-1} \in H^p_+(\mathbb{H}_+; \mathbb{C})$ for
   $1 < p \le \infty$, $(z + i)^{-1} \notin H^1_+(\mathbb{H}_+; \mathbb{C})$,
   $(z + i)^{-2} \in H^1_+(\mathbb{H}_+; \mathbb{C})$, and
   $(z - i)^{-1} \notin H^p_+(\mathbb{H}_+; \mathbb{C})$ for all $p$.

## Main declarations

* `Complex.uhpHardyENorm`, `Complex.uhpHardyNorm`, `Complex.MemUHPHardy`: vector-valued
  upper-half-plane Hardy norm and membership predicate with algebraic and coordinate API.
* `Complex.uhpFourierLaplace`, `Complex.integral_Ioi_exp_I_mul_sub`,
  `Complex.differentiableOn_uhpFourierLaplace_of_ae_norm_le`,
  `Complex.tendsto_uhpFourierLaplace_boundary`: upper-half-plane Fourier–Laplace transform API.
* `Complex.uhpCauchyTransform`, `Complex.uhpFourierLaplace_eq_uhpCauchyTransform`,
  `Complex.memUHPHardy_uhpCauchyTransform`, `Complex.exists_uhpHardyNorm_uhpCauchyTransform_le`:
  vector-valued Cauchy transform, Laplace–Cauchy Fubini identity, and $H^p_+$ placement.
* `Complex.memUHPHardy_inv_add_I`, `Complex.not_memUHPHardy_one_inv_add_I`,
  `Complex.memUHPHardy_one_inv_add_I_sq`, `Complex.not_memUHPHardy_inv_sub_I`: benchmark witnesses.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real FourierTransform

namespace Complex

open PaperLib.Analysis.Complex

/-! ### 1. Vector-Valued Upper-Half-Plane Hardy Space $H^p_+(\mathbb{H}_+; E)$ -/

private lemma eLpNorm_comp_continuousLinearMap_le {α 𝕜 E G : Type*} {m : MeasurableSpace α}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (L : E →L[𝕜] G) (g : α → E) (p : ℝ≥0∞)
    (μ : Measure α) :
    eLpNorm (fun x ↦ L (g x)) p μ ≤ ‖L‖ₑ * eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · exact (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (L.continuous.comp_aestronglyMeasurable hg)
      (.of_forall fun x ↦ L.le_opNNNorm (g x)) p).trans_eq
      (by rw [ENNReal.smul_def, smul_eq_mul]; rfl)
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    rcases eq_or_ne L 0 with rfl | hL
    · simp
    · rw [ENNReal.mul_top (by simpa using hL)]; exact le_top

section HardyNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Extended Hardy $H^p_+(\mathbb{H}_+; E)$ seminorm on the upper half-plane, defined as the
supremum of horizontal-slice $L^p(\mathbb{R}; E)$ seminorms over all heights $y > 0$. -/
noncomputable def uhpHardyENorm (p : ℝ≥0∞) (F : ℂ → E) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y),
    MeasureTheory.eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p MeasureTheory.volume

/-- Definitional unfolding of `Complex.uhpHardyENorm`. -/
theorem uhpHardyENorm_def (p : ℝ≥0∞) (F : ℂ → E) :
    uhpHardyENorm p F = ⨆ (y : ℝ) (_ : 0 < y),
      MeasureTheory.eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p
        MeasureTheory.volume := by rfl

/-- Real-valued Hardy $H^p_+(\mathbb{H}_+; E)$ norm `(uhpHardyENorm p F).toReal`. -/
noncomputable def uhpHardyNorm (p : ℝ≥0∞) (F : ℂ → E) : ℝ := (uhpHardyENorm p F).toReal

/-- Definitional unfolding of `Complex.uhpHardyNorm`. -/
theorem uhpHardyNorm_def (p : ℝ≥0∞) (F : ℂ → E) :
    uhpHardyNorm p F = (uhpHardyENorm p F).toReal := by rfl

/-- `uhpHardyNorm` is always nonnegative. -/
theorem uhpHardyNorm_nonneg (p : ℝ≥0∞) (F : ℂ → E) : 0 ≤ uhpHardyNorm p F := by
  rw [uhpHardyNorm_def]; exact ENNReal.toReal_nonneg

/-- Upper bound characterization for `uhpHardyENorm` across all horizontal slices $y > 0$. -/
theorem uhpHardyENorm_le_iff {p : ℝ≥0∞} {F : ℂ → E} {M : ℝ≥0∞} :
    uhpHardyENorm p F ≤ M ↔ ∀ y : ℝ, 0 < y →
      eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume ≤ M := by
  rw [uhpHardyENorm_def]; simp only [iSup_le_iff]

/-- Every horizontal slice $x \mapsto F(x + i y)$ ($y > 0$) has $L^p$ seminorm at most
`uhpHardyENorm p F`. -/
theorem eLpNorm_slice_le_uhpHardyENorm (p : ℝ≥0∞) (F : ℂ → E) {y : ℝ} (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume ≤ uhpHardyENorm p F :=
  uhpHardyENorm_le_iff.mp le_rfl y hy

/-- `uhpHardyENorm` depends only on the values of `F` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem uhpHardyENorm_congr_uhp {p : ℝ≥0∞} {F₁ F₂ : ℂ → E}
    (h : Set.EqOn F₁ F₂ UpperHalfPlane.upperHalfPlaneSet) :
    uhpHardyENorm p F₁ = uhpHardyENorm p F₂ := by
  simp only [uhpHardyENorm_def]
  refine iSup_congr fun y ↦ iSup_congr fun hy ↦ eLpNorm_congr_ae (.of_forall fun x ↦ ?_)
  exact h (by simpa [UpperHalfPlane.upperHalfPlaneSet] using hy)

@[simp] theorem uhpHardyENorm_zero (p : ℝ≥0∞) : uhpHardyENorm p (0 : ℂ → E) = 0 := by
  simp [uhpHardyENorm_def]

@[simp] theorem uhpHardyNorm_zero (p : ℝ≥0∞) : uhpHardyNorm p (0 : ℂ → E) = 0 := by
  simp [uhpHardyNorm_def]

@[simp] theorem uhpHardyENorm_neg (p : ℝ≥0∞) (F : ℂ → E) :
    uhpHardyENorm p (-F) = uhpHardyENorm p F := by
  simp only [uhpHardyENorm_def]
  exact iSup_congr fun y ↦ iSup_congr fun _ ↦
    eLpNorm_neg (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume

@[simp] theorem uhpHardyNorm_neg (p : ℝ≥0∞) (F : ℂ → E) :
    uhpHardyNorm p (-F) = uhpHardyNorm p F := by
  rw [uhpHardyNorm_def, uhpHardyNorm_def, uhpHardyENorm_neg]

/-- Triangle inequality for `uhpHardyENorm` when $1 \le p$. -/
theorem uhpHardyENorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (F₁ F₂ : ℂ → E) :
    uhpHardyENorm p (F₁ + F₂) ≤ uhpHardyENorm p F₁ + uhpHardyENorm p F₂ :=
  uhpHardyENorm_le_iff.mpr fun _ hy ↦ (eLpNorm_add_le hp).trans
    (add_le_add (eLpNorm_slice_le_uhpHardyENorm p F₁ hy) (eLpNorm_slice_le_uhpHardyENorm p F₂ hy))

/-- Subtraction triangle inequality for `uhpHardyENorm` when $1 \le p$. -/
theorem uhpHardyENorm_sub_le {p : ℝ≥0∞} (hp : 1 ≤ p) (F₁ F₂ : ℂ → E) :
    uhpHardyENorm p (F₁ - F₂) ≤ uhpHardyENorm p F₁ + uhpHardyENorm p F₂ := by
  simpa only [sub_eq_add_neg, uhpHardyENorm_neg] using uhpHardyENorm_add_le hp F₁ (-F₂)

/-- Finite-sum triangle inequality for `uhpHardyENorm` when $1 \le p$. -/
theorem uhpHardyENorm_finsetSum_le {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι)
    (F : ι → ℂ → E) :
    uhpHardyENorm p (fun z ↦ ∑ i ∈ s, F i z) ≤ ∑ i ∈ s, uhpHardyENorm p (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (uhpHardyENorm_zero (E := E) p).le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (uhpHardyENorm_add_le hp (F i) (fun z ↦ ∑ j ∈ s, F j z)).trans (by gcongr)

end HardyNorm

section MemUHPHardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Scalar homogeneity of `uhpHardyENorm` over $\mathbb{C}$. -/
@[simp]
theorem uhpHardyENorm_smul (p : ℝ≥0∞) (c : ℂ) (F : ℂ → E) :
    uhpHardyENorm p (c • F) = ‖c‖ₑ * uhpHardyENorm p F := by
  simp only [uhpHardyENorm_def]
  have hslice : ∀ y : ℝ,
      eLpNorm (fun x : ℝ ↦ (c • F) ((x : ℂ) + (y : ℂ) * Complex.I)) p volume =
        ‖c‖ₑ * eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume :=
    fun y ↦ eLpNorm_const_smul c (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume
  simp_rw [hslice, ← ENNReal.mul_iSup]

/-- Operator-norm bound for `uhpHardyENorm` under composition with a continuous $\mathbb{C}$-linear
map. -/
theorem uhpHardyENorm_comp_continuousLinearMap_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (L : E →L[ℂ] G) (p : ℝ≥0∞) (F : ℂ → E) :
    uhpHardyENorm p (L ∘ F) ≤ ‖L‖ₑ * uhpHardyENorm p F := by
  rw [uhpHardyENorm_le_iff]
  intro y hy
  refine (eLpNorm_comp_continuousLinearMap_le L
    (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume).trans ?_
  have hslice := eLpNorm_slice_le_uhpHardyENorm p F hy
  gcongr

/-- Membership predicate for the vector-valued upper-half-plane Hardy space
$H^p_+(\mathbb{H}_+; E)$: `F` is complex differentiable on `UpperHalfPlane.upperHalfPlaneSet` and
`uhpHardyENorm p F < ⊤`. -/
def MemUHPHardy (p : ℝ≥0∞) (F : ℂ → E) : Prop :=
  DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet ∧ uhpHardyENorm p F < ⊤

/-- Definitional unfolding of `Complex.MemUHPHardy`. -/
theorem memUHPHardy_def (p : ℝ≥0∞) (F : ℂ → E) :
    MemUHPHardy p F =
      (DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet ∧ uhpHardyENorm p F < ⊤) := by rfl

@[simp, grind =]
theorem memUHPHardy_iff {p : ℝ≥0∞} {F : ℂ → E} :
    MemUHPHardy p F ↔
      DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet ∧ uhpHardyENorm p F < ⊤ := by rfl

/-- A function in $H^p_+(\mathbb{H}_+; E)$ is complex differentiable on $\mathbb{H}_+$. -/
theorem MemUHPHardy.differentiableOn {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) :
    DifferentiableOn ℂ F UpperHalfPlane.upperHalfPlaneSet := hF.1

/-- When $E$ is complete, every function in $H^p_+(\mathbb{H}_+; E)$ is analytic on neighborhoods of
$\mathbb{H}_+$. -/
theorem MemUHPHardy.analyticOnNhd [CompleteSpace E] {p : ℝ≥0∞} {F : ℂ → E}
    (hF : MemUHPHardy p F) :
    AnalyticOnNhd ℂ F UpperHalfPlane.upperHalfPlaneSet :=
  hF.1.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)

/-- A function in $H^p_+(\mathbb{H}_+; E)$ has finite extended Hardy seminorm. -/
theorem MemUHPHardy.uhpHardyENorm_lt_top {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) :
    uhpHardyENorm p F < ⊤ := hF.2

/-- A function in $H^p_+(\mathbb{H}_+; E)$ has non-infinite extended Hardy seminorm. -/
theorem MemUHPHardy.uhpHardyENorm_ne_top {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) :
    uhpHardyENorm p F ≠ ⊤ := hF.2.ne

/-- Every horizontal slice $x \mapsto F(x + i y)$ ($y > 0$) of $F \in H^p_+(\mathbb{H}_+; E)$
belongs to $L^p(\mathbb{R}; E)$. -/
theorem MemUHPHardy.memLp_slice {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) {y : ℝ}
    (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * Complex.I)) p volume :=
  (eLpNorm_slice_le_uhpHardyENorm p F hy).trans_lt hF.2

/-- The zero function belongs to $H^p_+(\mathbb{H}_+; E)$ for every exponent $p$. -/
theorem memUHPHardy_zero (p : ℝ≥0∞) : MemUHPHardy p (0 : ℂ → E) :=
  ⟨differentiableOn_const 0, by simp⟩

/-- Negation preserves $H^p_+(\mathbb{H}_+; E)$. -/
theorem MemUHPHardy.neg {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) :
    MemUHPHardy p (-F) :=
  ⟨hF.1.neg, by simpa using hF.2⟩

/-- Scalar multiplication by $c \in \mathbb{C}$ preserves $H^p_+(\mathbb{H}_+; E)$. -/
theorem MemUHPHardy.smul {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) (c : ℂ) :
    MemUHPHardy p (c • F) :=
  ⟨hF.1.const_smul c, by rw [uhpHardyENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hF.2⟩

/-- Addition preserves $H^p_+(\mathbb{H}_+; E)$ for $1 \le p$. -/
theorem MemUHPHardy.add {p : ℝ≥0∞} (hp : 1 ≤ p) {F₁ F₂ : ℂ → E}
    (hF₁ : MemUHPHardy p F₁) (hF₂ : MemUHPHardy p F₂) :
    MemUHPHardy p (F₁ + F₂) :=
  ⟨hF₁.1.add hF₂.1,
    (uhpHardyENorm_add_le hp F₁ F₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hF₁.2, hF₂.2⟩)⟩

/-- Subtraction preserves $H^p_+(\mathbb{H}_+; E)$ for $1 \le p$. -/
theorem MemUHPHardy.sub {p : ℝ≥0∞} (hp : 1 ≤ p) {F₁ F₂ : ℂ → E}
    (hF₁ : MemUHPHardy p F₁) (hF₂ : MemUHPHardy p F₂) :
    MemUHPHardy p (F₁ - F₂) := by
  simpa only [sub_eq_add_neg] using hF₁.add hp hF₂.neg

/-- Finite sums preserve $H^p_+(\mathbb{H}_+; E)$ for $1 \le p$. -/
theorem MemUHPHardy.finsetSum {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) {s : Finset ι}
    {F : ι → ℂ → E} (hF : ∀ i ∈ s, MemUHPHardy p (F i)) :
    MemUHPHardy p (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact memUHPHardy_zero (E := E) p
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add hp
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `MemUHPHardy` depends only on the values of `F` on `UpperHalfPlane.upperHalfPlaneSet`. -/
theorem MemUHPHardy.congr_uhp {p : ℝ≥0∞} {F₁ F₂ : ℂ → E} (hF₁ : MemUHPHardy p F₁)
    (h : Set.EqOn F₁ F₂ UpperHalfPlane.upperHalfPlaneSet) :
    MemUHPHardy p F₂ :=
  ⟨hF₁.1.congr h.symm, (uhpHardyENorm_congr_uhp h) ▸ hF₁.2⟩

/-- Post-composition with a continuous $\mathbb{C}$-linear map $L \colon E \to G$ maps
$H^p_+(\mathbb{H}_+; E)$ into $H^p_+(\mathbb{H}_+; G)$. -/
theorem MemUHPHardy.comp_continuousLinearMap {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : ℝ≥0∞} {F : ℂ → E} (hF : MemUHPHardy p F) (L : E →L[ℂ] G) :
    MemUHPHardy p (L ∘ F) :=
  ⟨L.differentiable.comp_differentiableOn hF.1,
    (uhpHardyENorm_comp_continuousLinearMap_le L p F).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hF.2)⟩

end MemUHPHardy

section FiniteDimensionalHardy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Basis-coordinate characterization of $H^p_+(\mathbb{H}_+; E)$ ($1 \le p$) on a
finite-dimensional complex normed space $E$: `F` belongs to `MemUHPHardy p` if and only if each
coordinate function $z \mapsto b_i^*(F(z))$ belongs to `MemUHPHardy p`. -/
theorem memUHPHardy_iff_basis_coord {ι : Type*} (b : Module.Basis ι ℂ E)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → E} :
    MemUHPHardy p F ↔ ∀ i : ι, MemUHPHardy p (fun z ↦ b.coord i (F z)) := by
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  constructor
  · exact fun hF i ↦ hF.comp_continuousLinearMap (b.coord i).toContinuousLinearMap
  · intro hcoord
    have hsum : MemUHPHardy p (fun z ↦ ∑ i : ι, b.coord i (F z) • b i) :=
      MemUHPHardy.finsetSum hp (s := Finset.univ) fun i _ ↦
        (hcoord i).comp_continuousLinearMap ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i))
    exact hsum.congr_uhp fun z _ ↦ b.sum_repr (F z)

/-- Dual-functional characterization of $H^p_+(\mathbb{H}_+; E)$ ($1 \le p$) on a
finite-dimensional complex normed space $E$: `F` belongs to `MemUHPHardy p` if and only if
$\varphi \circ F \in H^p_+(\mathbb{H}_+; \mathbb{C})$ for every $\varphi \in E^*$. -/
theorem memUHPHardy_iff_forall_continuousLinearMap {p : ℝ≥0∞} (hp : 1 ≤ p) {F : ℂ → E} :
    MemUHPHardy p F ↔ ∀ φ : E →L[ℂ] ℂ, MemUHPHardy p (fun z ↦ φ (F z)) := by
  refine ⟨fun hF φ ↦ hF.comp_continuousLinearMap φ, fun hφ ↦ ?_⟩
  rw [memUHPHardy_iff_basis_coord (Module.finBasis ℂ E) hp]
  exact fun i ↦ hφ ((Module.finBasis ℂ E).coord i).toContinuousLinearMap

/-- Explicit coordinate norm equivalence for `uhpHardyNorm` on a finite-dimensional complex normed
space $E$ ($1 \le p$). -/
theorem exists_uhpHardyNorm_basis_coord_equiv {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℂ → E, MemUHPHardy p F →
      (∀ i : ι, uhpHardyNorm p (fun z ↦ b.coord i (F z)) ≤ C * uhpHardyNorm p F) ∧
        uhpHardyNorm p F ≤ C * ∑ i : ι, uhpHardyNorm p (fun z ↦ b.coord i (F z)) := by
  let w : ι → ℝ := fun j ↦ ‖(b.coord j).toContinuousLinearMap‖ + ‖b j‖
  let C : ℝ := 1 + ∑ j : ι, w j
  have hw_nn : ∀ j : ι, 0 ≤ w j := fun j ↦ by dsimp [w]; positivity
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ j : ι, w j := Finset.sum_nonneg fun j _ ↦ hw_nn j
    dsimp [C]; linarith
  refine ⟨C, hC_pos, fun F hF ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · have hle := uhpHardyENorm_comp_continuousLinearMap_le (b.coord i).toContinuousLinearMap p F
    have hfin : ‖(b.coord i).toContinuousLinearMap‖ₑ * uhpHardyENorm p F ≠ ⊤ :=
      ENNReal.mul_ne_top eNorm_ne_top hF.uhpHardyENorm_ne_top
    have htr := ENNReal.toReal_mono hfin hle
    rw [← uhpHardyNorm_def, ENNReal.toReal_mul, toReal_eNorm, ← uhpHardyNorm_def] at htr
    refine htr.trans (mul_le_mul_of_nonneg_right ?_ (uhpHardyNorm_nonneg p F))
    have hi : ‖(b.coord i).toContinuousLinearMap‖ ≤ ∑ j : ι, w j :=
      (le_add_of_nonneg_right (norm_nonneg (b i))).trans
        (Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i))
    dsimp [C]; linarith
  · have hrepr : F = fun z ↦ ∑ i : ι, b.coord i (F z) • b i :=
      funext fun z ↦ (b.sum_repr (F z)).symm
    have hterm_le : ∀ i : ι,
        uhpHardyENorm p (fun z ↦ b.coord i (F z) • b i) ≤
          ‖b i‖ₑ * uhpHardyENorm p (fun z ↦ b.coord i (F z)) := fun i ↦ by
      have hL : ‖((ContinuousLinearMap.id ℂ ℂ).smulRight (b i))‖ₑ ≤ ‖b i‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_)
        intro c; simp [norm_smul, mul_comm]
      refine (uhpHardyENorm_comp_continuousLinearMap_le
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)) p (fun z ↦ b.coord i (F z))).trans ?_
      gcongr
    have hsum_le : uhpHardyENorm p F ≤
        ∑ i : ι, ‖b i‖ₑ * uhpHardyENorm p (fun z ↦ b.coord i (F z)) := by
      conv_lhs => rw [hrepr]
      exact (uhpHardyENorm_finsetSum_le hp Finset.univ _).trans
        (Finset.sum_le_sum fun i _ ↦ hterm_le i)
    have hcoord_fin : ∀ i : ι, uhpHardyENorm p (fun z ↦ b.coord i (F z)) ≠ ⊤ := fun i ↦
      (hF.comp_continuousLinearMap (b.coord i).toContinuousLinearMap).uhpHardyENorm_ne_top
    have hsum_fin : (∑ i : ι, ‖b i‖ₑ * uhpHardyENorm p (fun z ↦ b.coord i (F z))) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun i _ ↦
        ENNReal.mul_lt_top eNorm_lt_top (hcoord_fin i).lt_top).ne
    have htr := ENNReal.toReal_mono hsum_fin hsum_le
    rw [← uhpHardyNorm_def,
      ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top eNorm_ne_top (hcoord_fin i))] at htr
    refine htr.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, toReal_eNorm, ← uhpHardyNorm_def]
    refine mul_le_mul_of_nonneg_right ?_ (uhpHardyNorm_nonneg p _)
    have hi : ‖b i‖ ≤ ∑ j : ι, w j :=
      (le_add_of_nonneg_left (norm_nonneg (b.coord i).toContinuousLinearMap)).trans
        (Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i))
    dsimp [C]; linarith

end FiniteDimensionalHardy

/-! ### 2. Upper-Half-Plane Fourier–Laplace Transform -/

section FourierLaplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Upper-half-plane Fourier–Laplace transform
$(\mathcal{L}_+ f)(z) = \int_0^\infty e^{i z t} f(t)\,dt$. -/
noncomputable def uhpFourierLaplace (f : ℝ → E) (z : ℂ) : E :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (t : ℂ)) • f t

/-- Definitional unfolding of `Complex.uhpFourierLaplace`. -/
theorem uhpFourierLaplace_def (f : ℝ → E) (z : ℂ) :
    uhpFourierLaplace f z =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (t : ℂ)) • f t := by rfl

@[simp]
theorem uhpFourierLaplace_zero (z : ℂ) : uhpFourierLaplace (0 : ℝ → E) z = 0 := by
  simp [uhpFourierLaplace_def]

/-- Integrability of the scalar Laplace kernel $t \mapsto e^{i (z - \lambda) t}$ on $(0, \infty)$
for $\mathrm{Im}\, z > 0$ and $\lambda \in \mathbb{R}$. -/
theorem integrableOn_exp_I_mul_sub_Ioi {z : ℂ} (hz : 0 < z.im) (lam : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.I * (z - (lam : ℂ)) * (t : ℂ)))
      (Set.Ioi 0) volume :=
  integrableOn_exp_mul_complex_Ioi (by simp [hz]) 0

/-- Exact evaluation of the scalar Laplace kernel on $(0, \infty)$: for $\mathrm{Im}\, z > 0$ and
$\lambda \in \mathbb{R}$, $\int_0^\infty e^{i (z - \lambda) t}\,dt = i / (z - \lambda)$. -/
theorem integral_Ioi_exp_I_mul_sub {z : ℂ} (hz : 0 < z.im) (lam : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (z - (lam : ℂ)) * (t : ℂ)) =
      Complex.I / (z - (lam : ℂ)) := by
  have hre : (Complex.I * (z - (lam : ℂ))).re < 0 := by simp [hz]
  have hne : z - (lam : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_eq_div_iff (mul_ne_zero Complex.I_ne_zero hne) hne]
  linear_combination -(z - (lam : ℂ)) * Complex.I_sq

private lemma norm_exp_I_mul_z_mul_ofReal (z : ℂ) (t : ℝ) :
    ‖Complex.exp (Complex.I * z * (t : ℂ))‖ = Real.exp (-z.im * t) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- Integrability of the Fourier–Laplace integrand on $(0, \infty)$ at every $z \in \mathbb{H}_+$
for an a.e. bounded measurable profile $f$. -/
theorem integrableOn_uhpFourierLaplace_of_ae_norm_le {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖f t‖ ≤ M)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ)) • f t)
      (Set.Ioi (0 : ℝ)) volume := by
  have hzim : 0 < z.im := hz
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ))) := by fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hzim) 0).mul_const M).mono'
    (hcont.aestronglyMeasurable.smul hf_meas) ?_
  filter_upwards [hf_bdd] with t ht
  rw [norm_smul, norm_exp_I_mul_z_mul_ofReal]
  exact mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)

/-- Vertical-decay bound $\|(\mathcal{L}_+ f)(z)\| \le M / \mathrm{Im}\, z$ on $\mathbb{H}_+$ for
an a.e. bounded measurable profile $\|f(t)\| \le M$. -/
theorem norm_uhpFourierLaplace_le_div_im {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖f t‖ ≤ M)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖uhpFourierLaplace f z‖ ≤ M / z.im := by
  have hzim : 0 < z.im := hz
  have hint := integrableOn_uhpFourierLaplace_of_ae_norm_le hf_meas hf_bdd hz
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-z.im * t) * M) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hzim) 0).mul_const M
  rw [uhpFourierLaplace_def]
  calc ‖∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * z * (t : ℂ)) • f t‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖Complex.exp (Complex.I * z * (t : ℂ)) • f t‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z.im * t) * M := by
        refine integral_mono_ae hint.norm hexp ?_
        filter_upwards [hf_bdd] with t ht
        rw [norm_smul, norm_exp_I_mul_z_mul_ofReal]
        exact mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
    _ = (-Real.exp (-z.im * 0) / (-z.im)) * M := by
        rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hzim) 0]
    _ = M / z.im := by simp only [mul_zero, Real.exp_zero]; field_simp [hzim.ne']

/-- Holomorphicity of `uhpFourierLaplace f` on $\mathbb{H}_+$ for an a.e. bounded measurable
profile $f$ on $(0, \infty)$. -/
theorem differentiableOn_uhpFourierLaplace_of_ae_norm_le {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖f t‖ ≤ M) :
    DifferentiableOn ℂ (uhpFourierLaplace f) UpperHalfPlane.upperHalfPlaneSet := by
  have hvol_ne : volume.restrict (Set.Ioi (0 : ℝ)) ≠ 0 := by simp [Measure.restrict_eq_zero]
  have : (ae (volume.restrict (Set.Ioi (0 : ℝ)))).NeBot := ae_neBot.mpr hvol_ne
  obtain ⟨t₀, ht₀⟩ := hf_bdd.exists
  have hM : 0 ≤ M := (norm_nonneg (f t₀)).trans ht₀
  intro z₀ (hz₀ : 0 < z₀.im)
  set r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hz₀
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let G : ℂ → ℝ → E := fun z t ↦ Complex.exp (Complex.I * z * (t : ℂ)) • f t
  let G' : ℂ → ℝ → E := fun z t ↦
    (Complex.I * (t : ℂ) * Complex.exp (Complex.I * z * (t : ℂ))) • f t
  let bound : ℝ → ℝ := fun t ↦ (2 * M / r) * Real.exp (-(r / 2) * t)
  have hball_im : ∀ z ∈ Metric.ball z₀ r, r < z.im := fun z hz ↦ by
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have h2 : z₀.im - z.im ≤ |z.im - z₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist ⊢; linarith
  have hG_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) μ := .of_forall fun z ↦
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * z * (t : ℂ))).aestronglyMeasurable.smul hf_meas
  have hG'_meas : AEStronglyMeasurable (G' z₀) μ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.I * (t : ℂ) * Complex.exp (Complex.I * z₀ * (t : ℂ))).aestronglyMeasurable.smul
      hf_meas
  have hbound_int : Integrable bound μ :=
    (integrableOn_exp_mul_Ioi (by linarith : -(r / 2) < 0) 0).const_mul (2 * M / r)
  have hbound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖G' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hf_bdd] with t ht hft z hz
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hzim : r < z.im := hball_im z hz
    have hlin : (r / 2) * t ≤ Real.exp ((r / 2) * t) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ((r / 2) * t))
    have ht_le : t ≤ (2 / r) * Real.exp ((r / 2) * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
    have hexp_le : Real.exp (-z.im * t) ≤ Real.exp (-r * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp [G', bound]
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_exp_I_mul_z_mul_ofReal]
    calc t * Real.exp (-z.im * t) * ‖f t‖
        ≤ ((2 / r) * Real.exp ((r / 2) * t)) * Real.exp (-r * t) * M := by gcongr
      _ = (2 * M / r) * (Real.exp ((r / 2) * t) * Real.exp (-r * t)) := by ring
      _ = (2 * M / r) * Real.exp (-(r / 2) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hderiv : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (G · t) (G' z t) z :=
    .of_forall fun t z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (t : ℂ)) (Complex.I * (t : ℂ)) z := by
        simpa [mul_assoc] using ((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)
      simpa [G, G', mul_comm, mul_left_comm, mul_assoc] using h1.cexp.smul_const (f t)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hG_meas (integrableOn_uhpFourierLaplace_of_ae_norm_le hf_meas hf_bdd hz₀)
    hG'_meas hbound hbound_int hderiv).2.differentiableAt).differentiableWithinAt

/-- Analyticity of `uhpFourierLaplace f` on $\mathbb{H}_+$ when $E$ is complete and $f$ is a.e.
bounded on $(0, \infty)$. -/
theorem analyticOnNhd_uhpFourierLaplace_of_ae_norm_le [CompleteSpace E] {f : ℝ → E} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖f t‖ ≤ M) :
    AnalyticOnNhd ℂ (uhpFourierLaplace f) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_uhpFourierLaplace_of_ae_norm_le hf_meas hf_bdd).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_im)

/-- Integrability of the Fourier–Laplace integrand on $(0, \infty)$ across the closed upper
half-plane $\mathrm{Im}\, z \ge 0$ when $f \in L^1(0, \infty; E)$. -/
theorem integrableOn_uhpFourierLaplace_of_im_nonneg {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) {z : ℂ} (hz : 0 ≤ z.im) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ)) • f t)
      (Set.Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (Complex.I * z * (t : ℂ))) := by fun_prop
  refine hf.norm.mono' (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [norm_smul, norm_exp_I_mul_z_mul_ofReal]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Uniform $L^1(0, \infty)$ norm bound $\|(\mathcal{L}_+ f)(\omega + i y)\| \le \int_0^\infty
\|f(t)\|\,dt$ for all $\omega \in \mathbb{R}$ and $y \ge 0$. -/
theorem norm_uhpFourierLaplace_add_mul_I_le {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) (ω : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖uhpFourierLaplace f ((ω : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), ‖f t‖ := by
  have hz : 0 ≤ ((ω : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
  have hint := integrableOn_uhpFourierLaplace_of_im_nonneg hf hz
  rw [uhpFourierLaplace_def]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hf.norm ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [norm_smul, norm_exp_I_mul_z_mul_ofReal]
  have him : ((ω : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  rw [him]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Vertical boundary continuity of `uhpFourierLaplace f` as $y \to 0^+$ when
$f \in L^1(0, \infty; E)$. -/
theorem tendsto_uhpFourierLaplace_boundary {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi (0 : ℝ)) volume) (ω : ℝ) :
    Tendsto (fun y : ℝ ↦ uhpFourierLaplace f ((ω : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (uhpFourierLaplace f (ω : ℂ))) := by
  simp_rw [uhpFourierLaplace_def]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (.of_forall fun y ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * ((ω : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) ?_ hf.norm (.of_forall fun t ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [norm_smul, norm_exp_I_mul_z_mul_ofReal]
    have him : ((ω : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  · have hcont : Continuous (fun y : ℝ ↦
        Complex.exp (Complex.I * ((ω : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) • f t) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

end FourierLaplace

/-! ### 3. Vector-Valued Cauchy Transform, Laplace–Cauchy Identity & Hardy Placement -/

section CauchyTransformBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Vector-valued upper-half-plane Cauchy transform
$(\mathcal{C} w)(z) = \int_{-\infty}^\infty (z - \lambda)^{-1} w(\lambda)\,d\lambda$. -/
noncomputable def uhpCauchyTransform (w : ℝ → E) (z : ℂ) : E :=
  ∫ lam : ℝ, (z - (lam : ℂ))⁻¹ • w lam

/-- Definitional unfolding of `Complex.uhpCauchyTransform`. -/
theorem uhpCauchyTransform_def (w : ℝ → E) (z : ℂ) :
    uhpCauchyTransform w z = ∫ lam : ℝ, (z - (lam : ℂ))⁻¹ • w lam := by rfl

@[simp]
theorem uhpCauchyTransform_zero (z : ℂ) : uhpCauchyTransform (0 : ℝ → E) z = 0 := by
  simp [uhpCauchyTransform_def]

private lemma im_le_norm_sub_ofReal {z : ℂ} (hz : 0 < z.im) (lam : ℝ) :
    z.im ≤ ‖z - (lam : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (z - (lam : ℂ))
  simpa [Complex.sub_im, abs_of_pos hz] using h

private lemma sub_ofReal_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (lam : ℝ) :
    z - (lam : ℂ) ≠ 0 :=
  norm_pos_iff.mp (hz.trans_le (im_le_norm_sub_ofReal hz lam))

/-- Integrability of the Cauchy-transform integrand at every $z \in \mathbb{H}_+$ for
$w \in L^1(\mathbb{R}; E)$. -/
theorem integrable_uhpCauchyTransform_integrand {w : ℝ → E} (hw : Integrable w volume)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun lam : ℝ ↦ (z - (lam : ℂ))⁻¹ • w lam) volume := by
  have hzim : 0 < z.im := hz
  have hcont : Continuous (fun lam : ℝ ↦ (z - (lam : ℂ))⁻¹) :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ (sub_ofReal_ne_zero_of_im_pos hzim)
  refine (hw.norm.const_mul (z.im)⁻¹).mono'
    (hcont.aestronglyMeasurable.smul hw.aestronglyMeasurable) (.of_forall fun lam ↦ ?_)
  rw [norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hzim (im_le_norm_sub_ofReal hzim lam))
    (norm_nonneg _)

/-- Vertical-decay bound $\|(\mathcal{C} w)(z)\| \le (\int \|w\|) / \mathrm{Im}\, z$ on
$\mathbb{H}_+$ for $w \in L^1(\mathbb{R}; E)$. -/
theorem norm_uhpCauchyTransform_le_div_im {w : ℝ → E} (hw : Integrable w volume)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ‖uhpCauchyTransform w z‖ ≤ (∫ lam : ℝ, ‖w lam‖) / z.im := by
  have hzim : 0 < z.im := hz
  have hint := integrable_uhpCauchyTransform_integrand hw hz
  rw [uhpCauchyTransform_def, div_eq_inv_mul, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hint.norm (hw.norm.const_mul (z.im)⁻¹) fun lam ↦ ?_)
  rw [norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hzim (im_le_norm_sub_ofReal hzim lam))
    (norm_nonneg _)

/-- Holomorphicity of `uhpCauchyTransform w` on $\mathbb{H}_+$ for $w \in L^1(\mathbb{R}; E)$. -/
theorem differentiableOn_uhpCauchyTransform {w : ℝ → E} (hw : Integrable w volume) :
    DifferentiableOn ℂ (uhpCauchyTransform w) UpperHalfPlane.upperHalfPlaneSet := by
  intro z₀ (hz₀ : 0 < z₀.im)
  set r : ℝ := z₀.im / 2
  have hr : 0 < r := half_pos hz₀
  let G : ℂ → ℝ → E := fun z lam ↦ (z - (lam : ℂ))⁻¹ • w lam
  let G' : ℂ → ℝ → E := fun z lam ↦ (-(((z - (lam : ℂ)) ^ 2)⁻¹)) • w lam
  have hball_im : ∀ z ∈ Metric.ball z₀ r, r < z.im := fun z hz ↦ by
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have h2 : z₀.im - z.im ≤ |z.im - z₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist ⊢; linarith
  have hG_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
    have hzim : z ∈ UpperHalfPlane.upperHalfPlaneSet := hr.trans (hball_im z hz)
    exact (integrable_uhpCauchyTransform_integrand hw hzim).aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' z₀) volume := by
    have hcont : Continuous (fun lam : ℝ ↦ -(((z₀ - (lam : ℂ)) ^ 2)⁻¹)) :=
      (((continuous_const.sub Complex.continuous_ofReal).pow 2).inv₀ fun lam ↦
        pow_ne_zero 2 (sub_ofReal_ne_zero_of_im_pos hz₀ lam)).neg
    exact hcont.aestronglyMeasurable.smul hw.aestronglyMeasurable
  have hbound : ∀ᵐ lam ∂volume, ∀ z ∈ Metric.ball z₀ r,
      ‖G' z lam‖ ≤ (r ^ 2)⁻¹ * ‖w lam‖ := .of_forall fun lam z hz ↦ by
    have hzim : r < z.im := hball_im z hz
    have hr_le : r ≤ ‖z - (lam : ℂ)‖ := hzim.le.trans (im_le_norm_sub_ofReal (hr.trans hzim) lam)
    dsimp [G']
    rw [norm_smul, norm_neg, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hr_le 2)) (norm_nonneg _)
  have hderiv : ∀ᵐ lam ∂volume, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (G · lam) (G' z lam) z :=
    .of_forall fun lam z hz ↦ by
      have hne := sub_ofReal_ne_zero_of_im_pos (hr.trans (hball_im z hz)) lam
      exact ((((hasDerivAt_id z).sub_const (lam : ℂ)).inv hne).smul_const (w lam)).congr_deriv
        (by simp [G', neg_div, one_div])
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    hG_meas (integrable_uhpCauchyTransform_integrand hw hz₀)
    hG'_meas hbound (hw.norm.const_mul (r ^ 2)⁻¹) hderiv).2.differentiableAt).differentiableWithinAt

/-- Analyticity of `uhpCauchyTransform w` on $\mathbb{H}_+$ when $E$ is complete and
$w \in L^1(\mathbb{R}; E)$. -/
theorem analyticOnNhd_uhpCauchyTransform [CompleteSpace E] {w : ℝ → E} (hw : Integrable w volume) :
    AnalyticOnNhd ℂ (uhpCauchyTransform w) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_uhpCauchyTransform hw).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_im)

/-- Continuous $\mathbb{C}$-linear maps commute with `uhpCauchyTransform` on $\mathbb{H}_+$. -/
theorem uhpCauchyTransform_comp_continuousLinearMap [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (L : E →L[ℂ] G) {w : ℝ → E} (hw : Integrable w volume)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpCauchyTransform (fun lam ↦ L (w lam)) z = L (uhpCauchyTransform w z) := by
  rw [uhpCauchyTransform_def, uhpCauchyTransform_def,
    ← L.integral_comp_comm (integrable_uhpCauchyTransform_integrand hw hz)]
  exact integral_congr_ae (.of_forall fun lam ↦ (L.map_smul _ _).symm)

/-- **Riemann–Lebesgue decay** for the inverse-Fourier kernel
$K(t) = -i \int_{\mathbb{R}} e^{-i \lambda t} w(\lambda)\,d\lambda$: $\|K(t)\| \to 0$ as
$t \to +\infty$. -/
theorem tendsto_norm_fourierKernel_atTop {w K : ℝ → E}
    (hK : ∀ᶠ t in atTop,
      K t = (-Complex.I) • ∫ lam : ℝ, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) • w lam) :
    Tendsto (fun t : ℝ ↦ ‖K t‖) atTop (𝓝 0) := by
  have hrl : Tendsto (fun t : ℝ ↦ 𝓕 w (t / (2 * Real.pi))) atTop (𝓝 0) :=
    (Real.zero_at_infty_fourier w).comp
      ((tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact)
  have hsmul : Tendsto (fun t : ℝ ↦ (-Complex.I) • 𝓕 w (t / (2 * Real.pi))) atTop (𝓝 0) := by
    simpa using hrl.const_smul (-Complex.I)
  have heq : ∀ t : ℝ,
      (-Complex.I) • 𝓕 w (t / (2 * Real.pi)) =
        (-Complex.I) • ∫ lam : ℝ, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) • w lam := by
    intro t
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; refine integral_congr_ae (.of_forall fun lam ↦ ?_); dsimp only
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hK0 : Tendsto K atTop (𝓝 0) :=
    hsmul.congr' (hK.mono fun t ht ↦ by rw [heq t, ht])
  simpa using hK0.norm

/-- **Fubini Laplace-to-Cauchy identity**: if $w \in L^1(\mathbb{R}; E)$ and
$K(t) = -i \int_{\mathbb{R}} e^{-i \lambda t} w(\lambda)\,d\lambda$ for all $t > 0$, then
$(\mathcal{L}_+ K)(z) = (\mathcal{C} w)(z)$ for every $z \in \mathbb{H}_+$. -/
theorem uhpFourierLaplace_eq_uhpCauchyTransform [CompleteSpace E] {w K : ℝ → E}
    (hw : Integrable w volume)
    (hK : ∀ t : ℝ, 0 < t →
      K t = (-Complex.I) • ∫ lam : ℝ, Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) • w lam)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    uhpFourierLaplace K z = uhpCauchyTransform w z := by
  have hzim : 0 < z.im := hz
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → E := fun p ↦
    (-Complex.I * Complex.exp (Complex.I * (z - (p.2 : ℂ)) * (p.1 : ℂ))) • w p.2
  have hΦ_int : Integrable Φ (μ₁.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-z.im * p.1) * ‖w p.2‖)
        (μ₁.prod volume) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hzim) 0).mul_prod hw.norm
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        -Complex.I * Complex.exp (Complex.I * (z - (p.2 : ℂ)) * (p.1 : ℂ))) := by fun_prop
    refine hdom.mono' (hcont.aestronglyMeasurable.smul hw.aestronglyMeasurable.comp_snd)
      (.of_forall fun p ↦ ?_)
    dsimp [Φ]
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_exp_I_mul_z_mul_ofReal]
    simp [Complex.sub_im]
  have hLHS : uhpFourierLaplace K z = ∫ t, (∫ lam : ℝ, Φ (t, lam)) ∂μ₁ := by
    rw [uhpFourierLaplace_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [hK t ht_pos, smul_comm, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    dsimp only [Φ]
    rw [smul_smul, smul_smul]
    congr 1
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [hLHS, integral_integral_swap hΦ_int, uhpCauchyTransform_def]
  refine integral_congr_ae (.of_forall fun lam ↦ ?_)
  dsimp only [Φ]
  have hsmul : (∫ t, (-Complex.I * Complex.exp (Complex.I * (z - (lam : ℂ)) * (t : ℂ))) •
      w lam ∂μ₁) =
      ((-Complex.I) * ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (Complex.I * (z - (lam : ℂ)) * (t : ℂ))) • w lam := by
    rw [integral_smul_const, integral_const_mul]
  rw [hsmul, integral_Ioi_exp_I_mul_sub hzim lam]
  congr 1
  have hne := sub_ofReal_ne_zero_of_im_pos hzim lam
  field_simp [hne]; rw [Complex.I_sq]; ring

end CauchyTransformBasic

/-- **$L^p$ exponent interpolation**: if $w \in L^1(\mu) \cap L^{p_0}(\mu)$ and
$1 \le p \le p_0$, then $w \in L^p(\mu)$. -/
theorem memLp_of_integrable_of_memLp {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {w : α → E} {p p₀ : ℝ≥0∞}
    (hw1 : Integrable w μ) (hwp₀ : MemLp w p₀ μ) (hp1 : 1 ≤ p) (hpp₀ : p ≤ p₀) :
    MemLp w p μ := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact top_le_iff.mp hpp₀ ▸ hwp₀
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hw1.aestronglyMeasurable]
  have hq1 : 1 ≤ p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top]
  rcases eq_or_ne p₀ ⊤ with rfl | hp₀_top
  · set M : ℝ≥0∞ := max 1 (eLpNormEssSup w μ)
    have hM_fin : M ≠ ⊤ := by
      have hlt : eLpNormEssSup w μ < ⊤ := by
        simpa [MemLp, eLpNorm_exponent_top hwp₀.aestronglyMeasurable] using hwp₀
      exact (max_lt ENNReal.one_lt_top hlt).ne
    have hae : ∀ᵐ x ∂μ, ‖w x‖ₑ ^ p.toReal ≤ M ^ (p.toReal - 1) * ‖w x‖ₑ := by
      filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := μ)] with x hx
      have hxM : ‖w x‖ₑ ≤ M := hx.trans (le_max_right _ _)
      have hsplit : p.toReal = (p.toReal - 1) + 1 := by ring
      conv_lhs => rw [hsplit, ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one,
        ENNReal.rpow_one]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hxM (by linarith)) _
    refine (lintegral_mono_ae hae).trans_lt ?_
    rw [lintegral_const_mul'' _ hw1.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hM_fin)
      (hasFiniteIntegral_iff_eNorm.mp hw1.2)
  · have hp₀0 : p₀ ≠ 0 := (hp0.bot_lt.trans_le hpp₀).ne'
    have hq_le : p.toReal ≤ p₀.toReal := ENNReal.toReal_mono hp₀_top hpp₀
    have hpt : ∀ x : α, ‖w x‖ₑ ^ p.toReal ≤ ‖w x‖ₑ + ‖w x‖ₑ ^ p₀.toReal := fun x ↦ by
      rcases le_or_gt ‖w x‖ₑ 1 with hx | hx
      · exact (ENNReal.rpow_le_self_of_le_one hx hq1).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le hx.le hq_le).trans le_add_self
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_add_left' hw1.aestronglyMeasurable.eNorm]
    exact ENNReal.add_lt_top.mpr ⟨hasFiniteIntegral_iff_eNorm.mp hw1.2,
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀0 hp₀_top hwp₀⟩

/-! #### Scalar & Finite-Dimensional M. Riesz Cauchy-Transform Bounds -/

section CauchyHardyPlacement

private lemma memLp_two_poissonKernelUHP {z : ℂ} (hz : 0 < z.im) :
    MemLp (fun t : ℝ ↦ (poissonKernelUHP z t : ℂ)) 2 volume := by
  have hint := integrable_poissonKernelUHP hz
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (poissonKernelUHP z t : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hint.const_mul (1 / (Real.pi * z.im))).mono' (hmeas.norm.pow 2) (.of_forall fun t ↦ ?_)
  have hnn := poissonKernelUHP_nonneg hz t
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_of_nonneg hnn, sq]
  exact mul_le_mul_of_nonneg_right (poissonKernelUHP_le hz t) hnn

private lemma uhpCauchyTransform_eq_poissonIntegral_riesz1D {f : ℝ → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) {x y : ℝ} (hy : 0 < y) :
    uhpCauchyTransform f ((x : ℂ) + (y : ℂ) * Complex.I) =
      (Real.pi : ℂ) * ∫ t : ℝ,
        (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) *
          (hilbertTransform1D (hf2.toLp f) t - Complex.I * f t) := by
  set z₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz₀ : 0 < z₀.im := by simpa [z₀] using hy
  let fL2 : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
  have hP2 : MemLp (fun t : ℝ ↦ (poissonKernelUHP z₀ t : ℂ)) 2 volume :=
    memLp_two_poissonKernelUHP hz₀
  let PL2 : Lp ℂ 2 (volume : Measure ℝ) := hP2.toLp _
  have hinner_eq : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      inner ℂ PL2 g = ∫ t : ℝ, (poissonKernelUHP z₀ t : ℂ) * g t := fun g ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (hP2.coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have hshift_eq : ∀ {ε : ℝ} (hε : 0 < ε),
      uhpCauchyTransform f (z₀ + (ε : ℂ) * Complex.I) =
        inner ℂ PL2 (-(Real.pi : ℂ) • (cauchyReal_upper_memLp fL2 hε).toLp _) := by
    intro ε hε
    let G : ℂ → ℂ := fun w ↦ uhpCauchyTransform f (w + (ε : ℂ) * Complex.I)
    have hG_ana : AnalyticOnNhd ℂ G {w : ℂ | -ε < w.im} :=
      ((differentiableOn_uhpCauchyTransform hf1).comp
        (differentiableOn_id.add (differentiableOn_const ((ε : ℂ) * Complex.I)))
        (by intro w hw; change 0 < (w + (ε : ℂ) * Complex.I).im; simp at hw ⊢; linarith)
      ).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_im)
    have hG_cont : ContinuousOn G {w : ℂ | 0 ≤ w.im} :=
      (hG_ana.mono (s := {w : ℂ | 0 ≤ w.im}) fun w (hw : 0 ≤ w.im) ↦ by
        dsimp; linarith).continuousOn
    let B : ℝ := (∫ lam : ℝ, ‖f lam‖) / ε
    have hG_bdd : ∀ w : ℂ, 0 ≤ w.im → ‖G w‖ ≤ B := fun w hw ↦ by
      have him : ε ≤ (w + (ε : ℂ) * Complex.I).im := by simp [hw]
      exact (norm_uhpCauchyTransform_le_div_im hf1 (hε.trans_le him)).trans
        (div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ norm_nonneg _) hε him)
    have hre : (G z₀).re = ∫ t : ℝ, poissonKernelUHP z₀ t * (G t).re :=
      harmonic_eq_poissonIntegral_of_bounded
        (fun w (hw : 0 < w.im) ↦ (hG_ana w (by dsimp; linarith)).harmonicAt_re)
        (Complex.continuous_re.comp_continuousOn hG_cont)
        (fun w hw ↦ (Complex.abs_re_le_norm _).trans (hG_bdd w hw)) hz₀
    have him : (G z₀).im = ∫ t : ℝ, poissonKernelUHP z₀ t * (G t).im :=
      harmonic_eq_poissonIntegral_of_bounded
        (fun w (hw : 0 < w.im) ↦ (hG_ana w (by dsimp; linarith)).harmonicAt_im)
        (Complex.continuous_im.comp_continuousOn hG_cont)
        (fun w hw ↦ (Complex.abs_im_le_norm _).trans (hG_bdd w hw)) hz₀
    have hintG : Integrable (fun t : ℝ ↦ (poissonKernelUHP z₀ t : ℂ) * G t) volume := by
      refine ((integrable_poissonKernelUHP hz₀).mul_const B).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (integrable_poissonKernelUHP hz₀).aestronglyMeasurable).mul
          (hG_cont.comp_continuous Complex.continuous_ofReal fun t ↦ by simp).aestronglyMeasurable)
        (.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (poissonKernelUHP_nonneg hz₀ t)]
      exact mul_le_mul_of_nonneg_left (hG_bdd t (by simp)) (poissonKernelUHP_nonneg hz₀ t)
    have hG_eq : G z₀ = ∫ t : ℝ, (poissonKernelUHP z₀ t : ℂ) * G t := by
      apply Complex.ext
      · rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintG]
        exact integral_congr_ae (.of_forall fun t ↦ by simp [Complex.mul_re])
      · rw [him, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hintG]
        exact integral_congr_ae (.of_forall fun t ↦ by simp [Complex.mul_im])
    rw [hinner_eq, show uhpCauchyTransform f (z₀ + (ε : ℂ) * Complex.I) = G z₀ from rfl, hG_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-(Real.pi : ℂ)) ((cauchyReal_upper_memLp fL2 hε).toLp _),
      (cauchyReal_upper_memLp fL2 hε).coeFn_toLp] with t ht1 ht2
    dsimp only [G]
    rw [ht1, Pi.smul_apply, ht2, smul_eq_mul]
    congr 1
    have hint_eq : (∫ s : ℝ, fL2 s / ((s : ℂ) - ((t : ℂ) + (ε : ℂ) * Complex.I))) =
        ∫ s : ℝ, f s / ((s : ℂ) - ((t : ℂ) + (ε : ℂ) * Complex.I)) :=
      integral_congr_ae (hf2.coeFn_toLp.mono fun s hs ↦ by dsimp only; rw [hs])
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hint_eq, uhpCauchyTransform_def, ← mul_assoc,
      show -(Real.pi : ℂ) * (1 / (Real.pi : ℂ)) = -1 by field_simp [hpi],
      neg_one_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [smul_eq_mul]
    have hsub : (s : ℂ) - ((t : ℂ) + (ε : ℂ) * Complex.I) =
        -(((t : ℂ) + (ε : ℂ) * Complex.I) - (s : ℂ)) := by ring
    rw [hsub, div_neg, neg_neg, div_eq_inv_mul]
  have hLHS_lim : Tendsto (fun ε : ℝ ↦ uhpCauchyTransform f (z₀ + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (uhpCauchyTransform f z₀)) := by
    have hcont : ContinuousAt (uhpCauchyTransform f) z₀ :=
      (differentiableOn_uhpCauchyTransform hf1).continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀)
    have hpath : Tendsto (fun ε : ℝ ↦ z₀ + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z₀) := by
      simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ z₀ + (ε : ℂ) * Complex.I).tendsto
        0).mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp hpath
  have hRHS_lim : Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        inner ℂ PL2 (-(Real.pi : ℂ) • (cauchyReal_upper_memLp fL2 hε).toLp _)
      else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℂ PL2 (-(Real.pi : ℂ) • (-hilbertTransform1D fL2 + Complex.I • fL2)))) := by
    have h1 := ((continuous_const.inner continuous_id :
      Continuous fun g : Lp ℂ 2 (volume : Measure ℝ) ↦ inner ℂ PL2 g).tendsto _).comp
      ((tendsto_cauchyReal_L2_upper fL2).const_smul (-(Real.pi : ℂ)))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [hε]
  have hLHS_eq : Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        inner ℂ PL2 (-(Real.pi : ℂ) • (cauchyReal_upper_memLp fL2 hε).toLp _)
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (uhpCauchyTransform f z₀)) :=
    hLHS_lim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [dite_eq_left hε, hshift_eq hε])
  have hid := tendsto_nhds_unique hLHS_eq hRHS_lim
  rw [hid, inner_smul_right, hinner_eq]
  have hvec : -(Real.pi : ℂ) * ∫ t : ℝ, (poissonKernelUHP z₀ t : ℂ) *
      ((-hilbertTransform1D fL2 + Complex.I • fL2 : Lp ℂ 2 (volume : Measure ℝ)) t) =
      (Real.pi : ℂ) * ∫ t : ℝ, (poissonKernelUHP z₀ t : ℂ) *
        (hilbertTransform1D fL2 t - Complex.I * f t) := by
    rw [show -(Real.pi : ℂ) = (Real.pi : ℂ) * (-1) by ring, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (-hilbertTransform1D fL2) (Complex.I • fL2),
      Lp.coeFn_neg (hilbertTransform1D fL2), Lp.coeFn_smul Complex.I fL2,
      hf2.coeFn_toLp] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, h4]; ring
  exact hvec

private lemma eLpNorm_poissonConv_le {g : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hg2 : MemLp g 2 volume) (y : ℝ) (hy : 0 < y) :
    eLpNorm (fun x : ℝ ↦
      ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g t) p volume ≤
      eLpNorm g p volume := by
  by_cases hgp : MemLp g p volume; swap
  · rw [top_le_iff.mp (not_lt.mp (mt memLp_iff.mpr hgp))]; exact le_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set q : ℝ := p.toReal
  have hq1 : 1 < q := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  let h : ℝ → ℂ := fun x ↦
    ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g t
  have hh_meas : AEStronglyMeasurable h volume := by
    have h2 : MemLp h 2 volume := (poissonConv_memLp (hg2.toLp g) hy).ae_eq
      (.of_forall fun x ↦ integral_congr_ae (hg2.coeFn_toLp.mono fun t ht ↦ by dsimp; rw [ht]))
    exact h2.aestronglyMeasurable
  let K : ℝ → ℝ → ℝ≥0∞ := fun x t ↦
    ENNReal.ofReal (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t)
  have hK_int : ∀ x : ℝ, ∫⁻ t : ℝ, K x t = 1 := fun x ↦ by
    have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernelUHP him)
      (.of_forall fun t ↦ poissonKernelUHP_nonneg him t),
      integral_poissonKernelUHP him, ENNReal.ofReal_one]
  have hK_symm : ∀ x t : ℝ, K x t = K t x := fun x t ↦ by
    simp only [K, poissonKernelUHP_def, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.add_im, Complex.mul_im, zero_add]
    congr 3; ring
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦
      poissonKernelUHP ((p.1 : ℂ) + (y : ℂ) * Complex.I) p.2) := by
    simp only [poissonKernelUHP_def, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.mul_im, zero_add]
    exact continuous_const.mul (continuous_const.div
      (((continuous_fst.sub continuous_snd).pow 2).add continuous_const) fun p ↦ by positivity)
  have hpt : ∀ x : ℝ, ‖h x‖ₑ ^ q ≤ ∫⁻ t : ℝ, K x t * ‖g t‖ₑ ^ q := fun x ↦ by
    have him : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by simpa using hy
    have h1 : ‖h x‖ₑ ≤ ∫⁻ t : ℝ, K x t * ‖g t‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (poissonKernelUHP_nonneg him t)]
    have hKx_m : AEMeasurable (K x) volume :=
      (ENNReal.continuous_ofReal.comp
        (hK_cont.comp (continuous_const.prodMk continuous_id))).aemeasurable
    have hhold := ENNReal.lintegral_mul_norm_pow_le
      (f := fun t ↦ K x t * ‖g t‖ₑ ^ q) (g := K x)
      (hKx_m.mul (hgp.aestronglyMeasurable.eNorm.pow_const q)) hKx_m
      (by positivity : 0 ≤ 1 / q)
      (by have : 1 / q ≤ 1 := div_le_one_of_le₀ hq1.le hq_pos.le; linarith)
      (by ring : 1 / q + (1 - 1 / q) = 1)
    have hrew : (∫⁻ t : ℝ, K x t * ‖g t‖ₑ) =
        ∫⁻ t : ℝ, (K x t * ‖g t‖ₑ ^ q) ^ (1 / q) * (K x t) ^ (1 - 1 / q) := by
      refine lintegral_congr fun t ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one, mul_right_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
          (by have : 1 / q ≤ 1 := div_le_one_of_le₀ hq1.le hq_pos.le; linarith),
        add_sub_cancel, ENNReal.rpow_one]
    rw [hrew] at h1
    have h2 : ‖h x‖ₑ ≤ (∫⁻ t : ℝ, K x t * ‖g t‖ₑ ^ q) ^ (1 / q) :=
      (h1.trans hhold).trans_eq (by rw [hK_int x, ENNReal.one_rpow, mul_one])
    exact (ENNReal.rpow_le_rpow h2 hq_pos.le).trans_eq
      (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one])
  have hprod_m : AEMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 * ‖g p.2‖ₑ ^ q)
      (volume.prod volume) :=
    (ENNReal.continuous_ofReal.comp hK_cont).aemeasurable.mul
      (hgp.aestronglyMeasurable.comp_snd.eNorm.pow_const q)
  have hlint : ∫⁻ x : ℝ, ‖h x‖ₑ ^ q ≤ ∫⁻ t : ℝ, ‖g t‖ₑ ^ q := by
    calc ∫⁻ x : ℝ, ‖h x‖ₑ ^ q
        ≤ ∫⁻ x : ℝ, ∫⁻ t : ℝ, K x t * ‖g t‖ₑ ^ q := lintegral_mono hpt
      _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, K x t * ‖g t‖ₑ ^ q := lintegral_lintegral_swap hprod_m
      _ = ∫⁻ t : ℝ, (∫⁻ x : ℝ, K t x) * ‖g t‖ₑ ^ q := by
          refine lintegral_congr fun t ↦ ?_
          simp_rw [hK_symm _ t]
          exact lintegral_mul_const'' _ ((ENNReal.continuous_ofReal.comp
            (hK_cont.comp (continuous_const.prodMk continuous_id))).aemeasurable)
      _ = ∫⁻ t : ℝ, ‖g t‖ₑ ^ q := by simp_rw [hK_int, one_mul]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hh_meas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hgp.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow hlint (by positivity)

private lemma exists_scalar_uhpCauchyTransform_bound {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ u : ℝ → ℂ, Integrable u volume → MemLp u p volume →
      uhpHardyENorm p (uhpCauchyTransform u) ≤ C * eLpNorm u p volume := by
  obtain ⟨CH, hCH⟩ := MeasureTheory.exists_eLpNorm_hilbertTransform_le hp hp_top
  let C : ℝ≥0 := Real.pi.toNNReal * (CH + 1)
  have hC_coe : (C : ℝ≥0∞) = ENNReal.ofReal Real.pi * ((CH : ℝ≥0∞) + 1) := by
    simp [C, ENNReal.ofReal]
  refine ⟨C, fun u hu1 hup ↦ ?_⟩
  have hL2_case : ∀ f : ℝ → ℂ, Integrable f volume → MemLp f 2 volume → MemLp f p volume →
      ∀ y : ℝ, 0 < y →
        eLpNorm (fun x : ℝ ↦ uhpCauchyTransform f ((x : ℂ) + (y : ℂ) * Complex.I)) p volume ≤
          C * eLpNorm f p volume := by
    intro f hf1 hf2 hfp y hy
    let fL2 : Lp ℂ 2 (volume : Measure ℝ) := hf2.toLp f
    let g : ℝ → ℂ := fun t ↦ hilbertTransform1D fL2 t - Complex.I * f t
    have hg2 : MemLp g 2 volume :=
      (Lp.memLp (hilbertTransform1D fL2)).sub (hf2.const_mul Complex.I)
    have hriesz_p : eLpNorm (hilbertTransform1D fL2) p volume ≤ CH * eLpNorm f p volume := by
      rw [hilbertTransform1D_def, ← MeasureTheory.hilbertTransform_def]
      exact (hCH fL2).trans_eq (by rw [eLpNorm_congr_ae hf2.coeFn_toLp])
    have hg_p : eLpNorm g p volume ≤ ((CH : ℝ≥0∞) + 1) * eLpNorm f p volume := by
      have h1 : eLpNorm g p volume ≤
          eLpNorm (hilbertTransform1D fL2) p volume + eLpNorm (Complex.I • f) p volume :=
        eLpNorm_sub_le hp.le
      rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one, one_mul] at h1
      calc eLpNorm g p volume
          ≤ CH * eLpNorm f p volume + 1 * eLpNorm f p volume := by
            rw [one_mul]; exact h1.trans (by gcongr)
        _ = ((CH : ℝ≥0∞) + 1) * eLpNorm f p volume := by rw [← add_mul]
    have hrew : (fun x : ℝ ↦ uhpCauchyTransform f ((x : ℂ) + (y : ℂ) * Complex.I)) =
        (Real.pi : ℂ) • fun x : ℝ ↦
          ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * g t := by
      funext x
      exact uhpCauchyTransform_eq_poissonIntegral_riesz1D hf1 hf2 hy
    rw [hrew, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, hC_coe, mul_assoc]
    have hconv := (eLpNorm_poissonConv_le hp hp_top hg2 y hy).trans hg_p
    gcongr
  rw [uhpHardyENorm_le_iff]
  intro y hy
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set q : ℝ := p.toReal
  have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hp_top
  let u' : ℝ → ℂ := hu1.aestronglyMeasurable.mk u
  have hu'_ae : u =ᵐ[volume] u' := hu1.aestronglyMeasurable.ae_eq_mk
  have hu'_sm : StronglyMeasurable u' := hu1.aestronglyMeasurable.stronglyMeasurable_mk
  have hu'1 : Integrable u' volume := hu1.congr hu'_ae
  have hu'p : MemLp u' p volume := hup.ae_eq hu'_ae
  have hcauchy_eq : ∀ z : ℂ, uhpCauchyTransform u z = uhpCauchyTransform u' z := fun z ↦
    integral_congr_ae (hu'_ae.mono fun t ht ↦ by dsimp only; rw [ht])
  let S : ℕ → Set ℝ := fun n ↦ {t : ℝ | ‖u' t‖ ≤ (n : ℝ)}
  have hS_m : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    measurableSet_le hu'_sm.norm.measurable measurable_const
  let un : ℕ → ℝ → ℂ := fun n ↦ (S n).indicator u'
  have hun1 : ∀ n : ℕ, Integrable (un n) volume := fun n ↦ hu'1.indicator (hS_m n)
  have hcont_slice : ∀ {v : ℝ → ℂ}, Integrable v volume →
      Continuous (fun x : ℝ ↦ uhpCauchyTransform v ((x : ℂ) + (y : ℂ) * Complex.I)) := fun hv ↦
    (differentiableOn_uhpCauchyTransform hv).continuousOn.comp_continuous
      (Complex.continuous_ofReal.add continuous_const) fun x ↦ by simpa using hy
  have hun2 : ∀ n : ℕ, MemLp (un n) 2 volume := fun n ↦ by
    have hsm : AEStronglyMeasurable (un n) volume :=
      (hu'_sm.indicator (hS_m n)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hsm]
    refine (hu'1.norm.const_mul (n : ℝ)).mono' (hsm.norm.pow 2) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases ht : t ∈ S n
    · simp only [un, indicator_of_mem ht, sq]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · simp only [un, indicator_of_notMem ht, norm_zero, sq, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
  have hunp_le : ∀ n : ℕ, eLpNorm (un n) p volume ≤ eLpNorm u p volume := fun n ↦
    (eLpNorm_mono (hu'_sm.indicator (hS_m n)).aestronglyMeasurable
      fun t ↦ norm_indicator_le_norm_self u' t).trans_eq (eLpNorm_congr_ae hu'_ae.symm)
  have hun_slice : ∀ n : ℕ,
      ∫⁻ x : ℝ, ‖uhpCauchyTransform (un n) ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ q ≤
        (C * eLpNorm u p volume) ^ q := fun n ↦ by
    have hle := (hL2_case (un n) (hun1 n) (hun2 n)
      ((hunp_le n).trans_lt hup) y hy).trans (mul_le_mul_of_nonneg_left (hunp_le n) zero_le)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (hcont_slice (hun1 n)).aestronglyMeasurable] at hle
    have hrpow := ENNReal.rpow_le_rpow hle hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at hrpow
  have hpt_lim : ∀ x : ℝ,
      Tendsto (fun n : ℕ ↦ uhpCauchyTransform (un n) ((x : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (uhpCauchyTransform u ((x : ℂ) + (y : ℂ) * Complex.I))) := fun x ↦ by
    rw [hcauchy_eq]
    set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    have hz : 0 < z.im := by simpa [z] using hy
    have hcont_z : Continuous (fun lam : ℝ ↦ (z - (lam : ℂ))⁻¹) :=
      (continuous_const.sub Complex.continuous_ofReal).inv₀ (sub_ofReal_ne_zero_of_im_pos hz)
    refine tendsto_integral_of_dominated_convergence (fun lam ↦ y⁻¹ * ‖u' lam‖)
      (fun n ↦ hcont_z.aestronglyMeasurable.smul
        (hu'_sm.indicator (hS_m n)).aestronglyMeasurable)
      (hu'1.norm.const_mul y⁻¹)
      (fun n ↦ .of_forall fun lam ↦ ?_) (.of_forall fun lam ↦ ?_)
    · rw [norm_smul, norm_inv]
      exact mul_le_mul (inv_anti₀ hy (by simpa [z] using im_le_norm_sub_ofReal hz lam))
        (norm_indicator_le_norm_self u' lam) (norm_nonneg _) (inv_nonneg.mpr hy.le)
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖u' lam‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hmem : lam ∈ S n := hN.trans (by exact_mod_cast hn)
      simp [un, hmem]
  have hfatou : ∫⁻ x : ℝ, ‖uhpCauchyTransform u ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ q ≤
      (C * eLpNorm u p volume) ^ q := by
    have heq_liminf : ∀ x : ℝ,
        ‖uhpCauchyTransform u ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ q =
          liminf (fun n : ℕ ↦
            ‖uhpCauchyTransform (un n) ((x : ℂ) + (y : ℂ) * Complex.I)‖ₑ ^ q) atTop := fun x ↦ by
      have hcont : Continuous (fun w : ℂ ↦ ‖w‖ₑ ^ q) :=
        ENNReal.continuous_rpow_const.comp
          ((ENNReal.continuous_ofReal.comp continuous_norm).congr fun w ↦ ofReal_norm w)
      exact ((hcont.tendsto _).comp (hpt_lim x)).liminf_eq.symm
    simp_rw [heq_liminf]
    exact (lintegral_liminf_le fun n ↦ (hcont_slice (hun1 n)).measurable.eNorm.pow_const q).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall hun_slice))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hcont_slice hu1).aestronglyMeasurable]
  exact (ENNReal.rpow_le_rpow hfatou (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Vector-valued M. Riesz Cauchy-transform Hardy bound** (`ℝ≥0∞` form): on any
finite-dimensional complex normed space $E$ and for every $1 < p < \infty$, there exists
$C > 0$ such that for all $w \in L^1(\mathbb{R}; E) \cap L^p(\mathbb{R}; E)$,
`uhpCauchyTransform w` belongs to $H^p_+(\mathbb{H}_+; E)$ with
`uhpHardyENorm p (uhpCauchyTransform w) ≤ C * eLpNorm w p volume`. -/
theorem exists_uhpHardyENorm_uhpCauchyTransform_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ w : ℝ → E, Integrable w volume → MemLp w p volume →
      MemUHPHardy p (uhpCauchyTransform w) ∧
        uhpHardyENorm p (uhpCauchyTransform w) ≤ C * eLpNorm w p volume := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨Cs, hCs⟩ := exists_scalar_uhpCauchyTransform_bound hp hp_top
  let b := Module.finBasis ℂ E
  let φ : Fin (Module.finrank ℂ E) → (E →L[ℂ] ℂ) := fun i ↦ (b.coord i).toContinuousLinearMap
  let C : ℝ≥0 := 1 + ∑ i : Fin (Module.finrank ℂ E), ‖b i‖₊ * Cs * ‖φ i‖₊
  have hC_pos : 0 < C := by
    dsimp [C]; exact add_pos_of_pos_of_nonneg zero_lt_one zero_le
  refine ⟨C, hC_pos, fun w hw1 hwp ↦ ?_⟩
  have hbound : uhpHardyENorm p (uhpCauchyTransform w) ≤ C * eLpNorm w p volume := by
    have hrepr : Set.EqOn (uhpCauchyTransform w)
        (fun z ↦ ∑ i : Fin (Module.finrank ℂ E),
          uhpCauchyTransform (fun lam ↦ φ i (w lam)) z • b i)
        UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
      simp_rw [uhpCauchyTransform_comp_continuousLinearMap (φ _) hw1 hz]
      exact (b.sum_repr (uhpCauchyTransform w z)).symm
    rw [uhpHardyENorm_congr_uhp hrepr]
    refine (uhpHardyENorm_finsetSum_le hp.le Finset.univ _).trans ?_
    have hterm : ∀ i : Fin (Module.finrank ℂ E),
        uhpHardyENorm p (fun z ↦ uhpCauchyTransform (fun lam ↦ φ i (w lam)) z • b i) ≤
          (‖b i‖₊ * Cs * ‖φ i‖₊ : ℝ≥0) * eLpNorm w p volume := fun i ↦ by
      have hL : ‖((ContinuousLinearMap.id ℂ ℂ).smulRight (b i))‖ₑ ≤ ‖b i‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_)
        intro c; simp [norm_smul, mul_comm]
      have h1 : uhpHardyENorm p (fun z ↦ uhpCauchyTransform (fun lam ↦ φ i (w lam)) z • b i) ≤
          ‖b i‖ₑ * uhpHardyENorm p (uhpCauchyTransform (fun lam ↦ φ i (w lam))) := by
        refine (uhpHardyENorm_comp_continuousLinearMap_le
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)) p
          (uhpCauchyTransform (fun lam ↦ φ i (w lam)))).trans ?_
        gcongr
      have hφ1 : Integrable (fun lam ↦ φ i (w lam)) volume := (φ i).integrable_comp hw1
      have hφp_le : eLpNorm (fun lam ↦ φ i (w lam)) p volume ≤ ‖φ i‖ₑ * eLpNorm w p volume :=
        eLpNorm_comp_continuousLinearMap_le (φ i) w p volume
      have hφp : MemLp (fun lam ↦ φ i (w lam)) p volume :=
        hφp_le.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hwp)
      calc uhpHardyENorm p (fun z ↦ uhpCauchyTransform (fun lam ↦ φ i (w lam)) z • b i)
          ≤ ‖b i‖ₑ * ((Cs : ℝ≥0∞) * eLpNorm (fun lam ↦ φ i (w lam)) p volume) :=
            h1.trans (by have h := hCs _ hφ1 hφp; gcongr)
        _ ≤ ‖b i‖ₑ * ((Cs : ℝ≥0∞) * (‖φ i‖ₑ * eLpNorm w p volume)) := by gcongr
        _ = (‖b i‖₊ * Cs * ‖φ i‖₊ : ℝ≥0) * eLpNorm w p volume := by
            push_cast; simp only [eNorm_eq_nnNorm]; ring
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [← Finset.sum_mul]
    have hsum_le : (∑ i : Fin (Module.finrank ℂ E),
        ((‖b i‖₊ * Cs * ‖φ i‖₊ : ℝ≥0) : ℝ≥0∞)) ≤ (C : ℝ≥0∞) := by
      dsimp [C]; push_cast; exact le_add_self
    gcongr
  exact ⟨⟨differentiableOn_uhpCauchyTransform hw1,
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hwp)⟩, hbound⟩

/-- **Hardy placement of the vector-valued Cauchy transform**: if $E$ is finite-dimensional over
$\mathbb{C}$, $1 < p \le p_0 < \infty$, and $w \in L^1(\mathbb{R}; E) \cap L^{p_0}(\mathbb{R}; E)$,
then `uhpCauchyTransform w` belongs to $H^p_+(\mathbb{H}_+; E)$. -/
theorem memUHPHardy_uhpCauchyTransform {w : ℝ → E} {p p₀ : ℝ≥0∞}
    (hp : 1 < p) (hpp₀ : p ≤ p₀) (hp₀_top : p₀ ≠ ⊤)
    (hw1 : Integrable w volume) (hwp₀ : MemLp w p₀ volume) :
    MemUHPHardy p (uhpCauchyTransform w) := by
  have hp_top : p ≠ ⊤ := (hpp₀.trans_lt hp₀_top.lt_top).ne
  have hwp : MemLp w p volume := memLp_of_integrable_of_memLp hw1 hwp₀ hp.le hpp₀
  obtain ⟨_, _, hC⟩ := exists_uhpHardyENorm_uhpCauchyTransform_le (E := E) hp hp_top
  exact (hC w hw1 hwp).1

/-- **Real-norm M. Riesz Cauchy-transform Hardy bound**: for $E$ finite-dimensional over
$\mathbb{C}$ and $1 < p \le p_0 < \infty$, there exists $C > 0$ depending only on $E$ and $p$ such
that for every $w \in L^1(\mathbb{R}; E) \cap L^{p_0}(\mathbb{R}; E)$,
`uhpHardyNorm p (uhpCauchyTransform w) ≤ C * (eLpNorm w p volume).toReal`. -/
theorem exists_uhpHardyNorm_uhpCauchyTransform_le {p p₀ : ℝ≥0∞}
    (hp : 1 < p) (hpp₀ : p ≤ p₀) (hp₀_top : p₀ ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ → E, Integrable w volume → MemLp w p₀ volume →
      uhpHardyNorm p (uhpCauchyTransform w) ≤ C * (eLpNorm w p volume).toReal := by
  have hp_top : p ≠ ⊤ := (hpp₀.trans_lt hp₀_top.lt_top).ne
  obtain ⟨C, hC_pos, hC⟩ := exists_uhpHardyENorm_uhpCauchyTransform_le (E := E) hp hp_top
  refine ⟨(C : ℝ), NNReal.coe_pos.mpr hC_pos, fun w hw1 hwp₀ ↦ ?_⟩
  have hwp : MemLp w p volume := memLp_of_integrable_of_memLp hw1 hwp₀ hp.le hpp₀
  have hle := (hC w hw1 hwp).2
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hwp.ne) hle
  rwa [← uhpHardyNorm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] at htr

end CauchyHardyPlacement

/-! ### 4. Benchmark Positive and Negative Witnesses -/

section Benchmarks

private lemma add_I_ne_zero_of_uhp {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    z + Complex.I ≠ 0 := fun h ↦ by
  have him : 0 < z.im := hz
  have h1 := congrArg Complex.im h; simp at h1; linarith

private lemma one_add_sq_le_norm_sq_add_I {x y : ℝ} (hy : 0 < y) :
    1 + x ^ 2 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  nlinarith

/-- Positive witness: $z \mapsto (z + i)^{-1}$ belongs to $H^p_+(\mathbb{H}_+; \mathbb{C})$ for
every $1 < p \le \infty$. -/
theorem memUHPHardy_inv_add_I {p : ℝ≥0∞} (hp : 1 < p) :
    MemUHPHardy p (fun z : ℂ ↦ (z + Complex.I)⁻¹) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z + Complex.I)⁻¹)
      UpperHalfPlane.upperHalfPlaneSet :=
    (differentiableOn_id.add (differentiableOn_const Complex.I)).inv fun z hz ↦
      add_I_ne_zero_of_uhp hz
  refine ⟨hdiff, ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine (uhpHardyENorm_le_iff.mpr fun y hy ↦ ?_).trans_lt ENNReal.one_lt_top
    have hcont : Continuous (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I)⁻¹) :=
      ((Complex.continuous_ofReal.add continuous_const).add continuous_const).inv₀ fun x ↦
        add_I_ne_zero_of_uhp (by simpa using hy)
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    rw [← ofReal_norm, norm_inv]
    refine ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ ?_)
    have hsq := one_add_sq_le_norm_sq_add_I (x := x) hy
    nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I), sq_nonneg x]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    set q : ℝ := p.toReal
    have hq1 : 1 < q := by
      rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top]
    let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ (-(q / 2))
    have hg_int : Integrable g volume := by
      have hg_cont : Continuous g :=
        Continuous.rpow_const (continuous_const.add (continuous_pow 2)) fun x ↦
          Or.inl (by positivity)
      have hIcc : IntegrableOn g (Set.Icc (-1) 1) volume := hg_cont.integrableOn_Icc
      have hIoi : IntegrableOn g (Set.Ioi (1 : ℝ)) volume := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -q < -1) zero_lt_one).mono'
          hg_cont.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := mem_Ioi.mp hx
        have hx_pos : 0 < x := zero_lt_one.trans hx1
        dsimp [g]
        rw [abs_of_nonneg (by positivity)]
        calc (1 + x ^ 2) ^ (-(q / 2))
            ≤ (x ^ 2) ^ (-(q / 2)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) (by linarith) (by linarith)
          _ = x ^ (-q) := by
              rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]; congr 1; ring
      have hIio : IntegrableOn g (Set.Iio (-1 : ℝ)) volume := by
        have hneg : IntegrableOn (fun x : ℝ ↦ g (-x)) (Set.Iio (-1 : ℝ)) volume := by
          simpa using hIoi.comp_neg
        exact hneg.congr_fun (fun x _ ↦ by dsimp [g]; ring_nf) measurableSet_Iio
      have huniv : (Set.univ : Set ℝ) = Set.Iio (-1) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 := by
        ext x; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
        rcases lt_or_ge x (-1) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt x 1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr h2
      rw [← integrableOn_univ, huniv]
      exact (hIio.union hIcc).union hIoi
    let M : ℝ≥0∞ := (∫⁻ x : ℝ, ENNReal.ofReal (g x)) ^ (1 / q)
    have hM_lt : M < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by rw [← ofReal_integral_eq_lintegral_ofReal hg_int
              (.of_forall fun x ↦ Real.rpow_nonneg (by positivity) _)]
            exact ENNReal.ofReal_ne_top)
    refine (uhpHardyENorm_le_iff.mpr fun y hy ↦ ?_).trans_lt hM_lt
    have hcont : Continuous (fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I)⁻¹) :=
      ((Complex.continuous_ofReal.add continuous_const).add continuous_const).inv₀ fun x ↦
        add_I_ne_zero_of_uhp (by simpa using hy)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcont.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)
    rw [← ofReal_norm, norm_inv]
    change ENNReal.ofReal (‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖⁻¹) ^ q ≤ _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := one_add_sq_le_norm_sq_add_I (x := x) hy
    have hn_pos : 0 < ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖ :=
      norm_pos_iff.mpr (add_I_ne_zero_of_uhp (by simpa using hy))
    dsimp [g]
    calc (‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖⁻¹) ^ q
        = (‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖ ^ 2) ^ (-(q / 2)) := by
          rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
      _ ≤ (1 + x ^ 2) ^ (-(q / 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

/-- Endpoint sharpness ($p = 1$): $z \mapsto (z + i)^{-1}$ does NOT belong to
$H^1_+(\mathbb{H}_+; \mathbb{C})$. -/
theorem not_memUHPHardy_one_inv_add_I :
    ¬ MemUHPHardy 1 (fun z : ℂ ↦ (z + Complex.I)⁻¹) := by
  intro h
  have hslice := h.memLp_slice (y := 1) zero_lt_one
  have hcont : Continuous (fun x : ℝ ↦ ((x : ℂ) + (1 : ℂ) * Complex.I + Complex.I)⁻¹) :=
    ((Complex.continuous_ofReal.add continuous_const).add continuous_const).inv₀ fun x ↦
      add_I_ne_zero_of_uhp (by simp)
  have hint : IntegrableOn (fun x : ℝ ↦ ‖((x : ℂ) + (1 : ℂ) * Complex.I + Complex.I)⁻¹‖)
      (Set.Ioi (2 : ℝ)) volume :=
    ((memLp_one_iff_integrable.mp hslice).norm).integrableOn
  have hinv_int : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ (-1 : ℝ))
      (Set.Ioi (2 : ℝ)) volume := by
    refine hint.mono'
      (measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx2 : 2 < x := mem_Ioi.mp hx
    have hx_pos : 0 < x := by linarith
    have hnorm_le : ‖(x : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖ ≤ 2 * x := by
      calc ‖(x : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖
          = ‖(x : ℂ) + 2 * Complex.I‖ := by congr 1; ring
        _ ≤ ‖(x : ℂ)‖ + ‖(2 : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = x + 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le, norm_mul, Complex.norm_ofNat,
              Complex.norm_I, mul_one]
        _ ≤ 2 * x := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, norm_inv]
    calc (1 / 2 : ℝ) * x⁻¹ = (2 * x)⁻¹ := by ring
      _ ≤ ‖(x : ℂ) + (1 : ℂ) * Complex.I + Complex.I‖⁻¹ :=
          inv_anti₀ (norm_pos_iff.mpr (add_I_ne_zero_of_uhp (by simp))) hnorm_le
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Set.Ioi (2 : ℝ)) volume :=
    IntegrableOn.congr_fun (hinv_int.const_mul 2) (fun x _ ↦ by ring) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (le_refl (-1 : ℝ)) hpow

/-- Positive $H^1_+$ witness: $z \mapsto (z + i)^{-2}$ belongs to
$H^1_+(\mathbb{H}_+; \mathbb{C})$. -/
theorem memUHPHardy_one_inv_add_I_sq :
    MemUHPHardy 1 (fun z : ℂ ↦ ((z + Complex.I) ^ 2)⁻¹) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ((z + Complex.I) ^ 2)⁻¹)
      UpperHalfPlane.upperHalfPlaneSet :=
    ((differentiableOn_id.add (differentiableOn_const Complex.I)).pow 2).inv fun z hz ↦
      pow_ne_zero 2 (add_I_ne_zero_of_uhp hz)
  refine ⟨hdiff, (uhpHardyENorm_le_iff.mpr fun y hy ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := Real.pi))⟩
  have hcont : Continuous (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * Complex.I + Complex.I) ^ 2)⁻¹) :=
    (((Complex.continuous_ofReal.add continuous_const).add continuous_const).pow 2).inv₀ fun x ↦
      pow_ne_zero 2 (add_I_ne_zero_of_uhp (by simpa using hy))
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
    ← integral_univ_inv_one_add_sq,
    ofReal_integral_eq_lintegral_ofReal integrable_inv_one_add_sq
      (.of_forall fun x ↦ by positivity)]
  refine lintegral_mono fun x ↦ ?_
  rw [← ofReal_norm, norm_inv, norm_pow]
  exact ENNReal.ofReal_le_ofReal
    (inv_anti₀ (by positivity) (one_add_sq_le_norm_sq_add_I (x := x) hy))

/-- Negative UHP-pole witness: $z \mapsto (z - i)^{-1}$ does NOT belong to
$H^p_+(\mathbb{H}_+; \mathbb{C})$ for any $p \in [0, \infty]$. -/
theorem not_memUHPHardy_inv_sub_I (p : ℝ≥0∞) :
    ¬ MemUHPHardy p (fun z : ℂ ↦ (z - Complex.I)⁻¹) := by
  intro h
  have hI : Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet]
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - Complex.I)⁻¹) Complex.I :=
    (h.differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hI)).continuousAt
  let zn : ℕ → ℂ := fun n ↦ Complex.I + (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹
  have hzn : Tendsto zn atTop (𝓝 Complex.I) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hC : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    simpa [zn] using hC.const_add Complex.I
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖(zn n - Complex.I)⁻¹‖) atTop (𝓝 0) := by
    simpa using (hcont.tendsto.comp hzn).norm
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖(zn n - Complex.I)⁻¹‖ := fun n ↦ by
    dsimp [zn]
    rw [add_sub_cancel_left, inv_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim0 (.of_forall hge1)
  linarith

end Benchmarks

end Complex
