module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Topology.Order.Cadlag

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Compactified Extended-Real Càdlàg Space $D([-\infty, \infty])$ and Conditional Weak Convergence

This module constructs the Banach space `ProbabilityTheory.CadlagEReal` of real-valued càdlàg
functions on the two-point compactification $[-\infty, \infty]$ (`EReal`) with the uniform norm,
together with conditional weak convergence in probability (`ProbabilityTheory.TendstoInProbDist`),
non-separable Slutsky perturbation, and finite-product Portmanteau outer-integral transfer.

## Main declarations

- `ProbabilityTheory.IsCadlagEReal`, `ProbabilityTheory.isCadlagEReal_def`,
  `ProbabilityTheory.isCadlagEReal_iff`, `ProbabilityTheory.isCadlagEReal_iff_isCadlag`,
  `ProbabilityTheory.IsCadlagEReal.bddAbove_range_abs`,
  `ProbabilityTheory.isCadlagEReal_indicatorIic`,
  `ProbabilityTheory.not_isCadlagEReal_indicatorIoi_zero`
- `ProbabilityTheory.CadlagEReal` (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`,
  `BorelSpace`, `Nontrivial`), `ProbabilityTheory.CadlagEReal.const`,
  `ProbabilityTheory.CadlagEReal.indicatorIic`, `ProbabilityTheory.CadlagEReal.ofMonoBounded`,
  `ProbabilityTheory.CadlagEReal.leftLim`, `ProbabilityTheory.CadlagEReal.tendsto_leftLim`,
  `ProbabilityTheory.CadlagEReal.leftLim_le_apply`,
  `ProbabilityTheory.CadlagEReal.lipschitzWith_smul_line`,
  `ProbabilityTheory.CadlagEReal.continuous_smul_line`,
  `ProbabilityTheory.CadlagEReal.measurable_smul_line`
- `ProbabilityTheory.TendstoInProbDist`, `ProbabilityTheory.tendstoInProbDist_def`,
  `ProbabilityTheory.tendstoInProbDist_iff`, `ProbabilityTheory.tendstoInProbDist_const`,
  `ProbabilityTheory.tendstoInProbDist_dirac_real`,
  `ProbabilityTheory.not_tendstoInProbDist_dirac_real`,
  `ProbabilityTheory.TendstoInProbDist.map_continuous`, `ProbabilityTheory.TendstoInProbDist.pi`
- `ProbabilityTheory.exists_subseq_ae_tendsto_of_tendstoInMeasure`,
  `ProbabilityTheory.exists_subseq_ae_tendsto_forall_of_tendstoInMeasure`
- `ProbabilityTheory.tendsto_map_add_of_tendsto_prob_norm_gt`,
  `ProbabilityTheory.tendstoInProbDist_add_of_tendstoInMeasure_prob_norm_gt`
- `ProbabilityTheory.tendsto_pi_prob_gt_of_tendsto_add`,
  `ProbabilityTheory.tendsto_integral_pi_prob_gt_of_tendstoInProbDist_add`
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section IsCadlagEReal

/-- A function $f : [-\infty, \infty] \to \mathbb{R}$ is càdlàg on the extended real line if it
is right-continuous at every $x \in [-\infty, \infty)$ and admits a finite left limit at every
$x \in (-\infty, \infty]$. -/
def IsCadlagEReal (f : EReal → ℝ) : Prop :=
  (∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) ∧
    (∀ x : EReal, x ≠ ⊥ → ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L))

lemma isCadlagEReal_def (f : EReal → ℝ) :
    IsCadlagEReal f ↔
      (∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) ∧
        (∀ x : EReal, x ≠ ⊥ → ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L)) :=
  Iff.rfl

@[simp, grind =]
lemma isCadlagEReal_iff (f : EReal → ℝ) :
    IsCadlagEReal f ↔
      (∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) ∧
        (∀ x : EReal, x ≠ ⊥ → ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L)) :=
  Iff.rfl

/-- Right-continuity of an extended-real càdlàg function at any $x \neq \infty$. -/
lemma IsCadlagEReal.tendsto_nhdsGT {f : EReal → ℝ} (hf : IsCadlagEReal f) {x : EReal}
    (hx : x ≠ ⊤) :
    Tendsto f (𝓝[>] x) (𝓝 (f x)) :=
  hf.1 x hx

/-- Existence of a finite left limit of an extended-real càdlàg function at any $x \neq -\infty$. -/
lemma IsCadlagEReal.exists_tendsto_nhdsLT {f : EReal → ℝ} (hf : IsCadlagEReal f) {x : EReal}
    (hx : x ≠ ⊥) :
    ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L) :=
  hf.2 x hx

private lemma nhdsLT_neBot_ereal {x : EReal} (hx : x ≠ ⊥) : (𝓝[<] x).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hmem : (∅ : Set EReal) ∈ 𝓝[<] x := by rw [hbot]; trivial
  rcases (mem_nhdsLT_iff_exists_Ioo_subset' (bot_lt_iff_ne_bot.mpr hx)).mp hmem with ⟨a, hax, ha⟩
  obtain ⟨y, hay, hyx⟩ := exists_between (mem_Iio.mp hax)
  exact ha ⟨hay, hyx⟩

/-- Equivalence between `IsCadlagEReal` and Mathlib's order-theoretic `IsCadlag` on `EReal`. -/
lemma isCadlagEReal_iff_isCadlag (f : EReal → ℝ) : IsCadlagEReal f ↔ IsCadlag f := by
  constructor
  · intro hf
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · by_cases hx : x = ⊤
      · subst hx; change Tendsto f (𝓝[>] (⊤ : EReal)) (𝓝 (f ⊤)); simp [nhdsWithin]
      · exact hf.tendsto_nhdsGT hx
    · by_cases hx : x = ⊥
      · subst hx; exact ⟨f ⊥, by simp [nhdsWithin]⟩
      · exact hf.exists_tendsto_nhdsLT hx
  · intro hf
    exact ⟨fun x _ ↦ hf.isRightContinuous x, fun x _ ↦ hf.tendsto_nhdsLT x⟩

/-- Every càdlàg function on $[-\infty, \infty]$ is uniformly bounded, by compactness of `EReal`. -/
lemma IsCadlagEReal.exists_abs_le {f : EReal → ℝ} (hf : IsCadlagEReal f) :
    ∃ B : ℝ, ∀ x : EReal, |f x| ≤ B := by
  have hbdd : Bornology.IsBounded (f '' Set.univ) :=
    isBounded_image_of_isCadlag_of_isCompact ((isCadlagEReal_iff_isCadlag f).mp hf) isCompact_univ
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd with ⟨B, hB⟩
  exact ⟨B, fun x ↦ by simpa [Real.dist_eq] using hB ⟨x, mem_univ x, rfl⟩⟩

/-- The range of $x \mapsto |f(x)|$ is bounded above for every càdlàg function
$f : [-\infty, \infty] \to \mathbb{R}$. -/
lemma IsCadlagEReal.bddAbove_range_abs {f : EReal → ℝ} (hf : IsCadlagEReal f) :
    BddAbove (Set.range fun x : EReal ↦ |f x|) := by
  rcases hf.exists_abs_le with ⟨B, hB⟩
  exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩

/-- Every constant function on $[-\infty, \infty]$ is càdlàg. -/
lemma isCadlagEReal_const (c : ℝ) : IsCadlagEReal (fun _ : EReal ↦ c) :=
  (isCadlagEReal_iff_isCadlag _).mpr (IsCadlag.const (X := EReal) (c := c))

/-- Every continuous function on $[-\infty, \infty]$ is càdlàg. -/
lemma Continuous.isCadlagEReal {f : EReal → ℝ} (hf : Continuous f) : IsCadlagEReal f :=
  (isCadlagEReal_iff_isCadlag f).mpr hf.isCadlag

/-- Post-composition of a càdlàg function on $[-\infty, \infty]$ with a continuous map is càdlàg. -/
lemma IsCadlagEReal.continuous_comp {f : EReal → ℝ} {g : ℝ → ℝ}
    (hf : IsCadlagEReal f) (hg : Continuous g) :
    IsCadlagEReal (g ∘ f) :=
  (isCadlagEReal_iff_isCadlag _).mpr (((isCadlagEReal_iff_isCadlag f).mp hf).continuous_comp hg)

/-- The pointwise sum of two càdlàg functions on $[-\infty, \infty]$ is càdlàg. -/
lemma IsCadlagEReal.add {f g : EReal → ℝ} (hf : IsCadlagEReal f) (hg : IsCadlagEReal g) :
    IsCadlagEReal (f + g) :=
  (isCadlagEReal_iff_isCadlag _).mpr
    (((isCadlagEReal_iff_isCadlag f).mp hf).add ((isCadlagEReal_iff_isCadlag g).mp hg))

/-- The negation of a càdlàg function on $[-\infty, \infty]$ is càdlàg. -/
lemma IsCadlagEReal.neg {f : EReal → ℝ} (hf : IsCadlagEReal f) : IsCadlagEReal (-f) :=
  hf.continuous_comp continuous_neg

/-- The pointwise difference of two càdlàg functions on $[-\infty, \infty]$ is càdlàg. -/
lemma IsCadlagEReal.sub {f g : EReal → ℝ} (hf : IsCadlagEReal f) (hg : IsCadlagEReal g) :
    IsCadlagEReal (f - g) :=
  (isCadlagEReal_iff_isCadlag _).mpr
    (((isCadlagEReal_iff_isCadlag f).mp hf).sub ((isCadlagEReal_iff_isCadlag g).mp hg))

/-- A scalar multiple of a càdlàg function on $[-\infty, \infty]$ is càdlàg. -/
lemma IsCadlagEReal.smul {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ]
    (c : R) {f : EReal → ℝ} (hf : IsCadlagEReal f) :
    IsCadlagEReal (c • f) :=
  (isCadlagEReal_iff_isCadlag _).mpr (((isCadlagEReal_iff_isCadlag f).mp hf).const_smul c)

/-- The absolute value of a càdlàg function on $[-\infty, \infty]$ is càdlàg. -/
lemma IsCadlagEReal.abs {f : EReal → ℝ} (hf : IsCadlagEReal f) :
    IsCadlagEReal (fun x ↦ |f x|) :=
  hf.continuous_comp continuous_abs

/-- Every monotone right-continuous function $f : [-\infty, \infty] \to \mathbb{R}$ is càdlàg. -/
lemma isCadlagEReal_of_monotone {f : EReal → ℝ} (hmono : Monotone f)
    (hrc : ∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) :
    IsCadlagEReal f :=
  ⟨hrc, fun x _ ↦ ⟨_, hmono.tendsto_nhdsLT x⟩⟩

/-- Positive non-vacuity witness: for every $a \in \mathbb{R}$, the step indicator
$x \mapsto \mathbf{1}_{[a, \infty]}(x)$ is càdlàg on $[-\infty, \infty]$. -/
theorem isCadlagEReal_indicatorIic (a : ℝ) :
    IsCadlagEReal (fun x : EReal ↦ if (a : EReal) ≤ x then (1 : ℝ) else 0) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · by_cases hx : (a : EReal) ≤ x
    · simp only [hx, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [le_trans hx (le_of_lt (mem_Ioi.mp hy)), ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (not_le.mp hx))] with y hy
      simp only [not_le_of_gt (mem_Iio.mp hy), ↓reduceIte]
  · by_cases hx : (a : EReal) < x
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx)] with y hy
      simp only [le_of_lt (mem_Ioi.mp hy), ↓reduceIte]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [not_le_of_gt (lt_of_lt_of_le (mem_Iio.mp hy) (not_lt.mp hx)), ↓reduceIte]

/-- Negative non-tautology witness: the strict-right step indicator
$x \mapsto \mathbf{1}_{(0, \infty]}(x)$ is not càdlàg because it fails right-continuity at $0$. -/
theorem not_isCadlagEReal_indicatorIoi_zero :
    ¬ IsCadlagEReal (fun x : EReal ↦ if (0 : EReal) < x then (1 : ℝ) else 0) := by
  intro hf
  have hgt := hf.tendsto_nhdsGT (x := (0 : EReal)) (EReal.coe_ne_top 0)
  have hconst : Tendsto (fun x : EReal ↦ if (0 : EReal) < x then (1 : ℝ) else 0)
      (𝓝[>] (0 : EReal)) (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [mem_Ioi.mp hy]
  have hne : (𝓝[>] (0 : EReal)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hmem : (∅ : Set EReal) ∈ 𝓝[>] (0 : EReal) := by rw [hbot]; trivial
    rcases (mem_nhdsGT_iff_exists_Ioo_subset' (EReal.coe_lt_top 0)).mp hmem with ⟨b, h0b, hb⟩
    obtain ⟨y, h0y, hyb⟩ := exists_between (mem_Ioi.mp h0b)
    exact hb ⟨h0y, hyb⟩
  have heq := tendsto_nhds_unique hgt hconst
  simp at heq

end IsCadlagEReal

section CadlagEReal

/-- The Banach space $D([-\infty, \infty])$ of real-valued càdlàg functions on the compactified
extended real line $[-\infty, \infty]$, equipped with the uniform norm. -/
structure CadlagEReal where
  /-- The underlying function $[-\infty, \infty] \to \mathbb{R}$. -/
  toFun : EReal → ℝ
  /-- Proof that `toFun` is càdlàg on $[-\infty, \infty]$. -/
  isCadlag' : IsCadlagEReal toFun

namespace CadlagEReal

/-- Coercion of an element of `CadlagEReal` to a function `EReal → ℝ`. -/
instance instFunLike : FunLike CadlagEReal EReal ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =]
lemma mk_apply (f : EReal → ℝ) (hf : IsCadlagEReal f) (x : EReal) :
    (⟨f, hf⟩ : CadlagEReal) x = f x := rfl

/-- Two elements of `CadlagEReal` are equal if they agree pointwise on $[-\infty, \infty]$. -/
@[ext]
lemma ext {f g : CadlagEReal} (h : ∀ x : EReal, f x = g x) : f = g := DFunLike.ext f g h

/-- Every element of `CadlagEReal` satisfies `IsCadlagEReal`. -/
lemma isCadlag (f : CadlagEReal) : IsCadlagEReal f := f.isCadlag'

/-- The range of $x \mapsto |f(x)|$ is bounded above for every $f \in D([-\infty, \infty])$. -/
lemma bddAbove_range_abs (f : CadlagEReal) : BddAbove (Set.range fun x : EReal ↦ |f x|) :=
  f.isCadlag.bddAbove_range_abs

/-- Constant càdlàg function on $[-\infty, \infty]$. -/
def const (c : ℝ) : CadlagEReal := ⟨fun _ ↦ c, isCadlagEReal_const c⟩

@[simp, grind =]
lemma const_apply (c : ℝ) (x : EReal) : const c x = c := rfl

/-- Right-continuous indicator $x \mapsto \mathbf{1}_{[a, \infty]}(x)$ (representing
$x \mapsto \mathbf{1}\{a \le x\}$) as an element of `CadlagEReal`. -/
noncomputable def indicatorIic (a : ℝ) : CadlagEReal :=
  ⟨fun x : EReal ↦ if (a : EReal) ≤ x then 1 else 0, isCadlagEReal_indicatorIic a⟩

@[simp, grind =]
lemma indicatorIic_apply (a : ℝ) (x : EReal) :
    indicatorIic a x = if (a : EReal) ≤ x then 1 else 0 := rfl

@[grind =]
lemma indicatorIic_bot (a : ℝ) : indicatorIic a ⊥ = 0 := by simp [indicatorIic_apply]

@[grind =]
lemma indicatorIic_top (a : ℝ) : indicatorIic a ⊤ = 1 := by simp [indicatorIic_apply]

@[grind =]
lemma indicatorIic_coe (a x : ℝ) : indicatorIic a (x : EReal) = if a ≤ x then 1 else 0 := by
  simp [indicatorIic_apply]

/-- Construct an element of `CadlagEReal` from a monotone, right-continuous function
$f : [-\infty, \infty] \to \mathbb{R}$. -/
def ofMonoBounded (f : EReal → ℝ) (hmono : Monotone f)
    (hrc : ∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) : CadlagEReal :=
  ⟨f, isCadlagEReal_of_monotone hmono hrc⟩

@[simp, grind =]
lemma ofMonoBounded_apply (f : EReal → ℝ) (hmono : Monotone f)
    (hrc : ∀ x : EReal, x ≠ ⊤ → Tendsto f (𝓝[>] x) (𝓝 (f x))) (x : EReal) :
    ofMonoBounded f hmono hrc x = f x := rfl

/-- Pointwise zero element of `CadlagEReal`. -/
instance instZero : Zero CadlagEReal := ⟨const 0⟩

/-- `CadlagEReal` is inhabited by the zero function. -/
instance instInhabited : Inhabited CadlagEReal := ⟨0⟩

/-- `CadlagEReal` is nontrivial (witnessed by `const 0` and `const 1`). -/
instance instNontrivial : Nontrivial CadlagEReal :=
  ⟨const 0, const 1, fun h ↦ by have h0 := DFunLike.congr_fun h 0; simp at h0⟩

/-- Pointwise addition on `CadlagEReal`. -/
instance instAdd : Add CadlagEReal :=
  ⟨fun f g ↦ ⟨fun x ↦ f x + g x, f.isCadlag.add g.isCadlag⟩⟩

/-- Pointwise negation on `CadlagEReal`. -/
instance instNeg : Neg CadlagEReal :=
  ⟨fun f ↦ ⟨fun x ↦ -f x, f.isCadlag.neg⟩⟩

/-- Pointwise subtraction on `CadlagEReal`. -/
instance instSub : Sub CadlagEReal :=
  ⟨fun f g ↦ ⟨fun x ↦ f x - g x, f.isCadlag.sub g.isCadlag⟩⟩

/-- Pointwise scalar multiplication on `CadlagEReal` for any continuous scalar action on `ℝ`. -/
instance instSMul {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ] : SMul R CadlagEReal :=
  ⟨fun c f ↦ ⟨fun x ↦ c • f x, f.isCadlag.smul c⟩⟩

@[simp, grind =]
lemma coe_zero : ((0 : CadlagEReal) : EReal → ℝ) = 0 := rfl

@[simp, grind =]
lemma coe_add (f g : CadlagEReal) : ((f + g : CadlagEReal) : EReal → ℝ) = f + g := rfl

@[simp, grind =]
lemma coe_sub (f g : CadlagEReal) : ((f - g : CadlagEReal) : EReal → ℝ) = f - g := rfl

@[simp, grind =]
lemma coe_neg (f : CadlagEReal) : ((-f : CadlagEReal) : EReal → ℝ) = -f := rfl

@[simp, grind =]
lemma coe_smul {R : Type*} [SMul R ℝ] [ContinuousConstSMul R ℝ] (c : R) (f : CadlagEReal) :
    ((c • f : CadlagEReal) : EReal → ℝ) = c • (f : EReal → ℝ) := rfl

/-- Pointwise additive commutative group structure on `CadlagEReal`. -/
instance instAddCommGroup : AddCommGroup CadlagEReal :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise module structure on `CadlagEReal` over any semiring acting continuously on `ℝ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℝ] [ContinuousConstSMul R ℝ] :
    Module R CadlagEReal :=
  DFunLike.coe_injective.module R ⟨⟨_, coe_zero⟩, coe_add⟩ coe_smul

/-- Uniform norm $\|f\|_\infty = \sup_{x \in [-\infty, \infty]} |f(x)|$ on `CadlagEReal`. -/
noncomputable instance instNorm : Norm CadlagEReal :=
  ⟨fun f ↦ sSup (Set.range fun x : EReal ↦ |f x|)⟩

/-- Explicit supremum formula for the uniform norm on `CadlagEReal`. -/
lemma norm_eq_sSup (f : CadlagEReal) : ‖f‖ = sSup (Set.range fun x : EReal ↦ |f x|) := rfl

/-- Pointwise absolute values are bounded by the uniform norm on `CadlagEReal`. -/
lemma abs_apply_le_norm (f : CadlagEReal) (x : EReal) : |f x| ≤ ‖f‖ :=
  le_csSup f.bddAbove_range_abs ⟨x, rfl⟩

/-- The uniform norm on `CadlagEReal` is non-negative. -/
lemma norm_nonneg (f : CadlagEReal) : 0 ≤ ‖f‖ :=
  le_trans (abs_nonneg (f 0)) (f.abs_apply_le_norm 0)

/-- Characterization of upper bounds on the uniform norm of an element of `CadlagEReal`. -/
lemma norm_le_iff {f : CadlagEReal} {C : ℝ} : ‖f‖ ≤ C ↔ ∀ x : EReal, |f x| ≤ C :=
  ⟨fun h x ↦ (f.abs_apply_le_norm x).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩

/-- Uniform metric on `CadlagEReal` induced by the uniform norm. -/
noncomputable instance instDist : Dist CadlagEReal := ⟨fun f g ↦ ‖f - g‖⟩

/-- Normed additive commutative group structure on `CadlagEReal` under the uniform norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup CadlagEReal where
  dist_self f := le_antisymm (norm_le_iff.mpr fun x ↦ by simp) (norm_nonneg _)
  dist_comm f g := le_antisymm
    (norm_le_iff.mpr fun x ↦ by
      have h := abs_apply_le_norm (g - f) x
      simp only [coe_sub, Pi.sub_apply] at h ⊢
      rwa [abs_sub_comm])
    (norm_le_iff.mpr fun x ↦ by
      have h := abs_apply_le_norm (f - g) x
      simp only [coe_sub, Pi.sub_apply] at h ⊢
      rwa [abs_sub_comm])
  dist_triangle f g h := norm_le_iff.mpr fun x ↦ by
    have h1 := abs_apply_le_norm (f - g) x
    have h2 := abs_apply_le_norm (g - h) x
    simp only [coe_sub, Pi.sub_apply] at h1 h2 ⊢
    exact (abs_sub_le (f x) (g x) (h x)).trans (add_le_add h1 h2)
  eq_of_dist_eq_zero {f g} h := by
    ext x
    have hx : |f x - g x| ≤ 0 := by
      have h' := abs_apply_le_norm (f - g) x
      have h0 : ‖f - g‖ = 0 := h
      rw [h0] at h'
      simpa [coe_sub, Pi.sub_apply] using h'
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)
  dist_eq f g := by
    change ‖f - g‖ = ‖-f + g‖
    rw [neg_add_eq_sub]
    exact le_antisymm
      (norm_le_iff.mpr fun x ↦ by
        have h := abs_apply_le_norm (g - f) x
        simp only [coe_sub, Pi.sub_apply] at h ⊢
        rwa [abs_sub_comm])
      (norm_le_iff.mpr fun x ↦ by
        have h := abs_apply_le_norm (f - g) x
        simp only [coe_sub, Pi.sub_apply] at h ⊢
        rwa [abs_sub_comm])

/-- Real normed vector space structure on `CadlagEReal`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ CadlagEReal where
  norm_smul_le c f := norm_le_iff.mpr fun x ↦ by
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (f.abs_apply_le_norm x) (abs_nonneg c)

/-- Borel measurable space structure on `CadlagEReal` generated by the uniform topology. -/
noncomputable instance instMeasurableSpace : MeasurableSpace CadlagEReal := borel CadlagEReal

/-- `CadlagEReal` is equipped with its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace CadlagEReal := ⟨rfl⟩

@[simp]
lemma norm_const (c : ℝ) : ‖const c‖ = |c| :=
  le_antisymm (norm_le_iff.mpr fun _ ↦ le_rfl) (by simpa using (const c).abs_apply_le_norm 0)

@[simp]
lemma norm_indicatorIic (a : ℝ) : ‖indicatorIic a‖ = 1 :=
  le_antisymm
    (norm_le_iff.mpr fun x ↦ by by_cases hx : (a : EReal) ≤ x <;> simp [hx])
    (by simpa using (indicatorIic a).abs_apply_le_norm ⊤)

/-- The left limit $f(x-)$ of $f \in D([-\infty, \infty])$ at $x \in [-\infty, \infty]$,
equal to $\lim_{y \uparrow x} f(y)$ for $x \neq -\infty$ and $f(-\infty)$ at $x = -\infty$. -/
noncomputable def leftLim (f : CadlagEReal) (x : EReal) : ℝ := Function.leftLim f x

lemma leftLim_def (f : CadlagEReal) (x : EReal) : f.leftLim x = Function.leftLim f x := rfl

@[simp, grind =]
lemma leftLim_bot (f : CadlagEReal) : f.leftLim ⊥ = f ⊥ := leftLim_eq_of_isBot isBot_bot

/-- For $x \neq -\infty$, $f(y)$ converges to `f.leftLim x` along `𝓝[<] x`. -/
lemma tendsto_leftLim (f : CadlagEReal) {x : EReal} (hx : x ≠ ⊥) :
    Tendsto f (𝓝[<] x) (𝓝 (f.leftLim x)) :=
  tendsto_leftLim_of_tendsto (f.isCadlag.exists_tendsto_nhdsLT hx)

/-- Uniqueness of the left limit of $f \in D([-\infty, \infty])$ at any $x \neq -\infty$. -/
lemma leftLim_eq_of_tendsto (f : CadlagEReal) {x : EReal} (hx : x ≠ ⊥) {L : ℝ}
    (hL : Tendsto f (𝓝[<] x) (𝓝 L)) :
    f.leftLim x = L :=
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_ereal hx
  tendsto_nhds_unique (f.tendsto_leftLim hx) hL

/-- For $x \neq -\infty$, `f.leftLim x` equals `Filter.limUnder (𝓝[<] x) f`. -/
lemma leftLim_eq_limUnder (f : CadlagEReal) {x : EReal} (hx : x ≠ ⊥) :
    f.leftLim x = limUnder (𝓝[<] x) f :=
  have : (𝓝[<] x).NeBot := nhdsLT_neBot_ereal hx
  ((f.tendsto_leftLim hx).limUnder_eq).symm

@[simp, grind =]
lemma leftLim_const (c : ℝ) (x : EReal) : (const c).leftLim x = c := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact (const c).leftLim_eq_of_tendsto hx tendsto_const_nhds

@[simp, grind =]
lemma leftLim_zero (x : EReal) : (0 : CadlagEReal).leftLim x = 0 := leftLim_const 0 x

/-- Additivity of the left-limit functional on `CadlagEReal`. -/
lemma leftLim_add (f g : CadlagEReal) (x : EReal) :
    (f + g).leftLim x = f.leftLim x + g.leftLim x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact (f + g).leftLim_eq_of_tendsto hx ((f.tendsto_leftLim hx).add (g.tendsto_leftLim hx))

/-- Negation commutes with the left-limit functional on `CadlagEReal`. -/
lemma leftLim_neg (f : CadlagEReal) (x : EReal) : (-f).leftLim x = -f.leftLim x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact (-f).leftLim_eq_of_tendsto hx (f.tendsto_leftLim hx).neg

/-- Subtraction commutes with the left-limit functional on `CadlagEReal`. -/
lemma leftLim_sub (f g : CadlagEReal) (x : EReal) :
    (f - g).leftLim x = f.leftLim x - g.leftLim x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact (f - g).leftLim_eq_of_tendsto hx ((f.tendsto_leftLim hx).sub (g.tendsto_leftLim hx))

/-- Scalar multiplication commutes with the left-limit functional on `CadlagEReal`. -/
lemma leftLim_smul (c : ℝ) (f : CadlagEReal) (x : EReal) :
    (c • f).leftLim x = c * f.leftLim x := by
  by_cases hx : x = ⊥
  · simp [hx]
  · exact (c • f).leftLim_eq_of_tendsto hx ((f.tendsto_leftLim hx).const_mul c)

/-- The left limit of $f \in D([-\infty, \infty])$ is uniformly bounded by $\|f\|_\infty$. -/
lemma abs_leftLim_le_norm (f : CadlagEReal) (x : EReal) : |f.leftLim x| ≤ ‖f‖ := by
  by_cases hx : x = ⊥
  · simpa [hx] using f.abs_apply_le_norm ⊥
  · have : (𝓝[<] x).NeBot := nhdsLT_neBot_ereal hx
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (f.tendsto_leftLim hx))
      (Eventually.of_forall fun y ↦ f.abs_apply_le_norm y)

/-- For every monotone $f \in D([-\infty, \infty])$ and every $x \in [-\infty, \infty]$,
$f(x-) \le f(x)$. -/
lemma leftLim_le_apply {f : CadlagEReal} (hf : Monotone f) (x : EReal) : f.leftLim x ≤ f x :=
  hf.leftLim_le le_rfl

/-- Completeness of the uniform-norm Banach space `CadlagEReal`. -/
noncomputable instance instCompleteSpace : CompleteSpace CadlagEReal := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ x : EReal, CauchySeq (fun n ↦ u n x) := fun x ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      simpa [Real.dist_eq, dist_eq_norm] using
        (abs_apply_le_norm (u m - u n) x).trans_lt (hN m hm n hn)
  choose f hf_lim using fun x ↦ cauchySeq_tendsto_of_complete (hpt x)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : EReal, |u n x - f x| ≤ ε := fun ε hε ↦ by
    rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn x ↦ ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds.sub (hf_lim x)).abs)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    simpa [dist_eq_norm] using (abs_apply_le_norm (u n - u m) x).trans (hN n hn m hm).le
  have hf_cadlag : IsCadlagEReal f := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      rcases hunif (ε / 3) (by positivity) with ⟨N, hN⟩
      filter_upwards [Metric.tendsto_nhds.mp ((u N).isCadlag.tendsto_nhdsGT hx) (ε / 3)
        (by positivity)] with y hy
      rw [Real.dist_eq] at hy ⊢
      linarith [hN N le_rfl y, hN N le_rfl x, abs_sub_le (f y) (u N y) (f x),
        abs_sub_le (u N y) (u N x) (f x), abs_sub_comm (u N y) (f y)]
    · have hL_cauchy : CauchySeq (fun n ↦ (u n).leftLim x) :=
        Metric.cauchySeq_iff.mpr fun ε hε ↦ by
          rcases Metric.cauchySeq_iff.mp hu ε hε with ⟨N, hN⟩
          refine ⟨N, fun m hm n hn ↦ ?_⟩
          rw [Real.dist_eq, ← leftLim_sub]
          simpa [dist_eq_norm] using ((u m - u n).abs_leftLim_le_norm x).trans_lt (hN m hm n hn)
      rcases cauchySeq_tendsto_of_complete hL_cauchy with ⟨L, hL⟩
      refine ⟨L, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
      rcases hunif (ε / 3) (by positivity) with ⟨N₁, hN₁⟩
      rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hL (ε / 3) (by positivity)) with ⟨N₂, hN₂⟩
      set N := max N₁ N₂
      filter_upwards [Metric.tendsto_nhds.mp ((u N).tendsto_leftLim hx) (ε / 3)
        (by positivity)] with y hy
      rw [Real.dist_eq] at hy ⊢
      have h2 : |(u N).leftLim x - L| < ε / 3 := by
        simpa [Real.dist_eq] using hN₂ N (le_max_right _ _)
      linarith [hN₁ N (le_max_left _ _) y, abs_sub_le (f y) (u N y) L,
        abs_sub_le (u N y) ((u N).leftLim x) L, abs_sub_comm (u N y) (f y)]
  refine ⟨⟨f, hf_cadlag⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases hunif (ε / 2) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (norm_le_iff.mpr fun x ↦ hN n hn x).trans_lt (half_lt_self hε)

/-- The scalar-line embedding $z \mapsto (c z) \cdot J$ into `CadlagEReal` is Lipschitz with
constant $\|c\| \cdot \|J\|$. -/
lemma lipschitzWith_smul_line (c : ℝ) (J : CadlagEReal) :
    LipschitzWith (‖c‖₊ * ‖J‖₊) (fun z : ℝ ↦ (c * z) • J) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← mul_sub, norm_mul, Real.dist_eq, Real.norm_eq_abs,
    Real.norm_eq_abs, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs]
  exact le_of_eq (mul_right_comm |c| |z₁ - z₂| ‖J‖)

/-- The scalar-line embedding $z \mapsto (c z) \cdot J$ into `CadlagEReal` is continuous. -/
@[continuity, fun_prop]
lemma continuous_smul_line (c : ℝ) (J : CadlagEReal) : Continuous (fun z : ℝ ↦ (c * z) • J) :=
  (lipschitzWith_smul_line c J).continuous

/-- The scalar-line embedding $z \mapsto (c z) \cdot J$ into `CadlagEReal` is Borel measurable. -/
@[fun_prop]
lemma measurable_smul_line (c : ℝ) (J : CadlagEReal) : Measurable (fun z : ℝ ↦ (c * z) • J) :=
  (continuous_smul_line c J).measurable

end CadlagEReal

end CadlagEReal

section TendstoInProbDist

section Basic

variable {Ω M : Type*} [MeasurableSpace Ω] [TopologicalSpace M] [MeasurableSpace M]
  [OpensMeasurableSpace M]

/-- Conditional weak convergence in probability: a sequence of random probability measures
$\nu_n(\omega)$ on $M$ converges weakly in $P$-probability to $\nu_0$ if every strictly increasing
subsequence admits a further strictly increasing subsequence along which
$\nu_{\varphi(\psi(k))}(\omega) \to \nu_0$ weakly for $P$-almost every $\omega$. -/
def TendstoInProbDist (ν : ℕ → Ω → ProbabilityMeasure M) (ν₀ : ProbabilityMeasure M)
    (P : Measure Ω) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ ν (φ (ψ k)) ω) atTop (𝓝 ν₀)

lemma tendstoInProbDist_def (ν : ℕ → Ω → ProbabilityMeasure M) (ν₀ : ProbabilityMeasure M)
    (P : Measure Ω) :
    TendstoInProbDist ν ν₀ P ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ ν (φ (ψ k)) ω) atTop (𝓝 ν₀) :=
  Iff.rfl

@[simp, grind =]
lemma tendstoInProbDist_iff (ν : ℕ → Ω → ProbabilityMeasure M) (ν₀ : ProbabilityMeasure M)
    (P : Measure Ω) :
    TendstoInProbDist ν ν₀ P ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ ν (φ (ψ k)) ω) atTop (𝓝 ν₀) :=
  Iff.rfl

/-- A constant sequence of random probability measures converges weakly in probability to its
common value. -/
lemma tendstoInProbDist_const (ν₀ : ProbabilityMeasure M) (P : Measure Ω) :
    TendstoInProbDist (fun _ _ ↦ ν₀) ν₀ P :=
  fun _ _ ↦ ⟨id, strictMono_id, Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

/-- Conditional weak convergence in probability is preserved under passing to a strictly increasing
subsequence. -/
lemma TendstoInProbDist.mono_subseq {ν : ℕ → Ω → ProbabilityMeasure M}
    {ν₀ : ProbabilityMeasure M} {P : Measure Ω} (hν : TendstoInProbDist ν ν₀ P)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoInProbDist (fun k ↦ ν (φ k)) ν₀ P :=
  fun θ hθ ↦ hν (φ ∘ θ) (hφ.comp hθ)

/-- Conditional weak convergence in probability is invariant under $P$-almost-everywhere
modifications at each index $n$. -/
lemma TendstoInProbDist.congr {ν ν' : ℕ → Ω → ProbabilityMeasure M}
    {ν₀ : ProbabilityMeasure M} {P : Measure Ω} (h : ∀ n, ∀ᵐ ω ∂P, ν n ω = ν' n ω) :
    TendstoInProbDist ν ν₀ P ↔ TendstoInProbDist ν' ν₀ P := by
  have haux : ∀ {μ₁ μ₂ : ℕ → Ω → ProbabilityMeasure M},
      (∀ n, ∀ᵐ ω ∂P, μ₁ n ω = μ₂ n ω) →
      TendstoInProbDist μ₁ ν₀ P → TendstoInProbDist μ₂ ν₀ P := by
    intro μ₁ μ₂ heq h₁ φ hφ
    rcases h₁ φ hφ with ⟨ψ, hψ, hae⟩
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [hae, ae_all_iff.mpr fun k ↦ heq (φ (ψ k))] with ω hω hωeq
    simpa [hωeq] using hω
  exact ⟨haux h, haux fun n ↦ (h n).mono fun _ hω ↦ hω.symm⟩

end Basic

/-- Positive non-vacuity witness on the nontrivial carrier `ℝ`: the constant sequence of Dirac
measures at `0` converges weakly in probability to `δ₀`. -/
theorem tendstoInProbDist_dirac_real :
    TendstoInProbDist (fun _ _ ↦ diracProba (0 : ℝ)) (diracProba (0 : ℝ))
      (Measure.dirac (0 : ℝ)) :=
  tendstoInProbDist_const (diracProba (0 : ℝ)) (Measure.dirac (0 : ℝ))

/-- Negative non-tautology witness on the nontrivial carrier `ℝ`: the constant sequence of Dirac
measures at `1` does not converge weakly in probability to `δ₀`. -/
theorem not_tendstoInProbDist_dirac_real :
    ¬ TendstoInProbDist (fun _ _ ↦ diracProba (1 : ℝ)) (diracProba (0 : ℝ))
      (Measure.dirac (0 : ℝ)) := by
  intro h
  rcases h id strictMono_id with ⟨ψ, _, hae⟩
  have h0 : Tendsto (fun _ : ℕ ↦ diracProba (1 : ℝ)) atTop (𝓝 (diracProba (0 : ℝ))) := by
    simpa [ae_dirac_iff] using hae
  have h10 : diracProba (0 : ℝ) = diracProba (1 : ℝ) := tendsto_nhds_unique h0 tendsto_const_nhds
  have hne : (0 : ℝ) = 1 := injective_diracProba h10
  norm_num at hne

/-- Continuous mapping theorem for conditional weak convergence in probability. -/
theorem TendstoInProbDist.map_continuous {Ω M N : Type*} [MeasurableSpace Ω]
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    {ν : ℕ → Ω → ProbabilityMeasure M} {ν₀ : ProbabilityMeasure M} {P : Measure Ω}
    (hν : TendstoInProbDist ν ν₀ P) {g : M → N} (hg : Continuous g) :
    TendstoInProbDist (fun n ω ↦ (ν n ω).map g) (ν₀.map g) P := by
  intro φ hφ
  rcases hν φ hφ with ⟨ψ, hψ, hae⟩
  exact ⟨ψ, hψ, hae.mono fun _ hω ↦
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hω hg⟩

/-- Finite-product lifting of conditional weak convergence in probability on a second-countable
pseudometrizable space. -/
theorem TendstoInProbDist.pi {Ω M ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [TopologicalSpace M] [SecondCountableTopology M] [TopologicalSpace.PseudoMetrizableSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {ν : ℕ → Ω → ProbabilityMeasure M} {ν₀ : ProbabilityMeasure M} {P : Measure Ω}
    (hν : TendstoInProbDist ν ν₀ P) :
    TendstoInProbDist (fun n ω ↦ ProbabilityMeasure.pi fun _ : ι ↦ ν n ω)
      (ProbabilityMeasure.pi fun _ : ι ↦ ν₀) P := by
  intro φ hφ
  rcases hν φ hφ with ⟨ψ, hψ, hae⟩
  exact ⟨ψ, hψ, hae.mono fun _ hω ↦
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun _ ↦ hω)⟩

/-- Borel–Cantelli subsequence extraction from convergence in measure. -/
theorem exists_subseq_ae_tendsto_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {f : ℕ → Ω → E} {g : Ω → E}
    (hf : TendstoInMeasure P f atTop g) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, Tendsto (fun k ↦ f (ψ k) ω) atTop (𝓝 (g ω)) :=
  hf.exists_seq_tendsto_ae

/-- Simultaneous diagonal Borel–Cantelli subsequence extraction for a countable family of sequences
converging in measure. -/
theorem exists_subseq_ae_tendsto_forall_of_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {f : ℕ → ℕ → Ω → E} {g : ℕ → Ω → E}
    (hf : ∀ m : ℕ, TendstoInMeasure P (f m) atTop (g m)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, ∀ m : ℕ, Tendsto (fun k ↦ f m (ψ k) ω) atTop (𝓝 (g m ω)) := by
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≤ k,
      P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (f m n ω) (g m ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by simp) _
    have h1 : ∀ m : ℕ, ∃ M : ℕ, ∀ n ≥ M,
        P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ edist (f m n ω) (g m ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun m ↦ by
      have hm := hf m ((2 : ℝ≥0∞)⁻¹ ^ k) hpos
      rw [ENNReal.tendsto_atTop_zero] at hm
      exact hm ((2 : ℝ≥0∞)⁻¹ ^ k) hpos
    choose M hM using h1
    refine ⟨(Finset.range (k + 1)).sup M, fun n hn m hmk ↦ ?_⟩
    exact hM m n ((Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))).trans hn)
  choose N hN using hex
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (N (k + 1)) (prev + 1)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (le_max_right _ _)
  have hψ_ge : ∀ k : ℕ, N k ≤ ψ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_left _ _]
  refine ⟨ψ, hψ_strict, ae_all_iff.mpr fun m ↦ ?_⟩
  let S : ℕ → Set Ω := fun k ↦ {ω | (2 : ℝ≥0∞)⁻¹ ^ (m + k) ≤ edist (f m (ψ (m + k)) ω) (g m ω)}
  have hsum : ∑' k, P (S k) ≠ ⊤ := by
    have hle : ∀ k : ℕ, P (S k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k ↦
      (hN (m + k) (ψ (m + k)) (hψ_ge (m + k)) m (Nat.le_add_right m k)).trans
        (pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_add_left k m))
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ S k := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero hsum)
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion,
      Filter.eventually_atTop] using hω
  refine hbc.mono fun ω hω ↦ ?_
  rw [EMetric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  rcases eventually_atTop.mp hω with ⟨K₀, hK₀⟩
  refine ⟨m + max K K₀, fun n hn ↦ ?_⟩
  have hnm : m ≤ n := le_trans (Nat.le_add_right m _) hn
  set k := n - m
  have hmk : m + k = n := Nat.add_sub_of_le hnm
  have hk_ge : max K K₀ ≤ k := by omega
  have hnot : ω ∉ S k := hK₀ k (le_trans (le_max_right K K₀) hk_ge)
  simp only [S, mem_ofPred_eq, not_le, hmk] at hnot
  exact hnot.trans (by
    rw [← hmk]
    exact (pow_le_pow_right_of_le_one' (by norm_num)
      (le_trans (le_max_left K K₀) (le_trans hk_ge (Nat.le_add_left k m)))).trans_lt hK)

/-- Non-separable Slutsky / uniform-perturbation theorem for weak convergence of probability
measures on any normed additive commutative group equipped with its Borel $\sigma$-algebra. -/
theorem tendsto_map_add_of_tendsto_prob_norm_gt {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    {μ : ∀ n, ProbabilityMeasure (B n)} {Y R : ∀ n, B n → E} {ν₀ : ProbabilityMeasure E}
    (hY_meas : ∀ n, AEMeasurable (Y n) (μ n))
    (hYR_meas : ∀ n, AEMeasurable (fun b ↦ Y n b + R n b) (μ n))
    (hY : Tendsto (fun n ↦ (μ n).map (Y n)) atTop (𝓝 ν₀))
    (hR : ∀ δ > 0, Tendsto (fun n ↦ (μ n : Measure (B n)).real {b | δ < ‖R n b‖})
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).map (fun b ↦ Y n b + R n b)) atTop (𝓝 ν₀) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hY ⊢
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  have hC_nonneg : 0 ≤ C := le_trans dist_nonneg (hC 0 0)
  have hf_meas : Measurable f := hL.continuous.measurable
  have hf_bdd : ∀ x : E, ‖f x‖ ≤ |f 0| + C := fun x ↦ by
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0), show |f x - f 0| ≤ C by
      simpa [Real.dist_eq] using hC x 0]
  have hint_Y : ∀ n, Integrable (fun b ↦ f (Y n b)) (μ n) := fun n ↦
    Integrable.of_bound (hf_meas.comp_aemeasurable (hY_meas n)).aestronglyMeasurable
      (|f 0| + C) (Eventually.of_forall fun _ ↦ hf_bdd _)
  have hint_YR : ∀ n, Integrable (fun b ↦ f (Y n b + R n b)) (μ n) := fun n ↦
    Integrable.of_bound (hf_meas.comp_aemeasurable (hYR_meas n)).aestronglyMeasurable
      (|f 0| + C) (Eventually.of_forall fun _ ↦ hf_bdd _)
  have hdiff_zero : Tendsto
      (fun n ↦ (∫ x, f x ∂((μ n).map (fun b ↦ Y n b + R n b))) -
        (∫ x, f x ∂((μ n).map (Y n)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / (2 * ((L : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hbound : ∀ n,
        |(∫ x, f x ∂((μ n).map (fun b ↦ Y n b + R n b))) - (∫ x, f x ∂((μ n).map (Y n)))| ≤
          (L : ℝ) * δ + C * (μ n : Measure (B n)).real {b | δ < ‖R n b‖} := fun n ↦ by
      have h1 : ∫ x, f x ∂((μ n).map (fun b ↦ Y n b + R n b)) =
          ∫ b, f (Y n b + R n b) ∂(μ n) :=
        integral_map (hYR_meas n) hf_meas.aestronglyMeasurable
      have h2 : ∫ x, f x ∂((μ n).map (Y n)) = ∫ b, f (Y n b) ∂(μ n) :=
        integral_map (hY_meas n) hf_meas.aestronglyMeasurable
      rw [h1, h2, ← integral_sub (hint_YR n) (hint_Y n)]
      have hnorm_le : |∫ b, (f (Y n b + R n b) - f (Y n b)) ∂(μ n)| ≤
          ∫ b, |f (Y n b + R n b) - f (Y n b)| ∂(μ n) := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun b ↦ f (Y n b + R n b) - f (Y n b))
      refine hnorm_le.trans ?_
      have hmeas_abs :
          AEStronglyMeasurable (fun b ↦ |f (Y n b + R n b) - f (Y n b)|) (μ n) :=
        continuous_abs.comp_aestronglyMeasurable ((hint_YR n).sub (hint_Y n)).aestronglyMeasurable
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _) hmeas_abs]
      let A : Set (B n) := {b | δ < ‖R n b‖}
      have hpt : ∀ b : B n, ENNReal.ofReal |f (Y n b + R n b) - f (Y n b)| ≤
          ENNReal.ofReal ((L : ℝ) * δ) + A.indicator (fun _ ↦ ENNReal.ofReal C) b := fun b ↦ by
        by_cases hb : b ∈ A
        · simp only [Set.indicator_of_mem hb]
          exact le_trans (ENNReal.ofReal_le_ofReal (by
            simpa [Real.dist_eq] using hC (Y n b + R n b) (Y n b))) le_add_self
        · simp only [Set.indicator_of_notMem hb, add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          have hlip : |f (Y n b + R n b) - f (Y n b)| ≤ (L : ℝ) * ‖R n b‖ := by
            simpa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] using
              hL.dist_le_mul (Y n b + R n b) (Y n b)
          exact hlip.trans (mul_le_mul_of_nonneg_left (not_lt.mp hb) L.coe_nonneg)
      have hlint : ∫⁻ b, ENNReal.ofReal |f (Y n b + R n b) - f (Y n b)| ∂(μ n : Measure (B n)) ≤
          ENNReal.ofReal ((L : ℝ) * δ) + ENNReal.ofReal C * (μ n : Measure (B n)) A := by
        calc ∫⁻ b, ENNReal.ofReal |f (Y n b + R n b) - f (Y n b)| ∂(μ n : Measure (B n))
            ≤ ∫⁻ b, (ENNReal.ofReal ((L : ℝ) * δ) +
                A.indicator (fun _ ↦ ENNReal.ofReal C) b) ∂(μ n : Measure (B n)) :=
              lintegral_mono hpt
          _ = ENNReal.ofReal ((L : ℝ) * δ) * (μ n : Measure (B n)) Set.univ +
                ∫⁻ b, A.indicator (fun _ ↦ ENNReal.ofReal C) b ∂(μ n : Measure (B n)) := by
              rw [lintegral_add_left measurable_const, lintegral_const]
          _ ≤ ENNReal.ofReal ((L : ℝ) * δ) + ENNReal.ofReal C * (μ n : Measure (B n)) A := by
              rw [measure_univ, mul_one]
              gcongr
              exact lintegral_indicator_const_le A _
      have hrhs_ne_top :
          ENNReal.ofReal ((L : ℝ) * δ) + ENNReal.ofReal C * (μ n : Measure (B n)) A ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
      calc (∫⁻ b, ENNReal.ofReal |f (Y n b + R n b) - f (Y n b)| ∂(μ n : Measure (B n))).toReal
          ≤ (ENNReal.ofReal ((L : ℝ) * δ) + ENNReal.ofReal C * (μ n : Measure (B n)) A).toReal :=
            ENNReal.toReal_mono hrhs_ne_top hlint
        _ = (L : ℝ) * δ + C * (μ n : Measure (B n)).real A := by
            rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg L.coe_nonneg hδ.le),
              ENNReal.toReal_ofReal hC_nonneg, Measure.real]
    have hC_tendsto : Tendsto
        (fun n ↦ C * (μ n : Measure (B n)).real {b | δ < ‖R n b‖}) atTop (𝓝 0) := by
      simpa using (hR δ hδ).const_mul C
    rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hC_tendsto (ε / 2) (half_pos hε)) with
      ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hLδ : (L : ℝ) * δ < ε / 2 := by
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      calc (L : ℝ) * (ε / (2 * ((L : ℝ) + 1)))
          = ((L : ℝ) / ((L : ℝ) + 1)) * (ε / 2) := by field_simp
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one hpos).mpr (by linarith))
            (half_pos hε)
        _ = ε / 2 := one_mul _
    have hCn : C * (μ n : Measure (B n)).real {b | δ < ‖R n b‖} < ε / 2 := by
      have := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nonneg measureReal_nonneg)] at this
    linarith [hbound n]
  simpa [zero_add, sub_add_cancel] using hdiff_zero.add (hY f ⟨C, hC⟩ ⟨L, hL⟩)

/-- Non-separable Slutsky / uniform-perturbation theorem for conditional weak convergence in
probability on any normed additive commutative group equipped with its Borel $\sigma$-algebra. -/
theorem tendstoInProbDist_add_of_tendstoInMeasure_prob_norm_gt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    {μ : ∀ n, ProbabilityMeasure (B n)} {P : Measure Ω}
    {Y R : ∀ n, Ω → B n → E} {ν₀ : ProbabilityMeasure E}
    (hY_meas : ∀ n ω, AEMeasurable (Y n ω) (μ n))
    (hYR_meas : ∀ n ω, AEMeasurable (fun b ↦ Y n ω b + R n ω b) (μ n))
    (hY : TendstoInProbDist (fun n ω ↦ (μ n).map (Y n ω)) ν₀ P)
    (hR : ∀ δ > 0, TendstoInMeasure P
      (fun n ω ↦ (μ n : Measure (B n)).real {b | δ < ‖R n ω b‖}) atTop 0) :
    TendstoInProbDist (fun n ω ↦ (μ n).map (fun b ↦ Y n ω b + R n ω b)) ν₀ P := by
  intro φ hφ
  rcases hY φ hφ with ⟨ψ₁, hψ₁, haeY⟩
  have hR_sub : ∀ m : ℕ, TendstoInMeasure P
      (fun k ω ↦ (μ (φ (ψ₁ k)) : Measure (B (φ (ψ₁ k)))).real
        {b | (1 : ℝ) / ((m : ℝ) + 1) < ‖R (φ (ψ₁ k)) ω b‖}) atTop 0 := fun m ↦
    (hR ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)).comp ((hφ.comp hψ₁).tendsto_atTop)
  rcases exists_subseq_ae_tendsto_forall_of_tendstoInMeasure hR_sub with ⟨ψ₂, hψ₂, haeR⟩
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  filter_upwards [haeY, haeR] with ω hωY hωR
  have hωR' : ∀ δ > 0, Tendsto
      (fun j ↦ (μ (φ (ψ₁ (ψ₂ j))) : Measure (B (φ (ψ₁ (ψ₂ j))))).real
        {b | δ < ‖R (φ (ψ₁ (ψ₂ j))) ω b‖}) atTop (𝓝 0) := fun δ hδ ↦ by
    rcases exists_nat_one_div_lt hδ with ⟨m, hm⟩
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ measureReal_mono fun _ hb ↦ lt_trans hm hb) (hωR m)
  exact tendsto_map_add_of_tendsto_prob_norm_gt
    (fun j ↦ hY_meas (φ (ψ₁ (ψ₂ j))) ω) (fun j ↦ hYR_meas (φ (ψ₁ (ψ₂ j))) ω)
    (hωY.comp hψ₂.tendsto_atTop) hωR'

end TendstoInProbDist

section PiPortmanteauTransfer

private lemma exists_tube_delta_of_isCompact {E : Type*} [NormedAddCommGroup E]
    {ι : Type*} [Fintype ι] {L : Set (ι → E)} (hL : IsCompact L)
    {Φ : (ι → E) → ℝ} (hΦ : Continuous Φ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ x ∈ L, ∀ y : ι → E, ‖y - x‖ ≤ δ → |Φ y - Φ x| < τ := by
  have hex : ∀ x : ι → E, ∃ r > 0, ∀ y : ι → E, dist y x < r → |Φ y - Φ x| < τ / 2 := fun x ↦ by
    rcases Metric.continuousAt_iff.mp hΦ.continuousAt (τ / 2) (half_pos hτ) with ⟨r, hr, hrx⟩
    exact ⟨r, hr, fun y hy ↦ by simpa [Real.dist_eq] using hrx hy⟩
  choose r hr_pos hr_spec using hex
  rcases hL.elim_finite_subcover (fun x ↦ Metric.ball x (r x / 2))
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self
        (half_pos (hr_pos x))⟩) with ⟨t, ht⟩
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨1, zero_lt_one, fun x hx ↦ by exfalso; simpa using ht hx⟩
  · set δ : ℝ := (t.inf' ht_ne fun x ↦ r x / 2) / 2
    have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x))
    refine ⟨δ, hδ_pos, fun x hx y hxy ↦ ?_⟩
    have hx_mem := ht hx
    simp only [Set.mem_iUnion, exists_prop] at hx_mem
    rcases hx_mem with ⟨x₀, hx₀t, hxx₀⟩
    have hδ_le : δ < r x₀ / 2 :=
      (half_lt_self ((Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ half_pos (hr_pos z))).trans_le
        (Finset.inf'_le (fun z ↦ r z / 2) hx₀t)
    have hy_dist : dist y x₀ < r x₀ := by
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ = ‖y - x‖ + dist x x₀ := by rw [dist_eq_norm]
        _ < r x₀ / 2 + r x₀ / 2 := add_lt_add (hxy.trans_lt hδ_le) (Metric.mem_ball.mp hxx₀)
        _ = r x₀ := add_halves (r x₀)
    have h1 := hr_spec x₀ y hy_dist
    have h2 := hr_spec x₀ x ((Metric.mem_ball.mp hxx₀).trans (half_lt_self (hr_pos x₀)))
    linarith [abs_sub_le (Φ y) (Φ x₀) (Φ x), abs_sub_comm (Φ x) (Φ x₀)]

private lemma measureReal_pi_norm_gt_le {E : Type*} [NormedAddCommGroup E]
    {ι B : Type*} [Fintype ι] [MeasurableSpace B] (μ : ProbabilityMeasure B) (R : B → E)
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : ι ↦ (μ : Measure B)).real {b : ι → B | δ < ‖fun a ↦ R (b a)‖} ≤
      (Fintype.card ι : ℝ) * (μ : Measure B).real {b | δ < ‖R b‖} := by
  have hsub : {b : ι → B | δ < ‖fun a ↦ R (b a)‖} ⊆ ⋃ a : ι, {b : ι → B | δ < ‖R (b a)‖} := by
    intro b hb
    simp only [mem_ofPred_eq] at hb
    have hpos : (0 : ℝ) < ‖fun a ↦ R (b a)‖ := hδ.trans hb
    rw [Pi.norm_def] at hb hpos
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    rcases Finset.exists_mem_eq_sup Finset.univ hne (fun a ↦ ‖R (b a)‖₊) with ⟨a, _, ha⟩
    rw [ha, coe_nnNorm] at hb
    exact Set.mem_iUnion.mpr ⟨a, hb⟩
  refine ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans_eq ?_
  have heq : ∀ a : ι, (Measure.pi fun _ : ι ↦ (μ : Measure B)).real {b : ι → B | δ < ‖R (b a)‖} =
      (μ : Measure B).real {b | δ < ‖R b‖} := fun a ↦ by
    have hset : {b : ι → B | δ < ‖R (b a)‖} =
        (({a} : Finset ι) : Set ι).pi (fun _ ↦ {b | δ < ‖R b‖}) := by ext b; simp
    rw [Measure.real, hset, Measure.pi_pi_finset]
    simp [Measure.real]
  simp [heq]

private lemma exists_tau_approx_gt {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (ν : ProbabilityMeasure α) {f : α → ℝ} (hf : Continuous f) {η : ℝ}
    (hnull : (ν : Measure α) {z | f z = η} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0,
      (ν : Measure α).real {z | η - τ ≤ f z} ≤ (ν : Measure α).real {z | η < f z} + ε ∧
      (ν : Measure α).real {z | η < f z} - ε ≤ (ν : Measure α).real {z | η + τ < f z} := by
  let F : ℕ → Set α := fun k ↦ {z | η - (1 : ℝ) / ((k : ℝ) + 1) ≤ f z}
  let G : ℕ → Set α := fun k ↦ {z | η + (1 : ℝ) / ((k : ℝ) + 1) < f z}
  have hF_anti : Antitone F := fun k₁ k₂ hk z hz ↦ by
    have hle : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    change η - 1 / ((k₁ : ℝ) + 1) ≤ f z
    change η - 1 / ((k₂ : ℝ) + 1) ≤ f z at hz
    linarith
  have hF_inter : ⋂ k : ℕ, F k = {z | η ≤ f z} := by
    ext z
    simp only [Set.mem_iInter, F, mem_ofPred_eq]
    refine ⟨fun hz ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun hz k ↦ ?_⟩
    · rcases exists_nat_one_div_lt hδ with ⟨k, hk⟩; linarith [hz k]
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hG_mono : Monotone G := fun k₁ k₂ hk z hz ↦ by
    have hle : (1 : ℝ) / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    change η + 1 / ((k₂ : ℝ) + 1) < f z
    change η + 1 / ((k₁ : ℝ) + 1) < f z at hz
    linarith
  have hG_union : ⋃ k : ℕ, G k = {z | η < f z} := by
    ext z
    simp only [Set.mem_iUnion, G, mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · rcases exists_nat_one_div_lt (sub_pos.mpr hz) with ⟨k, hk⟩; exact ⟨k, by linarith⟩
  have hle_eq_lt : (ν : Measure α) {z | η ≤ f z} = (ν : Measure α) {z | η < f z} := by
    have hsplit : {z | η ≤ f z} = {z | η < f z} ∪ {z | f z = η} := by
      ext z; simp only [Set.mem_union, mem_ofPred_eq]
      exact ⟨fun h ↦ (lt_or_eq_of_le h).imp id Eq.symm, fun h ↦ h.elim le_of_lt (fun h ↦ h.symm.le)⟩
    rw [hsplit]
    exact le_antisymm (le_trans (measure_union_le _ _) (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  have hF_lim : Tendsto (fun k ↦ (ν : Measure α).real (F k)) atTop
      (𝓝 ((ν : Measure α).real {z | η < f z})) := by
    have ht := tendsto_measure_iInter_atTop (μ := (ν : Measure α))
      (fun k ↦ (isClosed_le continuous_const hf).measurableSet.nullMeasurableSet)
      hF_anti ⟨0, measure_ne_top _ _⟩
    rw [hF_inter, hle_eq_lt] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  have hG_lim : Tendsto (fun k ↦ (ν : Measure α).real (G k)) atTop
      (𝓝 ((ν : Measure α).real {z | η < f z})) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (ν : Measure α)) hG_mono
    rw [hG_union] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  rcases eventually_atTop.mp (hF_lim.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))) with
    ⟨k₁, hk₁⟩
  rcases eventually_atTop.mp (hG_lim.eventually (le_mem_nhds (sub_lt_self _ hε))) with ⟨k₂, hk₂⟩
  set k := max k₁ k₂
  exact ⟨(1 : ℝ) / ((k : ℝ) + 1), by positivity, hk₁ k (le_max_left _ _), hk₂ k (le_max_right _ _)⟩

private lemma exists_box_compl_lt {ι : Type*} [Finite ι] (ν : ProbabilityMeasure (ι → ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      (ν : Measure (ι → ℝ)).real (Set.pi Set.univ fun _ : ι ↦ Set.Ioo (-M) M)ᶜ < ε := by
  have : Fintype ι := Fintype.ofFinite ι
  let U : ℕ → Set (ι → ℝ) := fun m ↦ Set.pi Set.univ fun _ : ι ↦
    Set.Ioo (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hmono : Monotone U := fun m₁ m₂ hm z hz a _ ↦ by
    have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by gcongr
    have hza := hz a (Set.mem_univ a)
    exact ⟨by linarith [hza.1], by linarith [hza.2]⟩
  have hunion : ⋃ m : ℕ, U m = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U, Set.mem_univ_pi, Set.mem_Ioo]
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    refine ⟨m, fun a ↦ ?_⟩
    have ha : |z a| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm z a
    exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
  have hU_lim : Tendsto (fun m ↦ (ν : Measure (ι → ℝ)).real (U m)) atTop (𝓝 (1 : ℝ)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (ν : Measure (ι → ℝ))) hmono
    rw [hunion, measure_univ] at ht
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  have hlim : Tendsto (fun m ↦ (ν : Measure (ι → ℝ)).real (U m)ᶜ) atTop (𝓝 0) := by
    have hcompl : ∀ m, (ν : Measure (ι → ℝ)).real (U m)ᶜ = 1 - (ν : Measure (ι → ℝ)).real (U m) :=
      fun m ↦ probReal_compl_eq_one_sub
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet
    simpa [hcompl] using (tendsto_const_nhds (x := (1 : ℝ))).sub hU_lim
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε)) with ⟨m, hm⟩
  exact ⟨(m : ℝ) + 1, by positivity, hm m le_rfl⟩

private lemma measureReal_le_one_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := s))

private lemma limsup_measureReal_closed_le {α : Type*} [TopologicalSpace α] [HasOuterApproxClosed α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μs : ℕ → ProbabilityMeasure α}
    {ν : ProbabilityMeasure α} (hlim : Tendsto μs atTop (𝓝 ν)) {F : Set α} (hF : IsClosed F) :
    limsup (fun n ↦ (μs n : Measure α).real F) atTop ≤ (ν : Measure α).real F := by
  have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  have hcomm := ENNReal.limsup_toReal_eq (u := fun n ↦ (μs n : Measure α) F)
    (f := atTop) ENNReal.one_ne_top (Eventually.of_forall fun _ ↦ prob_le_one)
  simpa [Measure.real, hcomm] using ENNReal.toReal_mono (measure_ne_top _ _) hclosed

private lemma le_liminf_measureReal_open {α : Type*} [TopologicalSpace α] [HasOuterApproxClosed α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μs : ℕ → ProbabilityMeasure α}
    {ν : ProbabilityMeasure α} (hlim : Tendsto μs atTop (𝓝 ν)) {O : Set α} (hO : IsOpen O) :
    (ν : Measure α).real O ≤ liminf (fun n ↦ (μs n : Measure α).real O) atTop := by
  have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hO
  have hcomm := ENNReal.liminf_toReal_eq (u := fun n ↦ (μs n : Measure α) O)
    (f := atTop) ENNReal.one_ne_top (Eventually.of_forall fun _ ↦ prob_le_one)
  have hne : liminf (fun n ↦ (μs n : Measure α) O) atTop ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (Filter.liminf_le_of_le (by isBoundedDefault) fun _ hb ↦
        (Eventually.and hb (Eventually.of_forall fun _ ↦ prob_le_one)).exists.elim
          fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
  simpa [Measure.real, hcomm] using ENNReal.toReal_mono hne hopen

/-- Deterministic finite-product Portmanteau transfer: if one-dimensional laws
$(\mu_n)_\#(Z_n)$ converge weakly to $\nu_{\mathrm{real}}$ on $\mathbb{R}$ and the uniform-norm
remainders $R_n$ vanish in probability in a normed space $E$, then for any continuous
$g : \mathbb{R} \to E$, continuous $\Phi : (\iota \to E) \to \mathbb{R}$, and continuity point
$\eta$ of $\Phi \circ g^{\otimes \iota}$ under $\nu_{\mathrm{real}}^{\otimes \iota}$, the
product tail probabilities converge. -/
theorem tendsto_pi_prob_gt_of_tendsto_add {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]
    {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    {μ : ∀ n, ProbabilityMeasure (B n)} {Z : ∀ n, B n → ℝ} {R : ∀ n, B n → E}
    {ν_real : ProbabilityMeasure ℝ} {g : ℝ → E} {Φ : (ι → E) → ℝ} {η : ℝ}
    (hg : Continuous g) (hΦ : Continuous Φ)
    (hZ_meas : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : Tendsto (fun n ↦ (μ n).map (Z n)) atTop (𝓝 ν_real))
    (hR : ∀ δ > 0, Tendsto (fun n ↦ (μ n : Measure (B n)).real {b | δ < ‖R n b‖}) atTop (𝓝 0))
    (hη : (Measure.pi fun _ : ι ↦ (ν_real : Measure ℝ)) {z | Φ (fun a ↦ g (z a)) = η} = 0) :
    Tendsto
      (fun n ↦ (Measure.pi fun _ : ι ↦ (μ n : Measure (B n))).real
        {b | η < Φ (fun a ↦ g (Z n (b a)) + R n (b a))})
      atTop
      (𝓝 ((Measure.pi fun _ : ι ↦ (ν_real : Measure ℝ)).real
        {z | η < Φ (fun a ↦ g (z a))})) := by
  let μ_pi : ∀ n, Measure (ι → B n) := fun n ↦ Measure.pi fun _ : ι ↦ (μ n : Measure (B n))
  let Z_pi : ∀ n, (ι → B n) → (ι → ℝ) := fun n b a ↦ Z n (b a)
  let G : (ι → ℝ) → (ι → E) := fun z a ↦ g (z a)
  let ν_pi : ProbabilityMeasure (ι → ℝ) := ProbabilityMeasure.pi fun _ : ι ↦ ν_real
  let μ_Z : ℕ → ProbabilityMeasure (ι → ℝ) := fun n ↦
    (ProbabilityMeasure.pi fun _ : ι ↦ μ n).map (Z_pi n)
  let p_n : ℕ → ℝ := fun n ↦ (μ_pi n).real {b | η < Φ (fun a ↦ g (Z n (b a)) + R n (b a))}
  let p₀ : ℝ := (ν_pi : Measure (ι → ℝ)).real {z | η < Φ (G z)}
  have hG_cont : Continuous G := continuous_pi fun a ↦ hg.comp (continuous_apply a)
  have hΦG_cont : Continuous (Φ ∘ G) := hΦ.comp hG_cont
  have hZ_pi_meas : ∀ n, AEMeasurable (Z_pi n) (μ_pi n) := fun n ↦
    aemeasurable_pi_iff.mpr fun a ↦
      (hZ_meas n).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ a)
  have hZ_pi_tendsto : Tendsto μ_Z atTop (𝓝 ν_pi) := by
    have hlaw : μ_Z = fun n ↦ ProbabilityMeasure.pi fun _ : ι ↦ (μ n).map (Z n) := funext fun n ↦ by
      apply Subtype.ext
      change ((ProbabilityMeasure.pi fun _ : ι ↦ μ n).map (Z_pi n) : Measure (ι → ℝ)) =
        Measure.pi fun _ : ι ↦ ((μ n).map (Z n) : Measure ℝ)
      exact Measure.pi_map_pi fun _ ↦ hZ_meas n
    rw [hlaw]
    exact (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.mpr fun _ ↦ hZ)
  have hmap_real : ∀ n {S : Set (ι → ℝ)}, MeasurableSet S →
      (μ_Z n : Measure (ι → ℝ)).real S = (μ_pi n).real (Z_pi n ⁻¹' S) := fun n _ hS ↦ by
    rw [Measure.real, Measure.real,
      ProbabilityMeasure.map_apply' _ (hZ_pi_meas n) hS]; rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_tau_approx_gt ν_pi hΦG_cont hη (by positivity : 0 < ε / 4) with
    ⟨τ, hτ, hτ_hi, hτ_lo⟩
  rcases exists_box_compl_lt ν_pi (by positivity : 0 < ε / 4) with ⟨M, _, hM_lt⟩
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Icc (-M) M
  let U : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioo (-M) M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hU_sub_K : U ⊆ K := fun _ hz a ha ↦ Set.Ioo_subset_Icc_self (hz a ha)
  rcases exists_tube_delta_of_isCompact (hK_compact.image hG_cont) hΦ hτ with ⟨δ, hδ, htube⟩
  have hR_pi : Tendsto (fun n ↦ (μ_pi n).real {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun n ↦ measureReal_pi_norm_gt_le (μ n) (R n) hδ)
      (by simpa using (hR δ hδ).const_mul (Fintype.card ι : ℝ))
  let F_set : Set (ι → ℝ) := {z | η - τ ≤ Φ (G z)}
  let O_set : Set (ι → ℝ) := U ∩ {z | η + τ < Φ (G z)}
  have hF_closed : IsClosed F_set := isClosed_le continuous_const hΦG_cont
  have hO_open : IsOpen O_set := hU_open.inter (isOpen_lt continuous_const hΦG_cont)
  have hO_nu_ge : p₀ - ε / 2 ≤ (ν_pi : Measure (ι → ℝ)).real O_set := by
    have hsub : {z | η + τ < Φ (G z)} ⊆ O_set ∪ Uᶜ := fun z hz ↦
      by_cases (fun hzu : z ∈ U ↦ Or.inl ⟨hzu, hz⟩) Or.inr
    have hle := (measureReal_mono (μ := (ν_pi : Measure (ι → ℝ))) hsub).trans
      (measureReal_union_le O_set Uᶜ)
    change (ν_pi : Measure (ι → ℝ)).real {z | η < Φ (G z)} - ε / 4 ≤
      (ν_pi : Measure (ι → ℝ)).real {z | η + τ < Φ (G z)} at hτ_lo
    linarith [hτ_lo, hM_lt]
  have hEvU : ∀ᶠ n in atTop, (μ_pi n).real (Z_pi n ⁻¹' Uᶜ) < ε / 4 := by
    have h1 := Filter.eventually_lt_of_limsup_lt
      ((limsup_measureReal_closed_le hZ_pi_tendsto hU_open.isClosed_compl).trans_lt hM_lt)
      (isBoundedUnder_of ⟨1, fun n ↦ measureReal_le_one_prob _ _⟩)
    exact h1.mono fun n hn ↦ by rwa [← hmap_real n hU_open.isClosed_compl.measurableSet]
  have hEvF : ∀ᶠ n in atTop, (μ_pi n).real (Z_pi n ⁻¹' F_set) < p₀ + ε / 2 := by
    have hF_lt : (ν_pi : Measure (ι → ℝ)).real F_set < p₀ + ε / 2 := by
      change (ν_pi : Measure (ι → ℝ)).real F_set ≤ p₀ + ε / 4 at hτ_hi; linarith
    have h1 := Filter.eventually_lt_of_limsup_lt
      ((limsup_measureReal_closed_le hZ_pi_tendsto hF_closed).trans_lt hF_lt)
      (isBoundedUnder_of ⟨1, fun n ↦ measureReal_le_one_prob _ _⟩)
    exact h1.mono fun n hn ↦ by rwa [← hmap_real n hF_closed.measurableSet]
  have hEvO : ∀ᶠ n in atTop, p₀ - 3 * ε / 4 < (μ_pi n).real (Z_pi n ⁻¹' O_set) := by
    have h1 := Filter.eventually_lt_of_lt_liminf
      ((by linarith [hO_nu_ge] : p₀ - 3 * ε / 4 < (ν_pi : Measure (ι → ℝ)).real O_set).trans_le
        (le_liminf_measureReal_open hZ_pi_tendsto hO_open))
      (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩)
    exact h1.mono fun n hn ↦ by rwa [← hmap_real n hO_open.measurableSet]
  have hEvR : ∀ᶠ n in atTop,
      (μ_pi n).real {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖} < ε / 4 :=
    hR_pi.eventually (gt_mem_nhds (by positivity))
  rcases eventually_atTop.mp (hEvU.and (hEvF.and (hEvO.and hEvR))) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hnU, hnF, hnO, hnR⟩
  have hup_sub : {b : ι → B n | η < Φ (fun a ↦ g (Z n (b a)) + R n (b a))} ⊆
      (Z_pi n ⁻¹' Uᶜ) ∪ {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖} ∪ (Z_pi n ⁻¹' F_set) := by
    intro b hb
    by_cases hbu : Z_pi n b ∈ U
    · by_cases hbr : δ < ‖fun a ↦ R n (b a)‖
      · exact Or.inl (Or.inr hbr)
      · right
        have hsub_eq : (fun a ↦ g (Z n (b a)) + R n (b a)) - G (Z_pi n b) =
            fun a ↦ R n (b a) := by ext a; simp [G, Z_pi]
        have hclose := htube (G (Z_pi n b)) ⟨Z_pi n b, hU_sub_K hbu, rfl⟩
          (fun a ↦ g (Z n (b a)) + R n (b a)) (by rw [hsub_eq]; exact not_lt.mp hbr)
        simp only [mem_preimage, F_set, mem_ofPred_eq] at hb ⊢
        linarith [(abs_lt.mp hclose).2]
    · exact Or.inl (Or.inl hbu)
  have hlo_sub : Z_pi n ⁻¹' O_set ⊆
      {b : ι → B n | η < Φ (fun a ↦ g (Z n (b a)) + R n (b a))} ∪
        {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖} := by
    intro b ⟨hbu, hbf⟩
    by_cases hbr : δ < ‖fun a ↦ R n (b a)‖
    · exact Or.inr hbr
    · left
      have hsub_eq : (fun a ↦ g (Z n (b a)) + R n (b a)) - G (Z_pi n b) =
          fun a ↦ R n (b a) := by ext a; simp [G, Z_pi]
      have hclose := htube (G (Z_pi n b)) ⟨Z_pi n b, hU_sub_K hbu, rfl⟩
        (fun a ↦ g (Z n (b a)) + R n (b a)) (by rw [hsub_eq]; exact not_lt.mp hbr)
      simp only [mem_ofPred_eq] at hbf ⊢
      linarith [(abs_lt.mp hclose).1]
  have hup_le : p_n n ≤ (μ_pi n).real (Z_pi n ⁻¹' Uᶜ) +
      (μ_pi n).real {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖} +
      (μ_pi n).real (Z_pi n ⁻¹' F_set) :=
    (measureReal_mono hup_sub).trans
      ((measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _))
  have hlo_le : (μ_pi n).real (Z_pi n ⁻¹' O_set) ≤
      p_n n + (μ_pi n).real {b : ι → B n | δ < ‖fun a ↦ R n (b a)‖} :=
    (measureReal_mono hlo_sub).trans (measureReal_union_le _ _)
  change dist (p_n n) p₀ < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_strictMono_subseq {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ a (φ (ψ k))) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hfreq⟩
  choose next hnext_ge hnext_dist using hfreq
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next (prev + 1)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hnext_ge (φ k + 1))
  have hφ_dist : ∀ k : ℕ, ε ≤ dist (a (φ k)) L := fun k ↦ by
    cases k <;> [exact hnext_dist 0; exact hnext_dist (φ _ + 1)]
  rcases h φ hφ_strict with ⟨ψ, _, hψ_lim⟩
  rcases eventually_atTop.mp (Metric.tendsto_nhds.mp hψ_lim ε hε) with ⟨K, hK⟩
  linarith [hφ_dist (ψ K), hK K le_rfl]

/-- Outer-integral finite-product Portmanteau transfer: given one-dimensional conditional weak
convergence in probability of $Z_n(\omega, \cdot)$ to $\nu_{\mathrm{real}}$ and uniform-norm
remainders $R_n(\omega, \cdot)$ vanishing in probability in a normed space $E$, the $P$-expected
product tail probabilities of $\Phi(g(Z_n) + R_n)$ converge to the limiting product tail
probability at every continuity point $\eta$ of $\Phi \circ g^{\otimes \iota}$. -/
theorem tendsto_integral_pi_prob_gt_of_tendstoInProbDist_add {Ω E ι : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [Fintype ι]
    {B : ℕ → Type*} [∀ n, MeasurableSpace (B n)]
    {μ : ∀ n, ProbabilityMeasure (B n)} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ∀ n, Ω → B n → ℝ} {R : ∀ n, Ω → B n → E}
    {ν_real : ProbabilityMeasure ℝ} {g : ℝ → E} {Φ : (ι → E) → ℝ} {η : ℝ}
    (hg : Continuous g) (hΦ : Continuous Φ)
    (hZ_meas : ∀ n ω, AEMeasurable (Z n ω) (μ n))
    (hp_meas : ∀ n, AEStronglyMeasurable
      (fun ω ↦ (Measure.pi fun _ : ι ↦ (μ n : Measure (B n))).real
        {b | η < Φ (fun a ↦ g (Z n ω (b a)) + R n ω (b a))}) P)
    (hZ : TendstoInProbDist (fun n ω ↦ (μ n).map (Z n ω)) ν_real P)
    (hR : ∀ δ > 0, TendstoInMeasure P
      (fun n ω ↦ (μ n : Measure (B n)).real {b | δ < ‖R n ω b‖}) atTop 0)
    (hη : (Measure.pi fun _ : ι ↦ (ν_real : Measure ℝ)) {z | Φ (fun a ↦ g (z a)) = η} = 0) :
    Tendsto
      (fun n ↦ ∫ ω, (Measure.pi fun _ : ι ↦ (μ n : Measure (B n))).real
        {b | η < Φ (fun a ↦ g (Z n ω (b a)) + R n ω (b a))} ∂P)
      atTop
      (𝓝 ((Measure.pi fun _ : ι ↦ (ν_real : Measure ℝ)).real
        {z | η < Φ (fun a ↦ g (z a))})) := by
  refine tendsto_of_strictMono_subseq fun φ hφ ↦ ?_
  rcases hZ φ hφ with ⟨ψ₁, hψ₁, haeZ⟩
  have hR_sub : ∀ m : ℕ, TendstoInMeasure P
      (fun k ω ↦ (μ (φ (ψ₁ k)) : Measure (B (φ (ψ₁ k)))).real
        {b | (1 : ℝ) / ((m : ℝ) + 1) < ‖R (φ (ψ₁ k)) ω b‖}) atTop 0 := fun m ↦
    (hR ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)).comp ((hφ.comp hψ₁).tendsto_atTop)
  rcases exists_subseq_ae_tendsto_forall_of_tendstoInMeasure hR_sub with ⟨ψ₂, hψ₂, haeR⟩
  refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, ?_⟩
  have hae_lim : ∀ᵐ ω ∂P, Tendsto
      (fun j ↦ (Measure.pi fun _ : ι ↦ (μ (φ (ψ₁ (ψ₂ j))) : Measure (B (φ (ψ₁ (ψ₂ j)))))).real
        {b | η < Φ (fun a ↦ g (Z (φ (ψ₁ (ψ₂ j))) ω (b a)) + R (φ (ψ₁ (ψ₂ j))) ω (b a))})
      atTop
      (𝓝 ((Measure.pi fun _ : ι ↦ (ν_real : Measure ℝ)).real
        {z | η < Φ (fun a ↦ g (z a))})) := by
    filter_upwards [haeZ, haeR] with ω hωZ hωR
    have hωR' : ∀ δ > 0, Tendsto
        (fun j ↦ (μ (φ (ψ₁ (ψ₂ j))) : Measure (B (φ (ψ₁ (ψ₂ j))))).real
          {b | δ < ‖R (φ (ψ₁ (ψ₂ j))) ω b‖}) atTop (𝓝 0) := fun δ hδ ↦ by
      rcases exists_nat_one_div_lt hδ with ⟨m, hm⟩
      exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
        (fun _ ↦ measureReal_mono fun _ hb ↦ lt_trans hm hb) (hωR m)
    exact tendsto_pi_prob_gt_of_tendsto_add hg hΦ
      (fun j ↦ hZ_meas (φ (ψ₁ (ψ₂ j))) ω) (hωZ.comp hψ₂.tendsto_atTop) hωR' hη
  have hdct := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    (fun j ↦ hp_meas (φ (ψ₁ (ψ₂ j)))) (integrable_const (1 : ℝ))
    (fun j ↦ Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one_prob _ _)
    hae_lim
  simpa using hdct

end PiPortmanteauTransfer

end ProbabilityTheory
