module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Measurable Exponentially Tempered Norm Families

This module develops measurable exponentially tempered families of seminorms $t \mapsto \|\cdot\|_t$
on a normed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ satisfying uniform lower
norm bounds $\|x\| \le \|x\|_t$ and exponentially tempered upper bounds
$\|x\|_t \le C e^{\varepsilon |t|} \|x\|$, together with measurability along strongly measurable
functions, Bochner and interval integral triangle inequalities, and constant/exponentially weighted
benchmark examples.

## Main definitions

- `PaperLib.MeasureTheory.IsTimedNormFamily`, `PaperLib.MeasureTheory.HasTimedNormFamily`:
  measurable families of seminorms $t \mapsto \|\cdot\|_t$ satisfying
  $\|x\| \le \|x\|_t \le C e^{\varepsilon |t|} \|x\|$.
- `PaperLib.MeasureTheory.constTimedNormFamily`,
  `PaperLib.MeasureTheory.expWeightedTimedNormFamily`: canonical constant and exponentially
  weighted benchmark examples.

## Main results

- `PaperLib.MeasureTheory.HasTimedNormFamily.continuous_eval`,
  `PaperLib.MeasureTheory.HasTimedNormFamily.eq_zero_iff`,
  `PaperLib.MeasureTheory.HasTimedNormFamily.measurable_eval`,
  `PaperLib.MeasureTheory.HasTimedNormFamily.aestronglyMeasurable_eval`: continuity in $x$,
  definiteness, and measurability of $t \mapsto \|f(t)\|_t$ for strongly measurable functions.
- `PaperLib.MeasureTheory.HasTimedNormFamily.eval_integral_le`,
  `PaperLib.MeasureTheory.HasTimedNormFamily.eval_intervalIntegral_le`: Bochner and interval
  integral triangle inequalities for $\|\cdot\|_t$.

## References

- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes in
  Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
- L. Barreira and C. Valls, *Robustness of nonuniform exponential dichotomies in Banach spaces*,
  J. Differential Equations **244** (2008), 2407–2447, doi:10.1016/j.jde.2008.02.028.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, doi:10.1017/CBO9780511809187.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Measurable exponentially tempered norm families -/

section TimedNormFamily

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A measurable family of seminorms $t \mapsto \|\cdot\|_t$ on $X$ with uniform lower norm
bound $\|x\| \le \|x\|_t$ and exponentially tempered upper bound
$\|x\|_t \le C e^{\varepsilon |t|} \|x\|$ for constants $C > 0$ and $\varepsilon \ge 0$. -/
@[expose] def IsTimedNormFamily (pNorm : ℝ → Seminorm 𝕜 X) (C ε : ℝ) : Prop :=
  0 < C ∧ 0 ≤ ε ∧
    (∀ t x, ‖x‖ ≤ pNorm t x ∧ pNorm t x ≤ C * Real.exp (ε * |t|) * ‖x‖) ∧
    (∀ x, Measurable (fun t ↦ pNorm t x))

lemma isTimedNormFamily_def (pNorm : ℝ → Seminorm 𝕜 X) (C ε : ℝ) :
    IsTimedNormFamily pNorm C ε =
      (0 < C ∧ 0 ≤ ε ∧
        (∀ t x, ‖x‖ ≤ pNorm t x ∧ pNorm t x ≤ C * Real.exp (ε * |t|) * ‖x‖) ∧
        (∀ x, Measurable (fun t ↦ pNorm t x))) := rfl

lemma isTimedNormFamily_iff {pNorm : ℝ → Seminorm 𝕜 X} {C ε : ℝ} :
    IsTimedNormFamily pNorm C ε ↔
      0 < C ∧ 0 ≤ ε ∧
        (∀ t x, ‖x‖ ≤ pNorm t x ∧ pNorm t x ≤ C * Real.exp (ε * |t|) * ‖x‖) ∧
        (∀ x, Measurable (fun t ↦ pNorm t x)) := Iff.rfl

/-- Existential predicate asserting that `pNorm` is a measurable exponentially tempered norm
family for some constants $C > 0$ and $\varepsilon \ge 0$. -/
@[expose] def HasTimedNormFamily (pNorm : ℝ → Seminorm 𝕜 X) : Prop :=
  ∃ C ε, IsTimedNormFamily pNorm C ε

lemma hasTimedNormFamily_def (pNorm : ℝ → Seminorm 𝕜 X) :
    HasTimedNormFamily pNorm = ∃ C ε, IsTimedNormFamily pNorm C ε := rfl

lemma hasTimedNormFamily_iff {pNorm : ℝ → Seminorm 𝕜 X} :
    HasTimedNormFamily pNorm ↔ ∃ C ε, IsTimedNormFamily pNorm C ε := Iff.rfl

namespace IsTimedNormFamily

variable {pNorm : ℝ → Seminorm 𝕜 X} {C ε : ℝ} (h : IsTimedNormFamily pNorm C ε)

include h

lemma pos : 0 < C := h.1

lemma nonneg : 0 ≤ ε := h.2.1

lemma norm_le (t : ℝ) (x : X) : ‖x‖ ≤ pNorm t x := (h.2.2.1 t x).1

lemma le_mul_exp (t : ℝ) (x : X) : pNorm t x ≤ C * Real.exp (ε * |t|) * ‖x‖ :=
  (h.2.2.1 t x).2

lemma measurable (x : X) : Measurable (fun t ↦ pNorm t x) := h.2.2.2 x

lemma hasTimedNormFamily : HasTimedNormFamily pNorm := ⟨C, ε, h⟩

/-- For each fixed $t \in \mathbb{R}$, $x \mapsto \|x\|_t$ is Lipschitz continuous on $X$. -/
theorem continuous_eval (t : ℝ) : Continuous (pNorm t) := by
  let K : ℝ≥0 := ⟨C * Real.exp (ε * |t|), mul_nonneg h.pos.le (Real.exp_nonneg _)⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_sub_map_le_sub (pNorm t) x y).trans (h.le_mul_exp t (x - y))

end IsTimedNormFamily

namespace HasTimedNormFamily

variable {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm)

include h

lemma norm_le (t : ℝ) (x : X) : ‖x‖ ≤ pNorm t x :=
  let ⟨_, _, h'⟩ := h; h'.norm_le t x

lemma measurable (x : X) : Measurable (fun t ↦ pNorm t x) :=
  let ⟨_, _, h'⟩ := h; h'.measurable x

theorem continuous_eval (t : ℝ) : Continuous (pNorm t) :=
  let ⟨_, _, h'⟩ := h; h'.continuous_eval t

/-- For a timed norm family, $\|x\|_t = 0$ if and only if $x = 0$. -/
@[simp]
theorem eq_zero_iff (t : ℝ) (x : X) : pNorm t x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg x)), fun hx ↦ ?_⟩
  · exact hx ▸ h.norm_le t x
  · rw [hx, map_zero]

end HasTimedNormFamily

end TimedNormFamily

/-! ### 2. Measurability and Bochner integral inequalities -/

section MeasurabilityAndIntegral

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma measurable_eval_simpleFunc {pNorm : ℝ → Seminorm 𝕜 X}
    (h : HasTimedNormFamily pNorm) (s : SimpleFunc ℝ X) :
    Measurable (fun t ↦ pNorm t (s t)) := by
  have h_eq : (fun t ↦ pNorm t (s t)) =
      fun t ↦ ∑ x ∈ s.range, (s ⁻¹' {x}).indicator (fun r ↦ pNorm r x) t := by
    ext t
    rw [Finset.sum_eq_single (s t)]
    · simp
    · intro x _ hx
      simp [Set.indicator_of_notMem, hx.symm]
    · intro hmem
      exact False.elim (hmem (SimpleFunc.mem_range_self s t))
  rw [h_eq]
  exact Finset.measurable_sum _ fun x _ ↦ (h.measurable x).indicator (s.measurableSet_fiber x)

/-- If `pNorm` is a timed norm family and $f : \mathbb{R} \to X$ is strongly measurable, then
$t \mapsto \|f(t)\|_t$ is measurable. -/
theorem HasTimedNormFamily.measurable_eval {pNorm : ℝ → Seminorm 𝕜 X}
    (h : HasTimedNormFamily pNorm) {f : ℝ → X} (hf : StronglyMeasurable f) :
    Measurable (fun t ↦ pNorm t (f t)) := by
  refine measurable_of_tendsto_metrizable (fun n ↦ measurable_eval_simpleFunc h (hf.approx n)) ?_
  rw [tendsto_pi_nhds]
  intro t
  exact ((h.continuous_eval t).tendsto (f t)).comp (hf.tendsto_approx t)

/-- If `pNorm` is a timed norm family and $f : \mathbb{R} \to X$ is $\mu$-a.e. strongly measurable,
then $t \mapsto \|f(t)\|_t$ is $\mu$-a.e. strongly measurable. -/
theorem HasTimedNormFamily.aestronglyMeasurable_eval {pNorm : ℝ → Seminorm 𝕜 X}
    (h : HasTimedNormFamily pNorm) {μ : Measure ℝ} {f : ℝ → X}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t ↦ pNorm t (f t)) μ := by
  refine (h.measurable_eval hf.stronglyMeasurable_mk).aestronglyMeasurable.congr ?_
  exact hf.ae_eq_mk.mono fun t ht ↦ congrArg (pNorm t) ht.symm

end MeasurabilityAndIntegral

section TimedNormSliceHelper

private structure TimedNormSlice {𝕜 : Type*} (X : Type*) [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) where
  toX : X

section Algebraic

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

private lemma timedNormSlice_injective (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Function.Injective (TimedNormSlice.toX : TimedNormSlice X pNorm t → X) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg TimedNormSlice.mk h

private instance instZeroTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Zero (TimedNormSlice X pNorm t) := ⟨⟨0⟩⟩

private instance instAddTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Add (TimedNormSlice X pNorm t) := ⟨fun x y ↦ ⟨x.toX + y.toX⟩⟩

private instance instNegTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Neg (TimedNormSlice X pNorm t) := ⟨fun x ↦ ⟨-x.toX⟩⟩

private instance instSubTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Sub (TimedNormSlice X pNorm t) := ⟨fun x y ↦ ⟨x.toX - y.toX⟩⟩

private instance instNSMulTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    SMul ℕ (TimedNormSlice X pNorm t) := ⟨fun n x ↦ ⟨n • x.toX⟩⟩

private instance instZSMulTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    SMul ℤ (TimedNormSlice X pNorm t) := ⟨fun z x ↦ ⟨z • x.toX⟩⟩

private instance instSMulTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    SMul 𝕜 (TimedNormSlice X pNorm t) := ⟨fun c x ↦ ⟨c • x.toX⟩⟩

private instance instAddCommGroupTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    AddCommGroup (TimedNormSlice X pNorm t) :=
  Function.Injective.addCommGroup TimedNormSlice.toX (timedNormSlice_injective pNorm t)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Module 𝕜 (TimedNormSlice X pNorm t) :=
  Function.Injective.module 𝕜 ⟨⟨TimedNormSlice.toX, rfl⟩, fun _ _ ↦ rfl⟩
    (timedNormSlice_injective pNorm t) (fun _ _ ↦ rfl)

private instance instNormTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Norm (TimedNormSlice X pNorm t) := ⟨fun x ↦ pNorm t x.toX⟩

private instance (priority := 90) instModuleRealTimedNormSlice (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    Module ℝ (TimedNormSlice X pNorm t) :=
  Module.restrictScalars ℝ 𝕜 (TimedNormSlice X pNorm t)

private instance (priority := 90) instIsScalarTowerRealTimedNormSlice
    (pNorm : ℝ → Seminorm 𝕜 X) (t : ℝ) :
    IsScalarTower ℝ 𝕜 (TimedNormSlice X pNorm t) :=
  @IsScalarTower.mk ℝ 𝕜 (TimedNormSlice X pNorm t) _ _
    (instModuleRealTimedNormSlice pNorm t).toSMul (fun r c x ↦ by
      change (r • c) • x = (algebraMap ℝ 𝕜 r) • (c • x)
      rw [Algebra.smul_def, mul_smul])

end Algebraic

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma timedNormSliceCore {pNorm : ℝ → Seminorm 𝕜 X}
    (h : HasTimedNormFamily pNorm) (t : ℝ) :
    NormedSpace.Core 𝕜 (TimedNormSlice X pNorm t) where
  norm_nonneg x := apply_nonneg (pNorm t) x.toX
  norm_triangle x y := map_add_le_add (pNorm t) x.toX y.toX
  norm_smul c x := map_smul_eq_mul (pNorm t) c x.toX
  norm_eq_zero_iff x := by
    change pNorm t x.toX = 0 ↔ x = ⟨0⟩
    rw [h.eq_zero_iff t x.toX]
    exact ⟨fun hx ↦ timedNormSlice_injective pNorm t hx, fun hx ↦ congrArg TimedNormSlice.toX hx⟩

private noncomputable instance instNormedAddCommGroupTimedNormSlice {pNorm : ℝ → Seminorm 𝕜 X}
    [h : Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    NormedAddCommGroup (TimedNormSlice X pNorm t) :=
  NormedAddCommGroup.ofCore (timedNormSliceCore h.out t)

private noncomputable instance instNormedSpaceTimedNormSlice {pNorm : ℝ → Seminorm 𝕜 X}
    [h : Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    NormedSpace 𝕜 (TimedNormSlice X pNorm t) :=
  NormedSpace.ofCore (timedNormSliceCore h.out t)

private noncomputable def toTimedNormSlice {pNorm : ℝ → Seminorm 𝕜 X}
    [h : Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    X →L[𝕜] TimedNormSlice X pNorm t :=
  let C := Classical.choose h.out
  let ε := Classical.choose (Classical.choose_spec h.out)
  let hCε := Classical.choose_spec (Classical.choose_spec h.out)
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (C * Real.exp (ε * |t|))
    (fun x ↦ hCε.le_mul_exp t x)

private noncomputable def ofTimedNormSlice {pNorm : ℝ → Seminorm 𝕜 X}
    [h : Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    TimedNormSlice X pNorm t →L[𝕜] X :=
  LinearMap.mkContinuous
    { toFun := TimedNormSlice.toX
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun x ↦ by
      change ‖x.toX‖ ≤ 1 * pNorm t x.toX
      rw [one_mul]
      exact h.out.norm_le t x.toX)

private instance instCompleteSpaceTimedNormSlice [CompleteSpace X] {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    CompleteSpace (TimedNormSlice X pNorm t) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let f : TimedNormSlice X pNorm t →L[𝕜] X := ofTimedNormSlice t
  let g : X →L[𝕜] TimedNormSlice X pNorm t := toTimedNormSlice t
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (f.uniformContinuous.comp_cauchySeq hu)
  exact ⟨g x, (g.continuous.tendsto x).comp hx⟩

private instance (priority := 90) instNormedSpaceRealTimedNormSlice {pNorm : ℝ → Seminorm 𝕜 X}
    [Fact (HasTimedNormFamily pNorm)] (t : ℝ) :
    NormedSpace ℝ (TimedNormSlice X pNorm t) :=
  { toModule := instModuleRealTimedNormSlice pNorm t
    norm_smul_le := fun r x ↦ by
      change ‖(algebraMap ℝ 𝕜 r) • x‖ ≤ ‖r‖ * ‖x‖
      rw [norm_smul, norm_algebraMap'] }

/-- Triangle inequality for the Bochner integral with respect to the time-dependent norm
$\|\cdot\|_t$. -/
theorem HasTimedNormFamily.eval_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm) (t : ℝ)
    {f : α → X} (hf : Integrable f μ) :
    pNorm t (∫ a, f a ∂μ) ≤ ∫ a, pNorm t (f a) ∂μ := by
  by_cases hX : CompleteSpace X
  · let instComplete : CompleteSpace X := hX
    let instFact : Fact (HasTimedNormFamily pNorm) := ⟨h⟩
    let L : X →L[ℝ] TimedNormSlice X pNorm t := (toTimedNormSlice (𝕜 := 𝕜) t).restrictScalars ℝ
    change ‖L (∫ a, f a ∂μ)‖ ≤ ∫ a, ‖L (f a)‖ ∂μ
    rw [← L.integral_comp_comm hf]
    exact norm_integral_le_integral_norm _
  · rw [integral_of_not_completeSpace hX, map_zero]
    exact integral_nonneg fun a ↦ apply_nonneg (pNorm t) (f a)

/-- Triangle inequality for the interval integral with respect to the time-dependent norm
$\|\cdot\|_t$. -/
theorem HasTimedNormFamily.eval_intervalIntegral_le [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {pNorm : ℝ → Seminorm 𝕜 X} (h : HasTimedNormFamily pNorm) (t a b : ℝ) (hab : a ≤ b)
    {f : ℝ → X} (hf : IntervalIntegrable f volume a b) :
    pNorm t (∫ s in a..b, f s) ≤ ∫ s in a..b, pNorm t (f s) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact h.eval_integral_le t ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf)

end TimedNormSliceHelper

/-! ### 3. Benchmark norm families -/

section BenchmarkWitnesses

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Constant timed norm family $t \mapsto \|\cdot\|_X$. -/
@[expose] def constTimedNormFamily : ℝ → Seminorm 𝕜 X := fun _ ↦ normSeminorm 𝕜 X

lemma constTimedNormFamily_def :
    constTimedNormFamily 𝕜 X = fun _ ↦ normSeminorm 𝕜 X := rfl

@[simp, grind =]
lemma constTimedNormFamily_apply (t : ℝ) (x : X) : constTimedNormFamily 𝕜 X t x = ‖x‖ := rfl

/-- The constant norm family satisfies `IsTimedNormFamily` with constants $C = 1$ and
$\varepsilon = 0$. -/
theorem isTimedNormFamily_const : IsTimedNormFamily (constTimedNormFamily 𝕜 X) 1 0 :=
  ⟨zero_lt_one, le_rfl, fun _ _ ↦ by simp, fun _ ↦ measurable_const⟩

lemma hasTimedNormFamily_const : HasTimedNormFamily (constTimedNormFamily 𝕜 X) :=
  (isTimedNormFamily_const 𝕜 X).hasTimedNormFamily

/-- Exponentially weighted timed norm family $t \mapsto e^{\varepsilon |t|} \|\cdot\|_X$. -/
@[expose] noncomputable def expWeightedTimedNormFamily (ε : ℝ) : ℝ → Seminorm 𝕜 X :=
  fun t ↦ (Real.exp (ε * |t|)).toNNReal • normSeminorm 𝕜 X

lemma expWeightedTimedNormFamily_def (ε : ℝ) :
    expWeightedTimedNormFamily 𝕜 X ε =
      fun t ↦ (Real.exp (ε * |t|)).toNNReal • normSeminorm 𝕜 X := rfl

@[simp, grind =]
lemma expWeightedTimedNormFamily_apply (ε t : ℝ) (x : X) :
    expWeightedTimedNormFamily 𝕜 X ε t x = Real.exp (ε * |t|) * ‖x‖ := by
  change (Real.exp (ε * |t|)).toNNReal • ‖x‖ = Real.exp (ε * |t|) * ‖x‖
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_nonneg _)]

/-- For $\varepsilon \ge 0$, the exponentially weighted norm family satisfies `IsTimedNormFamily`
with constants $C = 1$ and $\varepsilon$. -/
theorem isTimedNormFamily_expWeighted {ε : ℝ} (hε : 0 ≤ ε) :
    IsTimedNormFamily (expWeightedTimedNormFamily 𝕜 X ε) 1 ε :=
  ⟨zero_lt_one, hε, fun t x ↦ by
    simp only [expWeightedTimedNormFamily_apply, one_mul]
    exact ⟨le_mul_of_one_le_left (norm_nonneg x)
      (Real.one_le_exp (mul_nonneg hε (abs_nonneg t))), le_rfl⟩,
    fun x ↦ by simp only [expWeightedTimedNormFamily_apply]; fun_prop⟩

lemma hasTimedNormFamily_expWeighted {ε : ℝ} (hε : 0 ≤ ε) :
    HasTimedNormFamily (expWeightedTimedNormFamily 𝕜 X ε) :=
  (isTimedNormFamily_expWeighted 𝕜 X hε).hasTimedNormFamily

end BenchmarkWitnesses

end PaperLib.MeasureTheory
