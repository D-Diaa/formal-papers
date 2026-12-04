/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.MarkovProcess.CountableQMatrix
public import PaperLib.Probability.MarkovProcess.JumpChainPath
public import PaperLib.Probability.MarkovProcess.MinimalTransition
public import PaperLib.Probability.MarkovProcess.KolmogorovSemigroup
public import PaperLib.Probability.MarkovProcess.KolmogorovForward

/-!
# Excessive Functions, Excessive Measures, and Transition Duality

This module develops semigroup potential theory and time-reversal duality for continuous-time
Markov chains governed by a sub-conservative `Q`-matrix `Q : QMatrix S` on a countable discrete
state space `S`:
1. **`Q`-excessive and `Q`-harmonic functions**: `ProbabilityTheory.QMatrix.IsExcessiveFn` and
   `ProbabilityTheory.QMatrix.IsHarmonicFn`, including closure under nonnegative linear
   combinations, pointwise infima, `Filter.liminf`, and the resolvent columns
   `x ↦ Q.resolventENN x z`.
2. **`Q`-excessive and stationary measures**: `ProbabilityTheory.QMatrix.IsExcessiveMeasure` and
   `ProbabilityTheory.QMatrix.IsCTMCStationaryMeasure`, including closure under nonnegative
   linear combinations, `Filter.liminf`, and the resolvent rows `y ↦ Q.resolventENN x y`.
3. **Time-reversal duality (`Q.dual`)**: using forward and backward Volterra minimality, we
   prove the sub-duality inequality
   `ENNReal.ofReal (π x) * Q.transProbENN t x y ≤ ENNReal.ofReal (π y) * Q̂.transProbENN t y x`
   for every strictly positive `Q`-subinvariant weight `π`, deduce that `x ↦ ENNReal.ofReal (π x)`
   is a `Q`-excessive measure, and establish exact transition and resolvent duality
   `π x * P_t(x, y) = π y * P̂_t(y, x)` and `π x * G(x, y) = π y * Ĝ(y, x)` when `(Q̂)̂ = Q`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.QMatrix

/-! ### Excessive and harmonic functions -/

section ExcessiveFunctions

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- A nonnegative function `f : S → ℝ≥0∞` is `Q`-excessive if `∑' y, P_t^∞(x, y) f(y) ≤ f(x)`
for every `t ≥ 0` and `x ∈ S`. -/
def IsExcessiveFn (f : S → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ≥0) (x : S), (∑' y : S, Q.transProbENN t x y * f y) ≤ f x

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsExcessiveFn`. -/
lemma isExcessiveFn_def (f : S → ℝ≥0∞) :
    Q.IsExcessiveFn f ↔ ∀ (t : ℝ≥0) (x : S), (∑' y : S, Q.transProbENN t x y * f y) ≤ f x :=
  Iff.rfl

/-- A nonnegative function `f : S → ℝ≥0∞` is `Q`-harmonic if `∑' y, P_t^∞(x, y) f(y) = f(x)`
for every `t ≥ 0` and `x ∈ S`. -/
def IsHarmonicFn (f : S → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ≥0) (x : S), (∑' y : S, Q.transProbENN t x y * f y) = f x

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsHarmonicFn`. -/
lemma isHarmonicFn_def (f : S → ℝ≥0∞) :
    Q.IsHarmonicFn f ↔ ∀ (t : ℝ≥0) (x : S), (∑' y : S, Q.transProbENN t x y * f y) = f x :=
  Iff.rfl

/-- Every `Q`-harmonic function is `Q`-excessive. -/
lemma IsHarmonicFn.isExcessiveFn {f : S → ℝ≥0∞} (hf : Q.IsHarmonicFn f) :
    Q.IsExcessiveFn f :=
  fun t x ↦ (hf t x).le

/-- The identically zero function is `Q`-harmonic. -/
@[simp]
lemma isHarmonicFn_zero : Q.IsHarmonicFn 0 := by
  intro t x
  simp

/-- The identically zero function is `Q`-excessive. -/
@[simp]
lemma isExcessiveFn_zero : Q.IsExcessiveFn 0 :=
  (isHarmonicFn_zero Q).isExcessiveFn

/-- Every nonnegative constant function is `Q`-excessive because `∑' y, P_t^∞(x, y) ≤ 1`. -/
lemma isExcessiveFn_const (c : ℝ≥0∞) : Q.IsExcessiveFn (fun _ ↦ c) := by
  intro t x
  rw [ENNReal.tsum_mul_right]
  exact (mul_le_mul_left (Q.tsum_transProbENN_le_one t x) c).trans (by simp)

/-- Pointwise sum of two `Q`-excessive functions is `Q`-excessive. -/
lemma isExcessiveFn_add {f g : S → ℝ≥0∞} (hf : Q.IsExcessiveFn f) (hg : Q.IsExcessiveFn g) :
    Q.IsExcessiveFn (f + g) := by
  intro t x
  have hfun : (fun y : S ↦ Q.transProbENN t x y * (f + g) y) =
      fun y : S ↦ Q.transProbENN t x y * f y + Q.transProbENN t x y * g y := by
    funext y
    exact mul_add _ _ _
  rw [hfun, tsum_add]
  exact add_le_add (hf t x) (hg t x)

/-- Nonnegative scalar multiple of a `Q`-excessive function is `Q`-excessive. -/
lemma isExcessiveFn_smul (c : ℝ≥0∞) {f : S → ℝ≥0∞} (hf : Q.IsExcessiveFn f) :
    Q.IsExcessiveFn (fun x ↦ c * f x) := by
  intro t x
  have hfun : (fun y : S ↦ Q.transProbENN t x y * (c * f y)) =
      fun y : S ↦ c * (Q.transProbENN t x y * f y) := by
    funext y; ring
  rw [hfun, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (hf t x) c

/-- Pointwise infimum of two `Q`-excessive functions is `Q`-excessive. -/
lemma isExcessiveFn_inf {f g : S → ℝ≥0∞} (hf : Q.IsExcessiveFn f) (hg : Q.IsExcessiveFn g) :
    Q.IsExcessiveFn (fun x ↦ f x ⊓ g x) := by
  intro t x
  refine le_inf ?_ ?_
  · exact (tsum_le_tsum fun y ↦ mul_le_mul_right inf_le_left _).trans (hf t x)
  · exact (tsum_le_tsum fun y ↦ mul_le_mul_right inf_le_right _).trans (hg t x)

private lemma ennreal_const_mul_liminf {c : ℝ≥0∞} (hc : c ≠ ⊤) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop = liminf (fun n ↦ c * u n) atTop := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · simp only [Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
    congr 1; funext n
    rw [ENNReal.mul_iInf (fun htop ↦ absurd htop hc)]
    congr 1; funext k
    by_cases hk : n ≤ k
    · simp [hk]
    · simp [hk, ENNReal.mul_top hc0]

/-- Fatou's lemma preserves `Q`-excessiveness under `Filter.liminf`. -/
lemma isExcessiveFn_liminf {f : ℕ → S → ℝ≥0∞} (hf : ∀ n, Q.IsExcessiveFn (f n)) :
    Q.IsExcessiveFn (fun x ↦ liminf (fun n ↦ f n x) atTop) := by
  intro t x
  dsimp only
  have hterm : ∀ y : S, Q.transProbENN t x y * liminf (fun n ↦ f n y) atTop =
      liminf (fun n ↦ Q.transProbENN t x y * f n y) atTop :=
    fun y ↦ ennreal_const_mul_liminf (Q.transProbENN_ne_top t x y) (fun n ↦ f n y)
  simp_rw [hterm, ← lintegral_count]
  refine (lintegral_liminf_le (fun n ↦ Measurable.of_discrete)).trans ?_
  exact Filter.liminf_le_liminf (.of_forall fun n ↦ by
    simpa only [lintegral_count] using hf n t x)

/-- For every target state `z ∈ S`, the resolvent column `x ↦ Q.resolventENN x z` is
`Q`-excessive. -/
theorem isExcessiveFn_resolvent_col (z : S) :
    Q.IsExcessiveFn (fun x ↦ Q.resolventENN x z) := by
  intro t x
  dsimp only
  simp_rw [Q.resolventENN_def]
  have hm_y : ∀ y : S,
      Measurable (fun u : ℝ ↦ Q.transProbENN t x y * Q.transProbENN u.toNNReal y z) :=
    fun y ↦ measurable_const.mul (Q.measurable_transProbENN_real y z)
  have h1 :
      (∑' y : S, Q.transProbENN t x y * ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN u.toNNReal y z) =
      ∑' y : S, ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN t x y * Q.transProbENN u.toNNReal y z := by
    refine tsum_congr fun y ↦ ?_
    rw [← lintegral_const_mul _ (Q.measurable_transProbENN_real y z)]
  rw [h1, ← lintegral_tsum (fun y ↦ (hm_y y).aemeasurable)]
  have hck :
      (∫⁻ u in Set.Ioi (0 : ℝ), ∑' y : S, Q.transProbENN t x y * Q.transProbENN u.toNNReal y z) =
      ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (t + u.toNNReal) x z := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    exact (Q.transProbENN_add t u.toNNReal x z).symm
  rw [hck]
  -- Shift `u ↦ (t : ℝ) + u` on `Set.Ioi 0`.
  have hpre : (fun u : ℝ ↦ (t : ℝ) + u) ⁻¹' Set.Ioi (t : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_add_iff_pos_right]
  have hmp : MeasurePreserving (fun u : ℝ ↦ (t : ℝ) + u) volume volume :=
    measurePreserving_add_left volume (t : ℝ)
  have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addLeft (t : ℝ)).measurableEmbedding
    (fun s : ℝ ↦ Q.transProbENN s.toNNReal x z) (Set.Ioi (t : ℝ))
  rw [hpre] at he
  have hcongr :
      (∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (t + u.toNNReal) x z) =
      ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN ((t : ℝ) + u).toNNReal x z := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hnn : t + u.toNNReal = ((t : ℝ) + u).toNNReal := by
      ext
      rw [NNReal.coe_add, Real.coe_toNNReal _ hu.le,
        Real.coe_toNNReal _ (add_nonneg t.coe_nonneg hu.le)]
    rw [hnn]
  rw [hcongr, he]
  exact lintegral_mono_set (Set.Ioi_subset_Ioi t.coe_nonneg)

end ExcessiveFunctions

/-! ### Excessive and stationary measures -/

section ExcessiveMeasures

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- A nonnegative weight `μ : S → ℝ≥0∞` is a `Q`-excessive measure if
`∑' x, μ x * P_t^∞(x, y) ≤ μ y` for every `t ≥ 0` and `y ∈ S`. -/
def IsExcessiveMeasure (μ : S → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ≥0) (y : S), (∑' x : S, μ x * Q.transProbENN t x y) ≤ μ y

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsExcessiveMeasure`. -/
lemma isExcessiveMeasure_def (μ : S → ℝ≥0∞) :
    Q.IsExcessiveMeasure μ ↔ ∀ (t : ℝ≥0) (y : S), (∑' x : S, μ x * Q.transProbENN t x y) ≤ μ y :=
  Iff.rfl

/-- A nonnegative weight `μ : S → ℝ≥0∞` is a `Q`-stationary (invariant) measure if
`∑' x, μ x * P_t^∞(x, y) = μ y` for every `t ≥ 0` and `y ∈ S`. -/
def IsCTMCStationaryMeasure (μ : S → ℝ≥0∞) : Prop :=
  ∀ (t : ℝ≥0) (y : S), (∑' x : S, μ x * Q.transProbENN t x y) = μ y

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.IsCTMCStationaryMeasure`. -/
lemma isCTMCStationaryMeasure_def (μ : S → ℝ≥0∞) :
    Q.IsCTMCStationaryMeasure μ ↔
      ∀ (t : ℝ≥0) (y : S), (∑' x : S, μ x * Q.transProbENN t x y) = μ y :=
  Iff.rfl

/-- Every `Q`-stationary measure is `Q`-excessive. -/
lemma IsCTMCStationaryMeasure.isExcessiveMeasure {μ : S → ℝ≥0∞}
    (hμ : Q.IsCTMCStationaryMeasure μ) :
    Q.IsExcessiveMeasure μ :=
  fun t y ↦ (hμ t y).le

/-- The identically zero measure is `Q`-stationary. -/
@[simp]
lemma isCTMCStationaryMeasure_zero : Q.IsCTMCStationaryMeasure 0 := by
  intro t y
  simp

/-- The identically zero measure is `Q`-excessive. -/
@[simp]
lemma isExcessiveMeasure_zero : Q.IsExcessiveMeasure 0 :=
  (isCTMCStationaryMeasure_zero Q).isExcessiveMeasure

/-- Pointwise sum of two `Q`-excessive measures is `Q`-excessive. -/
lemma isExcessiveMeasure_add {μ ν : S → ℝ≥0∞}
    (hμ : Q.IsExcessiveMeasure μ) (hν : Q.IsExcessiveMeasure ν) :
    Q.IsExcessiveMeasure (μ + ν) := by
  intro t y
  have hfun : (fun x : S ↦ (μ + ν) x * Q.transProbENN t x y) =
      fun x : S ↦ μ x * Q.transProbENN t x y + ν x * Q.transProbENN t x y := by
    funext x
    exact add_mul _ _ _
  rw [hfun, tsum_add]
  exact add_le_add (hμ t y) (hν t y)

/-- Nonnegative scalar multiple of a `Q`-excessive measure is `Q`-excessive. -/
lemma isExcessiveMeasure_smul (c : ℝ≥0∞) {μ : S → ℝ≥0∞} (hμ : Q.IsExcessiveMeasure μ) :
    Q.IsExcessiveMeasure (fun x ↦ c * μ x) := by
  intro t y
  have hfun : (fun x : S ↦ (c * μ x) * Q.transProbENN t x y) =
      fun x : S ↦ c * (μ x * Q.transProbENN t x y) := by
    funext x; ring
  rw [hfun, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (hμ t y) c

/-- Fatou's lemma preserves `Q`-excessive measures under `Filter.liminf`. -/
lemma isExcessiveMeasure_liminf {μ : ℕ → S → ℝ≥0∞} (hμ : ∀ n, Q.IsExcessiveMeasure (μ n)) :
    Q.IsExcessiveMeasure (fun x ↦ liminf (fun n ↦ μ n x) atTop) := by
  intro t y
  dsimp only
  have hterm :
      ∀ x : S, liminf (fun n ↦ μ n x) atTop * Q.transProbENN t x y =
        liminf (fun n ↦ μ n x * Q.transProbENN t x y) atTop := by
    intro x
    rw [mul_comm, ennreal_const_mul_liminf (Q.transProbENN_ne_top t x y)]
    simp_rw [mul_comm]
  simp_rw [hterm, ← lintegral_count]
  refine (lintegral_liminf_le (fun n ↦ Measurable.of_discrete)).trans ?_
  exact Filter.liminf_le_liminf (.of_forall fun n ↦ by
    simpa only [lintegral_count] using hμ n t y)

/-- For every initial state `x ∈ S`, the resolvent row `y ↦ Q.resolventENN x y` is a
`Q`-excessive measure. -/
theorem isExcessiveMeasure_resolvent_row (x : S) :
    Q.IsExcessiveMeasure (fun y ↦ Q.resolventENN x y) := by
  intro t y
  dsimp only
  simp_rw [Q.resolventENN_def]
  have hm_w : ∀ w : S,
      Measurable (fun u : ℝ ↦ Q.transProbENN u.toNNReal x w * Q.transProbENN t w y) :=
    fun w ↦ (Q.measurable_transProbENN_real x w).mul measurable_const
  have h1 :
      (∑' w : S, (∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN u.toNNReal x w) * Q.transProbENN t w y) =
      ∑' w : S, ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN u.toNNReal x w * Q.transProbENN t w y := by
    refine tsum_congr fun w ↦ ?_
    rw [← lintegral_mul_const _ (Q.measurable_transProbENN_real x w)]
  rw [h1, ← lintegral_tsum (fun w ↦ (hm_w w).aemeasurable)]
  have hck :
      (∫⁻ u in Set.Ioi (0 : ℝ), ∑' w : S, Q.transProbENN u.toNNReal x w * Q.transProbENN t w y) =
      ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (u.toNNReal + t) x y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    exact (Q.transProbENN_add u.toNNReal t x y).symm
  rw [hck]
  have hpre : (fun u : ℝ ↦ u + (t : ℝ)) ⁻¹' Set.Ioi (t : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_add_iff_pos_left]
  have hmp : MeasurePreserving (fun u : ℝ ↦ u + (t : ℝ)) volume volume :=
    measurePreserving_add_right volume (t : ℝ)
  have he := hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight (t : ℝ)).measurableEmbedding
    (fun s : ℝ ↦ Q.transProbENN s.toNNReal x y) (Set.Ioi (t : ℝ))
  rw [hpre] at he
  have hcongr :
      (∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (u.toNNReal + t) x y) =
      ∫⁻ u in Set.Ioi (0 : ℝ), Q.transProbENN (u + (t : ℝ)).toNNReal x y := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hnn : u.toNNReal + t = (u + (t : ℝ)).toNNReal := by
      ext
      rw [NNReal.coe_add, Real.coe_toNNReal _ hu.le,
        Real.coe_toNNReal _ (add_nonneg hu.le t.coe_nonneg)]
    rw [hnn]
  rw [hcongr, he]
  exact lintegral_mono_set (Set.Ioi_subset_Ioi t.coe_nonneg)

end ExcessiveMeasures

/-! ### Time-reversal duality and subinvariant weights -/

section Duality

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

/-- **Sub-duality inequality**: for any strictly positive `Q`-subinvariant weight `π : S → ℝ`,
`π(x) P_t^∞(x, y) ≤ π(y) P̂_t^∞(y, x)` for all `t ≥ 0` and `x, y ∈ S`, where `P̂_t^∞` is the
minimal transition function of `Q.dual π`. -/
theorem transProbENN_dual_le (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (t : ℝ≥0) (x y : S) :
    ENNReal.ofReal (π x) * Q.transProbENN t x y ≤
      ENNReal.ofReal (π y) * (Q.dual π hπ_pos hπ_sum hπ_exc).transProbENN t y x := by
  classical
  let Qhat := Q.dual π hπ_pos hπ_sum hπ_exc
  let v : ℝ≥0 → S → S → ℝ≥0∞ :=
    fun s a b ↦ ENNReal.ofReal (π b) * Qhat.transProbENN s b a / ENNReal.ofReal (π a)
  have hv_sol : ∀ (s : ℝ≥0) (a b : S),
      ((if a = b then ENNReal.ofReal (Real.exp (-Q.totalRate b * s)) else 0) +
        ∫⁻ r in Set.Ioo (0 : ℝ) s,
          (∑' w : S, if w = b then 0 else v r.toNNReal a w * ENNReal.ofReal (Q w b)) *
            ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r)))) ≤ v s a b := by
    intro s a b
    have hπa_pos : 0 < ENNReal.ofReal (π a) := ENNReal.ofReal_pos.mpr (hπ_pos a)
    have hπa_ne_top : ENNReal.ofReal (π a) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hπb_ne_top : ENNReal.ofReal (π b) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hback := Qhat.transProbENN_backward_integral s b a
    -- Change variable `u = s - r` in `Qhat`'s backward Volterra integral.
    have hpre : (fun r : ℝ ↦ (s : ℝ) - r) ⁻¹' Set.Ioo (0 : ℝ) s = Set.Ioo (0 : ℝ) s := by
      ext r
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
    have hmp : MeasurePreserving (fun r : ℝ ↦ (s : ℝ) - r) volume volume := by
      have hcomp : (fun r : ℝ ↦ (s : ℝ) - r) = (fun x : ℝ ↦ (s : ℝ) + x) ∘ Neg.neg := by
        funext r; simp [sub_eq_add_neg]
      rw [hcomp]
      exact (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hshift :=
      hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft (s : ℝ)).measurableEmbedding
        (fun u : ℝ ↦ ENNReal.ofReal (Real.exp (-Qhat.totalRate b * u)) *
          ∑' w : S, if w = b then 0 else
            ENNReal.ofReal (Qhat b w) * Qhat.transProbENN (s - u.toNNReal) w a)
        (Set.Ioo (0 : ℝ) s)
    rw [hpre] at hshift
    have hback_rev :
        Qhat.transProbENN s b a =
          (if a = b then ENNReal.ofReal (Real.exp (-Q.totalRate b * s)) else 0) +
          ∫⁻ r in Set.Ioo (0 : ℝ) s,
            ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r))) *
              ∑' w : S, if w = b then 0 else
                ENNReal.ofReal (Qhat b w) * Qhat.transProbENN r.toNNReal w a := by
      rw [hback, ← hshift]
      congr 1
      · by_cases hab : a = b
        · subst hab
          rw [Q.dual_totalRate π hπ_pos hπ_sum hπ_exc]
        · simp [hab, Ne.symm hab]
      · refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hsr_nn : s - ((s : ℝ) - r).toNNReal = r.toNNReal := by
          ext
          have hsub_nn : ((s : ℝ) - r).toNNReal ≤ s :=
            NNReal.coe_le_coe.mp (by
              rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)]
              linarith [hr.1])
          rw [NNReal.coe_sub hsub_nn, Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le),
            Real.coe_toNNReal _ hr.1.le]
          ring
        rw [Q.dual_totalRate π hπ_pos hπ_sum hπ_exc, hsr_nn]
    -- Multiply `hback_rev` by `ENNReal.ofReal (π b) / ENNReal.ofReal (π a)`.
    have hmul_eq :
        v s a b =
          (if a = b then ENNReal.ofReal (Real.exp (-Q.totalRate b * s)) else 0) +
          ∫⁻ r in Set.Ioo (0 : ℝ) s,
            (∑' w : S, if w = b then 0 else v r.toNNReal a w * ENNReal.ofReal (Q w b)) *
              ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r))) := by
      dsimp only [v]
      rw [hback_rev, div_eq_mul_inv, mul_comm _ (ENNReal.ofReal (π a))⁻¹,
        ← mul_assoc, mul_add]
      congr 1
      · by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          rw [ENNReal.inv_mul_cancel hπa_pos.ne' hπa_ne_top, one_mul]
        · simp [hab]
      · rw [← lintegral_const_mul']
        · refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
          rw [mul_comm _ (ENNReal.ofReal (Real.exp _)), ← mul_assoc,
            ← ENNReal.tsum_mul_left]
          symm
          rw [← ENNReal.tsum_mul_left]
          symm
          refine tsum_congr fun w ↦ ?_
          by_cases hwb : w = b
          · simp [hwb]
          · simp only [hwb, ↓reduceIte]
            have hQhat_wb : ENNReal.ofReal (Qhat b w) =
                ENNReal.ofReal (π w) * ENNReal.ofReal (Q w b) / ENNReal.ofReal (π b) := by
              rw [Q.dual_apply, ENNReal.ofReal_div_of_pos (hπ_pos b),
                ENNReal.ofReal_mul (hπ_pos w).le]
            rw [hQhat_wb, div_eq_mul_inv, div_eq_mul_inv]
            have hπb_pos : 0 < ENNReal.ofReal (π b) := ENNReal.ofReal_pos.mpr (hπ_pos b)
            calc (ENNReal.ofReal (π a))⁻¹ * ENNReal.ofReal (π b) *
                    ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r))) *
                    (ENNReal.ofReal (π w) * ENNReal.ofReal (Q w b) *
                      (ENNReal.ofReal (π b))⁻¹ * Qhat.transProbENN r.toNNReal w a)
                = ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r))) *
                    ((ENNReal.ofReal (π b) * (ENNReal.ofReal (π b))⁻¹) *
                      (ENNReal.ofReal (π w) * Qhat.transProbENN r.toNNReal w a *
                        (ENNReal.ofReal (π a))⁻¹ * ENNReal.ofReal (Q w b))) := by ring
              _ = ENNReal.ofReal (Real.exp (-Q.totalRate b * ((s : ℝ) - r))) *
                    (ENNReal.ofReal (π w) * Qhat.transProbENN r.toNNReal w a *
                      (ENNReal.ofReal (π a))⁻¹ * ENNReal.ofReal (Q w b)) := by
                  rw [ENNReal.mul_inv_cancel hπb_pos.ne' hπb_ne_top, one_mul]
        · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hπa_pos.ne') hπb_ne_top
    exact hmul_eq.ge
  have hmin := Q.transProbENN_minimal_forward v hv_sol t x y
  dsimp only [v] at hmin
  have hπx_pos : 0 < ENNReal.ofReal (π x) := ENNReal.ofReal_pos.mpr (hπ_pos x)
  have hπx_ne_top : ENNReal.ofReal (π x) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hπx_pos.ne') (Or.inl hπx_ne_top)).mp hmin

/-- Every strictly positive `Q`-subinvariant weight `π : S → ℝ` induces a `Q`-excessive
measure `x ↦ ENNReal.ofReal (π x)`. -/
theorem isExcessiveMeasure_of_subinvariant (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y)) :
    Q.IsExcessiveMeasure (fun x ↦ ENNReal.ofReal (π x)) := by
  intro t y
  let Qhat := Q.dual π hπ_pos hπ_sum hπ_exc
  calc ∑' x : S, ENNReal.ofReal (π x) * Q.transProbENN t x y
      ≤ ∑' x : S, ENNReal.ofReal (π y) * Qhat.transProbENN t y x :=
        tsum_le_tsum fun x ↦ Q.transProbENN_dual_le π hπ_pos hπ_sum hπ_exc t x y
    _ = ENNReal.ofReal (π y) * ∑' x : S, Qhat.transProbENN t y x :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (π y) * 1 :=
        mul_le_mul_right (Qhat.tsum_transProbENN_le_one t y) _
    _ = ENNReal.ofReal (π y) := mul_one _

/-- **Exact `ℝ≥0∞` transition duality**: whenever the `π`-dual `Q̂` also satisfies
subconservativity with respect to `π` (so `(Q̂)̂ = Q`), we have
`ENNReal.ofReal (π x) * P_t^∞(x, y) = ENNReal.ofReal (π y) * P̂_t^∞(y, x)`. -/
theorem transProbENN_dual (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (hπ_sum₂ : ∀ x, Summable (fun y ↦ π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y))
    (hπ_exc₂ : ∀ x, (∑' y, π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y) ≤
        -(π x * Q.dual π hπ_pos hπ_sum hπ_exc x x))
    (t : ℝ≥0) (x y : S) :
    ENNReal.ofReal (π x) * Q.transProbENN t x y =
      ENNReal.ofReal (π y) * (Q.dual π hπ_pos hπ_sum hπ_exc).transProbENN t y x := by
  refine le_antisymm (Q.transProbENN_dual_le π hπ_pos hπ_sum hπ_exc t x y) ?_
  have hrev := (Q.dual π hπ_pos hπ_sum hπ_exc).transProbENN_dual_le π hπ_pos hπ_sum₂ hπ_exc₂ t y x
  rwa [Q.dual_dual π hπ_pos hπ_sum hπ_exc hπ_sum₂ hπ_exc₂] at hrev

/-- **Exact real-valued transition duality**:
`π(x) * P_t(x, y) = π(y) * P̂_t(y, x)`. -/
theorem transProb_dual (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (hπ_sum₂ : ∀ x, Summable (fun y ↦ π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y))
    (hπ_exc₂ : ∀ x, (∑' y, π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y) ≤
        -(π x * Q.dual π hπ_pos hπ_sum hπ_exc x x))
    (t : ℝ≥0) (x y : S) :
    π x * Q.transProb t x y =
      π y * (Q.dual π hπ_pos hπ_sum hπ_exc).transProb t y x := by
  have henn := Q.transProbENN_dual π hπ_pos hπ_sum hπ_exc hπ_sum₂ hπ_exc₂ t x y
  have htoReal := congrArg ENNReal.toReal henn
  simpa only [QMatrix.transProb_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hπ_pos x).le, ENNReal.toReal_ofReal (hπ_pos y).le] using htoReal

/-- **Sub-duality for extended resolvents**:
`ENNReal.ofReal (π x) * G^∞(x, y) ≤ ENNReal.ofReal (π y) * Ĝ^∞(y, x)`. -/
theorem resolventENN_dual_le (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (x y : S) :
    ENNReal.ofReal (π x) * Q.resolventENN x y ≤
      ENNReal.ofReal (π y) * (Q.dual π hπ_pos hπ_sum hπ_exc).resolventENN y x := by
  simp_rw [QMatrix.resolventENN_def]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_rhs => rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun t _ ↦ ?_)
  exact Q.transProbENN_dual_le π hπ_pos hπ_sum hπ_exc t.toNNReal x y

/-- **Exact `ℝ≥0∞` resolvent duality**:
`ENNReal.ofReal (π x) * G^∞(x, y) = ENNReal.ofReal (π y) * Ĝ^∞(y, x)`. -/
theorem resolventENN_dual (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (hπ_sum₂ : ∀ x, Summable (fun y ↦ π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y))
    (hπ_exc₂ : ∀ x, (∑' y, π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y) ≤
        -(π x * Q.dual π hπ_pos hπ_sum hπ_exc x x))
    (x y : S) :
    ENNReal.ofReal (π x) * Q.resolventENN x y =
      ENNReal.ofReal (π y) * (Q.dual π hπ_pos hπ_sum hπ_exc).resolventENN y x := by
  refine le_antisymm (Q.resolventENN_dual_le π hπ_pos hπ_sum hπ_exc x y) ?_
  have hrev := (Q.dual π hπ_pos hπ_sum hπ_exc).resolventENN_dual_le π hπ_pos hπ_sum₂ hπ_exc₂ y x
  rwa [Q.dual_dual π hπ_pos hπ_sum hπ_exc hπ_sum₂ hπ_exc₂] at hrev

/-- **Exact real-valued resolvent duality**:
`π(x) * G(x, y) = π(y) * Ĝ(y, x)`. -/
theorem resolvent_dual (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (hπ_sum₂ : ∀ x, Summable (fun y ↦ π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y))
    (hπ_exc₂ : ∀ x, (∑' y, π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y) ≤
        -(π x * Q.dual π hπ_pos hπ_sum hπ_exc x x))
    (x y : S) :
    π x * Q.resolvent x y =
      π y * (Q.dual π hπ_pos hπ_sum hπ_exc).resolvent y x := by
  have henn := Q.resolventENN_dual π hπ_pos hπ_sum hπ_exc hπ_sum₂ hπ_exc₂ x y
  have htoReal := congrArg ENNReal.toReal henn
  simpa only [QMatrix.resolvent_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hπ_pos x).le, ENNReal.toReal_ofReal (hπ_pos y).le] using htoReal

end Duality

end ProbabilityTheory.QMatrix
