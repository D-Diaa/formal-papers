module

public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Order.Interval.Finite

/-!
# Weakly Characterized Vector-Valued Integrals in Quasi-Complete Locally Convex Spaces

This file develops weakly characterized (Pettis-type) integrals of continuous curves and
piecewise-`C¹` contour/cycle integrands valued in a Hausdorff quasi-complete complex locally
convex topological vector space `E`.

## Main declarations

- Real/complex quasi-completeness and Hahn–Banach separation:
  `LocallyConvex.quasiCompleteSpace_real_of_complex`,
  `LocallyConvex.quasiCompleteSpace_complex_of_real`,
  `LocallyConvex.quasiCompleteSpace_complex_iff_real`,
  `LocallyConvex.separatingDual_of_locallyConvex`,
  `LocallyConvex.eq_iff_forall_strongDual_eq`,
  `LocallyConvex.eq_zero_iff_forall_strongDual_eq_zero`.
- Weakly characterized interval integrals:
  `LocallyConvex.HasVectorIntervalIntegral`,
  `LocallyConvex.exists_hasVectorIntervalIntegral_of_continuousOn`,
  `LocallyConvex.vectorIntervalIntegral`,
  `LocallyConvex.vectorIntervalIntegral_eq_intervalIntegral`.
- Piecewise-`C¹` closed curve, cycle, and circle integrals:
  `LocallyConvex.HasVectorCurveIntegral`,
  `LocallyConvex.exists_hasVectorCurveIntegral_of_continuousOn`,
  `LocallyConvex.vectorCurveIntegral`,
  `LocallyConvex.HasVectorCycleIntegral`,
  `LocallyConvex.vectorCycleIntegral`,
  `LocallyConvex.hasVectorCycleIntegral_vectorCycleIntegral_of_continuousOn`,
  `LocallyConvex.apply_vectorCycleIntegral`,
  `LocallyConvex.vectorCycleIntegral_eq_cycle_integral`,
  `LocallyConvex.vectorCircleIntegral`,
  `LocallyConvex.vectorCircleIntegral_eq_vectorCycleIntegral_circleCycle`,
  `LocallyConvex.apply_vectorCircleIntegral`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace LocallyConvex

/-! ### Real/complex quasi-completeness and Hahn–Banach separation -/

section QuasiCompleteScalars

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E]

/-- A real quasi-complete complex topological vector space is quasi-complete over `ℂ`, because
every complex von Neumann bounded set is real von Neumann bounded. -/
theorem quasiCompleteSpace_complex_of_real [QuasiCompleteSpace ℝ E] : QuasiCompleteSpace ℂ E where
  quasiComplete _ hs hcl := QuasiCompleteSpace.quasiComplete (hs.restrict_scalars ℝ) hcl

variable [ContinuousSMul ℂ E]

/-- A complex quasi-complete topological vector space is quasi-complete over `ℝ`, because every
real von Neumann bounded set is complex von Neumann bounded. -/
theorem quasiCompleteSpace_real_of_complex [QuasiCompleteSpace ℂ E] : QuasiCompleteSpace ℝ E where
  quasiComplete _ hs hcl := QuasiCompleteSpace.quasiComplete (hs.extend_scalars ℂ) hcl

/-- Quasi-completeness over `ℂ` is equivalent to quasi-completeness over `ℝ`. -/
theorem quasiCompleteSpace_complex_iff_real :
    QuasiCompleteSpace ℂ E ↔ QuasiCompleteSpace ℝ E :=
  ⟨fun _ ↦ quasiCompleteSpace_real_of_complex, fun _ ↦ quasiCompleteSpace_complex_of_real⟩

end QuasiCompleteScalars

section Separation

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- Every `T₁` complex locally convex topological vector space has a separating complex
continuous dual, by the complex geometric Hahn–Banach separation theorem. -/
theorem separatingDual_of_locallyConvex : SeparatingDual ℂ E :=
  ⟨fun x hx ↦ by
    obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
    exact ⟨φ, fun h ↦ by simp [h] at hφ⟩⟩

/-- Two points of a `T₁` complex locally convex space are equal if and only if they agree under
every continuous `ℂ`-linear functional. -/
theorem eq_iff_forall_strongDual_eq {x y : E} :
    x = y ↔ ∀ φ : StrongDual ℂ E, φ x = φ y := by
  have : SeparatingDual ℂ E := separatingDual_of_locallyConvex
  exact SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)

/-- A vector in a `T₁` complex locally convex space is zero if and only if every continuous
`ℂ`-linear functional vanishes on it. -/
theorem eq_zero_iff_forall_strongDual_eq_zero {x : E} :
    x = 0 ↔ ∀ φ : StrongDual ℂ E, φ x = 0 := by
  have : SeparatingDual ℂ E := separatingDual_of_locallyConvex
  exact SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℂ) x

end Separation

/-! ### Vector-valued interval integrals -/

section IntervalIntegralPredicate

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- `HasVectorIntervalIntegral f a b I` asserts that `I : E` is the weakly characterized
interval integral of `f : ℝ → E` over `a..b`: for every continuous `ℂ`-linear functional
`φ : StrongDual ℂ E`, `φ ∘ f` is interval-integrable on `a..b` and `φ I = ∫ t in a..b, φ (f t)`. -/
def HasVectorIntervalIntegral (f : ℝ → E) (a b : ℝ) (I : E) : Prop :=
  ∀ φ : StrongDual ℂ E,
    IntervalIntegrable (fun t ↦ φ (f t)) MeasureTheory.volume a b ∧
      φ I = ∫ t in a..b, φ (f t)

/-- Unfolding `HasVectorIntervalIntegral` into scalar integrability and scalar integral identity. -/
theorem hasVectorIntervalIntegral_iff {f : ℝ → E} {a b : ℝ} {I : E} :
    HasVectorIntervalIntegral f a b I ↔
      ∀ φ : StrongDual ℂ E,
        IntervalIntegrable (fun t ↦ φ (f t)) MeasureTheory.volume a b ∧
          φ I = ∫ t in a..b, φ (f t) :=
  Iff.rfl

/-- Applying a continuous linear functional to a weakly characterized interval integral yields the
scalar interval integral of the composition. -/
theorem HasVectorIntervalIntegral.apply {f : ℝ → E} {a b : ℝ} {I : E}
    (h : HasVectorIntervalIntegral f a b I) (φ : StrongDual ℂ E) :
    φ I = ∫ t in a..b, φ (f t) :=
  (h φ).2

/-- Composing a weakly interval-integrable curve with any continuous linear functional gives an
interval-integrable scalar function. -/
theorem HasVectorIntervalIntegral.intervalIntegrable_comp {f : ℝ → E} {a b : ℝ} {I : E}
    (h : HasVectorIntervalIntegral f a b I) (φ : StrongDual ℂ E) :
    IntervalIntegrable (fun t ↦ φ (f t)) MeasureTheory.volume a b :=
  (h φ).1

/-- Swapping the endpoints negates a weakly characterized interval integral. -/
theorem HasVectorIntervalIntegral.symm {f : ℝ → E} {a b : ℝ} {I : E}
    (h : HasVectorIntervalIntegral f a b I) :
    HasVectorIntervalIntegral f b a (-I) := fun φ ↦
  ⟨(h φ).1.symm, by rw [map_neg, (h φ).2, intervalIntegral.integral_symm, neg_neg]⟩

/-- The interval integral over a degenerate interval `a..a` is `0`. -/
theorem HasVectorIntervalIntegral.refl {f : ℝ → E} {a : ℝ} :
    HasVectorIntervalIntegral f a a 0 := fun φ ↦
  ⟨IntervalIntegrable.refl, by simp⟩

/-- The zero function has vector interval integral `0`. -/
@[simp]
theorem hasVectorIntervalIntegral_zero {a b : ℝ} :
    HasVectorIntervalIntegral (fun _ ↦ (0 : E)) a b 0 := fun φ ↦
  ⟨by simp, by simp⟩

/-- Gluing weakly characterized interval integrals over adjacent intervals `a..b` and `b..c`. -/
theorem HasVectorIntervalIntegral.trans {f : ℝ → E} {a b c : ℝ} {I₁ I₂ : E}
    (h₁ : HasVectorIntervalIntegral f a b I₁) (h₂ : HasVectorIntervalIntegral f b c I₂) :
    HasVectorIntervalIntegral f a c (I₁ + I₂) := fun φ ↦
  ⟨(h₁ φ).1.trans (h₂ φ).1, by
    rw [map_add, (h₁ φ).2, (h₂ φ).2,
      intervalIntegral.integral_add_adjacent_intervals (h₁ φ).1 (h₂ φ).1]⟩

/-- Additivity of weakly characterized interval integrals. -/
theorem HasVectorIntervalIntegral.add {f g : ℝ → E} {a b : ℝ} {I J : E}
    (hf : HasVectorIntervalIntegral f a b I) (hg : HasVectorIntervalIntegral g a b J) :
    HasVectorIntervalIntegral (fun t ↦ f t + g t) a b (I + J) := fun φ ↦ by
  have h1 : IntervalIntegrable (fun t ↦ φ (f t) + φ (g t)) volume a b := (hf φ).1.add (hg φ).1
  refine ⟨by simpa only [map_add] using h1, ?_⟩
  simp only [map_add]
  rw [(hf φ).2, (hg φ).2, intervalIntegral.integral_add (hf φ).1 (hg φ).1]

/-- Subtraction of weakly characterized interval integrals. -/
theorem HasVectorIntervalIntegral.sub {f g : ℝ → E} {a b : ℝ} {I J : E}
    (hf : HasVectorIntervalIntegral f a b I) (hg : HasVectorIntervalIntegral g a b J) :
    HasVectorIntervalIntegral (fun t ↦ f t - g t) a b (I - J) := fun φ ↦ by
  have h1 : IntervalIntegrable (fun t ↦ φ (f t) - φ (g t)) volume a b := (hf φ).1.sub (hg φ).1
  refine ⟨by simpa only [map_sub] using h1, ?_⟩
  simp only [map_sub]
  rw [(hf φ).2, (hg φ).2, intervalIntegral.integral_sub (hf φ).1 (hg φ).1]

/-- Negation of a weakly characterized interval integral. -/
theorem HasVectorIntervalIntegral.neg {f : ℝ → E} {a b : ℝ} {I : E}
    (hf : HasVectorIntervalIntegral f a b I) :
    HasVectorIntervalIntegral (fun t ↦ -f t) a b (-I) := fun φ ↦ by
  have h1 : IntervalIntegrable (fun t ↦ -φ (f t)) volume a b := (hf φ).1.neg
  refine ⟨by simpa only [map_neg] using h1, ?_⟩
  simp only [map_neg, intervalIntegral.integral_neg, (hf φ).2]

/-- Complex scalar multiplication of a weakly characterized interval integral. -/
theorem HasVectorIntervalIntegral.const_smul {f : ℝ → E} {a b : ℝ} {I : E} (c : ℂ)
    (hf : HasVectorIntervalIntegral f a b I) :
    HasVectorIntervalIntegral (fun t ↦ c • f t) a b (c • I) := fun φ ↦ by
  have h1 : IntervalIntegrable (fun t ↦ c • φ (f t)) volume a b :=
    IntervalIntegrable.smul (hf φ).1 c
  refine ⟨by simpa only [map_smul] using h1, ?_⟩
  simp only [map_smul, intervalIntegral.integral_smul, (hf φ).2]

/-- Congruence almost everywhere on `Ι a b` for weakly characterized interval integrals. -/
theorem HasVectorIntervalIntegral.congr_ae {f g : ℝ → E} {a b : ℝ} {I : E}
    (hf : HasVectorIntervalIntegral f a b I)
    (h : ∀ᵐ t ∂volume.restrict (Ι a b), f t = g t) :
    HasVectorIntervalIntegral g a b I := fun φ ↦ by
  have hφ : ∀ᵐ t ∂volume.restrict (Ι a b), φ (f t) = φ (g t) :=
    h.mono fun _ ht ↦ congrArg φ ht
  refine ⟨(hf φ).1.congr_ae hφ, ?_⟩
  rw [(hf φ).2]
  exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hφ)

/-- Congruence on the open interval `uIoo a b` for weakly characterized interval integrals. -/
theorem HasVectorIntervalIntegral.congr_uIoo {f g : ℝ → E} {a b : ℝ} {I : E}
    (hf : HasVectorIntervalIntegral f a b I) (h : Set.EqOn f g (Set.uIoo a b)) :
    HasVectorIntervalIntegral g a b I := fun φ ↦ by
  have hφ : Set.EqOn (fun t ↦ φ (f t)) (fun t ↦ φ (g t)) (Set.uIoo a b) :=
    fun _ ht ↦ congrArg φ (h ht)
  exact ⟨(hf φ).1.congr_uIoo hφ, (hf φ).2.trans (intervalIntegral.integral_congr_uIoo hφ)⟩

/-- Integrating a constant vector `c : E` over `a..b` yields `(b - a : ℝ) • c`. -/
theorem HasVectorIntervalIntegral.const [Module ℝ E] [IsScalarTower ℝ ℂ E]
    (c : E) (a b : ℝ) :
    HasVectorIntervalIntegral (fun _ ↦ c) a b ((b - a) • c) := fun φ ↦
  ⟨intervalIntegrable_const, by
    rw [φ.map_smul_of_tower, intervalIntegral.integral_const]⟩

/-- Uniqueness of weakly characterized interval integrals in a `T₁` complex locally convex space. -/
theorem HasVectorIntervalIntegral.unique [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : ℝ → E} {a b : ℝ} {I J : E}
    (hI : HasVectorIntervalIntegral f a b I) (hJ : HasVectorIntervalIntegral f a b J) :
    I = J :=
  eq_iff_forall_strongDual_eq.mpr fun φ ↦ (hI φ).2.trans (hJ φ).2.symm

end IntervalIntegralPredicate

/-! ### Existence of vector-valued interval integrals for continuous curves -/

section IntervalIntegralExistence

/-- Uniform left-endpoint Riemann sums of a continuous scalar function on `[a, b]` converge to
its interval integral. -/
private theorem tendsto_riemannSum_of_continuousOn {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (b - a) • ((n + 1 : ℝ)⁻¹ •
          ∑ k : Fin (n + 1), g (a + (k : ℝ) / (n + 1 : ℝ) * (b - a))))
      Filter.atTop (𝓝 (∫ t in a..b, g t)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (2 * (b - a)) := by positivity
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a))) hε'
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun n hn ↦ ?_⟩
  let h : ℝ := (b - a) / (n + 1 : ℝ)
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos hba hn_pos
  have hh_lt : h < δ := by
    have hN' : (b - a) / δ < (n + 1 : ℝ) :=
      hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hδ).mp hN' |>.trans_eq (mul_comm _ _))
  let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have ht0 : t 0 = a := by simp [t]
  have htlast : t (n + 1) = b := by
    dsimp [t, h]
    push_cast
    field_simp
    ring
  have ht_sub : ∀ k, t (k + 1) - t k = h := fun k ↦ by
    dsimp [t]
    push_cast
    ring
  have ht_mem : ∀ k ≤ n + 1, t k ∈ Set.Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hk
    constructor
    · dsimp [t]
      have : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_pos.le
      linarith
    · dsimp [t, h]
      have : (k : ℝ) * ((b - a) / (n + 1 : ℝ)) ≤ b - a := by
        rw [mul_div_assoc', div_le_iff₀ hn_pos]
        exact (mul_le_mul_of_nonneg_right hk_le hba.le).trans_eq (mul_comm _ _)
      linarith
  have hint_sub : ∀ k < n + 1, IntervalIntegrable g volume (t k) (t (k + 1)) := fun k hk ↦ by
    have hsub : Set.uIcc (t k) (t (k + 1)) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le (by linarith [ht_sub k])]
      exact Set.Icc_subset_Icc (ht_mem k hk.le).1 (ht_mem (k + 1) hk).2
    exact (hg.mono hsub).intervalIntegrable
  have hsum_int :
      ∑ k ∈ Finset.range (n + 1), (∫ s in t k..t (k + 1), g s) = ∫ s in a..b, g s := by
    simpa only [ht0, htlast] using intervalIntegral.sum_integral_adjacent_intervals hint_sub
  have hriem_eq :
      (b - a) • ((n + 1 : ℝ)⁻¹ •
        ∑ k : Fin (n + 1), g (a + (k : ℝ) / (n + 1 : ℝ) * (b - a))) =
        ∑ k ∈ Finset.range (n + 1), ∫ _ in t k..t (k + 1), g (t k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (a + (k : ℝ) / (n + 1 : ℝ) * (b - a))) (n + 1),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, ht_sub k, smul_smul]
    have harg : a + (k : ℝ) / (n + 1 : ℝ) * (b - a) = t k := by
      dsimp [t, h]
      ring
    have hcoeff : (b - a) * (n + 1 : ℝ)⁻¹ = h := by
      dsimp [h]
      ring
    rw [harg, hcoeff]
  rw [dist_eq_norm, hriem_eq, ← hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ‖(∫ _ in t k..t (k + 1), g (t k)) - ∫ s in t k..t (k + 1), g s‖ ≤
        ε / (2 * (b - a)) * h := fun k hk ↦ by
    have hk' : k < n + 1 := Finset.mem_range.mp hk
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hk')]
    have hle : t k ≤ t (k + 1) := by linarith [ht_sub k]
    have hbound : ∀ s ∈ Ι (t k) (t (k + 1)), ‖g (t k) - g s‖ ≤ ε / (2 * (b - a)) := fun s hs ↦ by
      rw [Set.uIoc_of_le hle] at hs
      have hs_mem : s ∈ Set.Icc a b :=
        ⟨(ht_mem k hk'.le).1.trans hs.1.le, hs.2.trans (ht_mem (k + 1) hk').2⟩
      have hdist : dist (t k) s < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.1])]
        linarith [ht_sub k, hs.2]
      exact (dist_eq_norm (g (t k)) (g s) ▸
        hδ_unif (t k) (ht_mem k hk'.le) s hs_mem hdist).le
    calc
      ‖∫ s in t k..t (k + 1), (g (t k) - g s)‖
          ≤ ε / (2 * (b - a)) * |t (k + 1) - t k| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = ε / (2 * (b - a)) * h := by rw [ht_sub k, abs_of_pos hh_pos]
  calc
    ‖∑ k ∈ Finset.range (n + 1),
        ((∫ _ in t k..t (k + 1), g (t k)) - ∫ s in t k..t (k + 1), g s)‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖(∫ _ in t k..t (k + 1), g (t k)) - ∫ s in t k..t (k + 1), g s‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / (2 * (b - a)) * h) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [h]
      push_cast
      field_simp
    _ < ε := half_lt_self hε

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- Every continuous curve on `uIcc a b` valued in a quasi-complete complex locally convex space
admits a weakly characterized interval integral. -/
theorem exists_hasVectorIntervalIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    ∃ I : E, HasVectorIntervalIntegral f a b I := by
  have hlt_case : ∀ {u v : ℝ}, u < v → ContinuousOn f (Set.Icc u v) →
      ∃ I : E, HasVectorIntervalIntegral f u v I := by
    intro u v huv hfuv
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    have : QuasiCompleteSpace ℝ E := quasiCompleteSpace_real_of_complex
    let s : Set E := f '' Set.Icc u v
    have hs_compact : IsCompact s := isCompact_Icc.image_of_continuousOn hfuv
    let K : Set E := closedAbsConvexHull ℝ s
    have hK_compact : IsCompact K :=
      isCompact_closedAbsConvexHull_of_totallyBounded hs_compact.totallyBounded
    let S : ℕ → E := fun n ↦
      (n + 1 : ℝ)⁻¹ • ∑ k : Fin (n + 1), f (u + (k : ℝ) / (n + 1 : ℝ) * (v - u))
    have hSK : ∀ n : ℕ, S n ∈ K := fun n ↦ by
      dsimp [S]
      rw [Finset.smul_sum]
      refine absConvex_convexClosedHull.2.sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦ ?_
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
        exact mul_inv_cancel₀ hn_ne
      · refine subset_closedAbsConvexHull ⟨u + (k : ℝ) / (n + 1 : ℝ) * (v - u), ?_, rfl⟩
        have hk_le : (k : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast k.isLt.le
        have hvu : 0 ≤ v - u := sub_nonneg.mpr huv.le
        have hfrac_nonneg : 0 ≤ (k : ℝ) / (n + 1 : ℝ) := by positivity
        have hfrac_le : (k : ℝ) / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
        exact ⟨by nlinarith, by nlinarith⟩
    have hS_le : Filter.map S Filter.atTop ≤ Filter.principal K :=
      Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hSK)
    obtain ⟨x, _, hx_clus⟩ := hK_compact.exists_clusterPt hS_le
    refine ⟨(v - u) • x, fun φ ↦ ?_⟩
    have hφf_cont : ContinuousOn (fun t ↦ φ (f t)) (Set.Icc u v) :=
      φ.continuous.comp_continuousOn hfuv
    have hφf_uIcc : ContinuousOn (fun t ↦ φ (f t)) (Set.uIcc u v) := by
      rwa [Set.uIcc_of_le huv.le]
    refine ⟨hφf_uIcc.intervalIntegrable, ?_⟩
    have hφ_lim :
        Filter.Tendsto (fun n : ℕ ↦ (v - u) • φ (S n)) Filter.atTop
          (𝓝 (∫ t in u..v, φ (f t))) := by
      have hrew : (fun n : ℕ ↦ (v - u) • φ (S n)) =
          fun n : ℕ ↦ (v - u) • ((n + 1 : ℝ)⁻¹ •
            ∑ k : Fin (n + 1), φ (f (u + (k : ℝ) / (n + 1 : ℝ) * (v - u)))) := by
        ext n
        dsimp [S]
        rw [φ.map_smul_of_tower, map_sum]
        simp only [Complex.real_smul]
      rw [hrew]
      exact tendsto_riemannSum_of_continuousOn huv hφf_cont
    have hφ_clus :
        ClusterPt ((v - u) • φ x) (Filter.map (fun n : ℕ ↦ (v - u) • φ (S n)) Filter.atTop) := by
      have hcont : Continuous (fun y : E ↦ (v - u) • φ y) :=
        φ.continuous.const_smul (v - u)
      simpa only [Filter.map_map, Function.comp_def] using
        hx_clus.map hcont.continuousAt tendsto_map
    have hne : (𝓝 ((v - u) • φ x) ⊓ 𝓝 (∫ t in u..v, φ (f t))).NeBot :=
      hφ_clus.neBot.mono (inf_le_inf_left _ hφ_lim)
    rw [φ.map_smul_of_tower]
    exact eq_of_nhds_neBot hne
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt_case hab (by rwa [Set.uIcc_of_le hab.le] at hf)
  · exact ⟨0, HasVectorIntervalIntegral.refl⟩
  · obtain ⟨I, hI⟩ := hlt_case hba (by rwa [Set.uIcc_comm, Set.uIcc_of_le hba.le] at hf)
    exact ⟨-I, hI.symm⟩

end IntervalIntegralExistence

/-! ### The `vectorIntervalIntegral` operator and its API -/

section VectorIntervalIntegralDef

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The weakly characterized vector-valued interval integral of `f : ℝ → E` over `a..b`.
Returns the unique vector `I : E` satisfying `HasVectorIntervalIntegral f a b I` when one exists,
and `0` otherwise. -/
noncomputable def vectorIntervalIntegral (f : ℝ → E) (a b : ℝ) : E :=
  by
    classical
    exact if h : ∃ I : E, HasVectorIntervalIntegral f a b I then h.choose else 0

/-- If `f` admits a weakly characterized interval integral on `a..b`, then
`vectorIntervalIntegral f a b` satisfies `HasVectorIntervalIntegral`. -/
theorem hasVectorIntervalIntegral_vectorIntervalIntegral {f : ℝ → E} {a b : ℝ}
    (hf : ∃ I : E, HasVectorIntervalIntegral f a b I) :
    HasVectorIntervalIntegral f a b (vectorIntervalIntegral f a b) := by
  classical
  simpa only [vectorIntervalIntegral, dite_eq_left hf] using hf.choose_spec

/-- If no weakly characterized interval integral exists on `a..b`, `vectorIntervalIntegral`
defaults to `0`. -/
theorem vectorIntervalIntegral_of_not_exists {f : ℝ → E} {a b : ℝ}
    (hf : ¬ ∃ I : E, HasVectorIntervalIntegral f a b I) :
    vectorIntervalIntegral f a b = 0 := by
  classical
  simp only [vectorIntervalIntegral, dite_eq_right hf]

/-- Applying any `φ : StrongDual ℂ E` to `vectorIntervalIntegral f a b` produces the scalar
interval integral whenever a weak interval integral exists. -/
theorem apply_vectorIntervalIntegral {f : ℝ → E} {a b : ℝ}
    (hf : ∃ I : E, HasVectorIntervalIntegral f a b I) (φ : StrongDual ℂ E) :
    φ (vectorIntervalIntegral f a b) = ∫ t in a..b, φ (f t) :=
  (hasVectorIntervalIntegral_vectorIntervalIntegral hf).apply φ

end VectorIntervalIntegralDef

section VectorIntervalIntegralAPI

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- Any witness of `HasVectorIntervalIntegral f a b I` equals `vectorIntervalIntegral f a b`. -/
theorem HasVectorIntervalIntegral.vectorIntervalIntegral_eq {f : ℝ → E} {a b : ℝ} {I : E}
    (h : HasVectorIntervalIntegral f a b I) :
    vectorIntervalIntegral f a b = I :=
  (hasVectorIntervalIntegral_vectorIntervalIntegral ⟨I, h⟩).unique h

/-- The vector interval integral over a degenerate interval `a..a` is `0`. -/
@[simp]
theorem vectorIntervalIntegral_same (f : ℝ → E) (a : ℝ) :
    vectorIntervalIntegral f a a = 0 :=
  HasVectorIntervalIntegral.refl.vectorIntervalIntegral_eq

/-- The vector interval integral of the zero function is `0`. -/
@[simp]
theorem vectorIntervalIntegral_zero (a b : ℝ) :
    vectorIntervalIntegral (fun _ ↦ (0 : E)) a b = 0 :=
  hasVectorIntervalIntegral_zero.vectorIntervalIntegral_eq

/-- The vector interval integral of a constant vector `c` over `a..b` is `(b - a) • c`. -/
theorem vectorIntervalIntegral_const (c : E) (a b : ℝ) :
    vectorIntervalIntegral (fun _ ↦ c) a b = (b - a) • c :=
  (HasVectorIntervalIntegral.const c a b).vectorIntervalIntegral_eq

/-- Swapping endpoints negates `vectorIntervalIntegral`. -/
theorem vectorIntervalIntegral_symm (f : ℝ → E) (a b : ℝ) :
    vectorIntervalIntegral f b a = -vectorIntervalIntegral f a b := by
  by_cases hf : ∃ I : E, HasVectorIntervalIntegral f a b I
  · exact (hasVectorIntervalIntegral_vectorIntervalIntegral hf).symm.vectorIntervalIntegral_eq
  · have hf' : ¬ ∃ I : E, HasVectorIntervalIntegral f b a I := by
      rintro ⟨I, hI⟩
      exact hf ⟨-I, hI.symm⟩
    rw [vectorIntervalIntegral_of_not_exists hf, vectorIntervalIntegral_of_not_exists hf', neg_zero]

/-- Additivity of `vectorIntervalIntegral` for weakly integrable curves. -/
theorem vectorIntervalIntegral_add {f g : ℝ → E} {a b : ℝ}
    (hf : ∃ I : E, HasVectorIntervalIntegral f a b I)
    (hg : ∃ J : E, HasVectorIntervalIntegral g a b J) :
    vectorIntervalIntegral (fun t ↦ f t + g t) a b =
      vectorIntervalIntegral f a b + vectorIntervalIntegral g a b :=
  ((hasVectorIntervalIntegral_vectorIntervalIntegral hf).add
    (hasVectorIntervalIntegral_vectorIntervalIntegral hg)).vectorIntervalIntegral_eq

/-- Subtraction of `vectorIntervalIntegral` for weakly integrable curves. -/
theorem vectorIntervalIntegral_sub {f g : ℝ → E} {a b : ℝ}
    (hf : ∃ I : E, HasVectorIntervalIntegral f a b I)
    (hg : ∃ J : E, HasVectorIntervalIntegral g a b J) :
    vectorIntervalIntegral (fun t ↦ f t - g t) a b =
      vectorIntervalIntegral f a b - vectorIntervalIntegral g a b :=
  ((hasVectorIntervalIntegral_vectorIntervalIntegral hf).sub
    (hasVectorIntervalIntegral_vectorIntervalIntegral hg)).vectorIntervalIntegral_eq

/-- Negation commutes with `vectorIntervalIntegral`. -/
theorem vectorIntervalIntegral_neg (f : ℝ → E) (a b : ℝ) :
    vectorIntervalIntegral (fun t ↦ -f t) a b = -vectorIntervalIntegral f a b := by
  by_cases hf : ∃ I : E, HasVectorIntervalIntegral f a b I
  · exact (hasVectorIntervalIntegral_vectorIntervalIntegral hf).neg.vectorIntervalIntegral_eq
  · have hf' : ¬ ∃ I : E, HasVectorIntervalIntegral (fun t ↦ -f t) a b I := by
      rintro ⟨I, hI⟩
      exact hf ⟨-I, by simpa only [neg_neg] using hI.neg⟩
    rw [vectorIntervalIntegral_of_not_exists hf, vectorIntervalIntegral_of_not_exists hf', neg_zero]

/-- Complex scalar multiplication commutes with `vectorIntervalIntegral`. -/
theorem vectorIntervalIntegral_const_smul (c : ℂ) (f : ℝ → E) (a b : ℝ) :
    vectorIntervalIntegral (fun t ↦ c • f t) a b = c • vectorIntervalIntegral f a b := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, vectorIntervalIntegral_zero]
  · by_cases hf : ∃ I : E, HasVectorIntervalIntegral f a b I
    · exact ((hasVectorIntervalIntegral_vectorIntervalIntegral hf).const_smul
        c).vectorIntervalIntegral_eq
    · have hf' : ¬ ∃ I : E, HasVectorIntervalIntegral (fun t ↦ c • f t) a b I := by
        rintro ⟨I, hI⟩
        refine hf ⟨c⁻¹ • I, ?_⟩
        simpa only [inv_smul_smul₀ hc] using hI.const_smul c⁻¹
      rw [vectorIntervalIntegral_of_not_exists hf, vectorIntervalIntegral_of_not_exists hf',
        smul_zero]

/-- Gluing `vectorIntervalIntegral` over adjacent intervals `a..b` and `b..c`. -/
theorem vectorIntervalIntegral_trans {f : ℝ → E} {a b c : ℝ}
    (h₁ : ∃ I₁ : E, HasVectorIntervalIntegral f a b I₁)
    (h₂ : ∃ I₂ : E, HasVectorIntervalIntegral f b c I₂) :
    vectorIntervalIntegral f a c =
      vectorIntervalIntegral f a b + vectorIntervalIntegral f b c :=
  ((hasVectorIntervalIntegral_vectorIntervalIntegral h₁).trans
    (hasVectorIntervalIntegral_vectorIntervalIntegral h₂)).vectorIntervalIntegral_eq

/-- Almost-everywhere congruence on `Ι a b` for `vectorIntervalIntegral`. -/
theorem vectorIntervalIntegral_congr_ae {f g : ℝ → E} {a b : ℝ}
    (h : ∀ᵐ t ∂volume.restrict (Ι a b), f t = g t) :
    vectorIntervalIntegral f a b = vectorIntervalIntegral g a b := by
  by_cases hf : ∃ I : E, HasVectorIntervalIntegral f a b I
  · exact ((hasVectorIntervalIntegral_vectorIntervalIntegral hf).congr_ae
      h).vectorIntervalIntegral_eq.symm
  · have hg : ¬ ∃ I : E, HasVectorIntervalIntegral g a b I := by
      rintro ⟨I, hI⟩
      exact hf ⟨I, hI.congr_ae (h.mono fun _ ht ↦ ht.symm)⟩
    rw [vectorIntervalIntegral_of_not_exists hf, vectorIntervalIntegral_of_not_exists hg]

/-- Congruence on the open interval `uIoo a b` for `vectorIntervalIntegral`. -/
theorem vectorIntervalIntegral_congr_uIoo {f g : ℝ → E} {a b : ℝ}
    (h : Set.EqOn f g (Set.uIoo a b)) :
    vectorIntervalIntegral f a b = vectorIntervalIntegral g a b := by
  by_cases hf : ∃ I : E, HasVectorIntervalIntegral f a b I
  · exact ((hasVectorIntervalIntegral_vectorIntervalIntegral hf).congr_uIoo
      h).vectorIntervalIntegral_eq.symm
  · have hg : ¬ ∃ I : E, HasVectorIntervalIntegral g a b I := by
      rintro ⟨I, hI⟩
      exact hf ⟨I, hI.congr_uIoo h.symm⟩
    rw [vectorIntervalIntegral_of_not_exists hf, vectorIntervalIntegral_of_not_exists hg]

end VectorIntervalIntegralAPI

section VectorIntervalIntegralContinuous

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- In a quasi-complete complex locally convex space, `vectorIntervalIntegral f a b` is the weak
interval integral of any continuous curve `f` on `uIcc a b`. -/
theorem hasVectorIntervalIntegral_vectorIntervalIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) :
    HasVectorIntervalIntegral f a b (vectorIntervalIntegral f a b) :=
  hasVectorIntervalIntegral_vectorIntervalIntegral
    (exists_hasVectorIntervalIntegral_of_continuousOn hf)

/-- Applying a continuous linear functional to the vector interval integral of a continuous curve
on `uIcc a b` yields the scalar interval integral. -/
theorem apply_vectorIntervalIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℝ → E} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b)) (φ : StrongDual ℂ E) :
    φ (vectorIntervalIntegral f a b) = ∫ t in a..b, φ (f t) :=
  (hasVectorIntervalIntegral_vectorIntervalIntegral_of_continuousOn hf).apply φ

end VectorIntervalIntegralContinuous

section VectorIntervalIntegralBanach

/-- In a complex Banach space, `vectorIntervalIntegral` agrees with the Bochner interval
integral for every interval-integrable function. -/
theorem vectorIntervalIntegral_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    vectorIntervalIntegral f a b = ∫ t in a..b, f t := by
  have hI : HasVectorIntervalIntegral f a b (∫ t in a..b, f t) := fun φ ↦
    ⟨⟨φ.integrable_comp hf.1, φ.integrable_comp hf.2⟩, (φ.intervalIntegral_comp_comm hf).symm⟩
  have hV : HasVectorIntervalIntegral f a b (vectorIntervalIntegral f a b) :=
    hasVectorIntervalIntegral_vectorIntervalIntegral ⟨_, hI⟩
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦
    (hV.apply φ).trans (hI.apply φ).symm

end VectorIntervalIntegralBanach

/-! ### Vector-valued piecewise-`C¹` closed curve integrals -/

section CurveIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- `HasVectorCurveIntegral f γ I` asserts that `I : E` is the weakly characterized contour
integral of `f : ℂ → E` along the piecewise-`C¹` closed curve `γ`. -/
def HasVectorCurveIntegral (f : ℂ → E) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve)
    (I : E) : Prop :=
  HasVectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t)) γ.a γ.b I

/-- Unfolding `HasVectorCurveIntegral` to `HasVectorIntervalIntegral`. -/
theorem hasVectorCurveIntegral_iff {f : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    {I : E} :
    HasVectorCurveIntegral f γ I ↔
      HasVectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t)) γ.a γ.b I :=
  Iff.rfl

/-- Applying a continuous linear functional to a weakly characterized curve integral yields the
scalar contour integral along `γ`. -/
theorem HasVectorCurveIntegral.apply {f : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    {I : E} (h : HasVectorCurveIntegral f γ I) (φ : StrongDual ℂ E) :
    φ I = ∫ t in γ.a..γ.b, deriv γ t • φ (f (γ t)) := by
  simpa only [map_smul] using HasVectorIntervalIntegral.apply h φ

/-- The weakly characterized contour integral of `f : ℂ → E` along a piecewise-`C¹` closed
curve `γ`. -/
noncomputable def vectorCurveIntegral (f : ℂ → E)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) : E :=
  vectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t)) γ.a γ.b

end CurveIntegral

section CurveIntegralAPI

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- The curve integral of the zero function is `0`. -/
@[simp]
theorem vectorCurveIntegral_zero_fun (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    vectorCurveIntegral (fun _ ↦ (0 : E)) γ = 0 := by
  simp only [vectorCurveIntegral, smul_zero, vectorIntervalIntegral_zero]

/-- Two functions agreeing on the image of `γ` have the same vector curve integral along `γ`. -/
theorem vectorCurveIntegral_congr {f g : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (h : Set.EqOn f g (γ '' Set.uIcc γ.a γ.b)) :
    vectorCurveIntegral f γ = vectorCurveIntegral g γ := by
  refine vectorIntervalIntegral_congr_uIoo fun t ht ↦ ?_
  rw [h ⟨t, Set.uIoo_subset_uIcc_self ht, rfl⟩]

/-- Negation commutes with `vectorCurveIntegral`. -/
theorem vectorCurveIntegral_neg (f : ℂ → E) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    vectorCurveIntegral (fun z ↦ -f z) γ = -vectorCurveIntegral f γ := by
  simp only [vectorCurveIntegral, smul_neg, vectorIntervalIntegral_neg]

/-- Complex scalar multiplication commutes with `vectorCurveIntegral`. -/
theorem vectorCurveIntegral_const_smul (c : ℂ) (f : ℂ → E)
    (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    vectorCurveIntegral (fun z ↦ c • f z) γ = c • vectorCurveIntegral f γ := by
  simp only [vectorCurveIntegral, smul_comm _ c, vectorIntervalIntegral_const_smul]

end CurveIntegralAPI

section CurveIntegralQuasiComplete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- Every function continuous on the image of a piecewise-`C¹` closed curve `γ` into a
quasi-complete complex locally convex space admits a weakly characterized curve integral along
`γ`. -/
theorem exists_hasVectorCurveIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (hf : ContinuousOn f (γ '' Set.uIcc γ.a γ.b)) :
    ∃ I : E, HasVectorCurveIntegral f γ I := by
  obtain ⟨p, -, hC1⟩ := γ.isPiecewiseC1On.exists_breakpoints
  have hpiece : ∀ c d : ℝ, c ≤ d → Set.Icc c d ⊆ Set.uIcc γ.a γ.b →
      Disjoint (↑p : Set ℝ) (Set.Ioo c d) →
      ∃ I : E, HasVectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t)) c d I := by
    intro c d hcd hsub hdisj
    rcases hcd.eq_or_lt with rfl | hlt
    · exact ⟨0, HasVectorIntervalIntegral.refl⟩
    · have hγC1 : ContDiffOn ℝ 1 γ (Set.Icc c d) := hC1 c d hsub hdisj
      have hdw : ContinuousOn (derivWithin γ (Set.Icc c d)) (Set.Icc c d) :=
        hγC1.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have hfγ : ContinuousOn (fun t ↦ f (γ t)) (Set.Icc c d) :=
        hf.comp (γ.continuousOn.mono hsub) fun t ht ↦ ⟨t, hsub ht, rfl⟩
      have hcont : ContinuousOn (fun t ↦ derivWithin γ (Set.Icc c d) t • f (γ t))
          (Set.uIcc c d) := by
        rw [Set.uIcc_of_le hlt.le]
        exact hdw.smul hfγ
      obtain ⟨I, hI⟩ := exists_hasVectorIntervalIntegral_of_continuousOn hcont
      refine ⟨I, hI.congr_uIoo fun t ht ↦ ?_⟩
      rw [Set.uIoo_of_le hlt.le] at ht
      dsimp only
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hminmax :
      ∃ I : E, HasVectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t))
        (min γ.a γ.b) (max γ.a γ.b) I :=
    TauCeti.Icc_induction_of_disjoint_Ioo (p := p)
      (Q := fun c d ↦ ∃ I : E, HasVectorIntervalIntegral (fun t ↦ deriv γ t • f (γ t)) c d I)
      hpiece (fun _ _ _ _ _ _ ⟨I₁, h₁⟩ ⟨I₂, h₂⟩ ↦ ⟨I₁ + I₂, h₁.trans h₂⟩)
      min_le_max Set.Icc_min_max.subset
  obtain ⟨I, hI⟩ := hminmax
  rcases le_total γ.a γ.b with hab | hba
  · exact ⟨I, by simpa only [HasVectorCurveIntegral, min_eq_left hab, max_eq_right hab] using hI⟩
  · exact ⟨-I, by
      simpa only [HasVectorCurveIntegral, min_eq_right hba, max_eq_left hba] using hI.symm⟩

/-- For `f` continuous on `γ '' uIcc γ.a γ.b`, `vectorCurveIntegral f γ` satisfies
`HasVectorCurveIntegral`. -/
theorem hasVectorCurveIntegral_vectorCurveIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (hf : ContinuousOn f (γ '' Set.uIcc γ.a γ.b)) :
    HasVectorCurveIntegral f γ (vectorCurveIntegral f γ) :=
  hasVectorIntervalIntegral_vectorIntervalIntegral
    (exists_hasVectorCurveIntegral_of_continuousOn hf)

/-- Applying a continuous linear functional to `vectorCurveIntegral f γ` gives the scalar contour
integral along `γ`. -/
theorem apply_vectorCurveIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (hf : ContinuousOn f (γ '' Set.uIcc γ.a γ.b)) (φ : StrongDual ℂ E) :
    φ (vectorCurveIntegral f γ) = ∫ t in γ.a..γ.b, deriv γ t • φ (f (γ t)) :=
  (hasVectorCurveIntegral_vectorCurveIntegral_of_continuousOn hf).apply φ

variable [T1Space E]

/-- Additivity of `vectorCurveIntegral` in integrands continuous on the image of `γ`. -/
theorem vectorCurveIntegral_add [QuasiCompleteSpace ℂ E]
    {f g : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (hf : ContinuousOn f (γ '' Set.uIcc γ.a γ.b))
    (hg : ContinuousOn g (γ '' Set.uIcc γ.a γ.b)) :
    vectorCurveIntegral (fun z ↦ f z + g z) γ =
      vectorCurveIntegral f γ + vectorCurveIntegral g γ := by
  simp only [vectorCurveIntegral, smul_add]
  exact vectorIntervalIntegral_add (exists_hasVectorCurveIntegral_of_continuousOn hf)
    (exists_hasVectorCurveIntegral_of_continuousOn hg)

/-- Subtraction of `vectorCurveIntegral` in integrands continuous on the image of `γ`. -/
theorem vectorCurveIntegral_sub [QuasiCompleteSpace ℂ E]
    {f g : ℂ → E} {γ : TauCeti.Contour.PiecewiseC1ClosedCurve}
    (hf : ContinuousOn f (γ '' Set.uIcc γ.a γ.b))
    (hg : ContinuousOn g (γ '' Set.uIcc γ.a γ.b)) :
    vectorCurveIntegral (fun z ↦ f z - g z) γ =
      vectorCurveIntegral f γ - vectorCurveIntegral g γ := by
  simp only [vectorCurveIntegral, smul_sub]
  exact vectorIntervalIntegral_sub (exists_hasVectorCurveIntegral_of_continuousOn hf)
    (exists_hasVectorCurveIntegral_of_continuousOn hg)

end CurveIntegralQuasiComplete

/-! ### Vector-valued contour cycle integrals -/

section CycleIntegralDef

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- `HasVectorCycleIntegral f Γ I` asserts that `I : E` is the weakly characterized integral of
`f : ℂ → E` over the contour cycle `Γ`: for every `φ : StrongDual ℂ E`, the contour integrand
of `φ ∘ f` is interval-integrable along every curve in `Γ.support` and
`φ I = TauCeti.Contour.Cycle.integral (fun z ↦ φ (f z)) Γ`. -/
def HasVectorCycleIntegral (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) (I : E) : Prop :=
  ∀ φ : StrongDual ℂ E,
    (∀ γ ∈ FreeAbelianGroup.support Γ,
      IntervalIntegrable (fun t ↦ deriv γ t • φ (f (γ t))) MeasureTheory.volume γ.a γ.b) ∧
      φ I = TauCeti.Contour.Cycle.integral (fun z ↦ φ (f z)) Γ

/-- Unfolding `HasVectorCycleIntegral` into scalar integrability along the support and the scalar
cycle integral identity. -/
theorem hasVectorCycleIntegral_iff {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} {I : E} :
    HasVectorCycleIntegral f Γ I ↔
      ∀ φ : StrongDual ℂ E,
        (∀ γ ∈ FreeAbelianGroup.support Γ,
          IntervalIntegrable (fun t ↦ deriv γ t • φ (f (γ t))) MeasureTheory.volume γ.a γ.b) ∧
          φ I = TauCeti.Contour.Cycle.integral (fun z ↦ φ (f z)) Γ :=
  Iff.rfl

/-- Applying a continuous linear functional to a weakly characterized cycle integral yields the
scalar cycle integral of the composition. -/
theorem HasVectorCycleIntegral.apply {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} {I : E}
    (h : HasVectorCycleIntegral f Γ I) (φ : StrongDual ℂ E) :
    φ I = TauCeti.Contour.Cycle.integral (fun z ↦ φ (f z)) Γ :=
  (h φ).2

/-- Along every curve in the support of `Γ`, the scalar contour integrand of `φ ∘ f` is
interval-integrable. -/
theorem HasVectorCycleIntegral.intervalIntegrable_comp {f : ℂ → E} {Γ : TauCeti.Contour.Cycle}
    {I : E} (h : HasVectorCycleIntegral f Γ I) (φ : StrongDual ℂ E)
    {γ : TauCeti.Contour.PiecewiseC1ClosedCurve} (hγ : γ ∈ FreeAbelianGroup.support Γ) :
    IntervalIntegrable (fun t ↦ deriv γ t • φ (f (γ t))) MeasureTheory.volume γ.a γ.b :=
  (h φ).1 γ hγ

/-- Uniqueness of weakly characterized cycle integrals in a `T₁` complex locally convex space. -/
theorem HasVectorCycleIntegral.unique [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} {I J : E}
    (hI : HasVectorCycleIntegral f Γ I) (hJ : HasVectorCycleIntegral f Γ J) :
    I = J :=
  eq_iff_forall_strongDual_eq.mpr fun φ ↦ (hI φ).2.trans (hJ φ).2.symm

/-- The vector-valued contour integral of `f : ℂ → E` over a cycle `Γ`, obtained by additively
extending `vectorCurveIntegral f` from closed piecewise-`C¹` curve generators. -/
noncomputable def vectorCycleIntegral (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) : E :=
  FreeAbelianGroup.lift (fun γ ↦ vectorCurveIntegral f γ) Γ

/-- Integrating over a one-generator cycle gives `vectorCurveIntegral`. -/
@[simp]
theorem vectorCycleIntegral_of (f : ℂ → E) (γ : TauCeti.Contour.PiecewiseC1ClosedCurve) :
    vectorCycleIntegral f (FreeAbelianGroup.of γ) = vectorCurveIntegral f γ :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Integrating over the zero cycle gives `0`. -/
@[simp]
theorem vectorCycleIntegral_zero_cycle (f : ℂ → E) :
    vectorCycleIntegral f 0 = 0 :=
  map_zero _

/-- Additivity of `vectorCycleIntegral` in the cycle argument. -/
theorem vectorCycleIntegral_cycle_add (f : ℂ → E) (Γ₁ Γ₂ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral f (Γ₁ + Γ₂) =
      vectorCycleIntegral f Γ₁ + vectorCycleIntegral f Γ₂ :=
  map_add _ _ _

/-- Negation of the cycle negates `vectorCycleIntegral`. -/
theorem vectorCycleIntegral_cycle_neg (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral f (-Γ) = -vectorCycleIntegral f Γ :=
  map_neg _ _

/-- Subtraction in the cycle argument commutes with `vectorCycleIntegral`. -/
theorem vectorCycleIntegral_cycle_sub (f : ℂ → E) (Γ₁ Γ₂ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral f (Γ₁ - Γ₂) =
      vectorCycleIntegral f Γ₁ - vectorCycleIntegral f Γ₂ :=
  map_sub _ _ _

/-- Integer scalar multiplication in the cycle argument commutes with `vectorCycleIntegral`. -/
theorem vectorCycleIntegral_cycle_zsmul (f : ℂ → E) (n : ℤ) (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral f (n • Γ) = n • vectorCycleIntegral f Γ :=
  map_zsmul _ _ _

/-- Expansion of `vectorCycleIntegral` as a coefficient-weighted sum over `Γ.support`. -/
theorem vectorCycleIntegral_eq_sum_support (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral f Γ =
      ∑ γ ∈ FreeAbelianGroup.support Γ,
        FreeAbelianGroup.coeff γ Γ • vectorCurveIntegral f γ := by
  conv_lhs => rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of Γ]
  simp only [vectorCycleIntegral, map_sum, map_zsmul, FreeAbelianGroup.lift_apply_of]

end CycleIntegralDef

section CycleIntegralAPI

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- Integrating the zero function over any cycle gives `0`. -/
@[simp]
theorem vectorCycleIntegral_zero_fun (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral (fun _ ↦ (0 : E)) Γ = 0 := by
  rw [vectorCycleIntegral_eq_sum_support]
  simp only [vectorCurveIntegral_zero_fun, smul_zero, Finset.sum_const_zero]

/-- Two functions agreeing on the trace of a cycle have the same vector cycle integral. -/
theorem vectorCycleIntegral_congr {f g : ℂ → E} {Γ : TauCeti.Contour.Cycle}
    (h : Set.EqOn f g Γ.trace) :
    vectorCycleIntegral f Γ = vectorCycleIntegral g Γ := by
  rw [vectorCycleIntegral_eq_sum_support, vectorCycleIntegral_eq_sum_support]
  refine Finset.sum_congr rfl fun γ hγ ↦ congrArg _ (vectorCurveIntegral_congr ?_)
  exact h.mono fun _ hz ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩

/-- Negation of the integrand commutes with `vectorCycleIntegral`. -/
theorem vectorCycleIntegral_neg (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral (fun z ↦ -f z) Γ = -vectorCycleIntegral f Γ := by
  rw [vectorCycleIntegral_eq_sum_support, vectorCycleIntegral_eq_sum_support,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [vectorCurveIntegral_neg, smul_neg]

/-- Complex scalar multiplication of the integrand commutes with `vectorCycleIntegral`. -/
theorem vectorCycleIntegral_const_smul (c : ℂ) (f : ℂ → E) (Γ : TauCeti.Contour.Cycle) :
    vectorCycleIntegral (fun z ↦ c • f z) Γ = c • vectorCycleIntegral f Γ := by
  rw [vectorCycleIntegral_eq_sum_support, vectorCycleIntegral_eq_sum_support, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [vectorCurveIntegral_const_smul, smul_comm]

end CycleIntegralAPI

section CycleIntegralQuasiComplete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- For a function `f : ℂ → E` continuous on `Γ.trace` into a quasi-complete complex locally
convex space, `vectorCycleIntegral f Γ` satisfies `HasVectorCycleIntegral`. -/
theorem hasVectorCycleIntegral_vectorCycleIntegral_of_continuousOn [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} (hf : ContinuousOn f Γ.trace) :
    HasVectorCycleIntegral f Γ (vectorCycleIntegral f Γ) := fun φ ↦ by
  have hcurve : ∀ γ ∈ FreeAbelianGroup.support Γ,
      HasVectorCurveIntegral f γ (vectorCurveIntegral f γ) := fun γ hγ ↦
    hasVectorCurveIntegral_vectorCurveIntegral_of_continuousOn
      (hf.mono fun _ hz ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩)
  refine ⟨fun γ hγ ↦ ?_, ?_⟩
  · simpa only [map_smul] using (hcurve γ hγ).intervalIntegrable_comp φ
  · rw [vectorCycleIntegral_eq_sum_support, TauCeti.Contour.Cycle.integral_eq_sum_support, map_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [map_zsmul, (hcurve γ hγ).apply φ]

/-- Applying any `φ : StrongDual ℂ E` to `vectorCycleIntegral f Γ` yields the scalar cycle
integral of `φ ∘ f` whenever `f` is continuous on `Γ.trace`. -/
theorem apply_vectorCycleIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} (hf : ContinuousOn f Γ.trace) (φ : StrongDual ℂ E) :
    φ (vectorCycleIntegral f Γ) = TauCeti.Contour.Cycle.integral (fun z ↦ φ (f z)) Γ :=
  (hasVectorCycleIntegral_vectorCycleIntegral_of_continuousOn hf).apply φ

variable [T1Space E]

/-- Additivity of `vectorCycleIntegral` in integrands continuous on `Γ.trace`. -/
theorem vectorCycleIntegral_add [QuasiCompleteSpace ℂ E]
    {f g : ℂ → E} {Γ : TauCeti.Contour.Cycle}
    (hf : ContinuousOn f Γ.trace) (hg : ContinuousOn g Γ.trace) :
    vectorCycleIntegral (fun z ↦ f z + g z) Γ =
      vectorCycleIntegral f Γ + vectorCycleIntegral g Γ := by
  rw [vectorCycleIntegral_eq_sum_support, vectorCycleIntegral_eq_sum_support,
    vectorCycleIntegral_eq_sum_support, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ '' Set.uIcc γ.a γ.b ⊆ Γ.trace :=
    fun _ hz ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩
  rw [vectorCurveIntegral_add (hf.mono hsub) (hg.mono hsub), smul_add]

/-- Subtraction of `vectorCycleIntegral` in integrands continuous on `Γ.trace`. -/
theorem vectorCycleIntegral_sub [QuasiCompleteSpace ℂ E]
    {f g : ℂ → E} {Γ : TauCeti.Contour.Cycle}
    (hf : ContinuousOn f Γ.trace) (hg : ContinuousOn g Γ.trace) :
    vectorCycleIntegral (fun z ↦ f z - g z) Γ =
      vectorCycleIntegral f Γ - vectorCycleIntegral g Γ := by
  rw [vectorCycleIntegral_eq_sum_support, vectorCycleIntegral_eq_sum_support,
    vectorCycleIntegral_eq_sum_support, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ '' Set.uIcc γ.a γ.b ⊆ Γ.trace :=
    fun _ hz ↦ TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩
  rw [vectorCurveIntegral_sub (hf.mono hsub) (hg.mono hsub), smul_sub]

end CycleIntegralQuasiComplete

section CycleIntegralBanach

/-- In a complex Banach space, `vectorCycleIntegral` agrees with `TauCeti.Contour.Cycle.integral`
for every function continuous on `Γ.trace`. -/
theorem vectorCycleIntegral_eq_cycle_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {Γ : TauCeti.Contour.Cycle} (hf : ContinuousOn f Γ.trace) :
    vectorCycleIntegral f Γ = TauCeti.Contour.Cycle.integral f Γ := by
  rw [vectorCycleIntegral_eq_sum_support, TauCeti.Contour.Cycle.integral_eq_sum_support]
  refine Finset.sum_congr rfl fun γ hγ ↦ congrArg _ ?_
  exact vectorIntervalIntegral_eq_intervalIntegral
    (TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hf hγ)

end CycleIntegralBanach

/-! ### Vector-valued circle integrals -/

section CircleIntegral

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The weakly characterized vector-valued circle integral of `f : ℂ → E` around the circle of
center `c` and radius `R`. -/
noncomputable def vectorCircleIntegral (f : ℂ → E) (c : ℂ) (R : ℝ) : E :=
  vectorIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) 0 (2 * π)

end CircleIntegral

section CircleIntegralAPI

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [LocallyConvexSpace ℝ E] [T1Space E]

/-- The vector circle integral of the zero function is `0`. -/
@[simp]
theorem vectorCircleIntegral_zero_fun (c : ℂ) (R : ℝ) :
    vectorCircleIntegral (fun _ ↦ (0 : E)) c R = 0 := by
  simp only [vectorCircleIntegral, smul_zero, vectorIntervalIntegral_zero]

/-- The vector circle integral around a circle of radius `0` is `0`. -/
@[simp]
theorem vectorCircleIntegral_zero_radius (f : ℂ → E) (c : ℂ) :
    vectorCircleIntegral f c 0 = 0 := by
  simp only [vectorCircleIntegral, deriv_circleMap, circleMap_zero, Complex.ofReal_zero, zero_mul,
    zero_smul, vectorIntervalIntegral_zero]

end CircleIntegralAPI

section CircleIntegralQuasiComplete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]

/-- Applying a continuous linear functional to `vectorCircleIntegral f c R` yields Mathlib's
scalar circle integral whenever `f` is continuous on `Metric.sphere c |R|`. -/
theorem apply_vectorCircleIntegral [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|))
    (φ : StrongDual ℂ E) :
    φ (vectorCircleIntegral f c R) = ∮ z in C(c, R), φ (f z) := by
  have hd : Continuous (fun θ ↦ deriv (circleMap c R) θ) := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hcont : ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (Set.uIcc 0 (2 * π)) :=
    hd.continuousOn.smul
      (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦ circleMap_mem_sphere' c R θ)
  rw [vectorCircleIntegral, apply_vectorIntervalIntegral_of_continuousOn hcont φ]
  simp only [map_smul, circleIntegral]

variable [T1Space E]

/-- For a function continuous on `Metric.sphere c |R|` into a `T₁` quasi-complete complex locally
convex space, `vectorCircleIntegral f c R` equals
`vectorCycleIntegral f (TauCeti.Contour.circleCycle c R)`. -/
theorem vectorCircleIntegral_eq_vectorCycleIntegral_circleCycle [QuasiCompleteSpace ℂ E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    vectorCircleIntegral f c R =
      vectorCycleIntegral f (TauCeti.Contour.circleCycle c R) :=
  eq_iff_forall_strongDual_eq.mpr fun φ ↦ by
    rw [apply_vectorCircleIntegral hf,
      apply_vectorCycleIntegral (by rwa [TauCeti.Contour.Cycle.trace_circleCycle]),
      TauCeti.Contour.Cycle.integral_circleCycle]

end CircleIntegralQuasiComplete

section CircleIntegralBanach

/-- In a complex Banach space, `vectorCircleIntegral` agrees with Mathlib's `circleIntegral` for
every function continuous on `Metric.sphere c |R|`. -/
theorem vectorCircleIntegral_eq_circleIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hf : ContinuousOn f (Metric.sphere c |R|)) :
    vectorCircleIntegral f c R = ∮ z in C(c, R), f z := by
  have hd : Continuous (fun θ ↦ deriv (circleMap c R) θ) := by
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 R).mul continuous_const
  have hcont : ContinuousOn (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (Set.uIcc 0 (2 * π)) :=
    hd.continuousOn.smul
      (hf.comp (continuous_circleMap c R).continuousOn fun θ _ ↦ circleMap_mem_sphere' c R θ)
  exact vectorIntervalIntegral_eq_intervalIntegral hcont.intervalIntegrable

end CircleIntegralBanach

end LocallyConvex
