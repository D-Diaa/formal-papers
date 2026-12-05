module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ChartGeometry
public import Mathlib.Topology.MetricSpace.HolderNorm
public import TauCeti.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Holder.Normed

/-!
# Weighted Hölder Banach Spaces on Smooth Strictly Convex Domains

This file constructs the Cheng–Yau weighted Hölder Banach spaces `WeightedC0Alpha D r₀` and
`WeightedC2Alpha D r₀` (with fixed Hölder exponent `α = 1 / 2`) over a smooth strictly convex
bounded domain `D : SmoothStrictlyConvexDomain n` equipped with a Blaschke chart radius `r₀`:

- `TauCeti.weightedAlpha`: the fixed Hölder exponent `1 / 2 : ℝ≥0`.
- `TauCeti.WeightedC0Alpha`: Banach space (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`)
  of functions vanishing outside `D.domain` with uniformly bounded `C^{0,1/2}` chart norms on
  `closedBall 0 r₀.val`.
- `TauCeti.WeightedC0Alpha.holderOnWith_two_mul_of_uniform`: under `IsUniformChartRadius D r₀`,
  the `WeightedC0Alpha D r₀` norm controls the `C^{1/2}` seminorm on the doubled ball
  `closedBall 0 (2 * r₀.val)`.
- `TauCeti.WeightedC2Alpha`: Banach space (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`)
  of `C²` functions on `D.domain` vanishing outside `D.domain` with uniformly bounded `C^{2,1/2}`
  chart norms on `closedBall 0 r₀.val`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace TauCeti

/-- Fixed Hölder exponent `α = 1 / 2` for the Cheng–Yau weighted Schauder spaces. -/
def weightedAlpha : ℝ≥0 := 1 / 2

lemma weightedAlpha_pos : (0 : ℝ≥0) < weightedAlpha := by
  simp [weightedAlpha]

lemma weightedAlpha_lt_one : weightedAlpha < 1 := by
  simp [weightedAlpha]; norm_num

section HolderHelpers

variable {X Y : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Y]

private lemma coe_toNNReal_eq_max (M : ℝ) : (M.toNNReal : ℝ) = max M 0 := by
  by_cases h : 0 ≤ M
  · rw [Real.coe_toNNReal M h, max_eq_left h]
  · rw [Real.toNNReal_of_nonpos (le_of_not_ge h), NNReal.coe_zero, max_eq_right (le_of_not_ge h)]

private lemma holderOnWith_zero_fn (s : Set X) (r : ℝ≥0) :
    HolderOnWith (0 : ℝ≥0) r (fun _ : X ↦ (0 : Y)) s := by
  intro x _ y _
  simp

private lemma holderOnWith_mono_const {C₁ C₂ r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : HolderOnWith C₁ r f s) (hC : C₁ ≤ C₂) : HolderOnWith C₂ r f s := fun x hx y hy ↦
  (h x hx y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

private lemma holderOnWith_add_fn {C₁ C₂ r : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith C₁ r f s) (hg : HolderOnWith C₂ r g s) :
    HolderOnWith (C₁ + C₂) r (fun x ↦ f x + g x) s := fun x hx y hy ↦ by
  calc edist (f x + g x) (f y + g y)
      ≤ edist (f x) (f y) + edist (g x) (g y) := edist_add_add_le _ _ _ _
    _ ≤ (C₁ : ENNReal) * edist x y ^ (r : ℝ) + (C₂ : ENNReal) * edist x y ^ (r : ℝ) :=
        add_le_add (hf x hx y hy) (hg x hx y hy)
    _ = ((C₁ + C₂ : ℝ≥0) : ENNReal) * edist x y ^ (r : ℝ) := by
        rw [ENNReal.coe_add, add_mul]

private lemma holderOnWith_neg_fn {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) : HolderOnWith C r (fun x ↦ -f x) s := fun x hx y hy ↦ by
  simpa [edist_neg_neg] using hf x hx y hy

private lemma holderOnWith_smul_fn [NormedSpace ℝ Y] {C r : ℝ≥0} {f : X → Y} {s : Set X} (c : ℝ)
    (hf : HolderOnWith C r f s) : HolderOnWith (‖c‖₊ * C) r (fun x ↦ c • f x) s :=
  fun x hx y hy ↦ by
    calc edist (c • f x) (c • f y)
        = (‖c‖₊ : ENNReal) * edist (f x) (f y) := by
          rw [edist_dist, edist_dist, dist_smul₀, ENNReal.ofReal_mul (norm_nonneg c),
            ENNReal.ofReal_eq_coe_nnreal (norm_nonneg c)]
          rfl
      _ ≤ (‖c‖₊ : ENNReal) * ((C : ENNReal) * edist x y ^ (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf x hx y hy) (by positivity)
      _ = ((‖c‖₊ * C : ℝ≥0) : ENNReal) * edist x y ^ (r : ℝ) := by
          rw [ENNReal.coe_mul, mul_assoc]

private lemma holderOnWith_congr_fn {C r : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith C r f s) (hfg : EqOn f g s) : HolderOnWith C r g s := fun x hx y hy ↦ by
  rw [← hfg hx, ← hfg hy]
  exact hf x hx y hy

private lemma holderWith_mono_const {C₁ C₂ r : ℝ≥0} {f : X → Y}
    (h : HolderWith C₁ r f) (hC : C₁ ≤ C₂) : HolderWith C₂ r f := fun x y ↦
  (h x y).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))

end HolderHelpers

section WeightedSpacesDef

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n) (r₀ : D.ChartRadius)

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma chartMap_eq {D : SmoothStrictlyConvexDomain n} (x₀ y : E) :
    D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

/-- Chart `C^{0,1/2}` norm of `f : E → ℝ` on `closedBall 0 r₀.val` centered at `x₀`. -/
def chartC0AlphaNorm (f : E → ℝ) (x₀ : E) : ℝ :=
  (⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)|) +
    (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) : ℝ)

/-- Weighted `C^{0,1/2}` Banach space on `D.domain`, consisting of functions vanishing outside
`D.domain` with uniformly bounded `C^{0,1/2}` norm on every Blaschke chart ball
`closedBall 0 r₀.val`. -/
structure WeightedC0Alpha where
  /-- Underlying scalar function on `ℝⁿ`. -/
  toFun : E → ℝ
  /-- Vanishes outside `D.domain`. -/
  zero_outside : ∀ x ∉ D.domain, toFun x = 0
  /-- Uniform `C^{0,1/2}` bound across all Blaschke charts `x₀ ∈ D.domain`. -/
  bounded : ∃ M : ℝ, ∀ x₀ ∈ D.domain,
    (∀ y ∈ closedBall (0 : E) r₀.val, |toFun (D.chartMap x₀ y)| ≤ M) ∧
    HolderOnWith M.toNNReal weightedAlpha (toFun ∘ D.chartMap x₀) (closedBall (0 : E) r₀.val)

namespace WeightedC0Alpha

variable {D r₀}

instance : CoeFun (WeightedC0Alpha D r₀) fun _ ↦ E → ℝ := ⟨WeightedC0Alpha.toFun⟩

@[ext]
lemma ext {f g : WeightedC0Alpha D r₀} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma ext_on_domain {f g : WeightedC0Alpha D r₀} (h : ∀ x ∈ D.domain, f x = g x) : f = g := by
  ext x
  by_cases hx : x ∈ D.domain
  · exact h x hx
  · rw [f.zero_outside x hx, g.zero_outside x hx]

lemma memHolder_chart (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    MemHolder weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) := by
  obtain ⟨M, hM⟩ := f.bounded
  exact ⟨M.toNNReal, (hM x₀ hx₀).2.holderWith⟩

lemma bddAbove_abs_chart (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    BddAbove (range fun y : closedBall (0 : E) r₀.val ↦ |f (D.chartMap x₀ y)|) := by
  obtain ⟨M, hM⟩ := f.bounded
  exact ⟨M, by rintro _ ⟨y, rfl⟩; exact (hM x₀ hx₀).1 y y.2⟩

lemma chartC0AlphaNorm_nonneg (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    0 ≤ chartC0AlphaNorm D r₀ f x₀ := by
  have h1 : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)| :=
    le_ciSup_of_le (f.bddAbove_abs_chart hx₀) ⟨0, mem_closedBall_self r₀.pos.le⟩ (abs_nonneg _)
  have h2 : (0 : ℝ) ≤ nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) := NNReal.coe_nonneg _
  exact add_nonneg h1 h2

lemma bddAbove_chartC0AlphaNorm (f : WeightedC0Alpha D r₀) :
    BddAbove (range fun x₀ : D.domain ↦ chartC0AlphaNorm D r₀ f x₀) := by
  obtain ⟨M, hM⟩ := f.bounded
  refine ⟨max M 0 + max M 0, ?_⟩
  rintro _ ⟨x₀, rfl⟩
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)|) ≤ max M 0 :=
    ciSup_le fun y ↦ ((hM x₀ x₀.2).1 y y.2).trans (le_max_left M 0)
  have h2 : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) : ℝ) ≤ max M 0 := by
    have hh : nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) ≤ M.toNNReal :=
      (hM x₀ x₀.2).2.holderWith.nnholderNorm_le
    exact (NNReal.coe_le_coe.mpr hh).trans_eq (coe_toNNReal_eq_max M)
  exact add_le_add h1 h2

instance : Zero (WeightedC0Alpha D r₀) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ rfl, ⟨0, fun _ _ ↦ ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩⟩

instance : Add (WeightedC0Alpha D r₀) where
  add f g := ⟨fun x ↦ f x + g x, fun x hx ↦ by simp [f.zero_outside x hx, g.zero_outside x hx], by
    obtain ⟨Mf, hMf⟩ := f.bounded
    obtain ⟨Mg, hMg⟩ := g.bounded
    refine ⟨max Mf 0 + max Mg 0, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · calc |f (D.chartMap x₀ y) + g (D.chartMap x₀ y)|
          ≤ |f (D.chartMap x₀ y)| + |g (D.chartMap x₀ y)| := abs_add_le _ _
        _ ≤ max Mf 0 + max Mg 0 :=
            add_le_add (((hMf x₀ hx₀).1 y hy).trans (le_max_left _ _))
              (((hMg x₀ hx₀).1 y hy).trans (le_max_left _ _))
    · have h := holderOnWith_add_fn (hMf x₀ hx₀).2 (hMg x₀ hx₀).2
      have hle : Mf.toNNReal + Mg.toNNReal ≤ (max Mf 0 + max Mg 0).toNNReal := by
        rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_toNNReal_eq_max, coe_toNNReal_eq_max,
          Real.coe_toNNReal _ (add_nonneg (le_max_right Mf 0) (le_max_right Mg 0))]
      exact holderOnWith_mono_const h hle⟩

instance : Neg (WeightedC0Alpha D r₀) where
  neg f := ⟨fun x ↦ -f x, fun x hx ↦ by simp [f.zero_outside x hx], by
    obtain ⟨M, hM⟩ := f.bounded
    exact ⟨M, fun x₀ hx₀ ↦ ⟨fun y hy ↦ by simpa using (hM x₀ hx₀).1 y hy,
      holderOnWith_neg_fn (hM x₀ hx₀).2⟩⟩⟩

instance : Sub (WeightedC0Alpha D r₀) where
  sub f g := f + (-g)

instance : SMul ℝ (WeightedC0Alpha D r₀) where
  smul c f := ⟨fun x ↦ c * f x, fun x hx ↦ by simp [f.zero_outside x hx], by
    obtain ⟨M, hM⟩ := f.bounded
    refine ⟨|c| * max M 0, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (((hM x₀ hx₀).1 y hy).trans (le_max_left _ _)) (abs_nonneg c)
    · have h := holderOnWith_smul_fn c (hM x₀ hx₀).2
      have hle : ‖c‖₊ * M.toNNReal ≤ (|c| * max M 0).toNNReal := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, coe_toNNReal_eq_max,
          Real.coe_toNNReal _ (mul_nonneg (abs_nonneg c) (le_max_right M 0))]
      exact holderOnWith_mono_const h hle⟩

instance : AddCommGroup (WeightedC0Alpha D r₀) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _
  zero_add := fun _ ↦ ext fun _ ↦ zero_add _
  add_zero := fun _ ↦ ext fun _ ↦ add_zero _
  add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _
  neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg := fun _ _ ↦ rfl

instance : Module ℝ (WeightedC0Alpha D r₀) where
  one_smul := fun _ ↦ ext fun _ ↦ one_mul _
  mul_smul := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _
  smul_zero := fun _ ↦ ext fun _ ↦ mul_zero _
  smul_add := fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _
  add_smul := fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _
  zero_smul := fun _ ↦ ext fun _ ↦ zero_mul _

@[simp] lemma zero_apply (x : E) : (0 : WeightedC0Alpha D r₀) x = 0 := rfl

@[simp] lemma add_apply (f g : WeightedC0Alpha D r₀) (x : E) : (f + g) x = f x + g x := rfl

@[simp] lemma neg_apply (f : WeightedC0Alpha D r₀) (x : E) : (-f) x = -f x := rfl

@[simp] lemma sub_apply (f g : WeightedC0Alpha D r₀) (x : E) : (f - g) x = f x - g x :=
  (sub_eq_add_neg (f x) (g x)).symm

@[simp] lemma smul_apply (c : ℝ) (f : WeightedC0Alpha D r₀) (x : E) :
    (c • f) x = c * f x := rfl

instance : Norm (WeightedC0Alpha D r₀) where
  norm f := ⨆ x₀ : D.domain, chartC0AlphaNorm D r₀ f x₀

lemma norm_def (f : WeightedC0Alpha D r₀) :
    ‖f‖ = ⨆ x₀ : D.domain, chartC0AlphaNorm D r₀ f x₀ := rfl

lemma chartC0AlphaNorm_le_norm (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    chartC0AlphaNorm D r₀ f x₀ ≤ ‖f‖ :=
  le_ciSup f.bddAbove_chartC0AlphaNorm ⟨x₀, hx₀⟩

lemma abs_apply_le_norm (f : WeightedC0Alpha D r₀) (x : E) : |f x| ≤ ‖f‖ := by
  by_cases hx : x ∈ D.domain
  · have h1 : |f x| ≤ ⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x y)| := by
      have h0 := le_ciSup (f.bddAbove_abs_chart hx) ⟨0, mem_closedBall_self r₀.pos.le⟩
      simpa using h0
    have h2 : 0 ≤ (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x)) : ℝ) := NNReal.coe_nonneg _
    exact (le_add_of_le_of_nonneg h1 h2).trans (f.chartC0AlphaNorm_le_norm hx)
  · rw [f.zero_outside x hx, abs_zero]
    obtain ⟨x₀, hx₀⟩ := D.nonempty
    exact (f.chartC0AlphaNorm_nonneg hx₀).trans (f.chartC0AlphaNorm_le_norm hx₀)

lemma holderOnWith_chart_norm (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    HolderOnWith ‖f‖.toNNReal weightedAlpha (f ∘ D.chartMap x₀) (closedBall (0 : E) r₀.val) := by
  have h1 := (f.memHolder_chart hx₀).holderWith
  have hsup0 : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)| :=
    le_ciSup_of_le (f.bddAbove_abs_chart hx₀) ⟨0, mem_closedBall_self r₀.pos.le⟩ (abs_nonneg _)
  have hle : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) : ℝ) ≤ ‖f‖ :=
    (le_add_of_nonneg_left hsup0).trans (f.chartC0AlphaNorm_le_norm hx₀)
  have hle' : nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (f ∘ D.chartMap x₀)) ≤ ‖f‖.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg _).trans hle)]
    exact hle
  intro y₁ hy₁ y₂ hy₂
  exact holderWith_mono_const h1 hle' ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩

lemma norm_le_of_forall_chartC0AlphaNorm_le (f : WeightedC0Alpha D r₀) {M : ℝ}
    (h : ∀ x₀ ∈ D.domain, chartC0AlphaNorm D r₀ f x₀ ≤ M) : ‖f‖ ≤ M := by
  have : Nonempty D.domain := D.nonempty.to_subtype
  exact ciSup_le fun x₀ ↦ h x₀ x₀.2

private lemma chartC0AlphaNorm_smul (c : ℝ) (f : WeightedC0Alpha D r₀) {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) :
    chartC0AlphaNorm D r₀ (c • f).toFun x₀ = |c| * chartC0AlphaNorm D r₀ f.toFun x₀ := by
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, |(c • f) (D.chartMap x₀ y)|) =
      |c| * ⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)| := by
    have heq : (fun y : closedBall (0 : E) r₀.val ↦ |(c • f) (D.chartMap x₀ y)|) =
        fun y : closedBall (0 : E) r₀.val ↦ |c| * |f (D.chartMap x₀ y)| :=
      funext fun y ↦ abs_mul c _
    rw [heq]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  have h2 : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict ((c • f).toFun ∘ D.chartMap x₀)) : ℝ) =
      |c| * (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict (f.toFun ∘ D.chartMap x₀)) : ℝ) := by
    have heq : ((closedBall (0 : E) r₀.val).domRestrict ((c • f).toFun ∘ D.chartMap x₀)) =
        c • ((closedBall (0 : E) r₀.val).domRestrict (f.toFun ∘ D.chartMap x₀)) := rfl
    rw [heq, (f.memHolder_chart hx₀).nnHolderNorm_smul c]
    simp [Real.norm_eq_abs]
  simp only [chartC0AlphaNorm]
  rw [h1, h2, mul_add]

private lemma chartC0AlphaNorm_add_le (f g : WeightedC0Alpha D r₀) {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) :
    chartC0AlphaNorm D r₀ (f + g).toFun x₀ ≤
      chartC0AlphaNorm D r₀ f.toFun x₀ + chartC0AlphaNorm D r₀ g.toFun x₀ := by
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, |(f + g) (D.chartMap x₀ y)|) ≤
      (⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)|) +
      (⨆ y : closedBall (0 : E) r₀.val, |g (D.chartMap x₀ y)|) :=
    ciSup_le fun y ↦ (abs_add_le _ _).trans (add_le_add
      (le_ciSup (f.bddAbove_abs_chart hx₀) y) (le_ciSup (g.bddAbove_abs_chart hx₀) y))
  have h2 : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict ((f + g).toFun ∘ D.chartMap x₀)) : ℝ) ≤
      (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict (f.toFun ∘ D.chartMap x₀)) : ℝ) +
      (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict (g.toFun ∘ D.chartMap x₀)) : ℝ) := by
    have heq : ((closedBall (0 : E) r₀.val).domRestrict ((f + g).toFun ∘ D.chartMap x₀)) =
        ((closedBall (0 : E) r₀.val).domRestrict (f.toFun ∘ D.chartMap x₀)) +
        ((closedBall (0 : E) r₀.val).domRestrict (g.toFun ∘ D.chartMap x₀)) := rfl
    rw [heq]
    exact_mod_cast (f.memHolder_chart hx₀).nnHolderNorm_add_le (g.memHolder_chart hx₀)
  simp only [chartC0AlphaNorm]
  linarith

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedC0Alpha D r₀) :=
  let core : NormedSpace.Core ℝ (WeightedC0Alpha D r₀) :=
    { norm_nonneg := fun f ↦ by
        obtain ⟨x₀, hx₀⟩ := D.nonempty
        exact (f.chartC0AlphaNorm_nonneg hx₀).trans (f.chartC0AlphaNorm_le_norm hx₀)
      norm_smul := fun c f ↦ by
        have : Nonempty D.domain := D.nonempty.to_subtype
        rw [norm_def, norm_def, Real.norm_eq_abs]
        have heq : (fun x₀ : D.domain ↦ chartC0AlphaNorm D r₀ (c • f).toFun x₀) =
            fun x₀ : D.domain ↦ |c| * chartC0AlphaNorm D r₀ f.toFun x₀ :=
          funext fun x₀ ↦ chartC0AlphaNorm_smul c f x₀.2
        rw [heq]
        exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
      norm_triangle := fun f g ↦ by
        have : Nonempty D.domain := D.nonempty.to_subtype
        exact ciSup_le fun x₀ ↦ (chartC0AlphaNorm_add_le f g x₀.2).trans
          (add_le_add (f.chartC0AlphaNorm_le_norm x₀.2) (g.chartC0AlphaNorm_le_norm x₀.2))
      norm_eq_zero_iff := fun f ↦ by
        constructor
        · intro hf
          ext x
          have := f.abs_apply_le_norm x
          rw [hf] at this
          exact abs_nonpos_iff.mp this
        · rintro rfl
          have : Nonempty D.domain := D.nonempty.to_subtype
          refine le_antisymm (ciSup_le fun x₀ ↦ ?_) ?_
          · have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
            have h1 : (⨆ y : closedBall (0 : E) r₀.val,
                |(0 : WeightedC0Alpha D r₀) (D.chartMap x₀ y)|) = 0 := by simp
            have h2 : nnHolderNorm weightedAlpha
                ((closedBall (0 : E) r₀.val).domRestrict
                  ((0 : WeightedC0Alpha D r₀).toFun ∘ D.chartMap x₀)) = 0 := by
              change nnHolderNorm weightedAlpha (0 : closedBall (0 : E) r₀.val → ℝ) = 0
              exact nnHolderNorm_zero (closedBall (0 : E) r₀.val) weightedAlpha
            simp only [chartC0AlphaNorm]
            rw [h1, h2]
            simp
          · obtain ⟨x₀, hx₀⟩ := D.nonempty
            exact ((0 : WeightedC0Alpha D r₀).chartC0AlphaNorm_nonneg hx₀).trans
              ((0 : WeightedC0Alpha D r₀).chartC0AlphaNorm_le_norm hx₀) }
  NormedAddCommGroup.ofCore core

noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedC0Alpha D r₀) :=
  { toModule := inferInstance
    norm_smul_le := fun c f ↦ by
      have : Nonempty D.domain := D.nonempty.to_subtype
      rw [norm_def, norm_def, Real.norm_eq_abs]
      have heq : (fun x₀ : D.domain ↦ chartC0AlphaNorm D r₀ (c • f).toFun x₀) =
          fun x₀ : D.domain ↦ |c| * chartC0AlphaNorm D r₀ f.toFun x₀ :=
        funext fun x₀ ↦ chartC0AlphaNorm_smul c f x₀.2
      rw [heq, ← Real.mul_iSup_of_nonneg (abs_nonneg c) _] }

/-- Completeness of `WeightedC0Alpha D r₀` (Banach space). -/
instance instCompleteSpace : CompleteSpace (WeightedC0Alpha D r₀) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : E, CauchySeq (fun k ↦ u k x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (u m - u k).abs_apply_le_norm x
    rw [sub_apply] at h1
    exact h1.trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hg_zero : ∀ x ∉ D.domain, g x = 0 := fun x hx ↦ by
    have h0 : (fun k ↦ (u k) x) = fun _ ↦ 0 := funext fun k ↦ (u k).zero_outside x hx
    exact tendsto_nhds_unique (hg x) (by rw [h0]; exact tendsto_const_nhds)
  obtain ⟨B, hB⟩ := hu.isBounded_range.subset_closedBall (0 : WeightedC0Alpha D r₀)
  have hu_bnd : ∀ k, ‖u k‖ ≤ max B 0 := fun k ↦ by
    have h := hB (mem_range_self k)
    rw [mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left B 0)
  have hg_bnd : ∃ M : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val, |g (D.chartMap x₀ y)| ≤ M) ∧
      HolderOnWith M.toNNReal weightedAlpha (g ∘ D.chartMap x₀) (closedBall (0 : E) r₀.val) := by
    refine ⟨max B 0, fun x₀ hx₀ ↦ ⟨fun y _ ↦ ?_, ?_⟩⟩
    · exact le_of_tendsto (hg (D.chartMap x₀ y)).abs
        (Eventually.of_forall fun k ↦ ((u k).abs_apply_le_norm _).trans (hu_bnd k))
    · intro y₁ hy₁ y₂ hy₂
      have hlim : Tendsto (fun k ↦ edist (u k (D.chartMap x₀ y₁)) (u k (D.chartMap x₀ y₂)))
          atTop (𝓝 (edist (g (D.chartMap x₀ y₁)) (g (D.chartMap x₀ y₂)))) :=
        (hg (D.chartMap x₀ y₁)).edist (hg (D.chartMap x₀ y₂))
      refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have hh := (u k).holderOnWith_chart_norm hx₀ y₁ hy₁ y₂ hy₂
      have hle : ‖u k‖.toNNReal ≤ (max B 0).toNNReal := Real.toNNReal_le_toNNReal (hu_bnd k)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
  let G : WeightedC0Alpha D r₀ := ⟨g, hg_zero, hg_bnd⟩
  refine ⟨G, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu (ε / 4) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u k - G‖ ≤ ε / 2 := by
    refine norm_le_of_forall_chartC0AlphaNorm_le (u k - G) fun x₀ hx₀ ↦ ?_
    have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
    have hsup : (⨆ y : closedBall (0 : E) r₀.val, |(u k - G) (D.chartMap x₀ y)|) ≤ ε / 4 := by
      refine ciSup_le fun y ↦ ?_
      have hlim : Tendsto (fun m ↦ |u k (D.chartMap x₀ y) - u m (D.chartMap x₀ y)|) atTop
          (𝓝 |(u k - G) (D.chartMap x₀ y)|) := by
        simpa [G] using (tendsto_const_nhds.sub (hg (D.chartMap x₀ y))).abs
      refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have h1 := (u k - u m).abs_apply_le_norm (D.chartMap x₀ y)
      exact h1.trans (by simpa [dist_eq_norm] using (hN k hk m hm).le)
    have hhol : (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict ((u k - G) ∘ D.chartMap x₀)) : ℝ) ≤ ε / 4 := by
      have hh : HolderWith (ε / 4).toNNReal weightedAlpha
          ((closedBall (0 : E) r₀.val).domRestrict ((u k - G) ∘ D.chartMap x₀)) := by
        intro y₁ y₂
        have hlim : Tendsto (fun m ↦
            edist ((u k - u m) (D.chartMap x₀ y₁)) ((u k - u m) (D.chartMap x₀ y₂)))
            atTop (𝓝 (edist ((u k - G) (D.chartMap x₀ y₁)) ((u k - G) (D.chartMap x₀ y₂)))) := by
          simpa [G] using (tendsto_const_nhds.sub (hg (D.chartMap x₀ y₁))).edist
            (tendsto_const_nhds.sub (hg (D.chartMap x₀ y₂)))
        refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have h1 := (u k - u m).holderOnWith_chart_norm hx₀ y₁.1 y₁.2 y₂.1 y₂.2
        have hle' : ‖u k - u m‖.toNNReal ≤ (ε / 4).toNNReal :=
          Real.toNNReal_le_toNNReal (by simpa [dist_eq_norm] using (hN k hk m hm).le)
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle') (by positivity))
      have hle' := hh.nnholderNorm_le
      have hcast : ((ε / 4).toNNReal : ℝ) = ε / 4 := Real.coe_toNNReal _ (by positivity)
      exact (NNReal.coe_le_coe.mpr hle').trans_eq hcast
    simp only [chartC0AlphaNorm]
    linarith
  linarith

/-- **Radius-doubling Hölder bound**: under `IsUniformChartRadius D r₀`, the `WeightedC0Alpha D r₀`
norm controls the `C^{1/2}` seminorm of `f ∘ T_{x₀}` on the DOUBLED ball `closedBall 0 (2 * r₀)`
with an explicit constant depending only on `r₀`. -/
lemma holderOnWith_two_mul_of_uniform (hr₀ : D.IsUniformChartRadius r₀)
    (f : WeightedC0Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    HolderOnWith (((2 : ℝ) ^ (1 / 4 : ℝ) + 2 * (r₀.val / 2) ^ (-(1 / 2 : ℝ))) * ‖f‖).toNNReal
      weightedAlpha (f ∘ D.chartMap x₀) (closedBall (0 : E) (2 * r₀.val)) := by
  let C_tr : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) + 2 * (r₀.val / 2) ^ (-(1 / 2 : ℝ))
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_pos : (0 : ℝ) < (r₀.val / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (half_pos r₀.pos) _
  have hC_tr_pos : 0 < C_tr := by positivity
  have hC_nn : 0 ≤ C_tr * ‖f‖ := mul_nonneg hC_tr_pos.le (norm_nonneg f)
  rw [holderOnWith_iff_dist_le]
  intro y₁ hy₁ y₂ hy₂
  rw [Real.coe_toNNReal _ hC_nn]
  have h12 : ((weightedAlpha : ℝ≥0) : ℝ) = 1 / 2 := by simp [weightedAlpha]
  rw [h12]
  by_cases hclose : dist y₁ y₂ ≤ r₀.val / 2
  · set x₁ := D.chartMap x₀ y₁
    have hx₁ : x₁ ∈ D.domain := r₀.mapsTo x₀ hx₀ hy₁
    have hSU₁ : IsUnit (D.chartInvSqrt x₁) := isUnit_of_forall_inner_pos
      (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁) (D.posDef_blaschkeMetric hx₁))
    set w := Ring.inverse (D.chartInvSqrt x₁) (D.chartInvSqrt x₀ (y₂ - y₁))
    have hw_norm : ‖w‖ ≤ Real.sqrt 2 * dist y₁ y₂ := by
      simpa [w, dist_eq_norm, norm_sub_rev] using
        D.norm_ringInverse_chartInvSqrt_comp_le hr₀ hx₀ hy₁ (y₂ - y₁)
    have hw_mem : w ∈ closedBall (0 : E) r₀.val := by
      rw [mem_closedBall, dist_zero_right]
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith [Real.sqrt_nonneg 2]
      calc ‖w‖ ≤ Real.sqrt 2 * dist y₁ y₂ := hw_norm
        _ ≤ 2 * (r₀.val / 2) := mul_le_mul hsq2 hclose dist_nonneg (by norm_num)
        _ = r₀.val := by ring
    have hmap_w : D.chartMap x₁ w = D.chartMap x₀ y₂ := by
      have hR : D.chartInvSqrt x₁ w = D.chartInvSqrt x₀ (y₂ - y₁) := by
        simpa [w, ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU₁) (D.chartInvSqrt x₀ (y₂ - y₁))
      rw [chartMap_eq, hR, map_sub]
      simp only [x₁, chartMap_eq]
      abel
    have h1 := (holderOnWith_iff_dist_le.mp (f.holderOnWith_chart_norm hx₁))
      0 (mem_closedBall_self r₀.pos.le) w hw_mem
    simp only [Function.comp_apply, SmoothStrictlyConvexDomain.chartMap_zero, hmap_w,
      dist_zero_left, Real.coe_toNNReal _ (norm_nonneg f), h12] at h1
    have hw_pow : ‖w‖ ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
      have hle := Real.rpow_le_rpow (norm_nonneg w) hw_norm (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [Real.mul_rpow (Real.sqrt_nonneg 2) dist_nonneg, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hle
      norm_num at hle
      exact hle
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ C_tr := by dsimp only [C_tr]; linarith
    calc dist (f (D.chartMap x₀ y₁)) (f (D.chartMap x₀ y₂))
        ≤ ‖f‖ * ‖w‖ ^ (1 / 2 : ℝ) := h1
      _ ≤ ‖f‖ * ((2 : ℝ) ^ (1 / 4 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_pow (norm_nonneg f)
      _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * ‖f‖) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by ring
      _ ≤ (C_tr * ‖f‖) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
            (Real.rpow_nonneg dist_nonneg _)
  · push Not at hclose
    have h1 : dist (f (D.chartMap x₀ y₁)) (f (D.chartMap x₀ y₂)) ≤ 2 * ‖f‖ := by
      rw [Real.dist_eq]
      calc |f (D.chartMap x₀ y₁) - f (D.chartMap x₀ y₂)|
          ≤ |f (D.chartMap x₀ y₁)| + |f (D.chartMap x₀ y₂)| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.abs_apply_le_norm _) (f.abs_apply_le_norm _)
        _ = 2 * ‖f‖ := by ring
    have hpow : 1 ≤ (r₀.val / 2) ^ (-(1 / 2 : ℝ)) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
      have hge := Real.rpow_le_rpow (half_pos r₀.pos).le hclose.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hprod : (r₀.val / 2) ^ (-(1 / 2 : ℝ)) * (r₀.val / 2) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add (half_pos r₀.pos)]
        norm_num
      calc (1 : ℝ) = (r₀.val / 2) ^ (-(1 / 2 : ℝ)) * (r₀.val / 2) ^ (1 / 2 : ℝ) := hprod.symm
        _ ≤ (r₀.val / 2) ^ (-(1 / 2 : ℝ)) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hge hr_pos.le
    have h2 : 2 * (r₀.val / 2) ^ (-(1 / 2 : ℝ)) ≤ C_tr := by dsimp only [C_tr]; linarith
    calc dist (f (D.chartMap x₀ y₁)) (f (D.chartMap x₀ y₂))
        ≤ 2 * ‖f‖ * 1 := by linarith
      _ ≤ 2 * ‖f‖ * ((r₀.val / 2) ^ (-(1 / 2 : ℝ)) * dist y₁ y₂ ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) (norm_nonneg f))
      _ = (2 * (r₀.val / 2) ^ (-(1 / 2 : ℝ)) * ‖f‖) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by ring
      _ ≤ (C_tr * ‖f‖) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
            (Real.rpow_nonneg dist_nonneg _)

/-- Any bounded Lipschitz function on `D.domain` defines an element of `WeightedC0Alpha D r₀`. -/
def ofBoundedLipschitz (g : E → ℝ) {M L : ℝ} (hM : ∀ x ∈ D.domain, |g x| ≤ M)
    (hL : ∀ x ∈ D.domain, ∀ y ∈ D.domain, |g x - g y| ≤ L * dist x y) :
    WeightedC0Alpha D r₀ :=
  ⟨D.domain.indicator g, fun _ hx ↦ indicator_of_notMem hx g, by
    let S_bnd : ℝ := Real.sqrt (2 * D.maxNegRho / D.c₀)
    let C_hol : ℝ := max (max M 0) (max L 0 * S_bnd * (2 * r₀.val) ^ (1 / 2 : ℝ))
    have hC_nn : 0 ≤ C_hol := (le_max_right M 0).trans (le_max_left _ _)
    refine ⟨C_hol, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, ?_⟩⟩
    · have hyD : D.chartMap x₀ y ∈ D.domain :=
        r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) hy)
      rw [indicator_of_mem hyD]
      exact (hM _ hyD).trans ((le_max_left M 0).trans (le_max_left _ _))
    · rw [holderOnWith_iff_dist_le]
      intro y₁ hy₁ y₂ hy₂
      have hy₁D : D.chartMap x₀ y₁ ∈ D.domain :=
        r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) hy₁)
      have hy₂D : D.chartMap x₀ y₂ ∈ D.domain :=
        r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) hy₂)
      simp only [Function.comp_apply, indicator_of_mem hy₁D, indicator_of_mem hy₂D, Real.dist_eq,
        Real.coe_toNNReal _ hC_nn]
      have h12 : ((weightedAlpha : ℝ≥0) : ℝ) = 1 / 2 := by simp [weightedAlpha]
      rw [h12]
      have hS : dist (D.chartMap x₀ y₁) (D.chartMap x₀ y₂) ≤ S_bnd * dist y₁ y₂ := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : D.chartMap x₀ y₁ - D.chartMap x₀ y₂ = D.chartInvSqrt x₀ (y₁ - y₂) := by
          simp [chartMap_eq, map_sub]
        rw [hsub]
        have h1 := D.norm_chartInvSqrt_apply_le hx₀ (y₁ - y₂)
        have h2 : Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ≤ S_bnd :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
            D.hc₀.le)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      have hd_le : dist y₁ y₂ ≤ 2 * r₀.val := by
        calc dist y₁ y₂ ≤ dist y₁ 0 + dist 0 y₂ := dist_triangle y₁ 0 y₂
          _ = dist y₁ 0 + dist y₂ 0 := by rw [dist_comm 0 y₂]
          _ ≤ r₀.val + r₀.val := add_le_add (mem_closedBall.mp hy₁) (mem_closedBall.mp hy₂)
          _ = 2 * r₀.val := by ring
      have hd_split : dist y₁ y₂ ≤ (2 * r₀.val) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
        have hsq : dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) = dist y₁ y₂ := by
          by_cases h0 : dist y₁ y₂ = 0
          · simp [h0]
          · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm h0))]
            norm_num
        have h1 := Real.rpow_le_rpow dist_nonneg hd_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        calc dist y₁ y₂ = dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := hsq.symm
          _ ≤ (2 * r₀.val) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _)
      have hC_ge : max L 0 * S_bnd * (2 * r₀.val) ^ (1 / 2 : ℝ) ≤ C_hol := le_max_right _ _
      calc |g (D.chartMap x₀ y₁) - g (D.chartMap x₀ y₂)|
          ≤ L * dist (D.chartMap x₀ y₁) (D.chartMap x₀ y₂) := hL _ hy₁D _ hy₂D
        _ ≤ max L 0 * (S_bnd * dist y₁ y₂) :=
            mul_le_mul (le_max_left L 0) hS dist_nonneg (le_max_right L 0)
        _ ≤ max L 0 * (S_bnd * ((2 * r₀.val) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_split (Real.sqrt_nonneg _))
              (le_max_right L 0)
        _ = (max L 0 * S_bnd * (2 * r₀.val) ^ (1 / 2 : ℝ)) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by ring
        _ ≤ C_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg dist_nonneg _)⟩

end WeightedC0Alpha

/-! ### Weighted `C^{2,1/2}` Banach Space `WeightedC2Alpha` -/

/-- Chart `C^{2,1/2}` norm of `η : E → ℝ` on `closedBall 0 r₀.val` centered at `x₀`. -/
def chartC2AlphaNorm (η : E → ℝ) (x₀ : E) : ℝ :=
  (⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)|) +
  (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) +
  (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) +
  (nnHolderNorm weightedAlpha
    ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ)

/-- Weighted `C^{2,1/2}` Banach space on `D.domain`, consisting of `C²` functions on `D.domain`
vanishing outside `D.domain` with uniformly bounded `C^{2,1/2}` norm on every Blaschke chart ball
`closedBall 0 r₀.val`. -/
structure WeightedC2Alpha where
  /-- Underlying scalar function on `ℝⁿ`. -/
  toFun : E → ℝ
  /-- Vanishes outside `D.domain`. -/
  zero_outside : ∀ x ∉ D.domain, toFun x = 0
  /-- `C²` regularity on `D.domain`. -/
  contDiffOn : ContDiffOn ℝ 2 toFun D.domain
  /-- Uniform `C^{2,1/2}` bound across all Blaschke charts `x₀ ∈ D.domain`. -/
  bounded : ∃ M : ℝ, ∀ x₀ ∈ D.domain,
    (∀ y ∈ closedBall (0 : E) r₀.val, |toFun (D.chartMap x₀ y)| ≤ M) ∧
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (toFun ∘ D.chartMap x₀) y‖ ≤ M) ∧
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (toFun ∘ D.chartMap x₀) y‖ ≤ M) ∧
    HolderOnWith M.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (toFun ∘ D.chartMap x₀))
      (closedBall (0 : E) r₀.val)

namespace WeightedC2Alpha

variable {D r₀}

instance : CoeFun (WeightedC2Alpha D r₀) fun _ ↦ E → ℝ := ⟨WeightedC2Alpha.toFun⟩

@[ext]
lemma ext {f g : WeightedC2Alpha D r₀} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr; exact funext h

lemma contDiffAt_chart (η : WeightedC2Alpha D r₀) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    ContDiffAt ℝ 2 (η ∘ D.chartMap x₀) y := by
  have h1 : ContDiffAt ℝ 2 η (D.chartMap x₀ y) :=
    η.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds (r₀.mapsTo x₀ hx₀ hy))
  exact h1.comp y ((D.contDiff_chartMap x₀).contDiffAt.of_le (by simp))

lemma mem_doubled {y : E} (hy : y ∈ closedBall (0 : E) r₀.val) :
    y ∈ closedBall (0 : E) (2 * r₀.val) :=
  closedBall_subset_closedBall (by linarith [r₀.pos]) hy

lemma memHolder_chart (η : WeightedC2Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    MemHolder weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) := by
  obtain ⟨M, hM⟩ := η.bounded
  exact ⟨M.toNNReal, (hM x₀ hx₀).2.2.2.holderWith⟩

lemma bddAbove_terms (η : WeightedC2Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    BddAbove (range fun y : closedBall (0 : E) r₀.val ↦ |η (D.chartMap x₀ y)|) ∧
    BddAbove (range fun y : closedBall (0 : E) r₀.val ↦ ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) ∧
    BddAbove (range fun y : closedBall (0 : E) r₀.val ↦
      ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) := by
  obtain ⟨M, hM⟩ := η.bounded
  exact ⟨⟨M, by rintro _ ⟨y, rfl⟩; exact (hM x₀ hx₀).1 y y.2⟩,
    ⟨M, by rintro _ ⟨y, rfl⟩; exact (hM x₀ hx₀).2.1 y y.2⟩,
    ⟨M, by rintro _ ⟨y, rfl⟩; exact (hM x₀ hx₀).2.2.1 y y.2⟩⟩

lemma chartC2AlphaNorm_nonneg (η : WeightedC2Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    0 ≤ chartC2AlphaNorm D r₀ η x₀ := by
  obtain ⟨hb0, hb1, hb2⟩ := η.bddAbove_terms hx₀
  have h0 : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)| :=
    le_ciSup_of_le hb0 ⟨0, mem_closedBall_self r₀.pos.le⟩ (abs_nonneg _)
  have h1 : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ :=
    le_ciSup_of_le hb1 ⟨0, mem_closedBall_self r₀.pos.le⟩ (norm_nonneg _)
  have h2 : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ :=
    le_ciSup_of_le hb2 ⟨0, mem_closedBall_self r₀.pos.le⟩ (norm_nonneg _)
  have h3 : (0 : ℝ) ≤ nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) :=
    NNReal.coe_nonneg _
  simp only [chartC2AlphaNorm]
  linarith

lemma bddAbove_chartC2AlphaNorm (η : WeightedC2Alpha D r₀) :
    BddAbove (range fun x₀ : D.domain ↦ chartC2AlphaNorm D r₀ η x₀) := by
  obtain ⟨M, hM⟩ := η.bounded
  refine ⟨4 * max M 0, ?_⟩
  rintro _ ⟨x₀, rfl⟩
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have h0 : (⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)|) ≤ max M 0 :=
    ciSup_le fun y ↦ ((hM x₀ x₀.2).1 y y.2).trans (le_max_left M 0)
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) ≤ max M 0 :=
    ciSup_le fun y ↦ ((hM x₀ x₀.2).2.1 y y.2).trans (le_max_left M 0)
  have h2 : (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) ≤
      max M 0 :=
    ciSup_le fun y ↦ ((hM x₀ x₀.2).2.2.1 y y.2).trans (le_max_left M 0)
  have h3 : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ) ≤
      max M 0 := by
    have hh : nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) ≤ M.toNNReal :=
      (hM x₀ x₀.2).2.2.2.holderWith.nnholderNorm_le
    exact (NNReal.coe_le_coe.mpr hh).trans_eq (coe_toNNReal_eq_max M)
  simp only [chartC2AlphaNorm]
  linarith

private lemma fderiv_chart_add (f g : WeightedC2Alpha D r₀) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    fderiv ℝ ((fun x ↦ f x + g x) ∘ D.chartMap x₀) y =
      fderiv ℝ (f ∘ D.chartMap x₀) y + fderiv ℝ (g ∘ D.chartMap x₀) y :=
  fderiv_add ((f.contDiffAt_chart hx₀ hy).differentiableAt (by norm_num))
    ((g.contDiffAt_chart hx₀ hy).differentiableAt (by norm_num))

private lemma iteratedFDeriv_two_chart_add (f g : WeightedC2Alpha D r₀) {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    iteratedFDeriv ℝ 2 ((fun x ↦ f x + g x) ∘ D.chartMap x₀) y =
      iteratedFDeriv ℝ 2 (f ∘ D.chartMap x₀) y + iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀) y :=
  iteratedFDeriv_add_apply (f.contDiffAt_chart hx₀ hy) (g.contDiffAt_chart hx₀ hy)

private lemma fderiv_chart_smul (c : ℝ) (f : WeightedC2Alpha D r₀) {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    fderiv ℝ ((fun x ↦ c * f x) ∘ D.chartMap x₀) y = c • fderiv ℝ (f ∘ D.chartMap x₀) y :=
  fderiv_const_smul ((f.contDiffAt_chart hx₀ hy).differentiableAt (by norm_num)) c

private lemma iteratedFDeriv_two_chart_smul (c : ℝ) (f : WeightedC2Alpha D r₀) {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    iteratedFDeriv ℝ 2 ((fun x ↦ c * f x) ∘ D.chartMap x₀) y =
      c • iteratedFDeriv ℝ 2 (f ∘ D.chartMap x₀) y := by
  have heq : ((fun x ↦ c * f x) ∘ D.chartMap x₀) = fun z ↦ c • (f.toFun ∘ D.chartMap x₀) z := rfl
  rw [heq]
  exact iteratedFDeriv_const_smul_apply' (f.contDiffAt_chart hx₀ hy)

private lemma fderiv_chart_neg (f : WeightedC2Alpha D r₀) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    fderiv ℝ ((fun x ↦ -f x) ∘ D.chartMap x₀) y = -fderiv ℝ (f ∘ D.chartMap x₀) y := by
  have h := fderiv_chart_smul (-1) f hx₀ hy
  have heq : ((fun x ↦ -f x) ∘ D.chartMap x₀) = ((fun x ↦ (-1 : ℝ) * f x) ∘ D.chartMap x₀) := by
    ext z; simp
  rw [heq, h, neg_one_smul]

private lemma iteratedFDeriv_two_chart_neg (f : WeightedC2Alpha D r₀) {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    iteratedFDeriv ℝ 2 ((fun x ↦ -f x) ∘ D.chartMap x₀) y =
      -iteratedFDeriv ℝ 2 (f ∘ D.chartMap x₀) y := by
  have h := iteratedFDeriv_two_chart_smul (-1) f hx₀ hy
  have heq : ((fun x ↦ -f x) ∘ D.chartMap x₀) = ((fun x ↦ (-1 : ℝ) * f x) ∘ D.chartMap x₀) := by
    ext z; simp
  rw [heq, h, neg_one_smul]

instance : Zero (WeightedC2Alpha D r₀) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ rfl, contDiffOn_const, ⟨0, fun x₀ _ ↦ by
    have h0 : ((fun _ : E ↦ (0 : ℝ)) ∘ D.chartMap x₀) = fun _ ↦ 0 := rfl
    rw [h0]
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩⟩

instance : Add (WeightedC2Alpha D r₀) where
  add f g := ⟨fun x ↦ f x + g x, fun x hx ↦ by simp [f.zero_outside x hx, g.zero_outside x hx],
    f.contDiffOn.add g.contDiffOn, by
      obtain ⟨Mf, hMf⟩ := f.bounded
      obtain ⟨Mg, hMg⟩ := g.bounded
      refine ⟨max Mf 0 + max Mg 0, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_,
        fun y hy ↦ ?_, ?_⟩⟩
      · exact (abs_add_le _ _).trans (add_le_add (((hMf x₀ hx₀).1 y hy).trans (le_max_left _ _))
          (((hMg x₀ hx₀).1 y hy).trans (le_max_left _ _)))
      · rw [fderiv_chart_add f g hx₀ (mem_doubled hy)]
        exact (norm_add_le _ _).trans (add_le_add (((hMf x₀ hx₀).2.1 y hy).trans (le_max_left _ _))
          (((hMg x₀ hx₀).2.1 y hy).trans (le_max_left _ _)))
      · rw [iteratedFDeriv_two_chart_add f g hx₀ (mem_doubled hy)]
        exact (norm_add_le _ _).trans (add_le_add
          (((hMf x₀ hx₀).2.2.1 y hy).trans (le_max_left _ _))
          (((hMg x₀ hx₀).2.2.1 y hy).trans (le_max_left _ _)))
      · have hsum := holderOnWith_add_fn (hMf x₀ hx₀).2.2.2 (hMg x₀ hx₀).2.2.2
        have hle : Mf.toNNReal + Mg.toNNReal ≤ (max Mf 0 + max Mg 0).toNNReal := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_toNNReal_eq_max, coe_toNNReal_eq_max,
            Real.coe_toNNReal _ (add_nonneg (le_max_right Mf 0) (le_max_right Mg 0))]
        refine holderOnWith_congr_fn (holderOnWith_mono_const hsum hle) fun y hy ↦ ?_
        exact (iteratedFDeriv_two_chart_add f g hx₀ (mem_doubled hy)).symm⟩

instance : Neg (WeightedC2Alpha D r₀) where
  neg f := ⟨fun x ↦ -f x, fun x hx ↦ by simp [f.zero_outside x hx], f.contDiffOn.neg, by
    obtain ⟨M, hM⟩ := f.bounded
    refine ⟨M, fun x₀ hx₀ ↦ ⟨fun y hy ↦ by simpa using (hM x₀ hx₀).1 y hy,
      fun y hy ↦ by
        rw [fderiv_chart_neg f hx₀ (mem_doubled hy), norm_neg]
        exact (hM x₀ hx₀).2.1 y hy,
      fun y hy ↦ by
        rw [iteratedFDeriv_two_chart_neg f hx₀ (mem_doubled hy), norm_neg]
        exact (hM x₀ hx₀).2.2.1 y hy,
      holderOnWith_congr_fn (holderOnWith_neg_fn (hM x₀ hx₀).2.2.2) fun y hy ↦
        (iteratedFDeriv_two_chart_neg f hx₀ (mem_doubled hy)).symm⟩⟩⟩

instance : Sub (WeightedC2Alpha D r₀) where
  sub f g := f + (-g)

instance : SMul ℝ (WeightedC2Alpha D r₀) where
  smul c f := ⟨fun x ↦ c * f x, fun x hx ↦ by simp [f.zero_outside x hx],
    f.contDiffOn.const_smul c, by
      obtain ⟨M, hM⟩ := f.bounded
      refine ⟨|c| * max M 0, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩⟩
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (((hM x₀ hx₀).1 y hy).trans (le_max_left _ _)) (abs_nonneg c)
      · rw [fderiv_chart_smul c f hx₀ (mem_doubled hy), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (((hM x₀ hx₀).2.1 y hy).trans (le_max_left _ _)) (abs_nonneg c)
      · rw [iteratedFDeriv_two_chart_smul c f hx₀ (mem_doubled hy), norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (((hM x₀ hx₀).2.2.1 y hy).trans (le_max_left _ _)) (abs_nonneg c)
      · have hsm := holderOnWith_smul_fn c (hM x₀ hx₀).2.2.2
        have hle : ‖c‖₊ * M.toNNReal ≤ (|c| * max M 0).toNNReal := by
          rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
            coe_toNNReal_eq_max, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg c) (le_max_right M 0))]
        refine holderOnWith_congr_fn (holderOnWith_mono_const hsm hle) fun y hy ↦ ?_
        exact (iteratedFDeriv_two_chart_smul c f hx₀ (mem_doubled hy)).symm⟩

instance : AddCommGroup (WeightedC2Alpha D r₀) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _
  zero_add := fun _ ↦ ext fun _ ↦ zero_add _
  add_zero := fun _ ↦ ext fun _ ↦ add_zero _
  add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _
  neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg := fun _ _ ↦ rfl

instance : Module ℝ (WeightedC2Alpha D r₀) where
  one_smul := fun _ ↦ ext fun _ ↦ one_mul _
  mul_smul := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _
  smul_zero := fun _ ↦ ext fun _ ↦ mul_zero _
  smul_add := fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _
  add_smul := fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _
  zero_smul := fun _ ↦ ext fun _ ↦ zero_mul _

@[simp] lemma zero_apply (x : E) : (0 : WeightedC2Alpha D r₀) x = 0 := rfl

@[simp] lemma add_apply (f g : WeightedC2Alpha D r₀) (x : E) : (f + g) x = f x + g x := rfl

@[simp] lemma neg_apply (f : WeightedC2Alpha D r₀) (x : E) : (-f) x = -f x := rfl

@[simp] lemma sub_apply (f g : WeightedC2Alpha D r₀) (x : E) : (f - g) x = f x - g x :=
  (sub_eq_add_neg (f x) (g x)).symm

@[simp] lemma smul_apply (c : ℝ) (f : WeightedC2Alpha D r₀) (x : E) :
    (c • f) x = c * f x := rfl

instance : Norm (WeightedC2Alpha D r₀) where
  norm η := ⨆ x₀ : D.domain, chartC2AlphaNorm D r₀ η x₀

lemma norm_def (η : WeightedC2Alpha D r₀) :
    ‖η‖ = ⨆ x₀ : D.domain, chartC2AlphaNorm D r₀ η x₀ := rfl

lemma chartC2AlphaNorm_le_norm (η : WeightedC2Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    chartC2AlphaNorm D r₀ η x₀ ≤ ‖η‖ :=
  le_ciSup η.bddAbove_chartC2AlphaNorm ⟨x₀, hx₀⟩

lemma chart_bounds_le_norm (η : WeightedC2Alpha D r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    (∀ y ∈ closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)| ≤ ‖η‖) ∧
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ ≤ ‖η‖) ∧
    (∀ y ∈ closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ ≤ ‖η‖) ∧
    HolderOnWith ‖η‖.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
      (closedBall (0 : E) r₀.val) := by
  obtain ⟨hb0, hb1, hb2⟩ := η.bddAbove_terms hx₀
  have h0nn : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)| :=
    le_ciSup_of_le hb0 ⟨0, mem_closedBall_self r₀.pos.le⟩ (abs_nonneg _)
  have h1nn : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ :=
    le_ciSup_of_le hb1 ⟨0, mem_closedBall_self r₀.pos.le⟩ (norm_nonneg _)
  have h2nn : 0 ≤ ⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ :=
    le_ciSup_of_le hb2 ⟨0, mem_closedBall_self r₀.pos.le⟩ (norm_nonneg _)
  have h3nn : (0 : ℝ) ≤ nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) :=
    NNReal.coe_nonneg _
  have htot := η.chartC2AlphaNorm_le_norm hx₀
  simp only [chartC2AlphaNorm] at htot
  refine ⟨fun y hy ↦ (le_ciSup hb0 ⟨y, hy⟩).trans (by linarith),
    fun y hy ↦ (le_ciSup hb1 ⟨y, hy⟩).trans (by linarith),
    fun y hy ↦ (le_ciSup hb2 ⟨y, hy⟩).trans (by linarith), ?_⟩
  have h3le : (nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ) ≤
      ‖η‖ := by linarith
  have hle' : nnHolderNorm weightedAlpha
      ((closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) ≤
      ‖η‖.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (h3nn.trans h3le)]
    exact h3le
  intro y₁ hy₁ y₂ hy₂
  exact holderWith_mono_const (η.memHolder_chart hx₀).holderWith hle' ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩

lemma abs_apply_le_norm (η : WeightedC2Alpha D r₀) (x : E) : |η x| ≤ ‖η‖ := by
  by_cases hx : x ∈ D.domain
  · simpa using (η.chart_bounds_le_norm hx).1 0 (mem_closedBall_self r₀.pos.le)
  · rw [η.zero_outside x hx, abs_zero]
    obtain ⟨x₀, hx₀⟩ := D.nonempty
    exact (η.chartC2AlphaNorm_nonneg hx₀).trans (η.chartC2AlphaNorm_le_norm hx₀)

lemma norm_le_of_forall_chartC2AlphaNorm_le (η : WeightedC2Alpha D r₀) {M : ℝ}
    (h : ∀ x₀ ∈ D.domain, chartC2AlphaNorm D r₀ η x₀ ≤ M) : ‖η‖ ≤ M := by
  have : Nonempty D.domain := D.nonempty.to_subtype
  exact ciSup_le fun x₀ ↦ h x₀ x₀.2

private lemma chartC2AlphaNorm_smul (c : ℝ) (η : WeightedC2Alpha D r₀) {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) :
    chartC2AlphaNorm D r₀ (c • η).toFun x₀ = |c| * chartC2AlphaNorm D r₀ η.toFun x₀ := by
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have h0 : (⨆ y : closedBall (0 : E) r₀.val, |(c • η) (D.chartMap x₀ y)|) =
      |c| * ⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)| := by
    have heq : (fun y : closedBall (0 : E) r₀.val ↦ |(c • η) (D.chartMap x₀ y)|) =
        fun y : closedBall (0 : E) r₀.val ↦ |c| * |η (D.chartMap x₀ y)| :=
      funext fun y ↦ abs_mul c _
    rw [heq]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ ((c • η).toFun ∘ D.chartMap x₀) y‖) =
      |c| * ⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η.toFun ∘ D.chartMap x₀) y‖ := by
    have heq : (fun y : closedBall (0 : E) r₀.val ↦ ‖fderiv ℝ ((c • η).toFun ∘ D.chartMap x₀) y‖) =
        fun y : closedBall (0 : E) r₀.val ↦ |c| * ‖fderiv ℝ (η.toFun ∘ D.chartMap x₀) y‖ :=
      funext fun y ↦ by
        change ‖fderiv ℝ ((fun x ↦ c * η x) ∘ D.chartMap x₀) y‖ = _
        rw [fderiv_chart_smul c η hx₀ (mem_doubled y.2), norm_smul, Real.norm_eq_abs]
    rw [heq]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  have h2 : (⨆ y : closedBall (0 : E) r₀.val,
      ‖iteratedFDeriv ℝ 2 ((c • η).toFun ∘ D.chartMap x₀) y‖) =
      |c| * ⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η.toFun ∘ D.chartMap x₀) y‖ := by
    have heq : (fun y : closedBall (0 : E) r₀.val ↦
        ‖iteratedFDeriv ℝ 2 ((c • η).toFun ∘ D.chartMap x₀) y‖) =
        fun y : closedBall (0 : E) r₀.val ↦
          |c| * ‖iteratedFDeriv ℝ 2 (η.toFun ∘ D.chartMap x₀) y‖ :=
      funext fun y ↦ by
        change ‖iteratedFDeriv ℝ 2 ((fun x ↦ c * η x) ∘ D.chartMap x₀) y‖ = _
        rw [iteratedFDeriv_two_chart_smul c η hx₀ (mem_doubled y.2), norm_smul, Real.norm_eq_abs]
    rw [heq]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
  have h3 : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
      (iteratedFDeriv ℝ 2 ((c • η).toFun ∘ D.chartMap x₀))) : ℝ) =
      |c| * (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 (η.toFun ∘ D.chartMap x₀))) : ℝ) := by
    have heq : (closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 ((c • η).toFun ∘ D.chartMap x₀)) =
        c • (closedBall (0 : E) r₀.val).domRestrict
          (iteratedFDeriv ℝ 2 (η.toFun ∘ D.chartMap x₀)) := by
      ext y m
      change iteratedFDeriv ℝ 2 ((fun x ↦ c * η x) ∘ D.chartMap x₀) y m = _
      rw [iteratedFDeriv_two_chart_smul c η hx₀ (mem_doubled y.2)]
      rfl
    rw [heq, (η.memHolder_chart hx₀).nnHolderNorm_smul c]
    simp [Real.norm_eq_abs]
  simp only [chartC2AlphaNorm]
  rw [h0, h1, h2, h3]
  ring

private lemma chartC2AlphaNorm_add_le (f g : WeightedC2Alpha D r₀) {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) :
    chartC2AlphaNorm D r₀ (f + g).toFun x₀ ≤
      chartC2AlphaNorm D r₀ f.toFun x₀ + chartC2AlphaNorm D r₀ g.toFun x₀ := by
  have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  obtain ⟨hf0, hf1, hf2⟩ := f.bddAbove_terms hx₀
  obtain ⟨hg0, hg1, hg2⟩ := g.bddAbove_terms hx₀
  have h0 : (⨆ y : closedBall (0 : E) r₀.val, |(f + g) (D.chartMap x₀ y)|) ≤
      (⨆ y : closedBall (0 : E) r₀.val, |f (D.chartMap x₀ y)|) +
      (⨆ y : closedBall (0 : E) r₀.val, |g (D.chartMap x₀ y)|) :=
    ciSup_le fun y ↦ (abs_add_le _ _).trans (add_le_add (le_ciSup hf0 y) (le_ciSup hg0 y))
  have h1 : (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ ((f + g).toFun ∘ D.chartMap x₀) y‖) ≤
      (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (f.toFun ∘ D.chartMap x₀) y‖) +
      (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (g.toFun ∘ D.chartMap x₀) y‖) :=
    ciSup_le fun y ↦ by
      change ‖fderiv ℝ ((fun x ↦ f x + g x) ∘ D.chartMap x₀) y‖ ≤ _
      rw [fderiv_chart_add f g hx₀ (mem_doubled y.2)]
      exact (norm_add_le _ _).trans (add_le_add (le_ciSup hf1 y) (le_ciSup hg1 y))
  have h2 : (⨆ y : closedBall (0 : E) r₀.val,
      ‖iteratedFDeriv ℝ 2 ((f + g).toFun ∘ D.chartMap x₀) y‖) ≤
      (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (f.toFun ∘ D.chartMap x₀) y‖) +
      (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (g.toFun ∘ D.chartMap x₀) y‖) :=
    ciSup_le fun y ↦ by
      change ‖iteratedFDeriv ℝ 2 ((fun x ↦ f x + g x) ∘ D.chartMap x₀) y‖ ≤ _
      rw [iteratedFDeriv_two_chart_add f g hx₀ (mem_doubled y.2)]
      exact (norm_add_le _ _).trans (add_le_add (le_ciSup hf2 y) (le_ciSup hg2 y))
  have h3 : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
      (iteratedFDeriv ℝ 2 ((f + g).toFun ∘ D.chartMap x₀))) : ℝ) ≤
      (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 (f.toFun ∘ D.chartMap x₀))) : ℝ) +
      (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 (g.toFun ∘ D.chartMap x₀))) : ℝ) := by
    have heq : (closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 ((f + g).toFun ∘ D.chartMap x₀)) =
        (closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (f.toFun ∘ D.chartMap x₀)) +
        (closedBall (0 : E) r₀.val).domRestrict (iteratedFDeriv ℝ 2 (g.toFun ∘ D.chartMap x₀)) := by
      ext y m
      change iteratedFDeriv ℝ 2 ((fun x ↦ f x + g x) ∘ D.chartMap x₀) y m = _
      rw [iteratedFDeriv_two_chart_add f g hx₀ (mem_doubled y.2)]
      rfl
    rw [heq]
    exact_mod_cast (f.memHolder_chart hx₀).nnHolderNorm_add_le (g.memHolder_chart hx₀)
  simp only [chartC2AlphaNorm]
  linarith

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WeightedC2Alpha D r₀) :=
  let core : NormedSpace.Core ℝ (WeightedC2Alpha D r₀) :=
    { norm_nonneg := fun η ↦ by
        obtain ⟨x₀, hx₀⟩ := D.nonempty
        exact (η.chartC2AlphaNorm_nonneg hx₀).trans (η.chartC2AlphaNorm_le_norm hx₀)
      norm_smul := fun c η ↦ by
        have : Nonempty D.domain := D.nonempty.to_subtype
        rw [norm_def, norm_def, Real.norm_eq_abs]
        have heq : (fun x₀ : D.domain ↦ chartC2AlphaNorm D r₀ (c • η).toFun x₀) =
            fun x₀ : D.domain ↦ |c| * chartC2AlphaNorm D r₀ η.toFun x₀ :=
          funext fun x₀ ↦ chartC2AlphaNorm_smul c η x₀.2
        rw [heq]
        exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm
      norm_triangle := fun f g ↦ by
        have : Nonempty D.domain := D.nonempty.to_subtype
        exact ciSup_le fun x₀ ↦ (chartC2AlphaNorm_add_le f g x₀.2).trans
          (add_le_add (f.chartC2AlphaNorm_le_norm x₀.2) (g.chartC2AlphaNorm_le_norm x₀.2))
      norm_eq_zero_iff := fun η ↦ by
        constructor
        · intro hη
          ext x
          have := η.abs_apply_le_norm x
          rw [hη] at this
          exact abs_nonpos_iff.mp this
        · rintro rfl
          have : Nonempty D.domain := D.nonempty.to_subtype
          refine le_antisymm (ciSup_le fun x₀ ↦ ?_) ?_
          · have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
            have h0 : (⨆ y : closedBall (0 : E) r₀.val,
                |(0 : WeightedC2Alpha D r₀) (D.chartMap x₀ y)|) = 0 := by simp
            have h1 : (⨆ y : closedBall (0 : E) r₀.val,
                ‖fderiv ℝ ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀) y‖) = 0 := by
              have : (fun y : closedBall (0 : E) r₀.val ↦
                  ‖fderiv ℝ ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀) y‖) =
                  fun _ ↦ 0 := funext fun y ↦ by
                change ‖fderiv ℝ (fun _ : E ↦ (0 : ℝ)) y‖ = 0; simp
              rw [this]; simp
            have h2 : (⨆ y : closedBall (0 : E) r₀.val,
                ‖iteratedFDeriv ℝ 2 ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀) y‖) = 0 := by
              have : (fun y : closedBall (0 : E) r₀.val ↦
                  ‖iteratedFDeriv ℝ 2 ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀) y‖) =
                  fun _ ↦ 0 := funext fun y ↦ by
                change ‖iteratedFDeriv ℝ 2 (fun _ : E ↦ (0 : ℝ)) y‖ = 0; simp
              rw [this]; simp
            have h3 : nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
                (iteratedFDeriv ℝ 2 ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀))) = 0 := by
              have : (closedBall (0 : E) r₀.val).domRestrict
                  (iteratedFDeriv ℝ 2 ((0 : WeightedC2Alpha D r₀).toFun ∘ D.chartMap x₀)) = 0 := by
                ext y m
                change (iteratedFDeriv ℝ 2 (fun _ : E ↦ (0 : ℝ)) y) m = 0
                simp
              rw [this]
              exact nnHolderNorm_zero (closedBall (0 : E) r₀.val) weightedAlpha
            simp only [chartC2AlphaNorm]
            rw [h0, h1, h2, h3]
            simp
          · obtain ⟨x₀, hx₀⟩ := D.nonempty
            exact ((0 : WeightedC2Alpha D r₀).chartC2AlphaNorm_nonneg hx₀).trans
              ((0 : WeightedC2Alpha D r₀).chartC2AlphaNorm_le_norm hx₀) }
  NormedAddCommGroup.ofCore core

noncomputable instance instNormedSpace : NormedSpace ℝ (WeightedC2Alpha D r₀) :=
  { toModule := inferInstance
    norm_smul_le := fun c η ↦ by
      have : Nonempty D.domain := D.nonempty.to_subtype
      rw [norm_def, norm_def, Real.norm_eq_abs]
      have heq : (fun x₀ : D.domain ↦ chartC2AlphaNorm D r₀ (c • η).toFun x₀) =
          fun x₀ : D.domain ↦ |c| * chartC2AlphaNorm D r₀ η.toFun x₀ :=
        funext fun x₀ ↦ chartC2AlphaNorm_smul c η x₀.2
      rw [heq, ← Real.mul_iSup_of_nonneg (abs_nonneg c) _] }

private lemma norm_bilin_eq_multilinear (L : E →L[ℝ] E →L[ℝ] ℝ) (M : E [×2]→L[ℝ] ℝ)
    (h : ∀ m : Fin 2 → E, M m = L (m 0) (m 1)) : ‖L‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg u))
      fun v ↦ ?_
    have h1 := M.le_opNorm ![u, v]
    have h2 : M ![u, v] = L u v := h ![u, v]
    rw [h2, Fin.prod_univ_two] at h1
    simpa [mul_assoc] using h1
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun m ↦ ?_
    rw [h m, Fin.prod_univ_two]
    calc ‖L (m 0) (m 1)‖ ≤ ‖L (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖L‖ * (‖m 0‖ * ‖m 1‖) := by ring

private lemma norm_fderiv_fderiv_sub_eq (f g : E → ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y‖ =
      ‖iteratedFDeriv ℝ 2 f y - iteratedFDeriv ℝ 2 g y‖ :=
  norm_bilin_eq_multilinear _ _ fun m ↦ by
    simp [iteratedFDeriv_two_apply]

private lemma exists_tendstoUniformlyOn_of_cauchy {α β : Type*} [UniformSpace β]
    [CompleteSpace β] [Zero β] {F : ℕ → α → β} {s : Set α}
    (hc : UniformCauchySeqOn F atTop s) : ∃ g : α → β, TendstoUniformlyOn F g atTop s := by
  have hpt : ∀ x : s, ∃ y : β, Tendsto (fun k ↦ F k x) atTop (𝓝 y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hc.cauchySeq x.2)
  choose w hw using hpt
  refine ⟨Function.extend Subtype.val w (fun _ ↦ 0),
    hc.tendstoUniformlyOn_of_tendsto fun x hx ↦ ?_⟩
  have hval : Function.extend Subtype.val w (fun _ ↦ 0) x = w ⟨x, hx⟩ :=
    Subtype.val_injective.extend_apply w (fun _ ↦ 0) ⟨x, hx⟩
  rw [hval]
  exact hw ⟨x, hx⟩

private lemma fderiv_chart_sub (f g : WeightedC2Alpha D r₀) {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    fderiv ℝ ((f - g).toFun ∘ D.chartMap x₀) y =
      fderiv ℝ (f.toFun ∘ D.chartMap x₀) y - fderiv ℝ (g.toFun ∘ D.chartMap x₀) y := by
  have heq : (f - g).toFun ∘ D.chartMap x₀ =
      fun z ↦ (f.toFun ∘ D.chartMap x₀) z - (g.toFun ∘ D.chartMap x₀) z :=
    funext fun z ↦ sub_apply f g _
  rw [heq]
  exact fderiv_sub ((f.contDiffAt_chart hx₀ hy).differentiableAt (by norm_num))
    ((g.contDiffAt_chart hx₀ hy).differentiableAt (by norm_num))

private lemma iteratedFDeriv_two_chart_sub (f g : WeightedC2Alpha D r₀) {x₀ y : E}
    (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) (2 * r₀.val)) :
    iteratedFDeriv ℝ 2 ((f - g).toFun ∘ D.chartMap x₀) y =
      iteratedFDeriv ℝ 2 (f.toFun ∘ D.chartMap x₀) y -
        iteratedFDeriv ℝ 2 (g.toFun ∘ D.chartMap x₀) y := by
  have heq : (f - g).toFun ∘ D.chartMap x₀ =
      (f.toFun ∘ D.chartMap x₀) - (g.toFun ∘ D.chartMap x₀) :=
    funext fun z ↦ sub_apply f g _
  rw [heq]
  exact iteratedFDeriv_sub_apply (f.contDiffAt_chart hx₀ hy) (g.contDiffAt_chart hx₀ hy)

/-- Completeness of `WeightedC2Alpha D r₀` (Banach space). -/
instance instCompleteSpace : CompleteSpace (WeightedC2Alpha D r₀) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : E, CauchySeq (fun k ↦ u k x) := fun x ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (u m - u k).abs_apply_le_norm x
    rw [sub_apply] at h1
    exact h1.trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  have hg_zero : ∀ x ∉ D.domain, g x = 0 := fun x hx ↦ by
    have h0 : (fun k ↦ (u k) x) = fun _ ↦ 0 := funext fun k ↦ (u k).zero_outside x hx
    exact tendsto_nhds_unique (hg x) (by rw [h0]; exact tendsto_const_nhds)
  have hchart_lim : ∀ x₀ ∈ D.domain,
      ∃ (w1 : E → E →L[ℝ] ℝ) (w2 : E → E →L[ℝ] E →L[ℝ] ℝ),
        TendstoUniformlyOn (fun k ↦ fderiv ℝ ((u k).toFun ∘ D.chartMap x₀)) w1 atTop
          (closedBall (0 : E) r₀.val) ∧
        TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ ((u k).toFun ∘ D.chartMap x₀))) w2 atTop
          (closedBall (0 : E) r₀.val) ∧
        ContinuousOn w2 (closedBall (0 : E) r₀.val) ∧
        (∀ y ∈ ball (0 : E) r₀.val, HasFDerivAt (g ∘ D.chartMap x₀) (w1 y) y) ∧
        (∀ y ∈ ball (0 : E) r₀.val, HasFDerivAt w1 (w2 y) y) := by
    intro x₀ hx₀
    have hc1 : UniformCauchySeqOn (fun k ↦ fderiv ℝ ((u k).toFun ∘ D.chartMap x₀)) atTop
        (closedBall (0 : E) r₀.val) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm k hk y hy ↦ ?_⟩
      rw [dist_eq_norm, ← fderiv_chart_sub (u m) (u k) hx₀ (mem_doubled hy)]
      exact ((u m - u k).chart_bounds_le_norm hx₀).2.1 y hy |>.trans_lt
        (by simpa [dist_eq_norm] using hN m hm k hk)
    have hc2 : UniformCauchySeqOn (fun k ↦ fderiv ℝ (fderiv ℝ ((u k).toFun ∘ D.chartMap x₀))) atTop
        (closedBall (0 : E) r₀.val) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm k hk y hy ↦ ?_⟩
      rw [dist_eq_norm, norm_fderiv_fderiv_sub_eq,
        ← iteratedFDeriv_two_chart_sub (u m) (u k) hx₀ (mem_doubled hy)]
      exact ((u m - u k).chart_bounds_le_norm hx₀).2.2.1 y hy |>.trans_lt
        (by simpa [dist_eq_norm] using hN m hm k hk)
    obtain ⟨w1, hw1⟩ := exists_tendstoUniformlyOn_of_cauchy hc1
    obtain ⟨w2, hw2⟩ := exists_tendstoUniformlyOn_of_cauchy hc2
    have hw2_cont : ContinuousOn w2 (closedBall (0 : E) r₀.val) := by
      refine hw2.continuousOn (Eventually.of_forall fun k y hy ↦ ?_).frequently
      have hc := ((u k).contDiffAt_chart hx₀ (mem_doubled hy)).fderiv_right (m := 1) (by norm_num)
      exact ((hc.fderiv_right (m := 0) (by norm_num)).continuousAt).continuousWithinAt
    have hd1 : ∀ y ∈ ball (0 : E) r₀.val, HasFDerivAt (g ∘ D.chartMap x₀) (w1 y) y := fun y hy ↦
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hw1.mono ball_subset_closedBall)
        (fun k z hz ↦ ((u k).contDiffAt_chart hx₀ (mem_doubled (ball_subset_closedBall hz)))
          |>.differentiableAt (by norm_num) |>.hasFDerivAt)
        (fun z _ ↦ hg (D.chartMap x₀ z)) hy
    have hd2 : ∀ y ∈ ball (0 : E) r₀.val, HasFDerivAt w1 (w2 y) y := fun y hy ↦
      hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hw2.mono ball_subset_closedBall)
        (fun k z hz ↦ (((u k).contDiffAt_chart hx₀ (mem_doubled (ball_subset_closedBall hz)))
          |>.fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by norm_num)).hasFDerivAt)
        (fun z hz ↦ hw1.tendsto_at (ball_subset_closedBall hz)) hy
    exact ⟨w1, w2, hw1, hw2, hw2_cont, hd1, hd2⟩
  have hg_C2 : ContDiffOn ℝ 2 g D.domain := by
    intro x₀ hx₀
    obtain ⟨w1, w2, -, -, hw2_cont, hd1, hd2⟩ := hchart_lim x₀ hx₀
    have hball_C2 : ContDiffOn ℝ 2 (g ∘ D.chartMap x₀) (ball (0 : E) r₀.val) := by
      have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by norm_num
      rw [h2, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      have heq1 : EqOn (fderiv ℝ (g ∘ D.chartMap x₀)) w1 (ball (0 : E) r₀.val) :=
        fun y hy ↦ (hd1 y hy).fderiv
      have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := by norm_num
      rw [contDiffOn_congr heq1, h1, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt,
        fun h ↦ by simp at h, ?_⟩
      rw [contDiffOn_zero]
      have heq2 : EqOn (fderiv ℝ w1) w2 (ball (0 : E) r₀.val) := fun y hy ↦ (hd2 y hy).fderiv
      exact (hw2_cont.mono ball_subset_closedBall).congr fun y hy ↦ heq2 hy
    have hSU : IsUnit (D.chartInvSqrt x₀) := isUnit_of_forall_inner_pos
      (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
    let invChart : E → E := fun x ↦ Ring.inverse (D.chartInvSqrt x₀) (x - x₀)
    have hinv_smooth : ContDiffAt ℝ 2 invChart x₀ :=
      ((Ring.inverse (D.chartInvSqrt x₀)).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
        |>.of_le le_top
    have hinv0 : invChart x₀ = 0 := by simp [invChart]
    have hcomp_eq : (g ∘ D.chartMap x₀) ∘ invChart = g := by
      ext x
      have hR : D.chartInvSqrt x₀ (invChart x) = x - x₀ := by
        simpa [invChart, ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (x - x₀)
      simp [Function.comp_apply, chartMap_eq, hR]
    have hC2_at : ContDiffAt ℝ 2 g x₀ := by
      have hC2_0 : ContDiffAt ℝ 2 (g ∘ D.chartMap x₀) (invChart x₀) := by
        rw [hinv0]
        exact hball_C2.contDiffAt (ball_mem_nhds 0 r₀.pos)
      rw [← hcomp_eq]
      exact hC2_0.comp x₀ hinv_smooth
    exact hC2_at.contDiffWithinAt
  have hchart_conv : ∀ x₀ ∈ D.domain,
      TendstoUniformlyOn (fun k ↦ fderiv ℝ ((u k).toFun ∘ D.chartMap x₀))
        (fderiv ℝ (g ∘ D.chartMap x₀)) atTop (closedBall (0 : E) r₀.val) ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDeriv ℝ 2 ((u k).toFun ∘ D.chartMap x₀))
        (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀)) atTop (closedBall (0 : E) r₀.val) := by
    intro x₀ hx₀
    obtain ⟨w1, w2, hw1, hw2, hw2_cont, hd1, hd2⟩ := hchart_lim x₀ hx₀
    have hg_chart_C2 : ∀ y ∈ closedBall (0 : E) r₀.val,
        ContDiffAt ℝ 2 (g ∘ D.chartMap x₀) y := fun y hy ↦
      (hg_C2.contDiffAt (D.isOpen_domain.mem_nhds (r₀.mapsTo x₀ hx₀ (mem_doubled hy)))).comp y
        ((D.contDiff_chartMap x₀).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    have hdense : closure (ball (0 : E) r₀.val) = closedBall (0 : E) r₀.val :=
      closure_ball (0 : E) r₀.pos.ne'
    have hw1_cont : ContinuousOn w1 (closedBall (0 : E) r₀.val) :=
      hw1.continuousOn (Eventually.of_forall fun k y hy ↦
        (((u k).contDiffAt_chart hx₀ (mem_doubled hy)).fderiv_right (m := 1)
          (by norm_num)).continuousAt.continuousWithinAt).frequently
    have hfg1_cont : ContinuousOn (fderiv ℝ (g ∘ D.chartMap x₀)) (closedBall (0 : E) r₀.val) :=
      fun y hy ↦ ((hg_chart_C2 y hy).fderiv_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    have hfg2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀)))
        (closedBall (0 : E) r₀.val) := fun y hy ↦
      (((hg_chart_C2 y hy).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.continuousWithinAt
    have heq1 : EqOn w1 (fderiv ℝ (g ∘ D.chartMap x₀)) (closedBall (0 : E) r₀.val) :=
      Set.EqOn.of_subset_closure (fun y hy ↦ (hd1 y hy).fderiv.symm)
        hw1_cont hfg1_cont ball_subset_closedBall (by rw [hdense])
    have heq2 : EqOn w2 (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀))) (closedBall (0 : E) r₀.val) := by
      refine Set.EqOn.of_subset_closure (fun y hy ↦ ?_)
        hw2_cont hfg2_cont ball_subset_closedBall (by rw [hdense])
      have hnhds : w1 =ᶠ[𝓝 y] fderiv ℝ (g ∘ D.chartMap x₀) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact (hd1 z hz).fderiv.symm
      rw [← (hd2 y hy).fderiv, hnhds.fderiv_eq]
    refine ⟨hw1.congr_right heq1, ?_⟩
    have hw2' := hw2.congr_right heq2
    rw [Metric.tendstoUniformlyOn_iff] at hw2' ⊢
    intro ε hε
    filter_upwards [hw2' ε hε] with k hk y hy
    have hd_eq : dist (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀) y)
        (iteratedFDeriv ℝ 2 ((u k).toFun ∘ D.chartMap x₀) y) =
        dist (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀)) y)
          (fderiv ℝ (fderiv ℝ ((u k).toFun ∘ D.chartMap x₀)) y) := by
      rw [dist_eq_norm, dist_eq_norm, norm_fderiv_fderiv_sub_eq]
    rw [hd_eq]
    exact hk y hy
  obtain ⟨B, hB⟩ := hu.isBounded_range.subset_closedBall (0 : WeightedC2Alpha D r₀)
  have hu_bnd : ∀ k, ‖u k‖ ≤ max B 0 := fun k ↦ by
    have h := hB (mem_range_self k)
    rw [mem_closedBall, dist_zero_right] at h
    exact h.trans (le_max_left B 0)
  have hg_bnd : ∃ M : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val, |g (D.chartMap x₀ y)| ≤ M) ∧
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖fderiv ℝ (g ∘ D.chartMap x₀) y‖ ≤ M) ∧
      (∀ y ∈ closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀) y‖ ≤ M) ∧
      HolderOnWith M.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀))
        (closedBall (0 : E) r₀.val) := by
    refine ⟨max B 0, fun x₀ hx₀ ↦ ?_⟩
    obtain ⟨hc1, hc2⟩ := hchart_conv x₀ hx₀
    refine ⟨fun y _ ↦ le_of_tendsto (hg (D.chartMap x₀ y)).abs
        (Eventually.of_forall fun k ↦ ((u k).abs_apply_le_norm _).trans (hu_bnd k)),
      fun y hy ↦ le_of_tendsto (hc1.tendsto_at hy).norm (Eventually.of_forall fun k ↦
        (((u k).chart_bounds_le_norm hx₀).2.1 y hy).trans (hu_bnd k)),
      fun y hy ↦ le_of_tendsto (hc2.tendsto_at hy).norm (Eventually.of_forall fun k ↦
        (((u k).chart_bounds_le_norm hx₀).2.2.1 y hy).trans (hu_bnd k)),
      fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    refine le_of_tendsto ((hc2.tendsto_at hy₁).edist (hc2.tendsto_at hy₂))
      (Eventually.of_forall fun k ↦ ?_)
    have hh := ((u k).chart_bounds_le_norm hx₀).2.2.2 y₁ hy₁ y₂ hy₂
    have hle : ‖u k‖.toNNReal ≤ (max B 0).toNNReal := Real.toNNReal_le_toNNReal (hu_bnd k)
    exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
  let G : WeightedC2Alpha D r₀ := ⟨g, hg_zero, hg_C2, hg_bnd⟩
  refine ⟨G, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 8) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u k - G‖ ≤ ε / 2 := by
    refine norm_le_of_forall_chartC2AlphaNorm_le (u k - G) fun x₀ hx₀ ↦ ?_
    obtain ⟨hc1, hc2⟩ := hchart_conv x₀ hx₀
    have : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
    have h0 : (⨆ y : closedBall (0 : E) r₀.val, |(u k - G) (D.chartMap x₀ y)|) ≤ ε / 8 :=
      ciSup_le fun y ↦ le_of_tendsto
        (by simpa [G] using (tendsto_const_nhds.sub (hg (D.chartMap x₀ y))).abs)
        (eventually_atTop.mpr ⟨N, fun m hm ↦ ((u k - u m).abs_apply_le_norm _).trans
          (by simpa [dist_eq_norm] using (hN k hk m hm).le)⟩)
    have h1 : (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ ((u k - G).toFun ∘ D.chartMap x₀) y‖) ≤
        ε / 8 :=
      ciSup_le fun y ↦ by
        rw [fderiv_chart_sub (u k) G hx₀ (mem_doubled y.2)]
        refine le_of_tendsto (tendsto_const_nhds.sub (hc1.tendsto_at y.2)).norm
          (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        rw [← fderiv_chart_sub (u k) (u m) hx₀ (mem_doubled y.2)]
        exact ((u k - u m).chart_bounds_le_norm hx₀).2.1 y y.2 |>.trans
          (by simpa [dist_eq_norm] using (hN k hk m hm).le)
    have h2 : (⨆ y : closedBall (0 : E) r₀.val,
        ‖iteratedFDeriv ℝ 2 ((u k - G).toFun ∘ D.chartMap x₀) y‖) ≤ ε / 8 :=
      ciSup_le fun y ↦ by
        rw [iteratedFDeriv_two_chart_sub (u k) G hx₀ (mem_doubled y.2)]
        refine le_of_tendsto (tendsto_const_nhds.sub (hc2.tendsto_at y.2)).norm
          (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        rw [← iteratedFDeriv_two_chart_sub (u k) (u m) hx₀ (mem_doubled y.2)]
        exact ((u k - u m).chart_bounds_le_norm hx₀).2.2.1 y y.2 |>.trans
          (by simpa [dist_eq_norm] using (hN k hk m hm).le)
    have h3 : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 ((u k - G).toFun ∘ D.chartMap x₀))) : ℝ) ≤ ε / 8 := by
      have hh : HolderWith (ε / 8).toNNReal weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
          (iteratedFDeriv ℝ 2 ((u k - G).toFun ∘ D.chartMap x₀))) := by
        intro y₁ y₂
        change edist (iteratedFDeriv ℝ 2 ((u k - G).toFun ∘ D.chartMap x₀) y₁)
          (iteratedFDeriv ℝ 2 ((u k - G).toFun ∘ D.chartMap x₀) y₂) ≤ _
        rw [iteratedFDeriv_two_chart_sub (u k) G hx₀ (mem_doubled y₁.2),
          iteratedFDeriv_two_chart_sub (u k) G hx₀ (mem_doubled y₂.2)]
        refine le_of_tendsto
          ((tendsto_const_nhds.sub (hc2.tendsto_at y₁.2)).edist
            (tendsto_const_nhds.sub (hc2.tendsto_at y₂.2)))
          (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        rw [← iteratedFDeriv_two_chart_sub (u k) (u m) hx₀ (mem_doubled y₁.2),
          ← iteratedFDeriv_two_chart_sub (u k) (u m) hx₀ (mem_doubled y₂.2)]
        have h1 := ((u k - u m).chart_bounds_le_norm hx₀).2.2.2 y₁.1 y₁.2 y₂.1 y₂.2
        have hle' : ‖u k - u m‖.toNNReal ≤ (ε / 8).toNNReal :=
          Real.toNNReal_le_toNNReal (by simpa [dist_eq_norm] using (hN k hk m hm).le)
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle') (by positivity))
      have hcast : ((ε / 8).toNNReal : ℝ) = ε / 8 := Real.coe_toNNReal _ (by positivity)
      exact (NNReal.coe_le_coe.mpr hh.nnholderNorm_le).trans_eq hcast
    simp only [chartC2AlphaNorm]
    linarith
  linarith

end WeightedC2Alpha

end WeightedSpacesDef

end TauCeti
