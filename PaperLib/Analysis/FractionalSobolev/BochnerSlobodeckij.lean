module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Bochner-Slobodeckij Seminorms and Spaces on Bounded Open Intervals

This file defines the Bochner-Slobodeckij Gagliardo seminorm, full norm, and membership
predicate `MemBochnerSlobodeckij` for functions `f : ℝ → X` valued in a normed additive
commutative group `X` over a bounded open interval `(a, b)`.

## Main Definitions

* `MeasureTheory.bochnerSlobodeckijSeminorm`: the Gagliardo fractional seminorm
  `[f]_{W^{s,r}(a,b; X)} = (∫_{(a,b)} ∫_{(a,b)} ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1)) ^ (1 / r)`.
* `MeasureTheory.MemBochnerSlobodeckij`: membership predicate requiring `MemLp` of exponent
  `ENNReal.ofReal r` on `(a, b)` together with product integrability of the difference quotient.
* `MeasureTheory.bochnerSlobodeckijNorm`: the full Bochner-Slobodeckij norm
  `‖f‖_{W^{s,r}(a,b; X)}`.
-/

open scoped ENNReal

noncomputable section

public section

namespace MeasureTheory

section Definitions

variable {X : Type*} [NormedAddCommGroup X]

/-- The Bochner-Slobodeckij Gagliardo seminorm of `f : ℝ → X` of order `s` and exponent `r`
on the open interval `(a, b)`. -/
@[expose]
def bochnerSlobodeckijSeminorm (a b s r : ℝ) (f : ℝ → X) : ℝ :=
  (∫ t in Set.Ioo a b, ∫ τ in Set.Ioo a b,
    ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1)) ^ (1 / r)

theorem bochnerSlobodeckijSeminorm_def (a b s r : ℝ) (f : ℝ → X) :
    bochnerSlobodeckijSeminorm a b s r f =
      (∫ t in Set.Ioo a b, ∫ τ in Set.Ioo a b,
        ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1)) ^ (1 / r) :=
  rfl

/-- Nonnegativity of the Bochner-Slobodeckij Gagliardo seminorm. -/
theorem bochnerSlobodeckijSeminorm_nonneg (a b s r : ℝ) (f : ℝ → X) :
    0 ≤ bochnerSlobodeckijSeminorm a b s r f := by
  rw [bochnerSlobodeckijSeminorm_def]
  refine Real.rpow_nonneg (integral_nonneg fun t ↦ integral_nonneg fun τ ↦ ?_) _
  exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

@[simp]
theorem bochnerSlobodeckijSeminorm_const (a b s r : ℝ) (hr : r ≠ 0) (c : X) :
    bochnerSlobodeckijSeminorm a b s r (fun _ ↦ c) = 0 := by
  simp [bochnerSlobodeckijSeminorm_def, hr]

@[simp]
theorem bochnerSlobodeckijSeminorm_zero_fun (a b s r : ℝ) (hr : r ≠ 0) :
    bochnerSlobodeckijSeminorm a b s r (0 : ℝ → X) = 0 :=
  bochnerSlobodeckijSeminorm_const a b s r hr 0

/-- Negation invariance of the Bochner-Slobodeckij Gagliardo seminorm. -/
theorem bochnerSlobodeckijSeminorm_neg (a b s r : ℝ) (f : ℝ → X) :
    bochnerSlobodeckijSeminorm a b s r (-f) = bochnerSlobodeckijSeminorm a b s r f := by
  simp only [bochnerSlobodeckijSeminorm_def, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

/-- Almost-everywhere congruence of the Bochner-Slobodeckij Gagliardo seminorm on `(a, b)`. -/
theorem bochnerSlobodeckijSeminorm_congr_ae {a b s r : ℝ} {f g : ℝ → X}
    (hfg : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    bochnerSlobodeckijSeminorm a b s r f = bochnerSlobodeckijSeminorm a b s r g := by
  simp only [bochnerSlobodeckijSeminorm_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  refine integral_congr_ae ?_
  filter_upwards [hfg] with τ hτ
  rw [ht, hτ]

/-- Membership of `f : ℝ → X` in the Bochner-Slobodeckij fractional Sobolev space
`W^{s,r}(a, b; X)`. -/
@[expose]
def MemBochnerSlobodeckij (a b s r : ℝ) (f : ℝ → X) : Prop :=
  MemLp f (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b)) ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1))
      (Set.Ioo a b ×ˢ Set.Ioo a b) volume

theorem memBochnerSlobodeckij_def (a b s r : ℝ) (f : ℝ → X) :
    MemBochnerSlobodeckij a b s r f ↔
      MemLp f (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b)) ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1))
          (Set.Ioo a b ×ˢ Set.Ioo a b) volume :=
  Iff.rfl

@[simp, grind =]
theorem memBochnerSlobodeckij_iff (a b s r : ℝ) (f : ℝ → X) :
    MemBochnerSlobodeckij a b s r f ↔
      MemLp f (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b)) ∧
        IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1))
          (Set.Ioo a b ×ˢ Set.Ioo a b) volume :=
  Iff.rfl

theorem MemBochnerSlobodeckij.memLp {a b s r : ℝ} {f : ℝ → X}
    (hf : MemBochnerSlobodeckij a b s r f) :
    MemLp f (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b)) :=
  hf.1

theorem MemBochnerSlobodeckij.integrableOn_diff {a b s r : ℝ} {f : ℝ → X}
    (hf : MemBochnerSlobodeckij a b s r f) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1))
      (Set.Ioo a b ×ˢ Set.Ioo a b) volume :=
  hf.2

/-- The full Bochner-Slobodeckij norm of `f : ℝ → X` of order `s` and exponent `r`
on `(a, b)`. -/
@[expose]
def bochnerSlobodeckijNorm (a b s r : ℝ) (f : ℝ → X) : ℝ :=
  ((∫ t in Set.Ioo a b, ‖f t‖ ^ r) +
    ∫ t in Set.Ioo a b, ∫ τ in Set.Ioo a b,
      ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1)) ^ (1 / r)

theorem bochnerSlobodeckijNorm_def (a b s r : ℝ) (f : ℝ → X) :
    bochnerSlobodeckijNorm a b s r f =
      ((∫ t in Set.Ioo a b, ‖f t‖ ^ r) +
        ∫ t in Set.Ioo a b, ∫ τ in Set.Ioo a b,
          ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1)) ^ (1 / r) :=
  rfl

/-- Nonnegativity of the full Bochner-Slobodeckij norm. -/
theorem bochnerSlobodeckijNorm_nonneg (a b s r : ℝ) (f : ℝ → X) :
    0 ≤ bochnerSlobodeckijNorm a b s r f := by
  rw [bochnerSlobodeckijNorm_def]
  refine Real.rpow_nonneg (add_nonneg ?_ ?_) _
  · exact integral_nonneg fun t ↦ Real.rpow_nonneg (norm_nonneg _) _
  · exact integral_nonneg fun t ↦ integral_nonneg fun τ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

@[simp]
theorem bochnerSlobodeckijNorm_zero_fun (a b s r : ℝ) (hr : r ≠ 0) :
    bochnerSlobodeckijNorm a b s r (0 : ℝ → X) = 0 := by
  simp [bochnerSlobodeckijNorm_def, hr]

/-- Negation invariance of the full Bochner-Slobodeckij norm. -/
theorem bochnerSlobodeckijNorm_neg (a b s r : ℝ) (f : ℝ → X) :
    bochnerSlobodeckijNorm a b s r (-f) = bochnerSlobodeckijNorm a b s r f := by
  simp only [bochnerSlobodeckijNorm_def, Pi.neg_apply, norm_neg, neg_sub_neg, norm_sub_rev]

end Definitions

section Properties

variable {X : Type*} [NormedAddCommGroup X]

/-- Positive homogeneity of the Bochner-Slobodeckij Gagliardo seminorm under real scaling. -/
theorem bochnerSlobodeckijSeminorm_smul [NormedSpace ℝ X] (a b s r : ℝ) (hr : r ≠ 0)
    (c : ℝ) (f : ℝ → X) :
    bochnerSlobodeckijSeminorm a b s r (c • f) =
      |c| * bochnerSlobodeckijSeminorm a b s r f := by
  rw [bochnerSlobodeckijSeminorm_def, bochnerSlobodeckijSeminorm_def]
  have heq :
      (fun t ↦ ∫ τ in Set.Ioo a b, ‖(c • f) t - (c • f) τ‖ ^ r / |t - τ| ^ (r * s + 1)) =
        fun t ↦ |c| ^ r * ∫ τ in Set.Ioo a b,
          ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1) := by
    ext t
    rw [← integral_const_mul]
    congr 1 with τ
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [Real.mul_rpow (abs_nonneg c) (norm_nonneg _), mul_div_assoc]
  rw [heq, integral_const_mul]
  have hint :
      0 ≤ ∫ t in Set.Ioo a b, ∫ τ in Set.Ioo a b,
        ‖f t - f τ‖ ^ r / |t - τ| ^ (r * s + 1) :=
    integral_nonneg fun t ↦ integral_nonneg fun τ ↦
      div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) r) hint,
    ← Real.rpow_mul (abs_nonneg c) r (1 / r), mul_one_div_cancel hr, Real.rpow_one]

/-- Constant functions belong to `W^{s,r}(a, b; X)` whenever `r ≠ 0`. -/
theorem memBochnerSlobodeckij_const (a b s r : ℝ) (hr : r ≠ 0) (c : X) :
    MemBochnerSlobodeckij a b s r (fun _ ↦ c) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  refine ⟨memLp_const c, ?_⟩
  have hzero :
      (fun p : ℝ × ℝ ↦ ‖c - c‖ ^ r / |p.1 - p.2| ^ (r * s + 1)) = 0 := by
    ext p
    simp [hr]
  rw [hzero]
  exact integrableOn_zero (μ := volume) (s := Set.Ioo a b ×ˢ Set.Ioo a b)

/-- The zero function belongs to `W^{s,r}(a, b; X)` whenever `r ≠ 0`. -/
theorem memBochnerSlobodeckij_zero (a b s r : ℝ) (hr : r ≠ 0) :
    MemBochnerSlobodeckij a b s r (0 : ℝ → X) :=
  memBochnerSlobodeckij_const a b s r hr 0

/-- Closure of `W^{s,r}(a, b; X)` under negation. -/
theorem MemBochnerSlobodeckij.neg {a b s r : ℝ} {f : ℝ → X}
    (hf : MemBochnerSlobodeckij a b s r f) :
    MemBochnerSlobodeckij a b s r (-f) := by
  refine ⟨hf.1.neg, ?_⟩
  have heq :
      (fun p : ℝ × ℝ ↦ ‖(-f) p.1 - (-f) p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1)) =
        (fun p : ℝ × ℝ ↦ ‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1)) := by
    ext p
    simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  rw [heq]
  exact hf.2

/-- Closure of `W^{s,r}(a, b; X)` under real scalar multiplication. -/
theorem MemBochnerSlobodeckij.const_smul [NormedSpace ℝ X] {a b s r : ℝ} {f : ℝ → X}
    (hf : MemBochnerSlobodeckij a b s r f) (c : ℝ) :
    MemBochnerSlobodeckij a b s r (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have heq :
      (fun p : ℝ × ℝ ↦ ‖(c • f) p.1 - (c • f) p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1)) =
        fun p : ℝ × ℝ ↦
          |c| ^ r * (‖f p.1 - f p.2‖ ^ r / |p.1 - p.2| ^ (r * s + 1)) := by
    ext p
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs]
    rw [Real.mul_rpow (abs_nonneg c) (norm_nonneg _), mul_div_assoc]
  rw [heq]
  exact hf.2.const_mul (|c| ^ r)

/-- Interval monotonicity of `W^{s,r}(a, b; X)` under subinterval inclusion. -/
theorem MemBochnerSlobodeckij.mono_interval {a a' b b' s r : ℝ} {f : ℝ → X}
    (hf : MemBochnerSlobodeckij a' b' s r f) (ha : a' ≤ a) (hb : b ≤ b') :
    MemBochnerSlobodeckij a b s r f := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo a' b' := Set.Ioo_subset_Ioo ha hb
  exact ⟨hf.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    hf.2.mono_set (Set.prod_mono hsub hsub)⟩

/-- Almost-everywhere congruence for `MemBochnerSlobodeckij` on `(a, b)`. -/
theorem MemBochnerSlobodeckij.congr_ae {a b s r : ℝ} {f g : ℝ → X}
    (hf : MemBochnerSlobodeckij a b s r f)
    (hfg : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    MemBochnerSlobodeckij a b s r g := by
  refine ⟨hf.1.ae_eq hfg, hf.2.congr_fun_ae ?_⟩
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo a b ×ˢ Set.Ioo a b) = μ₀.prod μ₀ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hfst : (fun p : ℝ × ℝ ↦ f p.1) =ᵐ[μ₀.prod μ₀] fun p ↦ g p.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae hfg
  have hsnd : (fun p : ℝ × ℝ ↦ f p.2) =ᵐ[μ₀.prod μ₀] fun p ↦ g p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae hfg
  rw [hprod]
  filter_upwards [hfst, hsnd] with p hp1 hp2
  rw [hp1, hp2]

end Properties

section Witnesses

/-- Positive witness: the constant function `1` belongs to `W^{1/4, 2}(0, 1; ℝ)`. -/
theorem memBochnerSlobodeckij_const_real :
    MemBochnerSlobodeckij 0 1 (1 / 4) 2 (fun _ : ℝ ↦ (1 : ℝ)) :=
  memBochnerSlobodeckij_const 0 1 (1 / 4) 2 two_ne_zero 1

/-- Any function failing `L^r` membership on `(a, b)` fails `W^{s,r}(a, b; X)` membership. -/
theorem not_memBochnerSlobodeckij_of_not_memLp {X : Type*} [NormedAddCommGroup X]
    {a b s r : ℝ} {f : ℝ → X}
    (h : ¬ MemLp f (ENNReal.ofReal r) (volume.restrict (Set.Ioo a b))) :
    ¬ MemBochnerSlobodeckij a b s r f :=
  fun hf ↦ h hf.1

/-- Negative witness: `t ↦ t⁻¹` does not belong to `W^{1/4, 2}(0, 1; ℝ)`. -/
theorem not_memBochnerSlobodeckij_rpow_neg_one :
    ¬ MemBochnerSlobodeckij 0 1 (1 / 4) 2 (fun t : ℝ ↦ t ^ (-1 : ℝ)) := by
  refine not_memBochnerSlobodeckij_of_not_memLp fun hmem ↦ ?_
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by norm_num
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo 0 1) volume :=
    memLp_one_iff_integrable.mp (hmem.mono_exponent h1)
  have hiff := intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) (t := 1) zero_lt_one
  exact (lt_irrefl (-1 : ℝ)) (hiff.mp hint)

end Witnesses

end MeasureTheory

end
