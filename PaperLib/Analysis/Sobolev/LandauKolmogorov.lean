/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Sobolev.KatoPonce
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Whole-Line One-Dimensional Landau–Kolmogorov Inequalities

Whole-line $L^\infty(\mathbb{R}; E)$ derivative interpolation inequalities on arbitrary real normed
spaces $E$, together with the bounded $C^k_b(\mathbb{R}; E)$ regularity space:

1. **Whole-line uniform norm (`supNormReal`) and bounded jet space (`MemCkInfty`)**: guarded
   supremum norm `sSup (Set.range fun x ↦ ‖f x‖)` with explicit `BddAbove` guards, `C^k_b(ℝ; E)`
   membership predicate `MemCkInfty`, and closure under addition, negation, and scaling.
2. **Landau's first-step inequality**: for `g ∈ C²(ℝ; E)` with bounded `‖g‖` and `‖g''‖`,
   `g'` is automatically bounded, satisfies `‖g'(x)‖ ≤ 2 M₀ / h + h M₂ / 2` for every `h > 0`,
   the linearized bound `supNormReal (deriv g) ≤ η * supNormReal (iteratedDeriv 2 g) + η⁻¹ *
   supNormReal g`, and the sharp square bound
   `supNormReal (deriv g) ^ 2 ≤ 4 * supNormReal g * supNormReal (iteratedDeriv 2 g)`.
3. **Higher-order Landau–Kolmogorov interpolation and product estimates**: discrete log-convexity
   via `TauCeti.pow_le_prod_mul_endpoint_of_sq_le` yields
   `supNormReal (iteratedDeriv k f) ^ m ≤ 2 ^ (m * k * (m - k)) * supNormReal f ^ (m - k) *
   supNormReal (iteratedDeriv m f) ^ k` for `0 ≤ k ≤ m`, linearized Young interpolation
   `supNormReal (iteratedDeriv k f) ≤ η * supNormReal (iteratedDeriv m f) + C * supNormReal f`
   for `k < m`, and product-of-derivatives interpolation bounds when `∑ i ∈ s, k i ≤ m`.
4. **Nontrivial and sharpness witnesses**: `Real.sin` (`C^m_b(ℝ)` for all `m`) and
   `x ↦ Real.sin (x ^ 2)` (globally bounded `C²` function with unbounded derivative).

## Main declarations

* `MeasureTheory.supNormReal`, `MeasureTheory.supNormReal_def`, `MeasureTheory.supNormReal_nonneg`,
  `MeasureTheory.norm_le_supNormReal`, `MeasureTheory.supNormReal_le`,
  `MeasureTheory.supNormReal_le_iff`, `MeasureTheory.supNormReal_id_eq_zero`.
* `MeasureTheory.MemCkInfty`, `MeasureTheory.memCkInfty_def`, `MeasureTheory.memCkInfty_iff`,
  `MeasureTheory.MemCkInfty.mono`, `MeasureTheory.MemCkInfty.iteratedDeriv`,
  `MeasureTheory.MemCkInfty.norm_iteratedDeriv_le`.
* `MeasureTheory.norm_deriv_le_div_add_mul_of_contDiff_two`,
  `MeasureTheory.bddAbove_range_norm_deriv_of_contDiff_two`,
  `MeasureTheory.supNormReal_deriv_le_mul_add_inv_mul`,
  `MeasureTheory.supNormReal_deriv_sq_le_four_mul`.
* `MeasureTheory.landauKolmogorov_pow_le`, `MeasureTheory.landauKolmogorov_le_rpow`,
  `MeasureTheory.landauKolmogorov_le_add`, `MeasureTheory.norm_prod_iteratedDeriv_le_of_sum_le`.
* `MeasureTheory.memCkInfty_sin`, `MeasureTheory.not_memCkInfty_two_sin_sq`.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Uniform whole-line supremum norm and `C^k_b(ℝ; E)` -/

section SupNormBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Whole-line uniform supremum norm `sup_{x ∈ ℝ} ‖f x‖` for normed-group valued curves
`f : ℝ → E`, guarded via explicit `BddAbove` hypotheses when used in inequalities. -/
def supNormReal (f : ℝ → E) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ ‖f x‖)

/-- Definitional unfolding of `MeasureTheory.supNormReal`. -/
theorem supNormReal_def (f : ℝ → E) :
    supNormReal f = sSup (Set.range fun x : ℝ ↦ ‖f x‖) := (rfl)

/-- The uniform supremum norm `MeasureTheory.supNormReal f` is nonnegative. -/
@[simp]
theorem supNormReal_nonneg (f : ℝ → E) : 0 ≤ supNormReal f :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ norm_nonneg _

/-- Any pointwise bound `∀ x, ‖f x‖ ≤ C` witnesses `BddAbove` for `‖f ·‖`. -/
theorem bddAbove_range_norm_of_forall_le {f : ℝ → E} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    BddAbove (Set.range fun x : ℝ ↦ ‖f x‖) :=
  ⟨C, fun _ ⟨x, hx⟩ ↦ hx ▸ hC x⟩

/-- Pointwise norm bound `‖f x‖ ≤ supNormReal f` under `BddAbove`. -/
theorem norm_le_supNormReal {f : ℝ → E} (hf : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) (x : ℝ) :
    ‖f x‖ ≤ supNormReal f :=
  le_csSup hf ⟨x, rfl⟩

/-- Upper bound `supNormReal f ≤ C` from a uniform pointwise bound `∀ x, ‖f x‖ ≤ C`. -/
theorem supNormReal_le {f : ℝ → E} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    supNormReal f ≤ C :=
  csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hC x

/-- Characterization of `supNormReal f ≤ C` under `BddAbove`. -/
theorem supNormReal_le_iff {f : ℝ → E} (hf : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) {C : ℝ} :
    supNormReal f ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  ⟨fun h x ↦ (norm_le_supNormReal hf x).trans h, supNormReal_le⟩

/-- The uniform supremum norm of the zero function is `0`. -/
@[simp]
theorem supNormReal_zero : supNormReal (0 : ℝ → E) = 0 :=
  le_antisymm (supNormReal_le fun _ ↦ by simp) (supNormReal_nonneg _)

/-- The uniform supremum norm of a constant curve `fun _ ↦ c` is `‖c‖`. -/
@[simp]
theorem supNormReal_const (c : E) : supNormReal (fun _ ↦ c) = ‖c‖ :=
  le_antisymm (supNormReal_le fun _ ↦ le_rfl)
    (norm_le_supNormReal (bddAbove_range_norm_of_forall_le fun _ ↦ le_rfl) 0)

/-- Negation preserves `MeasureTheory.supNormReal`. -/
@[simp]
theorem supNormReal_neg (f : ℝ → E) : supNormReal (-f) = supNormReal f := by
  simp [supNormReal_def]

/-- Triangle inequality for `MeasureTheory.supNormReal` under `BddAbove` guards. -/
theorem supNormReal_add_le {f g : ℝ → E} (hf : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖))
    (hg : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖)) :
    supNormReal (f + g) ≤ supNormReal f + supNormReal g :=
  supNormReal_le fun x ↦
    (norm_add_le (f x) (g x)).trans (add_le_add (norm_le_supNormReal hf x)
      (norm_le_supNormReal hg x))

/-- When `‖f ·‖` is unbounded above, `supNormReal f` defaults to `0`. -/
theorem supNormReal_eq_zero_of_unbounded {f : ℝ → E}
    (hf : ¬ BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) : supNormReal f = 0 :=
  Real.sSup_of_not_bddAbove hf

/-- Sharpness witness for the totalized `sSup` default: `supNormReal id = 0`. -/
theorem supNormReal_id_eq_zero : supNormReal (id : ℝ → ℝ) = 0 := by
  refine supNormReal_eq_zero_of_unbounded ?_
  rintro ⟨C, hC⟩
  have hlt : C < ‖max C 0 + 1‖ := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  exact not_le_of_gt hlt (hC ⟨max C 0 + 1, rfl⟩)

end SupNormBasic

section SupNormSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive homogeneity of `MeasureTheory.supNormReal` under `BddAbove`. -/
theorem supNormReal_smul {f : ℝ → E} (hf : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) (c : ℝ) :
    supNormReal (fun x ↦ c • f x) = |c| * supNormReal f := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcf : BddAbove (Set.range fun x : ℝ ↦ ‖c • f x‖) :=
      bddAbove_range_norm_of_forall_le fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_supNormReal hf x) (abs_nonneg c)
    refine le_antisymm (supNormReal_le fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_supNormReal hf x) (abs_nonneg c)) ?_
    have hcpos : 0 < |c| := abs_pos.mpr hc
    rw [← le_div_iff₀' hcpos]
    refine supNormReal_le fun x ↦ ?_
    rw [le_div_iff₀' hcpos, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_le_supNormReal hcf x

/-- Classical whole-line bounded $k$-th order jet space $C^k_b(\mathbb{R}; E)$: functions
$f \in C^k(\mathbb{R}; E)$ whose derivatives of all orders $0 \le j \le k$ are uniformly bounded on
$\mathbb{R}$. -/
def MemCkInfty (k : ℕ) (f : ℝ → E) : Prop :=
  ContDiff ℝ k f ∧ ∀ j ≤ k, BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv j f x‖)

/-- Definitional unfolding of `MeasureTheory.MemCkInfty`. -/
theorem memCkInfty_def (k : ℕ) (f : ℝ → E) :
    MemCkInfty k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv j f x‖) :=
  Iff.rfl

/-- Existential characterization of `MeasureTheory.MemCkInfty`. -/
theorem memCkInfty_iff {k : ℕ} {f : ℝ → E} :
    MemCkInfty k f ↔
      ContDiff ℝ k f ∧ ∀ j ≤ k, ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv j f x‖ ≤ C := by
  simp only [memCkInfty_def, bddAbove_def, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]

namespace MemCkInfty

/-- Smoothness extraction from `MeasureTheory.MemCkInfty`. -/
theorem contDiff {k : ℕ} {f : ℝ → E} (hf : MemCkInfty k f) : ContDiff ℝ k f := hf.1

/-- `BddAbove` extraction at derivative order `j ≤ k`. -/
theorem bddAbove {k j : ℕ} (hj : j ≤ k) {f : ℝ → E} (hf : MemCkInfty k f) :
    BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv j f x‖) :=
  hf.2 j hj

/-- Order monotonicity for `MeasureTheory.MemCkInfty`. -/
theorem mono {j k : ℕ} (hjk : j ≤ k) {f : ℝ → E} (hf : MemCkInfty k f) : MemCkInfty j f :=
  ⟨hf.1.of_le (by exact_mod_cast hjk), fun i hi ↦ hf.2 i (hi.trans hjk)⟩

/-- Pointwise derivative norm bound `‖iteratedDeriv j f x‖ ≤ supNormReal (iteratedDeriv j f)`
for `j ≤ k`. -/
theorem norm_iteratedDeriv_le {k j : ℕ} (hj : j ≤ k) {f : ℝ → E} (hf : MemCkInfty k f) (x : ℝ) :
    ‖iteratedDeriv j f x‖ ≤ supNormReal (iteratedDeriv j f) :=
  norm_le_supNormReal (hf.bddAbove hj) x

private lemma contDiff_iteratedDeriv_add {j k : ℕ} {f : ℝ → E} (hf : ContDiff ℝ (j + k : ℕ) f) :
    ContDiff ℝ k (_root_.iteratedDeriv j f) := by
  induction j generalizing f with
  | zero => simpa only [iteratedDeriv_zero, zero_add] using hf
  | succ j ih =>
    have hsucc : ContDiff ℝ (((j + k : ℕ) : ℕ∞) + 1) f := by
      have h' : ContDiff ℝ (j + k + 1 : ℕ) f := by
        simpa only [Nat.add_right_comm, Nat.add_assoc] using hf
      exact_mod_cast h'
    have hd1 : ContDiff ℝ (j + k : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp hsucc).2.2
    have heq : _root_.iteratedDeriv (j + 1) f = _root_.iteratedDeriv j (deriv f) := by
      rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
    rw [heq]
    exact ih hd1

private lemma iteratedDeriv_add_nat (i j : ℕ) (f : ℝ → E) :
    _root_.iteratedDeriv (i + j) f = _root_.iteratedDeriv i (_root_.iteratedDeriv j f) := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

/-- Differentiating `f ∈ C^{j+k}_b(ℝ; E)` `j` times yields `iteratedDeriv j f ∈ C^k_b(ℝ; E)`. -/
theorem iteratedDeriv {j k : ℕ} {f : ℝ → E} (hf : MemCkInfty (j + k) f) :
    MemCkInfty k (_root_.iteratedDeriv j f) := by
  refine ⟨contDiff_iteratedDeriv_add hf.1, fun i hi ↦ ?_⟩
  refine (hf.2 (i + j) (by omega)).mono ?_
  rintro y ⟨x, rfl⟩
  exact ⟨x, by rw [iteratedDeriv_add_nat]⟩

/-- Closure of `C^k_b(ℝ; E)` under negation. -/
theorem neg {k : ℕ} {f : ℝ → E} (hf : MemCkInfty k f) : MemCkInfty k (-f) := by
  refine memCkInfty_iff.mpr
    ⟨hf.1.neg, fun j hj ↦ ⟨supNormReal (_root_.iteratedDeriv j f), fun x ↦ ?_⟩⟩
  have hneg : _root_.iteratedDeriv j (-f) x = -_root_.iteratedDeriv j f x := by
    rw [iteratedDeriv_neg]
  rw [hneg, norm_neg]
  exact hf.norm_iteratedDeriv_le hj x

/-- Closure of `C^k_b(ℝ; E)` under addition. -/
theorem add {k : ℕ} {f g : ℝ → E} (hf : MemCkInfty k f) (hg : MemCkInfty k g) :
    MemCkInfty k (f + g) := by
  refine memCkInfty_iff.mpr ⟨hf.1.add hg.1, fun j hj ↦
    ⟨supNormReal (_root_.iteratedDeriv j f) + supNormReal (_root_.iteratedDeriv j g), fun x ↦ ?_⟩⟩
  have hadd : _root_.iteratedDeriv j (f + g) x =
      _root_.iteratedDeriv j f x + _root_.iteratedDeriv j g x := by
    rw [iteratedDeriv_add (hf.1.of_le (by exact_mod_cast hj)).contDiffAt
      (hg.1.of_le (by exact_mod_cast hj)).contDiffAt]
  rw [hadd]
  exact (norm_add_le _ _).trans
    (add_le_add (hf.norm_iteratedDeriv_le hj x) (hg.norm_iteratedDeriv_le hj x))

/-- Closure of `C^k_b(ℝ; E)` under subtraction. -/
theorem sub {k : ℕ} {f g : ℝ → E} (hf : MemCkInfty k f) (hg : MemCkInfty k g) :
    MemCkInfty k (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Closure of `C^k_b(ℝ; E)` under scalar multiplication. -/
theorem smul {k : ℕ} (c : ℝ) {f : ℝ → E} (hf : MemCkInfty k f) :
    MemCkInfty k (fun x ↦ c • f x) := by
  refine memCkInfty_iff.mpr ⟨contDiff_const.smul hf.1, fun j hj ↦
    ⟨|c| * supNormReal (_root_.iteratedDeriv j f), fun x ↦ ?_⟩⟩
  have hsmul : _root_.iteratedDeriv j (fun y ↦ c • f y) x = c • _root_.iteratedDeriv j f x :=
    iteratedDeriv_const_smul (hf.1.of_le (by exact_mod_cast hj)).contDiffAt c
  rw [hsmul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.norm_iteratedDeriv_le hj x) (abs_nonneg c)

end MemCkInfty

/-- Every constant curve belongs to `C^k_b(ℝ; E)`. -/
theorem memCkInfty_const (k : ℕ) (c : E) : MemCkInfty k (fun _ ↦ c) := by
  refine memCkInfty_iff.mpr ⟨contDiff_const, fun j _ ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨‖c‖, fun _ ↦ by simp⟩
  · exact ⟨0, fun x ↦ by simp [iteratedDeriv_const, hj]⟩

/-- The zero curve belongs to `C^k_b(ℝ; E)`. -/
theorem memCkInfty_zero (k : ℕ) : MemCkInfty k (0 : ℝ → E) :=
  memCkInfty_const k 0

end SupNormSpace

/-! ### 2. Landau's first-step inequality (`m = 2, k = 1`) -/

section LandauFirstStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma scalar_taylor_second_remainder {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {M₂ : ℝ} (hM₂ : ∀ y, |iteratedDeriv 2 φ y| ≤ M₂) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |φ (x + h) - φ x - h * deriv φ x| ≤ h ^ 2 / 2 * M₂ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  have hd_cont : Continuous (deriv φ) := by
    simpa only [← iteratedDeriv_one] using hφ.continuous_iteratedDeriv 1 (by norm_num)
  have hdd_cont : Continuous (iteratedDeriv 2 φ) :=
    hφ.continuous_iteratedDeriv 2 le_rfl
  have hstep1 : φ (x + h) - φ x = ∫ s in (0 : ℝ)..h, deriv φ (x + s) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ φ (x + s)) (f' := fun s ↦ deriv φ (x + s))
      (fun s _ ↦ by
        have hs : HasDerivAt (fun t : ℝ ↦ x + t) (1 : ℝ) s := (hasDerivAt_id s).const_add x
        have hd : HasDerivAt φ (deriv φ (x + s)) (x + s) :=
          (hφ1.differentiable one_ne_zero (x + s)).hasDerivAt
        have hcomp := hd.comp s hs
        simpa only [Function.comp_def, mul_one] using hcomp)
      ((hd_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h)
    simpa only [add_zero] using hftc.symm
  have hstep2 (s : ℝ) (hs0 : 0 ≤ s) : |deriv φ (x + s) - deriv φ x| ≤ s * M₂ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u ↦ deriv φ (x + u)) (f' := fun u ↦ iteratedDeriv 2 φ (x + u))
      (fun u _ ↦ by
        have hu : HasDerivAt (fun t : ℝ ↦ x + t) (1 : ℝ) u := (hasDerivAt_id u).const_add x
        have hdiff : DifferentiableAt ℝ (deriv φ) (x + u) := by
          simpa only [← iteratedDeriv_one] using
            (hφ.differentiable_iteratedDeriv 1 (by norm_num)) (x + u)
        have hcomp := hdiff.hasDerivAt.comp u hu
        have heq2 : deriv (deriv φ) (x + u) = iteratedDeriv 2 φ (x + u) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        simpa only [Function.comp_def, mul_one, heq2] using hcomp)
      ((hdd_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 s)
    simp only [add_zero] at hftc
    rw [← hftc, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (C := M₂) fun u _ ↦ by
        rw [Real.norm_eq_abs]; exact hM₂ (x + u)
    rw [sub_zero, abs_of_nonneg hs0, mul_comm] at hnorm
    exact hnorm
  have hdiff_int : φ (x + h) - φ x - h * deriv φ x =
      ∫ s in (0 : ℝ)..h, (deriv φ (x + s) - deriv φ x) := by
    have hi1 : IntervalIntegrable (fun s ↦ deriv φ (x + s)) volume 0 h :=
      (hd_cont.comp (continuous_const.add continuous_id)).intervalIntegrable 0 h
    rw [hstep1, intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hdiff_int, ← Real.norm_eq_abs]
  have hbound : ‖∫ s in (0 : ℝ)..h, (deriv φ (x + s) - deriv φ x)‖ ≤
      ∫ s in (0 : ℝ)..h, s * M₂ :=
    intervalIntegral.norm_integral_le_of_norm_le hh
      (Eventually.of_forall fun s hs ↦ by
        rw [Real.norm_eq_abs]; exact hstep2 s hs.1.le)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 h)
  refine hbound.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_id]
  ring

/-- **Pointwise Landau step inequality** on `ℝ → E`: if `g ∈ C²(ℝ; E)` satisfies
`∀ y, ‖g y‖ ≤ M₀` and `∀ y, ‖iteratedDeriv 2 g y‖ ≤ M₂`, then for every `x : ℝ` and `h > 0`,
`‖deriv g x‖ ≤ 2 * M₀ / h + h * M₂ / 2`. -/
theorem norm_deriv_le_div_add_mul_of_contDiff_two {g : ℝ → E} (hg : ContDiff ℝ 2 g)
    {M₀ M₂ : ℝ} (hM₀ : ∀ y, ‖g y‖ ≤ M₀) (hM₂ : ∀ y, ‖iteratedDeriv 2 g y‖ ≤ M₂)
    (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖deriv g x‖ ≤ 2 * M₀ / h + h * M₂ / 2 := by
  by_cases hdx : deriv g x = 0
  · have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (g 0)).trans (hM₀ 0)
    have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (iteratedDeriv 2 g 0)).trans (hM₂ 0)
    rw [hdx, norm_zero]
    positivity
  obtain ⟨L, hLnorm, hLval⟩ := exists_dual_vector ℝ (deriv g x) (norm_ne_zero_iff.mpr hdx)
  let φ : ℝ → ℝ := fun y ↦ L (g y)
  have hφ : ContDiff ℝ 2 φ := L.contDiff.comp hg
  have hφ_deriv : deriv φ x = ‖deriv g x‖ := by
    have h1 : HasDerivAt g (deriv g x) x :=
      ((hg.of_le one_le_two).differentiable one_ne_zero x).hasDerivAt
    have h2 : HasDerivAt φ (L (deriv g x)) x := L.hasFDerivAt.comp_hasDerivAt x h1
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using h2.deriv.trans hLval
  have hφ_dd : ∀ y, iteratedDeriv 2 φ y = L (iteratedDeriv 2 g y) := fun y ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have hd1 : deriv (fun z ↦ L (g z)) = fun z ↦ L (deriv g z) := by
      ext z
      exact (L.hasFDerivAt.comp_hasDerivAt z
        (((hg.of_le one_le_two).differentiable one_ne_zero z).hasDerivAt)).deriv
    rw [hd1]
    have hg1 : DifferentiableAt ℝ (deriv g) y := by
      simpa only [← iteratedDeriv_one] using (hg.differentiable_iteratedDeriv 1 (by norm_num)) y
    exact (L.hasFDerivAt.comp_hasDerivAt y hg1.hasDerivAt).deriv
  have hM₂_φ : ∀ y, |iteratedDeriv 2 φ y| ≤ M₂ := fun y ↦ by
    rw [hφ_dd y, ← Real.norm_eq_abs]
    calc ‖L (iteratedDeriv 2 g y)‖ ≤ ‖L‖ * ‖iteratedDeriv 2 g y‖ := L.le_opNorm _
      _ = 1 * ‖iteratedDeriv 2 g y‖ := by rw [hLnorm]
      _ ≤ M₂ := by rw [one_mul]; exact hM₂ y
  have htay := scalar_taylor_second_remainder hφ hM₂_φ x hh.le
  rw [hφ_deriv] at htay
  have hφ_xh : |φ (x + h)| ≤ M₀ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (by rw [hLnorm, one_mul]; exact hM₀ (x + h))
  have hφ_x : |φ x| ≤ M₀ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (by rw [hLnorm, one_mul]; exact hM₀ x)
  have hmul : h * ‖deriv g x‖ ≤ 2 * M₀ + h ^ 2 / 2 * M₂ := by
    have h1 : h * ‖deriv g x‖ ≤ |φ (x + h) - φ x| + |φ (x + h) - φ x - h * ‖deriv g x‖| := by
      have heq : h * ‖deriv g x‖ = (φ (x + h) - φ x) - (φ (x + h) - φ x - h * ‖deriv g x‖) := by
        ring
      calc h * ‖deriv g x‖ ≤ |h * ‖deriv g x‖| := le_abs_self _
        _ = |(φ (x + h) - φ x) - (φ (x + h) - φ x - h * ‖deriv g x‖)| := by
              conv_lhs => rw [heq]
        _ ≤ |φ (x + h) - φ x| + |φ (x + h) - φ x - h * ‖deriv g x‖| := abs_sub _ _
    have h2 : |φ (x + h) - φ x| ≤ 2 * M₀ := by
      calc |φ (x + h) - φ x| ≤ |φ (x + h)| + |φ x| := abs_sub _ _
        _ ≤ M₀ + M₀ := add_le_add hφ_xh hφ_x
        _ = 2 * M₀ := by ring
    linarith
  have hdiv : h * ‖deriv g x‖ ≤ h * (2 * M₀ / h + h * M₂ / 2) := by
    have hne : h ≠ 0 := hh.ne'
    calc h * ‖deriv g x‖ ≤ 2 * M₀ + h ^ 2 / 2 * M₂ := hmul
      _ = h * (2 * M₀ / h + h * M₂ / 2) := by field_simp
  exact le_of_mul_le_mul_left hdiv hh

/-- **Automatic derivative boundedness**: if `g ∈ C²(ℝ; E)` has bounded values and bounded second
derivative, then `deriv g` is automatically uniformly bounded on `ℝ` (hence `MemCkInfty 2 g`). -/
theorem bddAbove_range_norm_deriv_of_contDiff_two {g : ℝ → E} (hg : ContDiff ℝ 2 g)
    (hg₀ : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖))
    (hg₂ : BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv 2 g x‖)) :
    BddAbove (Set.range fun x : ℝ ↦ ‖deriv g x‖) :=
  bddAbove_range_norm_of_forall_le fun x ↦ by
    simpa only [div_one, one_mul] using norm_deriv_le_div_add_mul_of_contDiff_two hg
      (norm_le_supNormReal hg₀) (norm_le_supNormReal hg₂) x zero_lt_one

/-- **Linearized Landau inequality**: for `g ∈ C²(ℝ; E)` with bounded `‖g‖` and `‖g''‖` and any
`η > 0`, `supNormReal (deriv g) ≤ η * supNormReal (iteratedDeriv 2 g) + η⁻¹ * supNormReal g`. -/
theorem supNormReal_deriv_le_mul_add_inv_mul {g : ℝ → E} (hg : ContDiff ℝ 2 g)
    (hg₀ : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖))
    (hg₂ : BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv 2 g x‖))
    {η : ℝ} (hη : 0 < η) :
    supNormReal (deriv g) ≤
      η * supNormReal (iteratedDeriv 2 g) + η⁻¹ * supNormReal g := by
  refine supNormReal_le fun x ↦ ?_
  have hstep := norm_deriv_le_div_add_mul_of_contDiff_two hg
    (norm_le_supNormReal hg₀) (norm_le_supNormReal hg₂) x (h := 2 * η) (by positivity)
  refine hstep.trans_eq ?_
  field_simp [hη.ne']
  ring

/-- **Landau's sharp first-order inequality** on `ℝ → E`:
`supNormReal (deriv g) ^ 2 ≤ 4 * supNormReal g * supNormReal (iteratedDeriv 2 g)`. -/
theorem supNormReal_deriv_sq_le_four_mul {g : ℝ → E} (hg : ContDiff ℝ 2 g)
    (hg₀ : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖))
    (hg₂ : BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv 2 g x‖)) :
    supNormReal (deriv g) ^ 2 ≤ 4 * supNormReal g * supNormReal (iteratedDeriv 2 g) := by
  set M₀ := supNormReal g
  set M₁ := supNormReal (deriv g)
  set M₂ := supNormReal (iteratedDeriv 2 g)
  have hM₀ : 0 ≤ M₀ := supNormReal_nonneg g
  have hM₁ : 0 ≤ M₁ := supNormReal_nonneg (deriv g)
  have hM₂ : 0 ≤ M₂ := supNormReal_nonneg (iteratedDeriv 2 g)
  have hη : ∀ η : ℝ, 0 < η → M₁ ≤ η * M₂ + η⁻¹ * M₀ := fun η hpos ↦
    supNormReal_deriv_le_mul_add_inv_mul hg hg₀ hg₂ hpos
  rcases hM₂.eq_or_lt with h2_zero | h2_pos
  · have hM₁_zero : M₁ = 0 := by
      refine le_antisymm ?_ hM₁
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have h := hη (max (2 * M₀ / ε) 1) (by positivity)
      rw [← h2_zero, mul_zero, zero_add] at h
      have hinv : (max (2 * M₀ / ε) 1)⁻¹ * M₀ ≤ ε / 2 := by
        have hle : 2 * M₀ / ε ≤ max (2 * M₀ / ε) 1 := le_max_left _ _
        have hpos : 0 < max (2 * M₀ / ε) 1 := by positivity
        rw [inv_mul_le_iff₀ hpos]
        calc M₀ = (2 * M₀ / ε) * (ε / 2) := by field_simp
          _ ≤ max (2 * M₀ / ε) 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = max (2 * M₀ / ε) 1 * (ε / 2) := rfl
      linarith
    rw [hM₁_zero, ← h2_zero]; simp
  · rcases hM₀.eq_or_lt with h0_zero | h0_pos
    · have hM₁_zero : M₁ = 0 := by
        refine le_antisymm ?_ hM₁
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have h := hη (ε / M₂) (div_pos hε h2_pos)
        rw [← h0_zero, mul_zero, add_zero, div_mul_cancel₀ _ h2_pos.ne'] at h
        linarith
      rw [hM₁_zero, ← h0_zero]; simp
    · have hopt := hη (Real.sqrt (M₀ / M₂)) (Real.sqrt_pos.mpr (div_pos h0_pos h2_pos))
      have hsq : Real.sqrt (M₀ / M₂) * M₂ + (Real.sqrt (M₀ / M₂))⁻¹ * M₀ =
          2 * Real.sqrt (M₀ * M₂) := by
        have hs1 : Real.sqrt (M₀ / M₂) * M₂ = Real.sqrt (M₀ * M₂) := by
          have hne2 : Real.sqrt M₂ ≠ 0 := (Real.sqrt_pos.mpr h2_pos).ne'
          calc Real.sqrt (M₀ / M₂) * M₂
              = Real.sqrt M₀ / Real.sqrt M₂ * (Real.sqrt M₂ ^ 2) := by
                  rw [Real.sqrt_div h0_pos.le, Real.sq_sqrt h2_pos.le]
            _ = Real.sqrt M₀ * Real.sqrt M₂ := by field_simp
            _ = Real.sqrt (M₀ * M₂) := (Real.sqrt_mul h0_pos.le _).symm
        have hs2 : (Real.sqrt (M₀ / M₂))⁻¹ * M₀ = Real.sqrt (M₀ * M₂) := by
          have hne0 : Real.sqrt M₀ ≠ 0 := (Real.sqrt_pos.mpr h0_pos).ne'
          calc (Real.sqrt (M₀ / M₂))⁻¹ * M₀
              = Real.sqrt M₂ / Real.sqrt M₀ * (Real.sqrt M₀ ^ 2) := by
                  rw [Real.sqrt_div h0_pos.le, inv_div, Real.sq_sqrt h0_pos.le]
            _ = Real.sqrt M₀ * Real.sqrt M₂ := by field_simp
            _ = Real.sqrt (M₀ * M₂) := (Real.sqrt_mul h0_pos.le _).symm
        rw [hs1, hs2]; ring
      rw [hsq] at hopt
      calc M₁ ^ 2 ≤ (2 * Real.sqrt (M₀ * M₂)) ^ 2 :=
            pow_le_pow_left₀ hM₁ hopt 2
        _ = 4 * (Real.sqrt (M₀ * M₂)) ^ 2 := by ring
        _ = 4 * (M₀ * M₂) := by rw [Real.sq_sqrt (mul_nonneg h0_pos.le h2_pos.le)]
        _ = 4 * M₀ * M₂ := by ring

end LandauFirstStep

/-! ### 3. Higher-order Landau–Kolmogorov interpolation and product bounds -/

section HigherOrderInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_min_mul_sub_eq (m k : ℕ) (hk_lo : 1 ≤ k) (hk_hi : k < m) :
    2 * ∑ j ∈ Finset.Ico 1 m, min (k * (m - j)) (j * (m - k)) = m * k * (m - k) := by
  have hsplit : Finset.Ico 1 m = Finset.Ico 1 k ∪ Finset.Ico k m :=
    (Finset.Ico_union_Ico_eq_Ico hk_lo hk_hi.le).symm
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico k m) :=
    Finset.Ico_disjoint_Ico_consecutive 1 k m
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hleft : ∑ j ∈ Finset.Ico 1 k, min (k * (m - j)) (j * (m - k)) =
      ∑ j ∈ Finset.Ico 1 k, j * (m - k) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact min_eq_right (by zify [(hj.2.trans hk_hi).le, hk_hi.le]; nlinarith)
  have hright : ∑ j ∈ Finset.Ico k m, min (k * (m - j)) (j * (m - k)) =
      ∑ j ∈ Finset.Ico k m, k * (m - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    exact min_eq_left (by zify [hj.1, hj.2.le, hk_hi.le]; nlinarith)
  rw [hleft, hright, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum1 : 2 * ∑ j ∈ Finset.Ico 1 k, j = k * (k - 1) := by
    have hs : ∑ j ∈ Finset.range k, j = k * (k - 1) / 2 := Finset.sum_range_id k
    have h0 : ∑ j ∈ Finset.Ico 1 k, j = ∑ j ∈ Finset.range k, j := by
      conv_rhs => rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk_lo, zero_add]
    have hdvd : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by rw [Nat.add_sub_cancel]; ring⟩
    rw [h0, hs, Nat.mul_div_cancel' hdvd]
  have hsum2 : 2 * ∑ j ∈ Finset.Ico k m, (m - j) = (m - k) * (m - k + 1) := by
    have hbij : ∑ j ∈ Finset.Ico k m, (m - j) = ∑ i ∈ Finset.Ico 1 (m - k + 1), i := by
      refine Finset.sum_bij (fun j _ ↦ m - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Ico] at hj ⊢; omega
      · rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · rw [Finset.mem_Ico] at hi; exact ⟨m - i, Finset.mem_Ico.mpr (by omega), by omega⟩
    have hs : ∑ i ∈ Finset.range (m - k + 1), i = (m - k + 1) * (m - k) / 2 :=
      Finset.sum_range_id (m - k + 1)
    have h0 : ∑ i ∈ Finset.Ico 1 (m - k + 1), i = ∑ i ∈ Finset.range (m - k + 1), i := by
      conv_rhs =>
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (m - k)), zero_add]
    have hdvd : 2 ∣ (m - k + 1) * (m - k) := by
      rcases Nat.even_or_odd (m - k) with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ht]; exact ⟨(2 * t + 1) * t, by ring⟩
      · rw [ht]; exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    rw [hbij, h0, hs, Nat.mul_div_cancel' hdvd, mul_comm]
  calc 2 * ((∑ j ∈ Finset.Ico 1 k, j) * (m - k)) + 2 * (k * ∑ j ∈ Finset.Ico k m, (m - j))
      = (2 * ∑ j ∈ Finset.Ico 1 k, j) * (m - k) + k * (2 * ∑ j ∈ Finset.Ico k m, (m - j)) := by
          ring
    _ = k * (k - 1) * (m - k) + k * ((m - k) * (m - k + 1)) := by rw [hsum1, hsum2]
    _ = k * (m - k) * ((k - 1) + (m - k + 1)) := by ring
    _ = m * k * (m - k) := by rw [show k - 1 + (m - k + 1) = m by omega]; ring

/-- **Higher-order whole-line Landau–Kolmogorov inequality**: for every `f ∈ C^m_b(ℝ; E)` and
`k ≤ m`,
`supNormReal (iteratedDeriv k f) ^ m ≤ 2 ^ (m * k * (m - k)) * supNormReal f ^ (m - k) *
supNormReal (iteratedDeriv m f) ^ k`. -/
theorem landauKolmogorov_pow_le {m k : ℕ} (hk : k ≤ m) {f : ℝ → E} (hf : MemCkInfty m f) :
    supNormReal (iteratedDeriv k f) ^ m ≤
      (2 : ℝ) ^ (m * k * (m - k)) *
        supNormReal f ^ (m - k) * supNormReal (iteratedDeriv m f) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [iteratedDeriv_zero]
  rcases hk.eq_or_lt with rfl | hk_lt
  · simp
  have hk_lo : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let a : ℕ → ℝ := fun j ↦ supNormReal (iteratedDeriv j f)
  have ha : ∀ j ≤ m, 0 ≤ a j := fun j _ ↦ supNormReal_nonneg _
  have hrec : ∀ j, 1 ≤ j → j < m → a j ^ 2 ≤ 4 * a (j - 1) * a (j + 1) := by
    intro j hj1 hjm
    have hj_cd : ContDiff ℝ 2 (iteratedDeriv (j - 1) f) := by
      have hsub : j - 1 + 2 ≤ m := by omega
      exact (hf.mono hsub).iteratedDeriv.contDiff
    have hdj : deriv (iteratedDeriv (j - 1) f) = iteratedDeriv j f := by
      ext x; rw [← iteratedDeriv_succ, show j - 1 + 1 = j by omega]
    have hddj : iteratedDeriv 2 (iteratedDeriv (j - 1) f) = iteratedDeriv (j + 1) f := by
      ext x
      rw [← MemCkInfty.iteratedDeriv_add_nat 2 (j - 1) f, show 2 + (j - 1) = j + 1 by omega]
    have h4 := supNormReal_deriv_sq_le_four_mul hj_cd
      (hf.bddAbove (by omega))
      (by rw [hddj]; exact hf.bddAbove (by omega))
    simpa only [a, hdj, hddj] using h4
  have hpow := TauCeti.pow_le_prod_mul_endpoint_of_sq_le (c := fun _ ↦ (4 : ℝ)) hk_lo hk_lt ha
    (fun _ _ _ ↦ by norm_num) hrec
  have hprod : (∏ j ∈ Finset.Ico 1 m, (4 : ℝ) ^ min (k * (m - j)) (j * (m - k))) =
      (2 : ℝ) ^ (m * k * (m - k)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_min_mul_sub_eq m k hk_lo hk_lt]
  rw [hprod] at hpow
  simpa only [a, iteratedDeriv_zero] using hpow

/-- **Root form of Landau–Kolmogorov interpolation** (`k ≤ m`, `0 < m`):
`supNormReal (iteratedDeriv k f) ≤ 2 ^ (k * (m - k)) * supNormReal f ^ (1 - k / m) *
supNormReal (iteratedDeriv m f) ^ (k / m)`. -/
theorem landauKolmogorov_le_rpow {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) {f : ℝ → E}
    (hf : MemCkInfty m f) :
    supNormReal (iteratedDeriv k f) ≤
      (2 : ℝ) ^ (k * (m - k)) *
        supNormReal f ^ (1 - (k : ℝ) / m) *
        supNormReal (iteratedDeriv m f) ^ ((k : ℝ) / m) := by
  have hpow := landauKolmogorov_pow_le hk hf
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hr := Real.rpow_le_rpow (pow_nonneg (supNormReal_nonneg _) m) hpow (inv_nonneg.mpr hm_pos.le)
  have hlhs : (supNormReal (iteratedDeriv k f) ^ m) ^ ((m : ℝ)⁻¹) =
      supNormReal (iteratedDeriv k f) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (supNormReal_nonneg _), mul_inv_cancel₀ hm_ne,
      Real.rpow_one]
  rw [hlhs] at hr
  refine hr.trans_eq ?_
  have hnn1 : 0 ≤ (2 : ℝ) ^ (m * k * (m - k)) := by positivity
  have hnn2 : 0 ≤ supNormReal f ^ (m - k) := pow_nonneg (supNormReal_nonneg _) _
  have hnn3 : 0 ≤ supNormReal (iteratedDeriv m f) ^ k := pow_nonneg (supNormReal_nonneg _) _
  rw [Real.mul_rpow (mul_nonneg hnn1 hnn2) hnn3, Real.mul_rpow hnn1 hnn2]
  have e1 : ((2 : ℝ) ^ (m * k * (m - k))) ^ ((m : ℝ)⁻¹) = (2 : ℝ) ^ (k * (m - k)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_mul,
      mul_assoc (m : ℝ), mul_comm (m : ℝ), mul_inv_cancel_right₀ hm_ne, ← Nat.cast_mul,
      Real.rpow_natCast]
  have e2 : (supNormReal f ^ (m - k)) ^ ((m : ℝ)⁻¹) =
      supNormReal f ^ (1 - (k : ℝ) / m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (supNormReal_nonneg _), Nat.cast_sub hk]
    congr 1; field_simp
  have e3 : (supNormReal (iteratedDeriv m f) ^ k) ^ ((m : ℝ)⁻¹) =
      supNormReal (iteratedDeriv m f) ^ ((k : ℝ) / m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (supNormReal_nonneg _), div_eq_mul_inv]
  rw [e1, e2, e3]

/-- **Linearized higher-order Landau–Kolmogorov inequality**: for `k < m` and any `η > 0`,
there exists a constant `C ≥ 0` (independent of `f`) such that every `f ∈ C^m_b(ℝ; E)` satisfies
`supNormReal (iteratedDeriv k f) ≤ η * supNormReal (iteratedDeriv m f) + C * supNormReal f`. -/
theorem landauKolmogorov_le_add (m k : ℕ) (hk : k < m) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → E, MemCkInfty m f →
      supNormReal (iteratedDeriv k f) ≤
        η * supNormReal (iteratedDeriv m f) + C * supNormReal f := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  rcases eq_or_ne k 0 with rfl | hk0
  · refine ⟨1, zero_le_one, fun f _ ↦ ?_⟩
    rw [iteratedDeriv_zero, one_mul]
    linarith [mul_nonneg hη.le (supNormReal_nonneg (iteratedDeriv m f))]
  set B : ℝ := (2 : ℝ) ^ (k * (m - k))
  have hB : 0 < B := by positivity
  set p : ℝ := (m : ℝ) / k
  set q : ℝ := (m : ℝ) / (m - k : ℕ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := div_pos (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt hk)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast hk), ?_⟩
    simp only [p, q, inv_div, Nat.cast_sub hk.le]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  set C : ℝ := ((B * η ^ (-((k : ℝ) / m))) ^ q) / q
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hrpow := landauKolmogorov_le_rpow hm hk.le hf
  let a := supNormReal f
  let b := supNormReal (iteratedDeriv m f)
  have ha : 0 ≤ a := supNormReal_nonneg f
  have hb : 0 ≤ b := supNormReal_nonneg (iteratedDeriv m f)
  set s : ℝ := (k : ℝ) / m
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk)
  set t : ℝ := 1 - s
  have ht0 : 0 < t := sub_pos.mpr hs1
  have hy := Real.young_inequality_of_nonneg (mul_nonneg (Real.rpow_nonneg hb s)
    (Real.rpow_nonneg hη.le s)) (mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hη.le (-s)))
    (Real.rpow_nonneg ha t)) hpq
  have hmul_eq : (b ^ s * η ^ s) * (B * η ^ (-s) * a ^ t) = B * a ^ t * b ^ s := by
    have hηs : η ^ (-s) * η ^ s = 1 := by
      rw [← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero]
    calc (b ^ s * η ^ s) * (B * η ^ (-s) * a ^ t)
        = B * (η ^ (-s) * η ^ s) * a ^ t * b ^ s := by ring
      _ = B * a ^ t * b ^ s := by rw [hηs, mul_one]
  have hp_eq : (b ^ s * η ^ s) ^ p / p = (k : ℝ) / m * η * b := by
    have hsp : s * p = 1 := by
      dsimp [s, p]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp
    rw [← Real.mul_rpow hb hη.le, ← Real.rpow_mul (mul_nonneg hb hη.le), hsp, Real.rpow_one]
    dsimp [p]
    rw [div_div_eq_mul_div]
    ring
  have hq_eq : (B * η ^ (-s) * a ^ t) ^ q / q = C * a := by
    have htq : t * q = 1 := by
      dsimp [t, s, q]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      have hmk_ne : (m : ℝ) - (k : ℝ) ≠ 0 := by
        have : (k : ℝ) < m := by exact_mod_cast hk
        linarith
      rw [Nat.cast_sub hk.le]
      field_simp
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ha t),
      ← Real.rpow_mul ha, htq, Real.rpow_one]
    dsimp [C, s]
    ring
  have hkm1 : (k : ℝ) / m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)
  have hle_y : B * a ^ t * b ^ s ≤ η * b + C * a := by
    calc B * a ^ t * b ^ s = (b ^ s * η ^ s) * (B * η ^ (-s) * a ^ t) := hmul_eq.symm
      _ ≤ (b ^ s * η ^ s) ^ p / p + (B * η ^ (-s) * a ^ t) ^ q / q := hy
      _ = (k : ℝ) / m * η * b + C * a := by rw [hp_eq, hq_eq]
      _ ≤ 1 * η * b + C * a := by
            have : (k : ℝ) / m * η * b ≤ 1 * η * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkm1 hη.le) hb
            linarith
      _ = η * b + C * a := by ring
  exact hrpow.trans hle_y

/-- **Product-of-derivatives interpolation bound**: given orders `k : ι → ℕ` on a finset `s` of
cardinality `2 ≤ s.card` satisfying `∀ i ∈ s, k i ≤ m` and `∑ i ∈ s, k i ≤ m`, every
`f ∈ C^m_b(ℝ; E)` satisfies
`∏ i ∈ s, supNormReal (iteratedDeriv (k i) f) ≤ C * supNormReal f ^ (s.card - 1) *
(supNormReal f + supNormReal (iteratedDeriv m f))`. -/
theorem norm_prod_iteratedDeriv_le_of_sum_le {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    (m : ℕ) (hm : 0 < m) (k : ι → ℕ) (hk : ∀ i ∈ s, k i ≤ m)
    (hsum : ∑ i ∈ s, k i ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → E, MemCkInfty m f →
      ∏ i ∈ s, supNormReal (iteratedDeriv (k i) f) ≤
        C * supNormReal f ^ (s.card - 1) *
          (supNormReal f + supNormReal (iteratedDeriv m f)) := by
  let C : ℝ := ∏ i ∈ s, (2 : ℝ) ^ (k i * (m - k i))
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ by positivity
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  let a := supNormReal f
  let b := supNormReal (iteratedDeriv m f)
  have ha : 0 ≤ a := supNormReal_nonneg f
  have hb : 0 ≤ b := supNormReal_nonneg (iteratedDeriv m f)
  have hprod_le : ∏ i ∈ s, supNormReal (iteratedDeriv (k i) f) ≤
      C * (∏ i ∈ s, a ^ (1 - (k i : ℝ) / m)) * (∏ i ∈ s, b ^ ((k i : ℝ) / m)) := by
    calc ∏ i ∈ s, supNormReal (iteratedDeriv (k i) f)
        ≤ ∏ i ∈ s, ((2 : ℝ) ^ (k i * (m - k i)) * a ^ (1 - (k i : ℝ) / m) *
            b ^ ((k i : ℝ) / m)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ supNormReal_nonneg _) fun i hi ↦
            landauKolmogorov_le_rpow hm (hk i hi) hf
      _ = C * (∏ i ∈ s, a ^ (1 - (k i : ℝ) / m)) * (∏ i ∈ s, b ^ ((k i : ℝ) / m)) := by
          simp only [C, Finset.prod_mul_distrib]
  set θ : ℝ := ∑ i ∈ s, (k i : ℝ) / m
  have hθ0 : 0 ≤ θ := Finset.sum_nonneg fun i _ ↦ by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [← Finset.sum_div, div_le_one (by positivity)]
    exact_mod_cast hsum
  have ha_prod : ∏ i ∈ s, a ^ (1 - (k i : ℝ) / m) =
      a ^ ((s.card : ℝ) - θ) := by
    rw [← Real.rpow_sum_of_nonneg ha fun i hi ↦ sub_nonneg.mpr <|
      (div_le_one (by positivity)).mpr (by exact_mod_cast hk i hi)]
    congr 1
    simp only [θ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hb_prod : ∏ i ∈ s, b ^ ((k i : ℝ) / m) = b ^ θ := by
    rw [← Real.rpow_sum_of_nonneg hb fun i _ ↦ by positivity]
  rw [ha_prod, hb_prod] at hprod_le
  have hsplit : a ^ ((s.card : ℝ) - θ) = a ^ (s.card - 1) * a ^ (1 - θ) := by
    rcases ha.eq_or_lt with h0 | hpos
    · have hc1 : (s.card : ℝ) - θ ≠ 0 := by
        have : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
        linarith
      have hc2 : s.card - 1 ≠ 0 := by omega
      rw [← h0, Real.zero_rpow hc1, zero_pow hc2, zero_mul]
    · rw [← Real.rpow_natCast a (s.card - 1), ← Real.rpow_add hpos, Nat.cast_sub (by omega)]
      congr 1; simp only [Nat.cast_one]; ring
  have hgeom : a ^ (1 - θ) * b ^ θ ≤ a + b := by
    have hr := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ1) hθ0 ha hb
      (by ring : (1 - θ) + θ = 1)
    exact hr.trans (add_le_add (mul_le_of_le_one_left ha (by linarith))
      (mul_le_of_le_one_left hb hθ1))
  calc ∏ i ∈ s, supNormReal (iteratedDeriv (k i) f)
      ≤ C * (a ^ (s.card - 1) * a ^ (1 - θ)) * b ^ θ := by rwa [← hsplit]
    _ = C * a ^ (s.card - 1) * (a ^ (1 - θ) * b ^ θ) := by ring
    _ ≤ C * a ^ (s.card - 1) * (a + b) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC (pow_nonneg ha _))

end HigherOrderInterpolation

/-! ### 4. Nontrivial and sharpness witnesses -/

section Witnesses

/-- Positive nontrivial witness: `Real.sin` belongs to `MemCkInfty k Real.sin` for every `k : ℕ`,
with `supNormReal Real.sin = 1` and `supNormReal (deriv Real.sin) = 1`. -/
theorem memCkInfty_sin (k : ℕ) : MemCkInfty k Real.sin := by
  refine memCkInfty_iff.mpr ⟨Real.contDiff_sin.of_le le_top, fun j _ ↦
    ⟨1, fun x ↦ ?_⟩⟩
  rw [Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_sin_le_one j x

/-- Sharpness witness: `x ↦ Real.sin (x ^ 2)` is smooth (`ContDiff ℝ 2`) and globally bounded
by `1`, yet fails `MemCkInfty 2` because its first derivative `2 * x * cos (x ^ 2)` is unbounded. -/
theorem not_memCkInfty_two_sin_sq :
    ContDiff ℝ 2 (fun x : ℝ ↦ Real.sin (x ^ 2)) ∧
      (∀ x : ℝ, ‖Real.sin (x ^ 2)‖ ≤ 1) ∧
      ¬ MemCkInfty 2 (fun x : ℝ ↦ Real.sin (x ^ 2)) := by
  refine ⟨(Real.contDiff_sin.comp (contDiff_id.pow 2)).of_le le_top,
    fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _, fun hmem ↦ ?_⟩
  obtain ⟨C, hC⟩ := memCkInfty_iff.mp hmem |>.2 1 (by decide)
  have hderiv (x : ℝ) :
      iteratedDeriv 1 (fun y : ℝ ↦ Real.sin (y ^ 2)) x = Real.cos (x ^ 2) * (2 * x) := by
    rw [iteratedDeriv_one]
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((Real.hasDerivAt_sin (x ^ 2)).comp x hp).deriv
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt ((max C 0 + 1) ^ 2)
  let t : ℝ := Real.sqrt (2 * Real.pi * k)
  have ht2 : t ^ 2 = 2 * Real.pi * k := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (t ^ 2) = 1 := by
    rw [ht2, show (2 : ℝ) * Real.pi * k = k * (2 * Real.pi) by ring, Real.cos_nat_mul_two_pi]
  have hle := hC t
  rw [hderiv, hcos, one_mul, Real.norm_of_nonneg (by positivity)] at hle
  have hlt_sq : (max C 0 + 1) ^ 2 < (2 * t) ^ 2 := by
    rw [show (2 * t) ^ 2 = 8 * Real.pi * k by linear_combination 4 * ht2]
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) k]
  have hlt : max C 0 + 1 < 2 * t := by
    by_contra hle_not; push Not at hle_not
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2 * t) hle_not 2]
  linarith [le_max_left C 0]

end Witnesses

end MeasureTheory
