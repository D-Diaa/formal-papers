/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.SmoothPeriodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Exponentially Decaying Schwartz Space $\mathcal{S}_E(\mathbb{R})$, Periodization, and Laplace Map

Constructs the canonical Fréchet space $\mathcal{S}_E(\mathbb{R})$ of smooth complex-valued
functions on $\mathbb{R}$ (identified with $\mathcal{S}_E(\mathbb{R}_{>0})$ via $t = e^u$,
$dt/t = du$) all of whose derivatives decay faster than every exponential $e^{-k|u|}$, together
with:

1. **Carrier and locally convex topology (`ExpSchwartzReal`)**:
   smooth functions $f : \mathbb{R} \to \mathbb{C}$ such that for every $k, n \in \mathbb{N}$,
   $p_{k, n}(f) = \sup_{u \in \mathbb{R}} e^{k |u|} \|f^{(n)}(u)\| < \infty$, equipped with the
   countable monotone family of seminorms `ExpSchwartzReal.seminorm m`
   (`ExpSchwartzReal.withSeminorms`, `ExpSchwartzReal.instT2Space`).
2. **Periodization operator $\Phi_L$ on $\mathcal{S}_E(\mathbb{R})$**:
   for any period $L > 0$, $(\Phi_L f)(u) = \sum_{n \in \mathbb{Z}} f(u + n L)$, with absolute
   termwise differentiation and continuity (`ExpSchwartzReal.periodizeCLM`).
3. **Bilateral Laplace / logarithmic Mellin transform and Fourier-coefficient identity**:
   $\mathcal{L}(f)(s) = \int_{\mathbb{R}} f(u) e^{-s u}\,du$ satisfies
   $a_m(\Phi_L f) = L^{-1} \mathcal{L}(f)(2\pi i m / L)$
   (`ExpSchwartzReal.fourierCoeff_periodize`).
4. **Translation and difference operators**:
   `ExpSchwartzReal.translateCLM`, `ExpSchwartzReal.diffOpCLM`, the multiplier identity
   $\mathcal{L}(f - T_L f)(s) = (1 - e^{s L}) \mathcal{L}(f)(s)$
   (`ExpSchwartzReal.laplaceTransform_diffOpCLM`), and annihilation under periodization
   (`ExpSchwartzReal.periodizeCLM_comp_diffOpCLM`).

## Main declarations

- `PeriodicSchauder.Monogenic.ExpSchwartzReal`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.expSeminorm`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.seminorm`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.withSeminorms`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.ofCompactSupport`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.summable_exp_neg_shift`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.tsum_exp_neg_shift_le`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeFun`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.laplaceTransform`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.integrable_mul_exp_neg`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.fourierCoeff_periodize`
- `PeriodicSchauder.Monogenic.ExpSchwartzReal.translateCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.diffOpCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.laplaceTransform_diffOpCLM`,
  `PeriodicSchauder.Monogenic.ExpSchwartzReal.periodizeCLM_comp_diffOpCLM`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal Pointwise

namespace PeriodicSchauder.Monogenic

/-! ### 0. Elementary calculus and series helpers -/

/-- Splitting a summable series over `ℤ` into `ℕ` (`n ≥ 0`) and negative integers (`-(n + 1)`). -/
theorem tsum_int_eq_nat_add_neg_succ {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' n : ℕ, f n) + ∑' n : ℕ, f (-(n + 1 : ℕ)) := by
  have hsum := Equiv.intEquivNatSumNat.symm.tsum_eq f
  have h1 : Summable (fun n : ℕ ↦ f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have h2 : Summable (fun n : ℕ ↦ f (-(n + 1 : ℕ))) := by
    have hneg := (summable_int_iff_summable_nat_and_neg.mp hf).2
    exact ((summable_nat_add_iff 1).mpr hneg).congr fun n ↦ by simp
  rw [← hsum, Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ ↦ f (Equiv.intEquivNatSumNat.symm x))]
  · congr 1
  · exact h1
  · exact h2.congr fun n ↦ by
      change f (-(n + 1 : ℕ)) = f (Int.negSucc n)
      simp [Int.negSucc_eq]

/-- Iterated derivative of a right-translated function `y ↦ f (y + a)`. -/
theorem iteratedDeriv_comp_add_right (n : ℕ) (f : ℝ → ℂ) (a x : ℝ) :
    iteratedDeriv n (fun y ↦ f (y + a)) x = iteratedDeriv n f (x + a) := by
  induction n generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y ↦ f (y + a)) = fun y ↦ iteratedDeriv n f (y + a) :=
      funext ih
    rw [heq]
    exact deriv_comp_add_const (iteratedDeriv n f) a x

/-- Integrability of `u ↦ exp (-|u|)` on `ℝ`. -/
theorem integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Ioi (0 : ℝ)) := by
    refine (exp_neg_integrableOn_Ioi 0 zero_lt_one).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hu, neg_mul, one_mul]
  have hneg : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Iic (0 : ℝ)) := by
    have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ici (0 : ℝ)) := by
      have h1 := exp_neg_integrableOn_Ioi 0 zero_lt_one
      have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi (0 : ℝ)) :=
        h1.congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
      exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h2
    have hneg_pre : IntegrableOn (fun u : ℝ ↦ Real.exp (-(-u))) (Set.Iic (0 : ℝ)) := by
      have hsub := hcomp.comp_neg
      have hset : -Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
        ext u; simp
      simpa [hset] using hsub
    refine hneg_pre.congr_fun (fun u hu ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hu]
  have hunion : IntegrableOn (fun u : ℝ ↦ Real.exp (-|u|)) (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) :=
    hneg.union hpos
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

/-! ### 1. Exponentially decaying Schwartz space $\mathcal{S}_E(\mathbb{R})$ -/

/-- The Fréchet space $\mathcal{S}_E(\mathbb{R})$ of smooth complex-valued functions on $\mathbb{R}$
whose derivatives of every order decay faster than $e^{-k|u|}$ for every $k \in \mathbb{N}$. Under
the logarithmic isomorphism $u = \log t$, this is canonically $\mathcal{S}_E(\mathbb{R}_{>0})$. -/
@[ext]
structure ExpSchwartzReal where
  /-- The underlying function $\mathbb{R} \to \mathbb{C}$. -/
  toFun : ℝ → ℂ
  /-- Smoothness of `toFun`. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- Super-exponential decay of every derivative. -/
  decay' : ∀ (k n : ℕ), ∃ C : ℝ, ∀ x : ℝ,
    Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n toFun x‖ ≤ C

namespace ExpSchwartzReal

instance : FunLike ExpSchwartzReal ℝ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : ℝ → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hd : ∀ (k n : ℕ), ∃ C : ℝ, ∀ x : ℝ,
      Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ C) :
    ⇑(mk f hs hd) = f := rfl

theorem smooth (f : ExpSchwartzReal) : ContDiff ℝ (⊤ : ℕ∞) f := f.smooth'

@[fun_prop]
theorem continuous (f : ExpSchwartzReal) : Continuous f := f.smooth.continuous

/-- Every iterated derivative of a `C^∞` function `ℝ → ℂ` is `C^∞`. -/
theorem contDiff_iteratedDeriv_of_smooth {f : ℝ → ℂ} (hs : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hs
  | succ n ih =>
    have heq : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) := by
      ext x; exact congr_fun (iteratedDeriv_succ (n := n) (f := f)) x
    rw [heq]
    exact (contDiff_infty_iff_deriv.mp ih).2

/-- Every iterated derivative of a compactly supported function has compact support. -/
theorem hasCompactSupport_iteratedDeriv {f : ℝ → ℂ} (hsupp : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hsupp
  | succ n ih =>
    have heq : iteratedDeriv (n + 1) f = deriv (iteratedDeriv n f) := by
      ext x; exact congr_fun (iteratedDeriv_succ (n := n) (f := f)) x
    rw [heq]
    exact ih.deriv

theorem contDiff_iteratedDeriv (f : ExpSchwartzReal) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) :=
  contDiff_iteratedDeriv_of_smooth f.smooth n

@[fun_prop]
theorem continuous_iteratedDeriv (f : ExpSchwartzReal) (n : ℕ) :
    Continuous (iteratedDeriv n f) :=
  (f.contDiff_iteratedDeriv n).continuous

theorem differentiable_iteratedDeriv (f : ExpSchwartzReal) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n f) :=
  (f.contDiff_iteratedDeriv n).differentiable (by simp)

theorem bddAbove_exp_mul_norm_iteratedDeriv (f : ExpSchwartzReal) (k n : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) := by
  obtain ⟨C, hC⟩ := f.decay' k n
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

instance : Zero ExpSchwartzReal where
  zero := ⟨0, contDiff_const, fun _ _ ↦ ⟨0, fun x ↦ by simp [iteratedDeriv_const_zero]⟩⟩

instance : Add ExpSchwartzReal where
  add f g :=
    ⟨fun x ↦ f x + g x, f.smooth.add g.smooth, fun k n ↦ by
      obtain ⟨Cf, hCf⟩ := f.decay' k n
      obtain ⟨Cg, hCg⟩ := g.decay' k n
      refine ⟨Cf + Cg, fun x ↦ ?_⟩
      have hadd : iteratedDeriv n (fun y ↦ f y + g y) x =
          iteratedDeriv n f x + iteratedDeriv n g x :=
        iteratedDeriv_add (f.smooth.contDiffAt.of_le (mod_cast le_top))
          (g.smooth.contDiffAt.of_le (mod_cast le_top))
      rw [hadd]
      calc Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x + iteratedDeriv n g x‖
          ≤ Real.exp ((k : ℝ) * |x|) * (‖iteratedDeriv n f x‖ + ‖iteratedDeriv n g x‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ +
              Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n g x‖ := by ring
        _ ≤ Cf + Cg := add_le_add (hCf x) (hCg x)⟩

instance : Neg ExpSchwartzReal where
  neg f :=
    ⟨fun x ↦ -f x, f.smooth.neg, fun k n ↦ by
      obtain ⟨Cf, hCf⟩ := f.decay' k n
      refine ⟨Cf, fun x ↦ ?_⟩
      have hneg : iteratedDeriv n (fun y ↦ -f y) x = -iteratedDeriv n f x :=
        iteratedDeriv_neg n f x
      rw [hneg, norm_neg]
      exact hCf x⟩

instance : Sub ExpSchwartzReal where
  sub f g :=
    ⟨fun x ↦ f x - g x, f.smooth.sub g.smooth, fun k n ↦ by
      obtain ⟨Cf, hCf⟩ := f.decay' k n
      obtain ⟨Cg, hCg⟩ := g.decay' k n
      refine ⟨Cf + Cg, fun x ↦ ?_⟩
      have hsub : iteratedDeriv n (fun y ↦ f y - g y) x =
          iteratedDeriv n f x - iteratedDeriv n g x :=
        iteratedDeriv_sub (f.smooth.contDiffAt.of_le (mod_cast le_top))
          (g.smooth.contDiffAt.of_le (mod_cast le_top))
      rw [hsub]
      calc Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x - iteratedDeriv n g x‖
          ≤ Real.exp ((k : ℝ) * |x|) * (‖iteratedDeriv n f x‖ + ‖iteratedDeriv n g x‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
        _ = Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ +
              Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n g x‖ := by ring
        _ ≤ Cf + Cg := add_le_add (hCf x) (hCg x)⟩

instance : SMul ℂ ExpSchwartzReal where
  smul c f :=
    ⟨fun x ↦ c * f x, contDiff_const.mul f.smooth, fun k n ↦ by
      obtain ⟨Cf, hCf⟩ := f.decay' k n
      refine ⟨‖c‖ * max Cf 0, fun x ↦ ?_⟩
      have hsmul : iteratedDeriv n (fun y ↦ c * f y) x = c * iteratedDeriv n f x :=
        iteratedDeriv_const_smul_field c (f := ⇑f) (n := n) (x := x)
      rw [hsmul, norm_mul]
      calc Real.exp ((k : ℝ) * |x|) * (‖c‖ * ‖iteratedDeriv n f x‖)
          = ‖c‖ * (Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) := by ring
        _ ≤ ‖c‖ * max Cf 0 :=
            mul_le_mul_of_nonneg_left ((hCf x).trans (le_max_left Cf 0)) (norm_nonneg c)⟩

instance : SMul ℝ ExpSchwartzReal where
  smul r f := (r : ℂ) • f

instance : SMul ℕ ExpSchwartzReal where
  smul n f := (n : ℂ) • f

instance : SMul ℤ ExpSchwartzReal where
  smul z f := (z : ℂ) • f

@[simp] theorem coe_zero : ⇑(0 : ExpSchwartzReal) = 0 := rfl

@[simp] theorem coe_add (f g : ExpSchwartzReal) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : ExpSchwartzReal) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : ExpSchwartzReal) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℂ) (f : ExpSchwartzReal) : ⇑(c • f) = fun x ↦ c * f x := rfl

@[simp] theorem coe_real_smul (r : ℝ) (f : ExpSchwartzReal) :
    ⇑(r • f) = fun x ↦ (r : ℂ) * f x := rfl

instance : AddCommGroup ExpSchwartzReal :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by ext x; change (n : ℂ) * f x = (n • (⇑f : ℝ → ℂ)) x; simp [nsmul_eq_mul])
    (fun f z ↦ by ext x; change (z : ℂ) * f x = (z • (⇑f : ℝ → ℂ)) x; simp [zsmul_eq_mul])

instance : Module ℂ ExpSchwartzReal :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun f ↦ (f : ℝ → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ ExpSchwartzReal :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f ↦ (f : ℝ → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ by ext x; change (r : ℂ) * f x = r • f x; rw [Complex.real_smul])

instance : IsScalarTower ℝ ℂ ExpSchwartzReal where
  smul_assoc r c f := by ext x; change ((r : ℂ) * c) * f x = (r : ℂ) * (c * f x); ring

/-- The `(k, n)`-th exponential-weight derivative seminorm on `ExpSchwartzReal`:
`expSeminorm k n f = ⨆ x : ℝ, exp(k * |x|) * ‖iteratedDeriv n f x‖`. -/
noncomputable def expSeminorm (k n : ℕ) : Seminorm ℂ ExpSchwartzReal where
  toFun f := ⨆ x : ℝ, Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖
  map_zero' := by
    have hpt : ∀ x : ℝ,
        Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n (⇑(0 : ExpSchwartzReal)) x‖ = 0 :=
      fun x ↦ by rw [coe_zero, iteratedDeriv_const_zero, norm_zero, mul_zero]
    simp_rw [hpt]
    exact ciSup_const
  add_le' f g := by
    refine ciSup_le fun x ↦ ?_
    have hadd : iteratedDeriv n (f + g : ExpSchwartzReal) x =
        iteratedDeriv n f x + iteratedDeriv n g x :=
      iteratedDeriv_add (f.smooth.contDiffAt.of_le (mod_cast le_top))
        (g.smooth.contDiffAt.of_le (mod_cast le_top))
    rw [hadd]
    calc Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x + iteratedDeriv n g x‖
        ≤ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ +
            Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n g x‖ := by
          have := mul_le_mul_of_nonneg_left
            (norm_add_le (iteratedDeriv n f x) (iteratedDeriv n g x))
            (Real.exp_pos ((k : ℝ) * |x|)).le
          linarith
      _ ≤ (⨆ y : ℝ, Real.exp ((k : ℝ) * |y|) * ‖iteratedDeriv n f y‖) +
            (⨆ y : ℝ, Real.exp ((k : ℝ) * |y|) * ‖iteratedDeriv n g y‖) :=
          add_le_add (le_ciSup (f.bddAbove_exp_mul_norm_iteratedDeriv k n) x)
            (le_ciSup (g.bddAbove_exp_mul_norm_iteratedDeriv k n) x)
  neg' f := by
    congr 1; ext x
    have hneg : iteratedDeriv n (-f : ExpSchwartzReal) x = -iteratedDeriv n f x :=
      iteratedDeriv_neg n f x
    rw [hneg, norm_neg]
  smul' c f := by
    have hsmul : ∀ x : ℝ,
        Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n (c • f : ExpSchwartzReal) x‖ =
        ‖c‖ * (Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) := fun x ↦ by
      have h : iteratedDeriv n (c • f : ExpSchwartzReal) x = c * iteratedDeriv n f x :=
        iteratedDeriv_const_smul_field c (f := ⇑f) (n := n) (x := x)
      rw [h, norm_mul]; ring
    simp_rw [hsmul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem exp_mul_norm_iteratedDeriv_le (k n : ℕ) (f : ExpSchwartzReal) (x : ℝ) :
    Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ expSeminorm k n f :=
  le_ciSup (f.bddAbove_exp_mul_norm_iteratedDeriv k n) x

theorem norm_iteratedDeriv_le_exp_neg (k n : ℕ) (f : ExpSchwartzReal) (x : ℝ) :
    ‖iteratedDeriv n f x‖ ≤ expSeminorm k n f * Real.exp (-((k : ℝ) * |x|)) := by
  have h := exp_mul_norm_iteratedDeriv_le k n f x
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (Real.exp ((k : ℝ) * |x|)) ‖iteratedDeriv n f x‖]

theorem expSeminorm_le_of_forall (k n : ℕ) (f : ExpSchwartzReal) {C : ℝ}
    (h : ∀ x : ℝ, Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ ≤ C) :
    expSeminorm k n f ≤ C :=
  ciSup_le h

/-- Monotone countable seminorm family `seminorm m = ∑_{k ≤ m} ∑_{n ≤ m} expSeminorm k n` on
`ExpSchwartzReal`. -/
noncomputable def seminorm (m : ℕ) : Seminorm ℂ ExpSchwartzReal :=
  ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1), expSeminorm k n

private lemma finset_sum_seminorm_apply {ι : Type*} (s : Finset ι)
    (p : ι → Seminorm ℂ ExpSchwartzReal) (f : ExpSchwartzReal) :
    (∑ i ∈ s, p i) f = ∑ i ∈ s, p i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem seminorm_apply (m : ℕ) (f : ExpSchwartzReal) :
    seminorm m f =
      ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1), expSeminorm k n f := by
  rw [seminorm, finset_sum_seminorm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact finset_sum_seminorm_apply (Finset.range (m + 1)) (expSeminorm k) f

theorem expSeminorm_le_seminorm {k n m : ℕ} (hk : k ≤ m) (hn : n ≤ m) (f : ExpSchwartzReal) :
    expSeminorm k n f ≤ seminorm m f := by
  rw [seminorm_apply]
  have hinner : expSeminorm k n f ≤ ∑ j ∈ Finset.range (m + 1), expSeminorm k j f :=
    Finset.single_le_sum (fun j _ ↦ apply_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hinner.trans (Finset.single_le_sum
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

theorem monotone_seminorm : Monotone seminorm := by
  intro m₁ m₂ hm f
  rw [seminorm_apply, seminorm_apply]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hm)) fun _ _ _ ↦ apply_nonneg _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
    fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _

/-- Canonical uniform space structure on `ExpSchwartzReal`. -/
noncomputable instance instUniformSpace : UniformSpace ExpSchwartzReal :=
  (SeminormFamily.moduleFilterBasis seminorm).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup ExpSchwartzReal :=
  (SeminormFamily.moduleFilterBasis seminorm).toAddGroupFilterBasis.isUniformAddGroup

theorem withSeminorms : WithSeminorms seminorm := ⟨rfl⟩

instance instContinuousSMul : ContinuousSMul ℂ ExpSchwartzReal :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ ExpSchwartzReal :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace : LocallyConvexSpace ℝ ExpSchwartzReal :=
  withSeminorms.toLocallyConvexSpace

instance instT2Space : T2Space ExpSchwartzReal := by
  have _ : T1Space ExpSchwartzReal := withSeminorms.T1_of_separating fun f hf ↦ by
    have hex : ∃ x : ℝ, f x ≠ 0 := by
      by_contra! hall
      exact hf (by ext x; exact hall x)
    obtain ⟨x, hx⟩ := hex
    refine ⟨0, ne_of_gt ?_⟩
    have h0 : 0 < ‖f x‖ := norm_pos_iff.mpr hx
    have hle : ‖f x‖ ≤ expSeminorm 0 0 f := by
      simpa [iteratedDeriv_zero] using exp_mul_norm_iteratedDeriv_le 0 0 f x
    exact h0.trans_le (hle.trans (expSeminorm_le_seminorm le_rfl le_rfl f))
  infer_instance

/-- Any smooth compactly supported function belongs to `ExpSchwartzReal`. -/
noncomputable def ofCompactSupport (f : ℝ → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : HasCompactSupport f) : ExpSchwartzReal where
  toFun := f
  smooth' := hs
  decay' k n := by
    have hsupp_n : HasCompactSupport (iteratedDeriv n f) := hasCompactSupport_iteratedDeriv hsupp n
    have hcont : Continuous (fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        ((contDiff_iteratedDeriv_of_smooth hs n).continuous.norm)
    have hcs : HasCompactSupport (fun x : ℝ ↦ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖) :=
      hsupp_n.norm.mul_left
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    refine ⟨C, fun x ↦ ?_⟩
    have hnn : 0 ≤ Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f x‖ := by positivity
    simpa [Real.norm_of_nonneg hnn] using hC x

@[simp, grind =]
theorem ofCompactSupport_apply (f : ℝ → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : HasCompactSupport f) (x : ℝ) :
    ofCompactSupport f hs hsupp x = f x := rfl

/-! ### 2. Geometric-series bounds for `exp(-α |x + n L|)` -/

section GeometricBounds

variable {L : ℝ}

/-- Summability of `exp(-α * |x + n * L|)` over `n : ℤ` whenever `0 < α` and `0 < L`. -/
theorem summable_exp_neg_shift (hL : 0 < L) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-α * |x + (n : ℝ) * L|)) := by
  have hle : ∀ n : ℤ, Real.exp (-α * |x + (n : ℝ) * L|) ≤
      Real.exp (α * |x|) * (Real.exp (-α * L)) ^ n.natAbs := fun n ↦ by
    have htri : |(n : ℝ)| * L - |x| ≤ |x + (n : ℝ) * L| := by
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
      rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL, abs_neg] at h1
      exact h1
    have hexp : -α * |x + (n : ℝ) * L| ≤ α * |x| + (n.natAbs : ℝ) * (-α * L) := by
      have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [hnat]
      nlinarith
    calc Real.exp (-α * |x + (n : ℝ) * L|)
        ≤ Real.exp (α * |x| + (n.natAbs : ℝ) * (-α * L)) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (α * |x|) * Real.exp ((n.natAbs : ℝ) * (-α * L)) := Real.exp_add _ _
      _ = Real.exp (α * |x|) * (Real.exp (-α * L)) ^ n.natAbs := by
          rw [Real.exp_nat_mul]
  have hq_lt : Real.exp (-α * L) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-α * L)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt
  have hgeom_int : Summable (fun n : ℤ ↦ (Real.exp (-α * L)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom.congr fun k ↦ by simp, hgeom.congr fun k ↦ by simp⟩
  exact (hgeom_int.mul_left (Real.exp (α * |x|))).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) hle

/-- Uniform upper bound `∑' n : ℤ, exp(-α * |x + n * L|) ≤ 2 / (1 - exp(-α * L))` valid for every
`x : ℝ`, `0 < L`, `0 < α`. -/
theorem tsum_exp_neg_shift_le (hL : 0 < L) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∑' n : ℤ, Real.exp (-α * |x + (n : ℝ) * L|) ≤ 2 / (1 - Real.exp (-α * L)) := by
  set k₀ : ℤ := ⌊x / L⌋
  set y : ℝ := x - (k₀ : ℝ) * L
  have hy0 : 0 ≤ y := by
    have hle : (k₀ : ℝ) ≤ x / L := Int.floor_le (x / L)
    linarith [(le_div_iff₀ hL).mp hle]
  have hyL : y < L := by
    have hlt : x / L < (k₀ : ℝ) + 1 := Int.lt_floor_add_one (x / L)
    linarith [(div_lt_iff₀ hL).mp hlt]
  have hshift : (∑' n : ℤ, Real.exp (-α * |x + (n : ℝ) * L|)) =
      ∑' m : ℤ, Real.exp (-α * |y + (m : ℝ) * L|) := by
    rw [← (Equiv.addRight k₀).tsum_eq (fun m : ℤ ↦ Real.exp (-α * |y + (m : ℝ) * L|))]
    congr 1; ext n
    change Real.exp (-α * |x + (n : ℝ) * L|) = Real.exp (-α * |y + ((n + k₀ : ℤ) : ℝ) * L|)
    push_cast; dsimp only [y]; congr 3; ring
  rw [hshift]
  set q : ℝ := Real.exp (-α * L)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hgeom : Summable (fun k : ℕ ↦ q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have hpos_le : ∀ k : ℕ, Real.exp (-α * |y + (k : ℝ) * L|) ≤ q ^ k := fun k ↦ by
    have hnn : 0 ≤ y + (k : ℝ) * L := by positivity
    rw [abs_of_nonneg hnn]
    calc Real.exp (-α * (y + (k : ℝ) * L))
        ≤ Real.exp (-α * ((k : ℝ) * L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp ((k : ℝ) * (-α * L)) := by congr 1; ring
      _ = q ^ k := Real.exp_nat_mul (-α * L) k
  have hneg_le : ∀ k : ℕ, Real.exp (-α * |y + (-(k + 1 : ℕ) : ℤ) * L|) ≤ q ^ k := fun k ↦ by
    have hle0 : y + (-(k + 1 : ℕ) : ℤ) * L ≤ -((k : ℝ) * L) := by
      push_cast; linarith
    have habs : (k : ℝ) * L ≤ |y + (-(k + 1 : ℕ) : ℤ) * L| := by
      rw [abs_of_nonpos (by linarith [mul_nonneg (Nat.cast_nonneg k) hL.le])]
      linarith
    calc Real.exp (-α * |y + (-(k + 1 : ℕ) : ℤ) * L|)
        ≤ Real.exp (-α * ((k : ℝ) * L)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp ((k : ℝ) * (-α * L)) := by congr 1; ring
      _ = q ^ k := Real.exp_nat_mul (-α * L) k
  have hsum_y := summable_exp_neg_shift hL hα y
  rw [tsum_int_eq_nat_add_neg_succ hsum_y]
  have hs1 : Summable (fun k : ℕ ↦ Real.exp (-α * |y + (k : ℝ) * L|)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hpos_le
  have hs2 : Summable (fun k : ℕ ↦ Real.exp (-α * |y + (-(k + 1 : ℕ) : ℤ) * L|)) :=
    hgeom.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hneg_le
  calc (∑' k : ℕ, Real.exp (-α * |y + (k : ℝ) * L|)) +
        (∑' k : ℕ, Real.exp (-α * |y + (-(k + 1 : ℕ) : ℤ) * L|))
      ≤ (∑' k : ℕ, q ^ k) + (∑' k : ℕ, q ^ k) :=
        add_le_add (hs1.tsum_le_tsum hpos_le hgeom) (hs2.tsum_le_tsum hneg_le hgeom)
    _ = (1 - q)⁻¹ + (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
    _ = 2 / (1 - q) := by ring

end GeometricBounds

/-! ### 3. Periodization operator $\Phi_L$ on $\mathcal{S}_E(\mathbb{R})$ -/

section Periodization

variable {L : ℝ}

/-- Termwise differentiation of the periodization series `∑' n : ℤ, f (x + n * L)`. -/
theorem hasDerivAt_tsum_periodize (hL : 0 < L) (f : ExpSchwartzReal) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (y + (n : ℝ) * L))
      (∑' n : ℤ, iteratedDeriv (k + 1) f (x + (n : ℝ) * L)) x := by
  set R : ℝ := |x| + 1
  have hbound : ∀ (j : ℕ) (n : ℤ) (y : ℝ), y ∈ Set.Ioo (x - 1) (x + 1) →
      ‖iteratedDeriv j f (y + (n : ℝ) * L)‖ ≤
        (expSeminorm 1 j f * Real.exp R) * (Real.exp (-L)) ^ n.natAbs := fun j n y hy ↦ by
    have hyR : |y| ≤ R := by
      have h1 := hy.1; have h2 := hy.2
      rw [abs_le]
      constructor <;> linarith [le_abs_self x, neg_abs_le x]
    have htri : (n.natAbs : ℝ) * L - R ≤ |y + (n : ℝ) * L| := by
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-y)
      rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL, abs_neg] at h1
      have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [hnat]
      linarith
    have hraw := norm_iteratedDeriv_le_exp_neg 1 j f (y + (n : ℝ) * L)
    simp only [Nat.cast_one, one_mul] at hraw
    calc ‖iteratedDeriv j f (y + (n : ℝ) * L)‖
        ≤ expSeminorm 1 j f * Real.exp (-|y + (n : ℝ) * L|) := hraw
      _ ≤ expSeminorm 1 j f * Real.exp (R + (n.natAbs : ℝ) * (-L)) := by
          gcongr
          linarith
      _ = (expSeminorm 1 j f * Real.exp R) * (Real.exp (-L)) ^ n.natAbs := by
          rw [Real.exp_add, Real.exp_nat_mul]; ring
  have hq1 : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hgeom : Summable (fun m : ℕ ↦ (Real.exp (-L)) ^ m) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq1
  have hgeom_int : Summable (fun n : ℤ ↦ (Real.exp (-L)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom.congr fun _ ↦ by simp, hgeom.congr fun _ ↦ by simp⟩
  have hmem : x ∈ Set.Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hsum_k : Summable (fun n : ℤ ↦ iteratedDeriv k f (x + (n : ℝ) * L)) :=
    Summable.of_norm_bounded (hgeom_int.mul_left _) fun n ↦ hbound k n x hmem
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℤ ↦ (expSeminorm 1 (k + 1) f * Real.exp R) * (Real.exp (-L)) ^ n.natAbs)
    (t := Set.Ioo (x - 1) (x + 1)) (hgeom_int.mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ ?_) (fun n y hy ↦ hbound (k + 1) n y hy) hmem hsum_k hmem
  rw [iteratedDeriv_succ]
  have hd : HasDerivAt (iteratedDeriv k f) (deriv (iteratedDeriv k f) (y + (n : ℝ) * L))
      (y + (n : ℝ) * L) :=
    (f.differentiable_iteratedDeriv k _).hasDerivAt
  have hadd : HasDerivAt (fun z : ℝ ↦ z + (n : ℝ) * L) 1 y := (hasDerivAt_id' y).add_const _
  simpa only [one_smul, Function.comp_def] using hd.scomp y hadd

theorem iteratedDeriv_tsum_periodize (hL : 0 < L) (f : ExpSchwartzReal) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℤ, f (y + (n : ℝ) * L)) =
      fun y : ℝ ↦ ∑' n : ℤ, iteratedDeriv k f (y + (n : ℝ) * L) := by
  induction k with
  | zero => ext y; simp [iteratedDeriv_zero]
  | succ k ih =>
    ext y
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_tsum_periodize hL f k y).deriv

theorem contDiff_tsum_periodize (hL : 0 < L) (f : ExpSchwartzReal) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ∑' n : ℤ, f (y + (n : ℝ) * L)) := by
  refine contDiff_top_of_forall_differentiable_iteratedDeriv fun k ↦ ?_
  rw [iteratedDeriv_tsum_periodize hL f k]
  exact fun y ↦ (hasDerivAt_tsum_periodize hL f k y).differentiableAt

/-- The periodization function `(Φ_L f)(x) = ∑' n : ℤ, f (x + n * L)` as an element of
`SmoothPeriodic L`. -/
noncomputable def periodizeFun (hL : 0 < L) (f : ExpSchwartzReal) : SmoothPeriodic L where
  toFun x := ∑' n : ℤ, f (x + (n : ℝ) * L)
  smooth' := contDiff_tsum_periodize hL f
  periodic' x := by
    dsimp only
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ f (x + (n : ℝ) * L))]
    congr 1; ext n
    change f (x + L + (n : ℝ) * L) = f (x + ((n + 1 : ℤ) : ℝ) * L)
    push_cast; congr 1; ring

@[simp, grind =]
theorem periodizeFun_apply (hL : 0 < L) (f : ExpSchwartzReal) (x : ℝ) :
    periodizeFun hL f x = ∑' n : ℤ, f (x + (n : ℝ) * L) := rfl

theorem derivSeminorm_periodizeFun_le (hL : 0 < L) (k : ℕ) (f : ExpSchwartzReal) :
    SmoothPeriodic.derivSeminorm hL k (periodizeFun hL f) ≤
      (2 / (1 - Real.exp (-L))) * expSeminorm 1 k f := by
  refine SmoothPeriodic.derivSeminorm_le_of_forall hL k _ fun x ↦ ?_
  change ‖iteratedDeriv k (fun y : ℝ ↦ ∑' n : ℤ, f (y + (n : ℝ) * L)) x‖ ≤ _
  rw [iteratedDeriv_tsum_periodize hL f k]
  have hdom : ∀ n : ℤ, ‖iteratedDeriv k f (x + (n : ℝ) * L)‖ ≤
      expSeminorm 1 k f * Real.exp (-1 * |x + (n : ℝ) * L|) := fun n ↦ by
    simpa [Nat.cast_one, neg_one_mul] using norm_iteratedDeriv_le_exp_neg 1 k f (x + (n : ℝ) * L)
  have hsum_exp := summable_exp_neg_shift hL zero_lt_one x
  have hsum_norm : Summable (fun n : ℤ ↦ ‖iteratedDeriv k f (x + (n : ℝ) * L)‖) :=
    (hsum_exp.mul_left (expSeminorm 1 k f)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  calc ‖∑' n : ℤ, iteratedDeriv k f (x + (n : ℝ) * L)‖
      ≤ ∑' n : ℤ, ‖iteratedDeriv k f (x + (n : ℝ) * L)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℤ, expSeminorm 1 k f * Real.exp (-1 * |x + (n : ℝ) * L|) :=
        hsum_norm.tsum_le_tsum hdom (hsum_exp.mul_left _)
    _ = expSeminorm 1 k f * ∑' n : ℤ, Real.exp (-1 * |x + (n : ℝ) * L|) := tsum_mul_left
    _ ≤ expSeminorm 1 k f * (2 / (1 - Real.exp (-1 * L))) := by
        gcongr
        exact tsum_exp_neg_shift_le hL zero_lt_one x
    _ = (2 / (1 - Real.exp (-L))) * expSeminorm 1 k f := by simp [mul_comm]

/-- The **periodization operator**
$\Phi_L : \mathcal{S}_E(\mathbb{R}) \to C^\infty(\mathbb{R}/L\mathbb{Z})$
as a continuous linear map (`ExpSchwartzReal.periodizeCLM`). -/
noncomputable def periodizeCLM [hL : Fact (0 < L)] :
    ExpSchwartzReal →L[ℂ] SmoothPeriodic L :=
  let toLin : ExpSchwartzReal →ₗ[ℂ] SmoothPeriodic L :=
    { toFun := periodizeFun hL.out
      map_add' := fun f g ↦ by
        ext x
        change (∑' n : ℤ, (f (x + (n : ℝ) * L) + g (x + (n : ℝ) * L))) =
          (∑' n : ℤ, f (x + (n : ℝ) * L)) + ∑' n : ℤ, g (x + (n : ℝ) * L)
        have hsf : Summable (fun n : ℤ ↦ f (x + (n : ℝ) * L)) :=
          Summable.of_norm_bounded
            ((summable_exp_neg_shift hL.out zero_lt_one x).mul_left (expSeminorm 1 0 f))
            fun n ↦ by
              simpa [iteratedDeriv_zero] using
                norm_iteratedDeriv_le_exp_neg 1 0 f (x + (n : ℝ) * L)
        have hsg : Summable (fun n : ℤ ↦ g (x + (n : ℝ) * L)) :=
          Summable.of_norm_bounded
            ((summable_exp_neg_shift hL.out zero_lt_one x).mul_left (expSeminorm 1 0 g))
            fun n ↦ by
              simpa [iteratedDeriv_zero] using
                norm_iteratedDeriv_le_exp_neg 1 0 g (x + (n : ℝ) * L)
        exact hsf.tsum_add hsg
      map_smul' := fun c f ↦ by
        ext x
        change (∑' n : ℤ, c * f (x + (n : ℝ) * L)) = c * ∑' n : ℤ, f (x + (n : ℝ) * L)
        exact tsum_mul_left }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded
      (SmoothPeriodic.withSeminorms_ck (L := L)) toLin fun n ↦ by
        have h1q : 0 < 1 - Real.exp (-L) := by
          have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hL.out]
          linarith
        set C : ℝ := ((n : ℝ) + 1) * (2 / (1 - Real.exp (-L)))
        refine ⟨{max 1 n}, ⟨C, by positivity⟩, fun f ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton]
        change SmoothPeriodic.ckSeminorm hL.out n (periodizeFun hL.out f) ≤
          C * seminorm (max 1 n) f
        rw [SmoothPeriodic.ckSeminorm_apply]
        calc ∑ j ∈ Finset.range (n + 1),
              SmoothPeriodic.derivSeminorm hL.out j (periodizeFun hL.out f)
            ≤ ∑ j ∈ Finset.range (n + 1), (2 / (1 - Real.exp (-L))) * expSeminorm 1 j f :=
              Finset.sum_le_sum fun j _ ↦ derivSeminorm_periodizeFun_le hL.out j f
          _ ≤ ∑ _j ∈ Finset.range (n + 1),
                (2 / (1 - Real.exp (-L))) * seminorm (max 1 n) f := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact mul_le_mul_of_nonneg_left
                (expSeminorm_le_seminorm (le_max_left 1 n) (hjn.trans (le_max_right 1 n)) f)
                (by positivity)
          _ = C * seminorm (max 1 n) f := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast; dsimp only [C]; ring }

@[simp, grind =]
theorem periodizeCLM_apply [Fact (0 < L)] (f : ExpSchwartzReal) (x : ℝ) :
    periodizeCLM (L := L) f x = ∑' n : ℤ, f (x + (n : ℝ) * L) := rfl

/-! ### 4. Mellin / Laplace transform and Fourier-coefficient identity -/

/-- The **logarithmic Mellin / bilateral Laplace transform** of $f \in \mathcal{S}_E(\mathbb{R})$:
$\mathcal{L}(f)(s) = \int_{\mathbb{R}} f(u) e^{-s u}\,du$ (corresponding to
$\mathcal{M}(g)(s) = \int_{\mathbb{R}_{>0}} g(t) t^{-s}\,dt/t$ under $t = e^u$). -/
noncomputable def laplaceTransform (f : ExpSchwartzReal) (s : ℂ) : ℂ :=
  ∫ u : ℝ, f u * Complex.exp (-s * (u : ℂ))

theorem laplaceTransform_def (f : ExpSchwartzReal) (s : ℂ) :
    laplaceTransform f s = ∫ u : ℝ, f u * Complex.exp (-s * (u : ℂ)) := rfl

/-- Integrability of `u ↦ f u * exp(-s * u)` for every `f : ExpSchwartzReal` and `s : ℂ`. -/
theorem integrable_mul_exp_neg (f : ExpSchwartzReal) (s : ℂ) :
    Integrable (fun u : ℝ ↦ f u * Complex.exp (-s * (u : ℂ))) := by
  set k : ℕ := Nat.ceil |s.re| + 1
  have hk_ge : |s.re| + 1 ≤ (k : ℝ) := by
    have hceil : |s.re| ≤ (Nat.ceil |s.re| : ℝ) := Nat.le_ceil |s.re|
    dsimp only [k]; push_cast; linarith
  have hdom : Integrable (fun u : ℝ ↦ expSeminorm k 0 f * Real.exp (-|u|)) :=
    integrable_exp_neg_abs.const_mul (expSeminorm k 0 f)
  refine hdom.mono'
    (f.continuous.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (-s * (u : ℂ)).re = -s.re * u := by simp
  rw [hre]
  have hf := norm_iteratedDeriv_le_exp_neg k 0 f u
  simp only [iteratedDeriv_zero] at hf
  have hexp_le : -((k : ℝ) * |u|) + (-s.re * u) ≤ -|u| := by
    have hsu : -s.re * u ≤ |s.re| * |u| := by
      calc -s.re * u ≤ |-s.re * u| := le_abs_self _
        _ = |s.re| * |u| := by rw [abs_mul, abs_neg]
    nlinarith [abs_nonneg u]
  calc ‖f u‖ * Real.exp (-s.re * u)
      ≤ (expSeminorm k 0 f * Real.exp (-((k : ℝ) * |u|))) * Real.exp (-s.re * u) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = expSeminorm k 0 f * Real.exp (-((k : ℝ) * |u|) + (-s.re * u)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ expSeminorm k 0 f * Real.exp (-|u|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (apply_nonneg _ _)

/-- **Exact Poisson–Mellin Fourier-coefficient identity**: for every `f : ExpSchwartzReal` and
`m : ℤ`,
`fourierCoeff L m (periodizeCLM f) = L⁻¹ * laplaceTransform f (2π i m / L)`. -/
theorem fourierCoeff_periodize [hL : Fact (0 < L)] (f : ExpSchwartzReal) (m : ℤ) :
    SmoothPeriodic.fourierCoeff L m (periodizeCLM (L := L) f) =
      ((L⁻¹ : ℝ) : ℂ) * laplaceTransform f (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) := by
  rw [SmoothPeriodic.fourierCoeff_def, laplaceTransform_def]
  congr 1
  have hsum : ∀ x : ℝ, periodizeCLM (L := L) f x * SmoothPeriodic.fourierMode L (-m) x =
      ∑' n : ℤ, f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x := fun x ↦ by
    rw [periodizeCLM_apply, ← tsum_mul_right]
  simp_rw [hsum]
  have hq1 : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hL.out]
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-L)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq1
  have hgeom_int : Summable (fun n : ℤ ↦ (Real.exp (-L)) ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom.congr fun _ ↦ by simp, hgeom.congr fun _ ↦ by simp⟩
  have hbd : ∀ (n : ℤ) (x : ℝ), x ∈ Set.Ioc (0 : ℝ) L →
      ‖f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x‖ ≤
        expSeminorm 1 0 f * Real.exp L * (Real.exp (-L)) ^ n.natAbs := fun n x hx ↦ by
    rw [norm_mul, SmoothPeriodic.norm_fourierMode_apply, mul_one]
    have hxL : |x| ≤ L := by rw [abs_of_pos hx.1]; exact hx.2
    have htri : (n.natAbs : ℝ) * L - L ≤ |x + (n : ℝ) * L| := by
      have h1 := abs_sub_abs_le_abs_sub ((n : ℝ) * L) (-x)
      rw [sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL.out, abs_neg] at h1
      have hnat : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [hnat]
      linarith
    have hraw := norm_iteratedDeriv_le_exp_neg 1 0 f (x + (n : ℝ) * L)
    simp only [Nat.cast_one, one_mul, iteratedDeriv_zero] at hraw
    calc ‖f (x + (n : ℝ) * L)‖
        ≤ expSeminorm 1 0 f * Real.exp (-|x + (n : ℝ) * L|) := hraw
      _ ≤ expSeminorm 1 0 f * Real.exp (L + (n.natAbs : ℝ) * (-L)) := by
          gcongr
          linarith
      _ = expSeminorm 1 0 f * Real.exp L * (Real.exp (-L)) ^ n.natAbs := by
          rw [Real.exp_add, Real.exp_nat_mul]; ring
  have hswap : ∫ x in (0 : ℝ)..L,
        ∑' n : ℤ, f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x =
      ∑' n : ℤ, ∫ x in (0 : ℝ)..L, f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x := by
    simp_rw [intervalIntegral.integral_of_le hL.out.le]
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Set.Ioc 0 L))
      (F := fun (n : ℤ) (x : ℝ) ↦ f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x)
      ?_ ?_).symm
    · intro n
      exact ((f.continuous.comp (continuous_id.add continuous_const)).mul
        (SmoothPeriodic.fourierMode L (-m)).continuous).integrableOn_Ioc
    · refine (hgeom_int.mul_left (expSeminorm 1 0 f * Real.exp L * L)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hint_n : IntegrableOn
          (fun x : ℝ ↦ ‖f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x‖)
          (Set.Ioc 0 L) :=
        (((f.continuous.comp (continuous_id.add continuous_const)).mul
          (SmoothPeriodic.fourierMode L (-m)).continuous).norm).integrableOn_Ioc
      have hconst_int : IntegrableOn
          (fun _ : ℝ ↦ expSeminorm 1 0 f * Real.exp L * (Real.exp (-L)) ^ n.natAbs)
          (Set.Ioc 0 L) :=
        continuous_const.integrableOn_Ioc
      calc ∫ x in Set.Ioc 0 L, ‖f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x‖
          ≤ ∫ _ in Set.Ioc 0 L, expSeminorm 1 0 f * Real.exp L * (Real.exp (-L)) ^ n.natAbs :=
            setIntegral_mono_on hint_n hconst_int measurableSet_Ioc (hbd n)
        _ = volume.real (Set.Ioc 0 L) *
              (expSeminorm 1 0 f * Real.exp L * (Real.exp (-L)) ^ n.natAbs) := by
            rw [setIntegral_const, smul_eq_mul]
        _ = (expSeminorm 1 0 f * Real.exp L * L) * (Real.exp (-L)) ^ n.natAbs := by
            rw [Real.volume_real_Ioc_of_le hL.out.le, sub_zero]; ring
  rw [hswap]
  let g : ℝ → ℂ := fun u ↦
    f u * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * (u : ℂ))
  have hg_int : Integrable g := integrable_mul_exp_neg f _
  have hpiece : ∀ n : ℤ,
      ∫ x in (0 : ℝ)..L, f (x + (n : ℝ) * L) * SmoothPeriodic.fourierMode L (-m) x =
        ∫ u in Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L), g u := fun n ↦ by
    have hper : ∀ x : ℝ, SmoothPeriodic.fourierMode L (-m) x =
        Complex.exp
          (-(2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * ((x + (n : ℝ) * L : ℝ) : ℂ)) :=
      fun x ↦ by
        have h1 := ((SmoothPeriodic.fourierMode L (-m)).periodic.int_mul n x).symm
        rw [h1, SmoothPeriodic.fourierMode_apply]
        congr 1; push_cast; ring
    simp_rw [hper]
    have hcomp := intervalIntegral.integral_comp_add_right (f := g) (a := (0 : ℝ)) (b := L)
      ((n : ℝ) * L)
    rw [zero_add] at hcomp
    have hfun : (fun x : ℝ ↦ f (x + (n : ℝ) * L) *
          Complex.exp
            (-(2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * ((x + (n : ℝ) * L : ℝ) : ℂ))) =
        fun x : ℝ ↦ g (x + (n : ℝ) * L) := rfl
    rw [hfun, hcomp, intervalIntegral.integral_of_le (by linarith [hL.out])]
    congr 1; ext u; simp [add_mul, one_mul, add_comm]
  simp_rw [hpiece]
  have hdisj : Pairwise (fun n₁ n₂ : ℤ ↦
      Disjoint (Set.Ioc ((n₁ : ℝ) * L) (((n₁ : ℝ) + 1) * L))
        (Set.Ioc ((n₂ : ℝ) * L) (((n₂ : ℝ) + 1) * L))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have : ((n₁ : ℝ) + 1) * L ≤ (n₂ : ℝ) * L := mul_le_mul_of_nonneg_right hle hL.out.le
      linarith [hu₁.2, hu₂.1]
    · have hle : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have : ((n₂ : ℝ) + 1) * L ≤ (n₁ : ℝ) * L := mul_le_mul_of_nonneg_right hle hL.out.le
      linarith [hu₁.1, hu₂.2]
  have hunion : (⋃ n : ℤ, Set.Ioc ((n : ℝ) * L) (((n : ℝ) + 1) * L)) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    refine ⟨⌈u / L⌉ - 1, ?_, ?_⟩
    · have hlt : (⌈u / L⌉ : ℝ) - 1 < u / L := by
        have := Int.ceil_lt_add_one (u / L); linarith
      push_cast
      exact (lt_div_iff₀ hL.out).mp hlt
    · have hle : u / L ≤ (⌈u / L⌉ : ℝ) := Int.le_ceil (u / L)
      push_cast
      have h1 : ((⌈u / L⌉ : ℝ) - 1 + 1) * L = (⌈u / L⌉ : ℝ) * L := by ring
      rw [h1]
      exact (div_le_iff₀ hL.out).mp hle
  have hsum_int := MeasureTheory.integral_iUnion (μ := volume) (f := g)
    (fun _ ↦ measurableSet_Ioc) hdisj hg_int.integrableOn
  rw [hunion, Measure.restrict_univ] at hsum_int
  exact hsum_int.symm

/-! ### 5. Translation operator and difference operator $I - T_L$ -/

/-- Translation by `a : ℝ` on `ExpSchwartzReal`: `(translateCLM a f)(x) = f(x + a)`. -/
noncomputable def translateCLM (a : ℝ) : ExpSchwartzReal →L[ℂ] ExpSchwartzReal :=
  let toLin : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun f ↦
        ⟨fun x ↦ f (x + a), f.smooth.comp (contDiff_id.add contDiff_const), fun k n ↦ by
          obtain ⟨C, hC⟩ := f.decay' k n
          refine ⟨Real.exp ((k : ℝ) * |a|) * max C 0, fun x ↦ ?_⟩
          have hd : iteratedDeriv n (fun y ↦ f (y + a)) x = iteratedDeriv n f (x + a) :=
            iteratedDeriv_comp_add_right n f a x
          rw [hd]
          have htri : |x| ≤ |x + a| + |a| := by simpa using abs_add_le (x + a) (-a)
          calc Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f (x + a)‖
              ≤ Real.exp ((k : ℝ) * (|x + a| + |a|)) * ‖iteratedDeriv n f (x + a)‖ := by
                gcongr
            _ = Real.exp ((k : ℝ) * |a|) *
                  (Real.exp ((k : ℝ) * |x + a|) * ‖iteratedDeriv n f (x + a)‖) := by
                rw [mul_add, Real.exp_add]; ring
            _ ≤ Real.exp ((k : ℝ) * |a|) * max C 0 :=
                mul_le_mul_of_nonneg_left ((hC (x + a)).trans (le_max_left C 0))
                  (Real.exp_pos _).le⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := toLin
    cont := withSeminorms.continuous_of_isBounded withSeminorms toLin fun m ↦ by
      set C : ℝ := Real.exp ((m : ℝ) * |a|)
      refine ⟨{m}, ⟨C, (Real.exp_pos _).le⟩, fun f ↦ ?_⟩
      simp only [Seminorm.comp_apply, Finset.sup_singleton]
      change seminorm m (toLin f) ≤ C * seminorm m f
      rw [seminorm_apply, seminorm_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine expSeminorm_le_of_forall k n (toLin f) fun x ↦ ?_
      have hd : iteratedDeriv n (toLin f) x = iteratedDeriv n f (x + a) :=
        iteratedDeriv_comp_add_right n f a x
      rw [hd]
      have htri : |x| ≤ |x + a| + |a| := by simpa using abs_add_le (x + a) (-a)
      calc Real.exp ((k : ℝ) * |x|) * ‖iteratedDeriv n f (x + a)‖
          ≤ Real.exp ((k : ℝ) * |a|) *
              (Real.exp ((k : ℝ) * |x + a|) * ‖iteratedDeriv n f (x + a)‖) := by
            rw [← mul_assoc, ← Real.exp_add, ← mul_add]
            gcongr; linarith
        _ ≤ C * expSeminorm k n f := by
            refine mul_le_mul ?_ (exp_mul_norm_iteratedDeriv_le k n f (x + a))
              (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (Real.exp_pos _).le
            dsimp only [C]
            gcongr }

@[simp, grind =]
theorem translateCLM_apply (a : ℝ) (f : ExpSchwartzReal) (x : ℝ) :
    translateCLM a f x = f (x + a) := rfl

/-- The difference operator `id - translateCLM L` on `ExpSchwartzReal`, sending
`f ↦ (x ↦ f x - f (x + L))`. -/
noncomputable def diffOpCLM (L : ℝ) : ExpSchwartzReal →L[ℂ] ExpSchwartzReal :=
  ContinuousLinearMap.id ℂ ExpSchwartzReal - translateCLM L

@[simp, grind =]
theorem diffOpCLM_apply (L : ℝ) (f : ExpSchwartzReal) (x : ℝ) :
    diffOpCLM L f x = f x - f (x + L) := rfl

/-- Exact Laplace/Mellin multiplier identity for `diffOpCLM L`:
`laplaceTransform (f - T_L f) s = (1 - exp (s * L)) * laplaceTransform f s`. -/
theorem laplaceTransform_diffOpCLM (L : ℝ) (f : ExpSchwartzReal) (s : ℂ) :
    laplaceTransform (diffOpCLM L f) s =
      (1 - Complex.exp (s * (L : ℂ))) * laplaceTransform f s := by
  rw [laplaceTransform_def, laplaceTransform_def]
  have hfun : (fun u : ℝ ↦ (diffOpCLM L f) u * Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ ↦ f u * Complex.exp (-s * (u : ℂ)) - f (u + L) * Complex.exp (-s * (u : ℂ)) := by
    ext u
    rw [diffOpCLM_apply, sub_mul]
  have htr : Integrable (fun u : ℝ ↦ f (u + L) * Complex.exp (-s * (u : ℂ))) :=
    integrable_mul_exp_neg (translateCLM L f) s
  rw [hfun, integral_sub (integrable_mul_exp_neg f s) htr]
  have hshift : ∫ u : ℝ, f (u + L) * Complex.exp (-s * (u : ℂ)) =
      Complex.exp (s * (L : ℂ)) * ∫ u : ℝ, f u * Complex.exp (-s * (u : ℂ)) := by
    let h : ℝ → ℂ := fun u ↦ f u * Complex.exp (-s * (u : ℂ))
    have hrew : (fun u : ℝ ↦ f (u + L) * Complex.exp (-s * (u : ℂ))) =
        fun u : ℝ ↦ Complex.exp (s * (L : ℂ)) * h (u + L) := by
      ext u
      dsimp only [h]
      rw [show Complex.exp (s * (L : ℂ)) * (f (u + L) * Complex.exp (-s * ((u + L : ℝ) : ℂ))) =
          f (u + L) * (Complex.exp (s * (L : ℂ)) * Complex.exp (-s * ((u + L : ℝ) : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew, integral_const_mul, integral_add_right_eq_self h L]
  rw [hshift]; ring

/-- The periodization operator annihilates `diffOpCLM L f` for every `f : ExpSchwartzReal`. -/
theorem periodizeCLM_comp_diffOpCLM [hL : Fact (0 < L)] (f : ExpSchwartzReal) :
    periodizeCLM (L := L) (diffOpCLM L f) = 0 := by
  ext x
  change periodizeCLM (L := L) (diffOpCLM L f) x = 0
  rw [periodizeCLM_apply]
  have hsum : Summable (fun n : ℤ ↦ f (x + (n : ℝ) * L)) :=
    Summable.of_norm_bounded
      ((summable_exp_neg_shift hL.out zero_lt_one x).mul_left (expSeminorm 1 0 f))
      fun n ↦ by
        simpa [iteratedDeriv_zero] using norm_iteratedDeriv_le_exp_neg 1 0 f (x + (n : ℝ) * L)
  have hsum_shift : Summable (fun n : ℤ ↦ f (x + (n : ℝ) * L + L)) := by
    have := (Equiv.addRight (1 : ℤ)).summable_iff.mpr hsum
    refine this.congr fun n ↦ ?_
    change f (x + ((n + 1 : ℤ) : ℝ) * L) = f (x + (n : ℝ) * L + L)
    push_cast; congr 1; ring
  have hsub : (∑' n : ℤ, (diffOpCLM L f) (x + (n : ℝ) * L)) =
      (∑' n : ℤ, f (x + (n : ℝ) * L)) - (∑' n : ℤ, f (x + (n : ℝ) * L + L)) :=
    hsum.tsum_sub hsum_shift
  rw [hsub]
  have heq : (∑' n : ℤ, f (x + (n : ℝ) * L + L)) = ∑' n : ℤ, f (x + (n : ℝ) * L) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ ↦ f (x + (n : ℝ) * L))]
    congr 1; ext n
    change f (x + (n : ℝ) * L + L) = f (x + ((n + 1 : ℤ) : ℝ) * L)
    push_cast; congr 1; ring
  rw [heq, sub_self]

end Periodization

end ExpSchwartzReal

end PeriodicSchauder.Monogenic
