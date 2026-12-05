/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P2.SchauderBasis
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Smooth Periodic Functions $C^\infty(\mathbb{R}/L\mathbb{Z})$ and Their Absolute Fourier Basis

Canonical Fréchet space of smooth $L$-periodic complex-valued functions
$S_L = C^\infty(\mathbb{R} / L\mathbb{Z}, \mathbb{C})$ (for any period $L > 0$), equipped with
the $C^k$ supremum seminorms
$p_k(f) = \sup_{x \in \mathbb{R}} \|f^{(k)}(x)\|$:

1. **Carrier and Fréchet structure (`SmoothPeriodic L`)**:
   smooth functions $f : \mathbb{R} \to \mathbb{C}$ satisfying $f(x + L) = f(x)$, endowed with
   the countable monotone family of $C^k$ seminorms `SmoothPeriodic.ckSeminorm`, generating the
   canonical Fréchet topology (`SmoothPeriodic.withSeminorms_ck`,
   `SmoothPeriodic.instIsFrechetSpace`).
2. **Fourier modes and Fourier coefficients**:
   - `SmoothPeriodic.fourierMode L m`: the smooth $L$-periodic exponential
     $e_m(x) = \exp(2\pi i m x / L)$.
   - `SmoothPeriodic.fourierCoeffCLM L m`: the continuous linear functional
     $a_m(f) = L^{-1} \int_0^L f(x) e^{-2\pi i m x / L}\,dx$.
   - Integration by parts (`SmoothPeriodic.fourierCoeff_deriv`):
     $a_m(f^{(k)}) = (2\pi i m / L)^k a_m(f)$, yielding rapid decay of Fourier coefficients
     (`SmoothPeriodic.norm_fourierCoeff_mul_pow_le`).
3. **Topological linear isomorphism $C^\infty(\mathbb{R}/L\mathbb{Z}) \simeq_L s(\mathbb{Z})$**:
   - `SmoothPeriodic.fourierCoeffEquiv`: continuous linear isomorphism between
     `SmoothPeriodic L` and `RapidSeqInt = λ₁((1 + |m|)^k, ℤ)`.
   - `SmoothPeriodic.isAbsoluteBasis_fourierMode`: $(e_m, a_m)_{m \in \mathbb{Z}}$ is an
     **absolute Schauder basis** of `SmoothPeriodic L`.
   - `SmoothPeriodic.isUnconditionalBasis_strongDual_fourierCoeff`: $(a_m)_{m \in \mathbb{Z}}$
     is an **unconditional Schauder basis** of `StrongDual ℂ (SmoothPeriodic L)` equipped with the
     strong topology.

## Main declarations

- `PeriodicSchauder.Monogenic.SmoothPeriodic`,
  `PeriodicSchauder.Monogenic.SmoothPeriodic.derivSeminorm`,
  `PeriodicSchauder.Monogenic.SmoothPeriodic.ckSeminorm`,
  `PeriodicSchauder.Monogenic.SmoothPeriodic.withSeminorms_ck`,
  `PeriodicSchauder.Monogenic.SmoothPeriodic.instIsFrechetSpace`
- `PeriodicSchauder.Monogenic.SmoothPeriodic.fourierMode`,
  `PeriodicSchauder.Monogenic.SmoothPeriodic.fourierCoeffCLM`
- `PeriodicSchauder.Monogenic.SmoothPeriodic.fourierCoeffEquiv`
- `PeriodicSchauder.Monogenic.SmoothPeriodic.isAbsoluteBasis_fourierMode`
- `PeriodicSchauder.Monogenic.SmoothPeriodic.isUnconditionalBasis_strongDual_fourierCoeff`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder ContDiff NNReal

namespace PeriodicSchauder.Monogenic

/-! ### 0. Helper for proving `ContDiff ℝ (⊤ : ℕ∞)` from `iteratedDeriv` formulas -/

/-- A function `f : ℝ → ℂ` all of whose `iteratedDeriv k f` are differentiable is `C^∞`
(`ContDiff ℝ (⊤ : ℕ∞)`). -/
theorem contDiff_top_of_forall_differentiable_iteratedDeriv {f : ℝ → ℂ}
    (hdiff : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f)) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  have hnat : ∀ (n : ℕ) (g : ℝ → ℂ), (∀ k : ℕ, Differentiable ℝ (iteratedDeriv k g)) →
      ContDiff ℝ (n : ℕ∞) g := by
    intro n
    induction n with
    | zero =>
      intro g hg
      change ContDiff ℝ (0 : WithTop ℕ∞) g
      rw [contDiff_zero]
      simpa [iteratedDeriv_zero] using (hg 0).continuous
    | succ n ih =>
      intro g hg
      have hcast : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by
        norm_cast
      rw [hcast, contDiff_succ_iff_deriv]
      refine ⟨by simpa [iteratedDeriv_zero] using hg 0, fun h ↦ absurd h (by simp), ?_⟩
      apply ih (deriv g)
      intro k
      have heq : iteratedDeriv k (deriv g) = iteratedDeriv (k + 1) g := by
        ext x; exact (congr_fun (iteratedDeriv_succ' (f := g) (n := k)) x).symm
      rw [heq]
      exact hg (k + 1)
  exact contDiff_infty.mpr fun n ↦ hnat n f hdiff

/-! ### 1. Carrier and algebraic operations for $C^\infty(\mathbb{R}/L\mathbb{Z})$ -/

/-- The Fréchet space of smooth $L$-periodic complex-valued functions on $\mathbb{R}$. -/
@[ext]
structure SmoothPeriodic (L : ℝ) where
  /-- The underlying function $\mathbb{R} \to \mathbb{C}$. -/
  toFun : ℝ → ℂ
  /-- Smoothness of the function. -/
  smooth' : ContDiff ℝ (⊤ : ℕ∞) toFun
  /-- $L$-periodicity: `toFun (x + L) = toFun x`. -/
  periodic' : Function.Periodic toFun L

namespace SmoothPeriodic

variable {L : ℝ}

instance : FunLike (SmoothPeriodic L) ℝ ℂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : ℝ → ℂ) (hs : ContDiff ℝ (⊤ : ℕ∞) f) (hp : Function.Periodic f L) :
    ⇑(mk f hs hp) = f := rfl

theorem smooth (f : SmoothPeriodic L) : ContDiff ℝ (⊤ : ℕ∞) f := f.smooth'

theorem periodic (f : SmoothPeriodic L) : Function.Periodic f L := f.periodic'

@[fun_prop]
theorem continuous (f : SmoothPeriodic L) : Continuous f := f.smooth.continuous

theorem contDiff_iteratedDeriv (f : SmoothPeriodic L) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using f.smooth
  | succ k ih =>
    have heq : iteratedDeriv (k + 1) (⇑f) = deriv (iteratedDeriv k f) := by
      ext x; exact congr_fun (iteratedDeriv_succ (n := k) (f := ⇑f)) x
    rw [heq]
    exact (contDiff_infty_iff_deriv.mp ih).2

theorem differentiable_iteratedDeriv (f : SmoothPeriodic L) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k f) :=
  (f.contDiff_iteratedDeriv k).differentiable (by simp)

@[fun_prop]
theorem continuous_iteratedDeriv (f : SmoothPeriodic L) (k : ℕ) :
    Continuous (iteratedDeriv k f) :=
  (f.contDiff_iteratedDeriv k).continuous

theorem iteratedDeriv_periodic (f : SmoothPeriodic L) (k : ℕ) :
    Function.Periodic (iteratedDeriv k f) L := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using f.periodic
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hcomp : (fun y ↦ iteratedDeriv k f (y + L)) = iteratedDeriv k f := funext ih
    have hderiv : deriv (fun y ↦ iteratedDeriv k f (y + L)) x =
        deriv (iteratedDeriv k f) (x + L) :=
      deriv_comp_add_const (iteratedDeriv k f) L x
    rw [← hderiv, hcomp]

/-- On `[0, L]`, every `L`-periodic function takes all values of `f` on `ℝ` when `L > 0`. -/
theorem exists_mem_Icc_eq (hL : 0 < L) {g : ℝ → ℂ} (hg : Function.Periodic g L) (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) L, g y = g x := by
  set n : ℤ := ⌊x / L⌋
  refine ⟨x - (n : ℝ) * L, ⟨?_, ?_⟩, ?_⟩
  · have hle : (n : ℝ) ≤ x / L := Int.floor_le (x / L)
    linarith [(le_div_iff₀ hL).mp hle]
  · have hlt : x / L < (n : ℝ) + 1 := Int.lt_floor_add_one (x / L)
    linarith [(div_lt_iff₀ hL).mp hlt]
  · have hper := hg.int_mul n (x - (n : ℝ) * L)
    simpa [sub_add_cancel] using hper.symm

/-- Every `L`-periodic continuous function is bounded on `ℝ` when `L > 0`. -/
theorem bddAbove_range_norm_of_periodic (hL : 0 < L) {g : ℝ → ℂ} (hgc : Continuous g)
    (hg : Function.Periodic g L) : BddAbove (Set.range fun x : ℝ ↦ ‖g x‖) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).image hgc.norm |>.bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy, hgy⟩ := exists_mem_Icc_eq hL hg x
  change ‖g x‖ ≤ M
  rw [← hgy]
  exact hM ⟨y, hy, rfl⟩

instance : Zero (SmoothPeriodic L) where
  zero := ⟨0, contDiff_const, fun _ ↦ rfl⟩

instance : Add (SmoothPeriodic L) where
  add f g := ⟨fun x ↦ f x + g x, f.smooth.add g.smooth,
    fun x ↦ by dsimp only; rw [f.periodic x, g.periodic x]⟩

instance : Neg (SmoothPeriodic L) where
  neg f := ⟨fun x ↦ -f x, f.smooth.neg, fun x ↦ by dsimp only; rw [f.periodic x]⟩

instance : Sub (SmoothPeriodic L) where
  sub f g := ⟨fun x ↦ f x - g x, f.smooth.sub g.smooth,
    fun x ↦ by dsimp only; rw [f.periodic x, g.periodic x]⟩

instance : SMul ℂ (SmoothPeriodic L) where
  smul c f := ⟨fun x ↦ c * f x, contDiff_const.mul f.smooth,
    fun x ↦ by dsimp only; rw [f.periodic x]⟩

instance : SMul ℝ (SmoothPeriodic L) where
  smul r f := ⟨fun x ↦ (r : ℂ) * f x, contDiff_const.mul f.smooth,
    fun x ↦ by dsimp only; rw [f.periodic x]⟩

instance : SMul ℕ (SmoothPeriodic L) where
  smul n f := (n : ℂ) • f

instance : SMul ℤ (SmoothPeriodic L) where
  smul z f := (z : ℂ) • f

@[simp] theorem coe_zero : ⇑(0 : SmoothPeriodic L) = 0 := rfl

@[simp] theorem coe_add (f g : SmoothPeriodic L) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : SmoothPeriodic L) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : SmoothPeriodic L) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℂ) (f : SmoothPeriodic L) : ⇑(c • f) = fun x ↦ c * f x := rfl

@[simp] theorem coe_real_smul (r : ℝ) (f : SmoothPeriodic L) :
    ⇑(r • f) = fun x ↦ (r : ℂ) * f x := rfl

instance : AddCommGroup (SmoothPeriodic L) :=
  DFunLike.coe_injective.addCommGroup (DFunLike.coe : SmoothPeriodic L → ℝ → ℂ)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by ext x; change (n : ℂ) * f x = (n • (⇑f : ℝ → ℂ)) x; simp [nsmul_eq_mul])
    (fun f z ↦ by ext x; change (z : ℂ) * f x = (z • (⇑f : ℝ → ℂ)) x; simp [zsmul_eq_mul])

instance : Module ℂ (SmoothPeriodic L) :=
  DFunLike.coe_injective.module ℂ
    { toFun := (DFunLike.coe : SmoothPeriodic L → ℝ → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance : Module ℝ (SmoothPeriodic L) :=
  DFunLike.coe_injective.module ℝ
    { toFun := (DFunLike.coe : SmoothPeriodic L → ℝ → ℂ)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun r f ↦ by ext x; change (r : ℂ) * f x = r • f x; rw [Complex.real_smul])

instance : IsScalarTower ℝ ℂ (SmoothPeriodic L) where
  smul_assoc r c f := by
    ext x
    change ((r : ℂ) * c) * f x = (r : ℂ) * (c * f x)
    ring

/-! ### 2. $C^k$ seminorms and Fréchet topology -/

section Seminorms

/-- The $k$-th derivative supremum seminorm `f ↦ ⨆ x : ℝ, ‖iteratedDeriv k f x‖` on
`SmoothPeriodic L` (for `0 < L`). -/
noncomputable def derivSeminorm (hL : 0 < L) (k : ℕ) : Seminorm ℂ (SmoothPeriodic L) where
  toFun f := ⨆ x : ℝ, ‖iteratedDeriv k f x‖
  map_zero' := by
    have hpt : ∀ x : ℝ, ‖iteratedDeriv k (⇑(0 : SmoothPeriodic L)) x‖ = 0 := fun x ↦ by
      rw [coe_zero, iteratedDeriv_const_zero, norm_zero]
    simp_rw [hpt]
    exact ciSup_const
  add_le' f g := by
    have hbdd_f := bddAbove_range_norm_of_periodic hL (f.continuous_iteratedDeriv k)
      (f.iteratedDeriv_periodic k)
    have hbdd_g := bddAbove_range_norm_of_periodic hL (g.continuous_iteratedDeriv k)
      (g.iteratedDeriv_periodic k)
    refine ciSup_le fun x ↦ ?_
    have hadd : iteratedDeriv k (⇑(f + g)) x =
        iteratedDeriv k f x + iteratedDeriv k g x := by
      rw [coe_add]
      exact iteratedDeriv_add (f.smooth.contDiffAt.of_le (mod_cast le_top))
        (g.smooth.contDiffAt.of_le (mod_cast le_top))
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add (le_ciSup hbdd_f x) (le_ciSup hbdd_g x))
  neg' f := by
    congr 1; ext x
    have hneg : iteratedDeriv k (⇑(-f)) x = -iteratedDeriv k f x := by
      rw [coe_neg]
      exact iteratedDeriv_neg k f x
    rw [hneg, norm_neg]
  smul' c f := by
    have hsmul : ∀ x : ℝ, ‖iteratedDeriv k (⇑(c • f)) x‖ =
        ‖c‖ * ‖iteratedDeriv k f x‖ := fun x ↦ by
      have h : iteratedDeriv k (⇑(c • f)) x = c * iteratedDeriv k f x := by
        rw [coe_smul]
        exact iteratedDeriv_const_smul_field c (f := ⇑f) (n := k) (x := x)
      rw [h, norm_mul]
    simp_rw [hsmul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem derivSeminorm_apply (hL : 0 < L) (k : ℕ) (f : SmoothPeriodic L) :
    derivSeminorm hL k f = ⨆ x : ℝ, ‖iteratedDeriv k f x‖ := rfl

theorem norm_iteratedDeriv_le_derivSeminorm (hL : 0 < L) (k : ℕ) (f : SmoothPeriodic L) (x : ℝ) :
    ‖iteratedDeriv k f x‖ ≤ derivSeminorm hL k f := by
  rw [derivSeminorm_apply]
  exact le_ciSup (bddAbove_range_norm_of_periodic hL (f.continuous_iteratedDeriv k)
    (f.iteratedDeriv_periodic k)) x

theorem derivSeminorm_le_of_forall (hL : 0 < L) (k : ℕ) (f : SmoothPeriodic L) {C : ℝ}
    (h : ∀ x : ℝ, ‖iteratedDeriv k f x‖ ≤ C) :
    derivSeminorm hL k f ≤ C := by
  rw [derivSeminorm_apply]
  exact ciSup_le h

/-- The monotone $C^n$ seminorm family `p_n(f) = ∑_{j ≤ n} derivSeminorm hL j f`. -/
noncomputable def ckSeminorm (hL : 0 < L) : SeminormFamily ℂ (SmoothPeriodic L) ℕ :=
  fun n ↦ ∑ j ∈ Finset.range (n + 1), derivSeminorm hL j

theorem ckSeminorm_apply (hL : 0 < L) (n : ℕ) (f : SmoothPeriodic L) :
    ckSeminorm hL n f = ∑ j ∈ Finset.range (n + 1), derivSeminorm hL j f := by
  have hsum : ∀ (s : Finset ℕ), (∑ j ∈ s, derivSeminorm hL j) f =
      ∑ j ∈ s, derivSeminorm hL j f := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact hsum (Finset.range (n + 1))

theorem derivSeminorm_le_ckSeminorm (hL : 0 < L) {j n : ℕ} (hjn : j ≤ n) (f : SmoothPeriodic L) :
    derivSeminorm hL j f ≤ ckSeminorm hL n f := by
  rw [ckSeminorm_apply]
  exact Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

theorem monotone_ckSeminorm (hL : 0 < L) : Monotone (ckSeminorm hL) := by
  intro m n hmn f
  rw [ckSeminorm_apply, ckSeminorm_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hmn)) fun _ _ _ ↦ apply_nonneg _ _

/-- Canonical uniform space structure on `SmoothPeriodic L` generated by `ckSeminorm` when
`Fact (0 < L)`. -/
noncomputable instance instUniformSpace [hL : Fact (0 < L)] :
    UniformSpace (SmoothPeriodic L) :=
  (SeminormFamily.moduleFilterBasis (ckSeminorm hL.out)).toAddGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup [hL : Fact (0 < L)] :
    IsUniformAddGroup (SmoothPeriodic L) :=
  (SeminormFamily.moduleFilterBasis (ckSeminorm hL.out)).toAddGroupFilterBasis.isUniformAddGroup

theorem withSeminorms_ck [hL : Fact (0 < L)] :
    WithSeminorms (ckSeminorm hL.out) := ⟨rfl⟩

instance instContinuousSMul [hL : Fact (0 < L)] :
    ContinuousSMul ℂ (SmoothPeriodic L) :=
  withSeminorms_ck.continuousSMul

instance instContinuousSMulReal [hL : Fact (0 < L)] :
    ContinuousSMul ℝ (SmoothPeriodic L) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace [hL : Fact (0 < L)] :
    LocallyConvexSpace ℝ (SmoothPeriodic L) :=
  withSeminorms_ck.toLocallyConvexSpace

instance instT2Space [hL : Fact (0 < L)] : T2Space (SmoothPeriodic L) := by
  have _ : T1Space (SmoothPeriodic L) := (withSeminorms_ck (L := L)).T1_of_separating fun f hf ↦ by
    have hex : ∃ x : ℝ, f x ≠ 0 := by
      by_contra! hall
      exact hf (by ext x; exact hall x)
    obtain ⟨x, hx⟩ := hex
    refine ⟨0, ne_of_gt ?_⟩
    have h0 : 0 < ‖f x‖ := norm_pos_iff.mpr hx
    have hle : ‖f x‖ ≤ derivSeminorm hL.out 0 f := by
      simpa [iteratedDeriv_zero] using norm_iteratedDeriv_le_derivSeminorm hL.out 0 f x
    exact h0.trans_le (hle.trans (derivSeminorm_le_ckSeminorm hL.out le_rfl f))
  infer_instance

end Seminorms

/-! ### 3. Fourier modes and Fourier coefficient functionals -/

section Fourier

/-- The $m$-th smooth $L$-periodic Fourier mode $e_m(x) = \exp(2\pi i m x / L)$. -/
noncomputable def fourierMode (L : ℝ) (m : ℤ) : SmoothPeriodic L where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))
  smooth' := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : ℝ ↦ (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * (x : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have hfun : (fun x : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ))) =
        fun x : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * (x : ℂ)) := by
      ext x; congr 1; ring
    rw [hfun]
    exact Complex.contDiff_exp.comp hlin
  periodic' x := by
    dsimp only
    by_cases hL : L = 0
    · simp [hL]
    · have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
      have harg : 2 * Real.pi * Complex.I * (m : ℂ) * ((x + L : ℝ) : ℂ) / (L : ℂ) =
          2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ) +
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hLc]
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =]
theorem fourierMode_apply (L : ℝ) (m : ℤ) (x : ℝ) :
    fourierMode L m x = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ)) := rfl

theorem norm_fourierMode_apply (L : ℝ) (m : ℤ) (x : ℝ) :
    ‖fourierMode L m x‖ = 1 := by
  rw [fourierMode_apply]
  have harg : 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (m : ℝ) * x / L : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Explicit $k$-th derivative of `fourierMode L m`. -/
theorem iteratedDeriv_fourierMode (L : ℝ) (m : ℤ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fourierMode L m) x =
      (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x := by
  set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)
  have hfun : (⇑(fourierMode L m) : ℝ → ℂ) = fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) := by
    ext y; rw [fourierMode_apply]; congr 1; ring
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hderiv_fn : iteratedDeriv k (fourierMode L m) =
        fun y : ℝ ↦ c ^ k * Complex.exp (c * (y : ℂ)) := by
      ext y; rw [ih y, hfun]
    rw [hderiv_fn]
    have hd : HasDerivAt (fun y : ℝ ↦ c ^ k * Complex.exp (c * (y : ℂ)))
        (c ^ k * (Complex.exp (c * (x : ℂ)) * c)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      exact (h1.cexp).const_mul (c ^ k)
    rw [hd.deriv, hfun]
    ring

/-- Exact $k$-th derivative seminorm of `fourierMode L m`. -/
theorem derivSeminorm_fourierMode (hL : 0 < L) (m : ℤ) (k : ℕ) :
    derivSeminorm hL k (fourierMode L m) = (2 * Real.pi * |(m : ℝ)| / L) ^ k := by
  have hpt : ∀ x : ℝ, ‖iteratedDeriv k (fourierMode L m) x‖ =
      (2 * Real.pi * |(m : ℝ)| / L) ^ k := fun x ↦ by
    rw [iteratedDeriv_fourierMode, norm_mul, norm_pow, norm_fourierMode_apply, mul_one]
    congr 1
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hL]
  rw [derivSeminorm_apply]
  simp_rw [hpt]
  exact ciSup_const

/-- The $m$-th Fourier coefficient of `f : SmoothPeriodic L`:
`a_m(f) = L⁻¹ * ∫ x in 0..L, f x * exp(-2π i m x / L)`. -/
noncomputable def fourierCoeff (L : ℝ) (m : ℤ) (f : SmoothPeriodic L) : ℂ :=
  ((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x

theorem fourierCoeff_def (L : ℝ) (m : ℤ) (f : SmoothPeriodic L) :
    fourierCoeff L m f =
      ((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x := rfl

/-- Linearity of `fourierCoeff L m`. -/
noncomputable def fourierCoeffLM (L : ℝ) (m : ℤ) : SmoothPeriodic L →ₗ[ℂ] ℂ where
  toFun := fourierCoeff L m
  map_add' f g := by
    simp only [fourierCoeff_def]
    have hfun : (fun x : ℝ ↦ (f + g) x * fourierMode L (-m) x) =
        fun x : ℝ ↦ f x * fourierMode L (-m) x + g x * fourierMode L (-m) x := by
      ext x; change (f x + g x) * _ = _; ring
    have hf : IntervalIntegrable (fun x : ℝ ↦ f x * fourierMode L (-m) x) volume 0 L :=
      (f.continuous.mul (fourierMode L (-m)).continuous).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun x : ℝ ↦ g x * fourierMode L (-m) x) volume 0 L :=
      (g.continuous.mul (fourierMode L (-m)).continuous).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add hf hg, mul_add]
  map_smul' c f := by
    simp only [fourierCoeff_def, RingHom.id_apply, smul_eq_mul]
    have hfun : (fun x : ℝ ↦ (c • f) x * fourierMode L (-m) x) =
        fun x : ℝ ↦ c * (f x * fourierMode L (-m) x) := by
      ext x; change (c * f x) * _ = _; ring
    rw [hfun, intervalIntegral.integral_const_mul]
    ring

/-- Uniform supremum bound `‖fourierCoeff L m f‖ ≤ derivSeminorm hL 0 f`. -/
theorem norm_fourierCoeff_le (hL : 0 < L) (m : ℤ) (f : SmoothPeriodic L) :
    ‖fourierCoeff L m f‖ ≤ derivSeminorm hL 0 f := by
  rw [fourierCoeff_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL)]
  have hint : ‖∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x‖ ≤
      derivSeminorm hL 0 f * |L - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [norm_mul, norm_fourierMode_apply, mul_one]
    simpa [iteratedDeriv_zero] using norm_iteratedDeriv_le_derivSeminorm hL 0 f x
  rw [sub_zero, abs_of_pos hL] at hint
  calc L⁻¹ * ‖∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x‖
      ≤ L⁻¹ * (derivSeminorm hL 0 f * L) := mul_le_mul_of_nonneg_left hint (inv_pos.mpr hL).le
    _ = derivSeminorm hL 0 f := by field_simp [hL.ne']

/-- Continuous linear functional `fourierCoeffCLM L m : StrongDual ℂ (SmoothPeriodic L)`. -/
noncomputable def fourierCoeffCLM [hL : Fact (0 < L)] (m : ℤ) :
    StrongDual ℂ (SmoothPeriodic L) where
  toLinearMap := fourierCoeffLM L m
  cont := by
    refine (withSeminorms_ck (L := L)).continuous_normedSpace_rng ℂ (fourierCoeffLM L m)
      ⟨{0}, 1, fun f ↦ ?_⟩
    simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul]
    exact (norm_fourierCoeff_le hL.out m f).trans (derivSeminorm_le_ckSeminorm hL.out le_rfl f)

@[simp, grind =]
theorem fourierCoeffCLM_apply [hL : Fact (0 < L)] (m : ℤ) (f : SmoothPeriodic L) :
    fourierCoeffCLM (L := L) m f = fourierCoeff L m f := rfl

/-- Biorthogonality of `(fourierMode L, fourierCoeff L)`:
`fourierCoeff L i (fourierMode L j) = δ_{ij}`. -/
theorem fourierCoeff_fourierMode (hL : 0 < L) (i j : ℤ) :
    fourierCoeff L i (fourierMode L j) = if i = j then 1 else 0 := by
  rw [fourierCoeff_def]
  have hprod : ∀ x : ℝ, fourierMode L j x * fourierMode L (-i) x =
      fourierMode L (j - i) x := fun x ↦ by
    simp only [fourierMode_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hprod]
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, fourierMode_apply, Int.cast_zero, mul_zero, zero_mul, zero_div,
      Complex.exp_zero, intervalIntegral.integral_const, sub_zero, mul_one,
      Complex.real_smul, ↓reduceIte]
    norm_cast
    exact inv_mul_cancel₀ hL.ne'
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    set c : ℂ := 2 * Real.pi * Complex.I * ((j - i : ℤ) : ℂ) / (L : ℂ)
    have hc_ne : c ≠ 0 := by
      have hji : ((j - i : ℤ) : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (Ne.symm hij)
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hji) hLc
    have hfun : (fun x : ℝ ↦ fourierMode L (j - i) x) = fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by
      ext x; rw [fourierMode_apply]; congr 1; ring
    rw [hfun]
    have hantideriv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun y : ℝ ↦ c⁻¹ * Complex.exp (c * (y : ℂ)))
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      convert (h1.cexp).const_mul c⁻¹ using 1
      field_simp [hc_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hantideriv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hLval : Complex.exp (c * (L : ℂ)) = 1 := by
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have harg : c * (L : ℂ) = ((j - i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [c]; field_simp [hLc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (j - i)
    simp [hLval]

/-- Integration by parts for Fourier coefficients:
`fourierCoeff L m (deriv f) = (2π i m / L) * fourierCoeff L m f`. -/
theorem fourierCoeff_deriv (L : ℝ) (m : ℤ) (f : SmoothPeriodic L) :
    ((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, deriv f x * fourierMode L (-m) x =
      (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * fourierCoeff L m f := by
  set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt (⇑f) (deriv f x) x := fun x _ ↦
    (f.smooth.differentiable (by simp) x).hasDerivAt
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (⇑(fourierMode L (-m))) (-c * fourierMode L (-m) x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (-c) * (y : ℂ)) (-c) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
    have hfun : (⇑(fourierMode L (-m)) : ℝ → ℂ) =
        fun y : ℝ ↦ Complex.exp ((-c) * (y : ℂ)) := by
      ext y; rw [fourierMode_apply]; dsimp only [c]; push_cast; congr 1; ring
    rw [hfun]
    simpa [mul_comm] using h1.cexp
  have hu' : IntervalIntegrable (deriv f) volume 0 L :=
    (f.contDiff_iteratedDeriv 1).continuous.intervalIntegrable _ _ |> fun h ↦ by
      simpa [iteratedDeriv_one] using h
  have hv' : IntervalIntegrable (fun x : ℝ ↦ -c * fourierMode L (-m) x) volume 0 L :=
    (continuous_const.mul (fourierMode L (-m)).continuous).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbd : f L * fourierMode L (-m) L - f 0 * fourierMode L (-m) 0 = 0 := by
    have hfL : f L = f 0 := by simpa using f.periodic 0
    have heL : fourierMode L (-m) L = fourierMode L (-m) 0 := by
      simpa using (fourierMode L (-m)).periodic 0
    rw [hfL, heL, sub_self]
  rw [hbd, zero_sub] at hibp
  have h1 : ∫ x in (0 : ℝ)..L, f x * (-c * fourierMode L (-m) x) =
      (-c) * ∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  rw [h1] at hibp
  have h2 : ∫ x in (0 : ℝ)..L, deriv f x * fourierMode L (-m) x =
      c * ∫ x in (0 : ℝ)..L, f x * fourierMode L (-m) x := by
    have hneg := congr_arg Neg.neg hibp
    simpa [neg_neg, neg_mul] using hneg.symm
  rw [h2, fourierCoeff_def]
  ring

/-- Derivative of a `SmoothPeriodic L` function as a `SmoothPeriodic L` function. -/
noncomputable def derivFun (f : SmoothPeriodic L) : SmoothPeriodic L where
  toFun := deriv f
  smooth' := (contDiff_infty_iff_deriv.mp f.smooth).2
  periodic' := by
    simpa [iteratedDeriv_one] using f.iteratedDeriv_periodic 1

theorem fourierCoeff_derivFun_iter (L : ℝ) (m : ℤ) (k : ℕ) (f : SmoothPeriodic L) :
    ((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, iteratedDeriv k f x * fourierMode L (-m) x =
      (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierCoeff L m f := by
  induction k generalizing f with
  | zero => simp [iteratedDeriv_zero, fourierCoeff_def]
  | succ k ih =>
    have hstep : (fun x ↦ iteratedDeriv (k + 1) f x) =
        fun x ↦ iteratedDeriv k (derivFun f) x := by
      ext x
      rw [iteratedDeriv_succ']
      rfl
    simp_rw [hstep]
    rw [ih (derivFun f)]
    have hbase : fourierCoeff L m (derivFun f) =
        (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * fourierCoeff L m f :=
      fourierCoeff_deriv L m f
    rw [hbase]
    ring

/-- **Rapid decay of Fourier coefficients**: for every $k \in \mathbb{N}$ and $m \in \mathbb{Z}$,
$(2\pi |m| / L)^k \cdot |a_m(f)| \le \|f^{(k)}\|_\infty$. -/
theorem norm_fourierCoeff_mul_pow_le (hL : 0 < L) (m : ℤ) (k : ℕ) (f : SmoothPeriodic L) :
    (2 * Real.pi * |(m : ℝ)| / L) ^ k * ‖fourierCoeff L m f‖ ≤ derivSeminorm hL k f := by
  have hnorm_eq : ‖(2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierCoeff L m f‖ =
      (2 * Real.pi * |(m : ℝ)| / L) ^ k * ‖fourierCoeff L m f‖ := by
    rw [norm_mul, norm_pow]
    congr 2
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hL]
  rw [← hnorm_eq, ← fourierCoeff_derivFun_iter L m k f, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
  have hint : ‖∫ x in (0 : ℝ)..L, iteratedDeriv k f x * fourierMode L (-m) x‖ ≤
      derivSeminorm hL k f * |L - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [norm_mul, norm_fourierMode_apply, mul_one]
    exact norm_iteratedDeriv_le_derivSeminorm hL k f x
  rw [sub_zero, abs_of_pos hL] at hint
  calc L⁻¹ * ‖∫ x in (0 : ℝ)..L, iteratedDeriv k f x * fourierMode L (-m) x‖
      ≤ L⁻¹ * (derivSeminorm hL k f * L) := mul_le_mul_of_nonneg_left hint (inv_pos.mpr hL).le
    _ = derivSeminorm hL k f := by field_simp [hL.ne']

/-- Polynomial rapid decay bound: for every $k \in \mathbb{N}$ there is a constant $C_{L,k} > 0$
such that `‖fourierCoeff L m f‖ * (1 + |m|)^k ≤ C_{L,k} * ckSeminorm hL k f` for all `m : ℤ` and
`f : SmoothPeriodic L`. -/
theorem norm_fourierCoeff_mul_rapidWeight_le (hL : 0 < L) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SmoothPeriodic L) (m : ℤ),
      ‖fourierCoeff L m f‖ * rapidWeightInt m k ≤ C * ckSeminorm hL k f := by
  set α : ℝ := L / (2 * Real.pi)
  have hα_pos : 0 < α := by positivity
  set C : ℝ := 2 * (2 : ℝ) ^ k * max 1 (α ^ k)
  refine ⟨C, by positivity, fun f m ↦ ?_⟩
  have h1 : (1 + |(m : ℝ)|) ^ k ≤ (2 : ℝ) ^ k * (1 + |(m : ℝ)| ^ k) := by
    rcases le_total (1 : ℝ) |(m : ℝ)| with hm | hm
    · calc (1 + |(m : ℝ)|) ^ k ≤ (2 * |(m : ℝ)|) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * |(m : ℝ)| ^ k := mul_pow 2 _ k
        _ ≤ (2 : ℝ) ^ k * (1 + |(m : ℝ)| ^ k) := by gcongr; linarith
    · calc (1 + |(m : ℝ)|) ^ k ≤ (2 : ℝ) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ k * (1 + |(m : ℝ)| ^ k) := by
            gcongr; linarith [pow_nonneg (abs_nonneg (m : ℝ)) k]
  have h0_bound : ‖fourierCoeff L m f‖ ≤ ckSeminorm hL k f :=
    (norm_fourierCoeff_le hL m f).trans (derivSeminorm_le_ckSeminorm hL (Nat.zero_le k) f)
  have hk_bound : |(m : ℝ)| ^ k * ‖fourierCoeff L m f‖ ≤ α ^ k * ckSeminorm hL k f := by
    have hraw := norm_fourierCoeff_mul_pow_le hL m k f
    have hle_ck := hraw.trans (derivSeminorm_le_ckSeminorm hL le_rfl f)
    have hmul : |(m : ℝ)| ^ k * ‖fourierCoeff L m f‖ =
        α ^ k * ((2 * Real.pi * |(m : ℝ)| / L) ^ k * ‖fourierCoeff L m f‖) := by
      rw [← mul_assoc, ← mul_pow]
      congr 2
      dsimp only [α]
      field_simp [hL.ne', Real.pi_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hle_ck (pow_nonneg hα_pos.le k)
  rw [rapidWeightInt_def]
  calc ‖fourierCoeff L m f‖ * (1 + |(m : ℝ)|) ^ k
      ≤ ‖fourierCoeff L m f‖ * ((2 : ℝ) ^ k * (1 + |(m : ℝ)| ^ k)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖fourierCoeff L m f‖ + |(m : ℝ)| ^ k * ‖fourierCoeff L m f‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (ckSeminorm hL k f + α ^ k * ckSeminorm hL k f) := by gcongr
    _ = (2 : ℝ) ^ k * (1 + α ^ k) * ckSeminorm hL k f := by ring
    _ ≤ (2 : ℝ) ^ k * (2 * max 1 (α ^ k)) * ckSeminorm hL k f := by
        have hsum : 1 + α ^ k ≤ 2 * max 1 (α ^ k) := by
          linarith [le_max_left 1 (α ^ k), le_max_right 1 (α ^ k)]
        gcongr
    _ = C * ckSeminorm hL k f := by dsimp only [C]; ring

/-- Summability of `(1 + |m|)^(-2)` over `m : ℤ`. -/
theorem summable_inv_one_add_abs_sq : Summable (fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun n ↦ ?_
    push_cast; ring_nf
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n ↦ ?_
    simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- Summability of `‖fourierCoeff L m f‖ * rapidWeightInt m k` for every `k : ℕ`, with an explicit
seminorm bound `∑' m, ‖a_m(f)‖ (1+|m|)^k ≤ C' * ckSeminorm hL (k+2) f`. -/
theorem summable_fourierCoeff_rapidWeight (hL : 0 < L) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SmoothPeriodic L,
      Summable (fun m : ℤ ↦ ‖fourierCoeff L m f‖ * rapidWeightInt m k) ∧
      ∑' m : ℤ, ‖fourierCoeff L m f‖ * rapidWeightInt m k ≤ C * ckSeminorm hL (k + 2) f := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_fourierCoeff_mul_rapidWeight_le hL (k + 2)
  set S := ∑' m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹
  have hS_pos : 0 < S :=
    summable_inv_one_add_abs_sq.tsum_pos (fun m ↦ by positivity) 0 (by norm_num)
  refine ⟨C₀ * S, mul_pos hC₀_pos hS_pos, fun f ↦ ?_⟩
  have hdom : ∀ m : ℤ, ‖fourierCoeff L m f‖ * rapidWeightInt m k ≤
      (C₀ * ckSeminorm hL (k + 2) f) * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := fun m ↦ by
    have hpos2 : 0 < (1 + |(m : ℝ)|) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos2]
    have hpow : rapidWeightInt m k * (1 + |(m : ℝ)|) ^ 2 = rapidWeightInt m (k + 2) := by
      rw [rapidWeightInt_add, rapidWeightInt_def]
      rfl
    calc (‖fourierCoeff L m f‖ * rapidWeightInt m k) * (1 + |(m : ℝ)|) ^ 2
        = ‖fourierCoeff L m f‖ * (rapidWeightInt m k * (1 + |(m : ℝ)|) ^ 2) := by ring
      _ = ‖fourierCoeff L m f‖ * rapidWeightInt m (k + 2) := by rw [hpow]
      _ ≤ C₀ * ckSeminorm hL (k + 2) f := hC₀ f m
  have hsum : Summable (fun m : ℤ ↦ ‖fourierCoeff L m f‖ * rapidWeightInt m k) :=
    (summable_inv_one_add_abs_sq.mul_left (C₀ * ckSeminorm hL (k + 2) f)).of_nonneg_of_le
      (fun m ↦ mul_nonneg (norm_nonneg _) (rapidWeightInt_pos m k).le) hdom
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℤ, ‖fourierCoeff L m f‖ * rapidWeightInt m k
      ≤ ∑' m : ℤ, (C₀ * ckSeminorm hL (k + 2) f) * ((1 + |(m : ℝ)|) ^ 2)⁻¹ :=
        hsum.tsum_le_tsum hdom (summable_inv_one_add_abs_sq.mul_left _)
    _ = (C₀ * ckSeminorm hL (k + 2) f) * S := tsum_mul_left
    _ = (C₀ * S) * ckSeminorm hL (k + 2) f := by ring

/-- The Fourier coefficient sequence of `f : SmoothPeriodic L` lies in `RapidSeqInt`. -/
noncomputable def toRapidSeqInt [hL : Fact (0 < L)] : SmoothPeriodic L →L[ℂ] RapidSeqInt :=
  let toLin : SmoothPeriodic L →ₗ[ℂ] RapidSeqInt :=
    { toFun := fun f ↦ ⟨fun m ↦ fourierCoeff L m f,
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mpr fun k ↦ by
          obtain ⟨_, _, h⟩ := summable_fourierCoeff_rapidWeight hL.out k
          simpa [Real.rpow_one] using (h f).1⟩
      map_add' := fun f g ↦ KotheSeqSpace.ext_of_forall fun m ↦ (fourierCoeffLM L m).map_add f g
      map_smul' := fun c f ↦ KotheSeqSpace.ext_of_forall fun m ↦ (fourierCoeffLM L m).map_smul c f }
  { toLinearMap := toLin
    cont := (withSeminorms_ck (L := L)).continuous_of_isBounded
      (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1) toLin fun k ↦ by
        obtain ⟨C, hC_pos, hC⟩ := summable_fourierCoeff_rapidWeight hL.out k
        refine ⟨{k + 2}, ⟨C, hC_pos.le⟩, fun f ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton]
        change KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k (toLin f) ≤
          C * ckSeminorm hL.out (k + 2) f
        rw [KotheSeqSpace.seminorm_eq_tsum (le_refl (1 : ℝ))]
        simpa [toLin, Real.rpow_one] using (hC f).2 }

@[simp, grind =]
theorem toRapidSeqInt_apply [hL : Fact (0 < L)] (f : SmoothPeriodic L) (m : ℤ) :
    toRapidSeqInt (L := L) f m = fourierCoeff L m f := rfl

/-! ### 4. Fourier synthesis `RapidSeqInt →L[ℂ] SmoothPeriodic L` -/

private lemma hasDerivAt_tsum_fourierSeries (hL : 0 < L) (c : RapidSeqInt) (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' m : ℤ,
        c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m y)
      (∑' m : ℤ,
        c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ (k + 1) * fourierMode L m x) x := by
  set α : ℝ := 2 * Real.pi / L
  have hα_pos : 0 < α := by positivity
  have hbound : ∀ (n : ℕ) (m : ℤ) (y : ℝ),
      ‖c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ n * fourierMode L m y‖ ≤
        α ^ n * (‖c m‖ * rapidWeightInt m n) := fun n m y ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_fourierMode_apply, mul_one]
    have hc_norm : ‖2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)‖ = α * |(m : ℝ)| := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hL]
      dsimp only [α]; ring
    rw [hc_norm, mul_pow, rapidWeightInt_def]
    have hm_le : |(m : ℝ)| ^ n ≤ (1 + |(m : ℝ)|) ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
    calc ‖c m‖ * (α ^ n * |(m : ℝ)| ^ n)
        = α ^ n * (‖c m‖ * |(m : ℝ)| ^ n) := by ring
      _ ≤ α ^ n * (‖c m‖ * (1 + |(m : ℝ)|) ^ n) := by gcongr
  have hsum_k : Summable (fun m : ℤ ↦
      c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x) := by
    have hc_k : Summable (fun m : ℤ ↦ ‖c m‖ * rapidWeightInt m k) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp c.mem k
    exact Summable.of_norm_bounded (hc_k.mul_left (α ^ k)) (fun m ↦ hbound k m x)
  have hsum_k1 : Summable (fun m : ℤ ↦ α ^ (k + 1) * (‖c m‖ * rapidWeightInt m (k + 1))) := by
    have hc_k1 : Summable (fun m : ℤ ↦ ‖c m‖ * rapidWeightInt m (k + 1)) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp c.mem (k + 1)
    exact hc_k1.mul_left (α ^ (k + 1))
  refine hasDerivAt_tsum_of_isPreconnected
    (u := fun m : ℤ ↦ α ^ (k + 1) * (‖c m‖ * rapidWeightInt m (k + 1)))
    (t := Set.univ) hsum_k1 isOpen_univ isPreconnected_univ
    (fun m y _ ↦ ?_) (fun m y _ ↦ hbound (k + 1) m y) (Set.mem_univ x) hsum_k (Set.mem_univ x)
  have hd_mode : HasDerivAt (fun y : ℝ ↦ fourierMode L m y)
      ((2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) * fourierMode L m y) y := by
    set w : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)
    have hfun : (fun z : ℝ ↦ fourierMode L m z) = fun z : ℝ ↦ Complex.exp (w * (z : ℂ)) := by
      ext z; rw [fourierMode_apply]; dsimp only [w]; congr 1; ring
    rw [hfun]
    have h1 : HasDerivAt (fun z : ℝ ↦ w * (z : ℂ)) w y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul w
    convert h1.cexp using 1
    rw [congr_fun hfun y]
    ring
  convert hd_mode.const_mul (c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k) using 1
  ring

private lemma iteratedDeriv_tsum_fourierSeries (hL : 0 < L) (c : RapidSeqInt) (k : ℕ) :
    iteratedDeriv k (fun y : ℝ ↦ ∑' m : ℤ, c m * fourierMode L m y) =
      fun y : ℝ ↦ ∑' m : ℤ,
        c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m y := by
  induction k with
  | zero =>
    ext y; simp [iteratedDeriv_zero]
  | succ k ih =>
    ext y
    rw [iteratedDeriv_succ, ih]
    exact (hasDerivAt_tsum_fourierSeries hL c k y).deriv

/-- Smoothness of the Fourier series `y ↦ ∑' m, c m * e_m(y)` for `c : RapidSeqInt`. -/
theorem contDiff_tsum_fourierSeries (hL : 0 < L) (c : RapidSeqInt) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ ∑' m : ℤ, c m * fourierMode L m y) := by
  refine contDiff_top_of_forall_differentiable_iteratedDeriv fun k ↦ ?_
  rw [iteratedDeriv_tsum_fourierSeries hL c k]
  exact fun y ↦ (hasDerivAt_tsum_fourierSeries hL c k y).differentiableAt

/-- Fourier synthesis map `RapidSeqInt → SmoothPeriodic L`, sending `c ↦ ∑' m, c m * e_m`. -/
noncomputable def ofRapidSeqIntFun (hL : 0 < L) (c : RapidSeqInt) : SmoothPeriodic L where
  toFun y := ∑' m : ℤ, c m * fourierMode L m y
  smooth' := contDiff_tsum_fourierSeries hL c
  periodic' y := by
    dsimp only
    congr 1; funext m
    rw [(fourierMode L m).periodic y]

@[simp, grind =]
theorem ofRapidSeqIntFun_apply (hL : 0 < L) (c : RapidSeqInt) (y : ℝ) :
    ofRapidSeqIntFun hL c y = ∑' m : ℤ, c m * fourierMode L m y := rfl

/-- Seminorm bound on Fourier synthesis: `derivSeminorm hL k (ofRapidSeqIntFun hL c)` is bounded
by `(2π / L)^k * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k c`. -/
theorem derivSeminorm_ofRapidSeqIntFun_le (hL : 0 < L) (k : ℕ) (c : RapidSeqInt) :
    derivSeminorm hL k (ofRapidSeqIntFun hL c) ≤
      (2 * Real.pi / L) ^ k * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k c := by
  set α : ℝ := 2 * Real.pi / L
  have hα_pos : 0 < α := by positivity
  refine derivSeminorm_le_of_forall hL k _ fun x ↦ ?_
  have hcoe : (⇑(ofRapidSeqIntFun hL c) : ℝ → ℂ) =
      fun y : ℝ ↦ ∑' m : ℤ, c m * fourierMode L m y := rfl
  rw [hcoe, iteratedDeriv_tsum_fourierSeries hL c k]
  have hbound : ∀ m : ℤ,
      ‖c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x‖ ≤
        α ^ k * (‖c m‖ * rapidWeightInt m k) := fun m ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_fourierMode_apply, mul_one]
    have hc_norm : ‖2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)‖ = α * |(m : ℝ)| := by
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hL]
      dsimp only [α]; ring
    rw [hc_norm, mul_pow, rapidWeightInt_def]
    have hm_le : |(m : ℝ)| ^ k ≤ (1 + |(m : ℝ)|) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
    calc ‖c m‖ * (α ^ k * |(m : ℝ)| ^ k)
        = α ^ k * (‖c m‖ * |(m : ℝ)| ^ k) := by ring
      _ ≤ α ^ k * (‖c m‖ * (1 + |(m : ℝ)|) ^ k) := by gcongr
  have hc_k : Summable (fun m : ℤ ↦ ‖c m‖ * rapidWeightInt m k) := by
    simpa [Real.rpow_one] using
      (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp c.mem k
  have hsum_norm : Summable (fun m : ℤ ↦
      ‖c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x‖) :=
    (hc_k.mul_left (α ^ k)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have hsem_eq : KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k c =
      ∑' m : ℤ, ‖c m‖ * rapidWeightInt m k := by
    rw [KotheSeqSpace.seminorm_eq_tsum (le_refl (1 : ℝ))]; simp
  calc ‖∑' m : ℤ, c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x‖
      ≤ ∑' m : ℤ, ‖c m * (2 * Real.pi * Complex.I * (m : ℂ) / (L : ℂ)) ^ k * fourierMode L m x‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℤ, α ^ k * (‖c m‖ * rapidWeightInt m k) :=
        hsum_norm.tsum_le_tsum hbound (hc_k.mul_left (α ^ k))
    _ = α ^ k * ∑' m : ℤ, ‖c m‖ * rapidWeightInt m k := tsum_mul_left
    _ = α ^ k * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 k c := by rw [hsem_eq]

/-- Fourier synthesis as a continuous linear map `RapidSeqInt →L[ℂ] SmoothPeriodic L`. -/
noncomputable def ofRapidSeqInt [hL : Fact (0 < L)] : RapidSeqInt →L[ℂ] SmoothPeriodic L :=
  let toLin : RapidSeqInt →ₗ[ℂ] SmoothPeriodic L :=
    { toFun := ofRapidSeqIntFun hL.out
      map_add' := fun c d ↦ by
        ext x
        change (∑' m : ℤ, (c m + d m) * fourierMode L m x) =
          (∑' m : ℤ, c m * fourierMode L m x) + ∑' m : ℤ, d m * fourierMode L m x
        have hsum_c : Summable (fun m : ℤ ↦ c m * fourierMode L m x) := by
          have hc0 : Summable (fun m : ℤ ↦ ‖c m‖ * rapidWeightInt m 0) := by
            simpa [Real.rpow_one] using
              (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp c.mem 0
          exact Summable.of_norm_bounded hc0 fun m ↦ by
            rw [norm_mul, norm_fourierMode_apply, mul_one, rapidWeightInt_zero, mul_one]
        have hsum_d : Summable (fun m : ℤ ↦ d m * fourierMode L m x) := by
          have hd0 : Summable (fun m : ℤ ↦ ‖d m‖ * rapidWeightInt m 0) := by
            simpa [Real.rpow_one] using
              (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp d.mem 0
          exact Summable.of_norm_bounded hd0 fun m ↦ by
            rw [norm_mul, norm_fourierMode_apply, mul_one, rapidWeightInt_zero, mul_one]
        simp_rw [add_mul]
        exact hsum_c.tsum_add hsum_d
      map_smul' := fun a c ↦ by
        ext x
        change (∑' m : ℤ, (a * c m) * fourierMode L m x) =
          a * ∑' m : ℤ, c m * fourierMode L m x
        simp_rw [mul_assoc, tsum_mul_left] }
  { toLinearMap := toLin
    cont := (KotheSeqSpace.withSeminorms ℂ rapidWeightInt 1).continuous_of_isBounded
      (withSeminorms_ck (L := L)) toLin fun n ↦ by
        have hLpos : 0 < L := hL.out
        set C : ℝ := ∑ j ∈ Finset.range (n + 1), (2 * Real.pi / L) ^ j
        have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
        refine ⟨{n}, ⟨C, hC_nonneg⟩, fun c ↦ ?_⟩
        simp only [Seminorm.comp_apply, Finset.sup_singleton]
        change ckSeminorm hL.out n (ofRapidSeqIntFun hL.out c) ≤
          C * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 n c
        rw [ckSeminorm_apply]
        calc ∑ j ∈ Finset.range (n + 1), derivSeminorm hL.out j (ofRapidSeqIntFun hL.out c)
            ≤ ∑ j ∈ Finset.range (n + 1),
                (2 * Real.pi / L) ^ j * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 j c :=
              Finset.sum_le_sum fun j _ ↦ derivSeminorm_ofRapidSeqIntFun_le hL.out j c
          _ ≤ ∑ j ∈ Finset.range (n + 1),
                (2 * Real.pi / L) ^ j * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 n c := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact mul_le_mul_of_nonneg_left
                (KotheSeqSpace.monotone_seminorm (𝕜 := ℂ) (A := rapidWeightInt) (p := 1) hjn c)
                (by positivity)
          _ = C * KotheSeqSpace.seminorm ℂ rapidWeightInt 1 n c := by
              rw [← Finset.sum_mul] }

@[simp, grind =]
theorem ofRapidSeqInt_apply [hL : Fact (0 < L)] (c : RapidSeqInt) (x : ℝ) :
    ofRapidSeqInt (L := L) c x = ∑' m : ℤ, c m * fourierMode L m x := rfl

/-- Left-inverse identity: `toRapidSeqInt (ofRapidSeqInt c) = c`. -/
theorem toRapidSeqInt_ofRapidSeqInt [hL : Fact (0 < L)] (c : RapidSeqInt) :
    toRapidSeqInt (L := L) (ofRapidSeqInt (L := L) c) = c := by
  ext m
  rw [toRapidSeqInt_apply, fourierCoeff_def]
  have hsum : ∀ x : ℝ, (ofRapidSeqInt (L := L) c) x * fourierMode L (-m) x =
      ∑' k : ℤ, c k * (fourierMode L k x * fourierMode L (-m) x) := fun x ↦ by
    rw [ofRapidSeqInt_apply, ← tsum_mul_right]
    congr 1; ext k; ring
  simp_rw [hsum]
  have hdom : Summable (fun k : ℤ ↦ ‖c k‖) := by
    have hc0 : Summable (fun k : ℤ ↦ ‖c k‖ * rapidWeightInt k 0) := by
      simpa [Real.rpow_one] using
        (KotheSeqSpace.isKotheSeq_of_one_le_iff (le_refl (1 : ℝ))).mp c.mem 0
    simpa [rapidWeightInt_zero] using hc0
  have hswap : ∫ x in (0 : ℝ)..L, ∑' k : ℤ, c k * (fourierMode L k x * fourierMode L (-m) x) =
      ∑' k : ℤ, ∫ x in (0 : ℝ)..L, c k * (fourierMode L k x * fourierMode L (-m) x) := by
    simp_rw [intervalIntegral.integral_of_le hL.out.le]
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm
      (μ := volume.restrict (Set.Ioc 0 L))
      (F := fun k x ↦ c k * (fourierMode L k x * fourierMode L (-m) x)) ?_ ?_).symm
    · intro k
      exact (continuous_const.mul
        ((fourierMode L k).continuous.mul (fourierMode L (-m)).continuous)).integrableOn_Ioc
    · refine (hdom.mul_right L).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hconst : (fun x : ℝ ↦ ‖c k * (fourierMode L k x * fourierMode L (-m) x)‖) =
          fun _ ↦ ‖c k‖ := by
        ext x
        rw [norm_mul, norm_mul, norm_fourierMode_apply, norm_fourierMode_apply, mul_one, mul_one]
      rw [hconst, setIntegral_const, Real.volume_real_Ioc_of_le hL.out.le, sub_zero,
        smul_eq_mul, mul_comm]
  rw [hswap, ← tsum_mul_left]
  have hterm : ∀ k : ℤ,
      ((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, c k * (fourierMode L k x * fourierMode L (-m) x) =
        if k = m then c m else 0 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul]
    have hbio := fourierCoeff_fourierMode hL.out m k
    rw [fourierCoeff_def] at hbio
    calc ((L⁻¹ : ℝ) : ℂ) *
            (c k * ∫ x in (0 : ℝ)..L, fourierMode L k x * fourierMode L (-m) x)
        = c k * (((L⁻¹ : ℝ) : ℂ) *
            ∫ x in (0 : ℝ)..L, fourierMode L k x * fourierMode L (-m) x) := by ring
      _ = c k * (if m = k then 1 else 0) := by rw [hbio]
      _ = if k = m then c m else 0 := by
          by_cases hkm : k = m
          · subst hkm; simp
          · simp [hkm, Ne.symm hkm]
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- Right-inverse identity: every `f : SmoothPeriodic L` equals its Fourier series
`ofRapidSeqInt (toRapidSeqInt f) = f`. -/
theorem ofRapidSeqInt_toRapidSeqInt [hL : Fact (0 < L)] (f : SmoothPeriodic L) :
    ofRapidSeqInt (L := L) (toRapidSeqInt (L := L) f) = f := by
  set g : SmoothPeriodic L := ofRapidSeqInt (L := L) (toRapidSeqInt (L := L) f) - f
  have hcoeff_zero : ∀ m : ℤ, fourierCoeff L m g = 0 := fun m ↦ by
    have h1 := toRapidSeqInt_ofRapidSeqInt (L := L) (toRapidSeqInt (L := L) f)
    have h2 : toRapidSeqInt (L := L) g = 0 := by
      dsimp only [g]
      rw [map_sub, h1, sub_self]
    exact congr_arg (fun c : RapidSeqInt ↦ c m) h2
  let gC : C(AddCircle L, ℂ) :=
    ⟨g.periodic.lift, by
      change Continuous (g.periodic.lift : AddCircle L → ℂ)
      rw [isQuotientMap_quotient_mk'.continuous_iff]
      exact g.continuous⟩
  have hgC_zero : ∀ m : ℤ, _root_.fourierCoeff gC m = 0 := fun m ↦ by
    rw [_root_.fourierCoeff_eq_intervalIntegral gC m 0, zero_add]
    have hfun : ∀ x : ℝ, (_root_.fourier (-m) (x : AddCircle L)) • gC (x : AddCircle L) =
        g x * fourierMode L (-m) x := fun x ↦ by
      rw [smul_eq_mul, mul_comm, _root_.fourier_coe_apply, fourierMode_apply]
      have hlift : gC (x : AddCircle L) = g x := g.periodic.lift_coe x
      rw [hlift]
    simp_rw [hfun]
    have h0 := hcoeff_zero m
    rw [fourierCoeff_def] at h0
    simpa [one_div, Complex.real_smul] using h0
  have hgC_eq : gC = 0 :=
    ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero gC hgC_zero
  have hg_zero : g = 0 := by
    ext x
    have hx := congr_arg (fun u : C(AddCircle L, ℂ) ↦ u (x : AddCircle L)) hgC_eq
    change g x = 0
    simpa [gC, g.periodic.lift_coe x] using hx
  exact sub_eq_zero.mp hg_zero

/-- **Canonical topological linear isomorphism**
`C^∞(ℝ / Lℤ, ℂ) ≃L[ℂ] s(ℤ)` sending a smooth `L`-periodic function to its sequence of Fourier
coefficients (`fourierCoeffEquiv`). -/
noncomputable def fourierCoeffEquiv [hL : Fact (0 < L)] : SmoothPeriodic L ≃L[ℂ] RapidSeqInt where
  toLinearEquiv := LinearEquiv.ofLinearMap (toRapidSeqInt (L := L)).toLinearMap
    (ofRapidSeqInt (L := L)).toLinearMap
    (by ext c m; exact congr_arg (fun s : RapidSeqInt ↦ s m) (toRapidSeqInt_ofRapidSeqInt c))
    (by
      ext f x
      exact congr_arg (fun u : SmoothPeriodic L ↦ u x) (ofRapidSeqInt_toRapidSeqInt f))
  continuous_toFun := (toRapidSeqInt (L := L)).continuous
  continuous_invFun := (ofRapidSeqInt (L := L)).continuous

@[simp, grind =]
theorem fourierCoeffEquiv_apply [hL : Fact (0 < L)] (f : SmoothPeriodic L) (m : ℤ) :
    fourierCoeffEquiv (L := L) f m = fourierCoeff L m f := rfl

@[simp, grind =]
theorem fourierCoeffEquiv_symm_apply [hL : Fact (0 < L)] (c : RapidSeqInt) (x : ℝ) :
    (fourierCoeffEquiv (L := L)).symm c x = ∑' m : ℤ, c m * fourierMode L m x := rfl

@[simp, grind =]
theorem fourierCoeffEquiv_symm_basis [hL : Fact (0 < L)] (m : ℤ) :
    (fourierCoeffEquiv (L := L)).symm (rapidSeqIntBasis m) = fourierMode L m := by
  ext x
  change ((fourierCoeffEquiv (L := L)).symm (rapidSeqIntBasis m)) x = fourierMode L m x
  rw [fourierCoeffEquiv_symm_apply]
  have hterm : ∀ k : ℤ, rapidSeqIntBasis m k * fourierMode L k x =
      if k = m then fourierMode L m x else 0 := fun k ↦ by
    rw [rapidSeqIntBasis_apply]
    split_ifs with hkm
    · subst hkm; simp
    · simp
  simp_rw [hterm]
  rw [tsum_ite_eq]

/-- `SmoothPeriodic L` is a complete uniform space (transported from `RapidSeqInt`). -/
instance instCompleteSpace [hL : Fact (0 < L)] : CompleteSpace (SmoothPeriodic L) := by
  let e : SmoothPeriodic L ≃ₜ RapidSeqInt := (fourierCoeffEquiv (L := L)).toHomeomorph
  have huc : UniformContinuous e :=
    uniformContinuous_of_continuousAt_zero
      (fourierCoeffEquiv (L := L)).toLinearMap.toAddMonoidHom
      (fourierCoeffEquiv (L := L)).continuous.continuousAt
  have huc_inv : UniformContinuous e.symm :=
    uniformContinuous_of_continuousAt_zero
      (fourierCoeffEquiv (L := L)).symm.toLinearMap.toAddMonoidHom
      (fourierCoeffEquiv (L := L)).symm.continuous.continuousAt
  let eu : SmoothPeriodic L ≃ᵤ RapidSeqInt :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := huc
      uniformContinuous_invFun := huc_inv }
  exact (completeSpace_congr eu.isUniformEmbedding).mpr inferInstance

/-- `SmoothPeriodic L` is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpace [hL : Fact (0 < L)] : IsFrechetSpace ℂ (SmoothPeriodic L) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms_ck (L := L))

/-- **Absolute Schauder basis of `SmoothPeriodic L`**:
the Fourier modes `(fourierMode L m)_{m ∈ ℤ}` with coordinate functionals
`(fourierCoeffCLM L m)_{m ∈ ℤ}` form an absolute Schauder basis of `C^∞(ℝ / Lℤ, ℂ)`. -/
theorem isAbsoluteBasis_fourierMode [hL : Fact (0 < L)] :
    IsAbsoluteBasis (fourierMode L) (fourierCoeffCLM (L := L)) := by
  have h := isAbsoluteBasis_rapidSeqInt.map_equiv (fourierCoeffEquiv (L := L)).symm
  have h1 : (fun m : ℤ ↦ (fourierCoeffEquiv (L := L)).symm (rapidSeqIntBasis m)) =
      fourierMode L := funext fun m ↦ fourierCoeffEquiv_symm_basis m
  have h2 : (fun m : ℤ ↦ (rapidSeqIntCoord m).comp
      (fourierCoeffEquiv (L := L)).symm.symm.toContinuousLinearMap) =
      fourierCoeffCLM (L := L) := by
    funext m; ext f; rfl
  rwa [h1, h2] at h

/-- **Unconditional Schauder basis of the strong dual `StrongDual ℂ (SmoothPeriodic L)`**:
the Fourier coefficient functionals `(fourierCoeffCLM L m)_{m ∈ ℤ}` form an unconditional Schauder
basis of `StrongDual ℂ (SmoothPeriodic L)` equipped with the strong topology. -/
theorem isUnconditionalBasis_strongDual_fourierCoeff [hL : Fact (0 < L)] :
    IsUnconditionalBasis (fourierCoeffCLM (L := L))
      (fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (fourierMode L m)) := by
  have h := isUnconditionalBasis_strongDual_rapidSeqInt.map_equiv
    (strongDualEquivOfEquiv (fourierCoeffEquiv (L := L)))
  have h1 : (fun m : ℤ ↦ strongDualEquivOfEquiv (fourierCoeffEquiv (L := L)) (rapidSeqIntCoord m)) =
      fourierCoeffCLM (L := L) := by
    funext m; ext f; rfl
  have h2 : (fun m : ℤ ↦ (evalStrongDualCLM (𝕜 := ℂ) (rapidSeqIntBasis m)).comp
      (strongDualEquivOfEquiv (fourierCoeffEquiv (L := L))).symm.toContinuousLinearMap) =
      fun m ↦ evalStrongDualCLM (𝕜 := ℂ) (fourierMode L m) := by
    funext m; ext φ
    change φ ((fourierCoeffEquiv (L := L)).symm (rapidSeqIntBasis m)) = φ (fourierMode L m)
    rw [fourierCoeffEquiv_symm_basis m]
  rwa [h1, h2] at h

end Fourier

end SmoothPeriodic

end PeriodicSchauder.Monogenic
