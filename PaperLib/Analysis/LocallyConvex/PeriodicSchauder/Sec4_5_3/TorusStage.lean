/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Torus-Product Exponentially Decaying Schwartz Spaces and Twisted Periodic Smooth Stages

This module builds the finite-dimensional smooth torus-times-line stages that generate the
Bruhat–Schwartz spaces $\mathcal{S}_E(G)$, $\mathcal{S}_I(G)$, $\mathcal{S}(G)$, and
$\mathcal{S}(G/\gamma^{\mathbb{Z}})$ on any $\mathbb{R}_{>0}$-modulated locally compact abelian
group $G \simeq_t G_1 \times \mathbb{R}$:

1. **Stage space `TorusExpSchwartz d I`** ($d \in \mathbb{N}$, $I \subseteq \mathbb{R}$):
   smooth functions $F : (\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R} \to \mathbb{C}$ that
   are $\mathbb{Z}^d$-periodic in the first variable and satisfy
   $$\sup_{x \in \mathbb{R}^d,\, t \in \mathbb{R}} e^{\sigma t} (1 + |t|)^k
     \|D^n F(x, t)\| < \infty \qquad (\forall \sigma \in I,\; k, n \in \mathbb{N}),$$
   endowed with its natural Fréchet/locally convex topology via `WithSeminorms`.
   In particular:
   - `TorusExpSchwartz d Set.univ` is the entire exponential-decay stage
     $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R})$;
   - `TorusExpSchwartz d {0}` is the classical Schwartz stage
     $\mathcal{S}(\mathbb{T}^d \times \mathbb{R})$.
2. **Twisted periodic stage `TorusPeriodicSmooth d θ a`** ($a > 0$, $\theta \in \mathbb{R}^d$):
   smooth functions $H : (\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R} \to \mathbb{C}$
   periodic under $\mathbb{Z}^d \times \{0\}$ and under the twisted shift
   $(x, t) \mapsto (x + \theta, t + a)$, with the $C^\infty$ Fréchet seminorms
   $\sup_{x, t} \|D^n H(x, t)\|$.
3. **Stage operators**: inclusions `inclCLM`, translations `translateCLM`, twisted difference
   operators `diffOpCLM`, and coordinate reindexing maps `compIndexCLM` on both
   `TorusExpSchwartz` and `TorusPeriodicSmooth`.

## Main declarations

* `TorusExpSchwartz`, `TorusExpSchwartz.seminorm`, `TorusExpSchwartz.withSeminorms`
* `TorusExpSchwartz.inclCLM`, `TorusExpSchwartz.translateCLM`, `TorusExpSchwartz.diffOpCLM`,
  `TorusExpSchwartz.compIndexCLM`
* `TorusPeriodicSmooth`, `TorusPeriodicSmooth.seminorm`, `TorusPeriodicSmooth.withSeminorms`,
  `TorusPeriodicSmooth.compIndexCLM`

## Source correspondence

* Section 4.5.1, Appendix D.1.7, and Corollary 4.5.3.1 (smooth torus-times-line stages):
  exponentially decaying Schwartz stages, twisted periodic smooth stages, and stage operators.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

/-! ### 1. Elementary analytic bounds, open-set `contDiffOn_tsum`, and partition of unity -/

section Helpers

/-- Elementary Peetre inequality on $\mathbb{R}$: $1 + |t| \le (1 + |a|)(1 + |t + a|)$. -/
theorem one_add_abs_le_mul_shift (t a : ℝ) : 1 + |t| ≤ (1 + |a|) * (1 + |t + a|) := by
  have h1 : |t| ≤ |t + a| + |a| := by
    have := abs_add_le (t + a) (-a)
    simpa using this
  nlinarith [abs_nonneg a, abs_nonneg (t + a)]

/-- Summability of $(1 + k a)^{-2}$ over $k \in \mathbb{N}$ for $a > 0$. -/
theorem summable_inv_one_add_nat_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ ↦ ((1 + (k : ℝ) * a) ^ 2)⁻¹) := by
  have hpow : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hscale : Summable (fun k : ℕ ↦ (a ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((summable_nat_add_iff 1).mpr hpow).mul_left (a ^ 2)⁻¹
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hscale
  have hpos : 0 < (((k + 1 : ℕ) : ℝ) * a) ^ 2 := by positivity
  have hle : (((k + 1 : ℕ) : ℝ) * a) ^ 2 ≤ (1 + ((k + 1 : ℕ) : ℝ) * a) ^ 2 := by
    gcongr; linarith
  calc ((1 + ((k + 1 : ℕ) : ℝ) * a) ^ 2)⁻¹
      ≤ ((((k + 1 : ℕ) : ℝ) * a) ^ 2)⁻¹ := inv_anti₀ hpos hle
    _ = (a ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [mul_pow, mul_inv, mul_comm]

/-- Summability of $(1 + |n| a)^{-2}$ over $n \in \mathbb{Z}$ for $a > 0$. -/
theorem summable_inv_one_add_int_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)| * a) ^ 2)⁻¹) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (summable_inv_one_add_nat_mul_sq ha).congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine (summable_inv_one_add_nat_mul_sq ha).congr fun n ↦ ?_
    simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

/-- Uniform bound for $\sum_{n \in \mathbb{Z}} (1 + |t + n a|)^{-2}$ independent of
$t \in \mathbb{R}$. -/
theorem exists_uniform_bound_tsum_inv_sq_shift {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ,
      Summable (fun n : ℤ ↦ ((1 + |t + n * a|) ^ 2)⁻¹) ∧
      ∑' n : ℤ, ((1 + |t + n * a|) ^ 2)⁻¹ ≤ B := by
  let hsumZ : Summable (fun m : ℤ ↦ ((1 + |(m : ℝ)| * a) ^ 2)⁻¹) :=
    summable_inv_one_add_int_mul_sq ha
  let C : ℝ := (1 + a) ^ 2
  refine ⟨C * ∑' m : ℤ, ((1 + |(m : ℝ)| * a) ^ 2)⁻¹, by
    have hnn : 0 ≤ ∑' m : ℤ, ((1 + |(m : ℝ)| * a) ^ 2)⁻¹ := tsum_nonneg fun _ ↦ by positivity
    positivity, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / a⌋
  let r : ℝ := t - k * a
  have hr_lo : 0 ≤ r := by
    have hfl : (k : ℝ) ≤ t / a := Int.floor_le (t / a)
    have := (le_div_iff₀ ha).mp hfl
    dsimp only [r]; linarith
  have hr_hi : r ≤ a := by
    have hfl : t / a < (k : ℝ) + 1 := Int.lt_floor_add_one (t / a)
    have := (div_lt_iff₀ ha).mp hfl
    dsimp only [r]; linarith
  have hr_abs : |r| ≤ a := by rw [abs_of_nonneg hr_lo]; exact hr_hi
  have hshift : (fun m : ℤ ↦ ((1 + |t + (m - k : ℤ) * a|) ^ 2)⁻¹) =
      fun m : ℤ ↦ ((1 + |r + m * a|) ^ 2)⁻¹ := by
    funext m
    have heq : t + ((m - k : ℤ) : ℝ) * a = r + (m : ℝ) * a := by
      dsimp only [r]; push_cast; ring
    rw [heq]
  have hpt : ∀ m : ℤ,
      ((1 + |r + m * a|) ^ 2)⁻¹ ≤ C * ((1 + |(m : ℝ)| * a) ^ 2)⁻¹ := fun m ↦ by
    have hpeet : 1 + |(m : ℝ)| * a ≤ (1 + a) * (1 + |r + m * a|) := by
      have hm : |(m : ℝ) * a| = |(m : ℝ)| * a := by rw [abs_mul, abs_of_pos ha]
      have h1 : 1 + |(m : ℝ) * a| ≤ (1 + |r|) * (1 + |(m : ℝ) * a + r|) :=
        one_add_abs_le_mul_shift ((m : ℝ) * a) r
      rw [hm, add_comm ((m : ℝ) * a) r] at h1
      have h2 : (1 + |r|) * (1 + |r + (m : ℝ) * a|) ≤ (1 + a) * (1 + |r + (m : ℝ) * a|) := by
        gcongr
      exact h1.trans h2
    have hsq : (1 + |(m : ℝ)| * a) ^ 2 ≤ C * (1 + |r + m * a|) ^ 2 := by
      dsimp only [C]
      calc (1 + |(m : ℝ)| * a) ^ 2
          ≤ ((1 + a) * (1 + |r + m * a|)) ^ 2 := by gcongr
        _ = (1 + a) ^ 2 * (1 + |r + m * a|) ^ 2 := by ring
    have hpos1 : 0 < (1 + |r + m * a|) ^ 2 := by positivity
    have hpos2 : 0 < (1 + |(m : ℝ)| * a) ^ 2 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos2]
    have hmul := mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hpos1).le
    have hsimp : ((1 + |r + m * a|) ^ 2)⁻¹ * (C * (1 + |r + m * a|) ^ 2) = C := by
      field_simp [hpos1.ne']
    linarith
  have hsum_r : Summable (fun m : ℤ ↦ ((1 + |r + m * a|) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (hsumZ.mul_left C)
  have heq_equiv : (fun n : ℤ ↦ ((1 + |t + n * a|) ^ 2)⁻¹) ∘ Equiv.subRight k =
      fun m : ℤ ↦ ((1 + |r + m * a|) ^ 2)⁻¹ := by
    funext m
    exact congrFun hshift m
  have hsum_t : Summable (fun n : ℤ ↦ ((1 + |t + n * a|) ^ 2)⁻¹) := by
    rwa [← (Equiv.subRight k).summable_iff, heq_equiv]
  refine ⟨hsum_t, ?_⟩
  rw [← (Equiv.subRight k).tsum_eq]
  change ∑' m : ℤ, ((1 + |t + ((m - k : ℤ) : ℝ) * a|) ^ 2)⁻¹ ≤ _
  rw [show (fun m : ℤ ↦ ((1 + |t + ((m - k : ℤ) : ℝ) * a|) ^ 2)⁻¹) =
      fun m : ℤ ↦ ((1 + |r + m * a|) ^ 2)⁻¹ from hshift]
  calc ∑' m : ℤ, ((1 + |r + m * a|) ^ 2)⁻¹
      ≤ ∑' m : ℤ, C * ((1 + |(m : ℝ)| * a) ^ 2)⁻¹ :=
        hsum_r.tsum_le_tsum hpt (hsumZ.mul_left C)
    _ = C * ∑' m : ℤ, ((1 + |(m : ℝ)| * a) ^ 2)⁻¹ := tsum_mul_left

/-- Uniform bound for $\sum_{k=0}^\infty e^{-c k}$ for $c > 0$. -/
theorem summable_exp_neg_nat_mul {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ ↦ Real.exp (-(c * k))) := by
  have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt
  refine hgeom.congr fun k ↦ ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

end Helpers

/-! ### 2. Smooth torus-times-line exponentially decaying Schwartz spaces -/

/-- The stage space $\mathcal{S}_I(\mathbb{T}^d \times \mathbb{R})$ of smooth functions
$F : (\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R} \to \mathbb{C}$ that are
$\mathbb{Z}^d$-periodic in the torus coordinate and satisfy uniform exponentially weighted
polynomial decay of all Fréchet derivatives for every $\sigma \in I$:
$$\sup_{x \in \mathbb{R}^d,\, t \in \mathbb{R}} e^{\sigma t} (1 + |t|)^k
  \|D^n F(x, t)\| < \infty.$$ -/
structure TorusExpSchwartz (d : ℕ) (I : Set ℝ) where
  /-- Underlying function on $\mathbb{R}^d \times \mathbb{R}$. -/
  toFun : (Fin d → ℝ) × ℝ → ℂ
  /-- Joint $C^\infty$-smoothness on $\mathbb{R}^d \times \mathbb{R}$. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- $\mathbb{Z}^d$-periodicity in the torus coordinate. -/
  torusPeriodic' : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
    toFun (x + fun i ↦ (m i : ℝ), t) = toFun (x, t)
  /-- Exponentially weighted polynomial decay of all derivatives for every $\sigma \in I$. -/
  decay' : ∀ (σ : I) (k n : ℕ), ∃ C : ℝ,
    ∀ p : (Fin d → ℝ) × ℝ,
      Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n toFun p‖ ≤ C

namespace TorusExpSchwartz

variable {d : ℕ} {I : Set ℝ}

instance : FunLike (TorusExpSchwartz d I) ((Fin d → ℝ) × ℝ) ℂ where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; cases h; rfl

@[ext]
theorem ext {F G : TorusExpSchwartz d I} (h : ∀ p, F p = G p) : F = G :=
  DFunLike.ext F G h

/-- Smoothness of `F : TorusExpSchwartz d I`. -/
theorem contDiff (F : TorusExpSchwartz d I) : ContDiff ℝ ∞ (F : (Fin d → ℝ) × ℝ → ℂ) :=
  F.smooth'

/-- Continuity of `F : TorusExpSchwartz d I`. -/
theorem continuous (F : TorusExpSchwartz d I) : Continuous (F : (Fin d → ℝ) × ℝ → ℂ) :=
  F.contDiff.continuous

/-- $\mathbb{Z}^d$-periodicity in the torus variable of `F : TorusExpSchwartz d I`. -/
theorem torusPeriodic (F : TorusExpSchwartz d I) (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ) :
    F (x + fun i ↦ (m i : ℝ), t) = F (x, t) :=
  F.torusPeriodic' x m t

/-- Boundedness of the weighted Fréchet jet of `F : TorusExpSchwartz d I` over $\mathbb{R}^d \times
\mathbb{R}$. -/
theorem bddAbove_weight (F : TorusExpSchwartz d I) (σ : I) (k n : ℕ) :
    BddAbove (Set.range fun p : (Fin d → ℝ) × ℝ ↦
      Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖) := by
  obtain ⟨C, hC⟩ := F.decay' σ k n
  exact ⟨C, Set.forall_mem_range.mpr hC⟩

/-- Raw seminorm value $\sup_{(x, t)} e^{\sigma t} (1 + |t|)^k \|D^n F(x, t)\|$. -/
def seminormVal (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) : ℝ :=
  ⨆ p : (Fin d → ℝ) × ℝ,
    Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖

/-- Nonnegativity of `seminormVal`. -/
theorem seminormVal_nonneg (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) :
    0 ≤ seminormVal σ k n F :=
  Real.iSup_nonneg fun _ ↦ by positivity

/-- Pointwise domination of weighted derivatives by `seminormVal`. -/
theorem le_seminormVal (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ ≤
      seminormVal σ k n F :=
  le_ciSup (F.bddAbove_weight σ k n) p

/-- Upper bound criterion for `seminormVal`. -/
theorem seminormVal_le_bound (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) {M : ℝ}
    (h : ∀ p : (Fin d → ℝ) × ℝ,
      Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ ≤ M) :
    seminormVal σ k n F ≤ M :=
  ciSup_le h

instance : Zero (TorusExpSchwartz d I) where
  zero :=
    { toFun := 0
      smooth' := contDiff_const
      torusPeriodic' := fun _ _ _ ↦ rfl
      decay' := fun _ _ _ ↦ ⟨0, fun _ ↦ by simp⟩ }

@[simp] theorem coe_zero : ((0 : TorusExpSchwartz d I) : (Fin d → ℝ) × ℝ → ℂ) = 0 := rfl

@[simp] theorem zero_apply (p : (Fin d → ℝ) × ℝ) : (0 : TorusExpSchwartz d I) p = 0 := rfl

instance : Add (TorusExpSchwartz d I) where
  add F G :=
    { toFun := fun p ↦ F p + G p
      smooth' := F.contDiff.add G.contDiff
      torusPeriodic' := fun x m t ↦ by rw [F.torusPeriodic x m t, G.torusPeriodic x m t]
      decay' := fun σ k n ↦ by
        obtain ⟨CF, hCF⟩ := F.decay' σ k n
        obtain ⟨CG, hCG⟩ := G.decay' σ k n
        refine ⟨CF + CG, fun p ↦ ?_⟩
        have hderiv : iteratedFDeriv ℝ n (fun q ↦ F q + G q) p =
            iteratedFDeriv ℝ n F p + iteratedFDeriv ℝ n G p :=
          iteratedFDeriv_add_apply (F.contDiff.of_le (mod_cast le_top)).contDiffAt
            (G.contDiff.of_le (mod_cast le_top)).contDiffAt
        rw [hderiv]
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F p + iteratedFDeriv ℝ n G p‖
            ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              (‖iteratedFDeriv ℝ n F p‖ + ‖iteratedFDeriv ℝ n G p‖) := by
              gcongr; exact norm_add_le _ _
          _ = Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ +
              Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n G p‖ := by ring
          _ ≤ CF + CG := add_le_add (hCF p) (hCG p) }

@[simp] theorem add_apply (F G : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    (F + G) p = F p + G p := rfl

instance : Neg (TorusExpSchwartz d I) where
  neg F :=
    { toFun := fun p ↦ -F p
      smooth' := F.contDiff.neg
      torusPeriodic' := fun x m t ↦ by rw [F.torusPeriodic x m t]
      decay' := fun σ k n ↦ by
        obtain ⟨C, hC⟩ := F.decay' σ k n
        refine ⟨C, fun p ↦ ?_⟩
        change Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
          ‖iteratedFDeriv ℝ n (-⇑F) p‖ ≤ C
        rw [iteratedFDeriv_neg_apply, norm_neg]
        exact hC p }

@[simp] theorem neg_apply (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    (-F) p = -F p := rfl

instance : Sub (TorusExpSchwartz d I) where
  sub F G :=
    { toFun := fun p ↦ F p - G p
      smooth' := F.contDiff.sub G.contDiff
      torusPeriodic' := fun x m t ↦ by rw [F.torusPeriodic x m t, G.torusPeriodic x m t]
      decay' := fun σ k n ↦ by
        obtain ⟨C, hC⟩ := (F + -G).decay' σ k n
        refine ⟨C, fun p ↦ ?_⟩
        have hfun : (fun q ↦ F q - G q) = (F + -G).toFun := by
          ext q; exact sub_eq_add_neg (F q) (G q)
        rw [hfun]
        exact hC p }

@[simp] theorem sub_apply (F G : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    (F - G) p = F p - G p := rfl

instance : SMul ℂ (TorusExpSchwartz d I) where
  smul c F :=
    { toFun := fun p ↦ c * F p
      smooth' := (contDiff_const (c := c)).mul F.contDiff
      torusPeriodic' := fun x m t ↦ by rw [F.torusPeriodic x m t]
      decay' := fun σ k n ↦ by
        obtain ⟨C, hC⟩ := F.decay' σ k n
        refine ⟨‖c‖ * max C 0, fun p ↦ ?_⟩
        let mulC : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight c |>.restrictScalars ℝ
        have hcomp : (fun q ↦ c * F q) = mulC ∘ F := by
          ext q; simp [mulC, mul_comm]
        have hle : ‖iteratedFDeriv ℝ n (fun q ↦ c * F q) p‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ n F p‖ := by
          rw [hcomp, mulC.iteratedFDeriv_comp_left (F.contDiff.of_le (mod_cast le_top)).contDiffAt
            le_rfl]
          have hnorm : ‖mulC‖ ≤ ‖c‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ ?_
            simp [mulC, mul_comm]
          exact (mulC.norm_compContinuousMultilinearMap_le _).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
        calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n (fun q ↦ c * F q) p‖
            ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              (‖c‖ * ‖iteratedFDeriv ℝ n F p‖) := by gcongr
          _ = ‖c‖ * (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n F p‖) := by ring
          _ ≤ ‖c‖ * max C 0 := by gcongr; exact (hC p).trans (le_max_left C 0) }

@[simp] theorem smul_apply (c : ℂ) (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    (c • F) p = c * F p := rfl

instance : SMul ℝ (TorusExpSchwartz d I) where
  smul r F := (r : ℂ) • F

@[simp] theorem real_smul_apply (r : ℝ) (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    (r • F) p = (r : ℂ) * F p := rfl

instance : AddCommGroup (TorusExpSchwartz d I) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (TorusExpSchwartz d I) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

instance : Module ℝ (TorusExpSchwartz d I) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ (TorusExpSchwartz d I) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

/-- The seminorm $p_{\sigma, k, n}(F) = \sup_{(x, t)} e^{\sigma t} (1+|t|)^k \|D^n F(x, t)\|$. -/
def seminorm (σ : I) (k n : ℕ) : Seminorm ℂ (TorusExpSchwartz d I) :=
  Seminorm.ofSMulLE (seminormVal σ k n)
    (le_antisymm (seminormVal_le_bound σ k n 0 fun _ ↦ by simp) (seminormVal_nonneg σ k n 0))
    (fun F G ↦ seminormVal_le_bound σ k n (F + G) fun p ↦ by
      have hderiv : iteratedFDeriv ℝ n (fun q ↦ F q + G q) p =
          iteratedFDeriv ℝ n F p + iteratedFDeriv ℝ n G p :=
        iteratedFDeriv_add_apply (F.contDiff.of_le (mod_cast le_top)).contDiffAt
          (G.contDiff.of_le (mod_cast le_top)).contDiffAt
      change Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
        ‖iteratedFDeriv ℝ n (fun q ↦ F q + G q) p‖ ≤
        seminormVal σ k n F + seminormVal σ k n G
      rw [hderiv]
      calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n F p + iteratedFDeriv ℝ n G p‖
          ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            (‖iteratedFDeriv ℝ n F p‖ + ‖iteratedFDeriv ℝ n G p‖) := by
            gcongr; exact norm_add_le _ _
        _ = Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ +
            Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n G p‖ := by ring
        _ ≤ seminormVal σ k n F + seminormVal σ k n G :=
            add_le_add (le_seminormVal σ k n F p) (le_seminormVal σ k n G p))
    (fun c F ↦ seminormVal_le_bound σ k n (c • F) fun p ↦ by
      let mulC : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight c |>.restrictScalars ℝ
      have hcomp : (fun q ↦ c * F q) = mulC ∘ F := by
        ext q; simp [mulC, mul_comm]
      have hle : ‖iteratedFDeriv ℝ n (fun q ↦ c * F q) p‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ n F p‖ := by
        rw [hcomp, mulC.iteratedFDeriv_comp_left (F.contDiff.of_le (mod_cast le_top)).contDiffAt
          le_rfl]
        have hnorm : ‖mulC‖ ≤ ‖c‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ ?_
          simp [mulC, mul_comm]
        exact (mulC.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      change Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
        ‖iteratedFDeriv ℝ n (fun q ↦ c * F q) p‖ ≤ ‖c‖ * seminormVal σ k n F
      calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n (fun q ↦ c * F q) p‖
          ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * (‖c‖ * ‖iteratedFDeriv ℝ n F p‖) := by
            gcongr
        _ = ‖c‖ * (Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n F p‖) := by ring
        _ ≤ ‖c‖ * seminormVal σ k n F := by gcongr; exact le_seminormVal σ k n F p)

/-- Definitional equality between `seminorm` and `seminormVal`. -/
theorem seminorm_apply (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) :
    seminorm σ k n F = seminormVal σ k n F := rfl

/-- Pointwise domination of weighted derivatives by `seminorm`. -/
theorem le_seminorm (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) (p : (Fin d → ℝ) × ℝ) :
    Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ ≤
      seminorm σ k n F :=
  le_seminormVal σ k n F p

/-- Upper bound criterion for `seminorm`. -/
theorem seminorm_le_bound (σ : I) (k n : ℕ) (F : TorusExpSchwartz d I) {M : ℝ}
    (h : ∀ p : (Fin d → ℝ) × ℝ,
      Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k * ‖iteratedFDeriv ℝ n F p‖ ≤ M) :
    seminorm σ k n F ≤ M :=
  seminormVal_le_bound σ k n F h

/-- The defining family of seminorms on `TorusExpSchwartz d I`. -/
def seminormFamily (d : ℕ) (I : Set ℝ) :
    SeminormFamily ℂ (TorusExpSchwartz d I) (I × ℕ × ℕ) :=
  fun idx ↦ seminorm idx.1 idx.2.1 idx.2.2

instance : TopologicalSpace (TorusExpSchwartz d I) :=
  (seminormFamily d I).moduleFilterBasis.topology

/-- The topology on `TorusExpSchwartz d I` is induced by `seminormFamily d I`. -/
theorem withSeminorms (d : ℕ) (I : Set ℝ) : WithSeminorms (seminormFamily d I) :=
  ⟨rfl⟩

instance : IsTopologicalAddGroup (TorusExpSchwartz d I) :=
  (withSeminorms d I).isTopologicalAddGroup

instance : ContinuousSMul ℂ (TorusExpSchwartz d I) :=
  (withSeminorms d I).continuousSMul

instance : ContinuousSMul ℝ (TorusExpSchwartz d I) :=
  IsScalarTower.continuousSMul ℂ

instance : LocallyConvexSpace ℝ (TorusExpSchwartz d I) :=
  (withSeminorms d I).toLocallyConvexSpace

/-- When $I$ is nonempty, `TorusExpSchwartz d I` is Hausdorff. -/
theorem t2Space_of_nonempty (hI : I.Nonempty) : T2Space (TorusExpSchwartz d I) := by
  obtain ⟨σ₀, hσ₀⟩ := hI
  have : T1Space (TorusExpSchwartz d I) :=
    (withSeminorms d I).T1_of_separating fun F hF ↦ by
      by_contra! hall
      apply hF
      ext p
      have h0 := hall (⟨σ₀, hσ₀⟩, 0, 0)
      have hle := le_seminorm ⟨σ₀, hσ₀⟩ 0 0 F p
      simp only [seminormFamily] at h0
      rw [h0] at hle
      simp only [pow_zero, mul_one, norm_iteratedFDeriv_zero] at hle
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (Real.exp_pos _))
  exact inferInstance

/-- Monotonicity inclusion $\mathcal{S}_J(\mathbb{T}^d \times \mathbb{R}) \to
\mathcal{S}_I(\mathbb{T}^d \times \mathbb{R})$ for $I \subseteq J$. -/
def inclCLM {I J : Set ℝ} (hIJ : I ⊆ J) :
    TorusExpSchwartz d J →L[ℂ] TorusExpSchwartz d I :=
  let L : TorusExpSchwartz d J →ₗ[ℂ] TorusExpSchwartz d I :=
    { toFun F :=
        { toFun := F
          smooth' := F.contDiff
          torusPeriodic' := F.torusPeriodic
          decay' := fun σ k n ↦ F.decay' ⟨σ.1, hIJ σ.2⟩ k n }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms d J) (withSeminorms d I) L
        fun ⟨σ, k, n⟩ ↦ ⟨{(⟨σ.1, hIJ σ.2⟩, k, n)}, 1, ?_⟩
      rw [Finset.sup_singleton, one_smul]
      intro F
      exact le_rfl }

@[simp]
theorem inclCLM_apply {I J : Set ℝ} (hIJ : I ⊆ J) (F : TorusExpSchwartz d J)
    (p : (Fin d → ℝ) × ℝ) :
    inclCLM hIJ F p = F p := rfl

/-- Injectivity of the monotonicity inclusion `TorusExpSchwartz.inclCLM`. -/
theorem inclCLM_injective {I J : Set ℝ} (hIJ : I ⊆ J) :
    Function.Injective (inclCLM (d := d) hIJ) :=
  fun _ _ h ↦ ext fun p ↦ congrArg (fun u : TorusExpSchwartz d I ↦ u p) h

/-- Translation $(T_{\theta, a} F)(x, t) = F(x + \theta, t + a)$ on `TorusExpSchwartz d I`. -/
def translateCLM (θ : Fin d → ℝ) (a : ℝ) :
    TorusExpSchwartz d I →L[ℂ] TorusExpSchwartz d I :=
  let L : TorusExpSchwartz d I →ₗ[ℂ] TorusExpSchwartz d I :=
    { toFun F :=
        { toFun := fun p ↦ F (p.1 + θ, p.2 + a)
          smooth' := F.contDiff.comp
            ((contDiff_fst.add contDiff_const).prodMk (contDiff_snd.add contDiff_const))
          torusPeriodic' := fun x m t ↦ by
            have heq : x + (fun i ↦ (m i : ℝ)) + θ = x + θ + (fun i ↦ (m i : ℝ)) := by
              ext i; simp [add_assoc, add_comm]
            rw [heq]
            exact F.torusPeriodic (x + θ) m (t + a)
          decay' := fun σ k n ↦ by
            obtain ⟨C, hC⟩ := F.decay' σ k n
            let M : ℝ := Real.exp (-((σ : ℝ) * a)) * (1 + |a|) ^ k
            refine ⟨M * max C 0, fun p ↦ ?_⟩
            have hderiv : iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦ F (q + (θ, a))) p =
                iteratedFDeriv ℝ n F (p + (θ, a)) :=
              iteratedFDeriv_comp_add_right n (θ, a) p
            change Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
              ‖iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦ F (q + (θ, a))) p‖ ≤ M * max C 0
            rw [hderiv]
            have hpeetre := one_add_abs_le_mul_shift p.2 a
            have hexp : Real.exp ((σ : ℝ) * p.2) =
                Real.exp (-((σ : ℝ) * a)) * Real.exp ((σ : ℝ) * (p.2 + a)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ‖iteratedFDeriv ℝ n F (p + (θ, a))‖
                ≤ (Real.exp (-((σ : ℝ) * a)) * Real.exp ((σ : ℝ) * (p.2 + a))) *
                  ((1 + |a|) * (1 + |p.2 + a|)) ^ k *
                  ‖iteratedFDeriv ℝ n F (p + (θ, a))‖ := by
                  rw [hexp]; gcongr
              _ = M * (Real.exp ((σ : ℝ) * (p + (θ, a)).2) * (1 + |(p + (θ, a)).2|) ^ k *
                  ‖iteratedFDeriv ℝ n F (p + (θ, a))‖) := by
                  dsimp only [M, Prod.snd_add]; rw [mul_pow]; ring
              _ ≤ M * max C 0 := by
                  gcongr; exact (hC (p + (θ, a))).trans (le_max_left C 0) }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms d I) (withSeminorms d I) L
        fun ⟨σ, k, n⟩ ↦ ?_
      let M : ℝ≥0 := ⟨Real.exp (-((σ : ℝ) * a)) * (1 + |a|) ^ k, by positivity⟩
      refine ⟨{(σ, k, n)}, M, ?_⟩
      rw [Finset.sup_singleton]
      intro F
      refine seminorm_le_bound σ k n (L F) fun p ↦ ?_
      have hderiv : iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦ F (q + (θ, a))) p =
          iteratedFDeriv ℝ n F (p + (θ, a)) :=
        iteratedFDeriv_comp_add_right n (θ, a) p
      change Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
        ‖iteratedFDeriv ℝ n (fun q : (Fin d → ℝ) × ℝ ↦ F (q + (θ, a))) p‖ ≤
        (M : ℝ) * seminorm σ k n F
      rw [hderiv]
      have hpeetre := one_add_abs_le_mul_shift p.2 a
      have hexp : Real.exp ((σ : ℝ) * p.2) =
          Real.exp (-((σ : ℝ) * a)) * Real.exp ((σ : ℝ) * (p.2 + a)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n F (p + (θ, a))‖
          ≤ (Real.exp (-((σ : ℝ) * a)) * Real.exp ((σ : ℝ) * (p.2 + a))) *
            ((1 + |a|) * (1 + |p.2 + a|)) ^ k *
            ‖iteratedFDeriv ℝ n F (p + (θ, a))‖ := by
            rw [hexp]; gcongr
        _ = (M : ℝ) * (Real.exp ((σ : ℝ) * (p + (θ, a)).2) * (1 + |(p + (θ, a)).2|) ^ k *
            ‖iteratedFDeriv ℝ n F (p + (θ, a))‖) := by
            change _ = (Real.exp (-((σ : ℝ) * a)) * (1 + |a|) ^ k) * _
            simp only [Prod.snd_add]; rw [mul_pow]; ring
        _ ≤ (M : ℝ) * seminorm σ k n F := by
            gcongr; exact le_seminorm σ k n F (p + (θ, a)) }

@[simp]
theorem translateCLM_apply (θ : Fin d → ℝ) (a : ℝ) (F : TorusExpSchwartz d I)
    (p : (Fin d → ℝ) × ℝ) :
    translateCLM θ a F p = F (p.1 + θ, p.2 + a) := rfl

/-- The twisted difference operator $(P_{\theta,a} F)(x, t) = F(x, t) - F(x + \theta, t + a)$. -/
def diffOpCLM (θ : Fin d → ℝ) (a : ℝ) :
    TorusExpSchwartz d I →L[ℂ] TorusExpSchwartz d I :=
  ContinuousLinearMap.id ℂ (TorusExpSchwartz d I) - translateCLM θ a

@[simp]
theorem diffOpCLM_apply (θ : Fin d → ℝ) (a : ℝ) (F : TorusExpSchwartz d I)
    (p : (Fin d → ℝ) × ℝ) :
    diffOpCLM θ a F p = F p - F (p.1 + θ, p.2 + a) := rfl

/-- Pullback along a coordinate reindexing $\iota : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$
(used to embed a smaller character tuple into a larger one). -/
def compIndexCLM {d₁ d₂ : ℕ} (ι : Fin d₁ → Fin d₂) :
    TorusExpSchwartz d₁ I →L[ℂ] TorusExpSchwartz d₂ I :=
  let projL : ((Fin d₂ → ℝ) × ℝ) →L[ℝ] ((Fin d₁ → ℝ) × ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (ι i)).comp (ContinuousLinearMap.fst ℝ (Fin d₂ → ℝ) ℝ))
      (ContinuousLinearMap.snd ℝ (Fin d₂ → ℝ) ℝ)
  have hprojL_apply : ∀ p : (Fin d₂ → ℝ) × ℝ, projL p = (fun i ↦ p.1 (ι i), p.2) := fun _ ↦ rfl
  let L : TorusExpSchwartz d₁ I →ₗ[ℂ] TorusExpSchwartz d₂ I :=
    { toFun F :=
        { toFun := fun p ↦ F (projL p)
          smooth' := F.contDiff.comp projL.contDiff
          torusPeriodic' := fun x m t ↦ by
            have heq : (fun i ↦ (x + fun j ↦ (m j : ℝ)) (ι i)) =
                (fun i ↦ x (ι i)) + (fun i ↦ (m (ι i) : ℝ)) := rfl
            change F (fun i ↦ (x + fun j ↦ (m j : ℝ)) (ι i), t) = F (fun i ↦ x (ι i), t)
            rw [heq]
            exact F.torusPeriodic (fun i ↦ x (ι i)) (fun i ↦ m (ι i)) t
          decay' := fun σ k n ↦ by
            obtain ⟨C, hC⟩ := F.decay' σ k n
            refine ⟨‖projL‖ ^ n * max C 0, fun p ↦ ?_⟩
            have hle : ‖iteratedFDeriv ℝ n (fun q ↦ F (projL q)) p‖ ≤
                ‖iteratedFDeriv ℝ n F (projL p)‖ * ‖projL‖ ^ n :=
              projL.norm_iteratedFDeriv_comp_right_le F.contDiff p (i := n) (mod_cast le_top)
            calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  ‖iteratedFDeriv ℝ n (fun q ↦ F (projL q)) p‖
                ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
                  (‖iteratedFDeriv ℝ n F (projL p)‖ * ‖projL‖ ^ n) := by gcongr
              _ = ‖projL‖ ^ n * (Real.exp ((σ : ℝ) * (projL p).2) * (1 + |(projL p).2|) ^ k *
                  ‖iteratedFDeriv ℝ n F (projL p)‖) := by rw [hprojL_apply]; ring
              _ ≤ ‖projL‖ ^ n * max C 0 := by
                  gcongr; exact (hC (projL p)).trans (le_max_left C 0) }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms d₁ I) (withSeminorms d₂ I) L
        fun ⟨σ, k, n⟩ ↦ ?_
      let M : ℝ≥0 := ⟨‖projL‖ ^ n, by positivity⟩
      refine ⟨{(σ, k, n)}, M, ?_⟩
      rw [Finset.sup_singleton]
      intro F
      refine seminorm_le_bound σ k n (L F) fun p ↦ ?_
      have hle : ‖iteratedFDeriv ℝ n (fun q ↦ F (projL q)) p‖ ≤
          ‖iteratedFDeriv ℝ n F (projL p)‖ * ‖projL‖ ^ n :=
        projL.norm_iteratedFDeriv_comp_right_le F.contDiff p (i := n) (mod_cast le_top)
      calc Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            ‖iteratedFDeriv ℝ n (fun q ↦ F (projL q)) p‖
          ≤ Real.exp ((σ : ℝ) * p.2) * (1 + |p.2|) ^ k *
            (‖iteratedFDeriv ℝ n F (projL p)‖ * ‖projL‖ ^ n) := by gcongr
        _ = (M : ℝ) * (Real.exp ((σ : ℝ) * (projL p).2) * (1 + |(projL p).2|) ^ k *
            ‖iteratedFDeriv ℝ n F (projL p)‖) := by
            change _ = ‖projL‖ ^ n * _; rw [hprojL_apply]; ring
        _ ≤ (M : ℝ) * seminorm σ k n F := by
            gcongr; exact le_seminorm σ k n F (projL p) }

@[simp]
theorem compIndexCLM_apply {d₁ d₂ : ℕ} (ι : Fin d₁ → Fin d₂) (F : TorusExpSchwartz d₁ I)
    (p : (Fin d₂ → ℝ) × ℝ) :
    compIndexCLM ι F p = F (fun i ↦ p.1 (ι i), p.2) := rfl

end TorusExpSchwartz

/-! ### 3. Twisted smooth periodic stage `TorusPeriodicSmooth d θ a` -/

/-- The stage space $\mathcal{S}((\mathbb{T}^d \times \mathbb{R}) / (\theta, a)\mathbb{Z})$ of
smooth functions $H : (\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R} \to \mathbb{C}$ periodic
under $\mathbb{Z}^d \times \{0\}$ and under the twisted shift $(x, t) \mapsto (x + \theta, t + a)$,
equipped with its $C^\infty$ Fréchet seminorms $\sup_{x, t} \|D^n H(x, t)\|$. -/
structure TorusPeriodicSmooth (d : ℕ) (θ : Fin d → ℝ) (a : ℝ) where
  /-- Underlying periodic function on $\mathbb{R}^d \times \mathbb{R}$. -/
  toFun : (Fin d → ℝ) × ℝ → ℂ
  /-- Joint $C^\infty$-smoothness. -/
  smooth' : ContDiff ℝ ∞ toFun
  /-- $\mathbb{Z}^d$-periodicity in the torus coordinate. -/
  torusPeriodic' : ∀ (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ),
    toFun (x + fun i ↦ (m i : ℝ), t) = toFun (x, t)
  /-- Twisted $a$-periodicity: $H(x + \theta, t + a) = H(x, t)$. -/
  shiftPeriodic' : ∀ (x : Fin d → ℝ) (t : ℝ),
    toFun (x + θ, t + a) = toFun (x, t)

namespace TorusPeriodicSmooth

variable {d : ℕ} {θ : Fin d → ℝ} {a : ℝ}

instance : FunLike (TorusPeriodicSmooth d θ a) ((Fin d → ℝ) × ℝ) ℂ where
  coe H := H.toFun
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; cases h; rfl

@[ext]
theorem ext {H₁ H₂ : TorusPeriodicSmooth d θ a} (h : ∀ p, H₁ p = H₂ p) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

/-- Smoothness of `H : TorusPeriodicSmooth d θ a`. -/
theorem contDiff (H : TorusPeriodicSmooth d θ a) : ContDiff ℝ ∞ (H : (Fin d → ℝ) × ℝ → ℂ) :=
  H.smooth'

/-- Continuity of `H : TorusPeriodicSmooth d θ a`. -/
theorem continuous (H : TorusPeriodicSmooth d θ a) : Continuous (H : (Fin d → ℝ) × ℝ → ℂ) :=
  H.contDiff.continuous

/-- $\mathbb{Z}^d$-periodicity in the torus variable of `H : TorusPeriodicSmooth d θ a`. -/
theorem torusPeriodic (H : TorusPeriodicSmooth d θ a) (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ) :
    H (x + fun i ↦ (m i : ℝ), t) = H (x, t) :=
  H.torusPeriodic' x m t

/-- Twisted $(\theta, a)$-periodicity of `H : TorusPeriodicSmooth d θ a`. -/
theorem shiftPeriodic (H : TorusPeriodicSmooth d θ a) (x : Fin d → ℝ) (t : ℝ) :
    H (x + θ, t + a) = H (x, t) :=
  H.shiftPeriodic' x t

/-- Iterated $(\theta, a)$-periodicity of `H : TorusPeriodicSmooth d θ a` for all
$k \in \mathbb{Z}$. -/
theorem shiftPeriodic_zsmul (H : TorusPeriodicSmooth d θ a) (x : Fin d → ℝ) (t : ℝ) (k : ℤ) :
    H (x + (k : ℝ) • θ, t + k * a) = H (x, t) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n + 1 : ℤ) : ℝ) • θ) = (x + (n : ℝ) • θ) + θ := by
      ext i; push_cast; simp [add_mul, add_assoc]
    have h2 : t + ((n + 1 : ℤ) : ℝ) * a = (t + (n : ℝ) * a) + a := by
      push_cast; ring
    rw [h1, h2, H.shiftPeriodic]
    simpa only [Int.cast_natCast] using ih
  | pred n ih =>
    have h1 : (x + (((-n - 1 : ℤ) : ℝ) • θ)) + θ = x + ((-n : ℤ) : ℝ) • θ := by
      ext i; push_cast; simp [sub_mul, add_assoc]
    have h2 : (t + ((-n - 1 : ℤ) : ℝ) * a) + a = t + (-n : ℤ) * a := by
      push_cast; ring
    have hstep := H.shiftPeriodic (x + (((-n - 1 : ℤ) : ℝ) • θ)) (t + ((-n - 1 : ℤ) : ℝ) * a)
    rw [h1, h2] at hstep
    exact hstep.symm.trans ih

/-- All iterated Fréchet derivatives of $H$ are $\mathbb{Z}^d$-periodic. -/
theorem iteratedFDeriv_torusPeriodic (H : TorusPeriodicSmooth d θ a) (n : ℕ)
    (x : Fin d → ℝ) (m : Fin d → ℤ) (t : ℝ) :
    iteratedFDeriv ℝ n H (x + fun i ↦ (m i : ℝ), t) = iteratedFDeriv ℝ n H (x, t) := by
  have heq : (fun q : (Fin d → ℝ) × ℝ ↦ H (q + (fun i ↦ (m i : ℝ), 0))) = H := by
    ext ⟨y, s⟩
    simpa using H.torusPeriodic y m s
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (H : (Fin d → ℝ) × ℝ → ℂ))
    n (fun i ↦ (m i : ℝ), (0 : ℝ)) (x, t)
  rw [heq] at h
  simpa using h.symm

/-- All iterated Fréchet derivatives of $H$ are $(\theta, a)$-periodic. -/
theorem iteratedFDeriv_shiftPeriodic_zsmul (H : TorusPeriodicSmooth d θ a) (n : ℕ)
    (x : Fin d → ℝ) (t : ℝ) (k : ℤ) :
    iteratedFDeriv ℝ n H (x + (k : ℝ) • θ, t + k * a) = iteratedFDeriv ℝ n H (x, t) := by
  have heq : (fun q : (Fin d → ℝ) × ℝ ↦ H (q + ((k : ℝ) • θ, k * a))) = H := by
    ext ⟨y, s⟩
    exact H.shiftPeriodic_zsmul y s k
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (H : (Fin d → ℝ) × ℝ → ℂ))
    n ((k : ℝ) • θ, k * a) (x, t)
  rw [heq] at h
  simpa using h.symm

/-- Every derivative of $H \in \text{TorusPeriodicSmooth } d\;\theta\;a$ ($a > 0$) is uniformly
bounded on $\mathbb{R}^d \times \mathbb{R}$, by reduction to the compact fundamental domain
$[0, 1]^d \times [0, a]$. -/
theorem bddAbove_iteratedFDeriv (ha : 0 < a) (H : TorusPeriodicSmooth d θ a) (n : ℕ) :
    BddAbove (Set.range fun p : (Fin d → ℝ) × ℝ ↦ ‖iteratedFDeriv ℝ n H p‖) := by
  let K : Set ((Fin d → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) a
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hcont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ ‖iteratedFDeriv ℝ n H p‖) :=
    (H.contDiff.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨M, Set.forall_mem_range.mpr fun ⟨x, t⟩ ↦ ?_⟩
  let k : ℤ := -⌊t / a⌋
  let t' : ℝ := t + k * a
  let y : Fin d → ℝ := x + (k : ℝ) • θ
  let m : Fin d → ℤ := fun i ↦ -⌊y i⌋
  let x' : Fin d → ℝ := y + fun i ↦ (m i : ℝ)
  have hmem : (x', t') ∈ K := by
    refine ⟨fun i _ ↦ ?_, ?_, ?_⟩
    · change y i + ((-⌊y i⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      push_cast
      exact ⟨by linarith [Int.floor_le (y i)], by linarith [Int.lt_floor_add_one (y i)]⟩
    · have hlo : (⌊t / a⌋ : ℝ) ≤ t / a := Int.floor_le (t / a)
      have := (le_div_iff₀ ha).mp hlo
      dsimp only [t', k]; push_cast; linarith
    · have hhi : t / a < (⌊t / a⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / a)
      have := (div_lt_iff₀ ha).mp hhi
      dsimp only [t', k]; push_cast; linarith
  have heq : iteratedFDeriv ℝ n H (x', t') = iteratedFDeriv ℝ n H (x, t) := by
    rw [H.iteratedFDeriv_torusPeriodic n y m t', H.iteratedFDeriv_shiftPeriodic_zsmul n x t k]
  have hbd := hM (x', t') hmem
  rw [Real.norm_of_nonneg (norm_nonneg _), heq] at hbd
  exact hbd

/-- Raw $C^n$ seminorm value $\sup_{(x, t)} \|D^n H(x, t)\|$. -/
def seminormVal (n : ℕ) (H : TorusPeriodicSmooth d θ a) : ℝ :=
  ⨆ p : (Fin d → ℝ) × ℝ, ‖iteratedFDeriv ℝ n H p‖

/-- Nonnegativity of `TorusPeriodicSmooth.seminormVal`. -/
theorem seminormVal_nonneg (n : ℕ) (H : TorusPeriodicSmooth d θ a) :
    0 ≤ seminormVal n H :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Pointwise domination of derivatives by `TorusPeriodicSmooth.seminormVal`. -/
theorem le_seminormVal (ha : 0 < a) (n : ℕ) (H : TorusPeriodicSmooth d θ a)
    (p : (Fin d → ℝ) × ℝ) :
    ‖iteratedFDeriv ℝ n H p‖ ≤ seminormVal n H :=
  le_ciSup (H.bddAbove_iteratedFDeriv ha n) p

/-- Upper bound criterion for `TorusPeriodicSmooth.seminormVal`. -/
theorem seminormVal_le_bound (n : ℕ) (H : TorusPeriodicSmooth d θ a) {M : ℝ}
    (h : ∀ p : (Fin d → ℝ) × ℝ, ‖iteratedFDeriv ℝ n H p‖ ≤ M) :
    seminormVal n H ≤ M :=
  ciSup_le h

instance : Zero (TorusPeriodicSmooth d θ a) where
  zero := ⟨0, contDiff_const, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp] theorem coe_zero : ((0 : TorusPeriodicSmooth d θ a) : (Fin d → ℝ) × ℝ → ℂ) = 0 := rfl

@[simp] theorem zero_apply (p : (Fin d → ℝ) × ℝ) : (0 : TorusPeriodicSmooth d θ a) p = 0 := rfl

instance : Add (TorusPeriodicSmooth d θ a) where
  add H₁ H₂ :=
    { toFun := fun p ↦ H₁ p + H₂ p
      smooth' := H₁.contDiff.add H₂.contDiff
      torusPeriodic' := fun x m t ↦ by rw [H₁.torusPeriodic x m t, H₂.torusPeriodic x m t]
      shiftPeriodic' := fun x t ↦ by rw [H₁.shiftPeriodic x t, H₂.shiftPeriodic x t] }

@[simp] theorem add_apply (H₁ H₂ : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    (H₁ + H₂) p = H₁ p + H₂ p := rfl

instance : Neg (TorusPeriodicSmooth d θ a) where
  neg H :=
    { toFun := fun p ↦ -H p
      smooth' := H.contDiff.neg
      torusPeriodic' := fun x m t ↦ by rw [H.torusPeriodic x m t]
      shiftPeriodic' := fun x t ↦ by rw [H.shiftPeriodic x t] }

@[simp] theorem neg_apply (H : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    (-H) p = -H p := rfl

instance : Sub (TorusPeriodicSmooth d θ a) where
  sub H₁ H₂ :=
    { toFun := fun p ↦ H₁ p - H₂ p
      smooth' := H₁.contDiff.sub H₂.contDiff
      torusPeriodic' := fun x m t ↦ by rw [H₁.torusPeriodic x m t, H₂.torusPeriodic x m t]
      shiftPeriodic' := fun x t ↦ by rw [H₁.shiftPeriodic x t, H₂.shiftPeriodic x t] }

@[simp] theorem sub_apply (H₁ H₂ : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    (H₁ - H₂) p = H₁ p - H₂ p := rfl

instance : SMul ℂ (TorusPeriodicSmooth d θ a) where
  smul c H :=
    { toFun := fun p ↦ c * H p
      smooth' := (contDiff_const (c := c)).mul H.contDiff
      torusPeriodic' := fun x m t ↦ by rw [H.torusPeriodic x m t]
      shiftPeriodic' := fun x t ↦ by rw [H.shiftPeriodic x t] }

@[simp] theorem smul_apply (c : ℂ) (H : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    (c • H) p = c * H p := rfl

instance : SMul ℝ (TorusPeriodicSmooth d θ a) where
  smul r H := (r : ℂ) • H

@[simp] theorem real_smul_apply (r : ℝ) (H : TorusPeriodicSmooth d θ a) (p : (Fin d → ℝ) × ℝ) :
    (r • H) p = (r : ℂ) * H p := rfl

instance : AddCommGroup (TorusPeriodicSmooth d θ a) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (TorusPeriodicSmooth d θ a) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

instance : Module ℝ (TorusPeriodicSmooth d θ a) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ (TorusPeriodicSmooth d θ a) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

/-- The $C^n$ seminorm on `TorusPeriodicSmooth d θ a` for $a > 0$. -/
def seminorm (ha : 0 < a) (n : ℕ) : Seminorm ℂ (TorusPeriodicSmooth d θ a) :=
  Seminorm.ofSMulLE (seminormVal n)
    (le_antisymm (seminormVal_le_bound n 0 fun _ ↦ by simp) (seminormVal_nonneg n 0))
    (fun H₁ H₂ ↦ seminormVal_le_bound n (H₁ + H₂) fun p ↦ by
      have hderiv : iteratedFDeriv ℝ n (fun q ↦ H₁ q + H₂ q) p =
          iteratedFDeriv ℝ n H₁ p + iteratedFDeriv ℝ n H₂ p :=
        iteratedFDeriv_add_apply (H₁.contDiff.of_le (mod_cast le_top)).contDiffAt
          (H₂.contDiff.of_le (mod_cast le_top)).contDiffAt
      change ‖iteratedFDeriv ℝ n (fun q ↦ H₁ q + H₂ q) p‖ ≤
        seminormVal n H₁ + seminormVal n H₂
      rw [hderiv]
      exact (norm_add_le _ _).trans
        (add_le_add (le_seminormVal ha n H₁ p) (le_seminormVal ha n H₂ p)))
    (fun c H ↦ seminormVal_le_bound n (c • H) fun p ↦ by
      let mulC : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight c |>.restrictScalars ℝ
      have hcomp : (fun q ↦ c * H q) = mulC ∘ H := by
        ext q; simp [mulC, mul_comm]
      have hle : ‖iteratedFDeriv ℝ n (fun q ↦ c * H q) p‖ ≤ ‖c‖ * ‖iteratedFDeriv ℝ n H p‖ := by
        rw [hcomp, mulC.iteratedFDeriv_comp_left (H.contDiff.of_le (mod_cast le_top)).contDiffAt
          le_rfl]
        have hnorm : ‖mulC‖ ≤ ‖c‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ ?_
          simp [mulC, mul_comm]
        exact (mulC.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      change ‖iteratedFDeriv ℝ n (fun q ↦ c * H q) p‖ ≤ ‖c‖ * seminormVal n H
      exact hle.trans (mul_le_mul_of_nonneg_left (le_seminormVal ha n H p) (norm_nonneg c)))

/-- Seminorm family on `TorusPeriodicSmooth d θ a` when `[Fact (0 < a)]`. -/
def seminormFamily (d : ℕ) (θ : Fin d → ℝ) (a : ℝ) [Fact (0 < a)] :
    SeminormFamily ℂ (TorusPeriodicSmooth d θ a) ℕ :=
  fun n ↦ seminorm Fact.out n

instance [Fact (0 < a)] : TopologicalSpace (TorusPeriodicSmooth d θ a) :=
  (seminormFamily d θ a).moduleFilterBasis.topology

/-- The topology on `TorusPeriodicSmooth d θ a` is induced by `seminormFamily d θ a`. -/
theorem withSeminorms (d : ℕ) (θ : Fin d → ℝ) (a : ℝ) [Fact (0 < a)] :
    WithSeminorms (seminormFamily d θ a) :=
  ⟨rfl⟩

instance [Fact (0 < a)] : IsTopologicalAddGroup (TorusPeriodicSmooth d θ a) :=
  (withSeminorms d θ a).isTopologicalAddGroup

instance [Fact (0 < a)] : ContinuousSMul ℂ (TorusPeriodicSmooth d θ a) :=
  (withSeminorms d θ a).continuousSMul

instance [Fact (0 < a)] : ContinuousSMul ℝ (TorusPeriodicSmooth d θ a) :=
  IsScalarTower.continuousSMul ℂ

instance [Fact (0 < a)] : LocallyConvexSpace ℝ (TorusPeriodicSmooth d θ a) :=
  (withSeminorms d θ a).toLocallyConvexSpace

instance [Fact (0 < a)] : T2Space (TorusPeriodicSmooth d θ a) := by
  have : T1Space (TorusPeriodicSmooth d θ a) :=
    (withSeminorms d θ a).T1_of_separating fun H hH ↦ by
      by_contra! hall
      apply hH
      ext p
      have h0 := hall 0
      have hle := le_seminormVal Fact.out 0 H p
      change seminormVal 0 H = 0 at h0
      rw [h0, norm_iteratedFDeriv_zero] at hle
      exact norm_le_zero_iff.mp hle
  exact inferInstance

/-- Pullback of a twisted periodic function along a coordinate reindexing
$\iota : \mathrm{Fin}\,d_1 \to \mathrm{Fin}\,d_2$ satisfying $\theta_1 = \theta_2 \circ \iota$. -/
def compIndexCLM [Fact (0 < a)] {d₁ d₂ : ℕ} {θ₁ : Fin d₁ → ℝ} {θ₂ : Fin d₂ → ℝ}
    (ι : Fin d₁ → Fin d₂) (hθ : ∀ i, θ₂ (ι i) = θ₁ i) :
    TorusPeriodicSmooth d₁ θ₁ a →L[ℂ] TorusPeriodicSmooth d₂ θ₂ a :=
  have ha : 0 < a := Fact.out
  let projL : ((Fin d₂ → ℝ) × ℝ) →L[ℝ] ((Fin d₁ → ℝ) × ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun i ↦
        (ContinuousLinearMap.proj (ι i)).comp (ContinuousLinearMap.fst ℝ (Fin d₂ → ℝ) ℝ))
      (ContinuousLinearMap.snd ℝ (Fin d₂ → ℝ) ℝ)
  let L : TorusPeriodicSmooth d₁ θ₁ a →ₗ[ℂ] TorusPeriodicSmooth d₂ θ₂ a :=
    { toFun H :=
        { toFun := fun p ↦ H (projL p)
          smooth' := H.contDiff.comp projL.contDiff
          torusPeriodic' := fun x m t ↦ by
            have heq : (fun i ↦ (x + fun j ↦ (m j : ℝ)) (ι i)) =
                (fun i ↦ x (ι i)) + (fun i ↦ (m (ι i) : ℝ)) := rfl
            change H (fun i ↦ (x + fun j ↦ (m j : ℝ)) (ι i), t) = H (fun i ↦ x (ι i), t)
            rw [heq]
            exact H.torusPeriodic (fun i ↦ x (ι i)) (fun i ↦ m (ι i)) t
          shiftPeriodic' := fun x t ↦ by
            have heq : (fun i ↦ (x + θ₂) (ι i)) = (fun i ↦ x (ι i)) + θ₁ := by
              ext i; simp [hθ i]
            change H (fun i ↦ (x + θ₂) (ι i), t + a) = H (fun i ↦ x (ι i), t)
            rw [heq]
            exact H.shiftPeriodic (fun i ↦ x (ι i)) t }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (withSeminorms d₁ θ₁ a)
        (withSeminorms d₂ θ₂ a) L fun n ↦ ?_
      let M : ℝ≥0 := ⟨‖projL‖ ^ n, by positivity⟩
      refine ⟨{n}, M, ?_⟩
      rw [Finset.sup_singleton]
      intro H
      refine seminormVal_le_bound n (L H) fun p ↦ ?_
      have hle : ‖iteratedFDeriv ℝ n (fun q ↦ H (projL q)) p‖ ≤
          ‖iteratedFDeriv ℝ n H (projL p)‖ * ‖projL‖ ^ n :=
        projL.norm_iteratedFDeriv_comp_right_le H.contDiff p (i := n) (mod_cast le_top)
      calc ‖iteratedFDeriv ℝ n (fun q ↦ H (projL q)) p‖
          ≤ ‖iteratedFDeriv ℝ n H (projL p)‖ * ‖projL‖ ^ n := hle
        _ = (M : ℝ) * ‖iteratedFDeriv ℝ n H (projL p)‖ := by
            change _ = ‖projL‖ ^ n * _; ring
        _ ≤ (M : ℝ) * seminormVal n H := by
            gcongr; exact le_seminormVal ha n H (projL p) }

@[simp]
theorem compIndexCLM_apply [Fact (0 < a)] {d₁ d₂ : ℕ} {θ₁ : Fin d₁ → ℝ} {θ₂ : Fin d₂ → ℝ}
    (ι : Fin d₁ → Fin d₂) (hθ : ∀ i, θ₂ (ι i) = θ₁ i) (H : TorusPeriodicSmooth d₁ θ₁ a)
    (p : (Fin d₂ → ℝ) × ℝ) :
    compIndexCLM ι hθ H p = H (fun i ↦ p.1 (ι i), p.2) := rfl

end TorusPeriodicSmooth

end PeriodicSchauder
