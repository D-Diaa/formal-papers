/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Anisotropic Mixed `ℓ_p(ℓ_∞)` Weighted Trajectory Spaces

This module defines the anisotropic mixed $\ell_p(\ell_\infty)$ weighted trajectory space
`PaperLib.NormedSpace.WeightedTrajectory` over arbitrary universe-polymorphic finite index types
`ι` and `τ` under standard Lean axioms:

1. **Component supremum and anisotropic path norms**: `PaperLib.NormedSpace.compSupNorm`,
   `PaperLib.NormedSpace.pathNorm`, and `PaperLib.NormedSpace.pathDist`, together with their
   nonnegativity, definiteness, symmetry, homogeneity, and triangle-inequality properties.
2. **Positive fallback weights and `PiLp` scaling**: `PaperLib.NormedSpace.effKappa`,
   `PaperLib.NormedSpace.effLam`, and the linear equivalence
   `PaperLib.NormedSpace.WeightedTrajectory.scaleToModel` onto `PiLp (ENNReal.ofReal (max p 1))`
   of `PiLp ⊤`, equipping `WeightedTrajectory κ lam p` unconditionally with
   `NormedAddCommGroup`, `NormedSpace ℝ`, `FiniteDimensional ℝ`, `MeasurableSpace`, and
   `BorelSpace` instances that recover `pathNorm` and `pathDist` whenever `1 ≤ p` and all weights
   are positive.
3. **Dual pairing, dual norm, and gradient representation**:
   `PaperLib.NormedSpace.WeightedTrajectory.basisTrajectory`, the Euclidean pairing
   `PaperLib.NormedSpace.WeightedTrajectory.pathInner`, the continuous linear functional
   `PaperLib.NormedSpace.WeightedTrajectory.pathPairingCLM`, the conjugate dual norm
   `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm` (via `Real.conjExponent`), the explicit
   dual-norm maximizer `PaperLib.NormedSpace.WeightedTrajectory.pathDualMaximizer`, and the
   coordinate gradient `PaperLib.NormedSpace.WeightedTrajectory.pathGrad`.

## Main definitions

* `PaperLib.NormedSpace.compSupNorm`, `PaperLib.NormedSpace.pathNorm`,
  `PaperLib.NormedSpace.pathDist`: time-weighted $\ell_\infty$ component seminorm and anisotropic
  mixed $\ell_p(\ell_\infty)$ path norm and distance.
* `PaperLib.NormedSpace.effKappa`, `PaperLib.NormedSpace.effLam`: strictly positive fallback
  weights coinciding with positive weights.
* `PaperLib.NormedSpace.WeightedTrajectory`: trajectory carrier `ι → τ → ℝ` equipped with
  unconditional `AddCommGroup`, `Module ℝ`, `FiniteDimensional ℝ`, `NormedAddCommGroup`,
  `NormedSpace ℝ`, `MeasurableSpace`, and `BorelSpace` instances.
* `PaperLib.NormedSpace.WeightedTrajectory.toRawLinearEquiv`,
  `PaperLib.NormedSpace.WeightedTrajectory.scaleToModel`: coordinate and `PiLp` scaling linear
  equivalences.
* `PaperLib.NormedSpace.WeightedTrajectory.basisTrajectory`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathInner`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualMaximizer`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathGrad`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathPairingCLM`: basis trajectories, Euclidean
  pairing, conjugate dual norm, dual-norm maximizer, coordinate gradient, and dual CLM.

## Main results

* `PaperLib.NormedSpace.compSupNorm_nonneg`, `PaperLib.NormedSpace.compSupNorm_eq_zero_iff`,
  `PaperLib.NormedSpace.compSupNorm_neg`, `PaperLib.NormedSpace.compSupNorm_smul`,
  `PaperLib.NormedSpace.compSupNorm_add_le`, `PaperLib.NormedSpace.pathNorm_nonneg`,
  `PaperLib.NormedSpace.pathDist_self`, `PaperLib.NormedSpace.pathDist_comm`: basic seminorm and
  metric properties.
* `PaperLib.NormedSpace.WeightedTrajectory.norm_eq_pathNorm`,
  `PaperLib.NormedSpace.WeightedTrajectory.dist_eq_pathDist`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathNorm_eq_zero_iff`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathNorm_smul`: agreement with `pathNorm` and
  `pathDist` when `1 ≤ p` and all weights are positive.
* `PaperLib.NormedSpace.WeightedTrajectory.eq_sum_basisTrajectory`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm_nonneg`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm_zero`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm_pos_of_ne_zero`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualNorm_eq_zero_iff`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualMaximizer_zero`,
  `PaperLib.NormedSpace.WeightedTrajectory.pathDualMaximizer_of_ne_zero`: basis expansion,
  pairing bilinearity, dual-norm definiteness, and explicit dual-norm maximizer formula.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 3, ISBN
  0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, Ch. 1 and Ch. 4, ISBN
  0-07-054236-8, Zbl 0867.46001.

## Tags

weighted trajectory space, mixed norm, anisotropic norm, dual norm, finite-dimensional normed space
-/

public section

noncomputable section

open MeasureTheory

namespace PaperLib

namespace NormedSpace

section ComponentAndPathNorms

/-- Time-weighted $\ell_\infty$ component seminorm
$\max_{t \in \tau} \kappa_t |x_t|$ on `τ → ℝ`. -/
@[expose]
def compSupNorm {τ : Type*} [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (x : τ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t ↦ κ t * |x t|)

theorem compSupNorm_def {τ : Type*} [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (x : τ → ℝ) :
    compSupNorm κ x = Finset.univ.sup' Finset.univ_nonempty (fun t ↦ κ t * |x t|) :=
  rfl

/-- Each weighted coordinate displacement `κ t * |x t|` is bounded by `compSupNorm κ x`. -/
theorem mul_abs_le_compSupNorm {τ : Type*} [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (x : τ → ℝ)
    (t : τ) : κ t * |x t| ≤ compSupNorm κ x := by
  rw [compSupNorm_def]
  exact Finset.le_sup' (fun s ↦ κ s * |x s|) (Finset.mem_univ t)

/-- Nonnegativity of `compSupNorm κ x` under nonnegative weights `0 ≤ κ t`. -/
theorem compSupNorm_nonneg {τ : Type*} [Fintype τ] [Nonempty τ] {κ : τ → ℝ} (hκ : ∀ t, 0 ≤ κ t)
    (x : τ → ℝ) : 0 ≤ compSupNorm κ x := by
  obtain ⟨t⟩ := ‹Nonempty τ›
  exact (mul_nonneg (hκ t) (abs_nonneg (x t))).trans (mul_abs_le_compSupNorm κ x t)

/-- Definiteness of `compSupNorm κ` under strictly positive weights `0 < κ t`. -/
theorem compSupNorm_eq_zero_iff {τ : Type*} [Fintype τ] [Nonempty τ] {κ : τ → ℝ}
    (hκ : ∀ t, 0 < κ t) (x : τ → ℝ) : compSupNorm κ x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ funext fun t ↦ ?_, fun h ↦ by subst h; simp [compSupNorm_def]⟩
  have habs : |x t| ≤ 0 := nonpos_of_mul_nonpos_right (h0 ▸ mul_abs_le_compSupNorm κ x t) (hκ t)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

/-- Negation invariance of `compSupNorm κ`. -/
theorem compSupNorm_neg {τ : Type*} [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (x : τ → ℝ) :
    compSupNorm κ (-x) = compSupNorm κ x := by
  simp only [compSupNorm_def, Pi.neg_apply, abs_neg]

/-- Absolute homogeneity of `compSupNorm κ`. -/
theorem compSupNorm_smul {τ : Type*} [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (c : ℝ)
    (x : τ → ℝ) : compSupNorm κ (c • x) = |c| * compSupNorm κ x := by
  refine le_antisymm ?_ ?_
  · rw [compSupNorm_def]
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    exact (by rw [Pi.smul_apply, smul_eq_mul, abs_mul]; ring :
      κ t * |(c • x) t| = |c| * (κ t * |x t|)).trans_le
        (mul_le_mul_of_nonneg_left (mul_abs_le_compSupNorm κ x t) (abs_nonneg c))
  · obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s ↦ κ s * |x s|)
    rw [← compSupNorm_def] at ht
    exact (by rw [ht, Pi.smul_apply, smul_eq_mul, abs_mul]; ring :
      |c| * compSupNorm κ x = κ t * |(c • x) t|).trans_le (mul_abs_le_compSupNorm κ (c • x) t)

/-- Subadditivity of `compSupNorm κ` under nonnegative weights `0 ≤ κ t`. -/
theorem compSupNorm_add_le {τ : Type*} [Fintype τ] [Nonempty τ] {κ : τ → ℝ} (hκ : ∀ t, 0 ≤ κ t)
    (x y : τ → ℝ) : compSupNorm κ (x + y) ≤ compSupNorm κ x + compSupNorm κ y := by
  rw [compSupNorm_def]
  refine Finset.sup'_le _ _ fun t _ ↦ ?_
  exact ((mul_le_mul_of_nonneg_left (abs_add_le (x t) (y t)) (hκ t)).trans_eq
    (mul_add _ _ _)).trans
    (add_le_add (mul_abs_le_compSupNorm κ x t) (mul_abs_le_compSupNorm κ y t))

/-- Anisotropic mixed $\ell_p(\ell_\infty)$ path norm
$\|\Delta\|_{\kappa,\lambda,p} = (\sum_i (\lambda_i \max_t \kappa_t |\Delta_t^i|)^p)^{1/p}$
on `ι → τ → ℝ`. -/
@[expose]
def pathNorm {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (lam : ι → ℝ)
    (p : ℝ) (Δ : ι → τ → ℝ) : ℝ :=
  (∑ i : ι, (lam i * compSupNorm κ (Δ i)) ^ p) ^ (1 / p)

theorem pathNorm_def {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (lam : ι → ℝ)
    (p : ℝ) (Δ : ι → τ → ℝ) :
    pathNorm κ lam p Δ = (∑ i : ι, (lam i * compSupNorm κ (Δ i)) ^ p) ^ (1 / p) :=
  rfl

/-- Nonnegativity of `pathNorm κ lam p` under nonnegative weights `0 ≤ κ t` and `0 ≤ lam i`. -/
theorem pathNorm_nonneg {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] {κ : τ → ℝ}
    {lam : ι → ℝ} (hκ : ∀ t, 0 ≤ κ t) (hlam : ∀ i, 0 ≤ lam i) (p : ℝ) (Δ : ι → τ → ℝ) :
    0 ≤ pathNorm κ lam p Δ := by
  rw [pathNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg (mul_nonneg (hlam i) (compSupNorm_nonneg hκ (Δ i))) p) (1 / p)

/-- Anisotropic path distance $d_{\kappa,\lambda}(X, Y) = \|X - Y\|_{\kappa,\lambda,p}$ on
`ι → τ → ℝ`. -/
@[expose]
def pathDist {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (lam : ι → ℝ)
    (p : ℝ) (X Y : ι → τ → ℝ) : ℝ :=
  pathNorm κ lam p (X - Y)

theorem pathDist_def {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ) (lam : ι → ℝ)
    (p : ℝ) (X Y : ι → τ → ℝ) : pathDist κ lam p X Y = pathNorm κ lam p (X - Y) :=
  rfl

/-- Zero self-distance for `pathDist κ lam p` when `p ≠ 0`. -/
theorem pathDist_self {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ)
    (lam : ι → ℝ) {p : ℝ} (hp : p ≠ 0) (X : ι → τ → ℝ) : pathDist κ lam p X X = 0 := by
  rw [pathDist_def, sub_self, pathNorm_def]
  have hc0 : compSupNorm κ (0 : τ → ℝ) = 0 := by simp [compSupNorm_def]
  simp [hc0, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- Symmetry of `pathDist κ lam p`. -/
theorem pathDist_comm {ι τ : Type*} [Fintype ι] [Fintype τ] [Nonempty τ] (κ : τ → ℝ)
    (lam : ι → ℝ) (p : ℝ) (X Y : ι → τ → ℝ) :
    pathDist κ lam p X Y = pathDist κ lam p Y X := by
  rw [pathDist_def, pathDist_def, pathNorm_def, pathNorm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (X - Y) i = -(Y - X) i from (neg_sub (Y i) (X i)).symm, compSupNorm_neg]

/-- Positive fallback time weight coinciding with `κ t` whenever `0 < κ t`. -/
@[expose]
def effKappa {τ : Type*} (κ : τ → ℝ) (t : τ) : ℝ :=
  if 0 < κ t then κ t else 1

theorem effKappa_def {τ : Type*} (κ : τ → ℝ) (t : τ) :
    effKappa κ t = if 0 < κ t then κ t else 1 :=
  rfl

/-- Strict positivity of the fallback time weight `effKappa κ t`. -/
theorem effKappa_pos {τ : Type*} (κ : τ → ℝ) (t : τ) : 0 < effKappa κ t := by
  rw [effKappa_def]
  split_ifs with h
  exacts [h, zero_lt_one]

/-- Agreement `effKappa κ t = κ t` whenever `0 < κ t`. -/
theorem effKappa_eq_of_pos {τ : Type*} {κ : τ → ℝ} {t : τ} (ht : 0 < κ t) :
    effKappa κ t = κ t := by
  rw [effKappa_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Positive fallback component scale coinciding with `lam i` whenever `0 < lam i`. -/
@[expose]
def effLam {ι : Type*} (lam : ι → ℝ) (i : ι) : ℝ :=
  if 0 < lam i then lam i else 1

theorem effLam_def {ι : Type*} (lam : ι → ℝ) (i : ι) :
    effLam lam i = if 0 < lam i then lam i else 1 :=
  rfl

/-- Strict positivity of the fallback component scale `effLam lam i`. -/
theorem effLam_pos {ι : Type*} (lam : ι → ℝ) (i : ι) : 0 < effLam lam i := by
  rw [effLam_def]
  split_ifs with h
  exacts [h, zero_lt_one]

/-- Agreement `effLam lam i = lam i` whenever `0 < lam i`. -/
theorem effLam_eq_of_pos {ι : Type*} {lam : ι → ℝ} {i : ι} (hi : 0 < lam i) :
    effLam lam i = lam i := by
  rw [effLam_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

end ComponentAndPathNorms

/-- Trajectory carrier `ι → τ → ℝ` equipped with the anisotropic mixed $\ell_p(\ell_\infty)$
metric induced by `(κ, lam, p)` when `1 ≤ p` and `0 < κ t, 0 < lam i` (falling back to unit
positive weights and exponent `max p 1` outside that domain so all metric, normed-space,
finite-dimensional, and Borel instances synthesize unconditionally). -/
@[ext]
structure WeightedTrajectory {ι τ : Type*} (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ) where
  /-- Construct a trajectory from its underlying coordinate array. -/
  ofRaw ::
  /-- Extract the coordinate array of a trajectory. -/
  toRaw : ι → τ → ℝ

namespace WeightedTrajectory

section AlgebraicInstances

variable {ι τ : Type*} {κ : τ → ℝ} {lam : ι → ℝ} {p : ℝ}

/-- Coordinate evaluation of a `WeightedTrajectory`. -/
instance instCoeFun : CoeFun (WeightedTrajectory κ lam p) (fun _ ↦ ι → τ → ℝ) where
  coe := WeightedTrajectory.toRaw

@[simp]
theorem coe_ofRaw (x : ι → τ → ℝ) :
    (WeightedTrajectory.ofRaw x : WeightedTrajectory κ lam p).toRaw = x :=
  rfl

@[simp]
theorem ofRaw_toRaw (X : WeightedTrajectory κ lam p) :
    WeightedTrajectory.ofRaw X.toRaw = X :=
  rfl

instance instZero : Zero (WeightedTrajectory κ lam p) := ⟨⟨0⟩⟩

instance instAdd : Add (WeightedTrajectory κ lam p) := ⟨fun X Y ↦ ⟨X.toRaw + Y.toRaw⟩⟩

instance instNeg : Neg (WeightedTrajectory κ lam p) := ⟨fun X ↦ ⟨-X.toRaw⟩⟩

instance instSub : Sub (WeightedTrajectory κ lam p) := ⟨fun X Y ↦ ⟨X.toRaw - Y.toRaw⟩⟩

instance instSMulNat : SMul ℕ (WeightedTrajectory κ lam p) :=
  ⟨fun n X ↦ ⟨n • X.toRaw⟩⟩

instance instSMulInt : SMul ℤ (WeightedTrajectory κ lam p) :=
  ⟨fun n X ↦ ⟨n • X.toRaw⟩⟩

instance instSMulReal : SMul ℝ (WeightedTrajectory κ lam p) :=
  ⟨fun c X ↦ ⟨c • X.toRaw⟩⟩

@[simp] theorem toRaw_zero : (0 : WeightedTrajectory κ lam p).toRaw = 0 := rfl

@[simp] theorem toRaw_add (X Y : WeightedTrajectory κ lam p) :
    (X + Y).toRaw = X.toRaw + Y.toRaw := rfl

@[simp] theorem toRaw_neg (X : WeightedTrajectory κ lam p) : (-X).toRaw = -X.toRaw := rfl

@[simp] theorem toRaw_sub (X Y : WeightedTrajectory κ lam p) :
    (X - Y).toRaw = X.toRaw - Y.toRaw := rfl

@[simp] theorem toRaw_smul (c : ℝ) (X : WeightedTrajectory κ lam p) :
    (c • X).toRaw = c • X.toRaw := rfl

instance instAddCommGroup : AddCommGroup (WeightedTrajectory κ lam p) :=
  Function.Injective.addCommGroup WeightedTrajectory.toRaw
    (fun _ _ h ↦ WeightedTrajectory.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (WeightedTrajectory κ lam p) :=
  Function.Injective.module ℝ
    { toFun := WeightedTrajectory.toRaw, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WeightedTrajectory.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence between `WeightedTrajectory κ lam p` and `ι → τ → ℝ`. -/
@[expose]
def toRawLinearEquiv : WeightedTrajectory κ lam p ≃ₗ[ℝ] (ι → τ → ℝ) where
  toFun := WeightedTrajectory.toRaw
  invFun := WeightedTrajectory.ofRaw
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toRawLinearEquiv_apply (X : WeightedTrajectory κ lam p) :
    toRawLinearEquiv X = X.toRaw :=
  rfl

@[simp]
theorem toRawLinearEquiv_symm_apply (x : ι → τ → ℝ) :
    (toRawLinearEquiv.symm x : WeightedTrajectory κ lam p) = WeightedTrajectory.ofRaw x :=
  rfl

/-- Finite-dimensional real vector-space instance on `WeightedTrajectory κ lam p`. -/
instance instFiniteDimensional [Finite ι] [Finite τ] :
    FiniteDimensional ℝ (WeightedTrajectory κ lam p) :=
  LinearEquiv.finiteDimensional (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).symm

/-- Standard coordinate basis trajectory `e_{i,t}` in `WeightedTrajectory κ lam p`. -/
def basisTrajectory (i : ι) (t : τ) : WeightedTrajectory κ lam p :=
  let _ := Classical.decEq ι
  let _ := Classical.decEq τ
  WeightedTrajectory.ofRaw fun i' t' ↦ if i' = i ∧ t' = t then 1 else 0

@[simp, grind =]
theorem basisTrajectory_toRaw [DecidableEq ι] [DecidableEq τ] (i i' : ι) (t t' : τ) :
    (basisTrajectory (κ := κ) (lam := lam) (p := p) i t).toRaw i' t' =
      if i' = i ∧ t' = t then 1 else 0 := by
  dsimp only [basisTrajectory]
  split_ifs <;> rfl

end AlgebraicInstances

section NormedAndBorelInstances

variable {ι τ : Type*} [Fintype ι] [Fintype τ] {κ : τ → ℝ} {lam : ι → ℝ} {p : ℝ}

local instance instFactOneLeMax (p : ℝ) : Fact (1 ≤ ENNReal.ofReal (max p 1)) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_max_right p 1)⟩

/-- Scaling linear isomorphism onto the nested `PiLp` model space inducing the anisotropic
norm. -/
@[expose]
def scaleToModel (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ) :
    WeightedTrajectory κ lam p ≃ₗ[ℝ]
      PiLp (ENNReal.ofReal (max p 1)) (fun _ : ι ↦ PiLp ⊤ (fun _ : τ ↦ ℝ)) where
  toFun X := WithLp.toLp (ENNReal.ofReal (max p 1)) fun i ↦
    WithLp.toLp ⊤ fun t ↦ effLam lam i * effKappa κ t * X.toRaw i t
  invFun Y := WeightedTrajectory.ofRaw fun i t ↦
    (WithLp.ofLp (WithLp.ofLp Y i) t) / (effLam lam i * effKappa κ t)
  left_inv X := by
    ext i t
    have hpos : effLam lam i * effKappa κ t ≠ 0 :=
      (mul_pos (effLam_pos lam i) (effKappa_pos κ t)).ne'
    simp [mul_div_cancel_left₀ _ hpos]
  right_inv Y := by
    ext i t
    have hpos : effLam lam i * effKappa κ t ≠ 0 :=
      (mul_pos (effLam_pos lam i) (effKappa_pos κ t)).ne'
    simp [mul_div_cancel₀ _ hpos]
  map_add' X Y := by
    ext i t
    simp [mul_add]
  map_smul' c X := by
    ext i t
    simp [smul_eq_mul]
    ring

omit [Fintype ι] [Fintype τ] in
theorem scaleToModel_apply (X : WeightedTrajectory κ lam p) (i : ι) (t : τ) :
    WithLp.ofLp (WithLp.ofLp (scaleToModel κ lam p X) i) t =
      effLam lam i * effKappa κ t * X.toRaw i t :=
  rfl

omit [Fintype ι] [Fintype τ] in
theorem scaleToModel_symm_apply
    (Y : PiLp (ENNReal.ofReal (max p 1)) (fun _ : ι ↦ PiLp ⊤ (fun _ : τ ↦ ℝ))) :
    (scaleToModel κ lam p).symm Y = WeightedTrajectory.ofRaw fun i t ↦
      (WithLp.ofLp (WithLp.ofLp Y i) t) / (effLam lam i * effKappa κ t) :=
  rfl

/-- Normed additive commutative group structure on `WeightedTrajectory κ lam p` induced by
`scaleToModel`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedTrajectory κ lam p) :=
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  NormedAddCommGroup.induced (WeightedTrajectory κ lam p)
    (PiLp (ENNReal.ofReal (max p 1)) (fun _ : ι ↦ PiLp ⊤ (fun _ : τ ↦ ℝ)))
    (scaleToModel κ lam p).toAddMonoidHom (scaleToModel κ lam p).injective

/-- Real normed-space structure on `WeightedTrajectory κ lam p`. -/
instance instNormedSpace : NormedSpace ℝ (WeightedTrajectory κ lam p) :=
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  _root_.NormedSpace.induced ℝ (WeightedTrajectory κ lam p)
    (PiLp (ENNReal.ofReal (max p 1)) (fun _ : ι ↦ PiLp ⊤ (fun _ : τ ↦ ℝ)))
    (scaleToModel κ lam p).toLinearMap

/-- Borel $\sigma$-algebra on `WeightedTrajectory κ lam p`. -/
instance instMeasurableSpace : MeasurableSpace (WeightedTrajectory κ lam p) :=
  borel (WeightedTrajectory κ lam p)

/-- `WeightedTrajectory κ lam p` is a Borel measurable space. -/
instance instBorelSpace : BorelSpace (WeightedTrajectory κ lam p) :=
  ⟨rfl⟩

section NormIdentities

variable [Nonempty τ]

/-- When `1 ≤ p` and all weights `κ t, lam i` are positive, the norm on
`WeightedTrajectory κ lam p` equals `pathNorm κ lam p`. -/
theorem norm_eq_pathNorm (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (Δ : WeightedTrajectory κ lam p) :
    ‖Δ‖ = pathNorm κ lam p Δ.toRaw := by
  let _ : Fact (1 ≤ ENNReal.ofReal (max p 1)) := instFactOneLeMax p
  have hp0 : 0 < (ENNReal.ofReal (max p 1)).toReal := by
    rw [ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_right p 1))]
    exact lt_of_lt_of_le zero_lt_one (le_max_right p 1)
  change ‖scaleToModel κ lam p Δ‖ = pathNorm κ lam p Δ.toRaw
  rw [PiLp.norm_eq_sum hp0,
    ENNReal.toReal_ofReal (le_trans zero_le_one (le_max_right p 1)), pathNorm_def]
  have hmax : max p 1 = p := max_eq_left hp
  have h1 : 1 / max p 1 = 1 / p := by rw [hmax]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ‖((scaleToModel κ lam p) Δ).ofLp i‖ = lam i * compSupNorm κ (Δ.toRaw i) := by
    rw [PiLp.norm_eq_ciSup]
    have hcomp : ∀ t : τ,
        ‖WithLp.ofLp (WithLp.ofLp (scaleToModel κ lam p Δ) i) t‖ =
          lam i * (κ t * |Δ.toRaw i t|) := fun t ↦ by
      change |effLam lam i * effKappa κ t * Δ.toRaw i t| = lam i * (κ t * |Δ.toRaw i t|)
      rw [effKappa_eq_of_pos (hκ t), effLam_eq_of_pos (hlam i), abs_mul, abs_mul,
        abs_of_pos (hlam i), abs_of_pos (hκ t), mul_assoc]
    simp_rw [hcomp]
    rw [← Finset.sup'_univ_eq_ciSup, compSupNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun s ↦ κ s * |Δ.toRaw i s|) (Finset.mem_univ t)) (hlam i).le) ?_
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun s ↦ κ s * |Δ.toRaw i s|)
    rw [ht]
    exact Finset.le_sup' (fun s ↦ lam i * (κ s * |Δ.toRaw i s|)) (Finset.mem_univ t)
  rw [hi, hmax]

/-- When `1 ≤ p` and all weights `κ t, lam i` are positive, the metric on
`WeightedTrajectory κ lam p` equals `pathDist κ lam p`. -/
theorem dist_eq_pathDist (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (X Y : WeightedTrajectory κ lam p) :
    dist X Y = pathDist κ lam p X.toRaw Y.toRaw := by
  rw [dist_eq_norm, norm_eq_pathNorm hp hκ hlam, pathDist_def]
  rfl

/-- Definiteness of `pathNorm κ lam p` when `1 ≤ p` and `0 < κ t, 0 < lam i`. -/
theorem pathNorm_eq_zero_iff (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    (Δ : ι → τ → ℝ) : pathNorm κ lam p Δ = 0 ↔ Δ = 0 := by
  rw [← coe_ofRaw (κ := κ) (lam := lam) (p := p) Δ, ← norm_eq_pathNorm hp hκ hlam, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WeightedTrajectory.toRaw h, fun h ↦ WeightedTrajectory.ext h⟩

/-- Absolute homogeneity of `pathNorm κ lam p` when `1 ≤ p` and `0 < κ t, 0 < lam i`. -/
theorem pathNorm_smul (hp : 1 ≤ p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i) (c : ℝ)
    (Δ : ι → τ → ℝ) : pathNorm κ lam p (c • Δ) = |c| * pathNorm κ lam p Δ := by
  have h1 := norm_eq_pathNorm hp hκ hlam (c • WeightedTrajectory.ofRaw Δ)
  have h2 := norm_eq_pathNorm hp hκ hlam (WeightedTrajectory.ofRaw Δ)
  rw [toRaw_smul, coe_ofRaw] at h1
  rw [coe_ofRaw] at h2
  rw [← h1, norm_smul, Real.norm_eq_abs, h2]

end NormIdentities

section BasisAndDualGeometry

/-- Coordinate basis expansion $\Delta = \sum_{i,t} \Delta_t^i e_{i,t}$ in
`WeightedTrajectory κ lam p`. -/
theorem eq_sum_basisTrajectory (Δ : WeightedTrajectory κ lam p) :
    Δ = ∑ i : ι, ∑ t : τ, Δ.toRaw i t • basisTrajectory i t := by
  classical
  ext i' t'
  let φ := (toRawLinearEquiv (κ := κ) (lam := lam) (p := p)).toLinearMap
  change Δ.toRaw i' t' = φ (∑ i : ι, ∑ t : τ, Δ.toRaw i t • basisTrajectory i t) i' t'
  simp [φ, toRawLinearEquiv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisTrajectory_toRaw, mul_ite, ite_and]

/-- Euclidean pairing $\langle G, \Delta \rangle = \sum_{i \in \iota} \sum_{t \in \tau}
G_t^i \Delta_t^i$ on `WeightedTrajectory κ lam p`. -/
@[expose]
def pathInner (G Δ : WeightedTrajectory κ lam p) : ℝ :=
  ∑ i : ι, ∑ t : τ, G.toRaw i t * Δ.toRaw i t

theorem pathInner_def (G Δ : WeightedTrajectory κ lam p) :
    pathInner G Δ = ∑ i : ι, ∑ t : τ, G.toRaw i t * Δ.toRaw i t :=
  rfl

@[simp, grind =]
theorem pathInner_zero_right (G : WeightedTrajectory κ lam p) : pathInner G 0 = 0 := by
  simp [pathInner_def]

@[simp, grind =]
theorem pathInner_zero_left (Δ : WeightedTrajectory κ lam p) : pathInner 0 Δ = 0 := by
  simp [pathInner_def]

/-- Additivity of `pathInner` in its second argument. -/
theorem pathInner_add_right (G Δ₁ Δ₂ : WeightedTrajectory κ lam p) :
    pathInner G (Δ₁ + Δ₂) = pathInner G Δ₁ + pathInner G Δ₂ := by
  simp only [pathInner_def, toRaw_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Additivity of `pathInner` in its first argument. -/
theorem pathInner_add_left (G₁ G₂ Δ : WeightedTrajectory κ lam p) :
    pathInner (G₁ + G₂) Δ = pathInner G₁ Δ + pathInner G₂ Δ := by
  simp only [pathInner_def, toRaw_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pathInner` in its second argument. -/
theorem pathInner_smul_right (G : WeightedTrajectory κ lam p) (c : ℝ)
    (Δ : WeightedTrajectory κ lam p) : pathInner G (c • Δ) = c * pathInner G Δ := by
  simp only [pathInner_def, toRaw_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Scalar homogeneity of `pathInner` in its first argument. -/
theorem pathInner_smul_left (c : ℝ) (G Δ : WeightedTrajectory κ lam p) :
    pathInner (c • G) Δ = c * pathInner G Δ := by
  simp only [pathInner_def, toRaw_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring

/-- Negation in the second argument of `pathInner`. -/
theorem pathInner_neg_right (G Δ : WeightedTrajectory κ lam p) :
    pathInner G (-Δ) = -pathInner G Δ := by
  simpa using pathInner_smul_right G (-1) Δ

/-- Negation in the first argument of `pathInner`. -/
theorem pathInner_neg_left (G Δ : WeightedTrajectory κ lam p) :
    pathInner (-G) Δ = -pathInner G Δ := by
  simpa using pathInner_smul_left (-1) G Δ

/-- Dual norm
$\|G\|_{\kappa,\lambda,p}^\ast = (\sum_i (\sum_t |G_t^i| / (\lambda_i \kappa_t))^q)^{1/q}$
on `WeightedTrajectory κ lam p` for Hölder conjugate exponent `q = Real.conjExponent p`. -/
@[expose]
def pathDualNorm (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) : ℝ :=
  let q := Real.conjExponent p
  (∑ i : ι, (∑ t : τ, |G.toRaw i t| / (lam i * κ t)) ^ q) ^ (1 / q)

theorem pathDualNorm_def (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) :
    pathDualNorm κ lam p G =
      (∑ i : ι, (∑ t : τ, |G.toRaw i t| / (lam i * κ t)) ^ Real.conjExponent p) ^
        (1 / Real.conjExponent p) :=
  rfl

/-- Nonnegativity of `pathDualNorm κ lam p G` under nonnegative weights `0 ≤ κ t, 0 ≤ lam i`. -/
theorem pathDualNorm_nonneg {κ : τ → ℝ} {lam : ι → ℝ} (hκ : ∀ t, 0 ≤ κ t)
    (hlam : ∀ i, 0 ≤ lam i) (p : ℝ) (G : WeightedTrajectory κ lam p) :
    0 ≤ pathDualNorm κ lam p G := by
  rw [pathDualNorm_def]
  refine Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg ?_ _) _
  exact Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (mul_nonneg (hlam i) (hκ t))

/-- For `1 < p`, the dual norm of the zero trajectory vanishes. -/
theorem pathDualNorm_zero (hp : 1 < p) (κ : τ → ℝ) (lam : ι → ℝ) :
    pathDualNorm κ lam p (0 : WeightedTrajectory κ lam p) = 0 := by
  have hq : Real.conjExponent p ≠ 0 :=
    (zero_lt_one.trans (Real.HolderConjugate.conjExponent hp).symm.lt).ne'
  rw [pathDualNorm_def]
  simp [Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

/-- Under strictly positive weights `0 < κ t, 0 < lam i`, any nonzero `G` has strictly positive
dual norm. -/
theorem pathDualNorm_pos_of_ne_zero {κ : τ → ℝ} {lam : ι → ℝ} (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {G : WeightedTrajectory κ lam p} (hG : G ≠ 0) :
    0 < pathDualNorm κ lam p G := by
  obtain ⟨i₀, t₀, hGt₀⟩ : ∃ (i : ι) (t : τ), G.toRaw i t ≠ 0 := by
    by_contra! h
    exact hG (WeightedTrajectory.ext (funext fun i ↦ funext fun t ↦ h i t))
  have ha_nonneg : ∀ i : ι, 0 ≤ ∑ t : τ, |G.toRaw i t| / (lam i * κ t) := fun i ↦
    Finset.sum_nonneg fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i) (hκ t)).le
  have ha_pos : 0 < ∑ t : τ, |G.toRaw i₀ t| / (lam i₀ * κ t) :=
    lt_of_lt_of_le (div_pos (abs_pos.mpr hGt₀) (mul_pos (hlam i₀) (hκ t₀)))
      (Finset.single_le_sum (fun t _ ↦ div_nonneg (abs_nonneg _) (mul_pos (hlam i₀) (hκ t)).le)
        (Finset.mem_univ t₀))
  rw [pathDualNorm_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos ha_pos _)
    (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (ha_nonneg i) _) (Finset.mem_univ i₀))) _

/-- Definiteness of `pathDualNorm` for `1 < p` and `0 < κ t, 0 < lam i`. -/
theorem pathDualNorm_eq_zero_iff (hp : 1 < p) {κ : τ → ℝ} {lam : ι → ℝ} (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) (G : WeightedTrajectory κ lam p) :
    pathDualNorm κ lam p G = 0 ↔ G = 0 :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (pathDualNorm_pos_of_ne_zero hκ hlam hne).ne' h0,
   fun h ↦ h ▸ pathDualNorm_zero hp κ lam⟩

/-- Explicit dual-norm maximizer map on `WeightedTrajectory κ lam p`. -/
def pathDualMaximizer (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) : WeightedTrajectory κ lam p :=
  have := Classical.decEq (WeightedTrajectory κ lam p)
  if G = 0 then 0
  else
    let q := Real.conjExponent p
    let A := pathDualNorm κ lam p G
    WeightedTrajectory.ofRaw fun i t ↦
      let a_i := ∑ s : τ, |G.toRaw i s| / (lam i * κ s)
      let r_i := a_i ^ (q - 1) / A ^ (q - 1)
      (r_i / (lam i * κ t)) * Real.sign (G.toRaw i t)

/-- Vanishing of `pathDualMaximizer κ lam p` at the zero trajectory. -/
theorem pathDualMaximizer_zero (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ) :
    pathDualMaximizer κ lam p (0 : WeightedTrajectory κ lam p) = 0 := by
  classical
  simp [pathDualMaximizer]

private lemma pathDualMaximizer_eq (κ : τ → ℝ) (lam : ι → ℝ) (p : ℝ)
    (G : WeightedTrajectory κ lam p) :
    pathDualMaximizer κ lam p G =
      (let _ := Classical.decEq (WeightedTrajectory κ lam p)
       if G = 0 then 0
       else WeightedTrajectory.ofRaw fun i t ↦
         (((∑ s : τ, |G.toRaw i s| / (lam i * κ s)) ^ (Real.conjExponent p - 1) /
             (pathDualNorm κ lam p G) ^ (Real.conjExponent p - 1)) / (lam i * κ t)) *
           Real.sign (G.toRaw i t)) :=
  rfl

/-- Explicit coordinate formula for `pathDualMaximizer` away from `G = 0`. -/
theorem pathDualMaximizer_of_ne_zero {G : WeightedTrajectory κ lam p} (hG : G ≠ 0)
    (i : ι) (t : τ) :
    (pathDualMaximizer κ lam p G).toRaw i t =
      (((∑ s : τ, |G.toRaw i s| / (lam i * κ s)) ^ (Real.conjExponent p - 1) /
          (pathDualNorm κ lam p G) ^ (Real.conjExponent p - 1)) / (lam i * κ t)) *
        Real.sign (G.toRaw i t) := by
  classical
  simpa [hG] using congrArg (fun X ↦ X.toRaw i t) (pathDualMaximizer_eq κ lam p G)

/-- Euclidean coordinate gradient $\nabla_X f(X)$ of a real-valued functional on
`WeightedTrajectory κ lam p`, representing `fderiv ℝ f X` under `pathInner`. -/
@[expose]
def pathGrad (f : WeightedTrajectory κ lam p → ℝ) (X : WeightedTrajectory κ lam p) :
    WeightedTrajectory κ lam p :=
  WeightedTrajectory.ofRaw fun i t ↦ fderiv ℝ f X (basisTrajectory i t)

theorem pathGrad_def (f : WeightedTrajectory κ lam p → ℝ) (X : WeightedTrajectory κ lam p) :
    pathGrad f X = WeightedTrajectory.ofRaw fun i t ↦ fderiv ℝ f X (basisTrajectory i t) :=
  rfl

/-- Continuous linear functional `Δ ↦ pathInner G Δ` in the strong dual of
`WeightedTrajectory κ lam p`. -/
@[expose]
def pathPairingCLM (G : WeightedTrajectory κ lam p) : StrongDual ℝ (WeightedTrajectory κ lam p) :=
  LinearMap.toContinuousLinearMap
    { toFun := pathInner G
      map_add' := pathInner_add_right G
      map_smul' := fun c Δ ↦ by simp [pathInner_smul_right] }

@[simp, grind =]
theorem pathPairingCLM_apply (G Δ : WeightedTrajectory κ lam p) :
    pathPairingCLM G Δ = pathInner G Δ :=
  rfl

end BasisAndDualGeometry

section Witness

/-! ### Non-degenerate witness on `Fin 2 × Fin 2` -/

example :
    ∃ (κ : Fin 2 → ℝ) (lam : Fin 2 → ℝ) (X : WeightedTrajectory κ lam 2),
      (∀ t, 0 < κ t) ∧ (∀ i, 0 < lam i) ∧ κ 0 ≠ κ 1 ∧ lam 0 ≠ lam 1 ∧
      X ≠ 0 ∧ 0 < ‖X‖ ∧ ‖X‖ = pathNorm κ lam 2 X.toRaw ∧ 0 < pathDualNorm κ lam 2 X := by
  let κ : Fin 2 → ℝ := ![1, 2]
  let lam : Fin 2 → ℝ := ![1, 3]
  let X : WeightedTrajectory κ lam 2 := basisTrajectory 0 0
  have hκ : ∀ t, 0 < κ t := fun t ↦ by fin_cases t <;> norm_num [κ]
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hX : X ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun Y : WeightedTrajectory κ lam 2 ↦ Y.toRaw 0 0) h0
    simp [X] at hcoord
  refine ⟨κ, lam, X, hκ, hlam, by norm_num [κ], by norm_num [lam], hX, norm_pos_iff.mpr hX,
    norm_eq_pathNorm (by norm_num) hκ hlam X, pathDualNorm_pos_of_ne_zero hκ hlam hX⟩

end Witness

end NormedAndBorelInstances

end WeightedTrajectory

end NormedSpace

end PaperLib
