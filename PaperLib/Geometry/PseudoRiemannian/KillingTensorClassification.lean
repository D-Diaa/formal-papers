/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.KillingTensor

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

/-!
# Killing-Tensor Dimension Bounds and Constant-Curvature Definitions

Algebraic Weyl/Delong-Reid-Takeuchi-Thompson dimension bound `B(n, m)` for Killing tensors of
rank `m` on `n`-dimensional smooth pseudo-Riemannian manifolds, constant-curvature predicates,
iterated symmetrized products of Killing `1`-forms (`reducibleKillingTensorSubmodule`), and the
unconditional rank-`0` base case and disconnected `ℝ \ {0}` sharpness counterexample proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all public declarations in
`namespace PaperLib.PseudoRiemannian`.

## Main definitions

- `PaperLib.PseudoRiemannian.thompsonKillingTensorBound`: the maximal Killing-tensor dimension
  bound `B(n, m) = ((n + m - 1)! * (n + m)!) / ((n - 1)! * n! * m! * (m + 1)!)`.
- `PaperLib.PseudoRiemannian.SmoothSymTensorField.symMulFin`: iterated `m`-fold symmetrized
  product of smooth symmetric `1`-forms.
- `PaperLib.PseudoRiemannian.HasConstantCurvature`,
  `PaperLib.PseudoRiemannian.IsConstantCurvature`: constant-curvature predicates for smooth
  pseudo-Riemannian metrics.
- `PaperLib.PseudoRiemannian.reducibleKillingTensorSubmodule`: the subspace spanned by `m`-fold
  symmetrized products of rank-`1` Killing tensors.
- `PaperLib.PseudoRiemannian.puncturedLineOpens`,
  `PaperLib.PseudoRiemannian.disconnectedLineMetric`: the disconnected flat `1`-manifold
  `(ℝ \ {0}, dt^2)`.

## Main results

- `thompsonKillingTensorBound_dvd`, `thompsonKillingTensorBound_eq_choose_sub`,
  `thompsonKillingTensorBound_zero`, `thompsonKillingTensorBound_one`,
  `thompsonKillingTensorBound_two`, `thompsonKillingTensorBound_three`,
  `thompsonKillingTensorBound_four`, `thompsonKillingTensorBound_dim2_values`,
  `thompsonKillingTensorBound_dim3_values`: divisibility, Weyl hook-formula identity, and closed
  forms for `B(n, m)`.
- `hasConstantCurvature_zero_of_curvatureTensor_eq_zero`,
  `HasConstantCurvature.sectionalCurvature_eq`, `IsKillingTensor.symMulFin`,
  `reducibleKillingTensorSubmodule_le_killingTensorSubmodule`: constant-curvature and reducible
  Killing-tensor identities.
- `reducibleKillingTensorSubmodule_zero_eq`, `finrank_killingTensorSubmodule_zero`,
  `disconnected_killingTensor_finrank_gt_bound`: unconditional rank-`0` base case and disconnected
  sharpness counterexample under standard Lean axioms.

## References

- Gerard Thompson, *Killing tensors in spaces of constant curvature*, J. Math. Phys. **27**
  (1986), no. 11, 2693–2699, `doi:10.1063/1.527288`.
- Masaru Takeuchi, *Killing tensor fields on spaces of constant curvature*, Tsukuba J. Math.
  **7** (1983), no. 2, 233–251, `doi:10.21099/tkbjm/1496159823`.
- Shoshichi Kobayashi and Katsumi Nomizu, *Foundations of Differential Geometry*, Vol. I,
  John Wiley & Sons, 1963 / 1996, ISBN `978-0-471-15733-5`.
- Krishan L. Duggal and Ram Sharma, *Symmetries of Spacetimes and Riemannian Manifolds*,
  Kluwer Academic Publishers, 1999, `doi:10.1007/978-1-4615-5315-1`.

## Tags

Killing tensor, constant curvature, symmetric tensor field, pseudo-Riemannian geometry
-/

public section

open Bundle CovariantDerivative Function Manifold Module PseudoRiemannian Set TauCeti.Manifold
  Topology
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace PaperLib.PseudoRiemannian

/-! ### 1. Algebraic Delong-Reid-Takeuchi-Thompson Dimension Bound -/

/-- The maximal dimension bound
`B(n, m) = ((n + m - 1)! * (n + m)!) / ((n - 1)! * n! * m! * (m + 1)!)`
for Killing tensors of rank `m` on a connected `n`-dimensional pseudo-Riemannian manifold. -/
def thompsonKillingTensorBound (n m : ℕ) : ℕ :=
  ((n + m - 1).factorial * (n + m).factorial) /
    ((n - 1).factorial * n.factorial * m.factorial * (m + 1).factorial)

/-- Definitional unfolding of `thompsonKillingTensorBound`. -/
theorem thompsonKillingTensorBound_def (n m : ℕ) :
    thompsonKillingTensorBound n m =
      ((n + m - 1).factorial * (n + m).factorial) /
        ((n - 1).factorial * n.factorial * m.factorial * (m + 1).factorial) := by
  rfl

private lemma choose_sub_mul_denom (d k : ℕ) :
    ((d + k + 1).choose (k + 1) * (d + k + 2).choose (k + 1) -
        (d + k + 1).choose k * (d + k + 2).choose (k + 2)) *
      (d.factorial * (d + 1).factorial * (k + 1).factorial * (k + 2).factorial) =
      (d + k + 1).factorial * (d + k + 2).factorial := by
  have h1 : (d + k + 1).choose (k + 1) * (k + 1).factorial * d.factorial =
      (d + k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ d + k + 1)
    rwa [show d + k + 1 - (k + 1) = d by omega] at h
  have h2 : (d + k + 2).choose (k + 1) * (k + 1).factorial * (d + 1).factorial =
      (d + k + 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ d + k + 2)
    rwa [show d + k + 2 - (k + 1) = d + 1 by omega] at h
  have h3 : (d + k + 1).choose k * k.factorial * (d + 1).factorial =
      (d + k + 1).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ d + k + 1)
    rwa [show d + k + 1 - k = d + 1 by omega] at h
  have h4 : (d + k + 2).choose (k + 2) * (k + 2).factorial * d.factorial =
      (d + k + 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k + 2 ≤ d + k + 2)
    rwa [show d + k + 2 - (k + 2) = d by omega] at h
  set D := d.factorial * (d + 1).factorial * (k + 1).factorial * (k + 2).factorial
  have hA : (d + k + 1).choose (k + 1) * (d + k + 2).choose (k + 1) * D =
      (k + 2) * ((d + k + 1).factorial * (d + k + 2).factorial) := by
    calc (d + k + 1).choose (k + 1) * (d + k + 2).choose (k + 1) * D
      _ = (k + 2) * ((d + k + 1).choose (k + 1) * (k + 1).factorial * d.factorial) *
            ((d + k + 2).choose (k + 1) * (k + 1).factorial * (d + 1).factorial) := by
          dsimp [D]; rw [Nat.factorial_succ (k + 1)]; ring
      _ = (k + 2) * ((d + k + 1).factorial * (d + k + 2).factorial) := by
          rw [h1, h2, mul_assoc]
  have hB : (d + k + 1).choose k * (d + k + 2).choose (k + 2) * D =
      (k + 1) * ((d + k + 1).factorial * (d + k + 2).factorial) := by
    calc (d + k + 1).choose k * (d + k + 2).choose (k + 2) * D
      _ = (k + 1) * ((d + k + 1).choose k * k.factorial * (d + 1).factorial) *
            ((d + k + 2).choose (k + 2) * (k + 2).factorial * d.factorial) := by
          dsimp [D]; rw [Nat.factorial_succ k]; ring
      _ = (k + 1) * ((d + k + 1).factorial * (d + k + 2).factorial) := by
          rw [h3, h4, mul_assoc]
  rw [Nat.sub_mul, hA, hB, ← Nat.sub_mul]
  simp [show k + 2 - (k + 1) = 1 by omega]

/-- Exact divisibility of the Weyl/Takeuchi-Thompson numerator by its factorial denominator for all
`n ≥ 1` and `m ≥ 0`. -/
theorem thompsonKillingTensorBound_dvd {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((n - 1).factorial * n.factorial * m.factorial * (m + 1).factorial) ∣
      ((n + m - 1).factorial * (n + m).factorial) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl]
  cases m with
  | zero => simp
  | succ k =>
    refine ⟨(d + k + 1).choose (k + 1) * (d + k + 2).choose (k + 1) -
      (d + k + 1).choose k * (d + k + 2).choose (k + 2), ?_⟩
    have h := choose_sub_mul_denom d k
    rw [show d + 1 - 1 = d by omega, show d + 1 + (k + 1) - 1 = d + k + 1 by omega,
      show d + 1 + (k + 1) = d + k + 2 by omega, show k + 1 + 1 = k + 2 from rfl]
    exact h.symm.trans (mul_comm _ _)

/-- Difference-of-binomial-products identity (Weyl two-row Young-tableau hook formula) for
`thompsonKillingTensorBound n (k + 1)` when `n ≥ 1`. -/
theorem thompsonKillingTensorBound_eq_choose_sub {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    thompsonKillingTensorBound n (k + 1) =
      (n + k).choose (k + 1) * (n + k + 1).choose (k + 1) -
        (n + k).choose k * (n + k + 1).choose (k + 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  have hD : 0 < d.factorial * (d + 1).factorial * (k + 1).factorial * (k + 2).factorial := by
    positivity
  have h := choose_sub_mul_denom d k
  rw [show d + 1 + (k + 1) - 1 = d + k + 1 by omega,
    show d + 1 + (k + 1) = d + k + 2 by omega,
    show d + 1 - 1 = d by omega,
    show d + 1 + k = d + k + 1 by omega,
    show d + k + 1 + 1 = d + k + 2 by omega,
    show k + 1 + 1 = k + 2 from rfl, ← h, Nat.mul_div_cancel _ hD]

/-- Closed form `B(n, 0) = 1` for `n ≥ 1`. -/
@[simp]
theorem thompsonKillingTensorBound_zero {n : ℕ} (hn : 1 ≤ n) :
    thompsonKillingTensorBound n 0 = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.factorial_zero, mul_one,
    show (0 + 1 : ℕ).factorial = 1 from rfl]
  exact Nat.div_self (by positivity)

/-- Closed form `B(n, 1) = n * (n + 1) / 2` for `n ≥ 1`. -/
theorem thompsonKillingTensorBound_one {n : ℕ} (hn : 1 ≤ n) :
    thompsonKillingTensorBound n 1 = n * (n + 1) / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  have hpos : 0 < d.factorial * (d + 1).factorial := by positivity
  have hnum : (d + 1 + 1 - 1).factorial * (d + 1 + 1).factorial =
      ((d + 1) * (d + 1 + 1)) * (d.factorial * (d + 1).factorial) := by
    rw [show d + 1 + 1 - 1 = d + 1 by omega, show d + 1 + 1 = d + 2 by omega,
      Nat.factorial_succ (d + 1), Nat.factorial_succ d]
    ring
  have hden : (d + 1 - 1).factorial * (d + 1).factorial * (1 : ℕ).factorial *
      (1 + 1).factorial = 2 * (d.factorial * (d + 1).factorial) := by
    have hf1 : (1 : ℕ).factorial = 1 := by decide
    have hf2 : (1 + 1 : ℕ).factorial = 2 := by decide
    rw [show d + 1 - 1 = d by omega, hf1, hf2]; ring
  rw [hnum, hden, Nat.mul_div_mul_right _ _ hpos]

/-- Closed form `B(n, 2) = n * (n + 1)^2 * (n + 2) / 12` for `n ≥ 1`. -/
theorem thompsonKillingTensorBound_two {n : ℕ} (hn : 1 ≤ n) :
    thompsonKillingTensorBound n 2 = n * (n + 1) ^ 2 * (n + 2) / 12 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  have hpos : 0 < d.factorial * (d + 1).factorial := by positivity
  have hnum : (d + 1 + 2 - 1).factorial * (d + 1 + 2).factorial =
      ((d + 1) * (d + 1 + 1) ^ 2 * (d + 1 + 2)) * (d.factorial * (d + 1).factorial) := by
    rw [show d + 1 + 2 - 1 = d + 2 by omega, show d + 1 + 2 = d + 3 by omega,
      Nat.factorial_succ (d + 2), Nat.factorial_succ (d + 1), Nat.factorial_succ d]
    ring
  have hden : (d + 1 - 1).factorial * (d + 1).factorial * (2 : ℕ).factorial *
      (2 + 1).factorial = 12 * (d.factorial * (d + 1).factorial) := by
    have hf2 : (2 : ℕ).factorial = 2 := by decide
    have hf3 : (2 + 1 : ℕ).factorial = 6 := by decide
    rw [show d + 1 - 1 = d by omega, hf2, hf3]; ring
  rw [hnum, hden, Nat.mul_div_mul_right _ _ hpos]

/-- Closed form `B(n, 3) = n * (n + 1)^2 * (n + 2)^2 * (n + 3) / 144` for `n ≥ 1`. -/
theorem thompsonKillingTensorBound_three {n : ℕ} (hn : 1 ≤ n) :
    thompsonKillingTensorBound n 3 = n * (n + 1) ^ 2 * (n + 2) ^ 2 * (n + 3) / 144 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  have hpos : 0 < d.factorial * (d + 1).factorial := by positivity
  have hnum : (d + 1 + 3 - 1).factorial * (d + 1 + 3).factorial =
      ((d + 1) * (d + 1 + 1) ^ 2 * (d + 1 + 2) ^ 2 * (d + 1 + 3)) *
        (d.factorial * (d + 1).factorial) := by
    rw [show d + 1 + 3 - 1 = d + 3 by omega, show d + 1 + 3 = d + 4 by omega,
      Nat.factorial_succ (d + 3), Nat.factorial_succ (d + 2), Nat.factorial_succ (d + 1),
      Nat.factorial_succ d]
    ring
  have hden : (d + 1 - 1).factorial * (d + 1).factorial * (3 : ℕ).factorial *
      (3 + 1).factorial = 144 * (d.factorial * (d + 1).factorial) := by
    have hf3 : (3 : ℕ).factorial = 6 := by decide
    have hf4 : (3 + 1 : ℕ).factorial = 24 := by decide
    rw [show d + 1 - 1 = d by omega, hf3, hf4]; ring
  rw [hnum, hden, Nat.mul_div_mul_right _ _ hpos]

/-- Closed form `B(n, 4) = n * (n + 1)^2 * (n + 2)^2 * (n + 3)^2 * (n + 4) / 2880` for `n ≥ 1`. -/
theorem thompsonKillingTensorBound_four {n : ℕ} (hn : 1 ≤ n) :
    thompsonKillingTensorBound n 4 =
      n * (n + 1) ^ 2 * (n + 2) ^ 2 * (n + 3) ^ 2 * (n + 4) / 2880 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show d.succ = d + 1 from rfl, thompsonKillingTensorBound_def]
  have hpos : 0 < d.factorial * (d + 1).factorial := by positivity
  have hnum : (d + 1 + 4 - 1).factorial * (d + 1 + 4).factorial =
      ((d + 1) * (d + 1 + 1) ^ 2 * (d + 1 + 2) ^ 2 * (d + 1 + 3) ^ 2 * (d + 1 + 4)) *
        (d.factorial * (d + 1).factorial) := by
    rw [show d + 1 + 4 - 1 = d + 4 by omega, show d + 1 + 4 = d + 5 by omega,
      Nat.factorial_succ (d + 4), Nat.factorial_succ (d + 3), Nat.factorial_succ (d + 2),
      Nat.factorial_succ (d + 1), Nat.factorial_succ d]
    ring
  have hden : (d + 1 - 1).factorial * (d + 1).factorial * (4 : ℕ).factorial *
      (4 + 1).factorial = 2880 * (d.factorial * (d + 1).factorial) := by
    have hf4 : (4 : ℕ).factorial = 24 := by decide
    have hf5 : (4 + 1 : ℕ).factorial = 120 := by decide
    rw [show d + 1 - 1 = d by omega, hf4, hf5]; ring
  rw [hnum, hden, Nat.mul_div_mul_right _ _ hpos]

/-- Explicit dimension values `(B(2, 2), B(2, 3), B(2, 4)) = (6, 10, 15)` on surfaces. -/
theorem thompsonKillingTensorBound_dim2_values :
    thompsonKillingTensorBound 2 2 = 6 ∧
      thompsonKillingTensorBound 2 3 = 10 ∧
      thompsonKillingTensorBound 2 4 = 15 := by decide

/-- Explicit dimension values `(B(3, 2), B(3, 3), B(3, 4)) = (20, 50, 105)` in dimension `3`. -/
theorem thompsonKillingTensorBound_dim3_values :
    thompsonKillingTensorBound 3 2 = 20 ∧
      thompsonKillingTensorBound 3 3 = 50 ∧
      thompsonKillingTensorBound 3 4 = 105 := by decide

/-! ### 2. Constant Curvature and Reducible Killing-Tensor Subspace -/

section ConstantCurvatureAndReducible

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Iterated `m`-fold symmetrized tensor product `ξ 0 ⊙ ... ⊙ ξ (m - 1)` of an `m`-tuple of
smooth symmetric `1`-forms on `M` (with empty product `ofScalar 1` at `m = 0`). -/
def SmoothSymTensorField.symMulFin :
    {m : ℕ} → (Fin m → SmoothSymTensorField I M 1) → SmoothSymTensorField I M m
  | 0, _ => SmoothSymTensorField.ofScalar 1
  | m + 1, ξ => (SmoothSymTensorField.symMulFin (fun i : Fin m ↦ ξ i.castSucc)).symMul
      (ξ (Fin.last m))

omit [FiniteDimensional ℝ E] in
/-- Zeroth iterated symmetrized product equals `ofScalar 1`. -/
@[simp]
theorem SmoothSymTensorField.symMulFin_zero (ξ : Fin 0 → SmoothSymTensorField I M 1) :
    SmoothSymTensorField.symMulFin ξ = SmoothSymTensorField.ofScalar 1 := by rfl

omit [FiniteDimensional ℝ E] in
/-- Successor step of `SmoothSymTensorField.symMulFin`. -/
@[simp]
theorem SmoothSymTensorField.symMulFin_succ {m : ℕ}
    (ξ : Fin (m + 1) → SmoothSymTensorField I M 1) :
    SmoothSymTensorField.symMulFin ξ =
      (SmoothSymTensorField.symMulFin (fun i : Fin m ↦ ξ i.castSucc)).symMul (ξ (Fin.last m)) := by
  rfl

variable [T2Space M]

/-- A smooth pseudo-Riemannian metric `g` has **constant curvature `κ`** if its Levi-Civita
curvature tensor satisfies `R_x(u, v) w = κ • (g_x(v, w) • u - g_x(u, w) • v)` everywhere on `M`.
-/
def HasConstantCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    g.leviCivitaConnection.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v)

/-- Definitional unfolding of `HasConstantCurvature`. -/
theorem hasConstantCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    HasConstantCurvature g κ ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  rfl

/-- Characterization of `HasConstantCurvature`. -/
theorem hasConstantCurvature_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (κ : ℝ) :
    HasConstantCurvature g κ ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.curvatureTensor x u v w = κ • (g x v w • u - g x u w • v) := by
  rfl

/-- A smooth pseudo-Riemannian metric `g` has **constant curvature** if `HasConstantCurvature g κ`
holds for some `κ : ℝ`. -/
def IsConstantCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ κ : ℝ, HasConstantCurvature g κ

/-- Definitional unfolding of `IsConstantCurvature`. -/
theorem isConstantCurvature_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsConstantCurvature g ↔ ∃ κ : ℝ, HasConstantCurvature g κ := by rfl

/-- Characterization of `IsConstantCurvature`. -/
theorem isConstantCurvature_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsConstantCurvature g ↔ ∃ κ : ℝ, HasConstantCurvature g κ := by rfl

/-- Every flat pseudo-Riemannian metric (`R = 0`) has constant curvature `0`. -/
theorem hasConstantCurvature_zero_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hflat : ∀ x : M, g.leviCivitaConnection.curvatureTensor x = 0) :
    HasConstantCurvature g 0 := by
  intro x u v w
  simp [hflat x]

/-- On a pseudo-Riemannian manifold of constant curvature `κ`, every nondegenerate tangent plane
`(u, v)` has sectional curvature equal to `κ`. -/
theorem HasConstantCurvature.sectionalCurvature_eq
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {κ : ℝ}
    (h : HasConstantCurvature g κ) (x : M) {u v : TangentSpace I x}
    (hnd : g.IsNonDegeneratePlane x u v) :
    g.sectionalCurvature g.leviCivitaConnection x u v = κ :=
  g.sectionalCurvature_eq_of_curvatureTensor g.leviCivitaConnection x κ (h x) hnd

/-- Iterated symmetrized product of `m` Killing `1`-forms is a rank-`m` Killing tensor. -/
theorem IsKillingTensor.symMulFin {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {m : ℕ}
    {ξ : Fin m → SmoothSymTensorField I M 1}
    (hξ : ∀ i : Fin m, IsKillingTensor g (ξ i)) :
    IsKillingTensor g (SmoothSymTensorField.symMulFin ξ) := by
  induction m with
  | zero =>
    rw [SmoothSymTensorField.symMulFin_zero, isKillingTensor_iff_apply_self]
    intro x u; simp
  | succ m ih =>
    rw [SmoothSymTensorField.symMulFin_succ]
    exact (ih fun i ↦ hξ i.castSucc).symMul (hξ (Fin.last m))

/-- The **reducible Killing-tensor subspace** `K^m_red(M, g)` spanned over `ℝ` by all `m`-fold
symmetrized products of rank-`1` Killing tensors on `(M, g)`. -/
def reducibleKillingTensorSubmodule (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (m : ℕ) : Submodule ℝ (SmoothSymTensorField I M m) :=
  Submodule.span ℝ
    {K | ∃ ξ : Fin m → SmoothSymTensorField I M 1,
      (∀ i, IsKillingTensor g (ξ i)) ∧ SmoothSymTensorField.symMulFin ξ = K}

/-- Every reducible Killing tensor of rank `m` is a Killing tensor (`K^m_red(M, g) ≤ K^m(M, g)`).
-/
theorem reducibleKillingTensorSubmodule_le_killingTensorSubmodule
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (m : ℕ) :
    reducibleKillingTensorSubmodule g m ≤ killingTensorSubmodule g m := by
  refine Submodule.span_le.mpr ?_
  rintro K ⟨ξ, hξ, rfl⟩
  rw [SetLike.mem_coe, mem_killingTensorSubmodule_iff]
  exact IsKillingTensor.symMulFin hξ

end ConstantCurvatureAndReducible

/-! ### 3. Unconditional Rank-`0` Base Case and Disconnected Sharpness Counterexample -/

section BaseCaseAndSharpness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem isKillingTensor_zero_iff_mfderiv_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (K : SmoothSymTensorField I M 0) :
    IsKillingTensor g K ↔ ∀ x : M, mfderiv I 𝓘(ℝ) (fun y ↦ K y 0) x = 0 := by
  rw [isKillingTensor_iff_apply_self]
  refine ⟨fun h x ↦ ?_, fun h x u ↦ ?_⟩
  · ext u
    have hu := h x u
    have h0 : (fun _ : Fin 0 ↦ u) = 0 := Subsingleton.elim _ _
    rw [h0] at hu
    have hev := covDeriv_apply g.leviCivitaConnection K x u
      (W := fun i ↦ i.elim0) (fun i ↦ i.elim0)
    have harg : (fun i : Fin 0 ↦ (i.elim0 : Π y : M, TangentSpace I y) x) = 0 :=
      Subsingleton.elim _ _
    have hfun : (fun y : M ↦ K y (fun i : Fin 0 ↦ (i.elim0 : Π y : M, TangentSpace I y) y)) =
        fun y ↦ K y 0 := funext fun y ↦ congrArg (K y) (Subsingleton.elim _ _)
    rw [harg, hfun, Finset.univ_eq_empty, Finset.sum_empty] at hev
    have hm : mvfderiv I (fun y ↦ K y 0) x u = 0 := by linarith [hu, hev]
    simpa [mvfderiv] using hm
  · have hev := covDeriv_apply g.leviCivitaConnection K x u
      (W := fun i ↦ i.elim0) (fun i ↦ i.elim0)
    have harg : (fun i : Fin 0 ↦ (i.elim0 : Π y : M, TangentSpace I y) x) =
        fun _ : Fin 0 ↦ u := Subsingleton.elim _ _
    have hfun : (fun y : M ↦ K y (fun i : Fin 0 ↦ (i.elim0 : Π y : M, TangentSpace I y) y)) =
        fun y ↦ K y 0 := funext fun y ↦ congrArg (K y) (Subsingleton.elim _ _)
    rw [harg, hfun, Finset.univ_eq_empty, Finset.sum_empty] at hev
    have hm : mvfderiv I (fun y ↦ K y 0) x u = 0 := by
      have hx := congrArg (fun L ↦ L u) (h x)
      simpa [mvfderiv] using hx
    linarith [hev, hm]

private theorem eq_smul_ofScalar_of_isKillingTensor_zero [ConnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x₀ : M)
    {K : SmoothSymTensorField I M 0} (hK : IsKillingTensor g K) :
    K = (K x₀ 0) • SmoothSymTensorField.ofScalar 1 := by
  have hsm : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ K y 0) := by
    have h := K.contMDiff (X := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)
    have hfun : (fun y : M ↦ K y (fun i : Fin 0 ↦ (i.elim0 : Π z : M, TangentSpace I z) y)) =
        fun y ↦ K y 0 := funext fun y ↦ congrArg (K y) (Subsingleton.elim _ _)
    exact hfun ▸ h
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have hzero := (isKillingTensor_zero_iff_mfderiv_eq_zero g K).mp hK
  have hconst : ∀ x : M, K x 0 = K x₀ 0 := fun x ↦
    (hsm.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hzero x x₀
  ext x v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv, SmoothSymTensorField.smul_apply, _root_.smul_apply, SmoothSymTensorField.ofScalar_apply,
    smul_eq_mul, mul_one, hconst x]

/-- **Base case (under standard Lean axioms)**: on any connected pseudo-Riemannian manifold
`(M, g)`, `reducibleKillingTensorSubmodule g 0 = killingTensorSubmodule g 0`. -/
theorem reducibleKillingTensorSubmodule_zero_eq [ConnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    reducibleKillingTensorSubmodule g 0 = killingTensorSubmodule g 0 := by
  refine le_antisymm (reducibleKillingTensorSubmodule_le_killingTensorSubmodule g 0) ?_
  intro K hK
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  rw [mem_killingTensorSubmodule_iff] at hK
  rw [eq_smul_ofScalar_of_isKillingTensor_zero g x₀ hK, reducibleKillingTensorSubmodule]
  refine Submodule.smul_mem _ (K x₀ 0) (Submodule.subset_span ?_)
  exact ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩

/-- **Base case (under standard Lean axioms)**: on any connected pseudo-Riemannian manifold
`(M, g)`, the space of rank-`0` Killing tensors has real dimension `1` (matching `B(n, 0) = 1`). -/
theorem finrank_killingTensorSubmodule_zero [ConnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    Module.finrank ℝ (killingTensorSubmodule g 0) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hmem1 : SmoothSymTensorField.ofScalar (I := I) (M := M) 1 ∈ killingTensorSubmodule g 0 := by
    rw [mem_killingTensorSubmodule_iff, isKillingTensor_iff_apply_self]
    intro x u; simp
  let φ : killingTensorSubmodule g 0 ≃ₗ[ℝ] ℝ :=
    { toFun := fun K ↦ K.1 x₀ 0
      invFun := fun c ↦ ⟨c • SmoothSymTensorField.ofScalar 1, Submodule.smul_mem _ c hmem1⟩
      map_add' := fun K₁ K₂ ↦ rfl
      map_smul' := fun c K ↦ rfl
      left_inv := fun ⟨K, hK⟩ ↦ Subtype.ext
        (eq_smul_ofScalar_of_isKillingTensor_zero g x₀
          ((mem_killingTensorSubmodule_iff g K).mp hK)).symm
      right_inv := fun c ↦ by
        simp [SmoothSymTensorField.smul_apply, SmoothSymTensorField.ofScalar_apply] }
  rw [LinearEquiv.finrank_eq φ, Module.finrank_self]

/-- The disconnected `1`-dimensional smooth manifold `ℝ \ {0}` as an open subset of `ℝ`. -/
def puncturedLineOpens : TopologicalSpace.Opens ℝ :=
  ⟨{x : ℝ | x ≠ 0}, isOpen_ne⟩

private def realFlatMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := ℝ) :=
  constNondegenerateMetric (ContinuousLinearMap.mul ℝ ℝ)
    ⟨fun u v ↦ by simp [ContinuousLinearMap.toBilinForm_apply, mul_comm]⟩
    (by
      have hsep : ∀ u : ℝ, (∀ v : ℝ, (ContinuousLinearMap.mul ℝ ℝ).toBilinForm u v = 0) → u = 0 :=
        fun u hu ↦ by simpa using hu 1
      exact ⟨hsep, fun v hv ↦ by simpa using hv 1⟩)

/-- The induced flat Riemannian metric `dt^2` on the disconnected `1`-manifold
`puncturedLineOpens = ℝ \ {0}`. -/
def disconnectedLineMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ)) (M := puncturedLineOpens) :=
  realFlatMetric.restrictOpenTangentSpace puncturedLineOpens

private def scalarToSymZero {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ N]
    [IsManifold 𝓘(ℝ, ℝ) ∞ N] (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) :
    SmoothSymTensorField 𝓘(ℝ, ℝ) N 0 where
  toFun x :=
    { toFun := fun _ ↦ f x
      map_update_add' := fun _ i _ _ ↦ i.elim0
      map_update_smul' := fun _ i _ _ ↦ i.elim0
      cont := continuous_const }
  symm' _ _ _ := rfl
  contMDiff' _ _ := hf

@[simp]
private lemma scalarToSymZero_apply {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ N]
    [IsManifold 𝓘(ℝ, ℝ) ∞ N] (f : N → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (x : N) (v : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) x) :
    scalarToSymZero f hf x v = f x := rfl

/-- **Connectedness sharpness counterexample (under standard Lean axioms)**: on the disconnected
`1`-dimensional smooth Riemannian manifold `(ℝ \ {0}, dt^2)`, `¬ ConnectedSpace (ℝ \ {0})` and
`Module.finrank ℝ (killingTensorSubmodule disconnectedLineMetric 0) = 2 > 1 = B(1, 0)`. -/
theorem disconnected_killingTensor_finrank_gt_bound :
    ¬ ConnectedSpace puncturedLineOpens ∧
      Module.finrank ℝ (killingTensorSubmodule disconnectedLineMetric 0) = 2 ∧
      thompsonKillingTensorBound (Module.finrank ℝ ℝ) 0 <
        Module.finrank ℝ (killingTensorSubmodule disconnectedLineMetric 0) := by
  let pPos : puncturedLineOpens := ⟨1, one_ne_zero⟩
  let pNeg : puncturedLineOpens := ⟨-1, by change (-1 : ℝ) ≠ 0; norm_num⟩
  have hSpos_open : IsOpen {p : puncturedLineOpens | (0 : ℝ) < p.1} :=
    isOpen_lt continuous_const continuous_subtype_val
  have hSneg_open : IsOpen {p : puncturedLineOpens | p.1 < (0 : ℝ)} :=
    isOpen_lt continuous_subtype_val continuous_const
  have hnot_conn : ¬ ConnectedSpace puncturedLineOpens := by
    intro hconn
    have hclopen : IsClopen {p : puncturedLineOpens | (0 : ℝ) < p.1} := by
      refine ⟨?_, hSpos_open⟩
      have hcompl : {p : puncturedLineOpens | (0 : ℝ) < p.1}ᶜ =
          {p : puncturedLineOpens | p.1 < (0 : ℝ)} := by
        ext p
        change ¬ (0 : ℝ) < p.1 ↔ p.1 < (0 : ℝ)
        rw [not_lt]
        exact ⟨fun hle ↦ lt_of_le_of_ne hle p.2, le_of_lt⟩
      rw [← isOpen_compl_iff, hcompl]
      exact hSneg_open
    rcases isClopen_iff.mp hclopen with h_empty | h_univ
    · exact Set.notMem_empty pPos (h_empty ▸ (by change (0 : ℝ) < 1; norm_num))
    · have hm : pNeg ∈ ({p : puncturedLineOpens | (0 : ℝ) < p.1} : Set puncturedLineOpens) :=
        h_univ.symm ▸ Set.mem_univ pNeg
      change (0 : ℝ) < -1 at hm
      linarith
  let χPos : puncturedLineOpens → ℝ := fun p ↦ if (0 : ℝ) < p.1 then 1 else 0
  let χNeg : puncturedLineOpens → ℝ := fun p ↦ if (0 : ℝ) < p.1 then 0 else 1
  have hχPos_lc : IsLocallyConstant χPos := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    rcases lt_trichotomy (0 : ℝ) p.1 with hgt | heq | hlt
    · filter_upwards [hSpos_open.mem_nhds hgt] with q hq
      simp [χPos, hq, hgt]
    · exact absurd heq.symm p.2
    · filter_upwards [hSneg_open.mem_nhds hlt] with q hq
      have hq' : ¬ (0 : ℝ) < q.1 := not_lt.mpr (le_of_lt hq)
      have hp' : ¬ (0 : ℝ) < p.1 := not_lt.mpr (le_of_lt hlt)
      simp [χPos, hq', hp']
  have hχNeg_lc : IsLocallyConstant χNeg := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    rcases lt_trichotomy (0 : ℝ) p.1 with hgt | heq | hlt
    · filter_upwards [hSpos_open.mem_nhds hgt] with q hq
      simp [χNeg, hq, hgt]
    · exact absurd heq.symm p.2
    · filter_upwards [hSneg_open.mem_nhds hlt] with q hq
      have hq' : ¬ (0 : ℝ) < q.1 := not_lt.mpr (le_of_lt hq)
      have hp' : ¬ (0 : ℝ) < p.1 := not_lt.mpr (le_of_lt hlt)
      simp [χNeg, hq', hp']
  have hmf_lc : ∀ {f : puncturedLineOpens → ℝ}, IsLocallyConstant f →
      ∀ (p : puncturedLineOpens), mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) f p = 0 := fun {f} hf p ↦ by
    have hev : f =ᶠ[𝓝 p] fun _ ↦ f p := (IsLocallyConstant.iff_eventually_eq _).mp hf p
    rw [hev.mfderiv_eq, mfderiv_const]; rfl
  let KPos := scalarToSymZero χPos hχPos_lc.contMDiff
  let KNeg := scalarToSymZero χNeg hχNeg_lc.contMDiff
  have hKPos : KPos ∈ killingTensorSubmodule disconnectedLineMetric 0 := by
    rw [mem_killingTensorSubmodule_iff, isKillingTensor_zero_iff_mfderiv_eq_zero]
    exact hmf_lc hχPos_lc
  have hKNeg : KNeg ∈ killingTensorSubmodule disconnectedLineMetric 0 := by
    rw [mem_killingTensorSubmodule_iff, isKillingTensor_zero_iff_mfderiv_eq_zero]
    exact hmf_lc hχNeg_lc
  have hpre_pos : IsPreconnected {p : puncturedLineOpens | (0 : ℝ) < p.1} := by
    let incl : Set.Ioi (0 : ℝ) → puncturedLineOpens := fun x ↦ ⟨x.1, ne_of_gt x.2⟩
    have hcont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
    have hrange : Set.range incl = {p : puncturedLineOpens | (0 : ℝ) < p.1} := by
      ext p; refine ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hp ↦ ⟨⟨p.1, hp⟩, rfl⟩⟩
    have : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
      Subtype.preconnectedSpace (convex_Ioi (0 : ℝ)).isPreconnected
    rw [← hrange, ← Set.image_univ]
    exact isPreconnected_univ.image incl hcont.continuousOn
  have hpre_neg : IsPreconnected {p : puncturedLineOpens | p.1 < (0 : ℝ)} := by
    let incl : Set.Iio (0 : ℝ) → puncturedLineOpens := fun x ↦ ⟨x.1, ne_of_lt x.2⟩
    have hcont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
    have hrange : Set.range incl = {p : puncturedLineOpens | p.1 < (0 : ℝ)} := by
      ext p; refine ⟨by rintro ⟨x, rfl⟩; exact x.2, fun hp ↦ ⟨⟨p.1, hp⟩, rfl⟩⟩
    have : PreconnectedSpace (Set.Iio (0 : ℝ)) :=
      Subtype.preconnectedSpace (convex_Iio (0 : ℝ)).isPreconnected
    rw [← hrange, ← Set.image_univ]
    exact isPreconnected_univ.image incl hcont.continuousOn
  have hspan : ∀ {K : SmoothSymTensorField 𝓘(ℝ, ℝ) puncturedLineOpens 0},
      IsKillingTensor disconnectedLineMetric K →
      K = (K pPos 0) • KPos + (K pNeg 0) • KNeg := by
    intro K hK
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun y : puncturedLineOpens ↦ K y 0) := by
      have h := K.contMDiff (X := fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)
      have hfun : (fun y : puncturedLineOpens ↦
          K y (fun i : Fin 0 ↦ (i.elim0 : Π z, TangentSpace 𝓘(ℝ, ℝ) z) y)) =
          fun y ↦ K y 0 := funext fun y ↦ congrArg (K y) (Subsingleton.elim _ _)
      exact hfun ▸ h
    have : IsManifold 𝓘(ℝ, ℝ) 1 puncturedLineOpens := IsManifold.of_le (n := ∞) (by norm_num)
    have hlc : IsLocallyConstant (fun y : puncturedLineOpens ↦ K y 0) :=
      (hsm.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
        ((isKillingTensor_zero_iff_mfderiv_eq_zero disconnectedLineMetric K).mp hK)
    ext p v
    have hv : v = 0 := Subsingleton.elim _ _
    rw [hv, SmoothSymTensorField.add_apply, SmoothSymTensorField.smul_apply,
      SmoothSymTensorField.smul_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [KPos, KNeg, scalarToSymZero_apply]
    rcases lt_trichotomy (0 : ℝ) p.1 with hgt | heq | hlt
    · have hp_eq : K p 0 = K pPos 0 :=
        hlc.apply_eq_of_isPreconnected hpre_pos hgt (by change (0 : ℝ) < 1; norm_num)
      simp only [χPos, χNeg, hgt, ↓reduceIte, mul_one, mul_zero, add_zero]
      exact hp_eq
    · exact absurd heq.symm p.2
    · have hp_eq : K p 0 = K pNeg 0 :=
        hlc.apply_eq_of_isPreconnected hpre_neg hlt (by change (-1 : ℝ) < 0; norm_num)
      have hn : ¬ (0 : ℝ) < p.1 := not_lt.mpr (le_of_lt hlt)
      simp only [χPos, χNeg, hn, ↓reduceIte, mul_one, mul_zero, zero_add]
      exact hp_eq
  let ψ : killingTensorSubmodule disconnectedLineMetric 0 ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun K ↦ (K.1 pPos 0, K.1 pNeg 0)
      invFun := fun ab ↦ ⟨ab.1 • KPos + ab.2 • KNeg,
        Submodule.add_mem _ (Submodule.smul_mem _ ab.1 hKPos) (Submodule.smul_mem _ ab.2 hKNeg)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨K, hK⟩ ↦ Subtype.ext
        (hspan ((mem_killingTensorSubmodule_iff disconnectedLineMetric K).mp hK)).symm
      right_inv := fun ⟨a, b⟩ ↦ by
        ext <;> simp [KPos, KNeg, χPos, χNeg, pPos, pNeg]; norm_num }
  have hfin : Module.finrank ℝ (killingTensorSubmodule disconnectedLineMetric 0) = 2 := by
    rw [LinearEquiv.finrank_eq ψ, Module.finrank_prod, Module.finrank_self]
  refine ⟨hnot_conn, hfin, ?_⟩
  rw [hfin, Module.finrank_self, thompsonKillingTensorBound_zero (le_refl 1)]
  omega

end BaseCaseAndSharpness

end PaperLib.PseudoRiemannian

end
