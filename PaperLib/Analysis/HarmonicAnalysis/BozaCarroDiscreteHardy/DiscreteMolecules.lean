/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.CubeProjections

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Discrete Molecules, Shell Summability, and Biorthogonal Polynomial Bases on `ℤ^n`

Foundational definitions and analytic tools for discrete `(p, q, s, ε)`-molecules on `ℤ^n`
(`Fin n → ℤ`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Explicit-scale cube molecules (`PaperLib.BozaCarroDiscreteHardy.IsDiscreteCubeMolecule`)** and
   **scale-free Coifman–Weiss molecules (`PaperLib.BozaCarroDiscreteHardy.IsDiscreteMolecule`)**,
   with decay
   exponents `PaperLib.BozaCarroDiscreteHardy.moleculeExponent`,
   `PaperLib.BozaCarroDiscreteHardy.moleculeParamA`, and
   `PaperLib.BozaCarroDiscreteHardy.moleculeParamB`.
2. **Weighted shell summability
   (`PaperLib.BozaCarroDiscreteHardy.latticeShell_summable_and_tsum_le`,
   `PaperLib.BozaCarroDiscreteHardy.exists_tsum_norm_mul_le_of_weighted_eLpNorm`)** and automatic
   moment
   summability from weighted `ℓ^q` decay
   (`PaperLib.BozaCarroDiscreteHardy.summable_moment_of_weighted_eLpNorm`).
3. **Biorthogonal dual polynomial bases
   (`PaperLib.BozaCarroDiscreteHardy.exists_dualPolyBasis_cube`,
   `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj_eqOn_dualBasis`)** on centered discrete
   cubes via
   Riesz duality (`InnerProductSpace.toDual`) and Taylor-coefficient Markov bounds.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.moleculeExponent`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteCubeMolecule`,
  `PaperLib.BozaCarroDiscreteHardy.moleculeParamA`,
  `PaperLib.BozaCarroDiscreteHardy.moleculeParamB`,
  `PaperLib.BozaCarroDiscreteHardy.IsDiscreteMolecule`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.pow_rpow_comm`,
  `PaperLib.BozaCarroDiscreteHardy.eLpNorm_ofReal_mul`,
  `PaperLib.BozaCarroDiscreteHardy.latticeShell_summable_and_tsum_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_tsum_norm_mul_le_of_weighted_eLpNorm`,
  `PaperLib.BozaCarroDiscreteHardy.summable_moment_of_weighted_eLpNorm`,
  `PaperLib.BozaCarroDiscreteHardy.exists_dualPolyBasis_cube`,
  `PaperLib.BozaCarroDiscreteHardy.discreteCubePolyProj_eqOn_dualBasis`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull.
  Amer. Math. Soc. **83** (1977), 569–645.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

section Definitions

/-- Decay exponent parameter for an explicit-scale discrete `(p, q, s, ε)`-molecule on `ℤ^n`:
`1 / p - 1 / q + ε + max 0 (s / n - (1 / p - 1))`. -/
@[expose] noncomputable def moleculeExponent (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ)
    (eps : ℝ) : ℝ :=
  1 / p - 1 / q.toReal + eps + max 0 ((s : ℝ) / n - (1 / p - 1))

/-- Unfolding identity for `moleculeExponent`. -/
theorem moleculeExponent_def (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (eps : ℝ) :
    moleculeExponent n p q s eps =
      1 / p - 1 / q.toReal + eps + max 0 ((s : ℝ) / n - (1 / p - 1)) := rfl

/-- Evaluates `moleculeExponent` at `p = 1`, `q = ∞`, `s = 0`. -/
@[simp] theorem moleculeExponent_one_top_zero (n : ℕ) (eps : ℝ) :
    moleculeExponent n 1 ∞ 0 eps = 1 + eps := by
  simp [moleculeExponent_def]

/-- Explicit-scale discrete `(p, q, s, ε)`-molecule centered at `x₀ : Fin n → ℤ` with scale
`R ≥ 1` on `ℤ^n`. -/
structure IsDiscreteCubeMolecule (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (eps : ℝ)
    (x0 : Fin n → ℤ) (R : ℝ) (M : (Fin n → ℤ) → ℂ) : Prop where
  /-- Scale parameter `R` is at least `1`. -/
  one_le_scale : 1 ≤ R
  /-- Decay excess parameter `eps` is strictly positive. -/
  eps_pos : 0 < eps
  /-- Weighted `ℓ^q` norm bound with weight `(1 + |j - x₀| / R)^{n μ}`. -/
  weighted_eLpNorm_le :
    eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
      ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * M j) q Measure.count ≤
      ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹)))
  /-- Summability of discrete moments up to order `s`. -/
  summable_moment : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
    Summable fun j ↦ multiPow j β * M j
  /-- Vanishing of discrete moments up to order `s`. -/
  moment_eq_zero : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
    ∑' j : Fin n → ℤ, multiPow j β * M j = 0

/-- Characterization of `IsDiscreteCubeMolecule` as a conjunction of its defining fields. -/
theorem isDiscreteCubeMolecule_def {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} {R : ℝ} {M : (Fin n → ℤ) → ℂ} :
    IsDiscreteCubeMolecule n p q s eps x0 R M ↔
      1 ≤ R ∧ 0 < eps ∧
      eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
        ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * M j) q Measure.count ≤
        ENNReal.ofReal (R ^ ((n : ℝ) * (q.toReal⁻¹ - p⁻¹))) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → Summable fun j ↦ multiPow j β * M j) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        ∑' j : Fin n → ℤ, multiPow j β * M j = 0) :=
  ⟨fun h ↦ ⟨h.one_le_scale, h.eps_pos, h.weighted_eLpNorm_le, h.summable_moment, h.moment_eq_zero⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- The zero sequence is an explicit-scale discrete molecule whenever `1 ≤ R` and `0 < eps`. -/
@[simp] theorem isDiscreteCubeMolecule_zero {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} {R : ℝ} (hR : 1 ≤ R) (heps : 0 < eps) :
    IsDiscreteCubeMolecule n p q s eps x0 R (0 : (Fin n → ℤ) → ℂ) where
  one_le_scale := hR
  eps_pos := heps
  weighted_eLpNorm_le := by simp
  summable_moment _ _ := by simp [summable_zero]
  moment_eq_zero _ _ := by simp

/-- Negation invariance of `IsDiscreteCubeMolecule`. -/
@[simp] theorem isDiscreteCubeMolecule_neg_iff {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} {R : ℝ} {M : (Fin n → ℤ) → ℂ} :
    IsDiscreteCubeMolecule n p q s eps x0 R (-M) ↔ IsDiscreteCubeMolecule n p q s eps x0 R M := by
  have hstep : ∀ N : (Fin n → ℤ) → ℂ,
      IsDiscreteCubeMolecule n p q s eps x0 R N →
      IsDiscreteCubeMolecule n p q s eps x0 R (-N) := fun N hN ↦
    { one_le_scale := hN.one_le_scale
      eps_pos := hN.eps_pos
      weighted_eLpNorm_le := by
        have heq :
            (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
              ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * (-N) j) =
            -(fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
              ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * N j) := by
          ext j; simp
        rw [heq, eLpNorm_neg]
        exact hN.weighted_eLpNorm_le
      summable_moment := fun β hβ ↦ by
        have heq : (fun j ↦ multiPow j β * (-N) j) = -(fun j ↦ multiPow j β * N j) := by
          ext j; simp
        rw [heq]
        exact (hN.summable_moment β hβ).neg
      moment_eq_zero := fun β hβ ↦ by
        simp only [Pi.neg_apply, mul_neg, tsum_neg, hN.moment_eq_zero β hβ, neg_zero] }
  exact ⟨fun h ↦ neg_neg M ▸ hstep (-M) h, hstep M⟩

/-- Coifman–Weiss molecule parameter `a = 1 - 1 / p + ε`. -/
@[expose] noncomputable def moleculeParamA (p eps : ℝ) : ℝ := 1 - 1 / p + eps

/-- Unfolding identity for `moleculeParamA`. -/
theorem moleculeParamA_def (p eps : ℝ) : moleculeParamA p eps = 1 - 1 / p + eps := rfl

/-- Evaluates `moleculeParamA` at `p = 1`. -/
@[simp] theorem moleculeParamA_one (eps : ℝ) : moleculeParamA 1 eps = eps := by
  simp [moleculeParamA_def]

/-- Coifman–Weiss molecule parameter `b = 1 - 1 / q + ε`. -/
@[expose] noncomputable def moleculeParamB (q : ℝ≥0∞) (eps : ℝ) : ℝ := 1 - 1 / q.toReal + eps

/-- Unfolding identity for `moleculeParamB`. -/
theorem moleculeParamB_def (q : ℝ≥0∞) (eps : ℝ) :
    moleculeParamB q eps = 1 - 1 / q.toReal + eps := rfl

/-- Evaluates `moleculeParamB` at `q = ∞`. -/
@[simp] theorem moleculeParamB_top (eps : ℝ) : moleculeParamB ∞ eps = 1 + eps := by
  simp [moleculeParamB_def]

/-- Evaluates `moleculeParamB` at `q = 1`. -/
@[simp] theorem moleculeParamB_one (eps : ℝ) : moleculeParamB 1 eps = eps := by
  simp [moleculeParamB_def]

/-- Scale-free Coifman–Weiss discrete `(p, q, s, ε)`-molecule centered at `x₀ : Fin n → ℤ`. -/
structure IsDiscreteMolecule (n : ℕ) (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (eps : ℝ)
    (x0 : Fin n → ℤ) (M : (Fin n → ℤ) → ℂ) : Prop where
  /-- Decay excess parameter `eps` is strictly positive. -/
  eps_pos : 0 < eps
  /-- Exponent margin condition `1 / p - 1 < eps`. -/
  inv_p_sub_one_lt_eps : 1 / p - 1 < eps
  /-- Moment-order margin condition `s / n < eps`. -/
  div_dim_lt_eps : (s : ℝ) / n < eps
  /-- Scale-free Coifman–Weiss product inequality pairing `‖M‖_{ℓ^q}` and weighted `ℓ^q` norm. -/
  norm_rpow_mul_weighted_le :
    eLpNorm M q Measure.count ^ (moleculeParamA p eps / moleculeParamB q eps) *
      eLpNorm (fun j ↦
        ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * moleculeParamB q eps) : ℝ) : ℂ) * M j)
        q Measure.count ^ (1 - moleculeParamA p eps / moleculeParamB q eps) ≤ 1
  /-- Summability of discrete moments up to order `s`. -/
  summable_moment : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
    Summable fun j ↦ multiPow j β * M j
  /-- Vanishing of discrete moments up to order `s`. -/
  moment_eq_zero : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
    ∑' j : Fin n → ℤ, multiPow j β * M j = 0

/-- Characterization of `IsDiscreteMolecule` as a conjunction of its defining fields. -/
theorem isDiscreteMolecule_def {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} {M : (Fin n → ℤ) → ℂ} :
    IsDiscreteMolecule n p q s eps x0 M ↔
      0 < eps ∧ 1 / p - 1 < eps ∧ (s : ℝ) / n < eps ∧
      eLpNorm M q Measure.count ^ (moleculeParamA p eps / moleculeParamB q eps) *
        eLpNorm (fun j ↦
          ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * moleculeParamB q eps) : ℝ) : ℂ) * M j)
          q Measure.count ^ (1 - moleculeParamA p eps / moleculeParamB q eps) ≤ 1 ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → Summable fun j ↦ multiPow j β * M j) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
        ∑' j : Fin n → ℤ, multiPow j β * M j = 0) :=
  ⟨fun h ↦ ⟨h.eps_pos, h.inv_p_sub_one_lt_eps, h.div_dim_lt_eps,
      h.norm_rpow_mul_weighted_le, h.summable_moment, h.moment_eq_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- The zero sequence is a scale-free discrete molecule under the exponent margin conditions. -/
@[simp] theorem isDiscreteMolecule_zero {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} (heps : 0 < eps) (hp : p⁻¹ - 1 < eps) (hs : (s : ℝ) / n < eps) :
    IsDiscreteMolecule n p q s eps x0 (0 : (Fin n → ℤ) → ℂ) where
  eps_pos := heps
  inv_p_sub_one_lt_eps := by simpa only [one_div] using hp
  div_dim_lt_eps := hs
  norm_rpow_mul_weighted_le := by
    have hzero : (fun j : Fin n → ℤ ↦
        ((discreteLatticeNorm (j - x0) ^ ((n : ℝ) * moleculeParamB q eps) : ℝ) : ℂ) *
          (0 : (Fin n → ℤ) → ℂ) j) = 0 := by
      ext j; simp
    rw [hzero, eLpNorm_zero]
    rcases le_or_gt (moleculeParamA p eps / moleculeParamB q eps) 0 with hθ | hθ
    · have h1m : 0 < 1 - moleculeParamA p eps / moleculeParamB q eps := by linarith
      rw [ENNReal.zero_rpow_of_pos h1m, mul_zero]
      exact zero_le_one
    · rw [ENNReal.zero_rpow_of_pos hθ, zero_mul]
      exact zero_le_one
  summable_moment _ _ := by simp [summable_zero]
  moment_eq_zero _ _ := by simp

/-- Negation invariance of `IsDiscreteMolecule`. -/
@[simp] theorem isDiscreteMolecule_neg_iff {n : ℕ} {p : ℝ} {q : ℝ≥0∞} {s : ℕ} {eps : ℝ}
    {x0 : Fin n → ℤ} {M : (Fin n → ℤ) → ℂ} :
    IsDiscreteMolecule n p q s eps x0 (-M) ↔ IsDiscreteMolecule n p q s eps x0 M := by
  have hstep : ∀ N : (Fin n → ℤ) → ℂ,
      IsDiscreteMolecule n p q s eps x0 N → IsDiscreteMolecule n p q s eps x0 (-N) := fun N hN ↦
    { eps_pos := hN.eps_pos
      inv_p_sub_one_lt_eps := hN.inv_p_sub_one_lt_eps
      div_dim_lt_eps := hN.div_dim_lt_eps
      norm_rpow_mul_weighted_le := by
        have heq :
            (fun j ↦ ((discreteLatticeNorm (j - x0) ^
              ((n : ℝ) * moleculeParamB q eps) : ℝ) : ℂ) * (-N) j) =
            -(fun j ↦ ((discreteLatticeNorm (j - x0) ^
              ((n : ℝ) * moleculeParamB q eps) : ℝ) : ℂ) * N j) := by
          ext j; simp
        rw [eLpNorm_neg, heq, eLpNorm_neg]
        exact hN.norm_rpow_mul_weighted_le
      summable_moment := fun β hβ ↦ by
        have heq : (fun j ↦ multiPow j β * (-N) j) = -(fun j ↦ multiPow j β * N j) := by
          ext j; simp
        rw [heq]
        exact (hN.summable_moment β hβ).neg
      moment_eq_zero := fun β hβ ↦ by
        simp only [Pi.neg_apply, mul_neg, tsum_neg, hN.moment_eq_zero β hβ, neg_zero] }
  exact ⟨fun h ↦ neg_neg M ▸ hstep (-M) h, hstep M⟩

example : moleculeExponent 2 1 ∞ 0 1 = 2 := by
  rw [moleculeExponent_one_top_zero]; norm_num

example : IsDiscreteCubeMolecule 2 1 ∞ 0 1 0 1 0 :=
  isDiscreteCubeMolecule_zero le_rfl zero_lt_one

example : IsDiscreteMolecule 2 1 ∞ 0 1 0 0 :=
  isDiscreteMolecule_zero zero_lt_one (by norm_num) (by norm_num)

end Definitions

section ShellSummability

/-- Commutativity of natural-number powers and real `rpow` for nonnegative bases. -/
theorem pow_rpow_comm {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (x : ℝ) : (b ^ k) ^ x = (b ^ x) ^ k := by
  rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb, mul_comm (k : ℝ) x, Real.rpow_mul hb,
    Real.rpow_natCast]

/-- Scaling of `eLpNorm` on `Fin n → ℤ` by a nonnegative real scalar. -/
theorem eLpNorm_ofReal_mul {n : ℕ} {q : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (f : (Fin n → ℤ) → ℂ) :
    eLpNorm (fun j ↦ ((c : ℝ) : ℂ) * f j) q Measure.count =
      ENNReal.ofReal c * eLpNorm f q Measure.count := by
  change eLpNorm (((c : ℝ) : ℂ) • f) q Measure.count = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc]

private lemma summable_norm_and_tsum_le_of_tsum_eNorm {α E : Type*} [NormedAddCommGroup E]
    {F : α → E} {B : ℝ} (hB : 0 ≤ B) (hts : ∑' j, ‖F j‖ₑ ≤ ENNReal.ofReal B) :
    Summable (fun j ↦ ‖F j‖) ∧ ∑' j, ‖F j‖ ≤ B := by
  have hsum := tsum_eNorm_ne_top_iff_summable_norm.mp (hts.trans_lt ENNReal.ofReal_lt_top).ne
  have hconv : ENNReal.ofReal (∑' j, ‖F j‖) = ∑' j, ‖F j‖ₑ :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum).trans
      (tsum_congr fun _ ↦ ofReal_norm _)
  exact ⟨hsum, (ENNReal.ofReal_le_ofReal_iff hB).mp (hconv ▸ hts)⟩

/-- Summability and quantitative shell-sum upper bound for `(1 + |j - x₀| / R)^{-(n + α)}` on
`ℤ^n` for `R ≥ 1` and `α > 0`. -/
theorem latticeShell_summable_and_tsum_le {n : ℕ} (x0 : Fin n → ℤ)
    {R α : ℝ} (hR : 1 ≤ R) (hα : 0 < α) :
    Summable (fun j : Fin n → ℤ ↦ (1 + discreteLatticeNorm (j - x0) / R) ^ (-(n : ℝ) - α)) ∧
      ∑' j : Fin n → ℤ, (1 + discreteLatticeNorm (j - x0) / R) ^ (-(n : ℝ) - α) ≤
        ((5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α))⁻¹) * R ^ n := by
  suffices h0 :
      Summable (fun j : Fin n → ℤ ↦ (1 + discreteLatticeNorm j / R) ^ (-(n : ℝ) - α)) ∧
        ∑' j : Fin n → ℤ, (1 + discreteLatticeNorm j / R) ^ (-(n : ℝ) - α) ≤
          ((5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α))⁻¹) * R ^ n by
    exact ⟨(Equiv.subRight x0).summable_iff.mpr h0.1,
      ((Equiv.subRight x0).tsum_eq
        (fun k : Fin n → ℤ ↦ (1 + discreteLatticeNorm k / R) ^ (-(n : ℝ) - α))).symm ▸ h0.2⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let K : ℕ := Nat.ceil R
  have hKR_ge : R ≤ (K : ℝ) := Nat.le_ceil R
  have hKR_lt : (K : ℝ) < R + 1 := Nat.ceil_lt_add_one hR_pos.le
  have hK_pos : 1 ≤ K := Nat.one_le_ceil_iff.mpr hR_pos
  let S : ℕ → Finset (Fin n → ℤ) := fun m ↦
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-((2 ^ m * K : ℕ) : ℤ)) ((2 ^ m * K : ℕ) : ℤ)
  let f : (Fin n → ℤ) → ℝ := fun j ↦ (1 + discreteLatticeNorm j / R) ^ (-(n : ℝ) - α)
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦
    Real.rpow_nonneg (by linarith [div_nonneg (discreteLatticeNorm_nonneg j) hR_pos.le]) _
  have hneg_exp : -(n : ℝ) - α ≤ 0 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hS_mono : ∀ m, S m ⊆ S (m + 1) := fun m j hj ↦ Fintype.mem_piFinset.mpr fun l ↦ by
    have hl := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj l)
    have hp : ((2 ^ m * K : ℕ) : ℤ) ≤ ((2 ^ (m + 1) * K : ℕ) : ℤ) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_right K (Nat.pow_le_pow_right (by decide : 0 < 2) m.le_succ))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card : ∀ m : ℕ, ((S m).card : ℝ) = (2 * (2 ^ m * (K : ℝ)) + 1) ^ n := fun m ↦ by
    dsimp only [S]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin,
      show (Finset.Icc (-((2 ^ m * K : ℕ) : ℤ)) ((2 ^ m * K : ℕ) : ℤ)).card = 2 * (2 ^ m * K) + 1
        by rw [Int.card_Icc]; omega]
    push_cast; ring
  have hS0_le : ∑ j ∈ S 0, f j ≤ (5 : ℝ) ^ n * R ^ n := calc
    ∑ j ∈ S 0, f j ≤ ∑ _j ∈ S 0, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [div_nonneg (discreteLatticeNorm_nonneg j) hR_pos.le]) hneg_exp
    _ = (2 * (K : ℝ) + 1) ^ n := by simp [hS_card 0]
    _ ≤ (5 * R) ^ n := by gcongr; linarith
    _ = (5 : ℝ) ^ n * R ^ n := mul_pow _ _ _
  have hshell_le : ∀ m : ℕ,
      ∑ j ∈ S (m + 1) \ S m, f j ≤ (9 : ℝ) ^ n * R ^ n * ((2 : ℝ) ^ (-α)) ^ m := fun m ↦ by
    have hpt : ∀ j ∈ S (m + 1) \ S m, f j ≤ ((2 : ℝ) ^ (-(n : ℝ) - α)) ^ m := fun j hj ↦ by
      have hnot := (Finset.mem_sdiff.mp hj).2
      rw [Fintype.mem_piFinset] at hnot; push Not at hnot; obtain ⟨l, hl⟩ := hnot
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl
      have hlt_abs : ((2 ^ m * K : ℕ) : ℤ) < |j l| := by
        rcases hl with h1 | h2 <;> [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;>
          omega
      have hcoord : (2 : ℝ) ^ m * R < |(j l : ℝ)| :=
        (by push_cast; gcongr : (2 : ℝ) ^ m * R ≤ ((2 ^ m * K : ℕ) : ℝ)).trans_lt
          (by rw [← Int.cast_abs]; exact_mod_cast hlt_abs)
      have hnorm_ge : (2 : ℝ) ^ m ≤ 1 + discreteLatticeNorm j / R := by
        linarith [(le_div_iff₀ hR_pos).mpr (hcoord.le.trans (abs_coord_le_discreteLatticeNorm j l))]
      exact (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge hneg_exp).trans_eq
        (pow_rpow_comm (by norm_num) m _)
    have hcard_bd : ((S (m + 1) \ S m).card : ℝ) ≤ (9 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m * R ^ n := by
      have h2K : (2 : ℝ) * (2 ^ (m + 1) * (K : ℝ)) + 1 ≤ 9 * (2 : ℝ) ^ m * R := by
        have h1m : 1 ≤ (2 : ℝ) ^ m * R :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR
        rw [pow_succ']; nlinarith
      calc ((S (m + 1) \ S m).card : ℝ) ≤ ((S (m + 1)).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
        _ ≤ (9 * (2 : ℝ) ^ m * R) ^ n := by
          rw [hS_card]; exact pow_le_pow_left₀ (by positivity) h2K n
        _ = (9 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m * R ^ n := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm m n, pow_mul]
    have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) - α) = (2 : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]; congr 1; ring
    calc ∑ j ∈ S (m + 1) \ S m, f j
        ≤ ∑ _j ∈ S (m + 1) \ S m, ((2 : ℝ) ^ (-(n : ℝ) - α)) ^ m := Finset.sum_le_sum hpt
      _ = ((S (m + 1) \ S m).card : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) - α)) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (9 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m * R ^ n * ((2 : ℝ) ^ (-(n : ℝ) - α)) ^ m := by
          gcongr
      _ = (9 : ℝ) ^ n * R ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) - α)) ^ m := by
          rw [mul_pow]; ring
      _ = (9 : ℝ) ^ n * R ^ n * ((2 : ℝ) ^ (-α)) ^ m := by rw [hpow2]
  have hr_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := ((5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α))⁻¹) * R ^ n
  have hS_bound : ∀ M : ℕ, ∑ j ∈ S M, f j ≤ C := fun M ↦ by
    have hrec : ∑ j ∈ S M, f j ≤ (5 : ℝ) ^ n * R ^ n +
        (9 : ℝ) ^ n * R ^ n * ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ m := by
      rw [Finset.mul_sum]; induction M with
      | zero => simpa using hS0_le
      | succ m ih =>
        rw [← Finset.sum_sdiff (hS_mono m), Finset.sum_range_succ]; linarith [hshell_le m]
    have hgeom : ∑ m ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ m ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := by
      rw [geom_sum_eq hr_lt.ne M, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
        (sub_le_self _ (pow_nonneg hr_pos.le M))
    have : 0 ≤ (9 : ℝ) ^ n * R ^ n := by positivity
    dsimp only [C]; nlinarith
  have hfin_bound : ∀ u : Finset (Fin n → ℤ), ∑ j ∈ u, f j ≤ C := fun u ↦ by
    let B : ℕ := u.sup fun j ↦ Finset.univ.sup fun l : Fin n ↦ (j l).natAbs
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Fintype.mem_piFinset.mpr fun l ↦ by
      have h1 : (j l).natAbs ≤ B :=
        (Finset.le_sup (f := fun l : Fin n ↦ (j l).natAbs) (Finset.mem_univ l)).trans
          (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun l : Fin n ↦ (i l).natAbs) hj)
      have h2 := h1.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hK_pos))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) fun _ _ _ ↦ hf_nn _).trans (hS_bound B)
  exact ⟨summable_of_sum_le hf_nn hfin_bound, Real.tsum_le_of_sum_le hf_nn hfin_bound⟩

/-- Uniform `ℓ^1` summability and norm bound from weighted `ℓ^q` decay of order
`n (1 - q⁻¹ + γ)` (`γ > 0`, `1 ≤ q ≤ ∞`). -/
theorem exists_tsum_norm_mul_le_of_weighted_eLpNorm {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) {R : ℝ}, 1 ≤ R →
      ∀ (F : (Fin n → ℤ) → ℂ) {B : ℝ}, 0 ≤ B →
        eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
          ((n : ℝ) * (1 - q.toReal⁻¹ + γ)) : ℝ) : ℂ) * F j) q Measure.count ≤
          ENNReal.ofReal B →
        Summable (fun j ↦ ‖F j‖) ∧
          ∑' j : Fin n → ℤ, ‖F j‖ ≤ C * R ^ ((n : ℝ) * (1 - q.toReal⁻¹)) * B := by
  by_cases hq1 : q = 1
  · subst hq1; refine ⟨1, zero_lt_one, fun x0 R hR F B hB hbd ↦ ?_⟩
    have h1 : ∀ j : Fin n → ℤ, ‖F j‖ₑ ≤
        ‖(((1 + discreteLatticeNorm (j - x0) / R) ^
          ((n : ℝ) * (1 - (1 : ℝ≥0∞).toReal⁻¹ + γ)) : ℝ) : ℂ) * F j‖ₑ := fun j ↦ by
      have hw : 1 ≤ (1 + discreteLatticeNorm (j - x0) / R) ^
          ((n : ℝ) * (1 - (1 : ℝ≥0∞).toReal⁻¹ + γ)) := Real.one_le_rpow
        (by linarith [div_nonneg (discreteLatticeNorm_nonneg (j - x0)) (zero_le_one.trans hR)])
        (mul_nonneg (Nat.cast_nonneg _) (by simp [hγ.le]))
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left bot_le ((ENNReal.ofReal_le_ofReal hw).trans' (by simp))
    rw [eLpNorm_count_eq_tsum one_ne_zero ENNReal.one_ne_top] at hbd
    exact summable_norm_and_tsum_le_of_tsum_eNorm (by positivity)
      ((tsum_le_tsum h1).trans (by simpa using hbd))
  · by_cases hq_top : q = ∞
    · subst hq_top
      let C0 : ℝ := (5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-((n : ℝ) * γ)))⁻¹
      have hC0 : 0 < C0 := by
        have hlt : (2 : ℝ) ^ (-((n : ℝ) * γ)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
            (neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr hn) hγ))
        have hsub : 0 < 1 - (2 : ℝ) ^ (-((n : ℝ) * γ)) := by linarith
        positivity
      refine ⟨C0, hC0, fun x0 R hR F B hB hbd ↦ ?_⟩
      obtain ⟨hsum_sh, hle_sh⟩ :=
        latticeShell_summable_and_tsum_le x0 hR (mul_pos (Nat.cast_pos.mpr hn) hγ)
      have hpt : ∀ j : Fin n → ℤ,
          ‖F j‖ ≤ B * (1 + discreteLatticeNorm (j - x0) / R) ^ (-(n : ℝ) - (n : ℝ) * γ) :=
            fun j ↦ by
        have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) (zero_le_one.trans hR)
        have he := (eNorm_le_eLpNorm_count (p := ∞)
          (fun k ↦ (((1 + discreteLatticeNorm (k - x0) / R) ^
            ((n : ℝ) * (1 - (∞ : ℝ≥0∞).toReal⁻¹ + γ)) : ℝ) : ℂ) * F k)
          j ENNReal.top_ne_zero).trans hbd
        rw [← ofReal_norm] at he
        have hreal := (ENNReal.ofReal_le_ofReal_iff hB).mp he
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          ENNReal.toReal_top, inv_zero, sub_zero] at hreal
        have hpow_pos : 0 < (1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 + γ)) := by
          positivity
        have hinv : ((1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 + γ)))⁻¹ =
            (1 + discreteLatticeNorm (j - x0) / R) ^ (-(n : ℝ) - (n : ℝ) * γ) := by
          rw [← Real.rpow_neg (by linarith)]; congr 1; ring
        rw [← hinv, mul_comm B]
        exact (le_inv_mul_iff₀ hpow_pos).mpr (by simpa only [mul_comm] using hreal)
      have hsum_F := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hsum_sh.mul_left B)
      refine ⟨hsum_F, ((hsum_F.tsum_le_tsum hpt (hsum_sh.mul_left B)).trans_eq tsum_mul_left).trans
        ((mul_le_mul_of_nonneg_left hle_sh hB).trans_eq (by simp [Real.rpow_natCast]; ring))⟩
    · have hq_gt1 : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hconj := Real.HolderConjugate.conjExponent
        ((ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hq_top hq_gt1) : 1 < q.toReal)
      let q' : ℝ := q.toReal.conjExponent
      have hq'_pos : 0 < q' := hconj.symm.pos
      have hq'_inv : 1 / q' = 1 - q.toReal⁻¹ := by
        have h1 := hconj.inv_add_inv_eq_one; rw [one_div] at *; linarith
      let α : ℝ := (n : ℝ) * γ * q'
      let C0 : ℝ := (5 : ℝ) ^ n + (9 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-α))⁻¹
      have hC0 : 0 < C0 := by
        have hlt : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
          (neg_lt_zero.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hγ) hq'_pos))
        have : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
        positivity
      refine ⟨C0 ^ (1 / q'), Real.rpow_pos_of_pos hC0 _, fun x0 R hR F B hB hbd ↦ ?_⟩
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      obtain ⟨hsum_sh, hle_sh⟩ := latticeShell_summable_and_tsum_le x0 hR
        (mul_pos (mul_pos (Nat.cast_pos.mpr hn) hγ) hq'_pos)
      let W : (Fin n → ℤ) → ℝ := fun j ↦
        (1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 - q.toReal⁻¹ + γ))
      let a : (Fin n → ℤ) → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (W j)⁻¹
      let b : (Fin n → ℤ) → ℝ≥0∞ := fun j ↦ ‖((W j : ℝ) : ℂ) * F j‖ₑ
      have hW_pos : ∀ j, 0 < W j := fun j ↦ Real.rpow_pos_of_pos
        (by linarith [div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le]) _
      have hab_eq : ∀ j, ‖F j‖ₑ = a j * b j := fun j ↦ by
        dsimp only [a, b]; rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (hW_pos j).le, ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (hW_pos j).le), inv_mul_cancel₀ (hW_pos j).ne',
          ENNReal.ofReal_one, one_mul]
      have ha_tsum : (∑' j, a j ^ q') ^ (1 / q') ≤
          ENNReal.ofReal (C0 ^ (1 / q') * R ^ ((n : ℝ) * (1 - q.toReal⁻¹))) := by
        have ha_eq : ∀ j, a j ^ q' =
            ENNReal.ofReal ((1 + discreteLatticeNorm (j - x0) / R) ^ (-(n : ℝ) - α)) := fun j ↦ by
          have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
          dsimp only [a, W]
          rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hW_pos j).le) hq'_pos.le,
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_mul (by positivity)]
          congr 2; dsimp only [α]; rw [← hq'_inv]; field_simp [hq'_pos.ne']; ring
        simp_rw [ha_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg
          (by linarith [div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le]) _) hsum_sh]
        refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle_sh)
          (one_div_nonneg.mpr hq'_pos.le)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq'_pos.le),
          Real.mul_rpow hC0.le (pow_nonneg hR_pos.le n), ← Real.rpow_natCast R n,
          ← Real.rpow_mul hR_pos.le, mul_comm (n : ℝ) (1 / q'), hq'_inv, mul_comm (1 -
            q.toReal⁻¹) (n : ℝ)]
      have hb_tsum : (∑' j, b j ^ q.toReal) ^ (1 / q.toReal) ≤ ENNReal.ofReal B := by
        dsimp only [b]; rwa [← eLpNorm_count_eq_tsum (lt_trans zero_lt_one hq_gt1).ne' hq_top]
      exact summable_norm_and_tsum_le_of_tsum_eNorm (by positivity) (calc
        ∑' j, ‖F j‖ₑ = ∑' j, a j * b j := tsum_congr hab_eq
        _ ≤ (∑' j, a j ^ q') ^ (1 / q') * (∑' j, b j ^ q.toReal) ^ (1 / q.toReal) :=
            ENNReal.inner_le_Lp_mul_Lq_tsum a b hconj.symm
        _ ≤ ENNReal.ofReal (C0 ^ (1 / q') * R ^ ((n : ℝ) * (1 - q.toReal⁻¹))) * ENNReal.ofReal B :=
            mul_le_mul' ha_tsum hb_tsum
        _ = ENNReal.ofReal (C0 ^ (1 / q') * R ^ ((n : ℝ) * (1 - q.toReal⁻¹)) * B) :=
            (ENNReal.ofReal_mul (by positivity)).symm)

/-- Moment summability follows automatically from the weighted `ℓ^q` decay of an explicit-scale
discrete `(p, q, s, ε)`-molecule. -/
theorem summable_moment_of_weighted_eLpNorm {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (_hp₀ : 0 < p)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {s : ℕ} {eps : ℝ} (heps : 0 < eps)
    {x0 : Fin n → ℤ} {R : ℝ} (hR : 1 ≤ R) {M : (Fin n → ℤ) → ℂ}
    (hM : eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
      ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * M j) q Measure.count < ⊤)
    {β : Fin n → ℕ} (hβ : (∑ l : Fin n, β l) ≤ s) :
    Summable fun j ↦ multiPow j β * M j := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let Cx : ℝ := R + ∑ l : Fin n, ‖(x0 l : ℂ)‖ + 1
  have hsum_x0_nn : 0 ≤ ∑ l : Fin n, ‖(x0 l : ℂ)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCx_pos : 0 < Cx := by dsimp only [Cx]; linarith
  have hcoord : ∀ j l, ‖((j l : ℤ) : ℂ)‖ ≤ Cx * (1 + discreteLatticeNorm (j - x0) / R) :=
    fun j l ↦ by
    have hsum_s : ‖(x0 l : ℂ)‖ ≤ ∑ i : Fin n, ‖(x0 i : ℂ)‖ :=
      Finset.single_le_sum (f :=
        fun i : Fin n ↦ ‖(x0 i : ℂ)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
    have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
    have hc1 : ‖(((j - x0) l : ℤ) : ℂ)‖ ≤ R * (discreteLatticeNorm (j - x0) / R) := by
      rw [Complex.norm_intCast,
        mul_div_cancel₀ _ hR_pos.ne']; exact abs_coord_le_discreteLatticeNorm (j - x0) l
    calc ‖(j l : ℂ)‖ = ‖(((j - x0) l : ℤ) : ℂ) + (x0 l : ℂ)‖ := by simp [Pi.sub_apply]
      _ ≤ ‖(((j - x0) l : ℤ) : ℂ)‖ + ‖(x0 l : ℂ)‖ := norm_add_le _ _
      _ ≤ Cx * (1 + discreteLatticeNorm (j - x0) / R) := by dsimp only [Cx]; nlinarith
  have hmono_le : ∀ j, ‖multiPow j β‖ ≤
      Cx ^ (∑ l : Fin n, β l) * (1 + discreteLatticeNorm (j - x0) / R) ^ (s : ℝ) := fun j ↦ by
    have hmul_c : ‖multiPow j β‖ ≤
      (Cx * (1 + discreteLatticeNorm (j - x0) / R)) ^ (∑ l : Fin n, β l) := by
      rw [multiPow_def, norm_prod,
        ← Finset.prod_pow_eq_pow_sum]; simp_rw [norm_pow]; gcongr with l; exact hcoord j l
    rw [mul_pow, ← Real.rpow_natCast (1 + discreteLatticeNorm (j - x0) / R) (∑ l, β l)] at hmul_c
    have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
    exact hmul_c.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.cast_le.mpr hβ))
        (pow_nonneg hCx_pos.le _))
  have hexp_le : (n : ℝ) * (1 - q.toReal⁻¹ + eps) + (s : ℝ) ≤
      (n : ℝ) * moleculeExponent n p q s eps := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmax := le_max_right 0 ((s : ℝ) / n - (1 / p - 1))
    have hdiv : (s : ℝ) = (n : ℝ) * ((s : ℝ) / n) := by field_simp [hn_pos.ne']
    dsimp only [moleculeExponent]; rw [one_div q.toReal]; nlinarith
  have hpt_norm : ∀ j,
      ‖(((1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) : ℝ) : ℂ) *
          (multiPow j β * M j)‖ ≤
        ‖((Cx ^ (∑ l : Fin n, β l) : ℝ) : ℂ) *
          ((((1 + discreteLatticeNorm (j - x0) / R) ^
            ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * M j)‖ := fun j ↦ by
    have hdn := div_nonneg (discreteLatticeNorm_nonneg (j - x0)) hR_pos.le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (pow_nonneg hCx_pos.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc (1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) *
          (‖multiPow j β‖ * ‖M j‖)
        ≤ (1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) *
            (Cx ^ (∑ l : Fin n, β l) * (1 +
              discreteLatticeNorm (j - x0) / R) ^ (s : ℝ) * ‖M j‖) := by
          gcongr; exact hmono_le j
      _ = Cx ^ (∑ l : Fin n, β l) *
            ((1 + discreteLatticeNorm (j - x0) / R) ^ ((n : ℝ) * (1 - q.toReal⁻¹ + eps) +
              s) * ‖M j‖) := by
          rw [Real.rpow_add (by linarith)]; ring
      _ ≤ _ := by gcongr; linarith
  have heLp_le : eLpNorm (fun j ↦ (((1 + discreteLatticeNorm (j - x0) / R) ^
      ((n : ℝ) * (1 - q.toReal⁻¹ + eps)) : ℝ) : ℂ) * (multiPow j β * M j)) q Measure.count ≤
      ENNReal.ofReal (Cx ^ (∑ l : Fin n, β l) * (eLpNorm (fun j ↦
        (((1 + discreteLatticeNorm (j - x0) / R) ^
          ((n : ℝ) * moleculeExponent n p q s eps) : ℝ) : ℂ) * M j) q Measure.count).toReal) :=
    ((eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hpt_norm).trans_eq
      (eLpNorm_ofReal_mul (pow_nonneg hCx_pos.le _) _)).trans_eq
      (by rw [ENNReal.ofReal_mul (pow_nonneg hCx_pos.le _), ENNReal.ofReal_toReal hM.ne])
  obtain ⟨_, _, hts⟩ := exists_tsum_norm_mul_le_of_weighted_eLpNorm hn hq heps
  exact Summable.of_norm (hts x0 hR (fun j ↦ multiPow j β * M j)
    (mul_nonneg (pow_nonneg hCx_pos.le _) ENNReal.toReal_nonneg) heLp_le).1

end ShellSummability

section DualPolyBasis

private lemma eq_zero_of_sum_multiPow_eq_zero : ∀ (n s : ℕ) (c : (Fin n → ℕ) → ℂ),
    (∀ j : Fin n → ℤ, ∑ β ∈ polyIdxFinset n s, c β * multiPow j β = 0) →
    ∀ β ∈ polyIdxFinset n s, c β = 0
  | 0, s, c, h, β, _ => by
    have h0 : β = 0 := funext fun l ↦ Fin.elim0 l
    have hs0 : polyIdxFinset 0 s = {0} := by
      ext γ; simp only [mem_polyIdxFinset, Finset.mem_singleton, Finset.univ_eq_empty,
        Finset.sum_empty, Nat.zero_le, true_iff]; exact funext fun l ↦ Fin.elim0 l
    have hev := h 0; rw [hs0, Finset.sum_singleton, multiPow_zero_exp, mul_one] at hev
    simpa [h0] using hev
  | n + 1, s, c, h, β, hβ => by
    have h1d : ∀ j' : Fin n → ℤ, ∀ d ≤ s,
        ∑ γ ∈ polyIdxFinset n (s - d), c (Fin.cons d γ) * multiPow j' γ = 0 := fun j' ↦ by
      let A : ℕ → ℂ := fun d ↦ ∑ γ ∈ polyIdxFinset n (s - d), c (Fin.cons d γ) * multiPow j' γ
      let P : Polynomial ℂ := ∑ d ∈ Finset.range (s + 1), Polynomial.C (A d) * Polynomial.X ^ d
      have hdeg : P.natDegree < s + 1 := Nat.lt_succ_iff.mpr
        (Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ Nat.le_of_lt_succ
          ((Polynomial.natDegree_C_mul_X_pow_le (A d) d).trans_lt (Finset.mem_range.mp hd)))
      have heval : ∀ t ∈ Finset.range (s + 1), P.eval (t : ℂ) = 0 := fun t _ ↦ by
        have ht_ev : P.eval (t : ℂ) =
            ∑ β ∈ polyIdxFinset (n + 1) s, c β * multiPow (Fin.cons (t : ℤ) j') β := by
          dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, A, Finset.sum_mul, Finset.sum_sigma']
          symm; refine Finset.sum_bij (fun α _ ↦ (⟨α 0, Fin.tail α⟩ : Σ _ : ℕ, Fin n → ℕ))
            (fun α hα ↦ ?_) (fun α₁ _ α₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun α _ ↦ ?_)
          · rw [mem_polyIdxFinset, Fin.sum_univ_succ] at hα
            rw [Finset.mem_sigma, Finset.mem_range, mem_polyIdxFinset]; dsimp only
            exact ⟨by omega, by simpa [Fin.tail] using (by omega : ∑ i : Fin n, α i.succ ≤ s - α 0)⟩
          · have h0 : α₁ 0 = α₂ 0 := congrArg Sigma.fst heq
            have htl : Fin.tail α₁ = Fin.tail α₂ := by simpa [h0] using (Sigma.ext_iff.mp heq).2
            rw [← Fin.cons_self_tail α₁, ← Fin.cons_self_tail α₂, h0, htl]
          · refine ⟨Fin.cons p.1 p.2, ?_, by ext <;> simp [Fin.cons_zero, Fin.tail_cons]⟩
            rw [mem_polyIdxFinset, Fin.sum_univ_succ, Fin.cons_zero]
            have hp1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
            have hp2 := mem_polyIdxFinset.mp (Finset.mem_sigma.mp hp).2
            simp only [Fin.cons_succ]; omega
          · simp only [multiPow_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
              Int.cast_natCast, Fin.cons_self_tail, Fin.tail]; ring
        exact ht_ev.trans (h (Fin.cons (t : ℤ) j'))
      have hP_zero : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
        ((Finset.range (s + 1)).image (Nat.cast : ℕ → ℂ))
        (fun z hz ↦ let ⟨t, ht, htz⟩ := Finset.mem_image.mp hz; htz ▸ heval t ht)
        (by rwa [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range])
      intro d hd
      have hcoeff := congrArg (fun q : Polynomial ℂ ↦ Polynomial.lcoeff ℂ d q) hP_zero
      change (Polynomial.lcoeff ℂ d) P = 0 at hcoeff
      dsimp only [P] at hcoeff; rw [map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le hd)] using hcoeff
    have hβs := mem_polyIdxFinset.mp hβ; rw [Fin.sum_univ_succ] at hβs
    have htail : Fin.tail β ∈ polyIdxFinset n (s - β 0) := by
      rw [mem_polyIdxFinset]; simpa [Fin.tail] using (by omega : ∑ i : Fin n, β i.succ ≤ s - β 0)
    simpa [Fin.cons_self_tail] using eq_zero_of_sum_multiPow_eq_zero n (s - β 0)
      (fun γ ↦ c (Fin.cons (β 0) γ)) (fun j' ↦ h1d j' (β 0) ((Nat.le_add_right _ _).trans hβs))
      (Fin.tail β) htail

private lemma poly_eqOn_cube_eq {n s : ℕ} {a : Fin n → ℤ} {L : ℕ} (hL : s + 1 ≤ L)
    {P₁ P₂ : (Fin n → ℤ) → ℂ} (h₁ : P₁ ∈ polySubmodule n s) (h₂ : P₂ ∈ polySubmodule n s)
    (heq : ∀ j ∈ discreteCube a L, P₁ j = P₂ j) : P₁ = P₂ := by
  obtain ⟨_, _, htc⟩ := exists_poly_taylorCoeff_markov_le n s
  obtain ⟨c, hcexp, hc_bd⟩ :=
    htc a L hL (P₁ - P₂) ((isPolyOfDeg_def s _).mpr (Submodule.sub_mem _ h₁ h₂))
  have hsum0 : ∑ i ∈ discreteCube a L, ‖(P₁ - P₂) i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [heq i hi]
  ext j; rw [← sub_eq_zero]; change (P₁ - P₂) j = 0; rw [hcexp j]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  have hbd := hc_bd β hβ; rw [hsum0, mul_zero, Real.sqrt_zero, mul_zero] at hbd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  rw [norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left hbd (pow_pos hL_pos _)), zero_mul]

private lemma star_mem_polySubmodule' {n d : ℕ} {P : (Fin n → ℤ) → ℂ}
    (hP : P ∈ polySubmodule n d) : (fun j ↦ star (P j)) ∈ polySubmodule n d := by
  obtain ⟨c, rfl⟩ := isPolyOfDeg_iff.mp ((isPolyOfDeg_def d P).mp hP)
  have hfun : (fun j : Fin n → ℤ ↦ star (∑ β ∈ polyIdxFinset n d, c β * multiPow j β)) =
      ∑ β ∈ polyIdxFinset n d, star (c β) • fun j : Fin n → ℤ ↦ multiPow j β := by
    ext j; simp only [star_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      multiPow_def, star_prod, star_pow, Complex.star_def, map_intCast]
  rw [hfun]; exact Submodule.sum_mem _ fun β hβ ↦
    Submodule.smul_mem _ _ (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hβ))

private noncomputable def toPolyEquiv {n s : ℕ} (x0 : Fin n → ℤ) :
    (↥(polyIdxFinset n s) → ℂ) ≃ₗ[ℂ] ↥(polySubmodule n s) :=
  let toFun : (↥(polyIdxFinset n s) → ℂ) → ↥(polySubmodule n s) := fun c ↦
    ⟨fun j ↦ ∑ β : ↥(polyIdxFinset n s), c β * multiPow (j - x0) β.1, by
      have hfun : (fun j ↦ ∑ β : ↥(polyIdxFinset n s), c β * multiPow (j - x0) β.1) =
          ∑ β : ↥(polyIdxFinset n s), c β • fun j ↦ multiPow (j - x0) β.1 := by
            ext j; simp [Finset.sum_apply]
      rw [hfun]; refine Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ ?_
      simpa [sub_eq_add_neg] using
        translate_mem_polySubmodule (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp β.2)) (-x0)⟩
  LinearEquiv.ofBijective
    { toFun := toFun
      map_add' := fun c₁ c₂ ↦ Subtype.ext (funext fun j ↦ by
        simp only [toFun, Pi.add_apply, add_mul, Finset.sum_add_distrib]; rfl)
      map_smul' := fun r c ↦ Subtype.ext (funext fun j ↦ by
        change (∑ β : ↥(polyIdxFinset n s), (r * c β) * multiPow (j - x0) β.1) =
          r * (∑ β : ↥(polyIdxFinset n s), c β * multiPow (j - x0) β.1)
        simp_rw [mul_assoc, Finset.mul_sum]) }
    ⟨fun c₁ c₂ h ↦ by
      ext β; rw [← sub_eq_zero]
      have hc := eq_zero_of_sum_multiPow_eq_zero n s
        (fun γ ↦ if hγ : γ ∈ polyIdxFinset n s then c₁ ⟨γ, hγ⟩ -
          c₂ ⟨γ, hγ⟩ else 0) (fun j ↦ ?_) β.1 β.2
      · simpa [β.2] using hc
      · have hj : (∑ γ : ↥(polyIdxFinset n s), (c₁ γ - c₂ γ) * multiPow j γ.1) = 0 := by
          simpa [toFun, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using
            congrFun (congrArg Subtype.val h) (j + x0)
        rw [← Finset.sum_coe_sort (polyIdxFinset n s)]
        exact (Finset.sum_congr rfl fun γ _ ↦ by simp [γ.2]).trans hj,
    fun P ↦ by
      obtain ⟨c, hc⟩ :=
        isPolyOfDeg_iff.mp ((isPolyOfDeg_def s _).mpr (translate_mem_polySubmodule P.2 x0))
      refine ⟨fun β ↦ c β.1, Subtype.ext (funext fun j ↦ ?_)⟩
      change (∑ β : ↥(polyIdxFinset n s), c β.1 * multiPow (j - x0) β.1) = P.1 j
      rw [Finset.sum_coe_sort (polyIdxFinset n s) (fun β ↦ c β * multiPow (j - x0) β)]
      simpa [sub_add_cancel] using (congrFun hc (j - x0)).symm⟩

private lemma toPolyEquiv_apply {n s : ℕ} (x0 : Fin n → ℤ) (c : ↥(polyIdxFinset n s) → ℂ)
    (j : Fin n → ℤ) :
    (toPolyEquiv x0 c).1 j = ∑ β : ↥(polyIdxFinset n s), c β * multiPow (j - x0) β.1 := rfl

private noncomputable def toCubePolyEquiv {n s : ℕ} (a : Fin n → ℤ) {side : ℕ} (hs : s + 1 ≤ side) :
    ↥(polySubmodule n s) ≃ₗ[ℂ] ↥(cubePolySubmodule a side s) :=
  LinearEquiv.ofBijective
    { toFun := fun P ↦ ⟨toCubeL2 (discreteCube a side) P.1, Submodule.mem_map.mpr ⟨P.1, P.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun P₁ P₂ h ↦ Subtype.ext (poly_eqOn_cube_eq (a := a) hs P₁.2 P₂.2 fun j hj ↦
        congrArg (fun u : ↥(cubePolySubmodule a side s) ↦ u.1 ⟨j, hj⟩) h),
      fun w ↦ let ⟨P, hP, hPQ⟩ := Submodule.mem_map.mp w.2; ⟨⟨P, hP⟩, Subtype.ext hPQ⟩⟩

private lemma toCubePolyEquiv_apply {n s : ℕ} (a : Fin n → ℤ) {side : ℕ} (hs : s + 1 ≤ side)
    (P : ↥(polySubmodule n s)) (j : ↥(discreteCube a side)) :
    (toCubePolyEquiv a hs P).1 j = P.1 j.1 := toCubeL2_apply (discreteCube a side) P.1 j

/-- Biorthogonal dual polynomial basis `ψ_β ∈ 𝒫_s(ℤ^n)` on a centered discrete cube
`Q_{x₀ - L, 2L + 1}` (`L ≥ s + 1`), satisfying `‖ψ_β(j)‖ ≤ C L^{-(n + |β|)}`. -/
theorem exists_dualPolyBasis_cube (n s : ℕ) :
    ∃ C > (0 : ℝ), ∀ (x0 : Fin n → ℤ) (L : ℕ), s + 1 ≤ L →
      let a : Fin n → ℤ := fun l ↦ x0 l - (L : ℤ)
      let side : ℕ := 2 * L + 1
      let Q : Finset (Fin n → ℤ) := discreteCube a side
      ∃ ψ : (Fin n → ℕ) → (Fin n → ℤ) → ℂ,
        (∀ β ∈ polyIdxFinset n s, ψ β ∈ polySubmodule n s) ∧
        (∀ β ∈ polyIdxFinset n s, ∀ γ ∈ polyIdxFinset n s,
          ∑ j ∈ Q, multiPow (j - x0) γ * ψ β j = if β = γ then 1 else 0) ∧
        (∀ β ∈ polyIdxFinset n s, ∀ j ∈ Q,
          ‖ψ β j‖ ≤ C * (L : ℝ) ^ (-((n + ∑ l : Fin n, β l : ℕ) : ℝ))) := by
  obtain ⟨Cm, hCm, hmark⟩ := exists_discrete_poly_markov n s
  obtain ⟨Ct, hCt, htc⟩ := exists_poly_taylorCoeff_markov_le n s
  refine ⟨Cm * Ct, mul_pos hCm hCt, fun x0 L hL ↦ ?_⟩
  dsimp only
  let a : Fin n → ℤ := fun l ↦ x0 l - (L : ℤ)
  let side : ℕ := 2 * L + 1
  let Q : Finset (Fin n → ℤ) := discreteCube a side
  have hs_side : s + 1 ≤ side := by dsimp only [side]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let E := cubePolySubmodule a side s
  have : CompleteSpace ↥E := FiniteDimensional.completeSpace ℂ ↥E
  have hQ_sub : discreteCube x0 (L + 1) ⊆ Q := fun j hj ↦ mem_discreteCube.mpr fun l ↦ by
    have hl := mem_discreteCube.mp hj l; dsimp only [a, side]; omega
  let e_cube : ↥(polySubmodule n s) ≃ₗ[ℂ] ↥E := toCubePolyEquiv a hs_side
  let e_all : (↥(polyIdxFinset n s) → ℂ) ≃ₗ[ℂ] ↥E := (toPolyEquiv x0).trans e_cube
  have hsingle : ∀ β : ↥(polyIdxFinset n s), ∃ ψβ : (Fin n → ℤ) → ℂ,
      ψβ ∈ polySubmodule n s ∧
      (∀ γ ∈ polyIdxFinset n s,
        ∑ j ∈ Q, multiPow (j - x0) γ * ψβ j = if β.1 = γ then 1 else 0) ∧
      (∀ j ∈ Q, ‖ψβ j‖ ≤ (Cm * Ct) * (L : ℝ) ^ (-((n + ∑ l : Fin n, β.1 l : ℕ) : ℝ))) :=
      fun β ↦ by
    let L_lin : ↥E →ₗ[ℂ] ℂ := (LinearMap.proj β).comp e_all.symm.toLinearMap
    let dβ : ℝ := (∑ l : Fin n, β.1 l : ℕ)
    let C_bd : ℝ := Ct * (L : ℝ) ^ (-dβ) * (L : ℝ) ^ (-((n : ℝ) / 2))
    have hL_bd : ∀ w : ↥E, ‖L_lin w‖ ≤ C_bd * ‖w‖ := fun w ↦ by
      let P : ↥(polySubmodule n s) := e_cube.symm w
      have hw_eq : ∀ j : ↥Q, P.1 j.1 = w.1 j := fun j ↦
        (toCubePolyEquiv_apply a hs_side P j).symm.trans
          (congrArg (fun u : ↥E ↦ u.1 j) (e_cube.apply_symm_apply w))
      obtain ⟨c', hc'_exp, hc'_bd⟩ :=
        htc x0 (L + 1) (by omega) P.1 ((isPolyOfDeg_def s _).mpr P.2)
      have hc_eq : L_lin w = c' β.1 := by
        have hP_eq : toPolyEquiv x0 (fun γ ↦ c' γ.1) = P := Subtype.ext (funext fun j ↦ by
          rw [toPolyEquiv_apply,
            Finset.sum_coe_sort (polyIdxFinset n s) (fun γ ↦ c' γ * multiPow (j - x0) γ),
            ← hc'_exp j])
        have h2 := ((toPolyEquiv x0).symm_apply_eq).mpr hP_eq.symm
        change ((toPolyEquiv x0).symm P) β = c' β.1; rw [h2]
      have hsum_Q : ∑ i ∈ discreteCube x0 (L + 1), ‖P.1 i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ Q, ‖P.1 i‖ ^ 2 := by
          change ‖w.1‖ ^ 2 = _
          rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort Q fun i ↦ ‖P.1 i‖ ^ 2]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_eq i]
        exact hw_sq ▸ Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ sq_nonneg _
      have hinv_le : (((L + 1 : ℕ) ^ n : ℕ) : ℝ)⁻¹ ≤ ((L : ℝ) ^ n)⁻¹ := by
        rw [inv_le_inv₀ (by exact_mod_cast pow_pos (Nat.succ_pos L) n) (pow_pos hL_pos n)]
        exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ L) n
      have hsqrt : √((((L + 1 : ℕ) ^ n : ℕ) : ℝ)⁻¹ * ∑ i ∈ discreteCube x0 (L + 1), ‖P.1 i‖ ^ 2) ≤
          (L : ℝ) ^ (-((n : ℝ) / 2)) * ‖w‖ := by
        refine (Real.sqrt_le_sqrt (mul_le_mul hinv_le hsum_Q
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg w), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_neg hL_pos.le, ← Real.rpow_mul hL_pos.le]
        congr 2; ring
      have hL_inv : 1 ≤ (L : ℝ) ^ (-dβ) * ((L + 1 : ℕ) : ℝ) ^ (∑ l : Fin n, β.1 l) := by
        have h1 : (L : ℝ) ^ (∑ l : Fin n, β.1 l) ≤ ((L + 1 : ℕ) : ℝ) ^ (∑ l : Fin n, β.1 l) := by
          gcongr; exact Nat.le_succ L
        have h2 : (L : ℝ) ^ (-dβ) * (L : ℝ) ^ (∑ l : Fin n, β.1 l) = 1 := by
          dsimp only [dβ]; rw [← Real.rpow_natCast (L : ℝ) _, ← Real.rpow_add hL_pos]; simp
        linarith [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL_pos.le (-dβ))]
      rw [hc_eq]
      calc ‖c' β.1‖
          ≤ (L : ℝ) ^ (-dβ) * (‖c' β.1‖ * ((L + 1 : ℕ) : ℝ) ^ (∑ l : Fin n, β.1 l)) := by
            linarith [le_mul_of_one_le_right (norm_nonneg (c' β.1)) hL_inv]
        _ ≤ (L : ℝ) ^ (-dβ) * (Ct * ((L : ℝ) ^ (-((n : ℝ) / 2)) * ‖w‖)) := mul_le_mul_of_nonneg_left
            ((hc'_bd β.1 β.2).trans (mul_le_mul_of_nonneg_left hsqrt hCt.le)) (by positivity)
        _ = C_bd * ‖w‖ := by dsimp only [C_bd]; ring
    let L_cont : StrongDual ℂ ↥E := L_lin.mkContinuous C_bd hL_bd
    let v : ↥E := (InnerProductSpace.toDual ℂ ↥E).symm L_cont
    have hv_norm : ‖v‖ ≤ C_bd := (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ ↥E).symm
      L_cont).le.trans (LinearMap.mkContinuous_norm_le L_lin (by positivity) hL_bd)
    let Pv : ↥(polySubmodule n s) := e_cube.symm v
    have hv_eq : ∀ j : ↥Q, v.1 j = Pv.1 j.1 := fun j ↦
      (congrArg (fun u : ↥E ↦ u.1 j)
        (e_cube.apply_symm_apply v)).symm.trans (toCubePolyEquiv_apply a hs_side Pv j)
    let ψβ : (Fin n → ℤ) → ℂ := fun j ↦ star (Pv.1 j)
    have hψβ_mem : ψβ ∈ polySubmodule n s := star_mem_polySubmodule' Pv.2
    refine ⟨ψβ, hψβ_mem, fun γ hγ ↦ ?_, fun j hj ↦ ?_⟩
    · let Pg : ↥(polySubmodule n s) := ⟨fun j ↦ multiPow (j - x0) γ, by
        simpa [sub_eq_add_neg] using translate_mem_polySubmodule
          (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hγ)) (-x0)⟩
      have hL_val : L_cont (e_cube Pg) = if β.1 = γ then (1 : ℂ) else 0 := by
        have hPg_eq : Pg = toPolyEquiv x0 (fun α ↦ if α.1 = γ then (1 : ℂ) else 0) :=
          Subtype.ext (funext fun j ↦ by
            rw [toPolyEquiv_apply, Finset.sum_coe_sort (polyIdxFinset n s)
              (fun α ↦ (if α = γ then (1 : ℂ) else 0) * multiPow (j - x0) α)]; simp [Pg, hγ])
        have h1 : e_all.symm (e_cube Pg) = (toPolyEquiv x0).symm Pg :=
          congrArg (toPolyEquiv x0).symm (e_cube.symm_apply_apply Pg)
        change (e_all.symm (e_cube Pg)) β = _; rw [h1, hPg_eq, (toPolyEquiv x0).symm_apply_apply]
      have hsum_eq : ∑ j ∈ Q, multiPow (j - x0) γ * ψβ j = ⟪v, e_cube Pg⟫_ℂ := by
        change ∑ j ∈ Q, Pg.1 j * star (Pv.1 j) = ⟪v.1, (e_cube Pg).1⟫_ℂ
        rw [PiLp.inner_apply, ← Finset.sum_coe_sort Q fun j ↦ Pg.1 j * star (Pv.1 j)]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [hv_eq j, toCubePolyEquiv_apply a hs_side Pg j, RCLike.inner_apply, Complex.star_def]
      exact hsum_eq.trans (InnerProductSpace.toDual_symm_apply.trans hL_val)
    · let ψ_shift : (Fin n → ℤ) → ℂ := fun i ↦ ψβ (i + a)
      have hm := hmark side hs_side ψ_shift
        ((isPolyOfDeg_def s _).mpr (translate_mem_polySubmodule hψβ_mem a)) (j - a)
        (mem_discreteCube.mpr fun l ↦ by have hl := mem_discreteCube.mp hj l; simp; omega)
      have hL2_eq : ∑ i ∈ discreteCube (0 : Fin n → ℤ) side, ‖ψ_shift i‖ ^ 2 = ‖v‖ ^ 2 := by
        have h1 : ∑ i ∈ discreteCube (0 : Fin n → ℤ) side, ‖ψ_shift i‖ ^ 2 = ∑ i ∈ Q, ‖ψβ i‖ ^ 2 :=
          Finset.sum_bij (fun i _ ↦ i + a)
            (fun i hi ↦ mem_discreteCube.mpr fun l ↦ by
              have hl := mem_discreteCube.mp hi l; simp at hl ⊢; omega)
            (fun _ _ _ _ he ↦ add_right_cancel he)
            (fun i hi ↦ ⟨i - a, mem_discreteCube.mpr fun l ↦ by
              have hl := mem_discreteCube.mp hi l; simp; omega, sub_add_cancel i a⟩)
            (fun _ _ ↦ rfl)
        have h2 : ∑ i ∈ Q, ‖ψβ i‖ ^ 2 = ‖v‖ ^ 2 := by
          change ∑ i ∈ Q, ‖star (Pv.1 i)‖ ^ 2 = ‖v.1‖ ^ 2
          rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort Q fun i ↦ ‖star (Pv.1 i)‖ ^ 2]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_eq i, norm_star]
        exact h1.trans h2
      rw [show ψ_shift (j - a) = ψβ j by simp [ψ_shift, sub_add_cancel], hL2_eq] at hm
      have hside_inv : (((side ^ n : ℕ) : ℝ)⁻¹) ≤ ((L : ℝ) ^ n)⁻¹ := by
        rw [inv_le_inv₀ (by exact_mod_cast pow_pos (by omega : 0 < side) n) (pow_pos hL_pos n)]
        exact_mod_cast Nat.pow_le_pow_left (by dsimp only [side]; omega : L ≤ side) n
      have hadd_rpow : (L : ℝ) ^ (-((n : ℝ) / 2)) * ((L : ℝ) ^ (-dβ) * (L : ℝ) ^ (-((n : ℝ) / 2))) =
          (L : ℝ) ^ (-((n + ∑ l : Fin n, β.1 l : ℕ) : ℝ)) := by
        dsimp only [dβ]; rw [mul_left_comm, ← Real.rpow_add hL_pos,
          ← Real.rpow_add hL_pos]; congr 1; push_cast; ring
      calc ‖ψβ j‖ ≤ Cm * √(((L : ℝ) ^ n)⁻¹ * C_bd ^ 2) := hm.trans (by gcongr)
        _ = Cm * ((L : ℝ) ^ (-((n : ℝ) / 2)) * C_bd) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
              ← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_neg hL_pos.le,
                ← Real.rpow_mul hL_pos.le]; congr 2; ring_nf
        _ = (Cm * Ct) * (L : ℝ) ^ (-((n + ∑ l : Fin n, β.1 l : ℕ) : ℝ)) := by
            dsimp only [C_bd]; rw [← hadd_rpow]; ring
  classical
  choose ψ hψ using hsingle
  exact ⟨fun β ↦ if hβ : β ∈ polyIdxFinset n s then ψ ⟨β, hβ⟩ else 0,
    fun β hβ ↦ by simp [hβ, (hψ ⟨β, hβ⟩).1],
    fun β hβ γ hγ ↦ by simp only [hβ, ↓reduceDIte]; exact (hψ ⟨β, hβ⟩).2.1 γ hγ,
    fun β hβ j hj ↦ by simp only [hβ, ↓reduceDIte]; exact (hψ ⟨β, hβ⟩).2.2 j hj⟩

/-- Expansion of `discreteCubePolyProj` on `Q_{x₀ - L, 2L + 1}` in a biorthogonal dual
polynomial basis `ψ`. -/
theorem discreteCubePolyProj_eqOn_dualBasis {n s : ℕ} (x0 : Fin n → ℤ) {L : ℕ}
    (ψ : (Fin n → ℕ) → (Fin n → ℤ) → ℂ)
    (hψ_mem : ∀ β ∈ polyIdxFinset n s, ψ β ∈ polySubmodule n s)
    (hψ_dual : ∀ β ∈ polyIdxFinset n s, ∀ γ ∈ polyIdxFinset n s,
      ∑ j ∈ discreteCube (fun l ↦ x0 l - (L : ℤ)) (2 * L + 1),
        multiPow (j - x0) γ * ψ β j = if β = γ then 1 else 0)
    (f : (Fin n → ℤ) → ℂ) :
    let a : Fin n → ℤ := fun l ↦ x0 l - (L : ℤ)
    let side : ℕ := 2 * L + 1
    let Q := discreteCube a side
    ∀ j ∈ Q, discreteCubePolyProj a side s f j =
      ∑ β ∈ polyIdxFinset n s, (∑ i ∈ Q, multiPow (i - x0) β * f i) * ψ β j := by
  intro a side Q j hj
  let c : (Fin n → ℕ) → ℂ := fun β ↦ ∑ i ∈ Q, multiPow (i - x0) β * f i
  let P₁ := discreteCubePolyProj a side s f
  let P₂ : (Fin n → ℤ) → ℂ := fun k ↦ ∑ β ∈ polyIdxFinset n s, c β * ψ β k
  have hP₂_mem : P₂ ∈ polySubmodule n s := by
    have hfun : P₂ = ∑ β ∈ polyIdxFinset n s, c β • ψ β := by ext k; simp [P₂, Finset.sum_apply]
    exact hfun ▸ Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ (hψ_mem β hβ)
  have hpair_mono : ∀ γ ∈ polyIdxFinset n s, ∑ k ∈ Q, multiPow (k - x0) γ * (P₁ k - P₂ k) = 0 :=
    fun γ hγ ↦ by
    have hPg_deg : IsPolyOfDeg s (fun k ↦ multiPow (k - x0) γ) := by
      simpa [isPolyOfDeg_def, sub_eq_add_neg] using
        translate_mem_polySubmodule (multiPow_mem_polySubmodule (mem_polyIdxFinset.mp hγ)) (-x0)
    have h1 : ∑ k ∈ Q, multiPow (k - x0) γ * P₁ k = c γ := by
      have h0 := sum_mul_sub_discreteCubePolyProj_eq_zero a side s f hPg_deg
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h0; exact h0.symm
    have h2 : ∑ k ∈ Q, multiPow (k - x0) γ * P₂ k = c γ := by
      simp only [P₂, Finset.mul_sum]; rw [Finset.sum_comm]
      have hterm : ∀ β ∈ polyIdxFinset n s,
          ∑ k ∈ Q, multiPow (k - x0) γ * (c β * ψ β k) = if β = γ then c β else 0 := fun β hβ ↦ by
        simp_rw [mul_left_comm _ (c β), ← Finset.mul_sum]
        change c β * ∑ k ∈ discreteCube (fun l ↦ x0 l - (L : ℤ)) (2 * L + 1),
            multiPow (k - x0) γ * ψ β k = _
        rw [hψ_dual β hβ γ hγ]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (polyIdxFinset n s) γ]; simp [hγ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hstar_mem : (fun k ↦ star (P₁ k - P₂ k)) ∈ polySubmodule n s :=
    star_mem_polySubmodule'
      (Submodule.sub_mem _ (discreteCubePolyProj_mem_polySubmodule a side s f) hP₂_mem)
  obtain ⟨d, hd⟩ :=
    isPolyOfDeg_iff.mp ((isPolyOfDeg_def s _).mpr (translate_mem_polySubmodule hstar_mem x0))
  have hL2_zero : ((∑ k ∈ Q, ‖P₁ k - P₂ k‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hP_exp : ∀ k, star (P₁ k - P₂ k) = ∑ γ ∈ polyIdxFinset n s, d γ * multiPow (k - x0) γ :=
      fun k ↦ by simpa [sub_add_cancel] using congrFun hd (k - x0)
    have h0 : ∑ k ∈ Q, star (P₁ k - P₂ k) * (P₁ k - P₂ k) = 0 := by
      simp_rw [hP_exp, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun γ hγ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, hpair_mono γ hγ,
        mul_zero]
    rw [Complex.ofReal_sum]
    exact (Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]).trans h0
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
    (Complex.ofReal_eq_zero.mp hL2_zero) j hj
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hterm0

end DualPolyBasis

end PaperLib.BozaCarroDiscreteHardy
