module

public import PaperLib.Analysis.Normed.BaseNormSpace.Basic
import PaperLib.Analysis.Normed.BaseNormSpace.Instances

/-!
# Generalized Dobrushin Ergodicity Coefficients

This module defines the generalized Dobrushin ergodicity coefficient `dobrushinCoeff P A` of a
continuous linear operator `A : X →L[ℝ] X` relative to a continuous linear operator `P : X →L[ℝ] X`,
alongside the classical coefficient `classicalDobrushinCoeff f A` with respect to `LinearMap.ker f`.

## Main definitions

- `PaperLib.BaseNormSpace.dobrushinCoeff`: generalized Dobrushin ergodicity coefficient of
  `A : X →L[ℝ] X` relative to `P : X →L[ℝ] X`.
- `PaperLib.BaseNormSpace.classicalDobrushinCoeff`: classical Dobrushin ergodicity coefficient of
  `A : X →L[ℝ] X` relative to a base functional `f : X →L[ℝ] ℝ`.

## Main results

- `PaperLib.BaseNormSpace.dobrushinCoeff_def`,
  `PaperLib.BaseNormSpace.classicalDobrushinCoeff_def`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_le_iff`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_eq_sSup_unitSphere`,
  `PaperLib.BaseNormSpace.norm_apply_le_dobrushinCoeff_mul`: definitional equations, kernel and
  unit-sphere characterizations, and the contraction estimate `‖A x‖ ≤ dobrushinCoeff P A * ‖x‖`
  for `x ∈ ker P`.
- `PaperLib.BaseNormSpace.dobrushinCoeff_nonneg`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_le_one_of_isMarkovOp`,
  `PaperLib.BaseNormSpace.abs_dobrushinCoeff_sub_le`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_le_opNorm`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_comp_le_mul_opNorm`,
  `PaperLib.BaseNormSpace.opNorm_comp_le_dobrushinCoeff_mul`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_comp_le_dobrushinCoeff_mul`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_pow_le`: fundamental nonnegativity, unit contraction,
  triangle inequality, operator-norm, and submultiplicativity bounds.
- `PaperLib.BaseNormSpace.dobrushinCoeff_eq_half_sSup_baseStateSet`,
  `PaperLib.BaseNormSpace.dobrushinCoeff_eq_half_sSup_baseStateSet_of_projection`: pairwise-state
  formulas on strong abstract state spaces when `f.comp P = f` and `LinearMap.ker P ≠ ⊥`.
- `PaperLib.BaseNormSpace.dobrushinCoeff_smulRight_eq_classicalDobrushinCoeff`: agreement with
  `classicalDobrushinCoeff` for rank-one Markov projections `f.smulRight y₀`.

## References

- R. L. Dobrushin, *Central Limit Theorem for Nonstationary Markov Chains. I*, Theory Probab. Appl.
  1 (1956), 65–80, DOI `10.1137/1101006`.
- R. L. Dobrushin, *Central Limit Theorem for Nonstationary Markov Chains. II*, Theory Probab. Appl.
  1 (1956), 329–383, DOI `10.1137/1101029`.
- S. Gaubert and Z. Qu, *Dobrushin's Ergodicity Coefficient for Markov Operators on Cones*,
  Integral Equations Operator Theory 81 (2015), no. 1, 127–150, DOI `10.1007/s00020-014-2193-2`.
- F. Mukhamedov, *The Dobrushin ergodicity coefficient and the ergodicity of noncommutative Markov
  chains*, J. Math. Anal. Appl. 408 (2013), 364–373, DOI `10.1016/j.jmaa.2013.06.022`.
- E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer, 1971,
  DOI `10.1007/978-3-642-65009-3`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, Springer, 1981,
  DOI `10.1007/0-387-32792-4`.
-/

public section

noncomputable section

open Metric Set

namespace PaperLib.BaseNormSpace

section DobrushinDef

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The generalized Dobrushin ergodicity coefficient of `A : X →L[ℝ] X` relative to
`P : X →L[ℝ] X`: `1` when `LinearMap.ker P = ⊥` (in particular when `P = 1`), and
`sSup {‖A x‖ / ‖x‖ | x ∈ LinearMap.ker P, x ≠ 0}` otherwise. -/
def dobrushinCoeff (P A : X →L[ℝ] X) : ℝ :=
  if LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥ then 1
  else sSup {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖}

/-- Equational unfolding of `dobrushinCoeff`. -/
theorem dobrushinCoeff_def (P A : X →L[ℝ] X) :
    dobrushinCoeff P A =
      if LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥ then 1
      else sSup {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖} := by
  rfl

/-- The classical Dobrushin ergodicity coefficient of `A : X →L[ℝ] X` relative to the base
functional `f : X →L[ℝ] ℝ`: `1` when `LinearMap.ker (f : X →ₗ[ℝ] ℝ) = ⊥`, and
`sSup {‖A x‖ / ‖x‖ | x ∈ LinearMap.ker (f : X →ₗ[ℝ] ℝ), x ≠ 0}` otherwise. -/
def classicalDobrushinCoeff (f : X →L[ℝ] ℝ) (A : X →L[ℝ] X) : ℝ :=
  if LinearMap.ker (f : X →ₗ[ℝ] ℝ) = ⊥ then 1
  else sSup {r : ℝ | ∃ x ∈ LinearMap.ker (f : X →ₗ[ℝ] ℝ), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖}

/-- Equational unfolding of `classicalDobrushinCoeff`. -/
theorem classicalDobrushinCoeff_def (f : X →L[ℝ] ℝ) (A : X →L[ℝ] X) :
    classicalDobrushinCoeff f A =
      if LinearMap.ker (f : X →ₗ[ℝ] ℝ) = ⊥ then 1
      else sSup {r : ℝ | ∃ x ∈ LinearMap.ker (f : X →ₗ[ℝ] ℝ), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖} := by
  rfl

/-- For an idempotent operator `P`, trivial kernel is equivalent to `P = 1`. -/
theorem ker_eq_bot_iff_eq_one_of_mul_self {P : X →L[ℝ] X} (hP : P * P = P) :
    LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥ ↔ P = 1 := by
  refine ⟨fun hker ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h1 ↦ ?_⟩
  · have hPP : P (P x) = P x := DFunLike.congr_fun hP x
    have hmem : x - P x ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hPP, sub_self]
    rw [hker, Submodule.mem_bot, sub_eq_zero] at hmem
    exact hmem.symm
  · rw [h1]
    ext x
    simp

/-- For an idempotent operator `P`, nontrivial kernel is equivalent to `P ≠ 1`. -/
theorem ker_ne_bot_iff_ne_one_of_mul_self {P : X →L[ℝ] X} (hP : P * P = P) :
    LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥ ↔ P ≠ 1 :=
  not_congr (ker_eq_bot_iff_eq_one_of_mul_self hP)

/-- When `LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥`, `dobrushinCoeff P A = 1`. -/
@[simp]
theorem dobrushinCoeff_of_ker_eq_bot {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥)
    (A : X →L[ℝ] X) :
    dobrushinCoeff P A = 1 := by
  simp [dobrushinCoeff_def, hker]

/-- The generalized Dobrushin coefficient relative to `1` equals `1`. -/
@[simp]
theorem dobrushinCoeff_one (A : X →L[ℝ] X) :
    dobrushinCoeff (1 : X →L[ℝ] X) A = 1 :=
  dobrushinCoeff_of_ker_eq_bot (by ext x; simp) A

/-- The generalized Dobrushin coefficient relative to `ContinuousLinearMap.id ℝ X` equals `1`. -/
@[simp]
theorem dobrushinCoeff_id (A : X →L[ℝ] X) :
    dobrushinCoeff (ContinuousLinearMap.id ℝ X) A = 1 :=
  dobrushinCoeff_one A

/-- Supremum formula for `dobrushinCoeff P A` when `LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
theorem dobrushinCoeff_of_ker_ne_bot {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) :
    dobrushinCoeff P A =
      sSup {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖} := by
  simp [dobrushinCoeff_def, hker]

/-- Existence of a unit vector in `LinearMap.ker (P : X →ₗ[ℝ] X)` whenever the kernel is
nontrivial. -/
theorem exists_mem_ker_norm_one {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥) :
    ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), ‖x‖ = 1 := by
  have hbot : ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hker
    rw [eq_bot_iff]
    exact fun x hx ↦ (Submodule.mem_bot ℝ).mpr (hall x hx)
  obtain ⟨x, hx, hx0⟩ := hbot
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  refine ⟨‖x‖⁻¹ • x, (LinearMap.ker (P : X →ₗ[ℝ] X)).smul_mem _ hx, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
    inv_mul_cancel₀ hn]

/-- Nonemptiness of the Dobrushin supremum set when `LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
theorem nonempty_dobrushinSet {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) :
    {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖}.Nonempty := by
  obtain ⟨x, hx, hx1⟩ := exists_mem_ker_norm_one hker
  exact ⟨‖A x‖ / ‖x‖, x, hx, norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero), rfl⟩

/-- Upper boundedness of the Dobrushin supremum set by `‖A‖`. -/
theorem bddAbove_dobrushinSet (P A : X →L[ℝ] X) :
    BddAbove {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), x ≠ 0 ∧ r = ‖A x‖ / ‖x‖} :=
  ⟨‖A‖, fun _ ⟨x, _, hx0, hr⟩ ↦ hr ▸ (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr (A.le_opNorm x)⟩

/-- Every `x ∈ LinearMap.ker (P : X →ₗ[ℝ] X)` satisfies `‖A x‖ ≤ dobrushinCoeff P A * ‖x‖`. -/
theorem norm_apply_le_dobrushinCoeff_mul {P A : X →L[ℝ] X} {x : X}
    (hx : P x = 0) :
    ‖A x‖ ≤ dobrushinCoeff P A * ‖x‖ := by
  by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
  · have hx0 : x = 0 := by
      have hmem : x ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := LinearMap.mem_ker.mpr hx
      rwa [hker, Submodule.mem_bot] at hmem
    simp [hx0]
  · rw [dobrushinCoeff_of_ker_ne_bot hker]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmem :
          ‖A x‖ / ‖x‖ ≤
            sSup {r : ℝ | ∃ y ∈ LinearMap.ker (P : X →ₗ[ℝ] X), y ≠ 0 ∧ r = ‖A y‖ / ‖y‖} :=
        le_csSup (bddAbove_dobrushinSet P A) ⟨x, LinearMap.mem_ker.mpr hx, hx0, rfl⟩
      exact (div_le_iff₀ hxpos).mp hmem

/-- Lower bound `‖A x‖ / ‖x‖ ≤ dobrushinCoeff P A` for any nonzero `x` with `P x = 0`. -/
theorem le_dobrushinCoeff_of_mem_ker {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) {x : X} (hx : P x = 0) (hx0 : x ≠ 0) :
    ‖A x‖ / ‖x‖ ≤ dobrushinCoeff P A := by
  rw [dobrushinCoeff_of_ker_ne_bot hker]
  exact le_csSup (bddAbove_dobrushinSet P A) ⟨x, LinearMap.mem_ker.mpr hx, hx0, rfl⟩

/-- Characterization of upper bounds `dobrushinCoeff P A ≤ C` on `LinearMap.ker P` when
`LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
theorem dobrushinCoeff_le_iff {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) {C : ℝ} :
    dobrushinCoeff P A ≤ C ↔ ∀ x : X, P x = 0 → ‖A x‖ ≤ C * ‖x‖ := by
  refine ⟨fun h x hx ↦ (norm_apply_le_dobrushinCoeff_mul hx).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg x)),
    fun h ↦ ?_⟩
  rw [dobrushinCoeff_of_ker_ne_bot hker]
  refine csSup_le (nonempty_dobrushinSet hker A) ?_
  rintro r ⟨x, hx, hx0, rfl⟩
  exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr (h x (LinearMap.mem_ker.mp hx))

/-- Unit-sphere characterization of `dobrushinCoeff P A` when `LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`.
-/
theorem dobrushinCoeff_eq_sSup_unitSphere {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) :
    dobrushinCoeff P A =
      sSup {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), ‖x‖ = 1 ∧ r = ‖A x‖} := by
  let S₁ : Set ℝ := {r : ℝ | ∃ x ∈ LinearMap.ker (P : X →ₗ[ℝ] X), ‖x‖ = 1 ∧ r = ‖A x‖}
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨x, hx, hx1⟩ := exists_mem_ker_norm_one hker
    exact ⟨‖A x‖, x, hx, hx1, rfl⟩
  have hS₁_ub : BddAbove S₁ := ⟨‖A‖, fun _ ⟨x, _, hx1, hr⟩ ↦
    hr ▸ (A.le_opNorm x).trans_eq (by rw [hx1, mul_one])⟩
  refine le_antisymm ((dobrushinCoeff_le_iff hker A).mpr fun x hx ↦ ?_) (csSup_le hS₁_ne ?_)
  · by_cases hx0 : x = 0
    · simp [hx0]
    · have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : X := ‖x‖⁻¹ • x
      have hu1 : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos),
          inv_mul_cancel₀ hnpos.ne']
      have hu_ker : u ∈ LinearMap.ker (P : X →ₗ[ℝ] X) :=
        (LinearMap.ker (P : X →ₗ[ℝ] X)).smul_mem _ (LinearMap.mem_ker.mpr hx)
      have hle : ‖A u‖ ≤ sSup S₁ := le_csSup hS₁_ub ⟨u, hu_ker, hu1, rfl⟩
      dsimp [u] at hle
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos),
        inv_mul_le_iff₀ hnpos, mul_comm] at hle
      exact hle
  · rintro r ⟨x, hx, hx1, rfl⟩
    have hnorm := le_dobrushinCoeff_of_mem_ker hker A (LinearMap.mem_ker.mp hx)
      (norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero))
    rwa [hx1, div_one] at hnorm

/-- Nonnegativity of the generalized Dobrushin coefficient `dobrushinCoeff P A`. -/
theorem dobrushinCoeff_nonneg (P A : X →L[ℝ] X) : 0 ≤ dobrushinCoeff P A := by
  by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
  · simp [hker]
  · obtain ⟨x, hx, hx1⟩ := exists_mem_ker_norm_one hker
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero)
    exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
      (le_dobrushinCoeff_of_mem_ker hker A (LinearMap.mem_ker.mp hx) hx0)

/-- Operator-norm upper bound `dobrushinCoeff P A ≤ ‖A‖` when
`LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
theorem dobrushinCoeff_le_opNorm {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (A : X →L[ℝ] X) :
    dobrushinCoeff P A ≤ ‖A‖ :=
  (dobrushinCoeff_le_iff hker A).mpr fun x _ ↦ A.le_opNorm x

/-- Operator-norm upper bound `dobrushinCoeff P A ≤ ‖A‖` for any idempotent `P` with `P ≠ 1`. -/
theorem dobrushinCoeff_le_opNorm_of_ne_one {P : X →L[ℝ] X} (hP : P * P = P) (hne : P ≠ 1)
    (A : X →L[ℝ] X) :
    dobrushinCoeff P A ≤ ‖A‖ :=
  dobrushinCoeff_le_opNorm ((ker_ne_bot_iff_ne_one_of_mul_self hP).mpr hne) A

/-- Zero operator vanishes under `dobrushinCoeff P` whenever
`LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
@[simp]
theorem dobrushinCoeff_zero {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥) :
    dobrushinCoeff P (0 : X →L[ℝ] X) = 0 :=
  le_antisymm (by simpa using dobrushinCoeff_le_opNorm hker 0) (dobrushinCoeff_nonneg P 0)

/-- Subadditivity of `dobrushinCoeff P`. -/
theorem dobrushinCoeff_add_le (P A B : X →L[ℝ] X) :
    dobrushinCoeff P (A + B) ≤ dobrushinCoeff P A + dobrushinCoeff P B := by
  by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
  · simp [hker]
  · refine (dobrushinCoeff_le_iff hker (A + B)).mpr fun x hx ↦ ?_
    change ‖A x + B x‖ ≤ (dobrushinCoeff P A + dobrushinCoeff P B) * ‖x‖
    calc ‖A x + B x‖ ≤ ‖A x‖ + ‖B x‖ := norm_add_le _ _
      _ ≤ dobrushinCoeff P A * ‖x‖ + dobrushinCoeff P B * ‖x‖ :=
        add_le_add (norm_apply_le_dobrushinCoeff_mul hx) (norm_apply_le_dobrushinCoeff_mul hx)
      _ = (dobrushinCoeff P A + dobrushinCoeff P B) * ‖x‖ := by ring

/-- Reverse triangle bound `dobrushinCoeff P A - dobrushinCoeff P B ≤ dobrushinCoeff P (A - B)`. -/
theorem dobrushinCoeff_sub_le_dobrushinCoeff_add (P A B : X →L[ℝ] X) :
    dobrushinCoeff P A - dobrushinCoeff P B ≤ dobrushinCoeff P (A - B) := by
  have h1 := dobrushinCoeff_add_le P (A - B) B
  rw [sub_add_cancel] at h1
  linarith

/-- Triangle inequality for generalized Dobrushin coefficients:
`|dobrushinCoeff P T - dobrushinCoeff P S| ≤ dobrushinCoeff P (T - S)` for all bounded linear
operators `P`, `T`, and `S`. -/
theorem abs_dobrushinCoeff_sub_le (P T S : X →L[ℝ] X) :
    |dobrushinCoeff P T - dobrushinCoeff P S| ≤ dobrushinCoeff P (T - S) := by
  have hneg : dobrushinCoeff P (S - T) = dobrushinCoeff P (T - S) := by
    by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
    · simp [hker]
    · rw [dobrushinCoeff_of_ker_ne_bot hker, dobrushinCoeff_of_ker_ne_bot hker]
      congr 1
      ext r
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      have hnorm : ‖(S - T) x‖ = ‖(T - S) x‖ := by
        change ‖S x - T x‖ = ‖T x - S x‖
        exact norm_sub_rev (S x) (T x)
      rw [hnorm]
  exact abs_sub_le_iff.mpr
    ⟨dobrushinCoeff_sub_le_dobrushinCoeff_add P T S,
      hneg ▸ dobrushinCoeff_sub_le_dobrushinCoeff_add P S T⟩

/-- Operator-norm Lipschitz bound `|dobrushinCoeff P T - dobrushinCoeff P S| ≤ ‖T - S‖` when
`LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`. -/
theorem abs_dobrushinCoeff_sub_le_opNorm {P : X →L[ℝ] X} (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥)
    (T S : X →L[ℝ] X) :
    |dobrushinCoeff P T - dobrushinCoeff P S| ≤ ‖T - S‖ :=
  (abs_dobrushinCoeff_sub_le P T S).trans (dobrushinCoeff_le_opNorm hker (T - S))

/-- Combined difference bound for idempotents `P ≠ 1`:
`|dobrushinCoeff P T - dobrushinCoeff P S| ≤ dobrushinCoeff P (T - S) ≤ ‖T - S‖`. -/
theorem abs_dobrushinCoeff_sub_le_of_ne_one {P : X →L[ℝ] X} (hP : P * P = P) (hne : P ≠ 1)
    (T S : X →L[ℝ] X) :
    |dobrushinCoeff P T - dobrushinCoeff P S| ≤ dobrushinCoeff P (T - S) ∧
      dobrushinCoeff P (T - S) ≤ ‖T - S‖ :=
  have hker := (ker_ne_bot_iff_ne_one_of_mul_self hP).mpr hne
  ⟨abs_dobrushinCoeff_sub_le P T S, dobrushinCoeff_le_opNorm hker (T - S)⟩

/-- Right-composition bound for commuting operators: if `H * P = P * H` and
`LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`, then `dobrushinCoeff P (T.comp H) ≤ dobrushinCoeff P T * ‖H‖`.
-/
theorem dobrushinCoeff_comp_le_mul_opNorm {P T H : X →L[ℝ] X}
    (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥) (hcomm : H * P = P * H) :
    dobrushinCoeff P (T.comp H) ≤ dobrushinCoeff P T * ‖H‖ := by
  refine (dobrushinCoeff_le_iff hker (T.comp H)).mpr fun x hx ↦ ?_
  have hHx : P (H x) = 0 := by
    have hcomp := DFunLike.congr_fun hcomm x
    change H (P x) = P (H x) at hcomp
    rw [← hcomp, hx, map_zero]
  rw [ContinuousLinearMap.comp_apply]
  calc ‖T (H x)‖ ≤ dobrushinCoeff P T * ‖H x‖ := norm_apply_le_dobrushinCoeff_mul hHx
    _ ≤ dobrushinCoeff P T * (‖H‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (H.le_opNorm x) (dobrushinCoeff_nonneg P T)
    _ = dobrushinCoeff P T * ‖H‖ * ‖x‖ := by ring

/-- Right-composition bound for commuting operators when `P` is idempotent and `P ≠ 1`. -/
theorem dobrushinCoeff_comp_le_mul_opNorm_of_ne_one {P T H : X →L[ℝ] X}
    (hP : P * P = P) (hne : P ≠ 1) (hcomm : H * P = P * H) :
    dobrushinCoeff P (T.comp H) ≤ dobrushinCoeff P T * ‖H‖ :=
  dobrushinCoeff_comp_le_mul_opNorm ((ker_ne_bot_iff_ne_one_of_mul_self hP).mpr hne) hcomm

/-- Kernel-annihilation operator-norm bound: if `P.comp H = 0`, then
`‖T.comp H‖ ≤ dobrushinCoeff P T * ‖H‖` unconditionally (even at `P = 1`). -/
theorem opNorm_comp_le_dobrushinCoeff_mul {P T H : X →L[ℝ] X} (hPH : P.comp H = 0) :
    ‖T.comp H‖ ≤ dobrushinCoeff P T * ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (dobrushinCoeff_nonneg P T) (norm_nonneg H)) fun x ↦ ?_
  have hHx : P (H x) = 0 := DFunLike.congr_fun hPH x
  rw [ContinuousLinearMap.comp_apply]
  calc ‖T (H x)‖ ≤ dobrushinCoeff P T * ‖H x‖ := norm_apply_le_dobrushinCoeff_mul hHx
    _ ≤ dobrushinCoeff P T * (‖H‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (H.le_opNorm x) (dobrushinCoeff_nonneg P T)
    _ = dobrushinCoeff P T * ‖H‖ * ‖x‖ := by ring

/-- Submultiplicativity for commuting operators: if `S * P = P * S`, then
`dobrushinCoeff P (T.comp S) ≤ dobrushinCoeff P T * dobrushinCoeff P S`
unconditionally (even at `P = 1`). -/
theorem dobrushinCoeff_comp_le_dobrushinCoeff_mul {P T S : X →L[ℝ] X} (hcomm : S * P = P * S) :
    dobrushinCoeff P (T.comp S) ≤ dobrushinCoeff P T * dobrushinCoeff P S := by
  by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
  · simp [hker]
  · refine (dobrushinCoeff_le_iff hker (T.comp S)).mpr fun x hx ↦ ?_
    have hSx : P (S x) = 0 := by
      have hcomp := DFunLike.congr_fun hcomm x
      change S (P x) = P (S x) at hcomp
      rw [← hcomp, hx, map_zero]
    rw [ContinuousLinearMap.comp_apply]
    calc ‖T (S x)‖ ≤ dobrushinCoeff P T * ‖S x‖ := norm_apply_le_dobrushinCoeff_mul hSx
      _ ≤ dobrushinCoeff P T * (dobrushinCoeff P S * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_apply_le_dobrushinCoeff_mul hx)
          (dobrushinCoeff_nonneg P T)
      _ = dobrushinCoeff P T * dobrushinCoeff P S * ‖x‖ := by ring

/-- Submultiplicative power bound `dobrushinCoeff P (S ^ n) ≤ (dobrushinCoeff P S) ^ n` when
`S * P = P * S`. -/
theorem dobrushinCoeff_pow_le {P S : X →L[ℝ] X} (hcomm : S * P = P * S) :
    ∀ n : ℕ, dobrushinCoeff P (S ^ n) ≤ (dobrushinCoeff P S) ^ n
  | 0 => by
    by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
    · simp [hker]
    · simpa [pow_zero] using (dobrushinCoeff_le_opNorm hker (1 : X →L[ℝ] X)).trans
        ContinuousLinearMap.norm_id_le
  | n + 1 => by
    rw [pow_succ, ContinuousLinearMap.mul_def, pow_succ]
    exact (dobrushinCoeff_comp_le_dobrushinCoeff_mul hcomm).trans
      (mul_le_mul_of_nonneg_right (dobrushinCoeff_pow_le hcomm n) (dobrushinCoeff_nonneg P S))

end DobrushinDef

section DobrushinRankOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Preorder X]
  {f : X →L[ℝ] ℝ}

/-- Rank-one Markov projection agreement: for any `y₀ ∈ baseStateSet f`,
`dobrushinCoeff (f.smulRight y₀) A = classicalDobrushinCoeff f A`. -/
theorem dobrushinCoeff_smulRight_eq_classicalDobrushinCoeff {y₀ : X}
    (hy₀ : y₀ ∈ baseStateSet f) (A : X →L[ℝ] X) :
    dobrushinCoeff (f.smulRight y₀) A = classicalDobrushinCoeff f A := by
  rw [dobrushinCoeff_def, classicalDobrushinCoeff_def, ker_smulRight_eq_ker hy₀]

end DobrushinRankOne

section DobrushinAss

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X]
  {f : X →L[ℝ] ℝ} [IsAbstractStateSpace f]

/-- Upper bound `dobrushinCoeff P T ≤ 1` for every Markov operator `T` on an abstract state space.
-/
theorem dobrushinCoeff_le_one_of_isMarkovOp (P : X →L[ℝ] X) {T : X →L[ℝ] X}
    (hT : IsMarkovOp f T) :
    dobrushinCoeff P T ≤ 1 := by
  by_cases hker : LinearMap.ker (P : X →ₗ[ℝ] X) = ⊥
  · simp [hker]
  · exact (dobrushinCoeff_le_opNorm hker T).trans hT.opNorm_eq_one.le

end DobrushinAss

section DobrushinStrongAss

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
  {f : X →L[ℝ] ℝ} [IsStrongAbstractStateSpace f]

/-- Pairwise-state Dobrushin formula on a strong abstract state space: if `f.comp P = f`
(e.g. `P` is a Markov operator) and `LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥`, then
`dobrushinCoeff P A = (1 / 2) * sSup {‖A u - A v‖ | u ∈ K, v ∈ K, u - v ∈ ker P}`. -/
theorem dobrushinCoeff_eq_half_sSup_baseStateSet {P : X →L[ℝ] X} (hPf : f.comp P = f)
    (hker : LinearMap.ker (P : X →ₗ[ℝ] X) ≠ ⊥) (A : X →L[ℝ] X) :
    dobrushinCoeff P A =
      (1 / 2 : ℝ) * sSup {r : ℝ | ∃ u ∈ baseStateSet f, ∃ v ∈ baseStateSet f,
        u - v ∈ LinearMap.ker (P : X →ₗ[ℝ] X) ∧ r = ‖A u - A v‖} := by
  let S : Set ℝ := {r : ℝ | ∃ u ∈ baseStateSet f, ∃ v ∈ baseStateSet f,
    u - v ∈ LinearMap.ker (P : X →ₗ[ℝ] X) ∧ r = ‖A u - A v‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu⟩ := nonempty_baseStateSet (f := f)
    exact ⟨0, u, hu, u, hu, by simp, by simp⟩
  have hS_ub : BddAbove S := by
    refine ⟨2 * dobrushinCoeff P A, ?_⟩
    rintro r ⟨u, hu, v, hv, huv, rfl⟩
    rw [← map_sub]
    have hnorm_uv : ‖u - v‖ ≤ 2 := by
      calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
        _ = 1 + 1 := by rw [norm_eq_one_of_mem_baseStateSet hu, norm_eq_one_of_mem_baseStateSet hv]
        _ = 2 := by norm_num
    calc ‖A (u - v)‖ ≤ dobrushinCoeff P A * ‖u - v‖ :=
          norm_apply_le_dobrushinCoeff_mul (LinearMap.mem_ker.mp huv)
      _ ≤ dobrushinCoeff P A * 2 :=
          mul_le_mul_of_nonneg_left hnorm_uv (dobrushinCoeff_nonneg P A)
      _ = 2 * dobrushinCoeff P A := mul_comm _ _
  refine le_antisymm ?_ ?_
  · rw [dobrushinCoeff_eq_sSup_unitSphere hker A]
    refine csSup_le ?_ ?_
    · obtain ⟨x, hx, hx1⟩ := exists_mem_ker_norm_one hker
      exact ⟨‖A x‖, x, hx, hx1, rfl⟩
    · rintro r ⟨x, hx, hx1, rfl⟩
      have hmem : x ∈ baseUnitBall f := by
        rw [baseUnitBall_eq_closedBall, mem_closedBall_zero_iff]
        exact hx1.le
      rw [baseUnitBall_eq_sub_nonneg] at hmem
      obtain ⟨y, z, hy, hz, hsum, rfl⟩ := hmem
      have hP0 : P (y - z) = 0 := LinearMap.mem_ker.mp hx
      have hfx : f (y - z) = 0 := by
        have hcomp := DFunLike.congr_fun hPf (y - z)
        simpa [ContinuousLinearMap.comp_apply, hP0] using hcomp.symm
      rw [map_sub] at hfx
      have hfy : f y = 1 / 2 := by linarith
      have hfz : f z = 1 / 2 := by linarith
      let u : X := (2 : ℝ) • y
      let v : X := (2 : ℝ) • z
      have hu : u ∈ baseStateSet f :=
        ⟨smul_nonneg zero_le_two hy, by simp [u, hfy]⟩
      have hv : v ∈ baseStateSet f :=
        ⟨smul_nonneg zero_le_two hz, by simp [v, hfz]⟩
      have huv : u - v ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := by
        rw [LinearMap.mem_ker] at hx ⊢
        have heq : u - v = (2 : ℝ) • (y - z) := by dsimp [u, v]; rw [smul_sub]
        rw [heq, map_smul, hx, smul_zero]
      have hAu : ‖A u - A v‖ = 2 * ‖A (y - z)‖ := by
        have heq : u - v = (2 : ℝ) • (y - z) := by dsimp [u, v]; rw [smul_sub]
        rw [← map_sub, heq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
      have hle : ‖A u - A v‖ ≤ sSup S := le_csSup hS_ub ⟨u, hu, v, hv, huv, rfl⟩
      linarith
  · have hle2 : sSup S ≤ 2 * dobrushinCoeff P A := csSup_le hS_ne fun r ⟨u, hu, v, hv, huv, hr⟩ ↦ by
      rw [hr, ← map_sub]
      calc ‖A (u - v)‖ ≤ dobrushinCoeff P A * ‖u - v‖ :=
            norm_apply_le_dobrushinCoeff_mul (LinearMap.mem_ker.mp huv)
        _ ≤ dobrushinCoeff P A * (‖u‖ + ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le u v) (dobrushinCoeff_nonneg P A)
        _ = 2 * dobrushinCoeff P A := by
            rw [norm_eq_one_of_mem_baseStateSet hu, norm_eq_one_of_mem_baseStateSet hv]; ring
    linarith

/-- Projection-based form of `dobrushinCoeff_eq_half_sSup_baseStateSet` assuming `IsMarkovOp f P`,
`P * P = P`, and `P ≠ 1`. -/
theorem dobrushinCoeff_eq_half_sSup_baseStateSet_of_projection
    {P : X →L[ℝ] X} (hP : IsMarkovProjection f P) (hne : P ≠ 1) (A : X →L[ℝ] X) :
    dobrushinCoeff P A =
      (1 / 2 : ℝ) * sSup {r : ℝ | ∃ u ∈ baseStateSet f, ∃ v ∈ baseStateSet f,
        u - v ∈ LinearMap.ker (P : X →ₗ[ℝ] X) ∧ r = ‖A u - A v‖} :=
  dobrushinCoeff_eq_half_sSup_baseStateSet hP.isMarkovOp.comp_baseFunctional
    ((ker_ne_bot_iff_ne_one_of_mul_self hP.mul_self).mpr hne) A

end DobrushinStrongAss

/-! ### Explicit `Fin 2` Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Concrete nontriviality and sharpness witness on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`:
for the rank-1 projection `P(x₀, x₁) = ((x₀ + x₁)/2, (x₀ + x₁)/2)` (`P ≠ 1`) and the reflection
`S(x₀, x₁) = (x₁, x₀)`, `S` is a Markov operator with `dobrushinCoeff P S = 1` and
`dobrushinCoeff P ((1 / 2 : ℝ) • S + (1 / 2 : ℝ) • P) = 1 / 2`, while at `P = 1` the zero operator
satisfies `dobrushinCoeff 1 0 = 1 > ‖(0 : _ →L[ℝ] _)‖` (showing `P ≠ 1` is sharp for
`dobrushinCoeff_le_opNorm` and `dobrushinCoeff_eq_half_sSup_baseStateSet`). -/
private theorem dobrushinCoeff_fin_two_witness :
    ∃ (P S : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      IsMarkovProjection (piLpBaseFunctional (Fin 2)) P ∧ P ≠ 1 ∧
      IsMarkovOp (piLpBaseFunctional (Fin 2)) S ∧ S * P = P * S ∧
      dobrushinCoeff P S = 1 ∧
      dobrushinCoeff P ((1 / 2 : ℝ) • S + (1 / 2 : ℝ) • P) = 1 / 2 ∧
      dobrushinCoeff (1 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] _) 0 = 1 := by
  let y₀ : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1 / 2, 1 / 2]
  have hy₀ : y₀ ∈ baseStateSet (piLpBaseFunctional (Fin 2)) :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [y₀], by simp [y₀, Fin.sum_univ_two]; norm_num⟩
  let P := (piLpBaseFunctional (Fin 2)).smulRight y₀
  have hP : IsMarkovProjection (piLpBaseFunctional (Fin 2)) P := isMarkovProjection_smulRight hy₀
  let e0 : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1, 0]
  have hne : P ≠ 1 := by
    intro h1
    have h0 := DFunLike.congr_fun h1 e0
    have hc : P e0 0 = e0 0 := congrArg (fun v : PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦ v 0) h0
    simp [P, y₀, e0, Fin.sum_univ_two] at hc
  let Slin : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →ₗ[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp 1 ![x 1, x 0]
      map_add' := fun x y ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun c x ↦ PiLp.ext fun i ↦ by fin_cases i <;> rfl }
  let S : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
    Slin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      simp [Slin, PiLp.norm_eq_of_L1, Fin.sum_univ_two, add_comm]
  have hS : IsMarkovOp (piLpBaseFunctional (Fin 2)) S := by
    refine (isMarkovOp_iff_comp_eq S).mpr ⟨fun x hx i ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
    · fin_cases i
      · simpa [S, Slin] using hx 1
      · simpa [S, Slin] using hx 0
    · simp [S, Slin, Fin.sum_univ_two, add_comm]
  have hcomm : S * P = P * S := by
    ext x i
    fin_cases i <;> simp [P, S, Slin, y₀, ContinuousLinearMap.mul_def, Fin.sum_univ_two, add_comm]
  have hker := (ker_ne_bot_iff_ne_one_of_mul_self hP.mul_self).mpr hne
  let d : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![1 / 2, -(1 / 2)]
  have hd_ker : P d = 0 := by simp [P, y₀, d, Fin.sum_univ_two]
  have hd_norm : ‖d‖ = 1 := by
    simp [d, PiLp.norm_eq_of_L1, Fin.sum_univ_two, abs_of_pos, abs_of_neg]
    norm_num
  have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd_norm]; exact one_ne_zero)
  have hSd : dobrushinCoeff P S = 1 := by
    refine le_antisymm (dobrushinCoeff_le_one_of_isMarkovOp P hS) ?_
    have hnorm : ‖S d‖ = 1 := by
      simp [S, Slin, d, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
      norm_num
    simpa [hd_norm, hnorm] using le_dobrushinCoeff_of_mem_ker hker S hd_ker hd_ne
  let T := (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • P
  have hTd : dobrushinCoeff P T = 1 / 2 := by
    refine le_antisymm ((dobrushinCoeff_le_iff hker T).mpr fun x hx ↦ ?_) ?_
    · change ‖(1 / 2 : ℝ) • S x + (1 / 2 : ℝ) • P x‖ ≤ (1 / 2 : ℝ) * ‖x‖
      rw [hx, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hS.norm_apply_le x) (by norm_num)
    · have hnorm : ‖T d‖ = 1 / 2 := by
        change ‖(1 / 2 : ℝ) • S d + (1 / 2 : ℝ) • P d‖ = 1 / 2
        rw [hd_ker, smul_zero, add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hSn : ‖S d‖ = 1 := by
          simp [S, Slin, d, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
          norm_num
        rw [hSn, mul_one]
      simpa [hd_norm, hnorm] using le_dobrushinCoeff_of_mem_ker hker T hd_ker hd_ne
  exact ⟨P, S, hP, hne, hS, hcomm, hSd, hTd, dobrushinCoeff_one _⟩

end Witnesses

end PaperLib.BaseNormSpace
