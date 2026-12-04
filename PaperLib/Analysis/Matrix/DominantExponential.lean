/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Projection

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Dominant Real Eigenvalue Matrix-Exponential Expansion

This module establishes the dominant real eigenvalue expansion of the matrix exponential
`NormedSpace.exp (t • G)` for a real square matrix `G : Matrix ι ι ℝ` and a real threshold `g : ℝ`
whose complex characteristic roots all satisfy `z.re ≤ g`, with `z = g` as the sole possible root
on the boundary `z.re = g`.

Using the Fitting decomposition `ker ((G - g • 1) ^ m) ⊕ range ((G - g • 1) ^ m)` at the canonical
order `m = max 1 (Fintype.card ι)`, we define canonical spectral projections `dominantExpProj`
and `dominantExpComplProj`, polynomial coefficient matrices `dominantExpCoeff`, and the
complementary exponential remainder `dominantExpRemainder`. We prove:

1. **Exact polynomial-exponential decomposition**
   (`PaperLib.Matrix.exp_smul_eq_dominantExpExpansion`):
   `NormedSpace.exp (t • G) = Real.exp (g * t) • (∑ r : Fin m, (t ^ (r : ℕ)) • B r) + R t` for all
   `t : ℝ`.
2. **Jordan ladder and projection identities** (`PaperLib.Matrix.dominantExpCoeff_mul_self`,
   `PaperLib.Matrix.self_mul_dominantExpCoeff`,
   `PaperLib.Matrix.dominantExpProj_mul_dominantExpCoeff`,
   `PaperLib.Matrix.dominantExpCoeff_mul_dominantExpProj`): multiplying `B r` on either side by `G`
   yields `g • B r + (r + 1) • B (r + 1)` (with the top term vanishing), and `P_V` acts as the
   identity on every `B r`.
3. **Exponentially faster remainder decay** (`PaperLib.Matrix.exists_dominantExpRemainder_bound`):
   restricting `G` to `range ((G - g • 1) ^ m)` produces a real matrix whose characteristic
   polynomial divides `G.charpoly` and does not vanish at `g`, so shifting by `-(g - η) • 1` yields
   a Hurwitz-stable matrix (`Matrix.IsHurwitzStable`). Applying
   `Matrix.IsHurwitzStable.exists_l2_opNorm_exp_smul_le` gives `C > 0` and `η > 0` such that
   `|(R t) i j| ≤ C * Real.exp ((g - η) * t)` for all `t ≥ 0` and `i, j : ι`.
4. **Bundled dominant-eigenvalue expansion** (`PaperLib.Matrix.exists_dominantExpExpansion`):
   packages the exact expansion, Jordan ladder identities, and exponential remainder decay into a
   single existential statement.

## Main declarations

- `PaperLib.Matrix.dominantExpOrder`, `PaperLib.Matrix.dominantExpOrder_def`,
  `PaperLib.Matrix.dominantExpOrder_pos`, `PaperLib.Matrix.card_le_dominantExpOrder`: canonical
  Fitting order `max 1 (Fintype.card ι)`.
- `PaperLib.Matrix.dominantExpProj`, `PaperLib.Matrix.dominantExpProj_def`,
  `PaperLib.Matrix.dominantExpComplProj`, `PaperLib.Matrix.dominantExpComplProj_def`: canonical
  Fitting projections onto `ker ((G - g • 1) ^ m)` and `range ((G - g • 1) ^ m)`.
- `PaperLib.Matrix.dominantExpCoeff`, `PaperLib.Matrix.dominantExpCoeff_def`,
  `PaperLib.Matrix.dominantExpRemainder`, `PaperLib.Matrix.dominantExpRemainder_def`:
  polynomial-exponential coefficient matrices and remainder.
- `PaperLib.Matrix.dominantExpProj_add_dominantExpComplProj`,
  `PaperLib.Matrix.dominantExpProj_mul_self`, `PaperLib.Matrix.dominantExpComplProj_mul_self`,
  `PaperLib.Matrix.dominantExpProj_mul_dominantExpComplProj`,
  `PaperLib.Matrix.dominantExpComplProj_mul_dominantExpProj`,
  `PaperLib.Matrix.commute_self_dominantExpProj`,
  `PaperLib.Matrix.dominantExpProj_mul_sub_pow_eq_zero`: projection algebra and nilpotency on the
  dominant Fitting component.
- `PaperLib.Matrix.dominantExpProj_mul_dominantExpCoeff`,
  `PaperLib.Matrix.dominantExpCoeff_mul_dominantExpProj`,
  `PaperLib.Matrix.dominantExpCoeff_mul_self`, `PaperLib.Matrix.self_mul_dominantExpCoeff`:
  projection absorption and Jordan ladder relations for `dominantExpCoeff`.
- `PaperLib.Matrix.exp_smul_eq_dominantExpExpansion`: exact expansion of `NormedSpace.exp (t • G)`.
- `PaperLib.Matrix.exists_dominantExpRemainder_bound`,
  `PaperLib.Matrix.exists_dominantExpExpansion`: exponential decay of `dominantExpRemainder` and
  bundled dominant-eigenvalue expansion theorem.

## References

- Uriel G. Rothblum, *Algebraic eigenspaces of nonnegative matrices*, Linear Algebra and its
  Applications **12** (1975), no. 3, 281–292, `https://doi.org/10.1016/0024-3795(75)90050-6`.
- Hans Schneider, *The influence of the marked reduced graph of a nonnegative matrix on the Jordan
  form and on related properties: A survey*, Linear Algebra and its Applications **84** (1986),
  161–189, `https://doi.org/10.1016/0024-3795(86)90313-7`.
- Cleve Moler and Charles F. Van Loan, *Nineteen Dubious Ways to Compute the Exponential of a
  Matrix, Twenty-Five Years Later*, SIAM Review **45** (2003), no. 1, 3–49,
  `https://doi.org/10.1137/s00361445024180`.
- Eugene Seneta, *Non-negative Matrices and Markov Chains*, Springer, 2006,
  `https://doi.org/10.1007/0-387-32792-4`.
-/

public section

noncomputable section

open Polynomial Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Canonical Fitting Decomposition and Projections -/

section FittingHelpers

private lemma isCompl_ker_pow_range_pow_of_card_le {ι : Type*} [Fintype ι]
    (f : Module.End ℝ (ι → ℝ)) {m : ℕ} (hm : Fintype.card ι ≤ m) :
    IsCompl (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
  have hfin : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_pi ℝ
  have hker_step : LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + m)) := by
    have hm1 : Module.finrank ℝ (ι → ℝ) ≤ m := hfin.symm ▸ hm
    have hm2 : Module.finrank ℝ (ι → ℝ) ≤ m + m := hm1.trans (Nat.le_add_right m m)
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le hm1,
      Module.End.ker_pow_eq_ker_pow_finrank_of_le hm2]
  have hdisj : Disjoint (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
    rw [Submodule.disjoint_def]
    intro x hx_ker hx_rng
    obtain ⟨y, rfl⟩ := hx_rng
    have hy2 : y ∈ LinearMap.ker (f ^ (m + m)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
      exact hx_ker
    rw [← hker_step, LinearMap.mem_ker] at hy2
    exact hy2
  have hcodisj : Codisjoint (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
    rw [codisjoint_iff]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsum
    rw [hsum, add_comm]
    exact LinearMap.finrank_range_add_finrank_ker (f ^ m)
  exact ⟨hdisj, hcodisj⟩

private lemma mapsTo_ker_pow_of_commute {ι : Type*} {f T : Module.End ℝ (ι → ℝ)}
    (hcomm : Commute T f) (m : ℕ) :
    ∀ x ∈ LinearMap.ker (f ^ m), T x ∈ LinearMap.ker (f ^ m) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hpow : Commute T (f ^ m) := hcomm.pow_right m
  have heq : (f ^ m) (T x) = T ((f ^ m) x) := by
    have h := LinearMap.congr_fun hpow.symm.eq x
    simpa only [mul_apply_eq_comp] using h
  rw [heq, hx, map_zero]

private lemma mapsTo_range_pow_of_commute {ι : Type*} {f T : Module.End ℝ (ι → ℝ)}
    (hcomm : Commute T f) (m : ℕ) :
    ∀ x ∈ LinearMap.range (f ^ m), T x ∈ LinearMap.range (f ^ m) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨T y, ?_⟩
  have hpow : Commute T (f ^ m) := hcomm.pow_right m
  have h := LinearMap.congr_fun hpow.eq y
  simpa only [mul_apply_eq_comp] using h.symm

private lemma commute_projection_of_mapsTo {ι : Type*} {p q : Submodule ℝ (ι → ℝ)}
    (hpq : IsCompl p q) {T : Module.End ℝ (ι → ℝ)}
    (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    T.comp (p.projection q hpq) = (p.projection q hpq).comp T := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply]
  have hsplit : v = p.projection q hpq v + q.projection p hpq.symm v :=
    (Submodule.projection_add_projection_eq_self hpq v).symm
  have hv1 : T (p.projection q hpq v) ∈ p := hp _ (Submodule.projection_apply_mem hpq v)
  have hv2 : T (q.projection p hpq.symm v) ∈ q :=
    hq _ (Submodule.projection_apply_mem hpq.symm v)
  calc
    T (p.projection q hpq v)
        = p.projection q hpq (T (p.projection q hpq v)) +
            p.projection q hpq (T (q.projection p hpq.symm v)) := by
          rw [Submodule.projection_apply_of_mem_left hpq hv1,
            Submodule.projection_apply_of_mem_right hpq hv2, add_zero]
    _ = p.projection q hpq (T (p.projection q hpq v + q.projection p hpq.symm v)) := by
          rw [map_add, map_add]
    _ = p.projection q hpq (T v) := by rw [← hsplit]

end FittingHelpers

section DominantExpOrder

/-- The canonical Fitting exponent `max 1 (Fintype.card ι)` for an `ι × ι` matrix. It is always
positive and at least `Module.finrank ℝ (ι → ℝ) = Fintype.card ι`. -/
def dominantExpOrder (ι : Type*) [Fintype ι] : ℕ :=
  max 1 (Fintype.card ι)

/-- Definitional unfolding of `PaperLib.Matrix.dominantExpOrder`. -/
theorem dominantExpOrder_def (ι : Type*) [Fintype ι] :
    dominantExpOrder ι = max 1 (Fintype.card ι) := by
  rw [dominantExpOrder]

/-- `PaperLib.Matrix.dominantExpOrder ι` is always strictly positive. -/
@[simp]
theorem dominantExpOrder_pos (ι : Type*) [Fintype ι] : 0 < dominantExpOrder ι :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (Fintype.card ι))

/-- `Fintype.card ι` is bounded above by `PaperLib.Matrix.dominantExpOrder ι`. -/
theorem card_le_dominantExpOrder (ι : Type*) [Fintype ι] :
    Fintype.card ι ≤ dominantExpOrder ι :=
  le_max_right 1 (Fintype.card ι)

end DominantExpOrder

section FittingDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fitting kernel and range of `(Matrix.toLin' (G - g • 1)) ^ dominantExpOrder ι` are
complementary submodules of `ι → ℝ`. -/
theorem isCompl_dominantExpSubspaces (G : Matrix ι ι ℝ) (g : ℝ) :
    IsCompl
      (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
      (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι)) :=
  isCompl_ker_pow_range_pow_of_card_le _ (card_le_dominantExpOrder ι)

/-- The canonical spectral projection matrix onto the Fitting kernel
`ker ((G - g • 1) ^ dominantExpOrder ι)` along `range ((G - g • 1) ^ dominantExpOrder ι)`. -/
def dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix'
    (Submodule.projection
      (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
      (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
      (isCompl_dominantExpSubspaces G g))

/-- Definitional unfolding of `PaperLib.Matrix.dominantExpProj`. -/
theorem dominantExpProj_def (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpProj G g =
      LinearMap.toMatrix'
        (Submodule.projection
          (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
          (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
          (isCompl_dominantExpSubspaces G g)) := by
  rw [dominantExpProj]

/-- The canonical complementary spectral projection matrix onto the Fitting range
`range ((G - g • 1) ^ dominantExpOrder ι)` along `ker ((G - g • 1) ^ dominantExpOrder ι)`. -/
def dominantExpComplProj (G : Matrix ι ι ℝ) (g : ℝ) : Matrix ι ι ℝ :=
  LinearMap.toMatrix'
    (Submodule.projection
      (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
      (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
      (isCompl_dominantExpSubspaces G g).symm)

/-- Definitional unfolding of `PaperLib.Matrix.dominantExpComplProj`. -/
theorem dominantExpComplProj_def (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpComplProj G g =
      LinearMap.toMatrix'
        (Submodule.projection
          (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
          (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
          (isCompl_dominantExpSubspaces G g).symm) := by
  rw [dominantExpComplProj]

/-- The `r`-th coefficient matrix `(r ! : ℝ)⁻¹ • (dominantExpProj G g * (G - g • 1) ^ r)` in the
dominant real eigenvalue expansion of `NormedSpace.exp (t • G)`. -/
def dominantExpCoeff (G : Matrix ι ι ℝ) (g : ℝ) (r : Fin (dominantExpOrder ι)) : Matrix ι ι ℝ :=
  ((Nat.factorial r : ℝ)⁻¹) •
    (dominantExpProj G g * (G - g • (1 : Matrix ι ι ℝ)) ^ (r : ℕ))

/-- Definitional unfolding of `PaperLib.Matrix.dominantExpCoeff`. -/
theorem dominantExpCoeff_def (G : Matrix ι ι ℝ) (g : ℝ) (r : Fin (dominantExpOrder ι)) :
    dominantExpCoeff G g r =
      ((Nat.factorial r : ℝ)⁻¹) •
        (dominantExpProj G g * (G - g • (1 : Matrix ι ι ℝ)) ^ (r : ℕ)) := by
  rw [dominantExpCoeff]

/-- The complementary exponential remainder `NormedSpace.exp (t • G) * dominantExpComplProj G g`
in the dominant real eigenvalue expansion of `NormedSpace.exp (t • G)`. -/
def dominantExpRemainder (G : Matrix ι ι ℝ) (g t : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (t • G) * dominantExpComplProj G g

/-- Definitional unfolding of `PaperLib.Matrix.dominantExpRemainder`. -/
theorem dominantExpRemainder_def (G : Matrix ι ι ℝ) (g t : ℝ) :
    dominantExpRemainder G g t = NormedSpace.exp (t • G) * dominantExpComplProj G g := by
  rw [dominantExpRemainder]

/-- Evaluating `PaperLib.Matrix.dominantExpRemainder` at `t = 0` yields the complementary spectral
projection `PaperLib.Matrix.dominantExpComplProj G g`. -/
@[simp, grind =]
theorem dominantExpRemainder_zero (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpRemainder G g 0 = dominantExpComplProj G g := by
  simp [dominantExpRemainder_def]

/-! ### 2. Projection Algebra and Jordan Ladder Identities -/

private lemma toLin'_dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ) :
    Matrix.toLin' (dominantExpProj G g) =
      Submodule.projection
        (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
        (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
        (isCompl_dominantExpSubspaces G g) :=
  Matrix.toLin'_toMatrix' _

private lemma toLin'_dominantExpComplProj (G : Matrix ι ι ℝ) (g : ℝ) :
    Matrix.toLin' (dominantExpComplProj G g) =
      Submodule.projection
        (LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
        (LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι))
        (isCompl_dominantExpSubspaces G g).symm :=
  Matrix.toLin'_toMatrix' _

/-- The Fitting projections onto the dominant kernel and complementary range sum to `1`. -/
@[simp]
theorem dominantExpProj_add_dominantExpComplProj (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpProj G g + dominantExpComplProj G g = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [map_add, Matrix.toLin'_one, LinearMap.add_apply, LinearMap.id_apply,
    toLin'_dominantExpProj, toLin'_dominantExpComplProj]
  exact Submodule.projection_add_projection_eq_self (isCompl_dominantExpSubspaces G g) v

/-- `PaperLib.Matrix.dominantExpProj` is idempotent. -/
@[simp]
theorem dominantExpProj_mul_self (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpProj G g * dominantExpProj G g = dominantExpProj G g := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, toLin'_dominantExpProj]
  exact Submodule.projection_apply_of_mem_left (isCompl_dominantExpSubspaces G g)
    (Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g) v)

/-- `PaperLib.Matrix.dominantExpComplProj` is idempotent. -/
@[simp]
theorem dominantExpComplProj_mul_self (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpComplProj G g * dominantExpComplProj G g = dominantExpComplProj G g := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, toLin'_dominantExpComplProj]
  exact Submodule.projection_apply_of_mem_left (isCompl_dominantExpSubspaces G g).symm
    (Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g).symm v)

/-- The Fitting projections satisfy `P_V * P_W = 0`. -/
@[simp]
theorem dominantExpProj_mul_dominantExpComplProj (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpProj G g * dominantExpComplProj G g = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [Matrix.toLin'_mul, map_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    toLin'_dominantExpProj, toLin'_dominantExpComplProj]
  exact Submodule.projection_apply_of_mem_right (isCompl_dominantExpSubspaces G g)
    (Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g).symm v)

/-- The Fitting projections satisfy `P_W * P_V = 0`. -/
@[simp]
theorem dominantExpComplProj_mul_dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpComplProj G g * dominantExpProj G g = 0 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [Matrix.toLin'_mul, map_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    toLin'_dominantExpProj, toLin'_dominantExpComplProj]
  exact Submodule.projection_apply_of_mem_right (isCompl_dominantExpSubspaces G g).symm
    (Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g) v)

private lemma commute_toLin'_sub_smul (G : Matrix ι ι ℝ) (g : ℝ) :
    Commute (Matrix.toLin' G) (Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) := by
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
  congr 1
  simp [Matrix.mul_sub, Matrix.sub_mul]

/-- Any matrix `G` commutes with its dominant spectral projection `dominantExpProj G g`. -/
theorem commute_self_dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ) :
    Commute G (dominantExpProj G g) := by
  rw [Commute, SemiconjBy]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, toLin'_dominantExpProj]
  exact commute_projection_of_mapsTo (isCompl_dominantExpSubspaces G g)
    (mapsTo_ker_pow_of_commute (commute_toLin'_sub_smul G g) _)
    (mapsTo_range_pow_of_commute (commute_toLin'_sub_smul G g) _)

/-- Any matrix `G` commutes with its complementary spectral projection
`dominantExpComplProj G g`. -/
theorem commute_self_dominantExpComplProj (G : Matrix ι ι ℝ) (g : ℝ) :
    Commute G (dominantExpComplProj G g) := by
  have hW : dominantExpComplProj G g = 1 - dominantExpProj G g :=
    eq_sub_of_add_eq' (dominantExpProj_add_dominantExpComplProj G g)
  rw [hW]
  exact (Commute.one_right G).sub_right (commute_self_dominantExpProj G g)

/-- The shifted matrix `G - g • 1` commutes with `dominantExpProj G g`. -/
theorem commute_sub_smul_one_dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ) :
    Commute (G - g • (1 : Matrix ι ι ℝ)) (dominantExpProj G g) :=
  (commute_self_dominantExpProj G g).sub_left ((Commute.one_left _).smul_left g)

/-- On the dominant Fitting component, `(G - g • 1) ^ dominantExpOrder ι` vanishes:
`dominantExpProj G g * (G - g • 1) ^ dominantExpOrder ι = 0`. -/
theorem dominantExpProj_mul_sub_pow_eq_zero (G : Matrix ι ι ℝ) (g : ℝ) :
    dominantExpProj G g * (G - g • (1 : Matrix ι ι ℝ)) ^ dominantExpOrder ι = 0 := by
  rw [((commute_sub_smul_one_dominantExpProj G g).pow_left (dominantExpOrder ι)).eq.symm]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v ↦ ?_
  simp only [Matrix.toLin'_mul, Matrix.toLin'_pow, map_zero, LinearMap.comp_apply,
    LinearMap.zero_apply, toLin'_dominantExpProj]
  have hmem := Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g) v
  exact LinearMap.mem_ker.mp hmem

/-- Left multiplication by `dominantExpProj G g` leaves `dominantExpCoeff G g r` unchanged. -/
@[simp]
theorem dominantExpProj_mul_dominantExpCoeff (G : Matrix ι ι ℝ) (g : ℝ)
    (r : Fin (dominantExpOrder ι)) :
    dominantExpProj G g * dominantExpCoeff G g r = dominantExpCoeff G g r := by
  rw [dominantExpCoeff_def, Matrix.mul_smul, ← Matrix.mul_assoc, dominantExpProj_mul_self]

/-- Right multiplication by `dominantExpProj G g` leaves `dominantExpCoeff G g r` unchanged. -/
@[simp]
theorem dominantExpCoeff_mul_dominantExpProj (G : Matrix ι ι ℝ) (g : ℝ)
    (r : Fin (dominantExpOrder ι)) :
    dominantExpCoeff G g r * dominantExpProj G g = dominantExpCoeff G g r := by
  rw [dominantExpCoeff_def, Matrix.smul_mul, Matrix.mul_assoc,
    ((commute_sub_smul_one_dominantExpProj G g).pow_left (r : ℕ)).eq,
    ← Matrix.mul_assoc, dominantExpProj_mul_self]

/-- Right-multiplication Jordan ladder identity for `dominantExpCoeff`:
`B r * G = g • B r + (r + 1) • B (r + 1)` for `r + 1 < dominantExpOrder ι`, and
`B r * G = g • B r` at the top index `r + 1 = dominantExpOrder ι`. -/
theorem dominantExpCoeff_mul_self (G : Matrix ι ι ℝ) (g : ℝ) (r : Fin (dominantExpOrder ι)) :
    dominantExpCoeff G g r * G =
      g • dominantExpCoeff G g r +
        if hr : (r : ℕ) + 1 < dominantExpOrder ι then
          (((r : ℕ) + 1 : ℝ)) • dominantExpCoeff G g ⟨(r : ℕ) + 1, hr⟩
        else 0 := by
  set N : Matrix ι ι ℝ := G - g • (1 : Matrix ι ι ℝ)
  have hG : G = g • (1 : Matrix ι ι ℝ) + N := by simp [N]
  have hstep : dominantExpCoeff G g r * G =
      g • dominantExpCoeff G g r +
        ((Nat.factorial r : ℝ)⁻¹) • (dominantExpProj G g * N ^ ((r : ℕ) + 1)) := by
    calc
      dominantExpCoeff G g r * G
          = dominantExpCoeff G g r * (g • (1 : Matrix ι ι ℝ) + N) := by rw [← hG]
      _ = dominantExpCoeff G g r * (g • (1 : Matrix ι ι ℝ)) +
            dominantExpCoeff G g r * N := Matrix.mul_add _ _ _
      _ = g • dominantExpCoeff G g r +
            ((Nat.factorial r : ℝ)⁻¹) • (dominantExpProj G g * N ^ ((r : ℕ) + 1)) := by
          rw [Matrix.mul_smul, Matrix.mul_one, dominantExpCoeff_def, Matrix.smul_mul,
            Matrix.mul_assoc, pow_succ]
  rw [hstep]
  congr 1
  split_ifs with hr
  · rw [dominantExpCoeff_def, smul_smul]
    congr 1
    have hfac : ((Nat.factorial ((r : ℕ) + 1) : ℝ)) =
        (((r : ℕ) + 1 : ℝ)) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (((r : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
    rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · have htop : (r : ℕ) + 1 = dominantExpOrder ι := by omega
    rw [htop, dominantExpProj_mul_sub_pow_eq_zero, smul_zero]

/-- Left-multiplication Jordan ladder identity for `dominantExpCoeff`:
`G * B r = g • B r + (r + 1) • B (r + 1)` for `r + 1 < dominantExpOrder ι`, and
`G * B r = g • B r` at the top index `r + 1 = dominantExpOrder ι`. -/
theorem self_mul_dominantExpCoeff (G : Matrix ι ι ℝ) (g : ℝ) (r : Fin (dominantExpOrder ι)) :
    G * dominantExpCoeff G g r =
      g • dominantExpCoeff G g r +
        if hr : (r : ℕ) + 1 < dominantExpOrder ι then
          (((r : ℕ) + 1 : ℝ)) • dominantExpCoeff G g ⟨(r : ℕ) + 1, hr⟩
        else 0 := by
  have hcomm : Commute G (dominantExpCoeff G g r) := by
    rw [dominantExpCoeff_def]
    refine Commute.smul_right ?_ _
    refine (commute_self_dominantExpProj G g).mul_right ?_
    exact ((Commute.refl G).sub_right ((Commute.one_right G).smul_right g)).pow_right (r : ℕ)
  rw [hcomm.eq]
  exact dominantExpCoeff_mul_self G g r

/-! ### 3. Exact Matrix-Exponential Expansion on the Fitting Splitting -/

private lemma exp_smul_mul_dominantExpProj (G : Matrix ι ι ℝ) (g t : ℝ) :
    NormedSpace.exp (t • G) * dominantExpProj G g =
      Real.exp (g * t) •
        ∑ r : Fin (dominantExpOrder ι), (t ^ (r : ℕ)) • dominantExpCoeff G g r := by
  set N : Matrix ι ι ℝ := G - g • (1 : Matrix ι ι ℝ)
  set P : Matrix ι ι ℝ := dominantExpProj G g
  have hG : t • G = (g * t) • (1 : Matrix ι ι ℝ) + t • N := by
    simp only [N, smul_sub, smul_smul, mul_comm g t, add_sub_cancel]
  have hcomm_gt : Commute ((g * t) • (1 : Matrix ι ι ℝ)) (t • N) :=
    ((Commute.one_left N).smul_left (g * t)).smul_right t
  have hexp_split : NormedSpace.exp (t • G) = Real.exp (g * t) • NormedSpace.exp (t • N) := by
    rw [hG, Matrix.exp_add_of_commute _ _ hcomm_gt, Matrix.exp_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hterm : NormedSpace.exp (t • N) * P =
      ∑ r : Fin (dominantExpOrder ι), (t ^ (r : ℕ)) • dominantExpCoeff G g r := by
    have htsum : NormedSpace.exp (t • N) = ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) (t • N)
    open scoped Matrix.Norms.L2Operator in
    have hsum : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k) := by
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • N)
    let Rmul : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
      { toFun := fun X ↦ X * P
        map_add' := fun X Y ↦ Matrix.add_mul X Y P
        map_smul' := fun c X ↦ Matrix.smul_mul c X P
        cont := continuous_id.mul continuous_const }
    have hmul_tsum : NormedSpace.exp (t • N) * P =
        ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k) * P := by
      open scoped Matrix.Norms.L2Operator in
      have hmap := hsum.hasSum.map Rmul.toAddMonoidHom Rmul.continuous
      simpa [htsum, Rmul, Function.comp_def] using hmap.tsum_eq.symm
    have hvanish : ∀ k : ℕ, k ∉ Finset.range (dominantExpOrder ι) →
        (((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k) * P = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Matrix.smul_mul, smul_pow, Matrix.smul_mul,
        ((commute_sub_smul_one_dominantExpProj G g).pow_left k).eq]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add (G - g • (1 : Matrix ι ι ℝ)) (dominantExpOrder ι) d, ← Matrix.mul_assoc,
        dominantExpProj_mul_sub_pow_eq_zero, Matrix.zero_mul, smul_zero, smul_zero]
    rw [hmul_tsum, tsum_eq_sum hvanish]
    symm
    have hsum_fin :
        (∑ r : Fin (dominantExpOrder ι), (t ^ (r : ℕ)) • dominantExpCoeff G g r) =
          ∑ k ∈ Finset.range (dominantExpOrder ι),
            (t ^ k) • (((Nat.factorial k : ℝ)⁻¹) • (P * N ^ k)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [dominantExpCoeff_def]
    rw [hsum_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, smul_pow, Matrix.smul_mul,
      ((commute_sub_smul_one_dominantExpProj G g).pow_left k).eq, smul_smul, smul_smul,
      mul_comm]
  rw [hexp_split, Matrix.smul_mul, hterm]

/-- **Exact polynomial-exponential decomposition on the Fitting splitting**: for every real square
matrix `G`, real scalar `g`, and time `t : ℝ`,
`NormedSpace.exp (t • G) = Real.exp (g * t) • (∑ r : Fin m, t ^ r • B r) + R t`. -/
theorem exp_smul_eq_dominantExpExpansion (G : Matrix ι ι ℝ) (g t : ℝ) :
    NormedSpace.exp (t • G) =
      Real.exp (g * t) •
        (∑ r : Fin (dominantExpOrder ι), (t ^ (r : ℕ)) • dominantExpCoeff G g r) +
        dominantExpRemainder G g t := by
  calc
    NormedSpace.exp (t • G)
        = NormedSpace.exp (t • G) * (dominantExpProj G g + dominantExpComplProj G g) := by
          rw [dominantExpProj_add_dominantExpComplProj, Matrix.mul_one]
    _ = NormedSpace.exp (t • G) * dominantExpProj G g +
          NormedSpace.exp (t • G) * dominantExpComplProj G g := Matrix.mul_add _ _ _
    _ = Real.exp (g * t) •
          (∑ r : Fin (dominantExpOrder ι), (t ^ (r : ℕ)) • dominantExpCoeff G g r) +
          dominantExpRemainder G g t := by
          rw [exp_smul_mul_dominantExpProj, dominantExpRemainder_def]

/-! ### 4. Spectral Gap and Exponential Decay of the Complementary Remainder -/

private lemma mapsTo_dominantExpRange (G : Matrix ι ι ℝ) (g : ℝ) :
    ∀ x ∈ LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι),
      Matrix.toLin' G x ∈
        LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι) :=
  mapsTo_range_pow_of_commute (commute_toLin'_sub_smul G g) (dominantExpOrder ι)

private lemma charpoly_restrict_dominantExpRange_dvd (G : Matrix ι ι ℝ) (g : ℝ) :
    ((Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g)).charpoly ∣ G.charpoly := by
  set W := LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι)
  have hfac := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (Matrix.toLin' G)
    (mapsTo_dominantExpRange G g)
  rw [Matrix.charpoly_toLin'] at hfac
  exact ⟨(W.mapQ W (Matrix.toLin' G) (mapsTo_dominantExpRange G g)).charpoly, hfac⟩

private lemma not_isRoot_charpoly_restrict_dominantExpRange (G : Matrix ι ι ℝ) (g : ℝ) :
    ¬ ((Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g)).charpoly.IsRoot g := by
  set f := Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))
  set W := LinearMap.range (f ^ dominantExpOrder ι)
  have hW_inv : ∀ x ∈ W, f x ∈ W :=
    mapsTo_range_pow_of_commute (Commute.refl f) (dominantExpOrder ι)
  have hrestrict_sub :
      (Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g) - g • (1 : Module.End ℝ W) =
        f.restrict hW_inv := by
    refine LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_
    simp [f]
  have hker_bot : LinearMap.ker (f.restrict hW_inv) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ hfx
    apply Subtype.ext
    have hfx' : f x = 0 := congrArg Subtype.val hfx
    have hx_ker : x ∈ LinearMap.ker (f ^ dominantExpOrder ι) := by
      rw [LinearMap.mem_ker]
      have hm : 0 < dominantExpOrder ι := dominantExpOrder_pos ι
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [hk, pow_succ, mul_apply_eq_comp, hfx', map_zero]
    have hdisj := (isCompl_dominantExpSubspaces G g).disjoint
    exact Submodule.disjoint_def.mp hdisj x hx_ker hx
  have hconst_ne :
      Polynomial.constantCoeff (f.restrict hW_inv).charpoly ≠ 0 := by
    have htfae := LinearMap.not_hasEigenvalue_zero_tfae (f.restrict hW_inv)
    have himp : (LinearMap.ker (f.restrict hW_inv) = ⊥) →
        Polynomial.constantCoeff (f.restrict hW_inv).charpoly ≠ 0 := by
      have hiff := htfae (Polynomial.constantCoeff (f.restrict hW_inv).charpoly ≠ 0)
        (by simp) (LinearMap.ker (f.restrict hW_inv) = ⊥) (by simp)
      exact hiff.mpr
    exact himp hker_bot
  intro hroot
  apply hconst_ne
  rw [Polynomial.constantCoeff_apply, ← hrestrict_sub, LinearMap.charpoly_sub_smul,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add]
  exact hroot

private lemma exists_spectral_gap_of_dominant (G : Matrix ι ι ℝ) (g : ℝ)
    (hdom : ∀ z : ℂ, (G.map Complex.ofReal).charpoly.IsRoot z →
      z.re ≤ g ∧ (z.re = g → z = g)) :
    ∃ η : ℝ, 0 < η ∧
      ∀ z : ℂ,
        aeval z ((Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g)).charpoly = 0 →
          z.re < g - η := by
  set p : ℝ[X] := ((Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g)).charpoly
  set pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_ne : pC ≠ 0 := by
    have hmon : p.Monic := LinearMap.charpoly_monic _
    exact (hmon.map (algebraMap ℝ ℂ)).ne_zero
  have hdvd : p ∣ G.charpoly := charpoly_restrict_dominantExpRange_dvd G g
  have hroot_lt : ∀ z : ℂ, pC.IsRoot z → z.re < g := by
    intro z hz
    have hz_aeval : aeval z p = 0 := by
      simpa [pC, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hz
    have hz_G : (G.map Complex.ofReal).charpoly.IsRoot z := by
      have hmap : G.map Complex.ofReal = G.map (algebraMap ℝ ℂ) := rfl
      rw [hmap, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz_aeval
    have hle := (hdom z hz_G).1
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hzg : z = g := (hdom z hz_G).2 heq
    rw [hzg] at hz
    have hreal : p.IsRoot g := by
      have hsub : pC.IsRoot (algebraMap ℝ ℂ g) := hz
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_def] at hsub
      have hmap : p.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ g) = algebraMap ℝ ℂ (p.eval g) := by
        simpa using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) g).symm
      rw [hmap] at hsub
      exact Complex.ofReal_eq_zero.mp hsub
    exact not_isRoot_charpoly_restrict_dominantExpRange G g hreal
  set S : Finset ℂ := pC.roots.toFinset
  by_cases hS : S.Nonempty
  · set M : ℝ := S.sup' hS (fun z : ℂ ↦ z.re)
    have hM_lt : M < g := by
      rw [Finset.sup'_lt_iff]
      intro z hz
      exact hroot_lt z (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
    refine ⟨(g - M) / 2, by linarith, fun z hz ↦ ?_⟩
    have hz_root : pC.IsRoot z := by
      simpa [pC, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hz
    have hz_mem : z ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpC_ne).mpr hz_root)
    have hz_le : z.re ≤ M := Finset.le_sup' (f := fun w : ℂ ↦ w.re) hz_mem
    linarith
  · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    have hz_root : pC.IsRoot z := by
      simpa [pC, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hz
    have hz_mem : z ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpC_ne).mpr hz_root)
    exact (hS ⟨z, hz_mem⟩).elim

/-- **Exponential decay of the complementary remainder**: if every complex characteristic root `z`
of `G` satisfies `z.re ≤ g` with `z = g` as the sole possible root of real part `g`, then there
exist constants `C > 0` and `η > 0` such that
`|(dominantExpRemainder G g t) i j| ≤ C * Real.exp ((g - η) * t)` for all `t ≥ 0` and `i, j : ι`.
-/
theorem exists_dominantExpRemainder_bound (G : Matrix ι ι ℝ) (g : ℝ)
    (hdom : ∀ z : ℂ, (G.map Complex.ofReal).charpoly.IsRoot z →
      z.re ≤ g ∧ (z.re = g → z = g)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i j : ι,
        |(dominantExpRemainder G g t) i j| ≤ C * Real.exp ((g - η) * t) := by
  classical
  set V := LinearMap.ker ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι)
  set W := LinearMap.range ((Matrix.toLin' (G - g • (1 : Matrix ι ι ℝ))) ^ dominantExpOrder ι)
  set G_W : Module.End ℝ W := (Matrix.toLin' G).restrict (mapsTo_dominantExpRange G g)
  obtain ⟨η, hη_pos, hη_gap⟩ := exists_spectral_gap_of_dominant G g hdom
  let bW := Module.Free.chooseBasis ℝ W
  let κ := Module.Free.ChooseBasisIndex ℝ W
  let H : Matrix κ κ ℝ := LinearMap.toMatrix bW bW G_W
  let H_shift : Matrix κ κ ℝ := H - (g - η) • (1 : Matrix κ κ ℝ)
  have hH_char : H.charpoly = G_W.charpoly := LinearMap.charpoly_toMatrix G_W bW
  have hH_hurwitz : H_shift.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hshift_poly : H_shift.charpoly = H.charpoly.comp (X + C (g - η)) := by
      have hsc : (g - η) • (1 : Matrix κ κ ℝ) = Matrix.scalar κ (g - η) := by
        ext a b
        by_cases hab : a = b <;> simp [Matrix.scalar_apply, hab]
      rw [show H_shift = H - Matrix.scalar κ (g - η) by rw [← hsc], Matrix.charpoly_sub_scalar]
    have hroot_shift : aeval (z + (g - η : ℝ)) G_W.charpoly = 0 := by
      rw [← hH_char]
      have hcomp : aeval z (H.charpoly.comp (X + C (g - η))) =
          aeval (z + (g - η : ℝ)) H.charpoly := by
        simp [Polynomial.aeval_comp]
      rw [hshift_poly] at hz
      rwa [hcomp] at hz
    have hlt := hη_gap (z + (g - η : ℝ)) hroot_shift
    have hre : (z + (g - η : ℝ)).re = z.re + (g - η) := by simp
    linarith
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨K, α, hK_pos, hα_pos, hdecay⟩ := hH_hurwitz.exists_l2_opNorm_exp_smul_le
  -- Construct rectangular embedding `E : Matrix ι κ ℝ` (basis vectors of `W` as columns)
  -- and projection-coordinate matrix `Q : Matrix κ ι ℝ` (`bW.repr` of `P_W`).
  let E : Matrix ι κ ℝ := Matrix.of fun i a ↦ (bW a : ι → ℝ) i
  let Q : Matrix κ ι ℝ := Matrix.of fun a j ↦
    bW.repr ⟨W.projection V (isCompl_dominantExpSubspaces G g).symm (Pi.single j 1),
      Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g).symm _⟩ a
  have hEQ : E * Q = dominantExpComplProj G g := by
    ext i j
    simp only [Matrix.mul_apply, E, Q, Matrix.of_apply, dominantExpComplProj_def,
      LinearMap.toMatrix'_apply]
    have hsum := bW.sum_repr ⟨W.projection V (isCompl_dominantExpSubspaces G g).symm
      (Pi.single j 1), Submodule.projection_apply_mem (isCompl_dominantExpSubspaces G g).symm _⟩
    have hval := congrFun (congrArg Subtype.val hsum) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hGE : G * E = E * H := by
    ext i a
    have hlin : Matrix.toLin' G (bW a : ι → ℝ) = (G_W (bW a) : ι → ℝ) := rfl
    have hrepr := bW.sum_repr (G_W (bW a))
    have hval := congrFun (congrArg Subtype.val hrepr) i
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    calc
      (G * E) i a = (G *ᵥ (bW a : ι → ℝ)) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, E]
      _ = (G_W (bW a) : ι → ℝ) i := by rw [← Matrix.toLin'_apply, hlin]
      _ = ∑ k : κ, (bW.repr (G_W (bW a)) k) * (bW k : ι → ℝ) i := hval.symm
      _ = (E * H) i a := by
        simp only [Matrix.mul_apply, E, H, Matrix.of_apply, LinearMap.toMatrix_apply]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hGpowE : ∀ k : ℕ, G ^ k * E = E * H ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hGE, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have hexpE : ∀ t : ℝ, NormedSpace.exp (t • G) * E = E * NormedSpace.exp (t • H) := by
    intro t
    have htsumG : NormedSpace.exp (t • G) =
        ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (t • G) ^ k :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) (t • G)
    have htsumH : NormedSpace.exp (t • H) =
        ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (t • H) ^ k :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) (t • H)
    open scoped Matrix.Norms.L2Operator in
    have hsumG : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (t • G) ^ k) := by
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • G)
    open scoped Matrix.Norms.L2Operator in
    have hsumH : Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (t • H) ^ k) := by
      let : NormedAlgebra ℚ (Matrix κ κ ℝ) := .restrictScalars ℚ ℝ _
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.expSeries_summable (𝕂 := ℝ) (t • H)
    let L1 : Matrix ι ι ℝ →L[ℝ] Matrix ι κ ℝ :=
      { toFun := fun X ↦ X * E
        map_add' := fun X Y ↦ Matrix.add_mul X Y E
        map_smul' := fun c X ↦ Matrix.smul_mul c X E
        cont := by fun_prop }
    let L2 : Matrix κ κ ℝ →L[ℝ] Matrix ι κ ℝ :=
      { toFun := fun Y ↦ E * Y
        map_add' := fun X Y ↦ Matrix.mul_add E X Y
        map_smul' := fun c Y ↦ Matrix.mul_smul E c Y
        cont := by fun_prop }
    have h1 : NormedSpace.exp (t • G) * E =
        ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (t • G) ^ k) * E := by
      open scoped Matrix.Norms.L2Operator in
      have hmap := hsumG.hasSum.map L1.toAddMonoidHom L1.continuous
      simpa [htsumG, L1, Function.comp_def] using hmap.tsum_eq.symm
    have h2 : E * NormedSpace.exp (t • H) =
        ∑' k : ℕ, E * (((Nat.factorial k : ℝ)⁻¹) • (t • H) ^ k) := by
      open scoped Matrix.Norms.L2Operator in
      have hmap := hsumH.hasSum.map L2.toAddMonoidHom L2.continuous
      simpa [htsumH, L2, Function.comp_def] using hmap.tsum_eq.symm
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_pow, smul_pow, Matrix.smul_mul, Matrix.mul_smul,
      hGpowE k]
  have hrem_fac : ∀ t : ℝ,
      dominantExpRemainder G g t =
        Real.exp ((g - η) * t) • (E * NormedSpace.exp (t • H_shift) * Q) := by
    intro t
    have hH_split : t • H = ((g - η) * t) • (1 : Matrix κ κ ℝ) + t • H_shift := by
      simp only [H_shift, smul_sub, smul_smul, mul_comm (g - η) t, add_sub_cancel]
    have hcomm_H : Commute (((g - η) * t) • (1 : Matrix κ κ ℝ)) (t • H_shift) :=
      ((Commute.one_left H_shift).smul_left ((g - η) * t)).smul_right t
    have hexpH : NormedSpace.exp (t • H) =
        Real.exp ((g - η) * t) • NormedSpace.exp (t • H_shift) := by
      rw [hH_split, Matrix.exp_add_of_commute _ _ hcomm_H, Matrix.exp_smul_one, Matrix.smul_mul,
        Matrix.one_mul]
    rw [dominantExpRemainder_def, ← hEQ, ← Matrix.mul_assoc, hexpE t, hexpH, Matrix.mul_smul,
      Matrix.smul_mul]
  let C_E : ℝ := ∑ i : ι, ∑ a : κ, |E i a|
  let C_Q : ℝ := ∑ b : κ, ∑ j : ι, |Q b j|
  let C : ℝ := C_E * C_Q * K + 1
  have hCE_nn : 0 ≤ C_E :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCQ_nn : 0 ≤ C_Q :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hCE_nn hCQ_nn) (by positivity)) zero_lt_one
  refine ⟨C, η, hC_pos, hη_pos, fun t ht i j ↦ ?_⟩
  rw [hrem_fac t, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hM_bound : ∀ a b : κ, |NormedSpace.exp (t • H_shift) a b| ≤ K := by
    intro a b
    open scoped Matrix.Norms.L2Operator in
    have hle1 : |NormedSpace.exp (t • H_shift) a b| ≤ ‖NormedSpace.exp (t • H_shift)‖ := by
      simpa [Real.norm_eq_abs] using
        Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • H_shift)) a b
    have hle2 : ‖NormedSpace.exp (t • H_shift)‖ ≤ K * Real.exp (-α * t) := hdecay t ht
    have hexp_le : Real.exp (-α * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    exact hle1.trans (hle2.trans (by nlinarith))
  have hprod_bound : |(E * NormedSpace.exp (t • H_shift) * Q) i j| ≤ C_E * C_Q * K := by
    have hexpand : (E * NormedSpace.exp (t • H_shift) * Q) i j =
        ∑ b : κ, (∑ a : κ, E i a * NormedSpace.exp (t • H_shift) a b) * Q b j := by
      simp [Matrix.mul_apply]
    rw [hexpand]
    calc
      |∑ b : κ, (∑ a : κ, E i a * NormedSpace.exp (t • H_shift) a b) * Q b j|
          ≤ ∑ b : κ, |(∑ a : κ, E i a * NormedSpace.exp (t • H_shift) a b) * Q b j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : κ, |∑ a : κ, E i a * NormedSpace.exp (t • H_shift) a b| * |Q b j| := by
            refine Finset.sum_congr rfl fun b _ ↦ abs_mul _ _
      _ ≤ ∑ b : κ, (∑ a : κ, |E i a| * K) * |Q b j| := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM_bound a b) (abs_nonneg _)
      _ = (∑ a : κ, |E i a|) * K * (∑ b : κ, |Q b j|) := by
            rw [← Finset.sum_mul (f := fun a : κ ↦ |E i a|),
              ← Finset.mul_sum (f := fun b : κ ↦ |Q b j|)]
      _ ≤ C_E * K * C_Q := by
            have hE_i : ∑ a : κ, |E i a| ≤ C_E :=
              Finset.single_le_sum (f := fun i' : ι ↦ ∑ a : κ, |E i' a|)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
            have hQ_j : ∑ b : κ, |Q b j| ≤ C_Q := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              exact Finset.single_le_sum (f := fun j' : ι ↦ |Q b j'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
            have h1 : (∑ a : κ, |E i a|) * K ≤ C_E * K :=
              mul_le_mul_of_nonneg_right hE_i hK_pos.le
            exact mul_le_mul h1 hQ_j (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      _ = C_E * C_Q * K := by ring
  have hC_le : |(E * NormedSpace.exp (t • H_shift) * Q) i j| ≤ C := by
    linarith
  calc
    Real.exp ((g - η) * t) * |(E * NormedSpace.exp (t • H_shift) * Q) i j|
        ≤ Real.exp ((g - η) * t) * C :=
          mul_le_mul_of_nonneg_left hC_le (Real.exp_pos _).le
    _ = C * Real.exp ((g - η) * t) := mul_comm _ _

/-- **Bundled dominant real eigenvalue matrix-exponential expansion**: for any real square matrix
`G : Matrix ι ι ℝ` and `g : ℝ` whose complex characteristic roots all lie in `{z | z.re ≤ g}` with
`z = g` as the sole possible root of real part `g`, there exist `m ≥ 1`, coefficient matrices
`B : Fin m → Matrix ι ι ℝ`, a remainder family `R : ℝ → Matrix ι ι ℝ`, and constants `C, η > 0`
satisfying the exact expansion, Jordan ladder relations, and exponential remainder decay. -/
theorem exists_dominantExpExpansion (G : Matrix ι ι ℝ) (g : ℝ)
    (hdom : ∀ z : ℂ, (G.map Complex.ofReal).charpoly.IsRoot z →
      z.re ≤ g ∧ (z.re = g → z = g)) :
    ∃ (m : ℕ) (_ : 0 < m) (B : Fin m → Matrix ι ι ℝ) (R : ℝ → Matrix ι ι ℝ) (C η : ℝ),
      0 < C ∧ 0 < η ∧
        (∀ t : ℝ, NormedSpace.exp (t • G) =
          Real.exp (g * t) • (∑ r : Fin m, (t ^ (r : ℕ)) • B r) + R t) ∧
        (∀ r : Fin m, B r * G =
          g • B r + if hr : (r : ℕ) + 1 < m then (((r : ℕ) + 1 : ℝ)) • B ⟨(r : ℕ) + 1, hr⟩
            else 0) ∧
        (∀ r : Fin m, G * B r =
          g • B r + if hr : (r : ℕ) + 1 < m then (((r : ℕ) + 1 : ℝ)) • B ⟨(r : ℕ) + 1, hr⟩
            else 0) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i j : ι, |(R t) i j| ≤ C * Real.exp ((g - η) * t)) := by
  obtain ⟨C, η, hC, hη, hbound⟩ := exists_dominantExpRemainder_bound G g hdom
  exact ⟨dominantExpOrder ι, dominantExpOrder_pos ι, dominantExpCoeff G g,
    dominantExpRemainder G g, C, η, hC, hη,
    exp_smul_eq_dominantExpExpansion G g,
    dominantExpCoeff_mul_self G g,
    self_mul_dominantExpCoeff G g,
    hbound⟩

end FittingDecomposition

end PaperLib.Matrix
