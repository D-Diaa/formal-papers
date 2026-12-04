/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Finite.Range

/-!
# Commensurable-Period Multiplier Finiteness, Zero Lattices, and Seminorm-Constant Maximization

This module formalizes the commensurable-period finiteness, character-lattice, and uniform
polynomial-estimate lemmas of Section 4.6.1 (equations (4.6.1.25)–(4.6.1.27)):

1. **Modulated LCA groups and vertical character lattices**:
   a modulated group `(G, |·|_G)` (a locally compact Hausdorff abelian group with a continuous
   homomorphism `norm : G →* ℝ` taking positive values, such as `ℝ>0` or the idele group
   $\mathbb{A}_K^\times$) and the orthogonal character sets
   $(\gamma^\mathbb{Z})_\chi^\perp = \{\chi |\cdot|_G^{i t} : \chi(\gamma) |\gamma|_G^{i t} = 1\}$
   parametrized by $t_{0,k}(\chi) \in [0, 2\pi / \log |\gamma_k|_G)$ and the integer index
   $m \in \mathbb{Z}$.
2. **Commensurable-period finiteness (equations (4.6.1.25)–(4.6.1.26))**:
   when $\log b_1, \log b_2 \in \mathbb{Q} \cdot \log b$ with $b > 1$ (so
   $\log b_1 / \log b_2 = p / q \in \mathbb{Q}$ with $q > 0$), the phase set
   $\{b_1^{2\pi i m / \log b_2} : m \in \mathbb{Z}\}$ is finite of cardinality dividing $q$, and
   consequently the set of reciprocal multipliers
   $\{(1 - c \, b_1^{2\pi i m / \log b_2 - i t_0})^{-1} : m \in A\}$ over the non-vanishing
   index set $A = \{m \in \mathbb{Z} : 1 - c \, b_1^{2\pi i m / \log b_2 - i t_0} \ne 0\}$ is
   finite and uniformly bounded away from $0$ and $\infty$.
3. **Uniform polynomial seminorm estimate (equation (4.6.1.27)) and lattice-index change**:
   incorporating finitely many nonzero renormalization constants $c_{\xi, h}$ into a polynomial
   seminorm bound $q(\psi_{\xi, m}) \le C_q \cdot p(|n_{\xi, k}|)$ via maximization over a finite
   multiplier set, and showing that changing the commensurable period index $k \in \{1, 2\}$
   changes $n_{\xi, k}$ by a bounded affine rational relation.

## Main declarations

- `PeriodicSchauder.commensurablePhase`, `PeriodicSchauder.commensurablePhase_periodic`,
  `PeriodicSchauder.finite_range_commensurablePhase`
- `PeriodicSchauder.commensurableDenom`, `PeriodicSchauder.commensurableNonzeroSet`,
  `PeriodicSchauder.commensurableInvMultiplier`,
  `PeriodicSchauder.finite_image_commensurableInvMultiplier`,
  `PeriodicSchauder.exists_norm_bounds_commensurableInvMultiplier`
- `PeriodicSchauder.baseAngle`, `PeriodicSchauder.baseAngle_mem_Ico`,
  `PeriodicSchauder.baseAngle_spec`, `PeriodicSchauder.baseAngle_unique`,
  `PeriodicSchauder.verticalFreq`, `PeriodicSchauder.verticalChar_eq_one_iff`,
  `PeriodicSchauder.mem_commensurableNonzeroSet_iff_verticalChar`
- `PeriodicSchauder.exists_uniform_seminorm_bound_of_finite_multipliers`,
  `PeriodicSchauder.commensurable_index_affine_relation`,
  `PeriodicSchauder.commensurable_poly_bound_change_index`

## Source correspondence

- Section 4.6.1, equations (4.6.1.25)–(4.6.1.27): commensurable-period phase finiteness,
  reciprocal multiplier finiteness, character-lattice parameterization $t_{0, k}(\chi)$, and
  uniform polynomial seminorm bounds under change of generator.
-/

@[expose] public section

open Filter Function Set
open scoped Real

namespace PeriodicSchauder

/-! ### Commensurable-period phase finiteness (equations (4.6.1.25)–(4.6.1.26)) -/

section CommensurablePhases

/-- The phase `b₁ ^ (2π i m / log b₂)` appearing in equation (4.6.1.25), defined via
`Complex.exp` as `exp (2π i m * (log b₁ / log b₂))`. -/
noncomputable def commensurablePhase (b₁ b₂ : ℝ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((Real.log b₁ / Real.log b₂ : ℝ) : ℂ))

/-- Definitional formula for `commensurablePhase`. -/
theorem commensurablePhase_def (b₁ b₂ : ℝ) (m : ℤ) :
    commensurablePhase b₁ b₂ m =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((Real.log b₁ / Real.log b₂ : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
theorem commensurablePhase_zero (b₁ b₂ : ℝ) : commensurablePhase b₁ b₂ 0 = 1 := by
  simp [commensurablePhase]

/-- For `b₁ > 0`, `commensurablePhase b₁ b₂ m` agrees with the complex power
`(b₁ : ℂ) ^ (2π i m / log b₂)`. -/
theorem commensurablePhase_eq_cpow {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (m : ℤ) :
    commensurablePhase b₁ b₂ m =
      (b₁ : ℂ) ^ (2 * Real.pi * Complex.I * (m : ℂ) / (Real.log b₂ : ℂ)) := by
  have hb₁_ne : (b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₁.ne'
  rw [Complex.cpow_def_of_ne_zero hb₁_ne, ← Complex.ofReal_log hb₁.le, commensurablePhase]
  congr 1
  by_cases hlog : Real.log b₂ = 0
  · simp [hlog]
  · have hlog_c : (Real.log b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
    rw [Complex.ofReal_div]
    field_simp [hlog_c]

/-- Every commensurable phase has unit modulus. -/
@[simp]
theorem norm_commensurablePhase (b₁ b₂ : ℝ) (m : ℤ) :
    ‖commensurablePhase b₁ b₂ m‖ = 1 := by
  rw [commensurablePhase, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (m : ℂ) *
      ((Real.log b₁ / Real.log b₂ : ℝ) : ℂ)).re = 0 := by
    simp
  rw [hre, Real.exp_zero]

/-- If `log b₁ / log b₂ = (r : ℝ)` for a rational number `r : ℚ`, then
`commensurablePhase b₁ b₂` is periodic with period `r.den`. -/
theorem commensurablePhase_periodic {b₁ b₂ : ℝ} {r : ℚ}
    (hr : Real.log b₁ / Real.log b₂ = (r : ℝ)) (m : ℤ) :
    commensurablePhase b₁ b₂ (m + (r.den : ℤ)) = commensurablePhase b₁ b₂ m := by
  rw [commensurablePhase, commensurablePhase, hr]
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hrat : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp [hden_ne]
  have hrat_c : ((r.den : ℤ) : ℂ) * ((r : ℝ) : ℂ) = (r.num : ℂ) := by
    have := congr_arg (fun x : ℝ ↦ (x : ℂ)) hrat
    simpa [Complex.ofReal_mul] using this
  have hsplit : 2 * Real.pi * Complex.I * ((m + (r.den : ℤ) : ℤ) : ℂ) * ((r : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (m : ℂ) * ((r : ℝ) : ℂ) +
        (r.num : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination (2 * Real.pi * Complex.I) * hrat_c
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- When `log b₁` and `log b₂` are rational multiples of `log b` for some `b > 1` (with `b₂ ≠ 1`,
`b₂ > 0`), the ratio `log b₁ / log b₂` is rational. -/
theorem exists_rat_log_div_log {b b₁ b₂ : ℝ} (hb : 1 < b) (hb₂_pos : 0 < b₂) (hb₂_ne : b₂ ≠ 1)
    {q₁ q₂ : ℚ} (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b)
    (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    Real.log b₁ / Real.log b₂ = ((q₁ / q₂ : ℚ) : ℝ) := by
  have hlogb_ne : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  have hlogb₂_ne : Real.log b₂ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb₂_pos hb₂_ne
  have hq₂_ne : (q₂ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h₂
    exact hlogb₂_ne h₂
  rw [h₁, h₂, Rat.cast_div]
  field_simp [hlogb_ne, hq₂_ne]

/-- **Equation (4.6.1.25)**: If `log b₁, log b₂ ∈ ℚ · log b` for some `b > 1` (with `b₂ > 0`,
`b₂ ≠ 1`), then the set `{b₁ ^ (2π i m / log b₂) : m ∈ ℤ}` is finite. -/
theorem finite_range_commensurablePhase {b b₁ b₂ : ℝ} (hb : 1 < b) (hb₂_pos : 0 < b₂)
    (hb₂_ne : b₂ ≠ 1) {q₁ q₂ : ℚ} (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b)
    (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    (Set.range (commensurablePhase b₁ b₂)).Finite := by
  let r : ℚ := q₁ / q₂
  have hr : Real.log b₁ / Real.log b₂ = (r : ℝ) :=
    exists_rat_log_div_log hb hb₂_pos hb₂_ne h₁ h₂
  have hsub : Set.range (commensurablePhase b₁ b₂) ⊆
      (fun k : Fin r.den ↦ commensurablePhase b₁ b₂ (k : ℤ)) '' Set.univ := by
    rintro _ ⟨m, rfl⟩
    let d : ℤ := (r.den : ℤ)
    have hd_pos : 0 < d := Int.natCast_pos.mpr r.pos
    have hrem_nn : 0 ≤ m % d := Int.emod_nonneg m hd_pos.ne'
    have hrem_lt : m % d < d := Int.emod_lt_of_pos m hd_pos
    let k : Fin r.den := ⟨(m % d).toNat, by
      have : ((m % d).toNat : ℤ) < (r.den : ℤ) := by
        rwa [Int.toNat_of_nonneg hrem_nn]
      exact Int.ofNat_lt.mp this⟩
    refine ⟨k, Set.mem_univ _, ?_⟩
    have hk_eq : (k : ℤ) = m % d := Int.toNat_of_nonneg hrem_nn
    have hdiv : m = m % d + d * (m / d) := by
      linarith [Int.emod_add_mul_ediv m d]
    have hshift : ∀ t : ℤ, commensurablePhase b₁ b₂ (m % d + d * t) =
        commensurablePhase b₁ b₂ (m % d) := by
      intro t
      induction t using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hstep : m % d + d * ((n : ℤ) + 1) = (m % d + d * (n : ℤ)) + (r.den : ℤ) := by
          simp only [d]; ring
        rw [hstep, commensurablePhase_periodic hr, ih]
      | pred n ih =>
        have hstep : (m % d + d * (-(n : ℤ) - 1)) + (r.den : ℤ) = m % d + d * (-(n : ℤ)) := by
          simp only [d]; ring
        rw [← commensurablePhase_periodic hr, hstep, ih]
    dsimp only
    rw [hk_eq, ← hshift (m / d), ← hdiv]
  exact (Set.finite_univ.image _).subset hsub

/-- Denominator `1 - c * b₁ ^ (2π i m / log b₂ - i t₀)` appearing in equation (4.6.1.26). -/
noncomputable def commensurableDenom (c : ℂ) (b₁ b₂ t₀ : ℝ) (m : ℤ) : ℂ :=
  1 - c * Complex.exp (-((Real.log b₁ * t₀ : ℝ) : ℂ) * Complex.I) *
    commensurablePhase b₁ b₂ m

/-- Definitional formula for `commensurableDenom`. -/
theorem commensurableDenom_def (c : ℂ) (b₁ b₂ t₀ : ℝ) (m : ℤ) :
    commensurableDenom c b₁ b₂ t₀ m =
      1 - c * Complex.exp (-((Real.log b₁ * t₀ : ℝ) : ℂ) * Complex.I) *
        commensurablePhase b₁ b₂ m := rfl

/-- For `b₁ > 0`, `commensurableDenom c b₁ b₂ t₀ m` agrees with
`1 - c * (b₁ : ℂ) ^ (2π i m / log b₂ - i t₀)`. -/
theorem commensurableDenom_eq_cpow (c : ℂ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (t₀ : ℝ) (m : ℤ) :
    commensurableDenom c b₁ b₂ t₀ m =
      1 - c * (b₁ : ℂ) ^ (2 * Real.pi * Complex.I * (m : ℂ) / (Real.log b₂ : ℂ) -
        Complex.I * (t₀ : ℂ)) := by
  have hb₁_ne : (b₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₁.ne'
  rw [commensurableDenom, commensurablePhase_eq_cpow hb₁,
    Complex.cpow_def_of_ne_zero hb₁_ne, Complex.cpow_def_of_ne_zero hb₁_ne,
    ← Complex.ofReal_log hb₁.le, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The index set `A ⊂ ℤ` of integers `m` for which `commensurableDenom c b₁ b₂ t₀ m ≠ 0`. -/
def commensurableNonzeroSet (c : ℂ) (b₁ b₂ t₀ : ℝ) : Set ℤ :=
  {m : ℤ | commensurableDenom c b₁ b₂ t₀ m ≠ 0}

@[simp, grind =]
theorem mem_commensurableNonzeroSet_iff (c : ℂ) (b₁ b₂ t₀ : ℝ) (m : ℤ) :
    m ∈ commensurableNonzeroSet c b₁ b₂ t₀ ↔ commensurableDenom c b₁ b₂ t₀ m ≠ 0 := Iff.rfl

/-- The reciprocal multiplier `(1 - c * b₁ ^ (2π i m / log b₂ - i t₀))⁻¹` from (4.6.1.26). -/
noncomputable def commensurableInvMultiplier (c : ℂ) (b₁ b₂ t₀ : ℝ) (m : ℤ) : ℂ :=
  (commensurableDenom c b₁ b₂ t₀ m)⁻¹

/-- Definitional formula for `commensurableInvMultiplier`. -/
theorem commensurableInvMultiplier_def (c : ℂ) (b₁ b₂ t₀ : ℝ) (m : ℤ) :
    commensurableInvMultiplier c b₁ b₂ t₀ m = (commensurableDenom c b₁ b₂ t₀ m)⁻¹ := rfl

/-- **Equation (4.6.1.26)**: Under the commensurability hypothesis `log b₁, log b₂ ∈ ℚ · log b`
(`b > 1`, `b₂ > 0`, `b₂ ≠ 1`), the set of nonzero reciprocal multipliers
`{(1 - c * b₁ ^ (2π i m / log b₂ - i t₀))⁻¹ : m ∈ A}` is finite. -/
theorem finite_image_commensurableInvMultiplier (c : ℂ) {b b₁ b₂ : ℝ} (hb : 1 < b)
    (hb₂_pos : 0 < b₂) (hb₂_ne : b₂ ≠ 1) (t₀ : ℝ) {q₁ q₂ : ℚ}
    (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b) (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    (commensurableInvMultiplier c b₁ b₂ t₀ '' commensurableNonzeroSet c b₁ b₂ t₀).Finite := by
  let g : ℂ → ℂ := fun z ↦
    (1 - c * Complex.exp (-((Real.log b₁ * t₀ : ℝ) : ℂ) * Complex.I) * z)⁻¹
  have hsub : commensurableInvMultiplier c b₁ b₂ t₀ '' commensurableNonzeroSet c b₁ b₂ t₀ ⊆
      g '' Set.range (commensurablePhase b₁ b₂) := by
    rintro _ ⟨m, -, rfl⟩
    exact ⟨commensurablePhase b₁ b₂ m, ⟨m, rfl⟩, rfl⟩
  exact ((finite_range_commensurablePhase hb hb₂_pos hb₂_ne h₁ h₂).image g).subset hsub

/-- Consequently, over the non-vanishing index set `A`, the multipliers
`commensurableInvMultiplier c b₁ b₂ t₀ m` are uniformly bounded above and away from zero. -/
theorem exists_norm_bounds_commensurableInvMultiplier (c : ℂ) {b b₁ b₂ : ℝ} (hb : 1 < b)
    (hb₂_pos : 0 < b₂) (hb₂_ne : b₂ ≠ 1) (t₀ : ℝ) {q₁ q₂ : ℚ}
    (h₁ : Real.log b₁ = (q₁ : ℝ) * Real.log b) (h₂ : Real.log b₂ = (q₂ : ℝ) * Real.log b) :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧
      ∀ m ∈ commensurableNonzeroSet c b₁ b₂ t₀,
        M₁ ≤ ‖commensurableInvMultiplier c b₁ b₂ t₀ m‖ ∧
          ‖commensurableInvMultiplier c b₁ b₂ t₀ m‖ ≤ M₂ := by
  classical
  have hfin := finite_image_commensurableInvMultiplier c hb hb₂_pos hb₂_ne t₀ h₁ h₂
  let S : Finset ℂ := hfin.toFinset
  by_cases hS : S.Nonempty
  · let N : Finset ℝ := S.image norm
    have hN : N.Nonempty := hS.image norm
    have hpos_all : ∀ x ∈ N, 0 < x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      have hz' : z ∈ commensurableInvMultiplier c b₁ b₂ t₀ ''
          commensurableNonzeroSet c b₁ b₂ t₀ := hfin.mem_toFinset.mp hz
      rcases hz' with ⟨m, hm, rfl⟩
      exact norm_pos_iff.mpr (inv_ne_zero hm)
    refine ⟨N.min' hN, N.max' hN, hpos_all _ (Finset.min'_mem N hN),
      hpos_all _ (Finset.max'_mem N hN), fun m hm ↦ ?_⟩
    have hmemS : commensurableInvMultiplier c b₁ b₂ t₀ m ∈ S :=
      hfin.mem_toFinset.mpr ⟨m, hm, rfl⟩
    have hmemN : ‖commensurableInvMultiplier c b₁ b₂ t₀ m‖ ∈ N :=
      Finset.mem_image_of_mem norm hmemS
    exact ⟨Finset.min'_le N _ hmemN, Finset.le_max' N _ hmemN⟩
  · refine ⟨1, 1, one_pos, one_pos, fun m hm ↦ ?_⟩
    exfalso
    exact hS ⟨commensurableInvMultiplier c b₁ b₂ t₀ m, hfin.mem_toFinset.mpr ⟨m, hm, rfl⟩⟩

end CommensurablePhases

/-! ### Unique base angle `t₀(χ) ∈ [0, 2π / log b)` and character-lattice parameterization -/

section BaseAngle

/-- For a unit-modulus complex number `χγ` (`‖χγ‖ = 1`) and `b > 1`, `baseAngle χγ b` is the
unique real number `t₀ ∈ [0, 2π / log b)` such that `χγ * b ^ (-i t₀) = 1`. -/
noncomputable def baseAngle (χγ : ℂ) (b : ℝ) : ℝ :=
  (if 0 ≤ χγ.arg then χγ.arg else χγ.arg + 2 * Real.pi) / Real.log b

/-- Definitional formula for `baseAngle`. -/
theorem baseAngle_def (χγ : ℂ) (b : ℝ) :
    baseAngle χγ b = (if 0 ≤ χγ.arg then χγ.arg else χγ.arg + 2 * Real.pi) / Real.log b := rfl

@[simp, grind =]
theorem baseAngle_one (b : ℝ) : baseAngle 1 b = 0 := by
  simp [baseAngle]

/-- `baseAngle χγ b` lies in `[0, 2π / log b)` whenever `b > 1`. -/
theorem baseAngle_mem_Ico (χγ : ℂ) {b : ℝ} (hb : 1 < b) :
    baseAngle χγ b ∈ Set.Ico 0 (2 * Real.pi / Real.log b) := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have harg_gt : -Real.pi < χγ.arg := Complex.neg_pi_lt_arg χγ
  have harg_le : χγ.arg ≤ Real.pi := Complex.arg_le_pi χγ
  rw [baseAngle, Set.mem_Ico]
  split_ifs with h
  · refine ⟨div_nonneg h hlog.le, div_lt_div_of_pos_right ?_ hlog⟩
    linarith [Real.pi_pos]
  · push Not at h
    refine ⟨div_nonneg (by linarith [Real.pi_pos]) hlog.le, div_lt_div_of_pos_right ?_ hlog⟩
    linarith

/-- For `‖χγ‖ = 1` and `b > 1`, `χγ * (b : ℂ) ^ (-I * baseAngle χγ b) = 1`. -/
theorem baseAngle_spec {χγ : ℂ} (hχ : ‖χγ‖ = 1) {b : ℝ} (hb : 1 < b) :
    χγ * (b : ℂ) ^ (-(Complex.I * (baseAngle χγ b : ℂ))) = 1 := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hlog_ne : (Real.log b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hb).ne'
  have hχ_eq : χγ = Complex.exp ((χγ.arg : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I χγ
    rw [hχ, Complex.ofReal_one, one_mul] at h
    exact h.symm
  rw [Complex.cpow_def_of_ne_zero hb_ne, ← Complex.ofReal_log hb_pos.le]
  nth_rw 1 [hχ_eq]
  rw [← Complex.exp_add]
  have hangle : (χγ.arg : ℂ) * Complex.I +
      (Real.log b : ℂ) * -(Complex.I * (baseAngle χγ b : ℂ)) =
      if 0 ≤ χγ.arg then 0 else -(2 * Real.pi * Complex.I) := by
    rw [baseAngle]
    split_ifs <;> push_cast <;> field_simp [hlog_ne] <;> ring
  rw [hangle]
  split_ifs
  · exact Complex.exp_zero
  · simpa using Complex.exp_int_mul_two_pi_mul_I (-1)

/-- Uniqueness of `baseAngle`: any `t ∈ [0, 2π / log b)` satisfying
`χγ * (b : ℂ) ^ (-I * t) = 1` equals `baseAngle χγ b`. -/
theorem baseAngle_unique {χγ : ℂ} (hχ : ‖χγ‖ = 1) {b : ℝ} (hb : 1 < b) {t : ℝ}
    (ht_mem : t ∈ Set.Ico 0 (2 * Real.pi / Real.log b))
    (ht_eq : χγ * (b : ℂ) ^ (-(Complex.I * (t : ℂ))) = 1) :
    t = baseAngle χγ b := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hlog_pos : 0 < Real.log b := Real.log_pos hb
  have hspec := baseAngle_spec hχ hb
  have ht0_mem := baseAngle_mem_Ico χγ hb
  have hχ_ne : χγ ≠ 0 := norm_pos_iff.mp (by rw [hχ]; exact one_pos)
  have hcpow_eq : (b : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      (b : ℂ) ^ (-(Complex.I * (baseAngle χγ b : ℂ))) :=
    mul_left_cancel₀ hχ_ne (ht_eq.trans hspec.symm)
  rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hb_ne,
    ← Complex.ofReal_log hb_pos.le, Complex.exp_eq_exp_iff_exists_int] at hcpow_eq
  obtain ⟨k, hk⟩ := hcpow_eq
  have him := congr_arg Complex.im hk
  have him' : -(Real.log b * t) = -(Real.log b * baseAngle χγ b) + (k : ℝ) * (2 * Real.pi) := by
    simpa using him
  have hdiff : Real.log b * (baseAngle χγ b - t) = (k : ℝ) * (2 * Real.pi) := by linarith
  have ht_lt : Real.log b * t < 2 * Real.pi := by
    have := (lt_div_iff₀ hlog_pos).mp ht_mem.2
    linarith
  have ht0_lt : Real.log b * baseAngle χγ b < 2 * Real.pi := by
    have := (lt_div_iff₀ hlog_pos).mp ht0_mem.2
    linarith
  have ht_nn : 0 ≤ Real.log b * t := mul_nonneg hlog_pos.le ht_mem.1
  have ht0_nn : 0 ≤ Real.log b * baseAngle χγ b := mul_nonneg hlog_pos.le ht0_mem.1
  have hk_lt : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_zero : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    omega
  rw [hk_zero, Int.cast_zero, zero_mul] at hdiff
  have hsub : baseAngle χγ b - t = 0 := (mul_eq_zero.mp hdiff).resolve_left hlog_pos.ne'
  linarith

/-- The `m`-th vertical exponent `2π m / log b - t₀(χ)` of a character in `(γ^ℤ)_χ^⊥`. -/
noncomputable def verticalFreq (χγ : ℂ) (b : ℝ) (m : ℤ) : ℝ :=
  2 * Real.pi * (m : ℝ) / Real.log b - baseAngle χγ b

/-- Definitional formula for `verticalFreq`. -/
theorem verticalFreq_def (χγ : ℂ) (b : ℝ) (m : ℤ) :
    verticalFreq χγ b m = 2 * Real.pi * (m : ℝ) / Real.log b - baseAngle χγ b := rfl

/-- Characterization of the vertical character lattice `(γ^ℤ)_χ^⊥`: for `‖χγ‖ = 1` and `b > 1`,
`χγ * b ^ (i t) = 1` if and only if `t = verticalFreq χγ b m` for a unique integer `m : ℤ`. -/
theorem verticalChar_eq_one_iff {χγ : ℂ} (hχ : ‖χγ‖ = 1) {b : ℝ} (hb : 1 < b) (t : ℝ) :
    χγ * (b : ℂ) ^ (Complex.I * (t : ℂ)) = 1 ↔ ∃! m : ℤ, t = verticalFreq χγ b m := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
  have hlog_pos : 0 < Real.log b := Real.log_pos hb
  have hlog_ne : (Real.log b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_pos.ne'
  have hspec := baseAngle_spec hχ hb
  have hχ_ne : χγ ≠ 0 := norm_pos_iff.mp (by rw [hχ]; exact one_pos)
  constructor
  · intro ht
    have hcpow_eq : (b : ℂ) ^ (Complex.I * (t : ℂ)) =
        (b : ℂ) ^ (-(Complex.I * (baseAngle χγ b : ℂ))) :=
      mul_left_cancel₀ hχ_ne (ht.trans hspec.symm)
    rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hb_ne,
      ← Complex.ofReal_log hb_pos.le, Complex.exp_eq_exp_iff_exists_int] at hcpow_eq
    obtain ⟨m, hm⟩ := hcpow_eq
    have him := congr_arg Complex.im hm
    have him' : Real.log b * t = -(Real.log b * baseAngle χγ b) + (m : ℝ) * (2 * Real.pi) := by
      simpa using him
    have ht_eq : t = verticalFreq χγ b m := by
      rw [verticalFreq]
      field_simp [hlog_pos.ne']
      linarith
    refine ⟨m, ht_eq, fun m' hm' ↦ ?_⟩
    have hdiff : verticalFreq χγ b m' = verticalFreq χγ b m := hm'.symm.trans ht_eq
    rw [verticalFreq, verticalFreq] at hdiff
    have hmul : 2 * Real.pi * (m' : ℝ) = 2 * Real.pi * (m : ℝ) := by
      have hsub : 2 * Real.pi * (m' : ℝ) / Real.log b = 2 * Real.pi * (m : ℝ) / Real.log b := by
        linarith
      exact (div_left_inj₀ hlog_pos.ne').mp hsub
    have hcast : (m' : ℝ) = (m : ℝ) :=
      mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
    exact_mod_cast hcast
  · rintro ⟨m, rfl, -⟩
    have hsplit : Complex.I * (verticalFreq χγ b m : ℂ) =
        -(Complex.I * (baseAngle χγ b : ℂ)) +
          (m : ℂ) * (2 * Real.pi * Complex.I) / (Real.log b : ℂ) := by
      rw [verticalFreq]
      push_cast
      field_simp [hlog_ne]
      ring
    rw [Complex.cpow_def_of_ne_zero hb_ne, ← Complex.ofReal_log hb_pos.le, hsplit, mul_add,
      Complex.exp_add, mul_div_cancel₀ _ hlog_ne, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simpa [Complex.cpow_def_of_ne_zero hb_ne, ← Complex.ofReal_log hb_pos.le] using hspec

/-- Membership in `commensurableNonzeroSet` for `c = χ(γ₁)`, `t₀ = baseAngle (χ(γ₂)) b₂` is
equivalent to the character `χ |·|^(i · verticalFreq (χ(γ₂)) b₂ m)` lying in
`(γ₂^ℤ)_χ^⊥ \ (γ₁^ℤ)_χ^⊥`. -/
theorem mem_commensurableNonzeroSet_iff_verticalChar (χ₁ χ₂ : ℂ)
    {b₁ b₂ : ℝ} (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (m : ℤ) :
    m ∈ commensurableNonzeroSet χ₁ b₁ b₂ (baseAngle χ₂ b₂) ↔
      χ₁ * (b₁ : ℂ) ^ (Complex.I * (verticalFreq χ₂ b₂ m : ℂ)) ≠ 1 := by
  have hb₁_pos : 0 < b₁ := zero_lt_one.trans hb₁
  have hlog₂_ne : (Real.log b₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hb₂).ne'
  rw [mem_commensurableNonzeroSet_iff, commensurableDenom_eq_cpow χ₁ hb₁_pos, sub_ne_zero, ne_comm]
  have hexp : 2 * Real.pi * Complex.I * (m : ℂ) / (Real.log b₂ : ℂ) -
      Complex.I * (baseAngle χ₂ b₂ : ℂ) =
      Complex.I * (verticalFreq χ₂ b₂ m : ℂ) := by
    rw [verticalFreq]
    push_cast
    field_simp [hlog₂_ne]
  rw [hexp]

end BaseAngle

/-! ### Uniform seminorm-constant maximization and affine index change (equation (4.6.1.27)) -/

section UniformSeminormEstimate

/-- **Constant maximization over a finite multiplier set (equation (4.6.1.27))**:
if `q` is a `ℂ`-seminorm on `E`, `ψ : ι → E` is a family, `c : ι → ℂ` takes only finitely many
nonzero values on a subset `A ⊆ ι`, and the rescaled vectors `c i • ψ i` satisfy a uniform bound
`q (c i • ψ i) ≤ B i` for all `i ∈ A`, then the unscaled vectors `ψ i` satisfy
`q (ψ i) ≤ K * B i` for a single constant `K > 0` independent of `i ∈ A`. -/
theorem exists_uniform_seminorm_bound_of_finite_multipliers {E ι : Type*}
    [AddCommGroup E] [Module ℂ E] (q : Seminorm ℂ E) (ψ : ι → E) (c : ι → ℂ)
    (A : Set ι) (hfin : (c '' A).Finite) (hnz : ∀ i ∈ A, c i ≠ 0)
    (B : ι → ℝ) (hB : ∀ i ∈ A, q (c i • ψ i) ≤ B i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i ∈ A, q (ψ i) ≤ K * B i := by
  classical
  let S : Finset ℂ := hfin.toFinset
  by_cases hS : S.Nonempty
  · let invNorms : Finset ℝ := S.image (fun z ↦ ‖z‖⁻¹)
    have hI : invNorms.Nonempty := hS.image _
    have hpos : 0 < invNorms.max' hI := by
      rcases Finset.mem_image.mp (Finset.max'_mem invNorms hI) with ⟨z, hz, hz_eq⟩
      rcases hfin.mem_toFinset.mp hz with ⟨i, hi, rfl⟩
      rw [← hz_eq]
      exact inv_pos.mpr (norm_pos_iff.mpr (hnz i hi))
    refine ⟨invNorms.max' hI, hpos, fun i hi ↦ ?_⟩
    have hci_pos : 0 < ‖c i‖ := norm_pos_iff.mpr (hnz i hi)
    have hmem : ‖c i‖⁻¹ ∈ invNorms :=
      Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr ⟨i, hi, rfl⟩)
    have hle_max : ‖c i‖⁻¹ ≤ invNorms.max' hI := Finset.le_max' invNorms _ hmem
    have hscale : q (c i • ψ i) = ‖c i‖ * q (ψ i) := map_smul_eq_mul q (c i) (ψ i)
    have hq_le : q (ψ i) ≤ ‖c i‖⁻¹ * B i := by
      rw [inv_mul_eq_div, le_div_iff₀' hci_pos]
      rw [← hscale]
      exact hB i hi
    have hBi_nn : 0 ≤ B i := (apply_nonneg q (c i • ψ i)).trans (hB i hi)
    exact hq_le.trans (mul_le_mul_of_nonneg_right hle_max hBi_nn)
  · refine ⟨1, one_pos, fun i hi ↦ ?_⟩
    exfalso
    exact hS ⟨c i, hfin.mem_toFinset.mpr ⟨i, hi, rfl⟩⟩

/-- **Change of generator index on the intersection `(γ₁^ℤ)_χ^⊥ ∩ (γ₂^ℤ)_χ^⊥`**:
if a vertical frequency `t` equals both `verticalFreq χ₁ b₁ n₁` and `verticalFreq χ₂ b₂ n₂`,
then `n₁` and `n₂` are related by the affine identity
`n₁ = (log b₁ / log b₂) * n₂ + (log b₁ / (2π)) * (baseAngle χ₁ b₁ - baseAngle χ₂ b₂)`. -/
theorem commensurable_index_affine_relation (χ₁ χ₂ : ℂ) {b₁ b₂ : ℝ} (hb₁ : 1 < b₁)
    (hb₂ : 1 < b₂) {n₁ n₂ : ℤ}
    (h : verticalFreq χ₁ b₁ n₁ = verticalFreq χ₂ b₂ n₂) :
    (n₁ : ℝ) = (Real.log b₁ / Real.log b₂) * (n₂ : ℝ) +
      (Real.log b₁ / (2 * Real.pi)) * (baseAngle χ₁ b₁ - baseAngle χ₂ b₂) := by
  have hlog₁ : Real.log b₁ ≠ 0 := (Real.log_pos hb₁).ne'
  have hlog₂ : Real.log b₂ ≠ 0 := (Real.log_pos hb₂).ne'
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [verticalFreq, verticalFreq] at h
  have h1 : 2 * Real.pi * (n₁ : ℝ) / Real.log b₁ =
      2 * Real.pi * (n₂ : ℝ) / Real.log b₂ + (baseAngle χ₁ b₁ - baseAngle χ₂ b₂) := by linarith
  have hmul : 2 * Real.pi * (n₁ : ℝ) =
      (2 * Real.pi * (n₂ : ℝ) / Real.log b₂ + (baseAngle χ₁ b₁ - baseAngle χ₂ b₂)) *
        Real.log b₁ :=
    (div_eq_iff hlog₁).mp h1
  have h2 : (n₁ : ℝ) =
      ((2 * Real.pi * (n₂ : ℝ) / Real.log b₂ + (baseAngle χ₁ b₁ - baseAngle χ₂ b₂)) *
        Real.log b₁) / (2 * Real.pi) := by
    rw [eq_div_iff h2pi, mul_comm, hmul]
  rw [h2]
  field_simp [hlog₂, h2pi]

/-- Consequently, any polynomial growth bound `≤ C * (1 + |n₁|)^d` in the `γ₁`-index implies a
polynomial growth bound `≤ C' * (1 + |n₂|)^d` of the same degree `d` in the `γ₂`-index (with `C'`
depending only on `C`, `d`, `b₁`, `b₂`, `χ₁`, `χ₂`). -/
theorem commensurable_poly_bound_change_index (χ₁ χ₂ : ℂ) {b₁ b₂ : ℝ} (hb₁ : 1 < b₁)
    (hb₂ : 1 < b₂) (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n₁ n₂ : ℤ},
      verticalFreq χ₁ b₁ n₁ = verticalFreq χ₂ b₂ n₂ →
        (1 + |(n₁ : ℝ)|) ^ d ≤ A * (1 + |(n₂ : ℝ)|) ^ d := by
  let α : ℝ := |Real.log b₁ / Real.log b₂|
  let β : ℝ := |(Real.log b₁ / (2 * Real.pi)) * (baseAngle χ₁ b₁ - baseAngle χ₂ b₂)|
  let L : ℝ := max (1 + β) α
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left (1 + β) α)
  refine ⟨L ^ d, pow_pos hL_pos d, fun {n₁ n₂} h ↦ ?_⟩
  have hrel := commensurable_index_affine_relation χ₁ χ₂ hb₁ hb₂ h
  have hlin : 1 + |(n₁ : ℝ)| ≤ L * (1 + |(n₂ : ℝ)|) := by
    have habs : |(n₁ : ℝ)| ≤ α * |(n₂ : ℝ)| + β := by
      rw [hrel]
      have htri := abs_add_le ((Real.log b₁ / Real.log b₂) * (n₂ : ℝ))
        ((Real.log b₁ / (2 * Real.pi)) * (baseAngle χ₁ b₁ - baseAngle χ₂ b₂))
      rwa [abs_mul] at htri
    have h1 : 1 + β ≤ L := le_max_left _ _
    have h2 : α ≤ L := le_max_right _ _
    nlinarith [abs_nonneg (n₂ : ℝ)]
  have hpow : (1 + |(n₁ : ℝ)|) ^ d ≤ (L * (1 + |(n₂ : ℝ)|)) ^ d :=
    pow_le_pow_left₀ (by positivity) hlin d
  rwa [mul_pow] at hpow

end UniformSeminormEstimate

end PeriodicSchauder
