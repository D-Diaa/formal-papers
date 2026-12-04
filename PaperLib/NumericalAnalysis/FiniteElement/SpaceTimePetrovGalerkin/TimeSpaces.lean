module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Space-Time Petrov–Galerkin Piecewise-Polynomial Time Spaces

This module builds reusable uniform time meshes and continuous and discontinuous
piecewise-polynomial time spaces $\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)$ and
$\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)$ with values in an arbitrary real submodule
`U : Submodule ℝ E`, together with vector-valued polynomial evaluation and uniqueness, the
canonical right-hand time derivative `rightTimeDeriv`, exact local fundamental theorem of
calculus identities, lowest-order ($k = 1$ affine and $k = 0$ piecewise-constant)
characterizations, and explicit separation witnesses.

## Main declarations

- **Uniform time mesh & discrete derivative**:
  `timeNode`, `timeSubinterval`, `timeClosedSubinterval`, `timeInterval_cover`,
  `discreteTimeDeriv`, `discreteTimeDeriv_add`, `discreteTimeDeriv_sub`,
  `discreteTimeDeriv_smul`, `discreteTimeDeriv_sum`, `smul_discreteTimeDeriv`.
- **Vector-valued polynomials**:
  `polyEvalVec`, `polyDerivCoeffs`, `polyDerivEvalVec`, `polyEvalVec_const`,
  `hasDerivAt_polyEvalVec`, `hasDerivAt_polyEvalVec_apply`, `polyEvalVec_coeff_eq_of_eqOn_Ioo`,
  `polyDerivEvalVec_eq_of_eqOn`.
- **Space-time polynomial submodules**:
  `discTimePolySubmodule`, `ctsTimePolySubmodule`,
  `ctsTimePolySubmodule_le_discTimePolySubmodule`,
  `discTimePolySubmodule_mono_degree`, `ctsTimePolySubmodule_mono_degree`,
  `discTimePolySubmodule_mono_submodule`, `ctsTimePolySubmodule_mono_submodule`,
  `const_mem_ctsTimePolySubmodule`, `const_mem_discTimePolySubmodule`,
  `mem_U_of_mem_ctsTimePolySubmodule`, `mem_U_of_mem_discTimePolySubmodule`,
  `continuousOn_of_mem_ctsTimePolySubmodule`,
  `continuousOn_apply_of_mem_ctsTimePolySubmodule`.
- **Canonical right-hand time derivative**:
  `rightTimeDeriv`, `rightTimeDerivVec`,
  `rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval`,
  `rightTimeDeriv_mem_discTimePolySubmodule`,
  `hasDerivAt_rightTimeDeriv_of_mem_Ioo`, `rightTimeDeriv_eq_deriv_of_mem_Ioo`,
  `hasDerivWithinAt_of_mem_ctsTimePolySubmodule`,
  `intervalIntegral_rightTimeDeriv_of_mem_ctsTimePolySubmodule`.
- **Lowest-order $k = 1$ affine and $k = 0$ piecewise-constant spaces**:
  `affineInterp`, `eq_affineInterp_of_mem_ctsTimePolySubmodule_one`,
  `rightTimeDeriv_of_mem_ctsTimePolySubmodule_one`,
  `eq_const_on_timeSubinterval_of_mem_discTimePolySubmodule_zero`,
  `midpoint_eq_of_mem_ctsTimePolySubmodule_one`, `intervalIntegral_affineWeight`.
- **Non-vacuity & separation witnesses**:
  `unitHatTimeFn`, `unitHatTimeFn_mem_ctsTimePolySubmodule_one`,
  `unitHatTimeFn_not_mem_ctsTimePolySubmodule_zero`,
  `rightTimeDeriv_unitHatTimeFn_mem_discTimePolySubmodule_zero`,
  `rightTimeDeriv_unitHatTimeFn_not_mem_ctsTimePolySubmodule_zero`.

## References

- Vidar Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, Springer Series in
  Computational Mathematics **25**, Springer, 1997, `doi:10.1007/978-3-662-03359-3`.
- A. K. Aziz and Peter Monk, *Continuous finite elements in space and time for the heat equation*,
  Math. Comp. **52** (1989), no. 186, 255–274, `doi:10.1090/s0025-5718-1989-0983310-2`.
- Christoph Schwab and Rob Stevenson, *Space-time adaptive wavelet methods for parabolic evolution
  problems*, Math. Comp. **78** (2008), no. 267, 1293–1318, `doi:10.1090/s0025-5718-08-02205-9`.
-/

public section

open scoped Topology

namespace PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin

/-! ### Uniform Time Mesh and Discrete Time Derivative -/

section TimeMesh

/-- The `n`-th uniform time-mesh node `t_n = n * τ`. -/
def timeNode (τ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * τ

lemma timeNode_def (τ : ℝ) (n : ℕ) : timeNode τ n = (n : ℝ) * τ := by rfl

@[simp, grind =]
lemma timeNode_zero (τ : ℝ) : timeNode τ 0 = 0 := by
  simp [timeNode_def]

@[simp, grind =]
lemma timeNode_succ (τ : ℝ) (n : ℕ) : timeNode τ (n + 1) = timeNode τ n + τ := by
  simp [timeNode_def, add_mul]

lemma timeNode_sub (τ : ℝ) (n : ℕ) : timeNode τ (n + 1) - timeNode τ n = τ := by
  simp [timeNode_succ]

lemma timeNode_lt_succ {τ : ℝ} (hτ : 0 < τ) (n : ℕ) : timeNode τ n < timeNode τ (n + 1) := by
  rw [timeNode_succ]; linarith

lemma timeNode_le_succ {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) : timeNode τ n ≤ timeNode τ (n + 1) := by
  rw [timeNode_succ]; linarith

lemma timeNode_mono {τ : ℝ} (hτ : 0 ≤ τ) {m n : ℕ} (hmn : m ≤ n) :
    timeNode τ m ≤ timeNode τ n := by
  rw [timeNode_def, timeNode_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hτ

/-- The half-open `n`-th time subinterval `I_n = [n * τ, (n + 1) * τ)`. -/
def timeSubinterval (τ : ℝ) (n : ℕ) : Set ℝ :=
  Set.Ico (timeNode τ n) (timeNode τ (n + 1))

lemma timeSubinterval_def (τ : ℝ) (n : ℕ) :
    timeSubinterval τ n = Set.Ico (timeNode τ n) (timeNode τ (n + 1)) := by rfl

@[grind =]
lemma mem_timeSubinterval_iff {τ : ℝ} {n : ℕ} {t : ℝ} :
    t ∈ timeSubinterval τ n ↔ timeNode τ n ≤ t ∧ t < timeNode τ (n + 1) := by rfl

/-- The closed `n`-th time subinterval `\overline{I}_n = [n * τ, (n + 1) * τ]`. -/
def timeClosedSubinterval (τ : ℝ) (n : ℕ) : Set ℝ :=
  Set.Icc (timeNode τ n) (timeNode τ (n + 1))

lemma timeClosedSubinterval_def (τ : ℝ) (n : ℕ) :
    timeClosedSubinterval τ n = Set.Icc (timeNode τ n) (timeNode τ (n + 1)) := by rfl

@[grind =]
lemma mem_timeClosedSubinterval_iff {τ : ℝ} {n : ℕ} {t : ℝ} :
    t ∈ timeClosedSubinterval τ n ↔ timeNode τ n ≤ t ∧ t ≤ timeNode τ (n + 1) := by rfl

lemma timeSubinterval_subset_timeClosedSubinterval (τ : ℝ) (n : ℕ) :
    timeSubinterval τ n ⊆ timeClosedSubinterval τ n :=
  Set.Ico_subset_Icc_self

lemma left_mem_timeSubinterval {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    timeNode τ n ∈ timeSubinterval τ n :=
  ⟨le_rfl, timeNode_lt_succ hτ n⟩

lemma left_mem_timeClosedSubinterval {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    timeNode τ n ∈ timeClosedSubinterval τ n :=
  ⟨le_rfl, timeNode_le_succ hτ n⟩

lemma right_mem_timeClosedSubinterval {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) :
    timeNode τ (n + 1) ∈ timeClosedSubinterval τ n :=
  ⟨timeNode_le_succ hτ n, le_rfl⟩

/-- For `0 < τ` and `0 < n_T`, every `t ∈ [0, n_T * τ]` belongs to the closed subinterval
`[n * τ, (n + 1) * τ]` for some `n < n_T`. -/
theorem timeInterval_cover {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ} (hn_T : 0 < n_T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (timeNode τ n_T)) :
    ∃ n < n_T, t ∈ timeClosedSubinterval τ n := by
  by_cases htop : t = timeNode τ n_T
  · refine ⟨n_T - 1, Nat.sub_lt hn_T zero_lt_one, ?_⟩
    rw [htop, mem_timeClosedSubinterval_iff]
    have hadd : n_T - 1 + 1 = n_T := Nat.sub_add_cancel hn_T
    rw [hadd]
    exact ⟨timeNode_mono hτ.le (Nat.sub_le n_T 1), le_rfl⟩
  · have ht_lt : t < timeNode τ n_T := lt_of_le_of_ne ht.2 htop
    have hq_nonneg : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
    have hq_lt : t / τ < (n_T : ℝ) := by
      rw [div_lt_iff₀ hτ]
      simpa [timeNode_def] using ht_lt
    let n : ℕ := ⌊t / τ⌋₊
    have hn_lt : n < n_T := by
      have : (n : ℝ) < (n_T : ℝ) := lt_of_le_of_lt (Nat.floor_le hq_nonneg) hq_lt
      exact_mod_cast this
    refine ⟨n, hn_lt, ?_⟩
    rw [mem_timeClosedSubinterval_iff, timeNode_def, timeNode_def]
    refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le hq_nonneg), ?_⟩
    have hlt_succ : t / τ < ((n + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / τ)
    exact ((div_lt_iff₀ hτ).mp hlt_succ).le

end TimeMesh

section DiscreteTimeDeriv

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward difference quotient `τ⁻¹ • (g (n + 1) - g n)` on a uniform time mesh of step `τ`. -/
noncomputable def discreteTimeDeriv (τ : ℝ) (g : ℕ → E) (n : ℕ) : E :=
  τ⁻¹ • (g (n + 1) - g n)

lemma discreteTimeDeriv_def (τ : ℝ) (g : ℕ → E) :
    discreteTimeDeriv τ g = fun n ↦ τ⁻¹ • (g (n + 1) - g n) := by rfl

lemma discreteTimeDeriv_apply (τ : ℝ) (g : ℕ → E) (n : ℕ) :
    discreteTimeDeriv τ g n = τ⁻¹ • (g (n + 1) - g n) := by rfl

@[simp, grind =]
lemma discreteTimeDeriv_add (τ : ℝ) (g h : ℕ → E) (n : ℕ) :
    discreteTimeDeriv τ (g + h) n = discreteTimeDeriv τ g n + discreteTimeDeriv τ h n := by
  simp only [discreteTimeDeriv_apply, Pi.add_apply]
  rw [add_sub_add_comm, smul_add]

@[simp, grind =]
lemma discreteTimeDeriv_sub (τ : ℝ) (g h : ℕ → E) (n : ℕ) :
    discreteTimeDeriv τ (g - h) n = discreteTimeDeriv τ g n - discreteTimeDeriv τ h n := by
  simp only [discreteTimeDeriv_apply, Pi.sub_apply]
  rw [sub_sub_sub_comm, smul_sub]

@[simp, grind =]
lemma discreteTimeDeriv_smul (τ c : ℝ) (g : ℕ → E) (n : ℕ) :
    discreteTimeDeriv τ (c • g) n = c • discreteTimeDeriv τ g n := by
  simp only [discreteTimeDeriv_apply, Pi.smul_apply]
  rw [← smul_sub, smul_comm]

@[simp]
lemma discreteTimeDeriv_sum {ι : Type*} (s : Finset ι) (τ : ℝ) (g : ι → ℕ → E) (n : ℕ) :
    discreteTimeDeriv τ (fun m ↦ ∑ i ∈ s, g i m) n = ∑ i ∈ s, discreteTimeDeriv τ (g i) n := by
  simp only [discreteTimeDeriv_apply, ← Finset.sum_sub_distrib, Finset.smul_sum]

@[simp, grind =]
lemma smul_discreteTimeDeriv {τ : ℝ} (hτ : τ ≠ 0) (g : ℕ → E) (n : ℕ) :
    τ • discreteTimeDeriv τ g n = g (n + 1) - g n := by
  rw [discreteTimeDeriv_apply, smul_smul, mul_inv_cancel₀ hτ, one_smul]

end DiscreteTimeDeriv

/-! ### Vector-Valued Polynomial Evaluation, Differentiation, and Uniqueness -/

section PolyEvalVec

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluate the degree-`≤ k` vector-valued polynomial with coefficients `c : Fin (k + 1) → E` at
`t : ℝ`: `∑ j : Fin (k + 1), (t ^ j.val) • c j`. -/
def polyEvalVec {k : ℕ} (c : Fin (k + 1) → E) (t : ℝ) : E :=
  ∑ j : Fin (k + 1), (t ^ j.val) • c j

lemma polyEvalVec_def {k : ℕ} (c : Fin (k + 1) → E) :
    polyEvalVec c = fun t ↦ ∑ j : Fin (k + 1), (t ^ j.val) • c j := by rfl

lemma polyEvalVec_apply {k : ℕ} (c : Fin (k + 1) → E) (t : ℝ) :
    polyEvalVec c t = ∑ j : Fin (k + 1), (t ^ j.val) • c j := by rfl

/-- Formal derivative coefficients `j ↦ (j + 1) • c (j + 1)` of a degree-`≤ k` vector-valued
polynomial. -/
def polyDerivCoeffs {k : ℕ} (c : Fin (k + 1) → E) : Fin k → E :=
  fun j ↦ ((j.val + 1 : ℕ) : ℝ) • c j.succ

lemma polyDerivCoeffs_def {k : ℕ} (c : Fin (k + 1) → E) :
    polyDerivCoeffs c = fun j ↦ ((j.val + 1 : ℕ) : ℝ) • c j.succ := by rfl

@[grind =]
lemma polyDerivCoeffs_apply {k : ℕ} (c : Fin (k + 1) → E) (j : Fin k) :
    polyDerivCoeffs c j = ((j.val + 1 : ℕ) : ℝ) • c j.succ := by rfl

/-- Evaluate the formal derivative of the degree-`≤ k` vector-valued polynomial with coefficients
`c : Fin (k + 1) → E` at `t : ℝ`. -/
def polyDerivEvalVec {k : ℕ} (c : Fin (k + 1) → E) (t : ℝ) : E :=
  ∑ j : Fin k, (((j.val + 1 : ℕ) : ℝ) * t ^ j.val) • c j.succ

lemma polyDerivEvalVec_def {k : ℕ} (c : Fin (k + 1) → E) :
    polyDerivEvalVec c = fun t ↦ ∑ j : Fin k, (((j.val + 1 : ℕ) : ℝ) * t ^ j.val) • c j.succ := by
  rfl

lemma polyDerivEvalVec_apply {k : ℕ} (c : Fin (k + 1) → E) (t : ℝ) :
    polyDerivEvalVec c t = ∑ j : Fin k, (((j.val + 1 : ℕ) : ℝ) * t ^ j.val) • c j.succ := by rfl

lemma polyDerivEvalVec_eq_polyEvalVec_polyDerivCoeffs {k : ℕ} (c : Fin (k + 2) → E) (t : ℝ) :
    polyDerivEvalVec c t = polyEvalVec (polyDerivCoeffs c) t := by
  simp only [polyDerivEvalVec_apply, polyEvalVec_apply, polyDerivCoeffs_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_comm]

@[simp, grind =]
lemma polyEvalVec_zero {k : ℕ} (t : ℝ) : polyEvalVec (0 : Fin (k + 1) → E) t = 0 := by
  simp [polyEvalVec_apply]

@[simp, grind =]
lemma polyEvalVec_add {k : ℕ} (c₁ c₂ : Fin (k + 1) → E) (t : ℝ) :
    polyEvalVec (c₁ + c₂) t = polyEvalVec c₁ t + polyEvalVec c₂ t := by
  simp only [polyEvalVec_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma polyEvalVec_sub {k : ℕ} (c₁ c₂ : Fin (k + 1) → E) (t : ℝ) :
    polyEvalVec (c₁ - c₂) t = polyEvalVec c₁ t - polyEvalVec c₂ t := by
  simp only [polyEvalVec_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
lemma polyEvalVec_smul {k : ℕ} (a : ℝ) (c : Fin (k + 1) → E) (t : ℝ) :
    polyEvalVec (a • c) t = a • polyEvalVec c t := by
  simp only [polyEvalVec_apply, Pi.smul_apply, Finset.smul_sum, smul_comm a]

@[simp, grind =]
lemma polyDerivEvalVec_zero {k : ℕ} (t : ℝ) : polyDerivEvalVec (0 : Fin (k + 1) → E) t = 0 := by
  simp [polyDerivEvalVec_apply]

@[simp, grind =]
lemma polyDerivEvalVec_add {k : ℕ} (c₁ c₂ : Fin (k + 1) → E) (t : ℝ) :
    polyDerivEvalVec (c₁ + c₂) t = polyDerivEvalVec c₁ t + polyDerivEvalVec c₂ t := by
  simp only [polyDerivEvalVec_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma polyDerivEvalVec_sub {k : ℕ} (c₁ c₂ : Fin (k + 1) → E) (t : ℝ) :
    polyDerivEvalVec (c₁ - c₂) t = polyDerivEvalVec c₁ t - polyDerivEvalVec c₂ t := by
  simp only [polyDerivEvalVec_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp, grind =]
lemma polyDerivEvalVec_smul {k : ℕ} (a : ℝ) (c : Fin (k + 1) → E) (t : ℝ) :
    polyDerivEvalVec (a • c) t = a • polyDerivEvalVec c t := by
  simp only [polyDerivEvalVec_apply, Pi.smul_apply, Finset.smul_sum, smul_comm a]

@[simp]
lemma polyEvalVec_const {k : ℕ} (e : E) (t : ℝ) :
    polyEvalVec (fun j : Fin (k + 1) ↦ if j = 0 then e else 0) t = e := by
  rw [polyEvalVec_apply, Fin.sum_univ_succ]
  simp

lemma polyEvalVec_zero_deg (c : Fin 1 → E) (t : ℝ) :
    polyEvalVec c t = c 0 := by
  simp [polyEvalVec_apply]

lemma polyEvalVec_one_deg (c : Fin 2 → E) (t : ℝ) :
    polyEvalVec c t = c 0 + t • c 1 := by
  rw [polyEvalVec_apply, Fin.sum_univ_two]
  simp

lemma polyDerivEvalVec_one_deg (c : Fin 2 → E) (t : ℝ) :
    polyDerivEvalVec c t = c 1 := by
  rw [polyDerivEvalVec_apply, Fin.sum_univ_one]
  simp

/-- Uniqueness of coefficients for a vector-valued polynomial over `ℝ` that vanishes on a
nondegenerate open interval `(a, b)`. -/
theorem polyEvalVec_eq_zero_of_eqOn_Ioo {k : ℕ} {c : Fin (k + 1) → E} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, polyEvalVec c t = 0) : c = 0 := by
  let pts : Fin (k + 1) → ℝ :=
    fun i ↦ a + ((i.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * (b - a)
  have hden : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hpts_mem : ∀ i : Fin (k + 1), pts i ∈ Set.Ioo a b := by
    intro i
    have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hi_lt : ((i.val + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val + 1 < k + 2 by omega)
    have hfrac_pos : 0 < ((i.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := div_pos hi_pos hden
    have hfrac_lt : ((i.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) < 1 := (div_lt_one hden).mpr hi_lt
    constructor
    · dsimp only [pts]
      linarith [mul_pos hfrac_pos (sub_pos.mpr hab)]
    · dsimp only [pts]
      have : ((i.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * (b - a) < 1 * (b - a) :=
        mul_lt_mul_of_pos_right hfrac_lt (sub_pos.mpr hab)
      linarith
  have hpts_inj : Function.Injective pts := by
    intro i₁ i₂ heq
    have hsub : ((i₁.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * (b - a) =
        ((i₂.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * (b - a) := by
      simpa [pts] using heq
    have hdiv : ((i₁.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) =
        ((i₂.val + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) :=
      mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') hsub
    have hnat : ((i₁.val + 1 : ℕ) : ℝ) = ((i₂.val + 1 : ℕ) : ℝ) :=
      div_left_inj₀ hden.ne' |>.mp hdiv
    have hval : i₁.val = i₂.val := by
      have : i₁.val + 1 = i₂.val + 1 := Nat.cast_injective hnat
      omega
    exact Fin.ext hval
  let V : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.vandermonde pts
  have hdet : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hpts_inj)
  have hmul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  funext j
  have hsum_zero : ∑ i : Fin (k + 1), (V⁻¹ j i) • polyEvalVec c (pts i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h (pts i) (hpts_mem i), smul_zero]
  have hrearr :
      ∑ i : Fin (k + 1), (V⁻¹ j i) • polyEvalVec c (pts i) =
        ∑ m : Fin (k + 1), ((V⁻¹ * V) j m) • c m := by
    simp only [polyEvalVec_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [V, Matrix.vandermonde_apply]
  rw [hrearr, hmul] at hsum_zero
  simpa [Matrix.one_apply] using hsum_zero

/-- Uniqueness of polynomial coefficients on a nondegenerate open interval `(a, b)`:
if `polyEvalVec c t = polyEvalVec c' t` for all `t ∈ (a, b)`, then `c = c'`. -/
theorem polyEvalVec_coeff_eq_of_eqOn_Ioo {k : ℕ} {c c' : Fin (k + 1) → E} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, polyEvalVec c t = polyEvalVec c' t) : c = c' := by
  have hdiff : ∀ t ∈ Set.Ioo a b, polyEvalVec (c - c') t = 0 := by
    intro t ht
    rw [polyEvalVec_sub, h t ht, sub_self]
  exact sub_eq_zero.mp (polyEvalVec_eq_zero_of_eqOn_Ioo hab hdiff)

/-- If two vector-valued polynomials agree on a nondegenerate open interval `(a, b)`, their formal
derivatives agree everywhere. -/
theorem polyDerivEvalVec_eq_of_eqOn {k : ℕ} {c c' : Fin (k + 1) → E} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, polyEvalVec c t = polyEvalVec c' t) (t : ℝ) :
    polyDerivEvalVec c t = polyDerivEvalVec c' t := by
  rw [polyEvalVec_coeff_eq_of_eqOn_Ioo hab h]

end PolyEvalVec

section PolyEvalVecDeriv

/-- Exact derivative of a normed-space vector-valued polynomial `t ↦ polyEvalVec c t`. -/
theorem hasDerivAt_polyEvalVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : Fin (k + 1) → E) (t : ℝ) :
    HasDerivAt (polyEvalVec c) (polyDerivEvalVec c t) t := by
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin (k + 1), (s ^ j.val) • c j)
        (∑ j : Fin (k + 1), (((j.val : ℝ) * t ^ (j.val - 1)) • c j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ j.val) ((j.val : ℝ) * t ^ (j.val - 1)) t :=
      hasDerivAt_pow j.val t
    simpa using hpow.smul_const (c j)
  have hval :
      (∑ j : Fin (k + 1), (((j.val : ℝ) * t ^ (j.val - 1)) • c j)) = polyDerivEvalVec c t := by
    rw [Fin.sum_univ_succ, polyDerivEvalVec_apply]
    simp [Nat.cast_add, Nat.cast_one]
  rw [← hval]
  exact hsum

/-- Continuity of `t ↦ polyEvalVec c t` in any real normed space. -/
theorem continuous_polyEvalVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : Fin (k + 1) → E) : Continuous (polyEvalVec c) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_polyEvalVec c t).continuousAt

/-- Continuity of `t ↦ polyDerivEvalVec c t` in any real normed space. -/
theorem continuous_polyDerivEvalVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : Fin (k + 1) → E) : Continuous (polyDerivEvalVec c) := by
  rw [polyDerivEvalVec_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (continuous_const.mul (continuous_pow j.val)).smul continuous_const

/-- Pointwise evaluation derivative of a function-space-valued polynomial
`t ↦ polyEvalVec c t x` for `c : Fin (k + 1) → α → F`. -/
theorem hasDerivAt_polyEvalVec_apply {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (c : Fin (k + 1) → α → F) (t : ℝ) (x : α) :
    HasDerivAt (fun s ↦ polyEvalVec c s x) (polyDerivEvalVec c t x) t := by
  have heq : (fun s ↦ polyEvalVec c s x) = polyEvalVec (fun j ↦ c j x) := by
    funext s
    simp [polyEvalVec_apply]
  have hd : polyDerivEvalVec c t x = polyDerivEvalVec (fun j ↦ c j x) t := by
    simp [polyDerivEvalVec_apply]
  rw [heq, hd]
  exact hasDerivAt_polyEvalVec (fun j ↦ c j x) t

/-- Pointwise evaluation continuity of `t ↦ polyEvalVec c t x`. -/
theorem continuous_polyEvalVec_apply {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (c : Fin (k + 1) → α → F) (x : α) :
    Continuous (fun t ↦ polyEvalVec c t x) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_polyEvalVec_apply c t x).continuousAt

end PolyEvalVecDeriv

/-! ### Space-Time Piecewise-Polynomial Submodules -/

section TimePolySubmodules

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper padding coefficients from degree `k₁` to `k₂` when `k₁ ≤ k₂`. -/
private def padCoeffs {k₁ k₂ : ℕ} (_hk : k₁ ≤ k₂) (c : Fin (k₁ + 1) → E) : Fin (k₂ + 1) → E :=
  fun j ↦ if h : j.val < k₁ + 1 then c ⟨j.val, h⟩ else 0

private lemma polyEvalVec_padCoeffs {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (c : Fin (k₁ + 1) → E) (t : ℝ) :
    polyEvalVec (padCoeffs hk c) t = polyEvalVec c t := by
  rw [polyEvalVec_apply, polyEvalVec_apply]
  refine Finset.sum_bij_ne_zero (fun j _ hj ↦ ⟨j.val, by
    by_contra h
    simp [padCoeffs, h] at hj⟩) ?_ ?_ ?_ ?_
  · intro j _ _
    exact Finset.mem_univ _
  · intro j₁ _ _ j₂ _ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j _ hj
    refine ⟨⟨j.val, by omega⟩, Finset.mem_univ _, ?_, by ext; rfl⟩
    simpa [padCoeffs, j.isLt] using hj
  · intro j _ hj
    have hlt : j.val < k₁ + 1 := by
      by_contra h
      simp [padCoeffs, h] at hj
    simp [padCoeffs, hlt]

private lemma padCoeffs_mem {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {U : Submodule ℝ E}
    {c : Fin (k₁ + 1) → E} (hc : ∀ j, c j ∈ U) (j : Fin (k₂ + 1)) :
    padCoeffs hk c j ∈ U := by
  dsimp only [padCoeffs]
  split_ifs with h
  · exact hc ⟨j.val, h⟩
  · exact U.zero_mem

/-- The discontinuous piecewise-polynomial time space
`\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`: functions `ℝ → E` whose restriction to each
half-open subinterval `I_n = [n * τ, (n + 1) * τ)` (`n < n_T`) is a `U`-valued polynomial of
degree at most `k`. -/
def discTimePolySubmodule (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E) (k : ℕ) :
    Submodule ℝ (ℝ → E) where
  carrier :=
    {v | ∀ n < n_T, ∃ c : Fin (k + 1) → E,
      (∀ j, c j ∈ U) ∧ ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t}
  zero_mem' := by
    intro n _
    refine ⟨0, fun _ ↦ U.zero_mem, fun t _ ↦ ?_⟩
    simp
  add_mem' := by
    intro v w hv hw n hn
    obtain ⟨cv, hcvU, hcv⟩ := hv n hn
    obtain ⟨cw, hcwU, hcw⟩ := hw n hn
    refine ⟨cv + cw, fun j ↦ U.add_mem (hcvU j) (hcwU j), fun t ht ↦ ?_⟩
    rw [Pi.add_apply, hcv t ht, hcw t ht, polyEvalVec_add]
  smul_mem' := by
    intro a v hv n hn
    obtain ⟨cv, hcvU, hcv⟩ := hv n hn
    refine ⟨a • cv, fun j ↦ U.smul_mem a (hcvU j), fun t ht ↦ ?_⟩
    rw [Pi.smul_apply, hcv t ht, polyEvalVec_smul]

lemma discTimePolySubmodule_def (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E) (k : ℕ) :
    (discTimePolySubmodule τ n_T U k : Set (ℝ → E)) =
      {v | ∀ n < n_T, ∃ c : Fin (k + 1) → E,
        (∀ j, c j ∈ U) ∧ ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t} := by rfl

@[grind =]
lemma mem_discTimePolySubmodule_iff {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ E} {k : ℕ} {v : ℝ → E} :
    v ∈ discTimePolySubmodule τ n_T U k ↔
      ∀ n < n_T, ∃ c : Fin (k + 1) → E,
        (∀ j, c j ∈ U) ∧ ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t := by rfl

/-- The continuous piecewise-polynomial time space
`\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`: functions `ℝ → E` whose restriction to each
closed subinterval `\overline{I}_n = [n * τ, (n + 1) * τ]` (`n < n_T`) is a `U`-valued
polynomial of degree at most `k`. Matching on closed subintervals enforces continuity across
interior time nodes `t_n`. -/
def ctsTimePolySubmodule (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E) (k : ℕ) :
    Submodule ℝ (ℝ → E) where
  carrier :=
    {v | ∀ n < n_T, ∃ c : Fin (k + 1) → E,
      (∀ j, c j ∈ U) ∧ ∀ t ∈ timeClosedSubinterval τ n, v t = polyEvalVec c t}
  zero_mem' := by
    intro n _
    refine ⟨0, fun _ ↦ U.zero_mem, fun t _ ↦ ?_⟩
    simp
  add_mem' := by
    intro v w hv hw n hn
    obtain ⟨cv, hcvU, hcv⟩ := hv n hn
    obtain ⟨cw, hcwU, hcw⟩ := hw n hn
    refine ⟨cv + cw, fun j ↦ U.add_mem (hcvU j) (hcwU j), fun t ht ↦ ?_⟩
    rw [Pi.add_apply, hcv t ht, hcw t ht, polyEvalVec_add]
  smul_mem' := by
    intro a v hv n hn
    obtain ⟨cv, hcvU, hcv⟩ := hv n hn
    refine ⟨a • cv, fun j ↦ U.smul_mem a (hcvU j), fun t ht ↦ ?_⟩
    rw [Pi.smul_apply, hcv t ht, polyEvalVec_smul]

lemma ctsTimePolySubmodule_def (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E) (k : ℕ) :
    (ctsTimePolySubmodule τ n_T U k : Set (ℝ → E)) =
      {v | ∀ n < n_T, ∃ c : Fin (k + 1) → E,
        (∀ j, c j ∈ U) ∧ ∀ t ∈ timeClosedSubinterval τ n, v t = polyEvalVec c t} := by rfl

@[grind =]
lemma mem_ctsTimePolySubmodule_iff {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ E} {k : ℕ} {v : ℝ → E} :
    v ∈ ctsTimePolySubmodule τ n_T U k ↔
      ∀ n < n_T, ∃ c : Fin (k + 1) → E,
        (∀ j, c j ∈ U) ∧ ∀ t ∈ timeClosedSubinterval τ n, v t = polyEvalVec c t := by rfl

/-- Every continuous piecewise-polynomial function in `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`
belongs to `\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`. -/
theorem ctsTimePolySubmodule_le_discTimePolySubmodule (τ : ℝ) (n_T : ℕ)
    (U : Submodule ℝ E) (k : ℕ) :
    ctsTimePolySubmodule τ n_T U k ≤ discTimePolySubmodule τ n_T U k := by
  intro v hv n hn
  obtain ⟨c, hcU, hc⟩ := hv n hn
  exact ⟨c, hcU, fun t ht ↦ hc t (timeSubinterval_subset_timeClosedSubinterval τ n ht)⟩

/-- Degree monotonicity of `\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`. -/
theorem discTimePolySubmodule_mono_degree (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    discTimePolySubmodule τ n_T U k₁ ≤ discTimePolySubmodule τ n_T U k₂ := by
  intro v hv n hn
  obtain ⟨c, hcU, hc⟩ := hv n hn
  refine ⟨padCoeffs hk c, padCoeffs_mem hk hcU, fun t ht ↦ ?_⟩
  rw [polyEvalVec_padCoeffs, hc t ht]

/-- Degree monotonicity of `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`. -/
theorem ctsTimePolySubmodule_mono_degree (τ : ℝ) (n_T : ℕ) (U : Submodule ℝ E)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ctsTimePolySubmodule τ n_T U k₁ ≤ ctsTimePolySubmodule τ n_T U k₂ := by
  intro v hv n hn
  obtain ⟨c, hcU, hc⟩ := hv n hn
  refine ⟨padCoeffs hk c, padCoeffs_mem hk hcU, fun t ht ↦ ?_⟩
  rw [polyEvalVec_padCoeffs, hc t ht]

/-- Spatial-submodule monotonicity of `\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`. -/
theorem discTimePolySubmodule_mono_submodule (τ : ℝ) (n_T : ℕ) {U₁ U₂ : Submodule ℝ E}
    (hU : U₁ ≤ U₂) (k : ℕ) :
    discTimePolySubmodule τ n_T U₁ k ≤ discTimePolySubmodule τ n_T U₂ k := by
  intro v hv n hn
  obtain ⟨c, hcU, hc⟩ := hv n hn
  exact ⟨c, fun j ↦ hU (hcU j), hc⟩

/-- Spatial-submodule monotonicity of `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`. -/
theorem ctsTimePolySubmodule_mono_submodule (τ : ℝ) (n_T : ℕ) {U₁ U₂ : Submodule ℝ E}
    (hU : U₁ ≤ U₂) (k : ℕ) :
    ctsTimePolySubmodule τ n_T U₁ k ≤ ctsTimePolySubmodule τ n_T U₂ k := by
  intro v hv n hn
  obtain ⟨c, hcU, hc⟩ := hv n hn
  exact ⟨c, fun j ↦ hU (hcU j), hc⟩

/-- Every constant `U`-valued function belongs to `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`. -/
theorem const_mem_ctsTimePolySubmodule (τ : ℝ) (n_T : ℕ) {U : Submodule ℝ E} (k : ℕ)
    {e : E} (he : e ∈ U) :
    (fun _ : ℝ ↦ e) ∈ ctsTimePolySubmodule τ n_T U k := by
  intro n _
  refine ⟨fun j ↦ if j = 0 then e else 0, fun j ↦ ?_, fun t _ ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact he
    · exact U.zero_mem
  · exact (polyEvalVec_const e t).symm

/-- Every constant `U`-valued function belongs to `\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`. -/
theorem const_mem_discTimePolySubmodule (τ : ℝ) (n_T : ℕ) {U : Submodule ℝ E} (k : ℕ)
    {e : E} (he : e ∈ U) :
    (fun _ : ℝ ↦ e) ∈ discTimePolySubmodule τ n_T U k :=
  ctsTimePolySubmodule_le_discTimePolySubmodule τ n_T U k
    (const_mem_ctsTimePolySubmodule τ n_T k he)

/-- Pointwise membership in `U` for any function in `\Pi_{\mathrm{disc}}^k(\mathcal{I}_\tau; U)`
on each subinterval `I_n` (`n < n_T`). -/
theorem mem_U_of_mem_discTimePolySubmodule {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ E} {k : ℕ}
    {v : ℝ → E} (hv : v ∈ discTimePolySubmodule τ n_T U k) {n : ℕ} (hn : n < n_T)
    {t : ℝ} (ht : t ∈ timeSubinterval τ n) : v t ∈ U := by
  obtain ⟨c, hcU, hc⟩ := hv n hn
  rw [hc t ht, polyEvalVec_apply]
  exact U.sum_mem fun j _ ↦ U.smul_mem _ (hcU j)

/-- Pointwise membership in `U` for any function in `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`
over the full time interval `[0, n_T * τ]` when `0 < τ` and `0 < n_T`. -/
theorem mem_U_of_mem_ctsTimePolySubmodule {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ} (hn_T : 0 < n_T)
    {U : Submodule ℝ E} {k : ℕ} {v : ℝ → E} (hv : v ∈ ctsTimePolySubmodule τ n_T U k)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (timeNode τ n_T)) : v t ∈ U := by
  obtain ⟨n, hn, htn⟩ := timeInterval_cover hτ hn_T ht
  obtain ⟨c, hcU, hc⟩ := hv n hn
  rw [hc t htn, polyEvalVec_apply]
  exact U.sum_mem fun j _ ↦ U.smul_mem _ (hcU j)

end TimePolySubmodules

section TimePolyContinuity

/-- Every function in `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)` with values in a real normed
space `E` is continuous on `[0, n_T * τ]` when `0 ≤ τ`. -/
theorem continuousOn_of_mem_ctsTimePolySubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℝ} (hτ : 0 ≤ τ) {n_T : ℕ} {U : Submodule ℝ E} {k : ℕ}
    {v : ℝ → E} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) :
    ContinuousOn v (Set.Icc 0 (timeNode τ n_T)) := by
  induction n_T with
  | zero =>
    rw [timeNode_zero, Set.Icc_self]
    exact continuousOn_singleton v 0
  | succ m ih =>
    have hv_m : v ∈ ctsTimePolySubmodule τ m U k :=
      fun n hn ↦ hv n (Nat.lt_succ_of_lt hn)
    have hcont_m : ContinuousOn v (Set.Icc 0 (timeNode τ m)) := ih hv_m
    obtain ⟨c, _, hc⟩ := hv m (Nat.lt_succ_self m)
    have hcont_last : ContinuousOn v (timeClosedSubinterval τ m) :=
      (continuous_polyEvalVec c).continuousOn.congr hc
    have hunion :
        Set.Icc 0 (timeNode τ m) ∪ timeClosedSubinterval τ m =
          Set.Icc 0 (timeNode τ (m + 1)) := by
      rw [timeClosedSubinterval_def]
      have h0m : 0 ≤ timeNode τ m := by
        simpa [timeNode_def] using mul_nonneg (Nat.cast_nonneg m) hτ
      exact Set.Icc_union_Icc_eq_Icc h0m (timeNode_le_succ hτ m)
    rw [← hunion]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).mpr ⟨hcont_m, hcont_last⟩

/-- Pointwise continuity on `[0, n_T * τ]` of `t ↦ v t x` for every function-space-valued
`v ∈ \Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)` when `0 ≤ τ`. -/
theorem continuousOn_apply_of_mem_ctsTimePolySubmodule {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {τ : ℝ} (hτ : 0 ≤ τ) {n_T : ℕ} {U : Submodule ℝ (α → F)} {k : ℕ}
    {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) (x : α) :
    ContinuousOn (fun t ↦ v t x) (Set.Icc 0 (timeNode τ n_T)) := by
  have hvx : (fun t ↦ v t x) ∈ ctsTimePolySubmodule τ n_T (⊤ : Submodule ℝ F) k := by
    intro n hn
    obtain ⟨c, _, hc⟩ := hv n hn
    refine ⟨fun j ↦ c j x, fun _ ↦ trivial, fun t ht ↦ ?_⟩
    simpa [polyEvalVec_apply] using congrFun (hc t ht) x
  exact continuousOn_of_mem_ctsTimePolySubmodule hτ hvx

end TimePolyContinuity

/-! ### Canonical Right-Hand Time Derivative -/

section RightTimeDeriv

variable {α F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical right-hand time derivative `(∂_t^+ v)(t, x) = derivWithin (fun s ↦ v s x) [t, ∞) t`
for function-space-valued paths `v : ℝ → α → F`. -/
noncomputable def rightTimeDeriv (v : ℝ → α → F) (t : ℝ) (x : α) : F :=
  derivWithin (fun s ↦ v s x) (Set.Ici t) t

lemma rightTimeDeriv_def (v : ℝ → α → F) :
    rightTimeDeriv v = fun t x ↦ derivWithin (fun s ↦ v s x) (Set.Ici t) t := by rfl

@[grind =]
lemma rightTimeDeriv_apply (v : ℝ → α → F) (t : ℝ) (x : α) :
    rightTimeDeriv v t x = derivWithin (fun s ↦ v s x) (Set.Ici t) t := by rfl

/-- Canonical right-hand time derivative `derivWithin v [t, ∞) t` for normed-space-valued paths
`v : ℝ → E`. -/
noncomputable def rightTimeDerivVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E) (t : ℝ) : E :=
  derivWithin v (Set.Ici t) t

lemma rightTimeDerivVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E) :
    rightTimeDerivVec v = fun t ↦ derivWithin v (Set.Ici t) t := by rfl

@[grind =]
lemma rightTimeDerivVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → E) (t : ℝ) :
    rightTimeDerivVec v t = derivWithin v (Set.Ici t) t := by rfl

/-- On any half-open subinterval `I_n = [t_n, t_{n+1})`, if `v` agrees on `I_n` with
`polyEvalVec c`, then `rightTimeDeriv v t = polyDerivEvalVec c t`. -/
theorem rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval {τ : ℝ} {n : ℕ} {k : ℕ}
    {v : ℝ → α → F} {c : Fin (k + 1) → α → F}
    (hc : ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t)
    {t : ℝ} (ht : t ∈ timeSubinterval τ n) :
    rightTimeDeriv v t = polyDerivEvalVec c t := by
  funext x
  rw [rightTimeDeriv_apply]
  have hpoly : HasDerivWithinAt (fun s ↦ polyEvalVec c s x) (polyDerivEvalVec c t x)
      (Set.Ici t) t :=
    (hasDerivAt_polyEvalVec_apply c t x).hasDerivWithinAt
  have hev : (fun s ↦ v s x) =ᶠ[𝓝[Set.Ici t] t] (fun s ↦ polyEvalVec c s x) := by
    filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
    exact congrFun (hc s ⟨le_trans ht.1 hs.1, hs.2⟩) x
  have hv_deriv : HasDerivWithinAt (fun s ↦ v s x) (polyDerivEvalVec c t x) (Set.Ici t) t :=
    hpoly.congr_of_eventuallyEq hev (congrFun (hc t ht) x)
  exact hv_deriv.derivWithin (uniqueDiffWithinAt_Ici t)

/-- Normed-space version: on `I_n`, if `v` agrees with `polyEvalVec c`, then
`rightTimeDerivVec v t = polyDerivEvalVec c t`. -/
theorem rightTimeDerivVec_eq_polyDerivEvalVec_of_mem_timeSubinterval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : ℝ} {n : ℕ} {k : ℕ}
    {v : ℝ → E} {c : Fin (k + 1) → E}
    (hc : ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t)
    {t : ℝ} (ht : t ∈ timeSubinterval τ n) :
    rightTimeDerivVec v t = polyDerivEvalVec c t := by
  rw [rightTimeDerivVec_apply]
  have hpoly : HasDerivWithinAt (polyEvalVec c) (polyDerivEvalVec c t) (Set.Ici t) t :=
    (hasDerivAt_polyEvalVec c t).hasDerivWithinAt
  have hev : v =ᶠ[𝓝[Set.Ici t] t] polyEvalVec c := by
    filter_upwards [Ico_mem_nhdsGE ht.2] with s hs
    exact hc s ⟨le_trans ht.1 hs.1, hs.2⟩
  have hv_deriv : HasDerivWithinAt v (polyDerivEvalVec c t) (Set.Ici t) t :=
    hpoly.congr_of_eventuallyEq hev (hc t ht)
  exact hv_deriv.derivWithin (uniqueDiffWithinAt_Ici t)

/-- For `k ≥ 1`, the right-hand time derivative maps `\Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`
into `\Pi_{\mathrm{disc}}^{k-1}(\mathcal{I}_\tau; U)`. -/
theorem rightTimeDeriv_mem_discTimePolySubmodule {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ (α → F)}
    {k : ℕ} (hk : 1 ≤ k) {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) :
    rightTimeDeriv v ∈ discTimePolySubmodule τ n_T U (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    intro n hn
    obtain ⟨c, hcU, hc⟩ := hv n hn
    refine ⟨polyDerivCoeffs c, fun j ↦ U.smul_mem _ (hcU j.succ), fun t ht ↦ ?_⟩
    rw [rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval
      (fun s hs ↦ hc s (timeSubinterval_subset_timeClosedSubinterval τ n hs)) ht,
      polyDerivEvalVec_eq_polyEvalVec_polyDerivCoeffs]

/-- On the open subinterval `(t_n, t_{n+1})`, any `v ∈ \Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)`
has two-sided pointwise derivative equal to `rightTimeDeriv v t x`. -/
theorem hasDerivAt_rightTimeDeriv_of_mem_Ioo {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ (α → F)} {k : ℕ}
    {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) {n : ℕ} (hn : n < n_T)
    {t : ℝ} (ht : t ∈ Set.Ioo (timeNode τ n) (timeNode τ (n + 1))) (x : α) :
    HasDerivAt (fun s ↦ v s x) (rightTimeDeriv v t x) t := by
  obtain ⟨c, _, hc⟩ := hv n hn
  have hsub : ∀ s ∈ timeSubinterval τ n, v s = polyEvalVec c s :=
    fun s hs ↦ hc s (timeSubinterval_subset_timeClosedSubinterval τ n hs)
  have hrt : rightTimeDeriv v t x = polyDerivEvalVec c t x :=
    congrFun (rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval hsub ⟨ht.1.le, ht.2⟩) x
  rw [hrt]
  have hev : (fun s ↦ v s x) =ᶠ[𝓝 t] (fun s ↦ polyEvalVec c s x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact congrFun (hc s ⟨hs.1.le, hs.2.le⟩) x
  exact (hasDerivAt_polyEvalVec_apply c t x).congr_of_eventuallyEq hev

/-- On the open subinterval `(t_n, t_{n+1})`, `rightTimeDeriv v t x` coincides with the standard
two-sided derivative `deriv (fun s ↦ v s x) t`. -/
theorem rightTimeDeriv_eq_deriv_of_mem_Ioo {τ : ℝ} {n_T : ℕ} {U : Submodule ℝ (α → F)} {k : ℕ}
    {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) {n : ℕ} (hn : n < n_T)
    {t : ℝ} (ht : t ∈ Set.Ioo (timeNode τ n) (timeNode τ (n + 1))) (x : α) :
    rightTimeDeriv v t x = deriv (fun s ↦ v s x) t :=
  (hasDerivAt_rightTimeDeriv_of_mem_Ioo hv hn ht x).deriv.symm

/-- Exact `HasDerivWithinAt` on the closed subinterval `[t_n, t_{n+1}]` for any
`v ∈ \Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)` matching `polyEvalVec c` on `[t_n, t_{n+1}]`. -/
theorem hasDerivWithinAt_of_mem_ctsTimePolySubmodule {τ : ℝ} {n : ℕ} {k : ℕ}
    {v : ℝ → α → F} {c : Fin (k + 1) → α → F}
    (hc : ∀ t ∈ timeClosedSubinterval τ n, v t = polyEvalVec c t)
    {t : ℝ} (ht : t ∈ timeClosedSubinterval τ n) (x : α) :
    HasDerivWithinAt (fun s ↦ v s x) (polyDerivEvalVec c t x) (timeClosedSubinterval τ n) t := by
  have hpoly : HasDerivWithinAt (fun s ↦ polyEvalVec c s x) (polyDerivEvalVec c t x)
      (timeClosedSubinterval τ n) t :=
    (hasDerivAt_polyEvalVec_apply c t x).hasDerivWithinAt
  exact hpoly.congr (fun s hs ↦ congrFun (hc s hs) x) (congrFun (hc t ht) x)

/-- Exact 1D fundamental theorem of calculus on each subinterval `[t_n, t_{n+1}]` for
`rightTimeDeriv v` when `v ∈ \Pi_{\mathrm{cts}}^k(\mathcal{I}_\tau; U)` and `F` is a Banach
space. -/
theorem intervalIntegral_rightTimeDeriv_of_mem_ctsTimePolySubmodule [CompleteSpace F]
    {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ} {U : Submodule ℝ (α → F)} {k : ℕ}
    {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U k) {n : ℕ} (hn : n < n_T) (x : α) :
    ∫ t in timeNode τ n..timeNode τ (n + 1), rightTimeDeriv v t x =
      v (timeNode τ (n + 1)) x - v (timeNode τ n) x := by
  obtain ⟨c, _, hc⟩ := hv n hn
  have hsub : ∀ t ∈ timeSubinterval τ n, v t = polyEvalVec c t :=
    fun t ht ↦ hc t (timeSubinterval_subset_timeClosedSubinterval τ n ht)
  have hle : timeNode τ n ≤ timeNode τ (n + 1) := timeNode_le_succ hτ.le n
  have hae : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (timeNode τ n) (timeNode τ (n + 1)) →
        rightTimeDeriv v t x = polyDerivEvalVec c t x := by
    have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ timeNode τ (n + 1) := by
      simp [MeasureTheory.ae_iff]
    filter_upwards [hne] with t htne htmem
    rw [Set.uIoc_of_le hle] at htmem
    have ht_sub : t ∈ timeSubinterval τ n := ⟨htmem.1.le, lt_of_le_of_ne htmem.2 htne⟩
    exact congrFun (rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval hsub ht_sub) x
  rw [intervalIntegral.integral_congr_ae hae]
  have hcont_deriv : Continuous (fun t ↦ polyDerivEvalVec c t x) := by
    have heq : (fun t ↦ polyDerivEvalVec c t x) = polyDerivEvalVec (fun j ↦ c j x) := by
      funext t
      simp [polyDerivEvalVec_apply]
    rw [heq]
    exact continuous_polyDerivEvalVec (fun j ↦ c j x)
  have hftc :
      ∫ t in timeNode τ n..timeNode τ (n + 1), polyDerivEvalVec c t x =
        polyEvalVec c (timeNode τ (n + 1)) x - polyEvalVec c (timeNode τ n) x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_polyEvalVec_apply c t x)
      (hcont_deriv.intervalIntegrable _ _)
  rw [hftc, ← congrFun (hc (timeNode τ (n + 1)) (right_mem_timeClosedSubinterval hτ.le n)) x,
    ← congrFun (hc (timeNode τ n) (left_mem_timeClosedSubinterval hτ.le n)) x]

end RightTimeDeriv

/-! ### Lowest-Order `k = 1` Affine and `k = 0` Piecewise-Constant Characterizations -/

section LowestOrder

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine interpolation on `[n * τ, (n + 1) * τ]` between endpoint values `g₀` and `g₁`. -/
noncomputable def affineInterp (τ : ℝ) (n : ℕ) (g₀ g₁ : E) (t : ℝ) : E :=
  ((timeNode τ (n + 1) - t) / τ) • g₀ + ((t - timeNode τ n) / τ) • g₁

lemma affineInterp_def (τ : ℝ) (n : ℕ) (g₀ g₁ : E) :
    affineInterp τ n g₀ g₁ =
      fun t ↦ ((timeNode τ (n + 1) - t) / τ) • g₀ + ((t - timeNode τ n) / τ) • g₁ := by rfl

lemma affineInterp_apply (τ : ℝ) (n : ℕ) (g₀ g₁ : E) (t : ℝ) :
    affineInterp τ n g₀ g₁ t =
      ((timeNode τ (n + 1) - t) / τ) • g₀ + ((t - timeNode τ n) / τ) • g₁ := by rfl

@[simp, grind =]
lemma affineInterp_left {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) (g₀ g₁ : E) :
    affineInterp τ n g₀ g₁ (timeNode τ n) = g₀ := by
  simp [affineInterp_apply, div_self hτ]

@[grind =]
lemma affineInterp_right {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) (g₀ g₁ : E) :
    affineInterp τ n g₀ g₁ (timeNode τ (n + 1)) = g₁ := by
  simp [affineInterp_apply, timeNode_succ, div_self hτ]

/-- On each closed subinterval `[t_n, t_{n+1}]`, a degree-`1` continuous piecewise-polynomial
function equals the affine interpolant of its endpoint values `v t_n` and `v t_{n+1}`. -/
theorem eq_affineInterp_of_mem_ctsTimePolySubmodule_one {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ}
    {U : Submodule ℝ E} {v : ℝ → E} (hv : v ∈ ctsTimePolySubmodule τ n_T U 1)
    {n : ℕ} (hn : n < n_T) {t : ℝ} (ht : t ∈ timeClosedSubinterval τ n) :
    v t = affineInterp τ n (v (timeNode τ n)) (v (timeNode τ (n + 1))) t := by
  obtain ⟨c, _, hc⟩ := hv n hn
  have hv0 : v (timeNode τ n) = c 0 + timeNode τ n • c 1 := by
    rw [hc (timeNode τ n) (left_mem_timeClosedSubinterval hτ.le n), polyEvalVec_one_deg]
  have hv1 : v (timeNode τ (n + 1)) = c 0 + timeNode τ (n + 1) • c 1 := by
    rw [hc (timeNode τ (n + 1)) (right_mem_timeClosedSubinterval hτ.le n), polyEvalVec_one_deg]
  have hvt : v t = c 0 + t • c 1 := by
    rw [hc t ht, polyEvalVec_one_deg]
  rw [hvt, affineInterp_apply, hv0, hv1, smul_add, smul_add, smul_smul, smul_smul]
  have hsum1 : (timeNode τ (n + 1) - t) / τ + (t - timeNode τ n) / τ = 1 := by
    rw [← add_div]
    have hnum : (timeNode τ (n + 1) - t) + (t - timeNode τ n) = τ := by
      rw [timeNode_succ]
      ring
    rw [hnum, div_self hτ.ne']
  have hsum2 :
      (timeNode τ (n + 1) - t) / τ * timeNode τ n +
        (t - timeNode τ n) / τ * timeNode τ (n + 1) = t := by
    have hτne : τ ≠ 0 := hτ.ne'
    rw [timeNode_succ]
    field_simp [hτne]
    ring
  calc
    c 0 + t • c 1
      = (1 : ℝ) • c 0 + t • c 1 := by simp
    _ = ((timeNode τ (n + 1) - t) / τ + (t - timeNode τ n) / τ) • c 0 +
          ((timeNode τ (n + 1) - t) / τ * timeNode τ n +
            (t - timeNode τ n) / τ * timeNode τ (n + 1)) • c 1 := by
        rw [hsum1, hsum2]
    _ = (((timeNode τ (n + 1) - t) / τ) • c 0 +
          ((timeNode τ (n + 1) - t) / τ * timeNode τ n) • c 1) +
        (((t - timeNode τ n) / τ) • c 0 +
          ((t - timeNode τ n) / τ * timeNode τ (n + 1)) • c 1) := by
        rw [add_smul, add_smul]
        abel

/-- Midpoint value of a degree-`1` continuous piecewise-polynomial function on `[t_n, t_{n+1}]`. -/
theorem midpoint_eq_of_mem_ctsTimePolySubmodule_one {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ}
    {U : Submodule ℝ E} {v : ℝ → E} (hv : v ∈ ctsTimePolySubmodule τ n_T U 1)
    {n : ℕ} (hn : n < n_T) :
    v ((timeNode τ n + timeNode τ (n + 1)) / 2) =
      (1 / 2 : ℝ) • v (timeNode τ n) + (1 / 2 : ℝ) • v (timeNode τ (n + 1)) := by
  have hmid : (timeNode τ n + timeNode τ (n + 1)) / 2 ∈ timeClosedSubinterval τ n := by
    rw [mem_timeClosedSubinterval_iff]
    have hle := timeNode_le_succ hτ.le n
    constructor <;> linarith
  rw [eq_affineInterp_of_mem_ctsTimePolySubmodule_one hτ hv hn hmid, affineInterp_apply]
  have h1 : (timeNode τ (n + 1) - (timeNode τ n + timeNode τ (n + 1)) / 2) / τ = 1 / 2 := by
    have hτne : τ ≠ 0 := hτ.ne'
    rw [timeNode_succ]
    field_simp [hτne]
    ring
  have h2 : ((timeNode τ n + timeNode τ (n + 1)) / 2 - timeNode τ n) / τ = 1 / 2 := by
    have hτne : τ ≠ 0 := hτ.ne'
    rw [timeNode_succ]
    field_simp [hτne]
    ring
  rw [h1, h2]

/-- On each half-open subinterval `I_n = [t_n, t_{n+1})`, the right-hand time derivative of any
`v ∈ \Pi_{\mathrm{cts}}^1(\mathcal{I}_\tau; U)` equals the constant forward difference quotient
`τ⁻¹ • (v t_{n+1} - v t_n)`. -/
theorem rightTimeDeriv_of_mem_ctsTimePolySubmodule_one {α F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {τ : ℝ} (hτ : 0 < τ) {n_T : ℕ} {U : Submodule ℝ (α → F)}
    {v : ℝ → α → F} (hv : v ∈ ctsTimePolySubmodule τ n_T U 1) {n : ℕ} (hn : n < n_T)
    {t : ℝ} (ht : t ∈ timeSubinterval τ n) (x : α) :
    rightTimeDeriv v t x = τ⁻¹ • (v (timeNode τ (n + 1)) x - v (timeNode τ n) x) := by
  obtain ⟨c, _, hc⟩ := hv n hn
  have hsub : ∀ s ∈ timeSubinterval τ n, v s = polyEvalVec c s :=
    fun s hs ↦ hc s (timeSubinterval_subset_timeClosedSubinterval τ n hs)
  have hrt : rightTimeDeriv v t x = c 1 x := by
    rw [congrFun (rightTimeDeriv_eq_polyDerivEvalVec_of_mem_timeSubinterval hsub ht) x,
      polyDerivEvalVec_one_deg]
  have hv0 : v (timeNode τ n) x = c 0 x + timeNode τ n • c 1 x := by
    simpa [polyEvalVec_one_deg] using
      congrFun (hc (timeNode τ n) (left_mem_timeClosedSubinterval hτ.le n)) x
  have hv1 : v (timeNode τ (n + 1)) x = c 0 x + timeNode τ (n + 1) • c 1 x := by
    simpa [polyEvalVec_one_deg] using
      congrFun (hc (timeNode τ (n + 1)) (right_mem_timeClosedSubinterval hτ.le n)) x
  rw [hrt, hv1, hv0]
  have hdiff :
      (c 0 x + timeNode τ (n + 1) • c 1 x) - (c 0 x + timeNode τ n • c 1 x) =
        τ • c 1 x := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, timeNode_sub]
  rw [hdiff, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]

/-- Every function `w ∈ \Pi_{\mathrm{disc}}^0(\mathcal{I}_\tau; U)` is constant on each
half-open subinterval `I_n` (`n < n_T`), equal to its left-endpoint value `w (timeNode τ n)`. -/
theorem eq_const_on_timeSubinterval_of_mem_discTimePolySubmodule_zero {τ : ℝ} (hτ : 0 < τ)
    {n_T : ℕ} {U : Submodule ℝ E} {w : ℝ → E} (hw : w ∈ discTimePolySubmodule τ n_T U 0)
    {n : ℕ} (hn : n < n_T) {t : ℝ} (ht : t ∈ timeSubinterval τ n) :
    w t = w (timeNode τ n) := by
  obtain ⟨c, _, hc⟩ := hw n hn
  rw [hc t ht, hc (timeNode τ n) (left_mem_timeSubinterval hτ n),
    polyEvalVec_zero_deg, polyEvalVec_zero_deg]

/-- Exact integral of the linear affine weight `(t - t_n) / τ` over `[t_n, t_{n+1}]`. -/
theorem intervalIntegral_affineWeight {τ : ℝ} (hτ : τ ≠ 0) (n : ℕ) :
    ∫ t in timeNode τ n..timeNode τ (n + 1), (t - timeNode τ n) / τ = τ / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (timeNode τ n) (timeNode τ (n + 1)),
      HasDerivAt (fun s : ℝ ↦ (s - timeNode τ n) ^ 2 / (2 * τ)) ((t - timeNode τ n) / τ) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s - timeNode τ n) 1 t := (hasDerivAt_id t).sub_const _
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - timeNode τ n) ^ 2) (2 * (t - timeNode τ n)) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (t - timeNode τ n)) (t - timeNode τ n) := by
        simpa [pow_one] using hasDerivAt_pow 2 (t - timeNode τ n)
      simpa [Function.comp_def] using hpow.comp t h1
    have h3 := h2.div_const (2 * τ)
    have heq : 2 * (t - timeNode τ n) / (2 * τ) = (t - timeNode τ n) / τ := by
      field_simp [hτ]
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t - timeNode τ n) / τ) MeasureTheory.volume
      (timeNode τ n) (timeNode τ (n + 1)) :=
    ((continuous_id.sub continuous_const).div_const τ).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [timeNode_sub, sub_self]
  field_simp [hτ]
  ring

end LowestOrder

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Explicit piecewise-linear hat function on `[0, 2]` with step `τ = 1`, taking values `0` at
`t = 0`, `1` at `t = 1`, and `0` at `t = 2`, represented as a function `ℝ → Unit → ℝ`. -/
noncomputable def unitHatTimeFn (t : ℝ) (_ : Unit) : ℝ :=
  if t ≤ 1 then t else 2 - t

lemma unitHatTimeFn_def :
    unitHatTimeFn = fun t _ ↦ if t ≤ 1 then t else 2 - t := by rfl

lemma unitHatTimeFn_apply (t : ℝ) (u : Unit) :
    unitHatTimeFn t u = if t ≤ 1 then t else 2 - t := by rfl

/-- The piecewise-linear hat function `unitHatTimeFn` belongs to
`\Pi_{\mathrm{cts}}^1(\mathcal{I}_1; \top)` on `[0, 2]` (`τ = 1, n_T = 2`). -/
theorem unitHatTimeFn_mem_ctsTimePolySubmodule_one :
    unitHatTimeFn ∈ ctsTimePolySubmodule 1 2 (⊤ : Submodule ℝ (Unit → ℝ)) 1 := by
  intro n hn
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · refine ⟨![fun _ ↦ 0, fun _ ↦ 1], fun _ ↦ trivial, fun t ht ↦ ?_⟩
    funext u
    rw [mem_timeClosedSubinterval_iff] at ht
    simp only [timeNode_zero, timeNode_succ, zero_add] at ht
    rw [unitHatTimeFn_apply, polyEvalVec_one_deg]
    simp [ht.2]
  · refine ⟨![fun _ ↦ 2, fun _ ↦ -1], fun _ ↦ trivial, fun t ht ↦ ?_⟩
    funext u
    rw [mem_timeClosedSubinterval_iff] at ht
    simp only [timeNode_succ, timeNode_zero, zero_add] at ht
    rw [unitHatTimeFn_apply, polyEvalVec_one_deg]
    by_cases ht1 : t ≤ 1
    · have hteq : t = 1 := le_antisymm ht1 ht.1
      subst hteq
      simp
      norm_num
    · simp [ht1]
      ring

/-- `unitHatTimeFn` is not piecewise-constant: it does not belong to
`\Pi_{\mathrm{cts}}^0(\mathcal{I}_1; \top)`. -/
theorem unitHatTimeFn_not_mem_ctsTimePolySubmodule_zero :
    unitHatTimeFn ∉ ctsTimePolySubmodule 1 2 (⊤ : Submodule ℝ (Unit → ℝ)) 0 := by
  intro hmem
  obtain ⟨c, _, hc⟩ := hmem 0 (by omega)
  have h0 : unitHatTimeFn 0 () = c 0 () := by
    have hmem0 : (0 : ℝ) ∈ timeClosedSubinterval 1 0 := by
      simp [mem_timeClosedSubinterval_iff]
    simpa [polyEvalVec_zero_deg] using congrFun (hc 0 hmem0) ()
  have h1 : unitHatTimeFn 1 () = c 0 () := by
    have hmem1 : (1 : ℝ) ∈ timeClosedSubinterval 1 0 := by
      simp [mem_timeClosedSubinterval_iff]
    simpa [polyEvalVec_zero_deg] using congrFun (hc 1 hmem1) ()
  have h01 : unitHatTimeFn 0 () = unitHatTimeFn 1 () := h0.trans h1.symm
  norm_num [unitHatTimeFn_apply] at h01

/-- The right-hand time derivative of `unitHatTimeFn` belongs to
`\Pi_{\mathrm{disc}}^0(\mathcal{I}_1; \top)`. -/
theorem rightTimeDeriv_unitHatTimeFn_mem_discTimePolySubmodule_zero :
    rightTimeDeriv unitHatTimeFn ∈ discTimePolySubmodule 1 2 (⊤ : Submodule ℝ (Unit → ℝ)) 0 :=
  rightTimeDeriv_mem_discTimePolySubmodule le_rfl unitHatTimeFn_mem_ctsTimePolySubmodule_one

/-- The right-hand time derivative of `unitHatTimeFn` jumps from `+1` on `[0, 1)` to `-1` on
`[1, 2)`, hence does not belong to `\Pi_{\mathrm{cts}}^0(\mathcal{I}_1; \top)`. -/
theorem rightTimeDeriv_unitHatTimeFn_not_mem_ctsTimePolySubmodule_zero :
    rightTimeDeriv unitHatTimeFn ∉ ctsTimePolySubmodule 1 2 (⊤ : Submodule ℝ (Unit → ℝ)) 0 := by
  intro hmem
  obtain ⟨c, _, hc⟩ := hmem 0 (by omega)
  have h0 : rightTimeDeriv unitHatTimeFn 0 () = 1 := by
    have ht0 : (0 : ℝ) ∈ timeSubinterval 1 0 := by
      simp [mem_timeSubinterval_iff]
    rw [rightTimeDeriv_of_mem_ctsTimePolySubmodule_one zero_lt_one
      unitHatTimeFn_mem_ctsTimePolySubmodule_one (by omega) ht0 ()]
    norm_num [unitHatTimeFn_apply]
  have h1 : rightTimeDeriv unitHatTimeFn 1 () = -1 := by
    have ht1 : (1 : ℝ) ∈ timeSubinterval 1 1 := by
      simp [mem_timeSubinterval_iff]
    rw [rightTimeDeriv_of_mem_ctsTimePolySubmodule_one zero_lt_one
      unitHatTimeFn_mem_ctsTimePolySubmodule_one (by omega) ht1 ()]
    norm_num [unitHatTimeFn_apply]
  have hc0 : rightTimeDeriv unitHatTimeFn 0 () = c 0 () := by
    have hmem0 : (0 : ℝ) ∈ timeClosedSubinterval 1 0 := by
      simp [mem_timeClosedSubinterval_iff]
    simpa [polyEvalVec_zero_deg] using congrFun (hc 0 hmem0) ()
  have hc1 : rightTimeDeriv unitHatTimeFn 1 () = c 0 () := by
    have hmem1 : (1 : ℝ) ∈ timeClosedSubinterval 1 0 := by
      simp [mem_timeClosedSubinterval_iff]
    simpa [polyEvalVec_zero_deg] using congrFun (hc 1 hmem1) ()
  linarith

end Witnesses

end PaperLib.NumericalAnalysis.SpaceTimePetrovGalerkin
