module

public import PaperLib.LinearAlgebra.Matrix.EigenMultiplicity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discrete Matrix Power Trichotomy and Semisimple Unit-Circle Stability

This module develops the spectral multiplicity bridge and discrete-time power asymptotics of finite
real matrices `M : Matrix n n ℝ` via their complexified characteristic polynomial and generalized
eigenspace decomposition using standard Lean axioms, building on
`PaperLib.LinearAlgebra.Matrix.EigenMultiplicity`.

## Main declarations

* **Floquet multipliers and multiplicities**: `Matrix.complexCharpoly`,
  `Matrix.complexCharpoly_eq_map`, `Matrix.IsFloquetMultiplier`, `Matrix.isFloquetMultiplier_iff`,
  `Matrix.isFloquetMultiplier_iff_isEigenvalue_map`, `Matrix.isFloquetMultiplier_iff_hasEigenvalue`,
  `Matrix.algMultiplicity_map_pos_iff`, `Matrix.geomMultiplicity_map_pos_iff`,
  `Matrix.finrank_maxGenEigenspace_eq_algMultiplicity_map`,
  `Matrix.geomMultiplicity_map_eq_algMultiplicity_map_iff_maxGenEigenspace_eq`.
* **Spectral contraction and semisimple unit-disk stability**:
  `Matrix.exists_pow_mulVec_bound_of_norm_lt_one`, `Matrix.exists_pow_opNorm_bound_of_norm_lt_one`,
  `Matrix.exists_pow_mulVec_bound_of_semisimple_unit`,
  `Matrix.exists_pow_opNorm_bound_of_semisimple_unit`.
* **Instability and trichotomy**: `Matrix.exists_linear_growth_of_lt_algMultiplicity_unit`,
  `Matrix.exists_unbounded_of_one_lt_norm_multiplier`, `Matrix.matrix_power_trichotomy`.
* **Planar `Fin 2` bridge and witnesses**: `Matrix.complexCharpoly_fin_two`,
  `Matrix.isFloquetMultiplier_fin_two_iff`, `Matrix.floquetContractionTwo`,
  `Matrix.floquetRotationTwo`, `Matrix.floquetJordanTwo`, `Matrix.floquetHyperbolicTwo`, and their
  `_spec` theorems.
-/

public section

open Filter Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

/-! ### Section 1: Complexified Characteristic Polynomial, Floquet Multipliers, Multiplicities -/

section SpectralMultiplicity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complexified characteristic polynomial $\chi_{M_{\mathbb{C}}} \in \mathbb{C}[X]$ of a real
square matrix $M \in M_n(\mathbb{R})$. -/
noncomputable def complexCharpoly (M : Matrix n n ℝ) : Polynomial ℂ :=
  (M.map (algebraMap ℝ ℂ)).charpoly

/-- Definitional unfolding of `Matrix.complexCharpoly`. -/
theorem complexCharpoly_def (M : Matrix n n ℝ) :
    M.complexCharpoly = (M.map (algebraMap ℝ ℂ)).charpoly := by rfl

/-- `Matrix.complexCharpoly` coincides with mapping the real characteristic polynomial `M.charpoly`
along `algebraMap ℝ ℂ`. -/
@[simp, grind =] theorem complexCharpoly_eq_map (M : Matrix n n ℝ) :
    M.complexCharpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
  rw [complexCharpoly_def, Matrix.charpoly_map]

/-- `Matrix.complexCharpoly` is monic. -/
theorem complexCharpoly_monic (M : Matrix n n ℝ) : M.complexCharpoly.Monic :=
  Matrix.charpoly_monic _

/-- The degree `natDegree` of `Matrix.complexCharpoly` equals `Fintype.card n`. -/
theorem complexCharpoly_natDegree (M : Matrix n n ℝ) :
    M.complexCharpoly.natDegree = Fintype.card n :=
  Matrix.charpoly_natDegree_eq_dim _

/-- A complex scalar $\mu \in \mathbb{C}$ is a *Floquet multiplier* (complex eigenvalue) of a real
matrix $M \in M_n(\mathbb{R})$ if $\mu$ is a root of `M.complexCharpoly`. -/
def IsFloquetMultiplier (M : Matrix n n ℝ) (μ : ℂ) : Prop :=
  M.complexCharpoly.IsRoot μ

/-- Definitional unfolding of `Matrix.IsFloquetMultiplier`. -/
theorem isFloquetMultiplier_def (M : Matrix n n ℝ) (μ : ℂ) :
    M.IsFloquetMultiplier μ = M.complexCharpoly.IsRoot μ := by rfl

/-- Characterization of `Matrix.IsFloquetMultiplier` as a root of `M.complexCharpoly`. -/
@[simp, grind =] theorem isFloquetMultiplier_iff {M : Matrix n n ℝ} {μ : ℂ} :
    M.IsFloquetMultiplier μ ↔ M.complexCharpoly.IsRoot μ := by rfl

/-- Characterization of `Matrix.IsFloquetMultiplier` via `Polynomial.aeval μ M.charpoly = 0`. -/
theorem isFloquetMultiplier_iff_aeval_charpoly {M : Matrix n n ℝ} {μ : ℂ} :
    M.IsFloquetMultiplier μ ↔ Polynomial.aeval μ M.charpoly = 0 := by
  rw [isFloquetMultiplier_iff, complexCharpoly_eq_map, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap]

/-- Equivalence between `M.IsFloquetMultiplier μ` and `μ` being an eigenvalue of the complexified
matrix `M.map (algebraMap ℝ ℂ)` in the sense of `Matrix.IsEigenvalue`. -/
theorem isFloquetMultiplier_iff_isEigenvalue_map (M : Matrix n n ℝ) (μ : ℂ) :
    M.IsFloquetMultiplier μ ↔ (M.map (algebraMap ℝ ℂ)).IsEigenvalue μ := by
  rw [isFloquetMultiplier_iff, complexCharpoly_def, Matrix.isEigenvalue_iff_isRoot_charpoly]

/-- Equivalence between `M.IsFloquetMultiplier μ` and `μ` being an eigenvalue of the complexified
linear endomorphism `Matrix.toLin' (M.map (algebraMap ℝ ℂ))`. -/
theorem isFloquetMultiplier_iff_hasEigenvalue (M : Matrix n n ℝ) (μ : ℂ) :
    M.IsFloquetMultiplier μ ↔
      Module.End.HasEigenvalue (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ := by
  rw [isFloquetMultiplier_iff_isEigenvalue_map, Matrix.isEigenvalue_iff_hasEigenvalue]
  rfl

/-- Complex conjugation symmetry of Floquet multipliers of a real matrix `M`. -/
theorem isFloquetMultiplier_star_iff (M : Matrix n n ℝ) (μ : ℂ) :
    M.IsFloquetMultiplier (star μ) ↔ M.IsFloquetMultiplier μ := by
  rw [isFloquetMultiplier_iff_aeval_charpoly, isFloquetMultiplier_iff_aeval_charpoly]
  have hconj : Polynomial.aeval (star μ) M.charpoly = star (Polynomial.aeval μ M.charpoly) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; simp
    have h := (Polynomial.hom_eval₂ M.charpoly (algebraMap ℝ ℂ) (starRingEnd ℂ) μ).symm
    rwa [hcomp] at h
  rw [hconj, star_eq_zero]

/-- On a nonempty index type `n`, every real matrix `M : Matrix n n ℝ` possesses at least one
Floquet multiplier. -/
theorem exists_isFloquetMultiplier [Nonempty n] (M : Matrix n n ℝ) :
    ∃ μ : ℂ, M.IsFloquetMultiplier μ := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (M.map (algebraMap ℝ ℂ)))
  exact ⟨μ, (M.isFloquetMultiplier_iff_hasEigenvalue μ).mpr hμ⟩

/-- On an empty index type `n`, a matrix `M : Matrix n n ℝ` has no Floquet multipliers. -/
theorem not_isFloquetMultiplier_of_isEmpty [IsEmpty n] (M : Matrix n n ℝ) (μ : ℂ) :
    ¬ M.IsFloquetMultiplier μ := by
  rw [M.isFloquetMultiplier_iff_hasEigenvalue, Module.End.hasEigenvalue_iff]
  exact not_not.mpr Submodule.eq_bot_of_subsingleton

/-- A complex scalar $\mu$ is a Floquet multiplier of $M$ if and only if its algebraic multiplicity
for `M.map (algebraMap ℝ ℂ)` is strictly positive. -/
theorem algMultiplicity_map_pos_iff (M : Matrix n n ℝ) (μ : ℂ) :
    0 < (M.map (algebraMap ℝ ℂ)).algMultiplicity μ ↔ M.IsFloquetMultiplier μ := by
  rw [Matrix.algMultiplicity_def, isFloquetMultiplier_iff, complexCharpoly_def,
    Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]

/-- `(M.map (algebraMap ℝ ℂ)).algMultiplicity μ = 0` if and only if `μ` is not a Floquet
multiplier of `M`. -/
theorem algMultiplicity_map_eq_zero_iff (M : Matrix n n ℝ) (μ : ℂ) :
    (M.map (algebraMap ℝ ℂ)).algMultiplicity μ = 0 ↔ ¬ M.IsFloquetMultiplier μ := by
  rw [← M.algMultiplicity_map_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- A complex scalar $\mu$ is a Floquet multiplier of $M$ if and only if its geometric multiplicity
for `M.map (algebraMap ℝ ℂ)` is strictly positive. -/
theorem geomMultiplicity_map_pos_iff (M : Matrix n n ℝ) (μ : ℂ) :
    0 < (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ ↔ M.IsFloquetMultiplier μ := by
  rw [Matrix.geomMultiplicity_pos_iff_isEigenvalue, isFloquetMultiplier_iff_isEigenvalue_map]

/-- `(M.map (algebraMap ℝ ℂ)).geomMultiplicity μ = 0` if and only if `μ` is not a Floquet
multiplier of `M`. -/
theorem geomMultiplicity_map_eq_zero_iff (M : Matrix n n ℝ) (μ : ℂ) :
    (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ = 0 ↔ ¬ M.IsFloquetMultiplier μ := by
  rw [← M.geomMultiplicity_map_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- The complex dimension of the maximal generalized $\mu$-eigenspace of
`Matrix.toLin' (M.map (algebraMap ℝ ℂ))` equals the algebraic multiplicity
`(M.map (algebraMap ℝ ℂ)).algMultiplicity μ`. -/
theorem finrank_maxGenEigenspace_eq_algMultiplicity_map (M : Matrix n n ℝ) (μ : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ) =
      (M.map (algebraMap ℝ ℂ)).algMultiplicity μ := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', Matrix.algMultiplicity_def]

/-- **Algebraic–geometric multiplicity equality criterion.** For any real matrix
$M \in M_n(\mathbb{R})$ and $\mu \in \mathbb{C}$, equality of geometric and algebraic
multiplicities for `M.map (algebraMap ℝ ℂ)` holds if and only if the maximal generalized
$\mu$-eigenspace of `Matrix.toLin' (M.map (algebraMap ℝ ℂ))` coincides with its
$\mu$-eigenspace. -/
theorem geomMultiplicity_map_eq_algMultiplicity_map_iff_maxGenEigenspace_eq
    (M : Matrix n n ℝ) (μ : ℂ) :
    (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
        (M.map (algebraMap ℝ ℂ)).algMultiplicity μ ↔
      Module.End.maxGenEigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ =
        Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ := by
  rw [Matrix.geomMultiplicity_def, ← M.finrank_maxGenEigenspace_eq_algMultiplicity_map]
  change Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ) =
      Module.finrank ℂ (Module.End.maxGenEigenspace (Matrix.toLin' (M.map (algebraMap ℝ ℂ))) μ) ↔
    _
  constructor
  · intro hdim
    exact (Submodule.eq_of_le_of_finrank_eq Module.End.eigenspace_le_maxGenEigenspace hdim).symm
  · intro heq
    rw [heq]

end SpectralMultiplicity

/-! ### Section 2: Generalized Eigenspace Decomposition and Complex-Real Trajectory Bridge -/

section GeneralizedEigenspaceHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable abbrev complexEnd (M : Matrix n n ℝ) : Module.End ℂ (n → ℂ) :=
  Matrix.toLin' (M.map (algebraMap ℝ ℂ))

private lemma complexEnd_pow_apply (M : Matrix n n ℝ) (k : ℕ) (v : n → ℂ) :
    ((complexEnd M) ^ k) v = ((M ^ k).map (algebraMap ℝ ℂ)) *ᵥ v := by
  have hmap : (M.map (algebraMap ℝ ℂ)) ^ k = (M ^ k).map (algebraMap ℝ ℂ) :=
    (Matrix.map_pow M (algebraMap ℝ ℂ) k).symm
  rw [← Matrix.toLin'_pow, hmap, Matrix.toLin'_apply]

private lemma complexEnd_pow_ofReal (M : Matrix n n ℝ) (k : ℕ) (x : n → ℝ) :
    ((complexEnd M) ^ k) (fun i ↦ (x i : ℂ)) = fun i ↦ (((M ^ k) *ᵥ x) i : ℂ) := by
  rw [complexEnd_pow_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
    Complex.ofReal_sum, Complex.ofReal_mul]

private lemma norm_ofReal_vec {m : Type*} [Fintype m] (x : m → ℝ) :
    ‖(fun i : m ↦ (x i : ℂ))‖ = ‖x‖ := by
  simp only [Pi.norm_def, Complex.nnNorm_real]

private lemma complexEnd_pow_re_add_I_im (M : Matrix n n ℝ) (k : ℕ) (w : n → ℂ) :
    ((complexEnd M) ^ k) w =
      (fun i ↦ (((M ^ k) *ᵥ fun j ↦ (w j).re) i : ℂ)) +
        Complex.I • (fun i ↦ (((M ^ k) *ᵥ fun j ↦ (w j).im) i : ℂ)) := by
  have hw : w = (fun j ↦ ((w j).re : ℂ)) + Complex.I • (fun j ↦ ((w j).im : ℂ)) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (w j)).symm
  conv_lhs => rw [hw]
  rw [map_add, map_smul, complexEnd_pow_ofReal, complexEnd_pow_ofReal]

/-- Binomial-nilpotent expansion of `(f ^ k) v` on the maximal generalized `μ`-eigenspace. -/
private lemma pow_apply_mem_maxGenEigenspace (M : Matrix n n ℝ) (μ : ℂ) {v : n → ℂ}
    (hv : v ∈ (complexEnd M).maxGenEigenspace μ) (k : ℕ) :
    ((complexEnd M) ^ k) v =
      ∑ j ∈ Finset.range (min (k + 1) (Fintype.card n + 1)),
        (k.choose j : ℂ) • μ ^ (k - j) • (((complexEnd M - μ • 1) ^ j) v) := by
  let f := complexEnd M
  let N : Module.End ℂ (n → ℂ) := f - μ • 1
  have hfin : Module.finrank ℂ (n → ℂ) = Fintype.card n := Module.finrank_pi ℂ
  have hv_card : (N ^ Fintype.card n) v = 0 := by
    have hmem : v ∈ f.genEigenspace μ (Module.finrank ℂ (n → ℂ)) := by
      rwa [← f.maxGenEigenspace_eq_genEigenspace_finrank μ]
    rw [hfin, Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hmem
    exact hmem
  have hf_eq : f = N + μ • 1 := by simp [N]
  have hcomm : Commute N (μ • (1 : Module.End ℂ (n → ℂ))) :=
    (Commute.one_right N).smul_right μ
  have hexp : f ^ k = ∑ j ∈ Finset.range (k + 1), N ^ j * (μ • 1) ^ (k - j) * (k.choose j) := by
    rw [hf_eq]
    exact hcomm.add_pow k
  have happly : (f ^ k) v =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) • μ ^ (k - j) • ((N ^ j) v) := by
    rw [hexp, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (N ^ j * (μ • (1 : Module.End ℂ (n → ℂ))) ^ (k - j) * (k.choose j)) =
        (k.choose j : ℂ) • (μ ^ (k - j) • (N ^ j)) := by
      have hc : (k.choose j : Module.End ℂ (n → ℂ)) = (k.choose j : ℂ) • 1 := by
        rw [← map_natCast (algebraMap ℂ (Module.End ℂ (n → ℂ))) (k.choose j),
          Algebra.algebraMap_eq_smul_one]
      rw [smul_pow, one_pow, hc, mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_comm]
    rw [hterm, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [happly]
  have hsub : Finset.range (min (k + 1) (Fintype.card n + 1)) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (min_le_left _ _)
  refine (Finset.sum_subset hsub fun j hj hnot ↦ ?_).symm
  rw [Finset.mem_range] at hj hnot
  have hge : Fintype.card n ≤ j := by omega
  have hNj : (N ^ j) v = 0 := by
    rw [← Nat.sub_add_cancel hge, pow_add, mul_apply_eq_comp, hv_card, map_zero]
  simp [hNj]

/-- Polynomial-geometric decay bound on a single generalized eigenspace with `‖μ‖ < γ`. -/
private lemma exists_bound_on_maxGenEigenspace_of_lt (M : Matrix n n ℝ) (μ : ℂ) {γ : ℝ}
    (hγ_pos : 0 < γ) (hμ : ‖μ‖ < γ) :
    ∃ B > 0, ∀ (k : ℕ) (v : n → ℂ), v ∈ (complexEnd M).maxGenEigenspace μ →
      ‖((complexEnd M) ^ k) v‖ ≤ B * γ ^ k * ‖v‖ := by
  let f := complexEnd M
  let N : Module.End ℂ (n → ℂ) := f - μ • 1
  let NL : (n → ℂ) →L[ℂ] (n → ℂ) := LinearMap.toContinuousLinearMap N
  have hNL_pow : ∀ (j : ℕ) (v : n → ℂ), ‖(N ^ j) v‖ ≤ ‖NL‖ ^ j * ‖v‖ := by
    intro j v
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      calc
        ‖N ((N ^ j) v)‖ = ‖NL ((N ^ j) v)‖ := rfl
        _ ≤ ‖NL‖ * ‖(N ^ j) v‖ := ContinuousLinearMap.le_opNorm NL _
        _ ≤ ‖NL‖ * (‖NL‖ ^ j * ‖v‖) := by gcongr
        _ = ‖NL‖ ^ (j + 1) * ‖v‖ := by rw [pow_succ', mul_assoc]
  have hterm_bdd : ∀ j : ℕ, ∃ Mj > 0, ∀ k : ℕ, j ≤ k →
      (k.choose j : ℝ) * ‖μ‖ ^ (k - j) ≤ Mj * γ ^ k := by
    intro j
    let r : ℝ := ‖μ‖ / γ
    have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg μ) hγ_pos.le
    have hr_lt : r < 1 := (div_lt_one hγ_pos).mpr hμ
    have htend : Tendsto (fun m : ℕ ↦ ((m + j : ℕ) ^ j : ℝ) * r ^ m) atTop (𝓝 0) := by
      by_cases hr0 : r = 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : m ≠ 0 := by omega
        simp [hr0, zero_pow hm0]
      · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
        have hshift := (tendsto_pow_const_mul_const_pow_of_lt_one j hr_nonneg hr_lt).comp
          (tendsto_add_atTop_nat j)
        have hmul := hshift.const_mul (r ^ j)⁻¹
        rw [mul_zero] at hmul
        refine hmul.congr fun m ↦ ?_
        dsimp only [Function.comp_def]
        rw [pow_add r m j]
        have hrj : r ^ j ≠ 0 := pow_ne_zero j hr_pos.ne'
        field_simp [hrj]
    obtain ⟨C₀, hC₀⟩ := htend.bddAbove_range
    let Mj : ℝ := (max C₀ 1) * (γ⁻¹ ^ j) + 1
    have hMj_pos : 0 < Mj := by positivity
    refine ⟨Mj, hMj_pos, fun k hjk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    rw [Nat.add_comm j m, Nat.add_sub_cancel]
    have hchoose : ((m + j).choose j : ℝ) ≤ ((m + j : ℕ) ^ j : ℝ) := by
      exact_mod_cast Nat.choose_le_pow (k := j) (n := m + j)
    have hrm_le : ((m + j : ℕ) ^ j : ℝ) * r ^ m ≤ max C₀ 1 :=
      (hC₀ ⟨m, rfl⟩).trans (le_max_left C₀ 1)
    have h1 : ((m + j).choose j : ℝ) * r ^ m ≤ max C₀ 1 := by
      calc
        ((m + j).choose j : ℝ) * r ^ m ≤ ((m + j : ℕ) ^ j : ℝ) * r ^ m := by gcongr
        _ ≤ max C₀ 1 := hrm_le
    have hrm_eq : ‖μ‖ ^ m = r ^ m * γ ^ m := by
      simp only [r, div_pow, div_mul_cancel₀ _ (pow_ne_zero m hγ_pos.ne')]
    rw [hrm_eq, ← mul_assoc]
    calc
      ((m + j).choose j : ℝ) * r ^ m * γ ^ m
        ≤ (max C₀ 1) * γ ^ m := by gcongr
      _ = (max C₀ 1 * (γ⁻¹ ^ j)) * γ ^ (m + j) := by
            rw [pow_add, inv_pow]
            have hγj : γ ^ j ≠ 0 := pow_ne_zero j hγ_pos.ne'
            field_simp [hγj]
      _ ≤ Mj * γ ^ (m + j) := by
            have hle : max C₀ 1 * γ⁻¹ ^ j ≤ Mj := by simp [Mj]
            gcongr
  choose Mfn hMfn_pos hMfn_bound using hterm_bdd
  let B : ℝ := 1 + ∑ j ∈ Finset.range (Fintype.card n + 1), Mfn j * ‖NL‖ ^ j
  have hB_pos : 0 < B := by
    refine add_pos_of_pos_of_nonneg zero_lt_one ?_
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hMfn_pos j).le (pow_nonneg (norm_nonneg NL) j)
  refine ⟨B, hB_pos, fun k v hv ↦ ?_⟩
  rw [pow_apply_mem_maxGenEigenspace M μ hv k]
  calc
    ‖∑ j ∈ Finset.range (min (k + 1) (Fintype.card n + 1)),
        (k.choose j : ℂ) • μ ^ (k - j) • ((N ^ j) v)‖
      ≤ ∑ j ∈ Finset.range (min (k + 1) (Fintype.card n + 1)),
          ‖(k.choose j : ℂ) • μ ^ (k - j) • ((N ^ j) v)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (min (k + 1) (Fintype.card n + 1)),
          (Mfn j * ‖NL‖ ^ j) * γ ^ k * ‖v‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hjk : j ≤ k := by omega
          have hMj_nn : 0 ≤ Mfn j * γ ^ k := mul_nonneg (hMfn_pos j).le (pow_nonneg hγ_pos.le k)
          rw [norm_smul, norm_smul, Complex.norm_natCast, norm_pow]
          calc
            (k.choose j : ℝ) * (‖μ‖ ^ (k - j) * ‖(N ^ j) v‖)
              = ((k.choose j : ℝ) * ‖μ‖ ^ (k - j)) * ‖(N ^ j) v‖ := (mul_assoc _ _ _).symm
            _ ≤ (Mfn j * γ ^ k) * (‖NL‖ ^ j * ‖v‖) :=
                  mul_le_mul (hMfn_bound j k hjk) (hNL_pow j v) (norm_nonneg _) hMj_nn
            _ = (Mfn j * ‖NL‖ ^ j) * γ ^ k * ‖v‖ := by ring
    _ ≤ ∑ j ∈ Finset.range (Fintype.card n + 1),
          (Mfn j * ‖NL‖ ^ j) * γ ^ k * ‖v‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (min_le_right _ _)) fun j _ _ ↦ ?_
          have h1 := (hMfn_pos j).le
          positivity
    _ = (∑ j ∈ Finset.range (Fintype.card n + 1), Mfn j * ‖NL‖ ^ j) * γ ^ k * ‖v‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ B * γ ^ k * ‖v‖ := by
          have hle : ∑ j ∈ Finset.range (Fintype.card n + 1), Mfn j * ‖NL‖ ^ j ≤ B := by
            simp [B]
          gcongr

/-- Continuous spectral decomposition of `n → ℂ` into generalized eigenspaces over the finite root
set of `M.complexCharpoly`. -/
private lemma exists_spectral_decomposition (M : Matrix n n ℝ) :
    ∃ (S : Finset ℂ) (P : ℂ → (n → ℂ) →L[ℂ] (n → ℂ)),
      (∀ μ ∈ S, M.IsFloquetMultiplier μ) ∧
      (∀ μ ∈ S, ∀ v : n → ℂ, P μ v ∈ (complexEnd M).maxGenEigenspace μ) ∧
      (∀ v : n → ℂ, v = ∑ μ ∈ S, P μ v) := by
  classical
  let f := complexEnd M
  let S : Finset ℂ := M.complexCharpoly.roots.toFinset
  have hS_mult : ∀ μ : ℂ, μ ∈ S ↔ M.IsFloquetMultiplier μ := by
    intro μ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots M.complexCharpoly_monic.ne_zero,
      isFloquetMultiplier_iff]
  have hmax_bot : ∀ μ : ℂ, μ ∉ S → f.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    rw [hS_mult] at hμ
    have hdim : Module.finrank ℂ (f.maxGenEigenspace μ) = 0 := by
      rw [M.finrank_maxGenEigenspace_eq_algMultiplicity_map μ, M.algMultiplicity_map_eq_zero_iff]
      exact hμ
    exact Submodule.finrank_eq_zero.mp hdim
  let A : S → Submodule ℂ (n → ℂ) := fun μ ↦ f.maxGenEigenspace μ.1
  have hind : iSupIndep A := f.independent_maxGenEigenspace.comp Subtype.val_injective
  have htop : ⨆ μ : S, A μ = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ S
    · exact le_iSup A ⟨μ, hμ⟩
    · rw [hmax_bot μ hμ]
      exact bot_le
  have hint : DirectSum.IsInternal A :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let decomp := (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hint).symm
  let P_lin : ℂ → (n → ℂ) →ₗ[ℂ] (n → ℂ) := fun μ ↦
    if hμ : μ ∈ S then
      (A ⟨μ, hμ⟩).subtype.comp ((DirectSum.component ℂ S (fun i ↦ A i) ⟨μ, hμ⟩).comp
        decomp.toLinearMap)
    else 0
  let P : ℂ → (n → ℂ) →L[ℂ] (n → ℂ) := fun μ ↦ LinearMap.toContinuousLinearMap (P_lin μ)
  refine ⟨S, P, fun μ hμ ↦ (hS_mult μ).mp hμ, fun μ hμ v ↦ ?_, fun v ↦ ?_⟩
  · change P_lin μ v ∈ f.maxGenEigenspace μ
    simp only [P_lin, dite_eq_left hμ, LinearMap.comp_apply]
    exact ((DirectSum.component ℂ S (fun i ↦ A i) ⟨μ, hμ⟩) (decomp v)).2
  · have hv : DirectSum.coeLinearMap A (decomp v) = v :=
      LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hint) v
    conv_lhs => rw [← hv]
    rw [DirectSum.coeLinearMap_eq_dfinsuppSum]
    rw [DFinsupp.sum_eq_sum_fintype]
    · simp only [Finset.univ_eq_attach]
      rw [← Finset.sum_attach S (fun μ ↦ P μ v)]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      change ↑(decomp v μ) = P_lin μ.1 v
      simp only [P_lin, dite_eq_left μ.2, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Submodule.coe_subtype]
      rfl
    · intro i
      rfl

end GeneralizedEigenspaceHelpers

/-! ### Section 3: Strict Spectral Contraction and Semisimple Unit-Disk Stability -/

section ContractionAndStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Strict spectral contraction (vector trajectory form).** If every Floquet multiplier $\mu$ of
$M \in M_n(\mathbb{R})$ satisfies $\|\mu\| < 1$, then there exist $C > 0$ and $\gamma \in (0, 1)$
such that $\|(M^k) x_0\| \le C \gamma^k \|x_0\|$ for all $k \in \mathbb{N}$ and
$x_0 \in \mathbb{R}^n$. -/
theorem exists_pow_mulVec_bound_of_norm_lt_one (M : Matrix n n ℝ)
    (hspec : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x₀ : n → ℝ),
      ‖(M ^ k) *ᵥ x₀‖ ≤ C * γ ^ k * ‖x₀‖ := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k x₀ ↦ ?_⟩
    have hx : x₀ = 0 := Subsingleton.elim _ _
    simp [hx]
  · obtain ⟨S, P, hS_mult, hP_mem, hP_sum⟩ := exists_spectral_decomposition M
    have hS_ne : S.Nonempty := by
      obtain ⟨μ₀, hμ₀⟩ := M.exists_isFloquetMultiplier
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hv1 : (fun _ : n ↦ (1 : ℂ)) ≠ 0 := by
        intro h0
        have := congrFun h0 (Classical.arbitrary n)
        exact one_ne_zero this
      have hv_eq := hP_sum (fun _ : n ↦ (1 : ℂ))
      rw [hnot, Finset.sum_empty] at hv_eq
      exact hv1 hv_eq
    let ρ : ℝ := S.sup' hS_ne (fun μ ↦ ‖μ‖)
    have hρ_nonneg : 0 ≤ ρ := by
      obtain ⟨μ₀, hμ₀⟩ := hS_ne
      exact (norm_nonneg μ₀).trans (Finset.le_sup' (fun μ ↦ ‖μ‖) hμ₀)
    have hρ_lt_one : ρ < 1 := (Finset.sup'_lt_iff hS_ne).mpr fun μ hμ ↦ hspec μ (hS_mult μ hμ)
    let γ : ℝ := (ρ + 1) / 2
    have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    have hμ_lt_γ : ∀ μ : ℂ, μ ∈ S → ‖μ‖ < γ := fun μ hμ ↦ by
      have hle : ‖μ‖ ≤ ρ := Finset.le_sup' (fun z ↦ ‖z‖) hμ
      dsimp [γ]
      linarith
    have hblock : ∀ μ : ℂ, ∃ B > 0, ∀ (k : ℕ) (v : n → ℂ),
        μ ∈ S → v ∈ (complexEnd M).maxGenEigenspace μ →
          ‖((complexEnd M) ^ k) v‖ ≤ B * γ ^ k * ‖v‖ := by
      intro μ
      by_cases hμ : μ ∈ S
      · obtain ⟨B, hB, hb⟩ := exists_bound_on_maxGenEigenspace_of_lt M μ hγ_mem.1 (hμ_lt_γ μ hμ)
        exact ⟨B, hB, fun k v _ hv ↦ hb k v hv⟩
      · exact ⟨1, zero_lt_one, fun _ _ hmem ↦ False.elim (hμ hmem)⟩
    choose Bfn hBfn_pos hBfn_bound using hblock
    let C : ℝ := 1 + ∑ μ ∈ S, Bfn μ * ‖P μ‖
    have hC_pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun μ _ ↦ mul_nonneg (hBfn_pos μ).le (norm_nonneg (P μ)))
    refine ⟨C, hC_pos, γ, hγ_mem, fun k x₀ ↦ ?_⟩
    let v₀ : n → ℂ := fun i ↦ (x₀ i : ℂ)
    have hv₀_norm : ‖v₀‖ = ‖x₀‖ := norm_ofReal_vec x₀
    have hpow_norm : ‖((complexEnd M) ^ k) v₀‖ = ‖(M ^ k) *ᵥ x₀‖ := by
      rw [complexEnd_pow_ofReal, norm_ofReal_vec]
    rw [← hpow_norm]
    conv_lhs => rw [hP_sum v₀, map_sum]
    calc
      ‖∑ μ ∈ S, ((complexEnd M) ^ k) (P μ v₀)‖
        ≤ ∑ μ ∈ S, ‖((complexEnd M) ^ k) (P μ v₀)‖ := norm_sum_le _ _
      _ ≤ ∑ μ ∈ S, (Bfn μ * ‖P μ‖) * γ ^ k * ‖v₀‖ := by
            refine Finset.sum_le_sum fun μ hμ ↦ ?_
            have h1 := hBfn_bound μ k (P μ v₀) hμ (hP_mem μ hμ v₀)
            have h2 : ‖P μ v₀‖ ≤ ‖P μ‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm (P μ) v₀
            have hpos : 0 ≤ Bfn μ * γ ^ k := mul_nonneg (hBfn_pos μ).le (pow_nonneg hγ_mem.1.le k)
            calc
              ‖((complexEnd M) ^ k) (P μ v₀)‖ ≤ Bfn μ * γ ^ k * ‖P μ v₀‖ := h1
              _ ≤ Bfn μ * γ ^ k * (‖P μ‖ * ‖v₀‖) := mul_le_mul_of_nonneg_left h2 hpos
              _ = (Bfn μ * ‖P μ‖) * γ ^ k * ‖v₀‖ := by ring
      _ = (∑ μ ∈ S, Bfn μ * ‖P μ‖) * γ ^ k * ‖x₀‖ := by
            rw [Finset.sum_mul, Finset.sum_mul, hv₀_norm]
      _ ≤ C * γ ^ k * ‖x₀‖ := by
            have hle : ∑ μ ∈ S, Bfn μ * ‖P μ‖ ≤ C := by simp [C]
            have hγk : 0 ≤ γ ^ k := pow_nonneg hγ_mem.1.le k
            gcongr

/-- **Strict spectral contraction ($L^\infty$ operator-norm form).** If every Floquet multiplier
$\mu$ of $M \in M_n(\mathbb{R})$ satisfies $\|\mu\| < 1$, then there exist $C > 0$ and
$\gamma \in (0, 1)$ such that $\|M^k\| \le C \gamma^k$ for all $k \in \mathbb{N}$ under
`Matrix.Norms.Operator`. -/
theorem exists_pow_opNorm_bound_of_norm_lt_one (M : Matrix n n ℝ)
    (hspec : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ < 1) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖M ^ k‖ ≤ C * γ ^ k := by
  obtain ⟨C, hC, γ, hγ, hvec⟩ := M.exists_pow_mulVec_bound_of_norm_lt_one hspec
  refine ⟨C, hC, γ, hγ, fun k ↦ ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le (pow_nonneg hγ.1.le k))
    fun x₀ ↦ ?_
  exact hvec k x₀

/-- **Semisimple unit-disk stability (vector trajectory form).** Suppose every Floquet multiplier
$\mu$ of $M \in M_n(\mathbb{R})$ satisfies $\|\mu\| \le 1$, and every unimodular Floquet multiplier
($\|\mu\| = 1$) satisfies `(M.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
(M.map (algebraMap ℝ ℂ)).algMultiplicity μ`. Then there exists $C > 0$ such that
$\|(M^k) x_0\| \le C \|x_0\|$ for all $k \in \mathbb{N}$ and $x_0 \in \mathbb{R}^n$. -/
theorem exists_pow_mulVec_bound_of_semisimple_unit (M : Matrix n n ℝ)
    (hdisk : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ ≤ 1)
    (hsemi : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ = 1 →
      (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
        (M.map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    ∃ C > 0, ∀ (k : ℕ) (x₀ : n → ℝ), ‖(M ^ k) *ᵥ x₀‖ ≤ C * ‖x₀‖ := by
  obtain ⟨S, P, hS_mult, hP_mem, hP_sum⟩ := exists_spectral_decomposition M
  have hblock : ∀ μ : ℂ, ∃ B > 0, ∀ (k : ℕ) (v : n → ℂ),
      μ ∈ S → v ∈ (complexEnd M).maxGenEigenspace μ →
        ‖((complexEnd M) ^ k) v‖ ≤ B * ‖v‖ := by
    intro μ
    by_cases hμS : μ ∈ S
    · have hmult : M.IsFloquetMultiplier μ := hS_mult μ hμS
      have hle1 : ‖μ‖ ≤ 1 := hdisk μ hmult
      rcases lt_or_eq_of_le hle1 with hlt1 | heq1
      · obtain ⟨B, hB, hb⟩ :=
          exists_bound_on_maxGenEigenspace_of_lt M μ zero_lt_one hlt1
        refine ⟨B, hB, fun k v _ hv ↦ ?_⟩
        simpa only [one_pow, mul_one] using hb k v hv
      · have hmax_eq :
            (complexEnd M).maxGenEigenspace μ = (complexEnd M).eigenspace μ :=
          (M.geomMultiplicity_map_eq_algMultiplicity_map_iff_maxGenEigenspace_eq μ).mp
            (hsemi μ hmult heq1)
        refine ⟨1, zero_lt_one, fun k v _ hv ↦ ?_⟩
        rw [hmax_eq, Module.End.mem_eigenspace_iff] at hv
        have hpow : ∀ m : ℕ, ((complexEnd M) ^ m) v = μ ^ m • v := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]
        rw [hpow k, norm_smul, norm_pow, heq1, one_pow, one_mul]
    · exact ⟨1, zero_lt_one, fun _ _ hmem ↦ False.elim (hμS hmem)⟩
  choose Bfn hBfn_pos hBfn_bound using hblock
  let C : ℝ := 1 + ∑ μ ∈ S, Bfn μ * ‖P μ‖
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun μ _ ↦ mul_nonneg (hBfn_pos μ).le (norm_nonneg (P μ)))
  refine ⟨C, hC_pos, fun k x₀ ↦ ?_⟩
  let v₀ : n → ℂ := fun i ↦ (x₀ i : ℂ)
  have hv₀_norm : ‖v₀‖ = ‖x₀‖ := norm_ofReal_vec x₀
  have hpow_norm : ‖((complexEnd M) ^ k) v₀‖ = ‖(M ^ k) *ᵥ x₀‖ := by
    rw [complexEnd_pow_ofReal, norm_ofReal_vec]
  rw [← hpow_norm]
  conv_lhs => rw [hP_sum v₀, map_sum]
  calc
    ‖∑ μ ∈ S, ((complexEnd M) ^ k) (P μ v₀)‖
      ≤ ∑ μ ∈ S, ‖((complexEnd M) ^ k) (P μ v₀)‖ := norm_sum_le _ _
    _ ≤ ∑ μ ∈ S, (Bfn μ * ‖P μ‖) * ‖v₀‖ := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          have h1 := hBfn_bound μ k (P μ v₀) hμ (hP_mem μ hμ v₀)
          have h2 : ‖P μ v₀‖ ≤ ‖P μ‖ * ‖v₀‖ := ContinuousLinearMap.le_opNorm (P μ) v₀
          calc
            ‖((complexEnd M) ^ k) (P μ v₀)‖ ≤ Bfn μ * ‖P μ v₀‖ := h1
            _ ≤ Bfn μ * (‖P μ‖ * ‖v₀‖) := mul_le_mul_of_nonneg_left h2 (hBfn_pos μ).le
            _ = (Bfn μ * ‖P μ‖) * ‖v₀‖ := (mul_assoc _ _ _).symm
    _ = (∑ μ ∈ S, Bfn μ * ‖P μ‖) * ‖x₀‖ := by rw [Finset.sum_mul, hv₀_norm]
    _ ≤ C * ‖x₀‖ := by
          have hle : ∑ μ ∈ S, Bfn μ * ‖P μ‖ ≤ C := by simp [C]
          gcongr

/-- **Semisimple unit-disk stability ($L^\infty$ operator-norm form).** Under the hypotheses of
`Matrix.exists_pow_mulVec_bound_of_semisimple_unit`, there exists $C > 0$ such that $\|M^k\| \le C$
for all $k \in \mathbb{N}$ under `Matrix.Norms.Operator`. -/
theorem exists_pow_opNorm_bound_of_semisimple_unit (M : Matrix n n ℝ)
    (hdisk : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ ≤ 1)
    (hsemi : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ = 1 →
      (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
        (M.map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    ∃ C > 0, ∀ k : ℕ, ‖M ^ k‖ ≤ C := by
  obtain ⟨C, hC, hvec⟩ := M.exists_pow_mulVec_bound_of_semisimple_unit hdisk hsemi
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ hC.le (hvec k)

end ContractionAndStability

/-! ### Section 4: Defective Unit-Circle Linear Instability and Expanding Multiplier Instability -/

section Instability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `eigenspace f μ ≠ maxGenEigenspace f μ`, there exists a rank-2 Jordan vector `w` with
`w ∈ genEigenspace f μ 2` and `w ∉ eigenspace f μ`. -/
private lemma exists_mem_genEigenspace_two_not_mem_eigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {f : Module.End K V} {μ : K}
    (hne : f.maxGenEigenspace μ ≠ f.eigenspace μ) :
    ∃ w : V, w ∈ f.genEigenspace μ (2 : ℕ) ∧ w ∉ f.eigenspace μ := by
  have hnot_le : ¬ f.maxGenEigenspace μ ≤ f.eigenspace μ :=
    fun hle ↦ hne (le_antisymm hle Module.End.eigenspace_le_maxGenEigenspace)
  obtain ⟨z, hz_max, hz_not⟩ : ∃ z ∈ f.maxGenEigenspace μ, z ∉ f.eigenspace μ := by
    by_contra h
    push Not at h
    exact hnot_le h
  rw [Module.End.mem_maxGenEigenspace] at hz_max
  obtain ⟨k, hk⟩ := hz_max
  let N : Module.End K V := f - μ • 1
  have hpow : ∀ m : ℕ, ∀ y : V, (N ^ m) y = 0 → y ∉ f.eigenspace μ →
      ∃ w : V, w ∈ f.genEigenspace μ (2 : ℕ) ∧ w ∉ f.eigenspace μ := by
    intro m
    induction m with
    | zero =>
      intro y hy0 hy1
      rw [pow_zero, one_apply_eq_self] at hy0
      exact False.elim (hy1 (hy0 ▸ (f.eigenspace μ).zero_mem))
    | succ m ih =>
      intro y hym hy1
      rcases m with _ | m'
      · rw [pow_one] at hym
        have hmem : y ∈ f.eigenspace μ := by
          rw [Module.End.eigenspace_def, LinearMap.mem_ker]
          exact hym
        exact False.elim (hy1 hmem)
      · by_cases hNy : N y ∈ f.eigenspace μ
        · refine ⟨y, ?_, hy1⟩
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp]
          rw [Module.End.eigenspace_def, LinearMap.mem_ker] at hNy
          exact hNy
        · refine ih (N y) ?_ hNy
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact hym
  exact hpow k z hk hz_not

/-- Exact power action `(f ^ k) w = μ ^ k • w + k • μ ^ (k - 1) • u` for a Jordan chain
`f u = μ • u`, `f w = μ • w + u` and `k ≥ 1`. -/
private lemma pow_apply_jordan_pair {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {f : Module.End K V} {μ : K} {w u : V}
    (hu : f u = μ • u) (hw : f w = μ • w + u) :
    ∀ k : ℕ, 1 ≤ k → (f ^ k) w = μ ^ k • w + (k : K) • (μ ^ (k - 1) • u)
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, _ => by simp [hw]
  | k + 2, _ => by
    have ih := pow_apply_jordan_pair hu hw (k + 1) (Nat.le_add_left 1 k)
    have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hsub2 : k + 2 - 1 = k + 1 := rfl
    rw [hsub1] at ih
    rw [hsub2, pow_succ' f (k + 1), mul_apply_eq_comp, ih, map_add, map_smul, map_smul, map_smul,
      hw, hu, smul_add, smul_smul, smul_smul, ← pow_succ μ (k + 1), add_assoc]
    congr 1
    have hcoeff : ((k + 1 : ℕ) : K) * μ ^ k * μ = ((k + 1 : ℕ) : K) * μ ^ (k + 1) := by
      rw [mul_assoc, ← pow_succ]
    have h2 : μ ^ (k + 1) • u + (((k + 1 : ℕ) : K) * μ ^ k) • (μ • u) =
        (1 * μ ^ (k + 1) + ((k + 1 : ℕ) : K) * μ ^ (k + 1)) • u := by
      rw [smul_smul, hcoeff, add_smul, one_mul]
    rw [h2, smul_smul]
    congr 1
    push_cast
    ring

/-- If an eigenvector `u` of real matrix `M` has non-real eigenvalue `μ` (`μ.im ≠ 0`), then
`ζ ↦ ‖fun j ↦ (ζ * u j).re‖` has a strictly positive lower bound on the unit circle `‖ζ‖ = 1`. -/
private lemma exists_sphere_pos_lower_bound_of_eigenvector (M : Matrix n n ℝ)
    {μ : ℂ} (hμ_im : μ.im ≠ 0) {u : n → ℂ} (hu_ne : u ≠ 0) (hu_eig : complexEnd M u = μ • u) :
    ∃ η > 0, ∀ ζ : ℂ, ‖ζ‖ = 1 → η ≤ ‖fun j ↦ (ζ * u j).re‖ := by
  let uConj : n → ℂ := fun j ↦ star (u j)
  have huConj_eig : complexEnd M uConj = star μ • uConj := by
    ext j
    have h1 : complexEnd M uConj j = star (complexEnd M u j) := by
      simp [complexEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, uConj]
    rw [h1, hu_eig]
    simp [uConj]
  have hind : ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun j ↦ (ζ * u j).re) ≠ 0 := by
    intro ζ hζ hzero
    have hcombo : (ζ / 2) • u + (star ζ / 2) • uConj = 0 := by
      ext j
      have hj : (ζ * u j).re = 0 := congrFun hzero j
      have hconj := Complex.add_conj (ζ * u j)
      rw [hj, mul_zero, Complex.ofReal_zero] at hconj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, uConj]
      calc (ζ / 2) * u j + (star ζ / 2) * star (u j)
          = (ζ * u j + (starRingEnd ℂ) (ζ * u j)) / 2 := by
              rw [map_mul, ← Complex.star_def]; ring
        _ = 0 := by rw [hconj, zero_div]
    have hdiff : complexEnd M ((ζ / 2) • u + (star ζ / 2) • uConj) -
        star μ • ((ζ / 2) • u + (star ζ / 2) • uConj) = 0 := by
      rw [hcombo, map_zero, smul_zero, sub_zero]
    rw [map_add, map_smul, map_smul, hu_eig, huConj_eig] at hdiff
    have hsingle : ((ζ / 2) * (μ - star μ)) • u = 0 := by
      ext j
      have hj := congrFun hdiff j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      linear_combination hj
    rcases smul_eq_zero.mp hsingle with hcoeff | hu0
    · have hmu_ne : μ - star μ ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
          Complex.zero_im] at him
        exact hμ_im (by linarith)
      have hζ0 : ζ = 0 := by
        have hhalf := (mul_eq_zero.mp hcoeff).resolve_right hmu_ne
        exact (div_eq_zero_iff.mp hhalf).resolve_right two_ne_zero
      rw [hζ0, norm_zero] at hζ
      norm_num at hζ
    · exact hu_ne hu0
  let φ : ℂ → ℝ := fun ζ ↦ ‖fun j ↦ (ζ * u j).re‖
  have hφ_cont : Continuous φ :=
    (continuous_pi fun j ↦ Complex.continuous_re.comp (continuous_id.mul continuous_const)).norm
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hφ_cont.continuousOn
  have hζ₀_norm : ‖ζ₀‖ = 1 := by simpa using hζ₀_mem
  refine ⟨φ ζ₀, norm_pos_iff.mpr (hind ζ₀ hζ₀_norm), fun ζ hζ ↦ ?_⟩
  exact hζ₀_min (by simpa using hζ)

/-- Real/imaginary coordinate vectors of an eigenvector for real eigenvalue `μ` (`μ.im = 0`) are
real eigenvectors of `M`. -/
private lemma complexEnd_ofReal_mulVec_of_im_zero (M : Matrix n n ℝ) {μ : ℂ} (hμ_im : μ.im = 0)
    {x : n → ℂ} (hx_eig : complexEnd M x = μ • x) :
    M *ᵥ (fun j ↦ (x j).re) = μ.re • (fun j ↦ (x j).re) ∧
      M *ᵥ (fun j ↦ (x j).im) = μ.re • (fun j ↦ (x j).im) := by
  have h1 := complexEnd_pow_re_add_I_im M 1 x
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
  rw [pow_one, hx_eig, hμ_eq] at h1
  constructor <;> ext j
  · simpa [Matrix.mulVec] using (congrArg (fun v : n → ℂ ↦ (v j).re) h1).symm
  · simpa [Matrix.mulVec] using (congrArg (fun v : n → ℂ ↦ (v j).im) h1).symm

/-- **Defective unit-circle linear instability.** Suppose $M \in M_n(\mathbb{R})$ has a unimodular
Floquet multiplier $\mu \in \mathbb{C}$ ($\|\mu\| = 1$) whose geometric multiplicity is strictly
smaller than its algebraic multiplicity for `M.map (algebraMap ℝ ℂ)`. Then there exists a nonzero
real initial vector $x_0 \in \mathbb{R}^n$ whose forward orbit $(M^m) x_0$ satisfies
$c m \le \|(M^m) x_0\|$ for all $m \ge K$ (with $c > 0$, $K \in \mathbb{N}$) and is unbounded. -/
theorem exists_linear_growth_of_lt_algMultiplicity_unit (M : Matrix n n ℝ)
    (hdef : ∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
      (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ <
        (M.map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    ∃ x₀ : n → ℝ, x₀ ≠ 0 ∧
      (∃ c > 0, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → c * (m : ℝ) ≤ ‖(M ^ m) *ᵥ x₀‖) ∧
      ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
  obtain ⟨μ, _, hμ_norm, hlt⟩ := hdef
  let f := complexEnd M
  let N : Module.End ℂ (n → ℂ) := f - μ • 1
  have hne_sub : f.maxGenEigenspace μ ≠ f.eigenspace μ := by
    intro heq
    exact hlt.ne
      ((M.geomMultiplicity_map_eq_algMultiplicity_map_iff_maxGenEigenspace_eq μ).mpr heq)
  obtain ⟨w, hw2, hw_not1⟩ := exists_mem_genEigenspace_two_not_mem_eigenspace hne_sub
  let u : n → ℂ := N w
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hw_not1
    rw [Module.End.eigenspace_def, LinearMap.mem_ker]
    exact hu0
  have hu_eig : f u = μ • u := by
    have hw_ker : (N ^ 2) w = 0 := by
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hw2
      exact hw2
    rw [sq, mul_apply_eq_comp] at hw_ker
    have hfu : N u = 0 := hw_ker
    dsimp only [N] at hfu
    rwa [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hfu
  have hw_eq : f w = μ • w + u := by simp [u, N]
  have hlin_from_aff : ∀ (x₀ : n → ℝ) (η C : ℝ), 0 < η → 0 ≤ C →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) * η - C ≤ ‖(M ^ m) *ᵥ x₀‖) →
      x₀ ≠ 0 ∧ (∃ c > 0, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → c * (m : ℝ) ≤ ‖(M ^ m) *ᵥ x₀‖) ∧
        ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
    intro x₀ η C hη hC haff
    let c : ℝ := η / 2
    let K : ℕ := max 1 (Nat.ceil (2 * C / η) + 1)
    have hc : 0 < c := half_pos hη
    have hbd : ∀ m : ℕ, K ≤ m → c * (m : ℝ) ≤ ‖(M ^ m) *ᵥ x₀‖ := by
      intro m hm
      have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
      have hceil : 2 * C / η ≤ (m : ℝ) := by
        refine (Nat.le_ceil _).trans ?_
        exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hm))
      have hm_C : C ≤ c * (m : ℝ) := by
        have h1 : 2 * C ≤ (m : ℝ) * η := (div_le_iff₀ hη).mp hceil
        dsimp [c]; linarith
      have ha := haff m hm1
      dsimp [c] at hm_C ⊢
      linarith
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hpos := hbd K le_rfl
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        (le_max_left _ _))
      have hmul_pos : 0 < c * (K : ℝ) := mul_pos hc hK_pos
      rw [h0, Matrix.mulVec_zero, norm_zero] at hpos
      linarith
    have hunb : ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
      intro B
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / c)
      refine ⟨max K N₀, ?_⟩
      have h1 : B < c * ((max K N₀ : ℕ) : ℝ) := by
        have hlt_N : B / c < ((max K N₀ : ℕ) : ℝ) :=
          hN₀.trans_le (Nat.cast_le.mpr (le_max_right K N₀))
        rw [mul_comm]
        exact (div_lt_iff₀ hc).mp hlt_N
      exact h1.trans_le (hbd _ (le_max_left K N₀))
    exact ⟨hx₀_ne, ⟨c, hc, K, hbd⟩, hunb⟩
  let wRe : n → ℝ := fun j ↦ (w j).re
  let wIm : n → ℝ := fun j ↦ (w j).im
  have hpow_re : ∀ m : ℕ, 1 ≤ m →
      (M ^ m) *ᵥ wRe = (fun j ↦ (μ ^ m * w j).re) + (m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).re) ∧
      (M ^ m) *ᵥ wIm =
        (fun j ↦ (μ ^ m * w j).im) + (m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).im) := by
    intro m hm
    have hpow := pow_apply_jordan_pair hu_eig hw_eq m hm
    have hdecomp := complexEnd_pow_re_add_I_im M m w
    rw [hpow] at hdecomp
    constructor <;> ext j
    · simpa [wRe, wIm, Matrix.mulVec] using (congrArg (fun v : n → ℂ ↦ (v j).re) hdecomp).symm
    · simpa [wRe, wIm, Matrix.mulVec] using (congrArg (fun v : n → ℂ ↦ (v j).im) hdecomp).symm
  by_cases hμ_im : μ.im = 0
  · have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
    have hμ_abs : |μ.re| = 1 := by
      have hn := hμ_norm
      rw [hμ_eq, Complex.norm_real, Real.norm_eq_abs] at hn
      exact hn
    let uRe : n → ℝ := fun j ↦ (u j).re
    let uIm : n → ℝ := fun j ↦ (u j).im
    have haff_part : ∀ (wP uP : n → ℝ),
        (∀ m : ℕ, 1 ≤ m → (M ^ m) *ᵥ wP = (μ.re ^ m) • wP + (m : ℝ) • ((μ.re ^ (m - 1)) • uP)) →
        ∀ m : ℕ, 1 ≤ m → (m : ℝ) * ‖uP‖ - ‖wP‖ ≤ ‖(M ^ m) *ᵥ wP‖ := by
      intro wP uP hvec m hm
      rw [hvec m hm, smul_smul]
      have h1 : ‖((m : ℝ) * μ.re ^ (m - 1)) • uP‖ = (m : ℝ) * ‖uP‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, hμ_abs, one_pow, mul_one,
          abs_of_nonneg (Nat.cast_nonneg m)]
      have h2 : ‖μ.re ^ m • wP‖ = ‖wP‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_pow, hμ_abs, one_pow, one_mul]
      have htri := norm_sub_norm_le (((m : ℝ) * μ.re ^ (m - 1)) • uP) (-(μ.re ^ m • wP))
      have hrew : ((m : ℝ) * μ.re ^ (m - 1)) • uP - -(μ.re ^ m • wP) =
          μ.re ^ m • wP + ((m : ℝ) * μ.re ^ (m - 1)) • uP := by abel
      rw [hrew, norm_neg, h1, h2] at htri
      exact htri
    by_cases huRe : uRe ≠ 0
    · refine ⟨wRe, hlin_from_aff wRe ‖uRe‖ ‖wRe‖ (norm_pos_iff.mpr huRe) (norm_nonneg _)
        (haff_part wRe uRe fun m hm ↦ ?_)⟩
      have hvec := (hpow_re m hm).1
      have hre_w : (fun j ↦ (μ ^ m * w j).re) = (μ.re ^ m) • wRe := by
        ext j; rw [hμ_eq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]; rfl
      have hre_u : (fun j ↦ (μ ^ (m - 1) * u j).re) = (μ.re ^ (m - 1)) • uRe := by
        ext j; rw [hμ_eq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]; rfl
      rwa [hre_w, hre_u] at hvec
    · have huIm : uIm ≠ 0 := by
        intro h0
        apply hu_ne
        ext j
        exact Complex.ext (congrFun (not_not.mp huRe) j) (congrFun h0 j)
      refine ⟨wIm, hlin_from_aff wIm ‖uIm‖ ‖wIm‖ (norm_pos_iff.mpr huIm) (norm_nonneg _)
        (haff_part wIm uIm fun m hm ↦ ?_)⟩
      have hvec := (hpow_re m hm).2
      have him_w : (fun j ↦ (μ ^ m * w j).im) = (μ.re ^ m) • wIm := by
        ext j; rw [hμ_eq, ← Complex.ofReal_pow, Complex.im_ofReal_mul]; rfl
      have him_u : (fun j ↦ (μ ^ (m - 1) * u j).im) = (μ.re ^ (m - 1)) • uIm := by
        ext j; rw [hμ_eq, ← Complex.ofReal_pow, Complex.im_ofReal_mul]; rfl
      rwa [him_w, him_u] at hvec
  · obtain ⟨η, hη, hη_bd⟩ := exists_sphere_pos_lower_bound_of_eigenvector M hμ_im hu_ne hu_eig
    refine ⟨wRe, hlin_from_aff wRe η ‖w‖ hη (norm_nonneg _) fun m hm ↦ ?_⟩
    have hvec := (hpow_re m hm).1
    rw [hvec]
    have h1 : (m : ℝ) * η ≤ ‖(m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).re)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m)]
      refine mul_le_mul_of_nonneg_left (hη_bd (μ ^ (m - 1)) ?_) (Nat.cast_nonneg m)
      rw [norm_pow, hμ_norm, one_pow]
    have h2 : ‖fun j ↦ (μ ^ m * w j).re‖ ≤ ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j ↦ ?_
      calc ‖(μ ^ m * w j).re‖ ≤ ‖μ ^ m * w j‖ := Complex.abs_re_le_norm _
        _ = ‖μ ^ m‖ * ‖w j‖ := norm_mul _ _
        _ = ‖w j‖ := by rw [norm_pow, hμ_norm, one_pow, one_mul]
        _ ≤ ‖w‖ := norm_le_pi_norm w j
    have htri := norm_sub_norm_le ((m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).re))
      (-(fun j ↦ (μ ^ m * w j).re))
    have hrew : (m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).re) - -(fun j ↦ (μ ^ m * w j).re) =
        (fun j ↦ (μ ^ m * w j).re) + (m : ℝ) • (fun j ↦ (μ ^ (m - 1) * u j).re) := by abel
    rw [hrew, norm_neg] at htri
    linarith

/-- **Expanding multiplier instability.** Suppose $M \in M_n(\mathbb{R})$ has a Floquet multiplier
$\mu \in \mathbb{C}$ with $1 < \|\mu\|$. Then there exists a nonzero real initial vector
$x_0 \in \mathbb{R}^n$ whose forward orbit satisfies a geometric lower bound
$c r^k \le \|(M^k) x_0\|$ for all $k \in \mathbb{N}$ (with $c > 0$, $r > 1$) and is unbounded. -/
theorem exists_unbounded_of_one_lt_norm_multiplier (M : Matrix n n ℝ)
    (hexp : ∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ 1 < ‖μ‖) :
    ∃ x₀ : n → ℝ, x₀ ≠ 0 ∧
      (∃ c > 0, ∃ r > 1, ∀ k : ℕ, c * r ^ k ≤ ‖(M ^ k) *ᵥ x₀‖) ∧
      ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
  obtain ⟨μ, hmult, hμ_gt⟩ := hexp
  have hμ_pos : 0 < ‖μ‖ := zero_lt_one.trans hμ_gt
  have heig : Module.End.HasEigenvalue (complexEnd M) μ :=
    (M.isFloquetMultiplier_iff_hasEigenvalue μ).mp hmult
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hv_eig : complexEnd M v = μ • v := by simpa using hv.1
  let vRe : n → ℝ := fun j ↦ (v j).re
  let vIm : n → ℝ := fun j ↦ (v j).im
  have hunb_of_geom : ∀ (x₀ : n → ℝ) (c : ℝ), 0 < c →
      (∀ k : ℕ, c * ‖μ‖ ^ k ≤ ‖(M ^ k) *ᵥ x₀‖) →
      x₀ ≠ 0 ∧ (∃ c > 0, ∃ r > 1, ∀ k : ℕ, c * r ^ k ≤ ‖(M ^ k) *ᵥ x₀‖) ∧
        ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
    intro x₀ c hc hbd
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have h00 := hbd 0
      rw [pow_zero, mul_one, h0, Matrix.mulVec_zero, norm_zero] at h00
      linarith
    have hunb : ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖ := by
      intro B
      have htend : Tendsto (fun k : ℕ ↦ c * ‖μ‖ ^ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hμ_gt).const_mul_atTop hc
      obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop B).exists
      exact ⟨k, hk.trans_le (hbd k)⟩
    exact ⟨hx₀_ne, ⟨c, hc, ‖μ‖, hμ_gt, hbd⟩, hunb⟩
  by_cases hμ_im : μ.im = 0
  · have ⟨hRe_eig, hIm_eig⟩ := complexEnd_ofReal_mulVec_of_im_zero M hμ_im hv_eig
    have hμ_abs : |μ.re| = ‖μ‖ := by
      have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl hμ_im
      conv_rhs => rw [hμ_eq, Complex.norm_real]
      rfl
    have hpow_eig : ∀ (x₀ : n → ℝ), M *ᵥ x₀ = μ.re • x₀ →
        ∀ k : ℕ, ‖(M ^ k) *ᵥ x₀‖ = ‖x₀‖ * ‖μ‖ ^ k := by
      intro x₀ hx k
      have hk : (M ^ k) *ᵥ x₀ = (μ.re ^ k) • x₀ := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hx, smul_smul, ← pow_succ]
      rw [hk, norm_smul, Real.norm_eq_abs, abs_pow, hμ_abs, mul_comm]
    by_cases hvRe : vRe ≠ 0
    · exact ⟨vRe, hunb_of_geom vRe ‖vRe‖ (norm_pos_iff.mpr hvRe)
        fun k ↦ (hpow_eig vRe hRe_eig k).ge⟩
    · have hvIm : vIm ≠ 0 := by
        intro h0
        apply hv_ne
        ext j
        exact Complex.ext (congrFun (not_not.mp hvRe) j) (congrFun h0 j)
      exact ⟨vIm, hunb_of_geom vIm ‖vIm‖ (norm_pos_iff.mpr hvIm)
        fun k ↦ (hpow_eig vIm hIm_eig k).ge⟩
  · obtain ⟨η, hη, hη_bd⟩ := exists_sphere_pos_lower_bound_of_eigenvector M hμ_im hv_ne hv_eig
    refine ⟨vRe, hunb_of_geom vRe η hη fun k ↦ ?_⟩
    have hpow := hv.pow_apply k
    have hdecomp := complexEnd_pow_re_add_I_im M k v
    rw [hpow] at hdecomp
    have hvec : (M ^ k) *ᵥ vRe =
        ‖μ‖ ^ k • (fun j ↦ ((μ ^ k / ((‖μ‖ ^ k : ℝ) : ℂ)) * v j).re) := by
      ext j
      have hr := (congrArg (fun u : n → ℂ ↦ (u j).re) hdecomp).symm
      have hr' : ((M ^ k) *ᵥ vRe) j = (μ ^ k * v j).re := by simpa [vRe, Matrix.mulVec] using hr
      rw [hr', Pi.smul_apply, smul_eq_mul]
      have hpow_ne : ((‖μ‖ ^ k : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero k hμ_pos.ne')
      have hmul :
          μ ^ k * v j = ((‖μ‖ ^ k : ℝ) : ℂ) * ((μ ^ k / ((‖μ‖ ^ k : ℝ) : ℂ)) * v j) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hpow_ne]
      rw [hmul, Complex.re_ofReal_mul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k)]
    have hζ : ‖μ ^ k / ((‖μ‖ ^ k : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hμ_pos.le k),
        div_self (pow_ne_zero k hμ_pos.ne')]
    have hmul_le := mul_le_mul_of_nonneg_left (hη_bd _ hζ) (pow_nonneg hμ_pos.le k)
    linarith

/-- **Exhaustive discrete matrix power trichotomy.** Every finite real matrix
$M \in M_n(\mathbb{R})$ falls into at least one of three asymptotic regimes:
1. Strict exponential contraction: $\exists C > 0, \gamma \in (0, 1)$,
   $\forall k\, x_0, \|(M^k) x_0\| \le C \gamma^k \|x_0\|$;
2. Uniform power boundedness with at least one unimodular Floquet multiplier:
   $(\exists \mu, M.\mathrm{IsFloquetMultiplier}\ \mu \wedge \|\mu\| = 1)$ and
   $\exists C > 0, \forall k\, x_0, \|(M^k) x_0\| \le C \|x_0\|$;
3. Unboundedness on a nonzero real initial vector:
   $\exists x_0 \neq 0, \forall B \in \mathbb{R}, \exists k \in \mathbb{N}, B < \|(M^k) x_0\|$. -/
theorem matrix_power_trichotomy (M : Matrix n n ℝ) :
    (∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x₀ : n → ℝ),
        ‖(M ^ k) *ᵥ x₀‖ ≤ C * γ ^ k * ‖x₀‖) ∨
      ((∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ ‖μ‖ = 1) ∧
        ∃ C > 0, ∀ (k : ℕ) (x₀ : n → ℝ), ‖(M ^ k) *ᵥ x₀‖ ≤ C * ‖x₀‖) ∨
      (∃ x₀ : n → ℝ, x₀ ≠ 0 ∧ ∀ B : ℝ, ∃ k : ℕ, B < ‖(M ^ k) *ᵥ x₀‖) := by
  by_cases hexp : ∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ 1 < ‖μ‖
  · obtain ⟨x₀, hx₀, _, hunb⟩ := M.exists_unbounded_of_one_lt_norm_multiplier hexp
    exact Or.inr (Or.inr ⟨x₀, hx₀, hunb⟩)
  have hdisk : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ ≤ 1 := by
    intro μ hμ
    exact not_lt.mp fun hgt ↦ hexp ⟨μ, hμ, hgt⟩
  by_cases hunit : ∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ ‖μ‖ = 1
  · by_cases hdef : ∃ μ : ℂ, M.IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
        (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ <
          (M.map (algebraMap ℝ ℂ)).algMultiplicity μ
    · obtain ⟨x₀, hx₀, _, hunb⟩ := M.exists_linear_growth_of_lt_algMultiplicity_unit hdef
      exact Or.inr (Or.inr ⟨x₀, hx₀, hunb⟩)
    · have hsemi : ∀ μ : ℂ, M.IsFloquetMultiplier μ → ‖μ‖ = 1 →
          (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
            (M.map (algebraMap ℝ ℂ)).algMultiplicity μ := by
        intro μ hμ hnorm
        have hnot_lt : ¬ (M.map (algebraMap ℝ ℂ)).geomMultiplicity μ <
            (M.map (algebraMap ℝ ℂ)).algMultiplicity μ :=
          fun hlt ↦ hdef ⟨μ, hμ, hnorm, hlt⟩
        exact le_antisymm ((M.map (algebraMap ℝ ℂ)).geomMultiplicity_le_algMultiplicity μ)
          (not_lt.mp hnot_lt)
      exact Or.inr (Or.inl ⟨hunit, M.exists_pow_mulVec_bound_of_semisimple_unit hdisk hsemi⟩)
  · refine Or.inl (M.exists_pow_mulVec_bound_of_norm_lt_one fun μ hμ ↦ ?_)
    exact lt_of_le_of_ne (hdisk μ hμ) fun heq ↦ hunit ⟨μ, hμ, heq⟩

end Instability

/-! ### Section 5: Planar `Fin 2` Quadratic Bridge and Concrete `2 × 2` Benchmark Witnesses -/

section PlanarWitnesses

/-- **Planar `Fin 2` complexified characteristic polynomial formula.** For any $2 \times 2$ real
matrix $M$, $\chi_{M_{\mathbb{C}}}(X) = X^2 - \mathrm{tr}(M)\, X + \det(M)$. -/
theorem complexCharpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.complexCharpoly =
      X ^ 2 - Polynomial.C (M.trace : ℂ) * X + Polynomial.C (M.det : ℂ) := by
  rw [complexCharpoly_eq_map, M.charpoly_fin_two]
  simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

/-- Characterization of Floquet multipliers of a $2 \times 2$ real matrix via the trace-determinant
quadratic $\mu^2 - \mathrm{tr}(M)\,\mu + \det(M) = 0$. -/
theorem isFloquetMultiplier_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    M.IsFloquetMultiplier μ ↔ μ ^ 2 - (M.trace : ℂ) * μ + (M.det : ℂ) = 0 := by
  rw [isFloquetMultiplier_iff, M.complexCharpoly_fin_two, Polynomial.IsRoot.def]
  simp

/-- Planar `2 × 2` strict contraction matrix `(1 / 2 : ℝ) • 1`. -/
noncomputable def floquetContractionTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `Matrix.floquetContractionTwo`. -/
theorem floquetContractionTwo_def :
    floquetContractionTwo = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Entrywise evaluation of `Matrix.floquetContractionTwo`. -/
@[simp, grind =] theorem floquetContractionTwo_apply (i j : Fin 2) :
    floquetContractionTwo i j = if i = j then (1 / 2 : ℝ) else 0 := by
  simp [floquetContractionTwo_def, Matrix.one_apply]

/-- Planar `2 × 2` quarter-turn rotation matrix `[[0, -1], [1, 0]]` with semisimple unimodular
Floquet multipliers `±i`. -/
def floquetRotationTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -1)
    else (if j = 0 then 1 else 0)

/-- Definitional unfolding of `Matrix.floquetRotationTwo`. -/
theorem floquetRotationTwo_def :
    floquetRotationTwo = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -1)
      else (if j = 0 then 1 else 0) := by rfl

/-- Entrywise evaluation of `Matrix.floquetRotationTwo`. -/
@[simp, grind =] theorem floquetRotationTwo_apply (i j : Fin 2) :
    floquetRotationTwo i j =
      if i = 0 then (if j = 0 then 0 else -1)
      else (if j = 0 then 1 else 0) := by rfl

/-- Planar `2 × 2` defective unipotent Jordan block `[[1, 1], [0, 1]]`. -/
def floquetJordanTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then 1
    else (if j = 0 then 0 else 1)

/-- Definitional unfolding of `Matrix.floquetJordanTwo`. -/
theorem floquetJordanTwo_def :
    floquetJordanTwo = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then 1
      else (if j = 0 then 0 else 1) := by rfl

/-- Entrywise evaluation of `Matrix.floquetJordanTwo`. -/
@[simp, grind =] theorem floquetJordanTwo_apply (i j : Fin 2) :
    floquetJordanTwo i j =
      if i = 0 then 1
      else (if j = 0 then 0 else 1) := by rfl

/-- Planar `2 × 2` hyperbolic saddle matrix `[[2, 0], [0, 1/2]]`. -/
noncomputable def floquetHyperbolicTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 2 else 0)
    else (if j = 0 then 0 else (1 / 2 : ℝ))

/-- Definitional unfolding of `Matrix.floquetHyperbolicTwo`. -/
theorem floquetHyperbolicTwo_def :
    floquetHyperbolicTwo = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else 0)
      else (if j = 0 then 0 else (1 / 2 : ℝ)) := by rfl

/-- Entrywise evaluation of `Matrix.floquetHyperbolicTwo`. -/
@[simp, grind =] theorem floquetHyperbolicTwo_apply (i j : Fin 2) :
    floquetHyperbolicTwo i j =
      if i = 0 then (if j = 0 then 2 else 0)
      else (if j = 0 then 0 else (1 / 2 : ℝ)) := by rfl

/-- Benchmark verification for the strict contraction `Matrix.floquetContractionTwo`: its unique
Floquet multiplier is `1 / 2`, every Floquet multiplier has norm `< 1`, and its powers decay
geometrically. -/
theorem floquetContractionTwo_spec :
    (∀ μ : ℂ, floquetContractionTwo.IsFloquetMultiplier μ ↔ μ = (1 / 2 : ℂ)) ∧
      (∀ μ : ℂ, floquetContractionTwo.IsFloquetMultiplier μ → ‖μ‖ < 1) ∧
      ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x₀ : Fin 2 → ℝ),
        ‖(floquetContractionTwo ^ k) *ᵥ x₀‖ ≤ C * γ ^ k * ‖x₀‖ := by
  have htr : floquetContractionTwo.trace = 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [diag_apply, floquetContractionTwo_apply, ↓reduceIte]
    norm_num
  have hdet : floquetContractionTwo.det = 1 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [floquetContractionTwo_apply, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
    norm_num
  have hiff : ∀ μ : ℂ, floquetContractionTwo.IsFloquetMultiplier μ ↔ μ = (1 / 2 : ℂ) := by
    intro μ
    rw [isFloquetMultiplier_fin_two_iff, htr, hdet]
    push_cast
    have hfac : μ ^ 2 - 1 * μ + 1 / 4 = (μ - 1 / 2) ^ 2 := by ring
    rw [hfac, sq_eq_zero_iff, sub_eq_zero]
  have hlt : ∀ μ : ℂ, floquetContractionTwo.IsFloquetMultiplier μ → ‖μ‖ < 1 := by
    intro μ hμ
    rw [hiff] at hμ
    rw [hμ]
    norm_num
  exact ⟨hiff, hlt, floquetContractionTwo.exists_pow_mulVec_bound_of_norm_lt_one hlt⟩

/-- Benchmark verification for the quarter-turn rotation `Matrix.floquetRotationTwo`: its Floquet
multipliers are `±i` on the unit circle, both are simple (`geomMultiplicity = algMultiplicity = 1`),
and its powers are uniformly bounded. -/
theorem floquetRotationTwo_spec :
    (∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ ↔ μ = Complex.I ∨ μ = -Complex.I) ∧
      (∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ → ‖μ‖ = 1) ∧
      (∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ → ‖μ‖ = 1 →
        (floquetRotationTwo.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
          (floquetRotationTwo.map (algebraMap ℝ ℂ)).algMultiplicity μ) ∧
      ∃ C > 0, ∀ (k : ℕ) (x₀ : Fin 2 → ℝ), ‖(floquetRotationTwo ^ k) *ᵥ x₀‖ ≤ C * ‖x₀‖ := by
  have htr : floquetRotationTwo.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp
  have hdet : floquetRotationTwo.det = 1 := by
    rw [Matrix.det_fin_two]
    simp
  have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hchar : floquetRotationTwo.complexCharpoly =
      (X - Polynomial.C Complex.I) * (X - Polynomial.C (-Complex.I)) := by
    rw [floquetRotationTwo.complexCharpoly_fin_two, htr, hdet]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, map_zero, zero_mul, sub_zero, map_one,
      map_neg]
    calc
      (X : Polynomial ℂ) ^ 2 + 1 = X ^ 2 - (Polynomial.C Complex.I) ^ 2 := by
        rw [hI2, sub_neg_eq_add]
      _ = (X - Polynomial.C Complex.I) * (X - -Polynomial.C Complex.I) := by ring
  have hiff : ∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ ↔
      μ = Complex.I ∨ μ = -Complex.I := by
    intro μ
    rw [isFloquetMultiplier_iff, hchar, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hnorm : ∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ → ‖μ‖ = 1 := by
    intro μ hμ
    rcases (hiff μ).mp hμ with rfl | rfl <;> simp
  have halg_le_one : ∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ →
      (floquetRotationTwo.map (algebraMap ℝ ℂ)).algMultiplicity μ = 1 := by
    intro μ hμ
    have hneI : Complex.I ≠ -Complex.I := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.I_im, Complex.neg_im] at him
      linarith
    rw [Matrix.algMultiplicity_def, ← complexCharpoly_def, hchar]
    rcases (hiff μ).mp hμ with rfl | rfl
    · have hnot : ¬ (X - Polynomial.C (-Complex.I)).IsRoot Complex.I := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero]
        exact hneI
      have h1 : (X - Polynomial.C (-Complex.I)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [mul_comm, ← pow_one (X - Polynomial.C Complex.I),
        Polynomial.rootMultiplicity_mul_X_sub_C_pow h1,
        Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
    · have hnot : ¬ (X - Polynomial.C Complex.I).IsRoot (-Complex.I) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero]
        exact hneI.symm
      have h1 : (X - Polynomial.C Complex.I) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      rw [← pow_one (X - Polynomial.C (-Complex.I)),
        Polynomial.rootMultiplicity_mul_X_sub_C_pow h1,
        Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
  have hsemi : ∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ → ‖μ‖ = 1 →
      (floquetRotationTwo.map (algebraMap ℝ ℂ)).geomMultiplicity μ =
        (floquetRotationTwo.map (algebraMap ℝ ℂ)).algMultiplicity μ := by
    intro μ hμ _
    have halg := halg_le_one μ hμ
    have hpos : 1 ≤ (floquetRotationTwo.map (algebraMap ℝ ℂ)).geomMultiplicity μ :=
      Nat.succ_le_of_lt ((floquetRotationTwo.geomMultiplicity_map_pos_iff μ).mpr hμ)
    have hle := (floquetRotationTwo.map (algebraMap ℝ ℂ)).geomMultiplicity_le_algMultiplicity μ
    omega
  have hdisk : ∀ μ : ℂ, floquetRotationTwo.IsFloquetMultiplier μ → ‖μ‖ ≤ 1 :=
    fun μ hμ ↦ (hnorm μ hμ).le
  exact ⟨hiff, hnorm, hsemi,
    floquetRotationTwo.exists_pow_mulVec_bound_of_semisimple_unit hdisk hsemi⟩

/-- Benchmark verification for the defective unipotent Jordan block `Matrix.floquetJordanTwo`: its
unique Floquet multiplier is `1` with `geomMultiplicity = 1 < 2 = algMultiplicity`, producing linear
orbit growth and unboundedness on a nonzero real initial vector. -/
theorem floquetJordanTwo_spec :
    floquetJordanTwo.IsFloquetMultiplier 1 ∧
      (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity 1 = 1 ∧
      (floquetJordanTwo.map (algebraMap ℝ ℂ)).algMultiplicity 1 = 2 ∧
      ∃ x₀ : Fin 2 → ℝ, x₀ ≠ 0 ∧
        (∃ c > 0, ∃ K : ℕ, ∀ m : ℕ, K ≤ m → c * (m : ℝ) ≤ ‖(floquetJordanTwo ^ m) *ᵥ x₀‖) ∧
        ∀ B : ℝ, ∃ k : ℕ, B < ‖(floquetJordanTwo ^ k) *ᵥ x₀‖ := by
  have htr : floquetJordanTwo.trace = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [diag_apply, floquetJordanTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hdet : floquetJordanTwo.det = 1 := by
    rw [Matrix.det_fin_two]
    simp
  have hchar : floquetJordanTwo.complexCharpoly = (X - 1) ^ 2 := by
    rw [floquetJordanTwo.complexCharpoly_fin_two, htr, hdet]
    simp only [Complex.ofReal_ofNat, Complex.ofReal_one, map_ofNat, map_one]
    ring
  have hmult : floquetJordanTwo.IsFloquetMultiplier 1 := by
    rw [isFloquetMultiplier_iff, hchar, Polynomial.IsRoot.def]
    simp
  have halg : (floquetJordanTwo.map (algebraMap ℝ ℂ)).algMultiplicity 1 = 2 := by
    rw [Matrix.algMultiplicity_def, ← complexCharpoly_def, hchar]
    have h1 : (X - Polynomial.C (1 : ℂ)) ^ 2 = (X - 1 : Polynomial ℂ) ^ 2 := by simp
    rw [← h1, Polynomial.rootMultiplicity_X_sub_C_pow]
  have hnot_eq : (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity 1 ≠ 2 := by
    intro h2
    have hmax :=
      (floquetJordanTwo.geomMultiplicity_map_eq_algMultiplicity_map_iff_maxGenEigenspace_eq 1).mp
        (h2.trans halg.symm)
    let e₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
    let N : Module.End ℂ (Fin 2 → ℂ) := complexEnd floquetJordanTwo - (1 : ℂ) • 1
    have hNe₁ : N e₁ = fun i ↦ if i = 0 then 1 else 0 := by
      ext i
      fin_cases i <;>
        simp [N, complexEnd, e₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hN2e₁ : N (N e₁) = 0 := by
      rw [hNe₁]
      ext i
      fin_cases i <;>
        simp [N, complexEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have he₁_max : e₁ ∈ (complexEnd floquetJordanTwo).maxGenEigenspace 1 := by
      rw [Module.End.mem_maxGenEigenspace]
      refine ⟨2, ?_⟩
      change (N ^ 2) e₁ = 0
      rw [sq, mul_apply_eq_comp, hN2e₁]
    have he₁_eig : e₁ ∈ (complexEnd floquetJordanTwo).eigenspace 1 := hmax ▸ he₁_max
    rw [Module.End.eigenspace_def, LinearMap.mem_ker] at he₁_eig
    have h0 : N e₁ 0 = 0 := congrFun he₁_eig 0
    rw [hNe₁] at h0
    simp at h0
  have hgeom : (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity 1 = 1 := by
    have hpos : 1 ≤ (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity 1 :=
      Nat.succ_le_of_lt ((floquetJordanTwo.geomMultiplicity_map_pos_iff 1).mpr hmult)
    have hle := (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity_le_algMultiplicity 1
    rw [halg] at hle
    omega
  have hdef : ∃ μ : ℂ, floquetJordanTwo.IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
      (floquetJordanTwo.map (algebraMap ℝ ℂ)).geomMultiplicity μ <
        (floquetJordanTwo.map (algebraMap ℝ ℂ)).algMultiplicity μ :=
    ⟨1, hmult, norm_one, by omega⟩
  exact ⟨hmult, hgeom, halg, floquetJordanTwo.exists_linear_growth_of_lt_algMultiplicity_unit hdef⟩

/-- Benchmark verification for the planar hyperbolic saddle `Matrix.floquetHyperbolicTwo`: its
Floquet multipliers are `2` and `1 / 2`, and the expanding multiplier `2` yields geometric growth
and unboundedness on a nonzero real initial vector. -/
theorem floquetHyperbolicTwo_spec :
    (∀ μ : ℂ, floquetHyperbolicTwo.IsFloquetMultiplier μ ↔ μ = 2 ∨ μ = (1 / 2 : ℂ)) ∧
      floquetHyperbolicTwo.IsFloquetMultiplier 2 ∧
      (1 : ℝ) < ‖(2 : ℂ)‖ ∧
      ∃ x₀ : Fin 2 → ℝ, x₀ ≠ 0 ∧
        (∃ c > 0, ∃ r > 1, ∀ k : ℕ, c * r ^ k ≤ ‖(floquetHyperbolicTwo ^ k) *ᵥ x₀‖) ∧
        ∀ B : ℝ, ∃ k : ℕ, B < ‖(floquetHyperbolicTwo ^ k) *ᵥ x₀‖ := by
  have htr : floquetHyperbolicTwo.trace = 5 / 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [diag_apply, floquetHyperbolicTwo_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hdet : floquetHyperbolicTwo.det = 1 := by
    rw [Matrix.det_fin_two]
    simp
  have hiff : ∀ μ : ℂ, floquetHyperbolicTwo.IsFloquetMultiplier μ ↔ μ = 2 ∨ μ = (1 / 2 : ℂ) := by
    intro μ
    rw [isFloquetMultiplier_fin_two_iff, htr, hdet]
    push_cast
    have hfac : μ ^ 2 - 5 / 2 * μ + 1 = (μ - 2) * (μ - 1 / 2) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have h2 : floquetHyperbolicTwo.IsFloquetMultiplier 2 := (hiff 2).mpr (Or.inl rfl)
  have hnorm2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
  exact ⟨hiff, h2, hnorm2,
    floquetHyperbolicTwo.exists_unbounded_of_one_lt_norm_multiplier ⟨2, h2, hnorm2⟩⟩

end PlanarWitnesses

end Matrix
