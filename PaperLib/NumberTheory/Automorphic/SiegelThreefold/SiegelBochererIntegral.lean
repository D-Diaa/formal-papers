/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Böcherer--Garrett Doubling Standard $L$-Function and Archimedean Factor Non-Vanishing

Formalizes the degree-$5$ standard $L$-function Euler product attached to Ramanujan-tempered
genus-$2$ symplectic Satake quadruples, its uniform local lower/upper bounds in $\mathrm{Re}(s) > 0$
and unconditional absolute convergence and non-vanishing in the convergence half-plane
$\mathrm{Re}(s) > 1$ (including all integer points $s = k - 2 \ge 2$ for integer weights
$k \ge 4$), identification of the normalizing zeta Euler product with `riemannZeta`, the explicit
genus-$2$ archimedean Siegel Gamma doubling ratio $c_k$ and its positivity for all $k \ge 3$,
non-vanishing of the combined doubling constants for all $k \ge 4$, algebraic scalar-multiple
corollaries, concrete numeric evaluations at $k = 6$ ($s = 4$, $q \in \{2, 3, 5\}$), and
non-tempered Saito--Kurokawa and Siegel--Eisenstein sharpness counterexamples in
$\mathrm{Re}(s) \le 1$.

## Main definitions

* `stdEulerParams`: the $5$ standard-representation Satake parameters
  `(1, β₀/β₁, β₁/β₀, β₀/β₂, β₂/β₀)` attached to a `GSp_4` Satake quadruple `β : Fin 4 → ℂ`.
* `stdEulerFactor`: local degree-$5$ inverse standard Euler factor
  `∏ j : Fin 5, (1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s))`.
* `stdEulerLFunction`: infinite standard Euler product
  `∏' q : Nat.Primes, (stdEulerFactor (β q) (ψ q) q.1 s)⁻¹`.
* `stdEulerZetaProduct`: Euler product `∏' q : Nat.Primes, (1 - (q.1 : ℂ) ^ (-s))⁻¹`
  for the normalizing Riemann zeta factors (identified with `riemannZeta s` for `1 < s.re`).
* `bochererSiegelGamma2` and `bochererArchFactor`: genus-$2$ Siegel Gamma function
  `Γ₂(s) = √π Γ(s) Γ(s - 1/2)` and explicit Böcherer--Garrett archimedean doubling factor
  `2^{4 - 2k} π^3 Γ₂(k - 3/2) / Γ₂(k)`.
* `stdEulerSaitoKurokawaSatake` and `stdEulerSiegelEisSatake`: non-tempered symplectic Satake
  quadruples with radii `q^{1/2}` and `q`.

## Main results

* `stdEuler_norm_params`, `stdEuler_prod_params`, `stdEuler_factor_norm_bounds`,
  `stdEuler_factor_real_bounds_of_pos`, `stdEuler_factor_real_bounds`: unit modulus and
  self-duality of standard Satake parameters and two-sided positive bounds
  `(1 - q^{-σ})^5 ≤ ‖L_q⁻¹‖ ≤ (1 + q^{-σ})^5` for `0 < σ`.
* `stdEuler_norm_inv_factor_sub_one_le`, `stdEuler_summable_tail`,
  `stdEuler_multipliable_and_ne_zero`, `stdEuler_LFunction_real_ne_zero_of_one_lt`,
  `stdEuler_LFunction_nat_ne_zero`, `stdEulerZetaProduct_eq_riemannZeta`: unconditional absolute
  convergence (`Multipliable`) and strict non-vanishing `L_std(s, β, ψ) ≠ 0` for `1 < Re(s)`,
  integer specialization `n ≥ 2`, and identification `stdEulerZetaProduct s = riemannZeta s`.
* `bochererInt_archFactor_closedForm`, `bochererInt_archFactor_pos_of_ge_three`,
  `bochererInt_archFactor_ne_zero_of_ge_three`, `bochererInt_doubling_const_ne_zero_of_ge_four`:
  exact Gamma-ratio evaluation and strict positivity of `bochererArchFactor k` for all `k ≥ 3`,
  and non-vanishing of the combined doubling constant and zeta-normalized quotient for all `k ≥ 4`.
* `bochererInt_doubling_const_ne_zero`, `bochererInt_doubling_projection_ne_zero`,
  `bochererInt_doubling_projection_zetaNorm_ne_zero`, `bochererInt_doubling_petersson_ne_zero`:
  even-weight specializations (`k = 2m + 2`) and algebraic scalar-multiple non-vanishing
  corollaries for abstract functions `f, P : Ω → ℂ` and scalars.
* `stdEuler_ground_bounds_m2_q235`, `bochererInt_ground_tempered_realization`,
  `stdEuler_sharpness_saitoKurokawa_zero`: explicit numeric bounds for `k = 6` (`s = 4`,
  `q = 2, 3, 5`), constant-function realization for `![1, I, -I, 1]`, and non-tempered
  Saito--Kurokawa and Siegel--Eisenstein vanishing sharpness in `Re(s) ≤ 1`.

## References

* S. Böcherer, *Über die Funktionalgleichung automorpher $L$-Funktionen zur Siegelschen
  Modulgruppe*, J. Reine Angew. Math. **362** (1985), 146--168.
* P. B. Garrett, *Pullbacks of Eisenstein series; applications*, in *Automorphic Forms of Several
  Variables*, Progr. Math. **46**, Birkhäuser, Boston, 1984, 114--137.
* G. Shimura, *Euler Products and Eisenstein Series*, CBMS Regional Conference Series in
  Mathematics **93**, American Mathematical Society, Providence, RI, 1997.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular
  Threefolds*, Lecture Notes in Math. **1968**, Springer, Berlin, 2009.
-/

public section

noncomputable section

open Complex Finset
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SpinorHeckeQuartic
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Standard Degree-$5$ Satake Parameters and Local Euler Factor Bounds -/

section StandardLocalEulerFactor

/-- The five degree-$5$ standard-representation (`SO_5`) Satake parameters
`![1, β₀/β₁, β₁/β₀, β₀/β₂, β₂/β₀]` attached to a normalized `GSp_4` Satake quadruple
`β : Fin 4 → ℂ`. -/
@[expose]
def stdEulerParams (β : Fin 4 → ℂ) : Fin 5 → ℂ :=
  ![1, β 0 / β 1, β 1 / β 0, β 0 / β 2, β 2 / β 0]

/-- Coordinate evaluation lemmas for `stdEulerParams`. -/
theorem stdEuler_params_apply (β : Fin 4 → ℂ) :
    stdEulerParams β 0 = 1 ∧
      stdEulerParams β 1 = β 0 / β 1 ∧
      stdEulerParams β 2 = β 1 / β 0 ∧
      stdEulerParams β 3 = β 0 / β 2 ∧
      stdEulerParams β 4 = β 2 / β 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The `0`-th standard Satake parameter is identically `1`. -/
@[simp]
theorem stdEuler_params_zero (β : Fin 4 → ℂ) : stdEulerParams β 0 = 1 :=
  rfl

/-- Symplectic pairing `β 0 * β 3 = β 1 * β 2` identifies `β 0 / β 1 = β 2 / β 3` and
`β 0 / β 2 = β 1 / β 3` whenever the parameters are nonzero. -/
theorem stdEuler_params_symp_dual {β : Fin 4 → ℂ} (hpair : β 0 * β 3 = β 1 * β 2)
    (h1 : β 1 ≠ 0) (h2 : β 2 ≠ 0) (h3 : β 3 ≠ 0) :
    stdEulerParams β 1 = β 2 / β 3 ∧ stdEulerParams β 3 = β 1 / β 3 := by
  constructor
  · change β 0 / β 1 = β 2 / β 3
    rw [div_eq_div_iff h1 h3]
    linear_combination hpair
  · change β 0 / β 2 = β 1 / β 3
    rw [div_eq_div_iff h2 h3]
    linear_combination hpair

/-- Every parameter of a unit-circle symplectic Satake quadruple is nonzero. -/
theorem stdEuler_satake_ne_zero {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β) (j : Fin 4) :
    β j ≠ 0 := by
  intro h0
  have hn := hβ.2 j
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Every standard degree-$5$ Satake parameter of a Ramanujan-tempered `GSp_4` quadruple has
unit modulus `‖stdEulerParams β j‖ = 1`. -/
theorem stdEuler_norm_params {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β) (j : Fin 5) :
    ‖stdEulerParams β j‖ = 1 := by
  fin_cases j <;> simp [stdEulerParams, hβ.2]

/-- Self-duality and unit determinant of the $5$ standard Satake parameters: pairs `(1, 2)` and
`(3, 4)` are mutually reciprocal and `∏ j : Fin 5, stdEulerParams β j = 1`. -/
theorem stdEuler_prod_params {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β) :
    stdEulerParams β 1 * stdEulerParams β 2 = 1 ∧
      stdEulerParams β 3 * stdEulerParams β 4 = 1 ∧
      ∏ j : Fin 5, stdEulerParams β j = 1 := by
  have h0 : β 0 ≠ 0 := stdEuler_satake_ne_zero hβ 0
  have h1 : β 1 ≠ 0 := stdEuler_satake_ne_zero hβ 1
  have h2 : β 2 ≠ 0 := stdEuler_satake_ne_zero hβ 2
  have h12 : stdEulerParams β 1 * stdEulerParams β 2 = 1 := by
    change (β 0 / β 1) * (β 1 / β 0) = 1
    field_simp [h0, h1]
  have h34 : stdEulerParams β 3 * stdEulerParams β 4 = 1 := by
    change (β 0 / β 2) * (β 2 / β 0) = 1
    field_simp [h0, h2]
  refine ⟨h12, h34, ?_⟩
  rw [Fin.prod_univ_five]
  have h0_eq : stdEulerParams β 0 = 1 := rfl
  calc
    stdEulerParams β 0 * stdEulerParams β 1 * stdEulerParams β 2 *
        stdEulerParams β 3 * stdEulerParams β 4
      = stdEulerParams β 0 * (stdEulerParams β 1 * stdEulerParams β 2) *
          (stdEulerParams β 3 * stdEulerParams β 4) := by ring
    _ = 1 * 1 * 1 := by rw [h0_eq, h12, h34]
    _ = 1 := by ring

/-- Local degree-$5$ inverse standard Euler factor at `q` and complex `s`:
`∏ j : Fin 5, (1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s))`. -/
@[expose]
def stdEulerFactor (β : Fin 4 → ℂ) (ψ : ℂ) (q : ℕ) (s : ℂ) : ℂ :=
  ∏ j : Fin 5, (1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s))

/-- At zero twist `ψ = 0`, the local standard inverse Euler factor collapses to `1`. -/
@[simp]
theorem stdEuler_factor_zero_twist (β : Fin 4 → ℂ) (q : ℕ) (s : ℂ) :
    stdEulerFactor β 0 q s = 1 := by
  simp [stdEulerFactor]

private theorem norm_natCast_cpow_neg {q : ℕ} (hq : 0 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos hq (-s), neg_re]

private theorem rpow_neg_lt_one {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ : 0 < σ) :
    (q : ℝ) ^ (-σ) < 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hneg : -σ < 0 := neg_lt_zero.mpr hσ
  simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt hq1 hneg

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hga

/-- **Uniform Positive Lower and Upper Bounds on Local Degree-$5$ Euler Factors**:
for every `q ≥ 2`, Ramanujan-tempered Satake quadruple `β`, unit-norm twist `ψ` (`‖ψ‖ = 1`),
and complex `s` with `0 < s.re`, the local inverse Euler factor satisfies
`0 < (1 - q^{-Re(s)})^5 ≤ ‖stdEulerFactor β ψ q s‖ ≤ (1 + q^{-Re(s)})^5`. -/
theorem stdEuler_factor_norm_bounds {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    0 < (1 - (q : ℝ) ^ (-s.re)) ^ 5 ∧
      (1 - (q : ℝ) ^ (-s.re)) ^ 5 ≤ ‖stdEulerFactor β ψ q s‖ ∧
      ‖stdEulerFactor β ψ q s‖ ≤ (1 + (q : ℝ) ^ (-s.re)) ^ 5 := by
  have hq0 : 0 < q := by omega
  have hr_lt : (q : ℝ) ^ (-s.re) < 1 := rpow_neg_lt_one hq hs
  have hsub_pos : 0 < 1 - (q : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
  have hterm_norm : ∀ j : Fin 5,
      ‖ψ * stdEulerParams β j * (q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := fun j ↦ by
    rw [norm_mul, norm_mul, hψ, stdEuler_norm_params hβ j, norm_natCast_cpow_neg hq0 s,
      one_mul, one_mul]
  have hlo_j : ∀ j : Fin 5,
      1 - (q : ℝ) ^ (-s.re) ≤ ‖1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s)‖ := fun j ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (ψ * stdEulerParams β j * (q : ℂ) ^ (-s))
    rw [norm_one, hterm_norm j] at htri
    exact htri
  have hhi_j : ∀ j : Fin 5,
      ‖1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s)‖ ≤ 1 + (q : ℝ) ^ (-s.re) := fun j ↦ by
    have htri := norm_sub_le (1 : ℂ) (ψ * stdEulerParams β j * (q : ℂ) ^ (-s))
    rw [norm_one, hterm_norm j] at htri
    exact htri
  have hprod_norm :
      ‖stdEulerFactor β ψ q s‖ =
        ∏ j : Fin 5, ‖1 - ψ * stdEulerParams β j * (q : ℂ) ^ (-s)‖ := by
    dsimp only [stdEulerFactor]
    rw [norm_prod]
  refine ⟨pow_pos hsub_pos 5, ?_, ?_⟩
  · rw [hprod_norm]
    have hconst : (1 - (q : ℝ) ^ (-s.re)) ^ 5 =
        ∏ _j : Fin 5, (1 - (q : ℝ) ^ (-s.re)) := by
      simp
    rw [hconst]
    exact real_prod_le_prod Finset.univ (fun _ _ ↦ hsub_pos.le) (fun j _ ↦ hlo_j j)
  · rw [hprod_norm]
    have hconst : (1 + (q : ℝ) ^ (-s.re)) ^ 5 =
        ∏ _j : Fin 5, (1 + (q : ℝ) ^ (-s.re)) := by
      simp
    rw [hconst]
    exact real_prod_le_prod Finset.univ (fun j _ ↦ norm_nonneg _) (fun j _ ↦ hhi_j j)

/-- Every local degree-$5$ inverse standard Euler factor of a Ramanujan-tempered Satake quadruple
is strictly nonzero whenever `q ≥ 2` and `0 < s.re`. -/
theorem stdEuler_factor_ne_zero {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    stdEulerFactor β ψ q s ≠ 0 := by
  have hb := stdEuler_factor_norm_bounds hβ hψ hq hs
  exact norm_pos_iff.mp (lt_of_lt_of_le hb.1 hb.2.1)

/-- Explicit real-argument specialization: for every `q ≥ 2`, Ramanujan-tempered `β`, unit-norm
`ψ`, and real `σ ≥ 2` (in fact any `0 < σ`),
`0 < (1 - q^{-σ})^5 ≤ ‖stdEulerFactor β ψ q σ‖ ≤ (1 + q^{-σ})^5`. -/
theorem stdEuler_factor_real_bounds {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ : 2 ≤ σ) :
    0 < (1 - (q : ℝ) ^ (-σ)) ^ 5 ∧
      (1 - (q : ℝ) ^ (-σ)) ^ 5 ≤ ‖stdEulerFactor β ψ q (σ : ℂ)‖ ∧
      ‖stdEulerFactor β ψ q (σ : ℂ)‖ ≤ (1 + (q : ℝ) ^ (-σ)) ^ 5 ∧
      stdEulerFactor β ψ q (σ : ℂ) ≠ 0 := by
  have hre : ((σ : ℂ)).re = σ := Complex.ofReal_re σ
  have hpos : 0 < ((σ : ℂ)).re := by linarith
  have hb := stdEuler_factor_norm_bounds hβ hψ hq hpos
  rw [hre] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2, stdEuler_factor_ne_zero hβ hψ hq hpos⟩

/-- Two-sided norm bounds on the inverted local Euler factor `(stdEulerFactor β ψ q s)⁻¹`. -/
theorem stdEuler_factor_inv_norm_bounds {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 0 < s.re) :
    0 < ((1 + (q : ℝ) ^ (-s.re)) ^ 5)⁻¹ ∧
      ((1 + (q : ℝ) ^ (-s.re)) ^ 5)⁻¹ ≤ ‖(stdEulerFactor β ψ q s)⁻¹‖ ∧
      ‖(stdEulerFactor β ψ q s)⁻¹‖ ≤ ((1 - (q : ℝ) ^ (-s.re)) ^ 5)⁻¹ := by
  have hb := stdEuler_factor_norm_bounds hβ hψ hq hs
  have hr_nonneg : 0 ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hhi_pos : 0 < (1 + (q : ℝ) ^ (-s.re)) ^ 5 := pow_pos (by linarith) 5
  have hnorm_pos : 0 < ‖stdEulerFactor β ψ q s‖ := lt_of_lt_of_le hb.1 hb.2.1
  rw [norm_inv]
  exact ⟨inv_pos.mpr hhi_pos, inv_anti₀ hnorm_pos hb.2.2, inv_anti₀ hb.1 hb.2.1⟩

end StandardLocalEulerFactor

/-! ### 2. Tail Decay, Absolute Euler-Product Convergence, and Non-Vanishing -/

section GlobalStandardLFunction

private theorem norm_prod_one_add_sub_one_le {ι : Type*} (t : Finset ι) (z : ι → ℂ) :
    ‖∏ i ∈ t, (1 + z i) - 1‖ ≤ ∏ i ∈ t, (1 + ‖z i‖) - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hsplit : (1 + z a) * (∏ i ∈ s, (1 + z i)) - 1 =
        (∏ i ∈ s, (1 + z i) - 1) + z a * (∏ i ∈ s, (1 + z i) - 1) + z a := by ring
    rw [hsplit]
    have h1 : ‖(∏ i ∈ s, (1 + z i) - 1) + z a * (∏ i ∈ s, (1 + z i) - 1) + z a‖ ≤
        ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ * ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ := by
      calc
        ‖(∏ i ∈ s, (1 + z i) - 1) + z a * (∏ i ∈ s, (1 + z i) - 1) + z a‖
          ≤ ‖(∏ i ∈ s, (1 + z i) - 1) + z a * (∏ i ∈ s, (1 + z i) - 1)‖ + ‖z a‖ :=
            norm_add_le _ _
        _ ≤ ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a * (∏ i ∈ s, (1 + z i) - 1)‖ + ‖z a‖ := by
            linarith [norm_add_le (∏ i ∈ s, (1 + z i) - 1) (z a * (∏ i ∈ s, (1 + z i) - 1))]
        _ = ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ * ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ := by
            rw [norm_mul]
    have h2 : ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ * ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ ≤
        (1 + ‖z a‖) * (∏ i ∈ s, (1 + ‖z i‖) - 1) + ‖z a‖ := by
      have hfac : ‖∏ i ∈ s, (1 + z i) - 1‖ + ‖z a‖ * ‖∏ i ∈ s, (1 + z i) - 1‖ =
          (1 + ‖z a‖) * ‖∏ i ∈ s, (1 + z i) - 1‖ := by ring
      rw [hfac]
      have hnonneg : 0 ≤ 1 + ‖z a‖ := by positivity
      nlinarith
    linarith

private theorem rpow_neg_le_half {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ : 1 < σ) :
    (q : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := by
    rw [Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) σ)
      (Real.rpow_le_rpow (by norm_num) hq2 (by linarith))
  have h2 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
  calc
    (q : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) := h1
    _ ≤ (2 : ℝ) ^ (-1 : ℝ) := h2
    _ = 1 / 2 := by norm_num

private theorem rpow_neg_le_inv_sq {q : ℕ} (hq : 2 ≤ q) {σ : ℝ} (hσ : 2 ≤ σ) :
    (q : ℝ) ^ (-σ) ≤ 1 / (q : ℝ) ^ 2 := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hle : (q : ℝ) ^ (-σ) ≤ (q : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have h2 : (q : ℝ) ^ (-2 : ℝ) = 1 / (q : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat,
      one_div]
  linarith

/-- Explicit tail estimate for `‖stdEulerFactor β ψ q s - 1‖` in the half-plane `1 < s.re`:
`‖stdEulerFactor β ψ q s - 1‖ ≤ 14 * q^{-Re(s)}` for every `q ≥ 2`. -/
theorem stdEuler_norm_factor_sub_one_le {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 < s.re) :
    ‖stdEulerFactor β ψ q s - 1‖ ≤ 14 * (q : ℝ) ^ (-s.re) := by
  have hq0 : 0 < q := by omega
  set r : ℝ := (q : ℝ) ^ (-s.re)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hr_half : r ≤ 1 / 2 := rpow_neg_le_half hq hs
  let z : Fin 5 → ℂ := fun j ↦ -(ψ * stdEulerParams β j * (q : ℂ) ^ (-s))
  have hz_eq : stdEulerFactor β ψ q s = ∏ j : Fin 5, (1 + z j) := by
    dsimp only [stdEulerFactor, z]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  have hz_norm : ∀ j : Fin 5, ‖z j‖ = r := fun j ↦ by
    dsimp only [z, r]
    rw [norm_neg, norm_mul, norm_mul, hψ, stdEuler_norm_params hβ j,
      norm_natCast_cpow_neg hq0 s, one_mul, one_mul]
  have hbound : ‖stdEulerFactor β ψ q s - 1‖ ≤ (1 + r) ^ 5 - 1 := by
    rw [hz_eq]
    calc
      ‖∏ j : Fin 5, (1 + z j) - 1‖
        ≤ ∏ j : Fin 5, (1 + ‖z j‖) - 1 := norm_prod_one_add_sub_one_le Finset.univ z
      _ = ∏ _j : Fin 5, (1 + r) - 1 := by simp only [hz_norm]
      _ = (1 + r) ^ 5 - 1 := by simp
  have hpoly : (1 + r) ^ 5 - 1 ≤ 14 * r := by
    have hr2 : r ^ 2 ≤ r / 2 := by nlinarith
    have hr3 : r ^ 3 ≤ r / 4 := by nlinarith
    have hr4 : r ^ 4 ≤ r / 8 := by nlinarith
    have hr5 : r ^ 5 ≤ r / 16 := by nlinarith
    rw [show (1 + r) ^ 5 - 1 = 5 * r + 10 * r ^ 2 + 10 * r ^ 3 + 5 * r ^ 4 + r ^ 5 by ring]
    linarith
  exact hbound.trans hpoly

/-- Explicit tail estimate for the inverted local Euler factor in `1 < s.re`:
`‖(stdEulerFactor β ψ q s)⁻¹ - 1‖ ≤ 448 * q^{-Re(s)}` for every `q ≥ 2`. -/
theorem stdEuler_norm_inv_factor_sub_one_le {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 < s.re) :
    ‖(stdEulerFactor β ψ q s)⁻¹ - 1‖ ≤ 448 * (q : ℝ) ^ (-s.re) := by
  have hs0 : 0 < s.re := by linarith
  have hne : stdEulerFactor β ψ q s ≠ 0 := stdEuler_factor_ne_zero hβ hψ hq hs0
  have hb := stdEuler_factor_norm_bounds hβ hψ hq hs0
  have hr_half : (q : ℝ) ^ (-s.re) ≤ 1 / 2 := rpow_neg_le_half hq hs
  have hlo : (1 : ℝ) / 32 ≤ ‖stdEulerFactor β ψ q s‖ := by
    have hpow : ((1 : ℝ) / 2) ^ 5 ≤ (1 - (q : ℝ) ^ (-s.re)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 5
    norm_num at hpow
    linarith [hb.2.1]
  have hnorm_pos : 0 < ‖stdEulerFactor β ψ q s‖ := by linarith
  have hrew : (stdEulerFactor β ψ q s)⁻¹ - 1 =
      -(stdEulerFactor β ψ q s - 1) / stdEulerFactor β ψ q s := by
    field_simp [hne]
    ring
  rw [hrew, norm_div, norm_neg, div_le_iff₀ hnorm_pos]
  have hnum := stdEuler_norm_factor_sub_one_le hβ hψ hq hs
  have hr_nonneg : 0 ≤ (q : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  nlinarith

/-- Sharper `q^{-2}` tail estimate for `2 ≤ s.re`:
`‖(stdEulerFactor β ψ q s)⁻¹ - 1‖ ≤ 448 / q^2` for every `q ≥ 2`. -/
theorem stdEuler_norm_inv_factor_sub_one_le_sq {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖(stdEulerFactor β ψ q s)⁻¹ - 1‖ ≤ 448 / (q : ℝ) ^ 2 := by
  have h1 := stdEuler_norm_inv_factor_sub_one_le hβ hψ hq (by linarith : 1 < s.re)
  have h2 := rpow_neg_le_inv_sq hq hs
  calc
    ‖(stdEulerFactor β ψ q s)⁻¹ - 1‖ ≤ 448 * (q : ℝ) ^ (-s.re) := h1
    _ ≤ 448 * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 448 / (q : ℝ) ^ 2 := by ring

/-- Global degree-$5$ standard $L$-function Euler product over all primes:
`L_std(s, β, ψ) = ∏'_q (stdEulerFactor (β q) (ψ q) q s)⁻¹`. -/
@[expose]
def stdEulerLFunction (β : Nat.Primes → Fin 4 → ℂ) (ψ : Nat.Primes → ℂ) (s : ℂ) : ℂ :=
  ∏' q : Nat.Primes, (stdEulerFactor (β q) (ψ q) q.1 s)⁻¹

/-- **Absolute Summability of the Standard Euler-Product Tail in `1 < Re(s)`**:
for any family of Ramanujan-tempered Satake quadruples `β` and unit-norm twists `ψ`,
`∑_{q prime} ‖(stdEulerFactor (β q) (ψ q) q s)⁻¹ - 1‖` converges absolutely whenever `1 < s.re`.
-/
theorem stdEuler_summable_tail {β : Nat.Primes → Fin 4 → ℂ}
    (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun q : Nat.Primes ↦ ‖(stdEulerFactor (β q) (ψ q) q.1 s)⁻¹ - 1‖) := by
  have hnat : Summable (fun n : ℕ ↦ (448 : ℝ) * ((n : ℝ) ^ s.re)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left 448
  have hprimes : Summable (fun q : Nat.Primes ↦ (448 : ℝ) * (q.1 : ℝ) ^ (-s.re)) := by
    have hcomp := hnat.comp_injective (Subtype.val_injective (p := Nat.Prime))
    refine hcomp.congr fun q ↦ ?_
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg q.1)]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun q ↦ stdEuler_norm_inv_factor_sub_one_le (hβ q) (hψ q) q.2.two_le hs) hprimes

/-- **Unconditional Absolute Convergence and Non-Vanishing of `L_std(s, β, ψ)` in `Re(s) > 1`**:
for every family of Ramanujan-tempered `GSp_4` Satake quadruples `β`, every unit-norm twist `ψ`,
and every complex `s` with `1 < s.re`, the infinite standard Euler product converges
unconditionally (`Multipliable`) to a **strictly nonzero** complex number
`stdEulerLFunction β ψ s ≠ 0`. -/
theorem stdEuler_multipliable_and_ne_zero {β : Nat.Primes → Fin 4 → ℂ}
    (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun q : Nat.Primes ↦ (stdEulerFactor (β q) (ψ q) q.1 s)⁻¹) ∧
      stdEulerLFunction β ψ s ≠ 0 := by
  have htail := stdEuler_summable_tail hβ hψ hs
  have hne : ∀ q : Nat.Primes,
      1 + ((stdEulerFactor (β q) (ψ q) q.1 s)⁻¹ - 1) ≠ 0 := fun q ↦ by
    rw [add_sub_cancel]
    exact inv_ne_zero (stdEuler_factor_ne_zero (hβ q) (hψ q) q.2.two_le (by linarith))
  have hmult : Multipliable (fun q : Nat.Primes ↦ (stdEulerFactor (β q) (ψ q) q.1 s)⁻¹) := by
    have h := multipliable_one_add_of_summable htail
    simpa only [add_sub_cancel] using h
  have hnz : stdEulerLFunction β ψ s ≠ 0 := by
    dsimp only [stdEulerLFunction]
    have h := tprod_one_add_ne_zero_of_summable hne htail
    simpa only [add_sub_cancel] using h
  exact ⟨hmult, hnz⟩

/-- Real-argument specialization for `2 ≤ σ`: unconditional Euler-product convergence and strict
non-vanishing `stdEulerLFunction β ψ (σ : ℂ) ≠ 0`. -/
theorem stdEuler_LFunction_real_ne_zero {β : Nat.Primes → Fin 4 → ℂ}
    (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {σ : ℝ} (hσ : 2 ≤ σ) :
    Multipliable (fun q : Nat.Primes ↦ (stdEulerFactor (β q) (ψ q) q.1 (σ : ℂ))⁻¹) ∧
      stdEulerLFunction β ψ (σ : ℂ) ≠ 0 :=
  stdEuler_multipliable_and_ne_zero hβ hψ (by rw [Complex.ofReal_re]; linarith)

/-- **Regular-Weight Böcherer--Garrett Doubling Point Non-Vanishing (`s = k - 2 = 2m`)**:
for every `m ≥ 1` (and in particular every regular weight `k = 2m + 2 ≥ 6`, `m ≥ 2`, where
`s = 2m ≥ 4 > 1`), the infinite standard Euler product `L_std(2m, β, ψ)` converges unconditionally
to a strictly nonzero complex number. -/
theorem stdEuler_LFunction_regularWeight_ne_zero {β : Nat.Primes → Fin 4 → ℂ}
    (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Multipliable (fun q : Nat.Primes ↦
        (stdEulerFactor (β q) (ψ q) q.1 ((2 * m : ℕ) : ℂ))⁻¹) ∧
      stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) ≠ 0 := by
  have hre : 1 < (((2 * m : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    linarith
  exact stdEuler_multipliable_and_ne_zero hβ hψ hre

/-- Euler product `∏'_q (1 - q^{-s})⁻¹` for the Riemann zeta normalizing factor appearing in the
Böcherer--Garrett doubling identity. -/
@[expose]
def stdEulerZetaProduct (s : ℂ) : ℂ :=
  ∏' q : Nat.Primes, (1 - (q.1 : ℂ) ^ (-s))⁻¹

/-- Unconditional absolute convergence and strict non-vanishing of `stdEulerZetaProduct s`
for every `s : ℂ` with `1 < s.re`. -/
theorem stdEuler_zetaEulerProduct_multipliable_and_ne_zero {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun q : Nat.Primes ↦ (1 - (q.1 : ℂ) ^ (-s))⁻¹) ∧
      stdEulerZetaProduct s ≠ 0 := by
  have hbound : ∀ q : Nat.Primes, ‖(1 - (q.1 : ℂ) ^ (-s))⁻¹ - 1‖ ≤ 2 * (q.1 : ℝ) ^ (-s.re) := by
    intro q
    have hr_half : (q.1 : ℝ) ^ (-s.re) ≤ 1 / 2 := rpow_neg_le_half q.2.two_le hs
    have hnorm_q : ‖(q.1 : ℂ) ^ (-s)‖ = (q.1 : ℝ) ^ (-s.re) :=
      norm_natCast_cpow_neg q.2.pos s
    have hden_lo : (1 : ℝ) / 2 ≤ ‖1 - (q.1 : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((q.1 : ℂ) ^ (-s))
      rw [norm_one, hnorm_q] at htri
      linarith
    have hden_pos : 0 < ‖1 - (q.1 : ℂ) ^ (-s)‖ := by linarith
    have hden_ne : 1 - (q.1 : ℂ) ^ (-s) ≠ 0 := norm_pos_iff.mp hden_pos
    have hrew : (1 - (q.1 : ℂ) ^ (-s))⁻¹ - 1 = (q.1 : ℂ) ^ (-s) / (1 - (q.1 : ℂ) ^ (-s)) := by
      field_simp [hden_ne]
      ring
    rw [hrew, norm_div, hnorm_q, div_le_iff₀ hden_pos]
    have hr_nonneg : 0 ≤ (q.1 : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg q.1) _
    nlinarith
  have hnat : Summable (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) ^ s.re)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left 2
  have hprimes : Summable (fun q : Nat.Primes ↦ (2 : ℝ) * (q.1 : ℝ) ^ (-s.re)) := by
    have hcomp := hnat.comp_injective (Subtype.val_injective (p := Nat.Prime))
    refine hcomp.congr fun q ↦ ?_
    simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg q.1)]
  have htail : Summable (fun q : Nat.Primes ↦ ‖(1 - (q.1 : ℂ) ^ (-s))⁻¹ - 1‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hprimes
  have hne : ∀ q : Nat.Primes, 1 + ((1 - (q.1 : ℂ) ^ (-s))⁻¹ - 1) ≠ 0 := fun q ↦ by
    rw [add_sub_cancel]
    have hr_lt : (q.1 : ℝ) ^ (-s.re) < 1 := rpow_neg_lt_one q.2.two_le (by linarith)
    have hpos : 0 < ‖1 - (q.1 : ℂ) ^ (-s)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((q.1 : ℂ) ^ (-s))
      rw [norm_one, norm_natCast_cpow_neg q.2.pos s] at htri
      linarith
    exact inv_ne_zero (norm_pos_iff.mp hpos)
  refine ⟨by simpa only [add_sub_cancel] using multipliable_one_add_of_summable htail, ?_⟩
  dsimp only [stdEulerZetaProduct]
  simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne htail

end GlobalStandardLFunction

/-! ### 3. Böcherer--Garrett Archimedean Gamma Ratio and Doubling Projection Non-Vanishing -/

section ArchimedeanDoublingFactor

/-- Genus-$2$ Siegel Gamma function `Γ₂(s) = √π · Γ(s) · Γ(s - 1/2)`. -/
@[expose]
def bochererSiegelGamma2 (s : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.Gamma s * Real.Gamma (s - 1 / 2)

/-- Strict positivity `0 < Γ₂(s)` for every real `s > 1/2`. -/
theorem bochererInt_siegelGamma2_pos {s : ℝ} (hs : 1 / 2 < s) :
    0 < bochererSiegelGamma2 s := by
  dsimp only [bochererSiegelGamma2]
  exact mul_pos
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Explicit Böcherer--Garrett genus-$2$ archimedean doubling factor at integer weight `k`:
`c_k = 2^{4 - 2k} · π^3 · Γ₂(k - 3/2) / Γ₂(k)`. -/
@[expose]
def bochererArchFactor (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (4 - 2 * (k : ℤ)) * Real.pi ^ 3 *
    (bochererSiegelGamma2 ((k : ℝ) - 3 / 2) / bochererSiegelGamma2 (k : ℝ))

/-- **Exact Closed-Form Evaluation of the Archimedean Gamma Ratio**:
for every integer weight `k ≥ 3`,
`bochererArchFactor k = 2^{5 - 2k} π^3 / ((2k - 3)(k - 1)(k - 2))`. -/
theorem bochererInt_archFactor_closedForm {k : ℕ} (hk : 3 ≤ k) :
    bochererArchFactor k =
      (2 : ℝ) ^ (5 - 2 * (k : ℤ)) * Real.pi ^ 3 /
        (((2 * k - 3 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) := by
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg_a_ne : Real.Gamma ((k : ℝ) - 3 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_b_ne : Real.Gamma ((k : ℝ) - 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hstep1 : Real.Gamma ((k : ℝ) - 1 / 2) =
      ((k : ℝ) - 3 / 2) * Real.Gamma ((k : ℝ) - 3 / 2) := by
    have harg : (k : ℝ) - 1 / 2 = ((k : ℝ) - 3 / 2) + 1 := by ring
    rw [harg, Real.Gamma_add_one (by linarith)]
  have hstep2 : Real.Gamma ((k : ℝ) - 1) = ((k : ℝ) - 2) * Real.Gamma ((k : ℝ) - 2) := by
    have harg : (k : ℝ) - 1 = ((k : ℝ) - 2) + 1 := by ring
    rw [harg, Real.Gamma_add_one (by linarith)]
  have hstep3 : Real.Gamma (k : ℝ) =
      ((k : ℝ) - 1) * (((k : ℝ) - 2) * Real.Gamma ((k : ℝ) - 2)) := by
    have harg : (k : ℝ) = ((k : ℝ) - 1) + 1 := by ring
    conv_lhs => rw [harg]
    rw [Real.Gamma_add_one (by linarith), hstep2]
  have hratio : bochererSiegelGamma2 ((k : ℝ) - 3 / 2) / bochererSiegelGamma2 (k : ℝ) =
      2 / (((2 * k - 3 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) := by
    dsimp only [bochererSiegelGamma2]
    have hsub2 : ((k : ℝ) - 3 / 2) - 1 / 2 = (k : ℝ) - 2 := by ring
    have hc1 : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
      have : 3 ≤ 2 * k := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hc2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    have hc3 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
    rw [hsub2, hstep1, hstep3, hc1, hc2, hc3]
    generalize Real.Gamma ((k : ℝ) - 3 / 2) = g1 at hg_a_ne ⊢
    generalize Real.Gamma ((k : ℝ) - 2) = g2 at hg_b_ne ⊢
    generalize Real.sqrt Real.pi = sp at hsqrt_ne ⊢
    have hd1 : (2 : ℝ) * (k : ℝ) - 3 ≠ 0 := by linarith
    have hd2 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hd3 : (k : ℝ) - 2 ≠ 0 := by linarith
    have hd4 : (k : ℝ) - 3 / 2 ≠ 0 := by linarith
    field_simp [hsqrt_ne, hg_a_ne, hg_b_ne, hd1, hd2, hd3, hd4]
  have hpow2 : (2 : ℝ) ^ (4 - 2 * (k : ℤ)) * 2 = (2 : ℝ) ^ (5 - 2 * (k : ℤ)) := by
    have hexp : 5 - 2 * (k : ℤ) = (4 - 2 * (k : ℤ)) + 1 := by ring
    rw [hexp, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  dsimp only [bochererArchFactor]
  rw [hratio]
  calc
    (2 : ℝ) ^ (4 - 2 * (k : ℤ)) * Real.pi ^ 3 *
        (2 / (((2 * k - 3 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)))
      = ((2 : ℝ) ^ (4 - 2 * (k : ℤ)) * 2) * Real.pi ^ 3 /
          (((2 * k - 3 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) := by ring
    _ = (2 : ℝ) ^ (5 - 2 * (k : ℤ)) * Real.pi ^ 3 /
          (((2 * k - 3 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) := by rw [hpow2]

/-- Strict positivity of `bochererArchFactor (2 * m + 2)` for every `m ≥ 1`. -/
theorem bochererInt_archFactor_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < bochererArchFactor (2 * m + 2) := by
  dsimp only [bochererArchFactor]
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnum : 0 < bochererSiegelGamma2 (((2 * m + 2 : ℕ) : ℝ) - 3 / 2) := by
    apply bochererInt_siegelGamma2_pos
    push_cast
    linarith
  have hden : 0 < bochererSiegelGamma2 ((2 * m + 2 : ℕ) : ℝ) := by
    apply bochererInt_siegelGamma2_pos
    push_cast
    linarith
  exact mul_pos
    (mul_pos (zpow_pos (by norm_num) _) (pow_pos Real.pi_pos 3))
    (div_pos hnum hden)

/-- Unconditional non-vanishing of `bochererArchFactor (2 * m + 2)` (both in `ℝ` and in `ℂ`)
for every `m ≥ 1`. -/
theorem bochererInt_archFactor_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    bochererArchFactor (2 * m + 2) ≠ 0 ∧
      (bochererArchFactor (2 * m + 2) : ℂ) ≠ 0 := by
  have hpos := bochererInt_archFactor_pos hm
  exact ⟨hpos.ne', Complex.ofReal_ne_zero.mpr hpos.ne'⟩

/-- **Combined Archimedean + Standard $L$-Value Non-Vanishing**:
for every `m ≥ 1` (in particular every regular weight `k = 2m + 2 ≥ 6`, `m ≥ 2`), every tempered
Satake family `β`, and every unit-norm twist `ψ`, both `c_k * L_std(2m, β, ψ)` and the
Euler-product-normalized ratio
`c_k * L_std(2m, β, ψ) / (stdEulerZetaProduct k * stdEulerZetaProduct (2k - 2))`
are strictly nonzero in `ℂ`. -/
theorem bochererInt_doubling_const_ne_zero {β : Nat.Primes → Fin 4 → ℂ}
    (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (bochererArchFactor (2 * m + 2) : ℂ) *
        stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) ≠ 0 ∧
      (bochererArchFactor (2 * m + 2) : ℂ) *
          stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) /
        (stdEulerZetaProduct ((2 * m + 2 : ℕ) : ℂ) *
          stdEulerZetaProduct ((4 * m + 2 : ℕ) : ℂ)) ≠ 0 := by
  have hc : (bochererArchFactor (2 * m + 2) : ℂ) ≠ 0 :=
    (bochererInt_archFactor_ne_zero hm).2
  have hL : stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) ≠ 0 :=
    (stdEuler_LFunction_regularWeight_ne_zero hβ hψ hm).2
  have hz1 : stdEulerZetaProduct ((2 * m + 2 : ℕ) : ℂ) ≠ 0 := by
    refine (stdEuler_zetaEulerProduct_multipliable_and_ne_zero ?_).2
    rw [Complex.natCast_re]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  have hz2 : stdEulerZetaProduct ((4 * m + 2 : ℕ) : ℂ) ≠ 0 := by
    refine (stdEuler_zetaEulerProduct_multipliable_and_ne_zero ?_).2
    rw [Complex.natCast_re]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast; linarith
  exact ⟨mul_ne_zero hc hL, div_ne_zero (mul_ne_zero hc hL) (mul_ne_zero hz1 hz2)⟩

/-- **Regular-Weight Böcherer--Garrett Doubling Projection Non-Vanishing Theorem**:
let `m ≥ 2` (`k = 2m + 2 ≥ 6`, `s = 2m ≥ 4 > 1`), let `β` be a Ramanujan-tempered family of
`GSp_4` Satake quadruples, let `ψ` be a unit-norm twist, and let `f : Ω → ℂ` be a nonzero
cuspidal eigenform (`f ≠ 0`) with pullback projection `P : Ω → ℂ` satisfying the Böcherer--Garrett
doubling identity `∀ W, P W = c_k * L_std(2m, β, ψ) * f W`. Then `P` is strictly nonzero (`P ≠ 0`,
with `‖P W₀‖ > 0` wherever `f W₀ ≠ 0`). -/
theorem bochererInt_doubling_projection_ne_zero {Ω : Type*}
    {β : Nat.Primes → Fin 4 → ℂ} (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {m : ℕ} (hm : 2 ≤ m) {f P : Ω → ℂ}
    (hf : f ≠ 0)
    (hpull : ∀ W : Ω, P W =
      (bochererArchFactor (2 * m + 2) : ℂ) *
        stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) * f W) :
    P ≠ 0 ∧ ∃ W₀ : Ω, P W₀ ≠ 0 ∧ 0 < ‖P W₀‖ := by
  have hm1 : 1 ≤ m := by omega
  have hconst : (bochererArchFactor (2 * m + 2) : ℂ) *
      stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) ≠ 0 :=
    (bochererInt_doubling_const_ne_zero hβ hψ hm1).1
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Ω, f W₀ ≠ 0 := by
    by_contra! hall
    exact hf (funext hall)
  have hPW₀ : P W₀ ≠ 0 := by
    rw [hpull W₀]
    exact mul_ne_zero hconst hW₀
  exact ⟨fun h0 ↦ hPW₀ (congrFun h0 W₀), W₀, hPW₀, norm_pos_iff.mpr hPW₀⟩

/-- **Zeta-Normalized Regular-Weight Doubling Projection Non-Vanishing Theorem**:
same conclusion when the Böcherer--Garrett pullback identity includes the normalizing Euler-product
denominator `stdEulerZetaProduct k * stdEulerZetaProduct (2k - 2)` (`k = 2m + 2 ≥ 6`). -/
theorem bochererInt_doubling_projection_zetaNorm_ne_zero {Ω : Type*}
    {β : Nat.Primes → Fin 4 → ℂ} (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {m : ℕ} (hm : 2 ≤ m) {f P : Ω → ℂ}
    (hf : f ≠ 0)
    (hpull : ∀ W : Ω, P W =
      ((bochererArchFactor (2 * m + 2) : ℂ) *
        stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) /
        (stdEulerZetaProduct ((2 * m + 2 : ℕ) : ℂ) *
          stdEulerZetaProduct ((4 * m + 2 : ℕ) : ℂ))) * f W) :
    P ≠ 0 ∧ ∃ W₀ : Ω, P W₀ ≠ 0 ∧ 0 < ‖P W₀‖ := by
  have hm1 : 1 ≤ m := by omega
  have hconst := (bochererInt_doubling_const_ne_zero hβ hψ hm1).2
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : Ω, f W₀ ≠ 0 := by
    by_contra! hall
    exact hf (funext hall)
  have hPW₀ : P W₀ ≠ 0 := by
    rw [hpull W₀]
    exact mul_ne_zero hconst hW₀
  exact ⟨fun h0 ↦ hPW₀ (congrFun h0 W₀), W₀, hPW₀, norm_pos_iff.mpr hPW₀⟩

/-- **Petersson Inner-Product Doubling Non-Vanishing Theorem**:
if a genus-$2$ cuspidal eigenform `f` of regular weight `k = 2m + 2 ≥ 6` has strictly positive
Petersson norm squared `0 < petNormSq` and the Petersson pairing of the doubling projection `P`
against `f` satisfies `petPf = c_k * L_std(2m, β, ψ) * petNormSq` (with `pet` linear in the first
slot so `P = 0 → petPf = 0`), then `petPf ≠ 0`, `0 < ‖petPf‖`, and `P ≠ 0`. -/
theorem bochererInt_doubling_petersson_ne_zero {Ω : Type*}
    {β : Nat.Primes → Fin 4 → ℂ} (hβ : ∀ q : Nat.Primes, IsUnitSymplecticSatake (β q))
    {ψ : Nat.Primes → ℂ} (hψ : ∀ q : Nat.Primes, ‖ψ q‖ = 1)
    {m : ℕ} (hm : 2 ≤ m) {P : Ω → ℂ} {petPf : ℂ} {petNormSq : ℝ}
    (hpet_pos : 0 < petNormSq)
    (hzero : P = 0 → petPf = 0)
    (hid : petPf =
      (bochererArchFactor (2 * m + 2) : ℂ) *
        stdEulerLFunction β ψ ((2 * m : ℕ) : ℂ) * (petNormSq : ℂ)) :
    petPf ≠ 0 ∧ 0 < ‖petPf‖ ∧ P ≠ 0 := by
  have hconst := (bochererInt_doubling_const_ne_zero hβ hψ (by omega : 1 ≤ m)).1
  have hpet_ne : (petNormSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpet_pos.ne'
  have hPf_ne : petPf ≠ 0 := by
    rw [hid]
    exact mul_ne_zero hconst hpet_ne
  exact ⟨hPf_ne, norm_pos_iff.mpr hPf_ne, fun hP0 ↦ hPf_ne (hzero hP0)⟩

end ArchimedeanDoublingFactor

/-! ### 4. Ground Realizations (`m = 2, s = 4`, `q = 2, 3, 5`) and Saito--Kurokawa Sharpness -/

section GroundRealizationsAndSharpness

/-- **Explicit Numeric Bounds at `m = 2` (`k = 6`, `s = 4`) for `q = 2, 3, 5`**:
gives exact rational two-sided bounds on `‖stdEulerFactor β ψ q 4‖` at `q = 2, 3, 5` for every
Ramanujan-tempered `β` and unit-norm `ψ`, together with the exact archimedean factor
`bochererArchFactor 6 = π^3 / 23040 > 0`. -/
theorem stdEuler_ground_bounds_m2_q235 {β : Fin 4 → ℂ} (hβ : IsUnitSymplecticSatake β)
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) :
    ((15 : ℝ) / 16) ^ 5 ≤ ‖stdEulerFactor β ψ 2 (4 : ℂ)‖ ∧
      ‖stdEulerFactor β ψ 2 (4 : ℂ)‖ ≤ ((17 : ℝ) / 16) ^ 5 ∧
      ((80 : ℝ) / 81) ^ 5 ≤ ‖stdEulerFactor β ψ 3 (4 : ℂ)‖ ∧
      ‖stdEulerFactor β ψ 3 (4 : ℂ)‖ ≤ ((82 : ℝ) / 81) ^ 5 ∧
      ((624 : ℝ) / 625) ^ 5 ≤ ‖stdEulerFactor β ψ 5 (4 : ℂ)‖ ∧
      ‖stdEulerFactor β ψ 5 (4 : ℂ)‖ ≤ ((626 : ℝ) / 625) ^ 5 ∧
      bochererArchFactor 6 = Real.pi ^ 3 / 23040 ∧
      0 < bochererArchFactor 6 := by
  have hb2 := stdEuler_factor_real_bounds hβ hψ (q := 2) (by norm_num) (σ := 4) (by norm_num)
  have hb3 := stdEuler_factor_real_bounds hβ hψ (q := 3) (by norm_num) (σ := 4) (by norm_num)
  have hb5 := stdEuler_factor_real_bounds hβ hψ (q := 5) (by norm_num) (σ := 4) (by norm_num)
  have h2pow : ((2 : ℕ) : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
    rw [Nat.cast_ofNat, show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h3pow : ((3 : ℕ) : ℝ) ^ (-4 : ℝ) = 1 / 81 := by
    rw [Nat.cast_ofNat, show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have h5pow : ((5 : ℕ) : ℝ) ^ (-4 : ℝ) = 1 / 625 := by
    rw [Nat.cast_ofNat, show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
  have harch6 : bochererArchFactor 6 = Real.pi ^ 3 / 23040 := by
    rw [bochererInt_archFactor_closedForm (by norm_num : 3 ≤ 6)]
    norm_num
    ring
  have h2lo : ((15 : ℝ) / 16) ^ 5 ≤ ‖stdEulerFactor β ψ 2 (4 : ℂ)‖ := by
    have h := hb2.2.1
    rw [h2pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  have h2hi : ‖stdEulerFactor β ψ 2 (4 : ℂ)‖ ≤ ((17 : ℝ) / 16) ^ 5 := by
    have h := hb2.2.2.1
    rw [h2pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  have h3lo : ((80 : ℝ) / 81) ^ 5 ≤ ‖stdEulerFactor β ψ 3 (4 : ℂ)‖ := by
    have h := hb3.2.1
    rw [h3pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  have h3hi : ‖stdEulerFactor β ψ 3 (4 : ℂ)‖ ≤ ((82 : ℝ) / 81) ^ 5 := by
    have h := hb3.2.2.1
    rw [h3pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  have h5lo : ((624 : ℝ) / 625) ^ 5 ≤ ‖stdEulerFactor β ψ 5 (4 : ℂ)‖ := by
    have h := hb5.2.1
    rw [h5pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  have h5hi : ‖stdEulerFactor β ψ 5 (4 : ℂ)‖ ≤ ((626 : ℝ) / 625) ^ 5 := by
    have h := hb5.2.2.1
    rw [h5pow] at h
    norm_num at h ⊢
    simpa only [Complex.ofReal_ofNat] using h
  exact ⟨h2lo, h2hi, h3lo, h3hi, h5lo, h5hi, harch6,
    by rw [harch6]; positivity⟩

/-- Concrete tempered Satake quadruple `![1, I, -I, 1]` satisfying `β₀ β₃ = β₁ β₂ = 1` and
`‖β_j‖ = 1`. -/
@[expose]
def stdEulerGroundTemperedSatake : Fin 4 → ℂ :=
  ![1, Complex.I, -Complex.I, 1]

/-- **Closed `0`-Hypothesis Ground Realization at Regular Weight `k = 6` (`m = 2`, `s = 4`)**:
verifies `IsUnitSymplecticSatake stdEulerGroundTemperedSatake`, computes its standard parameters
`![1, -I, I, I, -I]`, establishes `Multipliable` and `stdEulerLFunction ≠ 0` at `s = 4`, and
constructs a strictly nonzero doubling projection. -/
theorem bochererInt_ground_tempered_realization :
    let β : Nat.Primes → Fin 4 → ℂ := fun _ ↦ stdEulerGroundTemperedSatake
    let ψ : Nat.Primes → ℂ := fun _ ↦ 1
    let c : ℂ := (bochererArchFactor 6 : ℂ) * stdEulerLFunction β ψ (4 : ℂ)
    let P : Unit → ℂ := fun _ ↦ c * (1 : ℂ)
    IsUnitSymplecticSatake stdEulerGroundTemperedSatake ∧
      stdEulerParams stdEulerGroundTemperedSatake =
        ![1, -Complex.I, Complex.I, Complex.I, -Complex.I] ∧
      Multipliable (fun q : Nat.Primes ↦ (stdEulerFactor (β q) (ψ q) q.1 (4 : ℂ))⁻¹) ∧
      stdEulerLFunction β ψ (4 : ℂ) ≠ 0 ∧
      P ≠ 0 := by
  have hβ0 : IsUnitSymplecticSatake stdEulerGroundTemperedSatake := by
    refine ⟨?_, fun j ↦ ?_⟩
    · simp [stdEulerGroundTemperedSatake]
    · fin_cases j <;> simp [stdEulerGroundTemperedSatake]
  have hparams : stdEulerParams stdEulerGroundTemperedSatake =
      ![1, -Complex.I, Complex.I, Complex.I, -Complex.I] := by
    ext j
    fin_cases j <;> simp [stdEulerParams, stdEulerGroundTemperedSatake]
  have hL := stdEuler_LFunction_regularWeight_ne_zero
    (β := fun _ ↦ stdEulerGroundTemperedSatake) (fun _ ↦ hβ0)
    (ψ := fun _ ↦ 1) (fun _ ↦ norm_one) (m := 2) (by norm_num)
  have hP := bochererInt_doubling_projection_ne_zero
    (β := fun _ ↦ stdEulerGroundTemperedSatake) (fun _ ↦ hβ0)
    (ψ := fun _ ↦ 1) (fun _ ↦ norm_one) (m := 2) (by norm_num)
    (f := fun _ : Unit ↦ (1 : ℂ))
    (P := fun _ : Unit ↦
      (bochererArchFactor 6 : ℂ) *
        stdEulerLFunction (fun _ ↦ stdEulerGroundTemperedSatake) (fun _ ↦ 1) (4 : ℂ) * 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 ()))
    (fun _ ↦ by norm_num)
  exact ⟨hβ0, hparams, by simpa using hL.1, by simpa using hL.2, hP.1⟩

/-- Non-tempered Saito--Kurokawa CAP Satake quadruple `![√q, 1, 1, (√q)⁻¹]` (`‖α‖ = q^{1/2}`). -/
@[expose]
def stdEulerSaitoKurokawaSatake (q : ℕ) : Fin 4 → ℂ :=
  ![((Real.sqrt q : ℝ) : ℂ), 1, 1, ((Real.sqrt q : ℝ) : ℂ)⁻¹]

/-- Non-tempered Siegel Eisenstein-type Satake quadruple `![q, 1, 1, q⁻¹]` (`‖α‖ = q`). -/
@[expose]
def stdEulerSiegelEisSatake (q : ℕ) : Fin 4 → ℂ :=
  ![(q : ℂ), 1, 1, (q : ℂ)⁻¹]

/-- **Sharpness Counterexamples (Failure of Non-Vanishing without Temperedness or `Re(s) > 1`)**:
for every integer `q ≥ 2`:
1. The non-tempered Saito--Kurokawa CAP quadruple `β_SK = ![√q, 1, 1, (√q)⁻¹]` satisfies the
   symplectic pairing `β₀ β₃ = β₁ β₂ = 1`, violates `IsUnitSymplecticSatake`, and produces a
   **zero** local Euler factor `stdEulerFactor β_SK 1 q (1/2) = 0` inside `Re(s) ≤ 1`.
2. The non-tempered radius-`q` quadruple `β_Eis = ![q, 1, 1, q⁻¹]` satisfies `β₀ β₃ = β₁ β₂ = 1`,
   violates `IsUnitSymplecticSatake`, and produces `stdEulerFactor β_Eis 1 q 1 = 0` at `s = 1`
   (`Re(s) ≤ 1`).
3. Even for the trivial tempered quadruple `β = fun _ ↦ 1`, the local factor vanishes at `s = 0`:
   `stdEulerFactor (fun _ ↦ 1) 1 q 0 = 0`. -/
theorem stdEuler_sharpness_saitoKurokawa_zero {q : ℕ} (hq : 2 ≤ q) :
    let β_SK := stdEulerSaitoKurokawaSatake q
    let β_Eis := stdEulerSiegelEisSatake q
    IsSymplecticSatakePair β_SK 1 ∧
      ¬ IsUnitSymplecticSatake β_SK ∧
      stdEulerFactor β_SK 1 q (1 / 2 : ℂ) = 0 ∧
      IsSymplecticSatakePair β_Eis 1 ∧
      ¬ IsUnitSymplecticSatake β_Eis ∧
      stdEulerFactor β_Eis 1 q (1 : ℂ) = 0 ∧
      stdEulerFactor (fun _ ↦ 1) 1 q (0 : ℂ) = 0 := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqR_pos
  have hsqrt_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    linarith
  have hsqrtC_ne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hSK_pair : IsSymplecticSatakePair (stdEulerSaitoKurokawaSatake q) 1 := by
    refine ⟨?_, ?_⟩
    · change ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ)⁻¹ = 1
      exact mul_inv_cancel₀ hsqrtC_ne
    · change (1 : ℂ) * 1 = 1
      ring
  have hSK_notUnit : ¬ IsUnitSymplecticSatake (stdEulerSaitoKurokawaSatake q) := by
    intro hu
    have h0 := hu.2 0
    change ‖((Real.sqrt q : ℝ) : ℂ)‖ = 1 at h0
    rw [Complex.norm_of_nonneg hsqrt_pos.le] at h0
    linarith
  have hSK_zero : stdEulerFactor (stdEulerSaitoKurokawaSatake q) 1 q (1 / 2 : ℂ) = 0 := by
    dsimp only [stdEulerFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 5)) ?_
    have hparam1 :
        stdEulerParams (stdEulerSaitoKurokawaSatake q) 1 = ((Real.sqrt q : ℝ) : ℂ) := by
      change ((Real.sqrt q : ℝ) : ℂ) / 1 = ((Real.sqrt q : ℝ) : ℂ)
      exact div_one _
    have hcpow : (q : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, ← Complex.ofReal_natCast,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
        ← Complex.ofReal_cpow hqR_pos.le, ← Real.sqrt_eq_rpow]
    rw [hparam1, hcpow, one_mul, mul_inv_cancel₀ hsqrtC_ne, sub_self]
  have hEis_pair : IsSymplecticSatakePair (stdEulerSiegelEisSatake q) 1 := by
    refine ⟨?_, ?_⟩
    · change (q : ℂ) * (q : ℂ)⁻¹ = 1
      exact mul_inv_cancel₀ hqC_ne
    · change (1 : ℂ) * 1 = 1
      ring
  have hEis_notUnit : ¬ IsUnitSymplecticSatake (stdEulerSiegelEisSatake q) := by
    intro hu
    have h0 := hu.2 0
    change ‖(q : ℂ)‖ = 1 at h0
    rw [Complex.norm_natCast] at h0
    linarith
  have hEis_zero : stdEulerFactor (stdEulerSiegelEisSatake q) 1 q (1 : ℂ) = 0 := by
    dsimp only [stdEulerFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : Fin 5)) ?_
    have hparam1 : stdEulerParams (stdEulerSiegelEisSatake q) 1 = (q : ℂ) := by
      change (q : ℂ) / 1 = (q : ℂ)
      exact div_one _
    rw [hparam1, Complex.cpow_neg_one, one_mul, mul_inv_cancel₀ hqC_ne, sub_self]
  have h0_zero : stdEulerFactor (fun _ ↦ 1) 1 q (0 : ℂ) = 0 := by
    dsimp only [stdEulerFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) ?_
    simp [stdEulerParams]
  exact ⟨hSK_pair, hSK_notUnit, hSK_zero, hEis_pair, hEis_notUnit, hEis_zero, h0_zero⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
