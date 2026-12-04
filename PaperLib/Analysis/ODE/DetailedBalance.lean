/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Detailed Balance, Complex Balance, and Boltzmann's H-Theorem for Mass-Action Networks

Canonical definitions and classical Lyapunov stability theorems for detailed-balanced and
complex-balanced mass-action chemical reaction networks on arbitrary species, complex, and
reaction index types `σ`, `κ`, `ρ`:

1. **Boltzmann / chemical free-energy H-function** `ODE.boltzmannH`:
   `H(c, cEq) = ∑ i, c i * (log (c i / cEq i) - 1)`, its variational lower bound
   `-∑ i, cEq i ≤ H(c, cEq)` with equality iff `c = cEq`, strict convexity on the positive
   orthant `ℝ_{>0}^σ`, and Fréchet/curve differentiation.
2. **Detailed balance & complex balance** on `ODE.MassActionNetwork`:
   `IsDetailedBalanced`, reparameterized detailed-balance drift `detailedBalanceDrift`,
   `IsComplexBalanced`, implication from detailed balance to complex balance, and the complex
   monomial flux identity.
3. **Classical H-theorems**:
   - Detailed-balance dissipation
     `dH/dt = -∑ j, wEq j * (ψ_{src(j)} - ψ_{tgt(j)}) * (log ψ_{src(j)} - log ψ_{tgt(j)}) ≤ 0`.
   - Complex-balance dissipation via the Horn--Jackson--Gorban auxiliary convex function
     `θ(λ) = ∑ j, wEq j * exp ⟨∇H, λ Y_{src(j)} + (1 - λ) Y_{tgt(j)}⟩` and
     `dH/dt = -θ'(1) ≤ 0`.
4. **Canonical witness**: `ODE.michaelisMentenNetwork` satisfies detailed balance and complex
   balance for compatible positive rate constants and equilibrium concentrations.

## Main declarations

- `ODE.boltzmannH`, `ODE.boltzmannH_def`, `ODE.boltzmannH_self`, `ODE.boltzmannH_ge_neg_sum`,
  `ODE.boltzmannH_eq_neg_sum_iff`, `ODE.strictConvexOn_boltzmannH`, `ODE.convexOn_boltzmannH`,
  `ODE.hasDerivAt_boltzmannH`.
- `ODE.MassActionNetwork.IsDetailedBalanced`, `ODE.MassActionNetwork.isDetailedBalanced_def`,
  `ODE.MassActionNetwork.detailedBalanceDrift`, `ODE.MassActionNetwork.detailedBalanceDrift_def`,
  `ODE.MassActionNetwork.IsComplexBalanced`, `ODE.MassActionNetwork.isComplexBalanced_def`,
  `ODE.MassActionNetwork.isDetailedBalanced_implies_isComplexBalanced`,
  `ODE.MassActionNetwork.sum_flux_complexMonomial_eq_of_isComplexBalanced`.
- `ODE.MassActionNetwork.hornJacksonAuxTheta`,
  `ODE.MassActionNetwork.hasDerivAt_boltzmannH_detailedBalance`,
  `ODE.MassActionNetwork.deriv_boltzmannH_detailedBalance_nonpos`,
  `ODE.MassActionNetwork.hasDerivAt_boltzmannH_complexBalance`,
  `ODE.MassActionNetwork.deriv_boltzmannH_complexBalance_nonpos`.
- `ODE.reversibleAssociationNetwork`, `ODE.reversibleAssociationNetwork_isDetailedBalanced`.
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped Matrix Topology

namespace ODE

/-! ## Boltzmann / Chemical Free-Energy H-Function -/

section BoltzmannH

variable {σ : Type*} [Fintype σ]

/-- Boltzmann / chemical free-energy Lyapunov function
`H(c, cEq) = ∑ i, c i * (Real.log (c i / cEq i) - 1)` for isothermal isochoric mixtures,
automatically satisfying `0 * (log 0 - 1) = 0` at zero concentrations. -/
noncomputable def boltzmannH (c cEq : σ → ℝ) : ℝ :=
  ∑ i : σ, c i * (Real.log (c i / cEq i) - 1)

theorem boltzmannH_def (c cEq : σ → ℝ) :
    boltzmannH c cEq = ∑ i : σ, c i * (Real.log (c i / cEq i) - 1) := rfl

@[simp, grind =] theorem boltzmannH_zero_left (cEq : σ → ℝ) :
    boltzmannH (0 : σ → ℝ) cEq = 0 := by
  simp [boltzmannH]

/-- At positive equilibrium concentrations `cEq`, `H(cEq, cEq) = -∑ i, cEq i`. -/
theorem boltzmannH_self {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) :
    boltzmannH cEq cEq = -∑ i : σ, cEq i := by
  rw [boltzmannH_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_self (hcEq i).ne', Real.log_one]
  ring

private lemma scalar_kl_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    0 ≤ x * (Real.log (x / y) - 1) + y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [hy.le]
  · have hratio : 0 < y / x := div_pos hy hx_pos
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div hy.ne' hx_pos.ne'] at hlog
    have hlog' : -(Real.log (x / y)) ≤ y / x - 1 := by
      rw [Real.log_div hx_pos.ne' hy.ne']; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog' hx_pos.le
    have hcancel : x * (y / x - 1) = y - x := by
      rw [mul_sub, mul_div_cancel₀ _ hx_pos.ne', mul_one]
    linarith

private lemma scalar_kl_eq_zero_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (Real.log (x / y) - 1) + y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ by subst hxy; rw [div_self hy.ne', Real.log_one]; ring⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp at h0; linarith
  · have hratio : 0 < y / x := div_pos hy hx_pos
    have hlog_eq : Real.log (y / x) = y / x - 1 := by
      have hdiv : (x * (Real.log (x / y) - 1) + y) / x = 0 := by rw [h0, zero_div]
      rw [add_div, mul_div_cancel_left₀ _ hx_pos.ne',
        Real.log_div hx_pos.ne' hy.ne'] at hdiv
      rw [Real.log_div hy.ne' hx_pos.ne']
      linarith
    have hr1 : y / x = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos hratio hne).ne hlog_eq
    exact ((div_eq_one_iff_eq hx_pos.ne').mp hr1).symm

/-- Global lower bound `-∑ i, cEq i ≤ boltzmannH c cEq` on the nonnegative orthant. -/
theorem boltzmannH_ge_neg_sum {c cEq : σ → ℝ} (hc : ∀ i, 0 ≤ c i) (hcEq : ∀ i, 0 < cEq i) :
    -∑ i : σ, cEq i ≤ boltzmannH c cEq := by
  rw [boltzmannH_def, neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ ↦ scalar_kl_nonneg (hc i) (hcEq i)

/-- Equality `-∑ i, cEq i = boltzmannH c cEq` holds on the nonnegative orthant iff `c = cEq`. -/
theorem boltzmannH_eq_neg_sum_iff {c cEq : σ → ℝ} (hc : ∀ i, 0 ≤ c i) (hcEq : ∀ i, 0 < cEq i) :
    boltzmannH c cEq = -∑ i : σ, cEq i ↔ c = cEq := by
  rw [boltzmannH_def, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ scalar_kl_nonneg (hc i) (hcEq i)]
  refine ⟨fun h ↦ funext fun i ↦ (scalar_kl_eq_zero_iff (hc i) (hcEq i)).mp (h i (mem_univ i)),
    fun h i _ ↦ (scalar_kl_eq_zero_iff (hc i) (hcEq i)).mpr (congrFun h i)⟩

private lemma hasDerivAt_log_div_const {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ Real.log (s / y)) ((x / y)⁻¹ * (1 / y)) x := by
  simpa only [Function.comp_def, id_eq] using
    (Real.hasDerivAt_log (div_pos hx hy).ne').comp x ((hasDerivAt_id x).div_const y)

private lemma hasDerivAt_scalar_boltzmannH {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ s * (Real.log (s / y) - 1)) (Real.log (x / y)) x := by
  have hsub : HasDerivAt (fun s : ℝ ↦ Real.log (s / y) - 1) ((x / y)⁻¹ * (1 / y)) x :=
    (hasDerivAt_log_div_const hy hx).sub_const 1
  have hmul : HasDerivAt (fun s : ℝ ↦ s * (Real.log (s / y) - 1))
      (1 * (Real.log (x / y) - 1) + x * ((x / y)⁻¹ * (1 / y))) x :=
    (hasDerivAt_id x).mul hsub
  have hsimp : 1 * (Real.log (x / y) - 1) + x * ((x / y)⁻¹ * (1 / y)) = Real.log (x / y) := by
    field_simp [hx.ne', hy.ne']
    ring
  rwa [hsimp] at hmul

private lemma strictConvexOn_scalar_boltzmannH {y : ℝ} (hy : 0 < y) :
    StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun s : ℝ ↦ s * (Real.log (s / y) - 1)) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_scalar_boltzmannH hy hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
      Function.comp_apply]
    have hd1 : deriv (fun s : ℝ ↦ s * (Real.log (s / y) - 1)) =ᶠ[𝓝 x]
        fun s : ℝ ↦ Real.log (s / y) := by
      filter_upwards [Ioi_mem_nhds hx] with s hs
      exact (hasDerivAt_scalar_boltzmannH hy hs).deriv
    rw [Filter.EventuallyEq.deriv_eq hd1, (hasDerivAt_log_div_const hy hx).deriv]
    exact mul_pos (inv_pos.mpr (div_pos hx hy)) (one_div_pos.mpr hy)

/-- `boltzmannH · cEq` is strictly convex on the strictly positive orthant `ℝ_{>0}^σ`. -/
theorem strictConvexOn_boltzmannH {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) :
    StrictConvexOn ℝ {c : σ → ℝ | ∀ i, 0 < c i} (fun c ↦ boltzmannH c cEq) := by
  have hconv : Convex ℝ {c : σ → ℝ | ∀ i, 0 < c i} := by
    intro x hx y hy a b ha hb hab i
    by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_add] at hab
      subst hab
      simpa using hy i
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  simp only [boltzmannH_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, ?_⟩
  · exact (strictConvexOn_scalar_boltzmannH (hcEq i)).convexOn.2 (hx i) (hy i) ha.le hb.le hab
  · exact (strictConvexOn_scalar_boltzmannH (hcEq i₀)).2 (hx i₀) (hy i₀) hi₀ ha hb hab

/-- `boltzmannH · cEq` is convex on the strictly positive orthant `ℝ_{>0}^σ`. -/
theorem convexOn_boltzmannH {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) :
    ConvexOn ℝ {c : σ → ℝ | ∀ i, 0 < c i} (fun c ↦ boltzmannH c cEq) :=
  (strictConvexOn_boltzmannH hcEq).convexOn

/-- Chain rule for `t ↦ boltzmannH (c t) cEq` along a differentiable positive curve `c`. -/
theorem hasDerivAt_boltzmannH {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i)
    {c : ℝ → σ → ℝ} {c' : σ → ℝ} {t : ℝ}
    (hct : ∀ i, 0 < c t i) (hc_deriv : HasDerivAt c c' t) :
    HasDerivAt (fun s ↦ boltzmannH (c s) cEq)
      (∑ i : σ, Real.log (c t i / cEq i) * c' i) t := by
  have hterm (i : σ) :
      HasDerivAt (fun s ↦ c s i * (Real.log (c s i / cEq i) - 1))
        (Real.log (c t i / cEq i) * c' i) t := by
    have hcoord : HasDerivAt (fun s ↦ c s i) (c' i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
        hc_deriv
    simpa only [Function.comp_def] using
      (hasDerivAt_scalar_boltzmannH (hcEq i) (hct i)).comp t hcoord
  exact HasDerivAt.fun_sum fun i _ ↦ hterm i

end BoltzmannH

/-! ## Detailed Balance and Complex Balance on Mass-Action Networks -/

namespace MassActionNetwork

section BalanceDefs

variable {σ κ ρ R : Type*} (M : MassActionNetwork σ κ ρ R)

/-- A mass-action network satisfies **detailed balance** at `cEq` if there is a reverse-reaction
involution `rev : ρ → ρ` swapping source and target complexes such that forward and reverse fluxes
coincide at `cEq`. -/
def IsDetailedBalanced [Fintype σ] [CommSemiring R] (cEq : σ → R) : Prop :=
  ∃ rev : ρ → ρ, (∀ j, rev (rev j) = j) ∧
    (∀ j, M.sourceComplex (rev j) = M.targetComplex j) ∧
    (∀ j, M.targetComplex (rev j) = M.sourceComplex j) ∧
    (∀ j, M.massActionFlux cEq j = M.massActionFlux cEq (rev j))

theorem isDetailedBalanced_def [Fintype σ] [CommSemiring R] (cEq : σ → R) :
    M.IsDetailedBalanced cEq ↔
      ∃ rev : ρ → ρ, (∀ j, rev (rev j) = j) ∧
        (∀ j, M.sourceComplex (rev j) = M.targetComplex j) ∧
        (∀ j, M.targetComplex (rev j) = M.sourceComplex j) ∧
        (∀ j, M.massActionFlux cEq j = M.massActionFlux cEq (rev j)) := Iff.rfl

/-- Reparameterized detailed-balance mass-action vector field
`∑ j, wEq j * ((c/cEq)^{Y_{src(j)}} - (c/cEq)^{Y_{tgt(j)}}) * ν_j`. -/
noncomputable def detailedBalanceDrift [Fintype σ] [Fintype ρ]
    (wEq : ρ → ℝ) (cEq c : σ → ℝ) : σ → ℝ :=
  fun i ↦ ∑ j : ρ, M.stoichiometricMatrixRing ℝ i j *
    (wEq j * (M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j) -
      M.complexMonomial (fun k ↦ c k / cEq k) (M.targetComplex j)))

theorem detailedBalanceDrift_def [Fintype σ] [Fintype ρ] (wEq : ρ → ℝ) (cEq c : σ → ℝ) :
    M.detailedBalanceDrift wEq cEq c = fun i ↦ ∑ j : ρ, M.stoichiometricMatrixRing ℝ i j *
      (wEq j * (M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j) -
        M.complexMonomial (fun k ↦ c k / cEq k) (M.targetComplex j))) := rfl

@[simp, grind =] theorem detailedBalanceDrift_apply [Fintype σ] [Fintype ρ]
    (wEq : ρ → ℝ) (cEq c : σ → ℝ) (i : σ) :
    M.detailedBalanceDrift wEq cEq c i = ∑ j : ρ, M.stoichiometricMatrixRing ℝ i j *
      (wEq j * (M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j) -
        M.complexMonomial (fun k ↦ c k / cEq k) (M.targetComplex j))) := rfl

/-- A mass-action network satisfies **complex balance** at `cEq` if total incoming flux equals
total outgoing flux at every complex `u : κ`. -/
def IsComplexBalanced [Fintype σ] [Fintype ρ] [DecidableEq κ] [CommSemiring R]
    (cEq : σ → R) : Prop :=
  ∀ u : κ,
    (∑ j : ρ, if M.sourceComplex j = u then M.massActionFlux cEq j else 0) =
      ∑ j : ρ, if M.targetComplex j = u then M.massActionFlux cEq j else 0

theorem isComplexBalanced_def [Fintype σ] [Fintype ρ] [DecidableEq κ] [CommSemiring R]
    (cEq : σ → R) :
    M.IsComplexBalanced cEq ↔ ∀ u : κ,
      (∑ j : ρ, if M.sourceComplex j = u then M.massActionFlux cEq j else 0) =
        ∑ j : ρ, if M.targetComplex j = u then M.massActionFlux cEq j else 0 := Iff.rfl

/-- Every detailed-balanced network is complex-balanced. -/
theorem isDetailedBalanced_implies_isComplexBalanced [Fintype σ] [Fintype ρ] [DecidableEq κ]
    [CommSemiring R] {cEq : σ → R} (hdb : M.IsDetailedBalanced cEq) :
    M.IsComplexBalanced cEq := by
  rcases hdb with ⟨rev, hinv, _, htgt, hflux⟩
  intro u
  have hbij : Function.Bijective rev :=
    Function.bijective_iff_has_inverse.mpr ⟨rev, hinv, hinv⟩
  refine Fintype.sum_bijective rev hbij _ _ fun j ↦ ?_
  rw [htgt j, hflux j]

/-- Under complex balance at `cEq`, weighted source and target complex monomial sums coincide. -/
theorem sum_flux_complexMonomial_eq_of_isComplexBalanced [Fintype σ] [Fintype ρ]
    [DecidableEq κ] [CommSemiring R] {cEq : σ → R} (hcb : M.IsComplexBalanced cEq) (z : σ → R) :
    (∑ j : ρ, M.massActionFlux cEq j * M.complexMonomial z (M.sourceComplex j)) =
      ∑ j : ρ, M.massActionFlux cEq j * M.complexMonomial z (M.targetComplex j) := by
  let U : Finset κ := Finset.univ.image M.sourceComplex ∪ Finset.univ.image M.targetComplex
  have hcollapse (g : ρ → κ) (hg : ∀ j : ρ, g j ∈ U) :
      (∑ u ∈ U, (∑ j : ρ, if g j = u then M.massActionFlux cEq j else 0) *
        M.complexMonomial z u) =
      ∑ j : ρ, M.massActionFlux cEq j * M.complexMonomial z (g j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (g j)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro hmem; exact absurd (hg j) hmem
  rw [← hcollapse M.sourceComplex fun j ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ j)),
    ← hcollapse M.targetComplex fun j ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ j))]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hcb u]

end BalanceDefs

/-! ## Classical H-Theorems for Detailed and Complex Balance -/

section ClassicalHTheorems

variable {σ κ ρ : Type*} [Fintype σ] (M : MassActionNetwork σ κ ρ ℝ)

private lemma sub_mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.log_le_log ha hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb hba))

private lemma log_complexMonomial_ratio {c cEq : σ → ℝ} (hc : ∀ i, 0 < c i) (hcEq : ∀ i, 0 < cEq i)
    (u : κ) :
    Real.log (M.complexMonomial (fun i ↦ c i / cEq i) u) =
      ∑ i : σ, (M.complexMatrix i u : ℝ) * Real.log (c i / cEq i) := by
  rw [complexMonomial_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_pow]
  · intro i _
    exact (pow_pos (div_pos (hc i) (hcEq i)) _).ne'

section DetailedBalanceH
variable [Fintype ρ]

/-- Time derivative of `boltzmannH` along the reparameterized detailed-balance system
`M.detailedBalanceDrift wEq cEq`. -/
theorem hasDerivAt_boltzmannH_detailedBalance {wEq : ρ → ℝ} {cEq : σ → ℝ}
    (hcEq : ∀ i, 0 < cEq i) {c : ℝ → σ → ℝ} {t : ℝ}
    (hct : ∀ i, 0 < c t i)
    (hc_deriv : HasDerivAt c (M.detailedBalanceDrift wEq cEq (c t)) t) :
    HasDerivAt (fun s ↦ boltzmannH (c s) cEq)
      (-∑ j : ρ, wEq j *
        (M.complexMonomial (fun i ↦ c t i / cEq i) (M.sourceComplex j) -
          M.complexMonomial (fun i ↦ c t i / cEq i) (M.targetComplex j)) *
        (Real.log (M.complexMonomial (fun i ↦ c t i / cEq i) (M.sourceComplex j)) -
          Real.log (M.complexMonomial (fun i ↦ c t i / cEq i) (M.targetComplex j)))) t := by
  refine (hasDerivAt_boltzmannH hcEq hct
    (c' := M.detailedBalanceDrift wEq cEq (c t)) hc_deriv).congr_deriv ?_
  simp only [detailedBalanceDrift_apply, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [M.log_complexMonomial_ratio hct hcEq (M.sourceComplex j),
    M.log_complexMonomial_ratio hct hcEq (M.targetComplex j),
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  rw [stoichiometricMatrixRing_apply (S := ℝ)]
  ring

/-- **Classical H-theorem under detailed balance**: `d/dt H(c(t), cEq) ≤ 0` for all `wEq ≥ 0` and
positive concentrations `c(t) > 0`. -/
theorem deriv_boltzmannH_detailedBalance_nonpos {wEq : ρ → ℝ} (hw : ∀ j, 0 ≤ wEq j)
    {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) {c : ℝ → σ → ℝ} {t : ℝ}
    (hct : ∀ i, 0 < c t i)
    (hc_deriv : HasDerivAt c (M.detailedBalanceDrift wEq cEq (c t)) t) :
    deriv (fun s ↦ boltzmannH (c s) cEq) t ≤ 0 := by
  rw [(M.hasDerivAt_boltzmannH_detailedBalance hcEq hct hc_deriv).deriv, neg_nonpos]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [mul_assoc]
  exact mul_nonneg (hw j) (sub_mul_log_sub_nonneg
    (M.complexMonomial_pos (fun i ↦ div_pos (hct i) (hcEq i)) _)
    (M.complexMonomial_pos (fun i ↦ div_pos (hct i) (hcEq i)) _))

/-- Horn--Jackson--Gorban auxiliary function `θ(λ)` interpolating between target (`λ = 0`) and
source (`λ = 1`) complexes along the chemical potential gradient `∇H`. -/
noncomputable def hornJacksonAuxTheta (cEq c : σ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j : ρ, M.massActionFlux cEq j *
    Real.exp (∑ i : σ, Real.log (c i / cEq i) *
      (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
        (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ)))

theorem hornJacksonAuxTheta_def (cEq c : σ → ℝ) (lam : ℝ) :
    M.hornJacksonAuxTheta cEq c lam = ∑ j : ρ, M.massActionFlux cEq j *
      Real.exp (∑ i : σ, Real.log (c i / cEq i) *
        (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
          (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))) := rfl

private lemma hornJacksonAuxTheta_zero {cEq c : σ → ℝ}
    (hc : ∀ i, 0 < c i) (hcEq : ∀ i, 0 < cEq i) :
    M.hornJacksonAuxTheta cEq c 0 =
      ∑ j : ρ, M.massActionFlux cEq j *
        M.complexMonomial (fun i ↦ c i / cEq i) (M.targetComplex j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsum : (∑ i : σ, Real.log (c i / cEq i) *
      ((0 : ℝ) * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
        (1 - (0 : ℝ)) * (M.complexMatrix i (M.targetComplex j) : ℝ))) =
      ∑ i : σ, (M.complexMatrix i (M.targetComplex j) : ℝ) * Real.log (c i / cEq i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, ← M.log_complexMonomial_ratio hc hcEq (M.targetComplex j),
    Real.exp_log (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)]

private lemma hornJacksonAuxTheta_one {cEq c : σ → ℝ}
    (hc : ∀ i, 0 < c i) (hcEq : ∀ i, 0 < cEq i) :
    M.hornJacksonAuxTheta cEq c 1 =
      ∑ j : ρ, M.massActionFlux cEq j *
        M.complexMonomial (fun i ↦ c i / cEq i) (M.sourceComplex j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsum : (∑ i : σ, Real.log (c i / cEq i) *
      ((1 : ℝ) * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
        (1 - (1 : ℝ)) * (M.complexMatrix i (M.targetComplex j) : ℝ))) =
      ∑ i : σ, (M.complexMatrix i (M.sourceComplex j) : ℝ) * Real.log (c i / cEq i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, ← M.log_complexMonomial_ratio hc hcEq (M.sourceComplex j),
    Real.exp_log (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)]

private lemma hasDerivAt_hornJacksonAuxTheta_one {cEq c : σ → ℝ}
    (hc : ∀ i, 0 < c i) (hcEq : ∀ i, 0 < cEq i) :
    HasDerivAt (M.hornJacksonAuxTheta cEq c)
      (-∑ j : ρ, M.massActionFlux cEq j *
        M.complexMonomial (fun i ↦ c i / cEq i) (M.sourceComplex j) *
        (∑ i : σ, Real.log (c i / cEq i) * M.stoichiometricMatrixRing ℝ i j)) 1 := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  let g : ℝ → ℝ := fun lam ↦ ∑ i : σ, Real.log (c i / cEq i) *
    (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
      (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))
  have hg : HasDerivAt g
      (∑ i : σ, Real.log (c i / cEq i) * (-M.stoichiometricMatrixRing ℝ i j)) 1 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt
        (fun lam : ℝ ↦ lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
          (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))
        (1 * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
          (-1) * (M.complexMatrix i (M.targetComplex j) : ℝ)) 1 := by
      simpa only [id_eq, zero_sub] using ((hasDerivAt_id (1 : ℝ)).mul_const _).fun_add
        (((hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 1)).mul_const _)
    convert hlin.const_mul (Real.log (c i / cEq i)) using 1
    rw [stoichiometricMatrixRing_apply]; ring
  have hexp : Real.exp (g 1) =
      M.complexMonomial (fun i ↦ c i / cEq i) (M.sourceComplex j) := by
    have hsum1 : g 1 =
        ∑ i : σ, (M.complexMatrix i (M.sourceComplex j) : ℝ) * Real.log (c i / cEq i) := by
      dsimp only [g]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum1, ← M.log_complexMonomial_ratio hc hcEq (M.sourceComplex j),
      Real.exp_log (M.complexMonomial_pos (fun i ↦ div_pos (hc i) (hcEq i)) _)]
  refine (hg.exp.const_mul (M.massActionFlux cEq j)).congr_deriv ?_
  simp only [hexp, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma convexOn_hornJacksonAuxTheta (hr : M.HasNonnegRates)
    {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i) (c : σ → ℝ) :
    ConvexOn ℝ univ (M.hornJacksonAuxTheta cEq c) := by
  suffices h : ∀ s : Finset ρ, ConvexOn ℝ univ
      (fun lam : ℝ ↦ ∑ j ∈ s, M.massActionFlux cEq j *
        Real.exp (∑ i : σ, Real.log (c i / cEq i) *
          (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
            (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ)))) from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert j s hj ih =>
      have hflux_nn : 0 ≤ M.massActionFlux cEq j :=
        M.massActionFlux_nonneg hr (fun i ↦ (hcEq i).le) j
      let a : ℝ := ∑ i : σ, Real.log (c i / cEq i) *
        ((M.complexMatrix i (M.sourceComplex j) : ℝ) -
          (M.complexMatrix i (M.targetComplex j) : ℝ))
      let b : ℝ := ∑ i : σ, Real.log (c i / cEq i) *
        (M.complexMatrix i (M.targetComplex j) : ℝ)
      have hfn : ∀ lam : ℝ, Real.exp (∑ i : σ, Real.log (c i / cEq i) *
          (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
            (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ))) =
          Real.exp (a * lam + b) := fun lam ↦ by
        congr 1
        simp only [a, b, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hd1_exp : ∀ lam : ℝ,
          HasDerivAt (fun t : ℝ ↦ Real.exp (a * t + b)) (a * Real.exp (a * lam + b)) lam :=
        fun lam ↦ by
          have hl : HasDerivAt (fun t : ℝ ↦ a * t + b) a lam := by
            simpa using ((hasDerivAt_id lam).const_mul a).add_const b
          simpa [mul_comm] using hl.exp
      have hfun_deriv : deriv (fun t : ℝ ↦ Real.exp (a * t + b)) =
          fun t : ℝ ↦ a * Real.exp (a * t + b) :=
        funext fun t ↦ (hd1_exp t).deriv
      have hexp_conv : ConvexOn ℝ univ (fun lam : ℝ ↦ Real.exp (a * lam + b)) := by
        refine convexOn_of_deriv2_nonneg (f := fun t : ℝ ↦ Real.exp (a * t + b)) convex_univ
          (fun lam _ ↦ (hd1_exp lam).continuousAt.continuousWithinAt)
          (fun lam _ ↦ (hd1_exp lam).differentiableAt.differentiableWithinAt)
          (fun lam _ ↦ by
            rw [hfun_deriv]
            exact ((hd1_exp lam).const_mul a).differentiableAt.differentiableWithinAt) ?_
        intro lam _
        simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
          Function.comp_apply]
        rw [hfun_deriv, ((hd1_exp lam).const_mul a).deriv, ← mul_assoc, ← sq]
        exact mul_nonneg (sq_nonneg a) (Real.exp_pos _).le
      have hterm : ConvexOn ℝ univ (fun lam : ℝ ↦ M.massActionFlux cEq j *
          Real.exp (∑ i : σ, Real.log (c i / cEq i) *
            (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
              (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ)))) := by
        simp only [hfn]
        exact hexp_conv.smul hflux_nn
      have hsum_eq : (fun lam : ℝ ↦ ∑ j' ∈ insert j s, M.massActionFlux cEq j' *
          Real.exp (∑ i : σ, Real.log (c i / cEq i) *
            (lam * (M.complexMatrix i (M.sourceComplex j') : ℝ) +
              (1 - lam) * (M.complexMatrix i (M.targetComplex j') : ℝ)))) =
          (fun lam : ℝ ↦ M.massActionFlux cEq j *
            Real.exp (∑ i : σ, Real.log (c i / cEq i) *
              (lam * (M.complexMatrix i (M.sourceComplex j) : ℝ) +
                (1 - lam) * (M.complexMatrix i (M.targetComplex j) : ℝ)))) +
          (fun lam : ℝ ↦ ∑ j' ∈ s, M.massActionFlux cEq j' *
            Real.exp (∑ i : σ, Real.log (c i / cEq i) *
              (lam * (M.complexMatrix i (M.sourceComplex j') : ℝ) +
                (1 - lam) * (M.complexMatrix i (M.targetComplex j') : ℝ)))) := by
        ext lam; exact Finset.sum_insert hj
      rw [hsum_eq]
      exact hterm.add ih

private lemma massActionDrift_eq_hornJacksonForm {cEq c : σ → ℝ}
    (hcEq : ∀ i, 0 < cEq i) (i : σ) :
    M.massActionDrift c i = ∑ j : ρ, M.stoichiometricMatrixRing ℝ i j *
      (M.massActionFlux cEq j * M.complexMonomial (fun k ↦ c k / cEq k) (M.sourceComplex j)) := by
  rw [massActionDrift_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [massActionFlux_def, massActionFlux_def, complexMonomial_def, complexMonomial_def,
    complexMonomial_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [div_pow, mul_div_cancel₀ _ (pow_pos (hcEq k) _).ne']

/-- Time derivative identity `d/dt H(c(t), cEq) = -deriv (θ cEq (c t)) 1` along
`M.massActionDrift`. -/
theorem hasDerivAt_boltzmannH_complexBalance {cEq : σ → ℝ}
    (hcEq : ∀ i, 0 < cEq i) {c : ℝ → σ → ℝ} {t : ℝ}
    (hct : ∀ i, 0 < c t i)
    (hc_deriv : HasDerivAt c (M.massActionDrift (c t)) t) :
    HasDerivAt (fun s ↦ boltzmannH (c s) cEq)
      (-deriv (M.hornJacksonAuxTheta cEq (c t)) 1) t := by
  rw [(M.hasDerivAt_hornJacksonAuxTheta_one hct hcEq).deriv, neg_neg]
  refine (hasDerivAt_boltzmannH hcEq hct
    (c' := M.massActionDrift (c t)) hc_deriv).congr_deriv ?_
  simp_rw [M.massActionDrift_eq_hornJacksonForm hcEq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Classical H-theorem under complex balance**: for a complex-balanced network at `cEq > 0`
with nonnegative rate constants, `d/dt H(c(t), cEq) ≤ 0` along all positive trajectories. -/
theorem deriv_boltzmannH_complexBalance_nonpos [DecidableEq κ]
    (hr : M.HasNonnegRates) {cEq : σ → ℝ} (hcEq : ∀ i, 0 < cEq i)
    (hcb : M.IsComplexBalanced cEq) {c : ℝ → σ → ℝ} {t : ℝ}
    (hct : ∀ i, 0 < c t i)
    (hc_deriv : HasDerivAt c (M.massActionDrift (c t)) t) :
    deriv (fun s ↦ boltzmannH (c s) cEq) t ≤ 0 := by
  rw [(M.hasDerivAt_boltzmannH_complexBalance hcEq hct hc_deriv).deriv, neg_nonpos]
  have hconv := M.convexOn_hornJacksonAuxTheta hr hcEq (c t)
  have h01 : M.hornJacksonAuxTheta cEq (c t) 1 = M.hornJacksonAuxTheta cEq (c t) 0 := by
    rw [M.hornJacksonAuxTheta_one hct hcEq, M.hornJacksonAuxTheta_zero hct hcEq]
    exact M.sum_flux_complexMonomial_eq_of_isComplexBalanced hcb _
  have hsl : slope (M.hornJacksonAuxTheta cEq (c t)) 0 1 ≤
      deriv (M.hornJacksonAuxTheta cEq (c t)) 1 :=
    hconv.slope_le_deriv (mem_univ 0) (mem_univ 1) zero_lt_one
      (M.hasDerivAt_hornJacksonAuxTheta_one hct hcEq).differentiableAt
  rw [slope_def_field, h01, sub_self, zero_div] at hsl
  exact hsl

end DetailedBalanceH

end ClassicalHTheorems

end MassActionNetwork

/-! ## Canonical Detailed-Balance Witness -/

section Witness

/-- Reversible association-dissociation network `A + B ⇌ C` with species `(0: A, 1: B, 2: C)`,
complexes `(0: A + B, 1: C)`, and reactions `(0: A + B → C, 1: C → A + B)`. -/
def reversibleAssociationNetwork {R : Type*} (kf kr : R) :
    MassActionNetwork (Fin 3) (Fin 2) (Fin 2) R where
  complexMatrix := Matrix.of fun i u ↦
    match i, u with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
  sourceComplex := ![0, 1]
  targetComplex := ![1, 0]
  rate := ![kf, kr]

/-- `reversibleAssociationNetwork 2 1` is detailed-balanced (and hence complex-balanced) at
`cEq = (1, 2, 4)`. -/
theorem reversibleAssociationNetwork_isDetailedBalanced :
    (reversibleAssociationNetwork (2 : ℝ) 1).IsDetailedBalanced (![1, 2, 4] : Fin 3 → ℝ) := by
  refine ⟨![1, 0], fun j ↦ by fin_cases j <;> rfl,
    fun j ↦ by fin_cases j <;> rfl, fun j ↦ by fin_cases j <;> rfl, fun j ↦ ?_⟩
  fin_cases j <;> simp [reversibleAssociationNetwork, MassActionNetwork.massActionFlux_def,
    MassActionNetwork.complexMonomial_def, Fin.prod_univ_three] <;> norm_num

end Witness

end ODE
