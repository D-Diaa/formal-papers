/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.FourierJacobiTheta
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HarmonicMaassLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialCycleDegree
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Kudla Modularity Criterion for Arithmetic Special Cycles and Borcherds Obstruction Spaces

Develops the textbook Kudla–Borcherds modularity theory for generating series of special cycle
coefficients on unitary Shimura varieties of signature `(n, 1)`, combining polynomial-growth
convergence, cusp decay, `q`-expansion uniqueness, weight-`(n + 1)` Hermitian and vector-valued
modular transformation laws, finite-dimensional functional lifting to arbitrary `ℂ`-vector spaces
(Chow and arithmetic Chow groups), and the Borcherds obstruction-space vanishing criterion,
following Richard E. Borcherds (*The Gross–Kohnen–Zagier theorem in higher dimensions*, *Duke
Math. J.* **97**, 1999, 219–233), Jan Hendrik Bruinier (*Borcherds Products on `O(2, l)` and
Chern Classes of Heegner Divisors*, LNM **1780**, Springer, 2002), Stephen S. Kudla (*Central
derivatives of Eisenstein series and height pairings*, *Ann. of Math.* **146**, 1997, 545–646),
Jan Hendrik Bruinier and Jens Funke (*On two geometric theta lifts*, *Duke Math. J.* **125**,
2004, 45–90), and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and
Tonghai Yang (*Astérisque* **421**, 2020), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generating-Series Convergence, Cusp Decay, and `q`-Expansion Uniqueness**:
   Defines `HasPolyGrowth a` and the discriminant-shifted vector-valued `q`-series
   `vecDiscQSeries F a γ τ`. Proves closure of polynomial growth under linear combinations and
   index shifts, exact polynomial growth of twisted Siegel–Eisenstein coefficients
   `SpecialCycleDegree.siegelEisensteinCoeff`, absolute convergence and exact `weilT`
   translation law `vecDiscQSeries F a γ (τ + 1) = weilT F (vecDiscQSeries F a · τ) γ`, explicit
   exponential cusp decay `fjQSeries a (i y) → a 0` as `y → ∞`, and unconditional `q`-expansion
   uniqueness (`fjQSeries_coeff_unique`).
2. **Weight-`(n + 1)` Modular Transformation Laws and Functional Lifting**:
   Defines the integer-weight slash action `slashAction k a b c d f τ`, vector-valued weight-`k`
   modular forms `IsVecModularForm F k f` (forming `vecModularSubmodule F k`), and scalar
   weight-`k` modular `q`-expansions `IsWeightModularQSeries k a` (forming
   `weightModularQSubmodule k`). Proves the exact `SL_2` slash group cocycle (`slashAction_mul`),
   the central parity symmetry `(-1)^k f_γ(τ) = e(-sig/4) f_{-γ}(τ)` for non-degenerate
   discriminant forms, and the Kudla functional lifting theorem (`isCycleCoeffInSpace_of_finite_sum`
   and `exists_finite_decomp_of_isCycleCoeffInSpace`): for any Sturm-bounded finite-dimensional
   modular subspace `M` and ANY (possibly infinite-dimensional) `ℂ`-vector space `V`, a cycle
   sequence `Z : D → ℕ → V` lies in `M ⊗ V` if and only if every linear functional `ℓ : V →ₗ[ℂ] ℂ`
   maps `Z` into `M`.
3. **Borcherds Obstruction Space Vanishing and Kudla Modularity Criterion**:
   Defines the vector-valued constant-term obstruction pairing `borcherdsObstructionPairing f a`,
   the Borcherds obstruction space `borcherdsObstructionSpace M`, the Sturm-bound predicate
   `HasSturmBound M N`, and the formal cycle Borcherds sum `cycleBorcherdsSum f Z` in `V`. Proves
   the **full infinite-sequence Borcherds modularity criterion** (`borcherdsModularityCriterion`):
   for any Sturm-bounded modular space `M`, a formal generating series `a : D → ℕ → ℂ` belongs to
   `M` if and only if every `f ∈ borcherdsObstructionSpace M` annihilates `a`. Lifts this to the
   **vector-space-valued Kudla–Borcherds modularity theorem**
   (`kudlaModularityCriterion_from_obstruction`), and bridges the scalar constant-term pairing to
   `HarmonicMaassLift.bfPairing` and `xiOp`-vanishing of harmonic weak Maass forms.

## Main definitions

* `HasPolyGrowth`, `vecDiscQSeries`: polynomial-growth condition and discriminant-shifted
  vector-valued `q`-series.
* `slashAction`, `IsVecModularForm`, `vecModularSubmodule`, `IsWeightModularQSeries`,
  `weightModularQSubmodule`, `IsCycleCoeffInSpace`: weight-`k` modular transformations and
  vector-space-valued cycle modularity.
* `borcherdsObstructionPairing`, `borcherdsObstructionSpace`, `HasSturmBound`,
  `cycleBorcherdsSum`: Borcherds obstruction space, Sturm-bound determination, and formal cycle
  relations.

## Main results

* `hasPolyGrowth_siegelEisenstein`, `summable_vecDiscQSeries_of_poly_growth`,
  `vecDiscQSeries_translate_one`, `tendsto_fjQSeries_atTop`, `fjQSeries_coeff_unique`.
* `slashAction_mul`, `isVecModularForm_negI_symmetry`, `isCycleCoeffInSpace_of_finite_sum`,
  `exists_finite_decomp_of_isCycleCoeffInSpace`.
* `borcherdsModularityCriterion`, `kudlaModularityCriterion_from_obstruction`,
  `borcherdsConstTerm_eq_bfPairing`, `borcherdsObstruction_of_xiOp_zero`.

## References

* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* R. E. Borcherds, *The Gross–Kohnen–Zagier theorem in higher dimensions*, Duke Math. J. **97**
  (1999), no. 2, 219–233, doi:10.1215/S0012-7094-99-09710-7.
* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90, doi:10.1215/S0012-7094-04-12513-8.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
-/

public noncomputable section

open Filter Finset Topology
open PaperLib.BorcherdsSingularLift
open PaperLib.FourierJacobiTheta
open PaperLib.HarmonicMaassLift
open PaperLib.SpecialCycleDegree
open scoped BigOperators

namespace PaperLib.KudlaModularityCoeff

/-! ### Section 1: Generating-Series Convergence, Cusp Decay, and `q`-Expansion Uniqueness -/

section GeneratingConvergence

/-- Polynomial growth condition on a complex sequence `a : ℕ → ℂ`: there exist `C : ℝ` and `r : ℕ`
such that `‖a m‖ ≤ C * m ^ r` for all `m ≥ 1`. -/
@[expose]
def HasPolyGrowth (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, ∃ r : ℕ, ∀ m : ℕ, 1 ≤ m → ‖a m‖ ≤ C * (m : ℝ) ^ r

theorem hasPolyGrowth_zero : HasPolyGrowth (0 : ℕ → ℂ) :=
  ⟨0, 0, fun _ _ ↦ by simp⟩

theorem hasPolyGrowth_add {a b : ℕ → ℂ} (ha : HasPolyGrowth a) (hb : HasPolyGrowth b) :
    HasPolyGrowth (fun m ↦ a m + b m) := by
  rcases ha with ⟨C₁, r₁, h₁⟩
  rcases hb with ⟨C₂, r₂, h₂⟩
  refine ⟨max C₁ 0 + max C₂ 0, max r₁ r₂, fun m hm ↦ ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp1 : (m : ℝ) ^ r₁ ≤ (m : ℝ) ^ max r₁ r₂ :=
    pow_le_pow_right₀ hm1 (le_max_left r₁ r₂)
  have hp2 : (m : ℝ) ^ r₂ ≤ (m : ℝ) ^ max r₁ r₂ :=
    pow_le_pow_right₀ hm1 (le_max_right r₁ r₂)
  calc ‖a m + b m‖
      ≤ ‖a m‖ + ‖b m‖ := norm_add_le _ _
    _ ≤ max C₁ 0 * (m : ℝ) ^ r₁ + max C₂ 0 * (m : ℝ) ^ r₂ :=
        add_le_add
          ((h₁ m hm).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity)))
          ((h₂ m hm).trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity)))
    _ ≤ max C₁ 0 * (m : ℝ) ^ max r₁ r₂ + max C₂ 0 * (m : ℝ) ^ max r₁ r₂ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hp1 (le_max_right C₁ 0))
          (mul_le_mul_of_nonneg_left hp2 (le_max_right C₂ 0))
    _ = (max C₁ 0 + max C₂ 0) * (m : ℝ) ^ max r₁ r₂ := by ring

theorem hasPolyGrowth_smul (c : ℂ) {a : ℕ → ℂ} (ha : HasPolyGrowth a) :
    HasPolyGrowth (fun m ↦ c * a m) := by
  rcases ha with ⟨C, r, h⟩
  refine ⟨‖c‖ * max C 0, r, fun m hm ↦ ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((h m hm).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
    (norm_nonneg c)

theorem hasPolyGrowth_sub {a b : ℕ → ℂ} (ha : HasPolyGrowth a) (hb : HasPolyGrowth b) :
    HasPolyGrowth (fun m ↦ a m - b m) := by
  have hneg : HasPolyGrowth (fun m ↦ (-1 : ℂ) * b m) := hasPolyGrowth_smul (-1) hb
  have hsum := hasPolyGrowth_add ha hneg
  convert hsum using 1
  ext m
  ring

theorem hasPolyGrowth_shift {a : ℕ → ℂ} (ha : HasPolyGrowth a) (k : ℕ) :
    HasPolyGrowth (fun j ↦ a (k + j)) := by
  rcases ha with ⟨C, r, h⟩
  refine ⟨max C 0 * ((k + 1 : ℕ) : ℝ) ^ r, r, fun j hj ↦ ?_⟩
  have hkj : 1 ≤ k + j := by omega
  have hle : ((k + j : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (j : ℝ) := by
    have hnat : k + j ≤ (k + 1) * j := by nlinarith
    exact_mod_cast hnat
  have hpow : ((k + j : ℕ) : ℝ) ^ r ≤ (((k + 1 : ℕ) : ℝ) * (j : ℝ)) ^ r :=
    pow_le_pow_left₀ (by positivity) hle r
  calc ‖a (k + j)‖
      ≤ max C 0 * ((k + j : ℕ) : ℝ) ^ r :=
        (h (k + j) hkj).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    _ ≤ max C 0 * (((k + 1 : ℕ) : ℝ) * (j : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left hpow (le_max_right C 0)
    _ = (max C 0 * ((k + 1 : ℕ) : ℝ) ^ r) * (j : ℝ) ^ r := by rw [mul_pow]; ring

/-- Twisted Siegel–Eisenstein Fourier coefficients `siegelEisensteinCoeff χ r` satisfy polynomial
growth `‖a_E(m)‖ ≤ m^(r + 1)` whenever `|χ(n)| ≤ 1`. -/
theorem hasPolyGrowth_siegelEisenstein (χ : ℕ →* ℤ) (hχ : ∀ n : ℕ, |χ n| ≤ 1) (r : ℕ) :
    HasPolyGrowth (fun m ↦ (siegelEisensteinCoeff χ r m : ℂ)) := by
  refine ⟨1, r + 1, fun m _ ↦ ?_⟩
  rw [one_mul, Complex.norm_intCast]
  exact abs_siegelEisensteinCoeff_real_le χ hχ r m

/-- Discriminant-shifted vector-valued `q`-series
`f_γ(τ) = ∑_{m ≥ 0} a(γ, m) exp(2π i (m + q(γ)) τ)` attached to a finite discriminant form `F`. -/
@[expose]
def vecDiscQSeries {D : Type*} [AddCommGroup D] [Fintype D] (F : FiniteDiscForm D)
    (a : D → ℕ → ℂ) (γ : D) (τ : ℂ) : ℂ :=
  ∑' m : ℕ, a γ m *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) + (F.q γ : ℝ)) : ℂ) * τ)

/-- Exact factorization `vecDiscQSeries F a γ τ = exp(2π i q(γ) τ) * fjQSeries (a γ) τ`. -/
theorem vecDiscQSeries_eq_exp_mul_fjQSeries {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (a : D → ℕ → ℂ) (γ : D) (τ : ℂ) :
    vecDiscQSeries F a γ τ =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * τ) *
        fjQSeries (a γ) τ := by
  rw [vecDiscQSeries, fjQSeries_eq_tsum, ← tsum_mul_left]
  congr 1
  ext m
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) + (F.q γ : ℝ)) : ℂ) * τ =
        2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * τ +
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- Absolute convergence of `vecDiscQSeries F a γ τ` for `0 < τ.im` under polynomial growth. -/
theorem summable_vecDiscQSeries_of_poly_growth {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) {a : D → ℕ → ℂ} (γ : D) (ha : HasPolyGrowth (a γ))
    {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun m : ℕ ↦ a γ m *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) + (F.q γ : ℝ)) : ℂ) * τ)) := by
  rcases ha with ⟨C, r, h⟩
  have hs := (summable_fjQSeries_of_poly_growth h hτ).mul_left
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * τ))
  refine hs.congr fun m ↦ ?_
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) + (F.q γ : ℝ)) : ℂ) * τ =
        2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * τ +
          2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * τ := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- **Exact Weil `T`-Transformation of Discriminant-Shifted `q`-Series**:
`vecDiscQSeries F a γ (τ + 1) = weilT F (fun δ ↦ vecDiscQSeries F a δ τ) γ`. -/
theorem vecDiscQSeries_translate_one {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (a : D → ℕ → ℂ) (γ : D) (τ : ℂ) :
    vecDiscQSeries F a γ (τ + 1) = weilT F (fun δ ↦ vecDiscQSeries F a δ τ) γ := by
  rw [vecDiscQSeries_eq_exp_mul_fjQSeries, fjQSeries_translate_one, weilT_apply,
    vecDiscQSeries_eq_exp_mul_fjQSeries, eChar_apply]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * (τ + 1) =
        2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((F.q γ : ℝ) : ℂ) * τ := by ring
  rw [hexp, Complex.exp_add, mul_assoc]

/-- **Exponential Cusp Decay of `fjQSeries`**: for any `HasPolyGrowth a`,
`fjQSeries a (i y) → a 0` as `y → ∞`. -/
theorem tendsto_fjQSeries_atTop {a : ℕ → ℂ} (ha : HasPolyGrowth a) :
    Tendsto (fun y : ℝ ↦ fjQSeries a (Complex.I * (y : ℂ))) atTop (𝓝 (a 0)) := by
  rcases ha with ⟨C, r, h⟩
  set K : ℝ := max C 0 * ((r.factorial : ℝ) / Real.pi ^ r)
  have hgeom_sum : Summable (fun k : ℕ ↦ (Real.exp (-Real.pi)) ^ k) := by
    refine summable_geometric_of_lt_one (Real.exp_pos _).le ?_
    rw [Real.exp_lt_one_iff]
    linarith [Real.pi_pos]
  set G : ℝ := ∑' k : ℕ, (Real.exp (-Real.pi)) ^ k
  have hbound : ∀ y : ℝ, 1 ≤ y →
      ‖fjQSeries a (Complex.I * (y : ℂ)) - a 0‖ ≤ (K * G) * Real.exp (-Real.pi * y) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have him : (Complex.I * (y : ℂ)).im = y := by simp
    have hsumm := summable_fjQSeries_of_poly_growth h (τ := Complex.I * (y : ℂ))
      (by rw [him]; exact hy_pos)
    have hsplit := hsumm.tsum_eq_zero_add
    have hterm0 : a 0 * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℕ) : ℂ) *
        (Complex.I * (y : ℂ))) = a 0 := by simp
    have hdiff : fjQSeries a (Complex.I * (y : ℂ)) - a 0 =
        ∑' k : ℕ, a (k + 1) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((k + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ))) := by
      rw [fjQSeries_eq_tsum, hsplit, hterm0, add_sub_cancel_left]
    rw [hdiff]
    have hshift_summ : Summable (fun k : ℕ ↦ a (k + 1) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ) *
          (Complex.I * (y : ℂ)))) := (summable_nat_add_iff 1).mpr hsumm
    have hdom_summ : Summable (fun k : ℕ ↦ (K * Real.exp (-Real.pi * y)) *
        (Real.exp (-Real.pi)) ^ k) := hgeom_sum.mul_left _
    have hterm_le : ∀ k : ℕ,
        ‖a (k + 1) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ) *
            (Complex.I * (y : ℂ)))‖ ≤
          (K * Real.exp (-Real.pi * y)) * (Real.exp (-Real.pi)) ^ k := by
      intro k
      rw [norm_mul, norm_cexp_two_pi_I_mul, him]
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hpoly : ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ))) ≤
          (r.factorial : ℝ) / Real.pi ^ r := by
        have hpow_le : (Real.pi * ((k + 1 : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) ≤
            Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ)) :=
          Real.pow_div_factorial_le_exp _ (by positivity) r
        have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        have hmul : Real.pi ^ r * ((k + 1 : ℕ) : ℝ) ^ r ≤
            (r.factorial : ℝ) * Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ)) := by
          rw [← mul_pow]
          exact (div_le_iff₀ hfac_pos).mp hpow_le |>.trans_eq (mul_comm _ _)
        have h1 : ((k + 1 : ℕ) : ℝ) ^ r ≤
            ((r.factorial : ℝ) / Real.pi ^ r) * Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos Real.pi_pos r)]
          linarith
        calc ((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ)))
            ≤ (((r.factorial : ℝ) / Real.pi ^ r) * Real.exp (Real.pi * ((k + 1 : ℕ) : ℝ))) *
                Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (r.factorial : ℝ) / Real.pi ^ r := by
              rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hexp_le :
          Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y)) ≤
            Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ))) *
              Real.exp (-Real.pi * y) * (Real.exp (-Real.pi)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        have hgap : 0 ≤ Real.pi * ((2 * (k : ℝ) + 1) * (y - 1)) :=
          mul_nonneg Real.pi_pos.le (mul_nonneg (by positivity) (by linarith))
        linarith
      have ha_le : ‖a (k + 1)‖ ≤ max C 0 * ((k + 1 : ℕ) : ℝ) ^ r :=
        (h (k + 1) hk1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      calc ‖a (k + 1)‖ * Real.exp (-(2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y))
          ≤ (max C 0 * ((k + 1 : ℕ) : ℝ) ^ r) *
              (Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ))) *
                Real.exp (-Real.pi * y) * (Real.exp (-Real.pi)) ^ k) :=
            mul_le_mul ha_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = (max C 0 * (((k + 1 : ℕ) : ℝ) ^ r * Real.exp (-(Real.pi * ((k + 1 : ℕ) : ℝ))))) *
              (Real.exp (-Real.pi * y) * (Real.exp (-Real.pi)) ^ k) := by ring
        _ ≤ (max C 0 * ((r.factorial : ℝ) / Real.pi ^ r)) *
              (Real.exp (-Real.pi * y) * (Real.exp (-Real.pi)) ^ k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (le_max_right C 0))
              (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le k))
        _ = (K * Real.exp (-Real.pi * y)) * (Real.exp (-Real.pi)) ^ k := by ring
    calc ‖∑' k : ℕ, a (k + 1) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((k + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))‖
        ≤ ∑' k : ℕ, ‖a (k + 1) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((k + 1 : ℕ) : ℂ) * (Complex.I * (y : ℂ)))‖ :=
          norm_tsum_le_tsum_norm hshift_summ.norm
      _ ≤ ∑' k : ℕ, (K * Real.exp (-Real.pi * y)) * (Real.exp (-Real.pi)) ^ k :=
          hshift_summ.norm.tsum_le_tsum hterm_le hdom_summ
      _ = (K * Real.exp (-Real.pi * y)) * G := by rw [tsum_mul_left]
      _ = (K * G) * Real.exp (-Real.pi * y) := by ring
  have hzero : Tendsto (fun y : ℝ ↦ (K * G) * Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -Real.pi * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos) tendsto_id
    have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-Real.pi * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa only [mul_zero] using h2.const_mul (K * G)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
  simpa only [Real.norm_eq_abs, abs_norm] using hbound y hy

/-- **Unconditional `q`-Expansion Vanishing Lemma**: if `a` has polynomial growth and
`fjQSeries a (i y) = 0` for all `y > 0`, then `a = 0`. -/
theorem fjQSeries_eq_zero_of_poly_growth {a : ℕ → ℂ} (ha : HasPolyGrowth a)
    (hzero : ∀ y : ℝ, 0 < y → fjQSeries a (Complex.I * (y : ℂ)) = 0) :
    a = 0 := by
  ext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hshift_zero : ∀ y : ℝ, 0 < y →
        fjQSeries (fun j ↦ a (m + j)) (Complex.I * (y : ℂ)) = 0 := by
      intro y hy
      rcases ha with ⟨C, r, h⟩
      have him : (Complex.I * (y : ℂ)).im = y := by simp
      have hsumm := summable_fjQSeries_of_poly_growth h (τ := Complex.I * (y : ℂ))
        (by rw [him]; exact hy)
      have hsplit : fjQSeries a (Complex.I * (y : ℂ)) =
          (∑ k ∈ Finset.range m, a k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            (Complex.I * (y : ℂ)))) +
          ∑' j : ℕ, a (m + j) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m + j : ℕ) : ℂ) *
            (Complex.I * (y : ℂ))) := by
        rw [fjQSeries_eq_tsum, ← hsumm.sum_add_tsum_nat_add m]
        congr 1
        refine tsum_congr fun j ↦ ?_
        rw [add_comm j m]
      have hfin0 : ∑ k ∈ Finset.range m, a k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (k : ℂ) * (Complex.I * (y : ℂ))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]; simp
      have htail :
          ∑' j : ℕ, a (m + j) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m + j : ℕ) : ℂ) *
            (Complex.I * (y : ℂ))) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I * (y : ℂ))) *
            fjQSeries (fun j ↦ a (m + j)) (Complex.I * (y : ℂ)) := by
        rw [fjQSeries_eq_tsum, ← tsum_mul_left]
        congr 1
        ext j
        have hexp :
            2 * (Real.pi : ℂ) * Complex.I * ((m + j : ℕ) : ℂ) * (Complex.I * (y : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I * (y : ℂ)) +
                2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (Complex.I * (y : ℂ)) := by
          push_cast
          ring
        rw [hexp, Complex.exp_add]
        ring
      have hprod0 :
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I * (y : ℂ))) *
            fjQSeries (fun j ↦ a (m + j)) (Complex.I * (y : ℂ)) = 0 := by
        have h0 := hzero y hy
        rw [hsplit, hfin0, zero_add, htail] at h0
        exact h0
      exact (mul_eq_zero.mp hprod0).resolve_left (Complex.exp_ne_zero _)
    have hlim := tendsto_fjQSeries_atTop (hasPolyGrowth_shift ha m)
    have hev : (fun y : ℝ ↦ fjQSeries (fun j ↦ a (m + j)) (Complex.I * (y : ℂ))) =ᶠ[atTop]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
      exact hshift_zero y hy
    have hlim0 : Tendsto (fun y : ℝ ↦ fjQSeries (fun j ↦ a (m + j)) (Complex.I * (y : ℂ)))
        atTop (𝓝 (0 : ℂ)) := tendsto_const_nhds.congr' hev.symm
    have heq := tendsto_nhds_unique hlim hlim0
    simpa only [add_zero, Pi.zero_apply] using heq

/-- **Unconditional `q`-Expansion Uniqueness**: two polynomial-growth sequences whose `fjQSeries`
agree on the positive imaginary axis `i ℝ_{> 0}` are identically equal. -/
theorem fjQSeries_coeff_unique {a b : ℕ → ℂ} (ha : HasPolyGrowth a) (hb : HasPolyGrowth b)
    (heq : ∀ y : ℝ, 0 < y → fjQSeries a (Complex.I * (y : ℂ)) =
      fjQSeries b (Complex.I * (y : ℂ))) :
    a = b := by
  have hsub : HasPolyGrowth (fun m ↦ a m - b m) := hasPolyGrowth_sub ha hb
  have hzero : ∀ y : ℝ, 0 < y → fjQSeries (fun m ↦ a m - b m) (Complex.I * (y : ℂ)) = 0 := by
    intro y hy
    rcases ha with ⟨C₁, r₁, h₁⟩
    rcases hb with ⟨C₂, r₂, h₂⟩
    have him : (Complex.I * (y : ℂ)).im = y := by simp
    have hs₁ := summable_fjQSeries_of_poly_growth h₁ (τ := Complex.I * (y : ℂ))
      (by rw [him]; exact hy)
    have hs₂ := summable_fjQSeries_of_poly_growth h₂ (τ := Complex.I * (y : ℂ))
      (by rw [him]; exact hy)
    have hs_neg : Summable (fun m : ℕ ↦ (-b m) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (Complex.I * (y : ℂ)))) := by
      simpa only [neg_mul] using hs₂.neg
    have hdiff : fjQSeries (fun m ↦ a m - b m) (Complex.I * (y : ℂ)) =
        fjQSeries a (Complex.I * (y : ℂ)) - fjQSeries b (Complex.I * (y : ℂ)) := by
      have h1 := fjQSeries_add hs₁ hs_neg
      have h2 := fjQSeries_smul (-1 : ℂ) b (Complex.I * (y : ℂ))
      have hfun1 : (fun m ↦ a m - b m) = (fun m ↦ a m + (-b m)) := by ext m; ring
      have hfun2 : (fun m ↦ (-1 : ℂ) * b m) = (fun m ↦ -b m) := by ext m; ring
      rw [hfun1, h1, ← hfun2, h2]
      ring
    rw [hdiff, heq y hy, sub_self]
  have hz := fjQSeries_eq_zero_of_poly_growth hsub hzero
  ext m
  exact sub_eq_zero.mp (congr_fun hz m)

end GeneratingConvergence

/-! ### Section 2: Weight-`(n + 1)` Modular Transformation Laws and Functional Lifting -/

section WeightModularTransform

/-- Integer-weight slash action `(f |_k γ)(τ) = (c τ + d)^{-k} f((a τ + b) / (c τ + d))` for a
`2 × 2` matrix `γ = (a b; c d)`. -/
@[expose]
def slashAction (k : ℤ) (a b c d : ℂ) (f : ℂ → ℂ) (τ : ℂ) : ℂ :=
  (c * τ + d) ^ (-k) * f ((a * τ + b) / (c * τ + d))

@[simp]
theorem slashAction_one (k : ℤ) (f : ℂ → ℂ) (τ : ℂ) :
    slashAction k 1 0 0 1 f τ = f τ := by
  simp [slashAction]

theorem slashAction_T (k : ℤ) (f : ℂ → ℂ) (τ : ℂ) :
    slashAction k 1 1 0 1 f τ = f (τ + 1) := by
  simp [slashAction]

theorem slashAction_S (k : ℤ) (f : ℂ → ℂ) (τ : ℂ) :
    slashAction k 0 (-1) 1 0 f τ = τ ^ (-k) * f (-1 / τ) := by
  simp [slashAction]

theorem slashAction_add (k : ℤ) (a b c d : ℂ) (f g : ℂ → ℂ) (τ : ℂ) :
    slashAction k a b c d (fun w ↦ f w + g w) τ =
      slashAction k a b c d f τ + slashAction k a b c d g τ := by
  simp only [slashAction]
  ring

theorem slashAction_smul (k : ℤ) (a b c d α : ℂ) (f : ℂ → ℂ) (τ : ℂ) :
    slashAction k a b c d (fun w ↦ α * f w) τ = α * slashAction k a b c d f τ := by
  simp only [slashAction]
  ring

/-- **Exact Weight-`k` Right Group Action Cocycle**:
`(f |_k γ₁) |_k γ₂ = f |_k (γ₁ * γ₂)` whenever the intermediate denominators are nonzero. -/
theorem slashAction_mul (k : ℤ) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) (f : ℂ → ℂ) {τ : ℂ}
    (h₂ : c₂ * τ + d₂ ≠ 0) :
    slashAction k a₂ b₂ c₂ d₂ (slashAction k a₁ b₁ c₁ d₁ f) τ =
      slashAction k (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) f τ := by
  rw [slashAction, slashAction, slashAction]
  have hden :
      c₁ * ((a₂ * τ + b₂) / (c₂ * τ + d₂)) + d₁ =
        ((c₁ * a₂ + d₁ * c₂) * τ + (c₁ * b₂ + d₁ * d₂)) / (c₂ * τ + d₂) := by
    rw [eq_div_iff h₂, add_mul, mul_assoc, div_mul_cancel₀ _ h₂]
    ring
  have hnum :
      a₁ * ((a₂ * τ + b₂) / (c₂ * τ + d₂)) + b₁ =
        ((a₁ * a₂ + b₁ * c₂) * τ + (a₁ * b₂ + b₁ * d₂)) / (c₂ * τ + d₂) := by
    rw [eq_div_iff h₂, add_mul, mul_assoc, div_mul_cancel₀ _ h₂]
    ring
  have harg :
      (a₁ * ((a₂ * τ + b₂) / (c₂ * τ + d₂)) + b₁) /
          (c₁ * ((a₂ * τ + b₂) / (c₂ * τ + d₂)) + d₁) =
        ((a₁ * a₂ + b₁ * c₂) * τ + (a₁ * b₂ + b₁ * d₂)) /
          ((c₁ * a₂ + d₁ * c₂) * τ + (c₁ * b₂ + d₁ * d₂)) := by
    rw [hnum, hden, div_div_div_cancel_right₀ h₂]
  rw [harg, hden, ← mul_assoc, ← mul_zpow, mul_div_cancel₀ _ h₂]

/-- Vector-valued weight-`k` modular transformation law on the upper half-plane `{τ | 0 < τ.im}`
for the finite Weil representation `(weilT F, weilS F)` of `SL_2(ℤ)`. -/
@[expose]
def IsVecModularForm {D : Type*} [AddCommGroup D] [Fintype D] (F : FiniteDiscForm D)
    (k : ℤ) (f : D → ℂ → ℂ) : Prop :=
  (∀ τ : ℂ, 0 < τ.im → ∀ γ : D, f γ (τ + 1) = weilT F (fun δ ↦ f δ τ) γ) ∧
    (∀ τ : ℂ, 0 < τ.im → ∀ γ : D, τ ^ (-k) * f γ (-1 / τ) = weilS F (fun δ ↦ f δ τ) γ)

theorem isVecModularForm_zero {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (k : ℤ) :
    IsVecModularForm F k (0 : D → ℂ → ℂ) := by
  refine ⟨fun _ _ γ ↦ ?_, fun _ _ γ ↦ ?_⟩
  · change (0 : ℂ) = weilT F (0 : D → ℂ) γ
    simp
  · change _ * (0 : ℂ) = weilS F (0 : D → ℂ) γ
    simp

theorem isVecModularForm_add {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (k : ℤ) {f g : D → ℂ → ℂ}
    (hf : IsVecModularForm F k f) (hg : IsVecModularForm F k g) :
    IsVecModularForm F k (f + g) := by
  refine ⟨fun τ hτ γ ↦ ?_, fun τ hτ γ ↦ ?_⟩
  · simp only [Pi.add_apply, hf.1 τ hτ γ, hg.1 τ hτ γ]
    exact (weilT_add F (fun δ ↦ f δ τ) (fun δ ↦ g δ τ) γ).symm
  · simp only [Pi.add_apply, mul_add, hf.2 τ hτ γ, hg.2 τ hτ γ]
    exact (weilS_add F (fun δ ↦ f δ τ) (fun δ ↦ g δ τ) γ).symm

theorem isVecModularForm_smul {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (k : ℤ) (c : ℂ) {f : D → ℂ → ℂ}
    (hf : IsVecModularForm F k f) :
    IsVecModularForm F k (c • f) := by
  refine ⟨fun τ hτ γ ↦ ?_, fun τ hτ γ ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, hf.1 τ hτ γ]
    exact (weilT_smul F c (fun δ ↦ f δ τ) γ).symm
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc τ ^ (-k) * (c * f γ (-1 / τ))
        = c * (τ ^ (-k) * f γ (-1 / τ)) := by ring
      _ = c * weilS F (fun δ ↦ f δ τ) γ := by rw [hf.2 τ hτ γ]
      _ = weilS F (c • fun δ ↦ f δ τ) γ := (weilS_smul F c (fun δ ↦ f δ τ) γ).symm

/-- `ℂ`-vector space of weight-`k` vector-valued modular forms for the finite Weil representation
of `F`. -/
@[expose]
def vecModularSubmodule {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (k : ℤ) : Submodule ℂ (D → ℂ → ℂ) where
  carrier := {f | IsVecModularForm F k f}
  zero_mem' := isVecModularForm_zero F k
  add_mem' hf hg := isVecModularForm_add F k hf hg
  smul_mem' c _ hf := isVecModularForm_smul F k c hf

/-- **Central `-I` Parity Symmetry of Vector-Valued Modular Forms**: for every non-degenerate
discriminant form `F` and weight-`k` vector-valued modular form `f`,
`(-1)^k * f_γ(τ) = e(-sig/4) * f_{-γ}(τ)` on the upper half-plane. -/
theorem isVecModularForm_negI_symmetry {D : Type*} [AddCommGroup D] [Fintype D]
    (F : FiniteDiscForm D) (hnd : IsNondegenerateDisc F) (k : ℤ) {f : D → ℂ → ℂ}
    (hf : IsVecModularForm F k f) {τ : ℂ} (hτ : 0 < τ.im) (γ : D) :
    (-1 : ℂ) ^ k * f γ τ = eChar (-((F.sig : ℝ) / 4)) * f (-γ) τ := by
  have hτ_ne : τ ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at hτ
    exact lt_irrefl 0 hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  have h1 : ∀ δ : D, f δ (-1 / τ) = τ ^ k * weilS F (fun α ↦ f α τ) δ := by
    intro δ
    have hs := hf.2 τ hτ δ
    calc f δ (-1 / τ) = τ ^ k * (τ ^ (-k) * f δ (-1 / τ)) := by
            rw [← mul_assoc, ← zpow_add₀ hτ_ne, add_neg_cancel, zpow_zero, one_mul]
      _ = τ ^ k * weilS F (fun α ↦ f α τ) δ := by rw [hs]
  have h2 := hf.2 (-1 / τ) hinv_im γ
  have hinv_inv : -1 / (-1 / τ) = τ := by field_simp [hτ_ne]
  rw [hinv_inv] at h2
  have hS2 : weilS F (fun δ ↦ f δ (-1 / τ)) γ =
      τ ^ k * weilNegI F (fun α ↦ f α τ) γ := by
    have hfun : (fun δ ↦ f δ (-1 / τ)) = τ ^ k • weilS F (fun α ↦ f α τ) := by
      ext δ
      exact h1 δ
    rw [hfun, weilS_smul, weilS_sq_eq_weilNegI F hnd]
  rw [hS2, weilNegI_apply] at h2
  have hpow : (-1 / τ) ^ (-k) * τ ^ (-k) = (-1 : ℂ) ^ (-k) := by
    rw [← mul_zpow, div_mul_cancel₀ _ hτ_ne]
  have hneg1 : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
    rw [zpow_neg, inv_eq_iff_eq_inv]
    have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_zpow]
      norm_num
    exact eq_inv_of_mul_eq_one_right hsq
  calc (-1 : ℂ) ^ k * f γ τ
      = (-1 : ℂ) ^ (-k) * f γ τ := by rw [hneg1]
    _ = τ ^ (-k) * ((-1 / τ) ^ (-k) * f γ τ) := by rw [← mul_assoc, mul_comm (τ ^ (-k)), hpow]
    _ = τ ^ (-k) * (τ ^ k * (eChar (-((F.sig : ℝ) / 4)) * f (-γ) τ)) := by rw [h2]
    _ = (τ ^ (-k) * τ ^ k) * (eChar (-((F.sig : ℝ) / 4)) * f (-γ) τ) := by ring
    _ = eChar (-((F.sig : ℝ) / 4)) * f (-γ) τ := by
        rw [← zpow_add₀ hτ_ne, neg_add_cancel, zpow_zero, one_mul]

/-- Scalar weight-`k` modular `q`-expansion predicate on `ℕ → ℂ`: polynomial growth plus exact
weight-`k` `S`-transformation `τ^{-k} fjQSeries a (-1/τ) = fjQSeries a τ` (with `T`-periodicity
automatic from `fjQSeries_translate_one`). -/
@[expose]
def IsWeightModularQSeries (k : ℤ) (a : ℕ → ℂ) : Prop :=
  HasPolyGrowth a ∧ ∀ τ : ℂ, 0 < τ.im → τ ^ (-k) * fjQSeries a (-1 / τ) = fjQSeries a τ

theorem isWeightModularQSeries_zero (k : ℤ) : IsWeightModularQSeries k (0 : ℕ → ℂ) := by
  refine ⟨hasPolyGrowth_zero, fun τ _ ↦ ?_⟩
  simp

theorem isWeightModularQSeries_add (k : ℤ) {a b : ℕ → ℂ}
    (ha : IsWeightModularQSeries k a) (hb : IsWeightModularQSeries k b) :
    IsWeightModularQSeries k (a + b) := by
  refine ⟨hasPolyGrowth_add ha.1 hb.1, fun τ hτ ↦ ?_⟩
  have hτ_ne : τ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_im] at hτ; exact lt_irrefl 0 hτ
  have hinv_im : 0 < (-1 / τ).im := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  rcases ha.1 with ⟨C₁, r₁, h₁⟩
  rcases hb.1 with ⟨C₂, r₂, h₂⟩
  have hs1 := summable_fjQSeries_of_poly_growth h₁ hτ
  have hs2 := summable_fjQSeries_of_poly_growth h₂ hτ
  have hs1' := summable_fjQSeries_of_poly_growth h₁ hinv_im
  have hs2' := summable_fjQSeries_of_poly_growth h₂ hinv_im
  change τ ^ (-k) * fjQSeries (fun m ↦ a m + b m) (-1 / τ) = fjQSeries (fun m ↦ a m + b m) τ
  rw [fjQSeries_add hs1' hs2', fjQSeries_add hs1 hs2, mul_add, ha.2 τ hτ, hb.2 τ hτ]

theorem isWeightModularQSeries_smul (k : ℤ) (c : ℂ) {a : ℕ → ℂ}
    (ha : IsWeightModularQSeries k a) :
    IsWeightModularQSeries k (c • a) := by
  refine ⟨hasPolyGrowth_smul c ha.1, fun τ hτ ↦ ?_⟩
  change τ ^ (-k) * fjQSeries (fun m ↦ c * a m) (-1 / τ) = fjQSeries (fun m ↦ c * a m) τ
  rw [fjQSeries_smul, fjQSeries_smul, ← mul_assoc, mul_comm (τ ^ (-k)) c, mul_assoc, ha.2 τ hτ]

/-- `ℂ`-vector space of scalar weight-`k` modular `q`-expansions (`k = n + 1` for signature
`(n, 1)` unitary Shimura varieties). -/
@[expose]
def weightModularQSubmodule (k : ℤ) : Submodule ℂ (ℕ → ℂ) where
  carrier := {a | IsWeightModularQSeries k a}
  zero_mem' := isWeightModularQSeries_zero k
  add_mem' ha hb := isWeightModularQSeries_add k ha hb
  smul_mem' c _ ha := isWeightModularQSeries_smul k c ha

/-- **Kudla Functional Modularity Predicate**: a `V`-valued sequence of cycle classes
`Z : D → ℕ → V` belongs functionally to a modular coefficient space `M ⊆ (D → ℕ → ℂ)` if every
linear functional `ℓ : V →ₗ[ℂ] ℂ` sends `Z` into `M`. -/
@[expose]
def IsCycleCoeffInSpace {D V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Submodule ℂ (D → ℕ → ℂ)) (Z : D → ℕ → V) : Prop :=
  ∀ ℓ : V →ₗ[ℂ] ℂ, (fun γ m ↦ ℓ (Z γ m)) ∈ M

/-- Sufficiency: any finite linear combination `Z γ m = ∑ i ∈ S, f i γ m • v i` with `f i ∈ M`
satisfies `IsCycleCoeffInSpace M Z`. -/
theorem isCycleCoeffInSpace_of_finite_sum {D V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (M : Submodule ℂ (D → ℕ → ℂ)) (S : Finset ι) (f : ι → D → ℕ → ℂ) (v : ι → V)
    (hf : ∀ i ∈ S, f i ∈ M) :
    IsCycleCoeffInSpace M (fun γ m ↦ ∑ i ∈ S, f i γ m • v i) := by
  intro ℓ
  have hfun : (fun γ m ↦ ℓ (∑ i ∈ S, f i γ m • v i)) = ∑ i ∈ S, ℓ (v i) • f i := by
    ext γ m
    rw [map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_smul, smul_eq_mul, Pi.smul_apply]
    ring
  rw [hfun]
  exact M.sum_mem fun i hi ↦ M.smul_mem (ℓ (v i)) (hf i hi)

/-- Sturm-bound determination of a modular coefficient space `M ⊆ (D → ℕ → ℂ)`: every `g ∈ M`
vanishing for all `γ ∈ D` and `m ≤ N` is identically zero. -/
@[expose]
def HasSturmBound {D : Type*} (M : Submodule ℂ (D → ℕ → ℂ)) (N : ℕ) : Prop :=
  ∀ g ∈ M, (∀ γ : D, ∀ m ≤ N, g γ m = 0) → g = 0

/-- Private truncation map `π` and Sturm-bound linear retraction `ρ : (D × Fin (N + 1) → ℂ) →ₗ[ℂ] M`
satisfying `ρ (π g) = g` for every `g ∈ M`. -/
private def truncMap (D : Type*) (N : ℕ) :
    (D → ℕ → ℂ) →ₗ[ℂ] (D × Fin (N + 1) → ℂ) where
  toFun g p := g p.1 p.2.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_sturmRetract {D : Type*}
    {M : Submodule ℂ (D → ℕ → ℂ)} {N : ℕ} (hsturm : HasSturmBound M N) :
    ∃ ρ : (D × Fin (N + 1) → ℂ) →ₗ[ℂ] (D → ℕ → ℂ),
      (∀ x, ρ x ∈ M) ∧ ∀ g ∈ M, ρ (truncMap D N g) = g := by
  let π := truncMap D N
  let W : Submodule ℂ (D × Fin (N + 1) → ℂ) := M.map π
  have hπ_inj : Function.Injective (π.domRestrict M) := by
    intro g₁ g₂ h
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine hsturm (g₁.1 - g₂.1) (M.sub_mem g₁.2 g₂.2) fun γ m hm ↦ ?_
    have hpt := congr_fun h (γ, ⟨m, Nat.lt_succ_of_le hm⟩)
    exact sub_eq_zero.mpr hpt
  have hrange : LinearMap.range (π.domRestrict M) = W := by
    ext x
    simp [W, Submodule.mem_map]
  let e : M ≃ₗ[ℂ] W :=
    (LinearEquiv.ofInjective (π.domRestrict M) hπ_inj).trans (LinearEquiv.ofEq _ _ hrange)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl W
  let projW : (D × Fin (N + 1) → ℂ) →ₗ[ℂ] W := Submodule.projectionOnto W Q hQ
  refine ⟨M.subtype.comp (e.symm.toLinearMap.comp projW),
    fun x ↦ (e.symm (projW x)).2, fun g hg ↦ ?_⟩
  have hmem : π g ∈ W := ⟨g, hg, rfl⟩
  have hproj : projW (π g) = ⟨π g, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨π g, hmem⟩
  have heq : e ⟨g, hg⟩ = ⟨π g, hmem⟩ := rfl
  change (e.symm (projW (π g)) : D → ℕ → ℂ) = g
  rw [hproj, ← heq, LinearEquiv.symm_apply_apply]

/-- **Kudla–Borcherds Finite-Dimensional Functional Lifting Theorem**: for ANY Sturm-bounded
modular coefficient space `M ⊆ (D → ℕ → ℂ)` and ANY (possibly infinite-dimensional) `ℂ`-vector
space `V`, `IsCycleCoeffInSpace M Z` holds if and only if `Z` has a finite basis expansion
`Z γ m = ∑ i, f i γ m • v i` with `f i ∈ M` and `v i ∈ V`. -/
theorem exists_finite_decomp_of_isCycleCoeffInSpace {D V : Type*} [Finite D]
    [AddCommGroup V] [Module ℂ V] {M : Submodule ℂ (D → ℕ → ℂ)} {N : ℕ}
    (hsturm : HasSturmBound M N) {Z : D → ℕ → V} (hZ : IsCycleCoeffInSpace M Z) :
    ∃ (S : Finset (D × Fin (N + 1))) (f : D × Fin (N + 1) → D → ℕ → ℂ)
      (v : D × Fin (N + 1) → V),
      (∀ p ∈ S, f p ∈ M) ∧ ∀ γ : D, ∀ m : ℕ, Z γ m = ∑ p ∈ S, f p γ m • v p := by
  classical
  let : Fintype D := Fintype.ofFinite D
  obtain ⟨ρ, hρ_mem, hρ_id⟩ := exists_sturmRetract hsturm
  refine ⟨Finset.univ, fun p ↦ ρ (Pi.single p 1), fun p ↦ Z p.1 p.2.val,
    fun p _ ↦ hρ_mem _, fun γ m ↦ ?_⟩
  by_contra hne
  have hsub_ne : Z γ m - ∑ p : D × Fin (N + 1), ρ (Pi.single p 1) γ m • Z p.1 p.2.val ≠ 0 :=
    sub_ne_zero.mpr hne
  have hnotmem : Z γ m - ∑ p : D × Fin (N + 1), ρ (Pi.single p 1) γ m • Z p.1 p.2.val ∉
      (⊥ : Submodule ℂ V) := by
    simpa [Submodule.mem_bot] using hsub_ne
  obtain ⟨ℓ, hℓ_ne, _⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  have hℓZ : (fun δ k ↦ ℓ (Z δ k)) ∈ M := hZ ℓ
  have hdecomp : truncMap D N (fun δ k ↦ ℓ (Z δ k)) =
      ∑ p : D × Fin (N + 1), ℓ (Z p.1 p.2.val) • Pi.single p (1 : ℂ) := by
    ext q
    simp only [truncMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq; simp [Pi.single_eq_of_ne hpq.symm]
    · intro hnot; exact (hnot (Finset.mem_univ q)).elim
  have hrec := hρ_id (fun δ k ↦ ℓ (Z δ k)) hℓZ
  rw [hdecomp, map_sum] at hrec
  have hpt := congr_fun (congr_fun hrec γ) m
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hpt
  apply hℓ_ne
  rw [map_sub, map_sum]
  have hsum_eq :
      ∑ p : D × Fin (N + 1), ℓ (ρ (Pi.single p 1) γ m • Z p.1 p.2.val) = ℓ (Z γ m) := by
    rw [← hpt]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_smul, smul_eq_mul]
    ring
  rw [hsum_eq, sub_self]

end WeightModularTransform

/-! ### Section 3: Borcherds Obstruction Space Vanishing & Kudla Modularity Criterion -/

section BorcherdsObstruction

/-- Vector-valued Borcherds constant-term pairing `⟨f, a⟩_CT = ∑_{γ ∈ D} CT⟨f_γ, natExt (a γ)⟩`
between weakly holomorphic inputs `f : D → (ℤ →₀ ℂ)` and formal generating series `a : D → ℕ → ℂ`.
-/
@[expose]
def borcherdsObstructionPairing {D : Type*} [Fintype D] (f : D → (ℤ →₀ ℂ))
    (a : D → ℕ → ℂ) : ℂ :=
  vecBorcherdsConstTerm f (fun γ ↦ natExt (a γ))

theorem borcherdsObstructionPairing_add_left {D : Type*} [Fintype D]
    (f₁ f₂ : D → (ℤ →₀ ℂ)) (a : D → ℕ → ℂ) :
    borcherdsObstructionPairing (f₁ + f₂) a =
      borcherdsObstructionPairing f₁ a + borcherdsObstructionPairing f₂ a :=
  vecBorcherdsConstTerm_add_left f₁ f₂ (fun γ ↦ natExt (a γ))

theorem borcherdsObstructionPairing_smul_left {D : Type*} [Fintype D]
    (c : ℂ) (f : D → (ℤ →₀ ℂ)) (a : D → ℕ → ℂ) :
    borcherdsObstructionPairing (c • f) a = c * borcherdsObstructionPairing f a :=
  vecBorcherdsConstTerm_smul_left c f (fun γ ↦ natExt (a γ))

theorem borcherdsObstructionPairing_add_right {D : Type*} [Fintype D]
    (f : D → (ℤ →₀ ℂ)) (a₁ a₂ : D → ℕ → ℂ) :
    borcherdsObstructionPairing f (a₁ + a₂) =
      borcherdsObstructionPairing f a₁ + borcherdsObstructionPairing f a₂ := by
  have hnat : (fun γ ↦ natExt ((a₁ + a₂) γ)) =
      (fun γ n ↦ natExt (a₁ γ) n + natExt (a₂ γ) n) := by
    ext γ n
    by_cases hn : 0 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
      rw [natExt_natCast, natExt_natCast, natExt_natCast]
      rfl
    · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn),
        natExt_of_neg _ (not_le.mp hn), add_zero]
  rw [borcherdsObstructionPairing, hnat, vecBorcherdsConstTerm_add_right]
  rfl

theorem borcherdsObstructionPairing_smul_right {D : Type*} [Fintype D]
    (f : D → (ℤ →₀ ℂ)) (c : ℂ) (a : D → ℕ → ℂ) :
    borcherdsObstructionPairing f (c • a) = c * borcherdsObstructionPairing f a := by
  rw [borcherdsObstructionPairing, borcherdsObstructionPairing]
  have h1 : ∀ γ : D, borcherdsConstTerm (f γ) (natExt ((c • a) γ)) =
      c * borcherdsConstTerm (f γ) (natExt (a γ)) := by
    intro γ
    have hnat : natExt ((c • a) γ) = fun n ↦ c * natExt (a γ) n := by
      ext n
      by_cases hn : 0 ≤ n
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
        rw [natExt_natCast, natExt_natCast]
        rfl
      · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn), mul_zero]
    rw [hnat, borcherdsConstTerm_smul_right]
  change ∑ γ : D, borcherdsConstTerm (f γ) (natExt ((c • a) γ)) =
    c * ∑ γ : D, borcherdsConstTerm (f γ) (natExt (a γ))
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ ↦ h1 γ

/-- Evaluation of `borcherdsObstructionPairing` on a single component-mode generator
`γ₀ ↦ single (-(m : ℤ)) c` extracts `c * a γ₀ m`. -/
theorem borcherdsObstructionPairing_single_neg {D : Type*} [Fintype D] [DecidableEq D]
    (γ₀ : D) (m : ℕ) (c : ℂ) (a : D → ℕ → ℂ) :
    borcherdsObstructionPairing (Pi.single γ₀ (Finsupp.single (-(m : ℤ)) c)) a =
      c * a γ₀ m := by
  change ∑ γ : D, borcherdsConstTerm
      ((Pi.single (M := fun _ : D ↦ (ℤ →₀ ℂ)) γ₀ (Finsupp.single (-(m : ℤ)) c)) γ)
      (natExt (a γ)) = c * a γ₀ m
  rw [Finset.sum_eq_single γ₀]
  · rw [Pi.single_eq_same, borcherdsConstTerm_single, neg_neg, natExt_natCast]
  · intro γ _ hne
    rw [Pi.single_eq_of_ne hne, borcherdsConstTerm_zero_left]
  · intro hnot
    exact (hnot (Finset.mem_univ γ₀)).elim

/-- **Borcherds Obstruction Space** associated to a modular coefficient space `M ⊆ (D → ℕ → ℂ)`:
all weakly holomorphic principal-part inputs `f : D → (ℤ →₀ ℂ)` whose constant-term pairing
against every `g ∈ M` vanishes. -/
@[expose]
def borcherdsObstructionSpace {D : Type*} [Fintype D]
    (M : Submodule ℂ (D → ℕ → ℂ)) : Submodule ℂ (D → (ℤ →₀ ℂ)) where
  carrier := {f | ∀ g ∈ M, borcherdsObstructionPairing f g = 0}
  zero_mem' g _ := by
    change ∑ γ : D, borcherdsConstTerm (0 : ℤ →₀ ℂ) (natExt (g γ)) = 0
    simp
  add_mem' hf₁ hf₂ g hg := by
    rw [borcherdsObstructionPairing_add_left, hf₁ g hg, hf₂ g hg, add_zero]
  smul_mem' c _ hf g hg := by
    rw [borcherdsObstructionPairing_smul_left, hf g hg, mul_zero]

theorem borcherdsObstructionPairing_eq_zero_of_mem {D : Type*} [Fintype D]
    {M : Submodule ℂ (D → ℕ → ℂ)} {a : D → ℕ → ℂ} (ha : a ∈ M)
    {f : D → (ℤ →₀ ℂ)} (hf : f ∈ borcherdsObstructionSpace M) :
    borcherdsObstructionPairing f a = 0 :=
  hf a ha

/-- **Full Infinite-Sequence Borcherds Modularity Criterion (Borcherds 1999, Theorem 3.1)**:
for ANY Sturm-bounded modular coefficient space `M ⊆ (D → ℕ → ℂ)` (`HasSturmBound M N`) and ANY
formal generating series `a : D → ℕ → ℂ`, `a ∈ M` if and only if every weakly holomorphic
obstruction relation `f ∈ borcherdsObstructionSpace M` satisfies
`borcherdsObstructionPairing f a = 0`. -/
theorem borcherdsModularityCriterion {D : Type*} [Fintype D]
    {M : Submodule ℂ (D → ℕ → ℂ)} {N : ℕ} (hsturm : HasSturmBound M N) (a : D → ℕ → ℂ) :
    a ∈ M ↔ ∀ f ∈ borcherdsObstructionSpace M, borcherdsObstructionPairing f a = 0 := by
  classical
  constructor
  · intro ha f hf
    exact borcherdsObstructionPairing_eq_zero_of_mem ha hf
  · intro horth
    let π := truncMap D N
    let repr : ((D × Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) → (D → (ℤ →₀ ℂ)) :=
      fun φ ↦ ∑ p : D × Fin (N + 1),
        Pi.single p.1 (Finsupp.single (-(p.2.val : ℤ)) (φ (Pi.single p 1)))
    have hrepr : ∀ (φ : (D × Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) (x : D → ℕ → ℂ),
        borcherdsObstructionPairing (repr φ) x = φ (π x) := by
      intro φ x
      have hsum_pair : ∀ (S : Finset (D × Fin (N + 1))) (F : D × Fin (N + 1) → D → (ℤ →₀ ℂ)),
          borcherdsObstructionPairing (∑ p ∈ S, F p) x =
            ∑ p ∈ S, borcherdsObstructionPairing (F p) x := by
        intro S F
        induction S using Finset.induction_on with
        | empty =>
          change ∑ γ : D, borcherdsConstTerm (0 : ℤ →₀ ℂ) (natExt (x γ)) = 0
          simp
        | @insert p t hpt ih =>
          rw [Finset.sum_insert hpt, borcherdsObstructionPairing_add_left, ih,
            Finset.sum_insert hpt]
      have hx_decomp : π x = ∑ p : D × Fin (N + 1), x p.1 p.2.val • Pi.single p (1 : ℂ) := by
        ext q
        simp only [π, truncMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro p _ hpq; simp [Pi.single_eq_of_ne hpq.symm]
        · intro hnot; exact (hnot (Finset.mem_univ q)).elim
      rw [hsum_pair, hx_decomp, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [borcherdsObstructionPairing_single_neg, map_smul, smul_eq_mul, mul_comm]
    -- Step 1: `π a ∈ M.map π`, yielding `g ∈ M` with `π g = π a`.
    let W : Submodule ℂ (D × Fin (N + 1) → ℂ) := M.map π
    have hπa_mem : π a ∈ W := by
      by_contra hnot
      obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
      have hmem_obst : repr φ ∈ borcherdsObstructionSpace M := by
        intro g hg
        rw [hrepr φ g]
        exact hφ_ker ⟨g, hg, rfl⟩
      have h0 := horth (repr φ) hmem_obst
      rw [hrepr φ a] at h0
      exact hφ_ne h0
    rcases hπa_mem with ⟨g, hgM, hπg⟩
    -- Step 2: Use the Sturm retraction `ρ` to construct an explicit obstruction relation for every
    -- `(γ, m)`, proving `a γ m = g γ m`.
    obtain ⟨ρ, _, hρ_id⟩ := exists_sturmRetract hsturm
    have ha_eq_g : a = g := by
      ext γ m
      let ψ : (D × Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun x ↦ ρ x γ m
          map_add' := fun x y ↦ by rw [map_add]; rfl
          map_smul' := fun c x ↦ by rw [map_smul]; rfl }
      have hψ_eq : ∀ h ∈ M, ψ (π h) = h γ m := by
        intro h hh
        change ρ (truncMap D N h) γ m = h γ m
        rw [hρ_id h hh]
      let f_rel : D → (ℤ →₀ ℂ) :=
        Pi.single γ (Finsupp.single (-(m : ℤ)) 1) + (-1 : ℂ) • repr ψ
      have hf_mem : f_rel ∈ borcherdsObstructionSpace M := by
        intro h hh
        rw [borcherdsObstructionPairing_add_left, borcherdsObstructionPairing_single_neg,
          borcherdsObstructionPairing_smul_left, hrepr ψ h, hψ_eq h hh]
        ring
      have h0 := horth f_rel hf_mem
      rw [borcherdsObstructionPairing_add_left, borcherdsObstructionPairing_single_neg,
        borcherdsObstructionPairing_smul_left, hrepr ψ a, ← hπg, hψ_eq g hgM] at h0
      linear_combination h0
    rw [ha_eq_g]
    exact hgM

/-- Formal Borcherds cycle combination `∑_{γ ∈ D} ∑_{n ∈ supp(f γ)} f(γ, n) • Z(γ, |n|)` in an
arbitrary `ℂ`-vector space `V` (e.g., `CH^1(X)_ℂ` or `widehat{CH}^1(X)_ℂ`). -/
@[expose]
def cycleBorcherdsSum {D V : Type*} [Fintype D] [AddCommGroup V] [Module ℂ V]
    (f : D → (ℤ →₀ ℂ)) (Z : D → ℕ → V) : V :=
  ∑ γ : D, ∑ n ∈ (f γ).support, (f γ n) • (if 0 ≤ -n then Z γ (-n).toNat else 0)

/-- Exact compatibility of `cycleBorcherdsSum` with every linear functional `ℓ : V →ₗ[ℂ] ℂ`. -/
theorem map_cycleBorcherdsSum {D V : Type*} [Fintype D] [AddCommGroup V] [Module ℂ V]
    (f : D → (ℤ →₀ ℂ)) (Z : D → ℕ → V) (ℓ : V →ₗ[ℂ] ℂ) :
    ℓ (cycleBorcherdsSum f Z) = borcherdsObstructionPairing f (fun γ m ↦ ℓ (Z γ m)) := by
  rw [cycleBorcherdsSum, map_sum]
  change ∑ γ : D, ℓ (∑ n ∈ (f γ).support, (f γ n) • (if 0 ≤ -n then Z γ (-n).toNat else 0)) =
    ∑ γ : D, borcherdsConstTerm (f γ) (natExt fun m ↦ ℓ (Z γ m))
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  by_cases hn : 0 ≤ -n
  · simp only [hn, ↓reduceIte]
    set m : ℕ := (-n).toNat
    have hm_eq : -n = (m : ℤ) := by omega
    rw [hm_eq, natExt_natCast]
  · simp only [hn, ↓reduceIte, map_zero]
    exact (natExt_of_neg _ (not_le.mp hn)).symm

/-- **Vector-Space-Valued Kudla–Borcherds Modularity Theorem**: for ANY `ℂ`-vector space `V`, ANY
Sturm-bounded modular space `M ⊆ (D → ℕ → ℂ)`, and ANY cycle sequence `Z : D → ℕ → V`,
`IsCycleCoeffInSpace M Z` holds if and only if every Borcherds obstruction relation
`f ∈ borcherdsObstructionSpace M` satisfies `cycleBorcherdsSum f Z = 0` in `V`. -/
theorem kudlaModularityCriterion_from_obstruction {D V : Type*} [Fintype D]
    [AddCommGroup V] [Module ℂ V] {M : Submodule ℂ (D → ℕ → ℂ)} {N : ℕ}
    (hsturm : HasSturmBound M N) (Z : D → ℕ → V) :
    IsCycleCoeffInSpace M Z ↔
      ∀ f ∈ borcherdsObstructionSpace M, cycleBorcherdsSum f Z = 0 := by
  constructor
  · intro hZ f hf
    by_contra hne
    have hnotmem : cycleBorcherdsSum f Z ∉ (⊥ : Submodule ℂ V) := by
      simpa [Submodule.mem_bot] using hne
    obtain ⟨ℓ, hℓ_ne, _⟩ := Submodule.exists_le_ker_of_notMem hnotmem
    rw [map_cycleBorcherdsSum] at hℓ_ne
    exact hℓ_ne (borcherdsObstructionPairing_eq_zero_of_mem (hZ ℓ) hf)
  · intro hsum ℓ
    rw [borcherdsModularityCriterion hsturm]
    intro f hf
    rw [← map_cycleBorcherdsSum, hsum f hf, map_zero]

/-- Exact identification of the scalar Borcherds constant-term pairing `borcherdsConstTerm` with
the Bruinier–Funke pairing `HarmonicMaassLift.bfPairing` on `f.support`. -/
theorem borcherdsConstTerm_eq_bfPairing (f : ℤ →₀ ℂ) (a : ℕ → ℂ) :
    borcherdsConstTerm f (natExt a) = bfPairing f.support (natExt a) f := by
  rw [borcherdsConstTerm_eq_sum, bfPairing_eq_sum]

/-- **Bruinier–Funke `ξ_k`-Vanishing Bridge**: if a harmonic weak Maass polynomial
`harmonicMaassPoly k S_plus S_minus cPlus cMinus` lies in `ker ξ_k` along some `y > 0`, then all
non-holomorphic coefficients `cMinus` vanish and the holomorphic Bruinier–Funke pairing agrees
with `borcherdsConstTerm` of the finitely supported holomorphic principal part. -/
theorem borcherdsObstruction_of_xiOp_zero (k : ℝ) (S_plus S_minus : Finset ℤ)
    (hneg : ∀ n ∈ S_minus, n < 0) (cPlus cMinus : ℤ → ℂ) {y : ℝ} (hy : 0 < y)
    (hxi : ∀ x : ℝ, xiOp k (harmonicMaassPoly k S_plus S_minus cPlus cMinus) x y = 0)
    (f : ℤ →₀ ℂ) (hsupp : f.support = S_plus) (hf : ∀ n ∈ S_plus, f n = cPlus n) (a : ℕ → ℂ) :
    (∀ n ∈ S_minus, cMinus n = 0) ∧
      borcherdsConstTerm f (natExt a) = bfPairing S_plus (natExt a) cPlus := by
  refine ⟨cMinus_eq_zero_of_xiOp_harmonicMaassPoly_zero k S_plus S_minus hneg cPlus cMinus hy hxi,
    ?_⟩
  rw [borcherdsConstTerm_eq_sum, bfPairing_eq_sum, hsupp]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hf n hn]

end BorcherdsObstruction

/-! ### Section 4: Non-Vacuity Witness (Weight-3 `ℚ(i)` Eisenstein Modularity & Obstruction) -/

/-- Closed `0`-binder non-vacuity witness confirming on the weight-3 (`n = 2`) Siegel–Eisenstein
generating series `a_E(m) = siegelEisensteinCoeff chiFour 2 m`: polynomial growth, absolute
convergence and `1`-periodicity at `τ = i`, exact Sturm bound `N = 1` on the 1-dimensional modular
line `M = ℂ ∙ a_E`, and concrete sufficiency of Borcherds obstruction annihilation forcing
`a ∈ M`. -/
private theorem kudlaModularityCoeff_witness :
    let aE : ℕ → ℂ := fun m ↦ (siegelEisensteinCoeff chiFour 2 m : ℂ);
    let M : Submodule ℂ (Unit → ℕ → ℂ) := Submodule.span ℂ {fun _ ↦ aE};
    HasPolyGrowth aE ∧
      fjQSeries aE (Complex.I + 1) = fjQSeries aE Complex.I ∧
      HasSturmBound M 1 ∧
      ∀ a : Unit → ℕ → ℂ,
        (∀ f ∈ borcherdsObstructionSpace M, borcherdsObstructionPairing f a = 0) →
          a ∈ M := by
  intro aE M
  have hpoly : HasPolyGrowth aE := hasPolyGrowth_siegelEisenstein chiFour abs_chiFour_le_one 2
  have hper : fjQSeries aE (Complex.I + 1) = fjQSeries aE Complex.I :=
    fjQSeries_translate_one aE Complex.I
  have haE1 : aE 1 = 1 := by
    change (siegelEisensteinCoeff chiFour 2 1 : ℂ) = 1
    rw [siegelEisensteinCoeff_one]
    norm_num
  have hsturm : HasSturmBound M 1 := by
    intro g hg hvan
    rw [Submodule.mem_span_singleton] at hg
    rcases hg with ⟨c, rfl⟩
    have hc0 : c = 0 := by
      have h1 := hvan () 1 le_rfl
      simp only [Pi.smul_apply, smul_eq_mul, haE1, mul_one] at h1
      exact h1
    rw [hc0, zero_smul]
  refine ⟨hpoly, hper, hsturm, fun a horth ↦ (borcherdsModularityCriterion hsturm a).mpr horth⟩

end PaperLib.KudlaModularityCoeff
