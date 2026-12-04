/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HeckeSpecialDivisor
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BorcherdsSingularLift
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.SpecialDivisorGreen
public import PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight.KudlaRapoportDegree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borcherds Green Functions on CM Cycles, Rankin–Selberg Derivatives, and Bruinier–Yang Heights

Develops the arithmetic height and central `L`-derivative theory for Borcherds singular theta lifts
on unitary Shimura varieties of signature `(d, 1)`, combining Borcherds Green functions evaluated
on CM zero-cycles, spherical Hecke equivariance, Rankin–Selberg and inert-prime Siegel–Eisenstein
Dirichlet series derivatives at `s = 0`, exact Bruinier–Yang / BHKRY CM-value formulas, and
uniform archimedean decay estimates, following Jan Hendrik Bruinier (*Borcherds Products on
`O(2, l)` and Chern Classes of Heegner Divisors*, LNM **1780**, Springer, 2002), Jan Hendrik
Bruinier and Tonghai Yang (*Faltings heights of CM cycles and derivatives of L-functions*,
*Invent. Math.* **177**, 2009, 631–681), Stephen S. Kudla (*Central derivatives of Eisenstein
series and height pairings*, *Ann. of Math.* **146**, 1997, 545–646), Stephen S. Kudla and
Michael Rapoport (*Special cycles on unitary Shimura varieties I*, *Invent. Math.* **184**, 2011,
629–682), and Jan Hendrik Bruinier, Benjamin Howard, Stephen S. Kudla, Michael Rapoport, and
Tonghai Yang (*Astérisque* **421**, 2020), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Borcherds Green Functions on CM Zero-Cycles & Hecke Equivariance**:
   Defines the pure archimedean Borcherds Green function `borcherdsGreenFn f Φ z`, its CM
   zero-cycle average `borcherdsGreenCMAvg C degWt pts f Φ`, and the full arithmetic Borcherds CM
   height `borcherdsGreenCMHeight`. Proves exact commutation with `borcherdsConstTerm`, linearity,
   disjoint CM-cycle combination, exact `U(d, 1)`-invariance for both Bruinier harmonic and Kudla
   special-divisor Green families, and exact Hecke equivariance and eigen-scaling under
   `HeckeSpecialDivisor.heckePolarOp`.
2. **Rankin–Selberg & Siegel Local-Density `L`-Series and Exact `s = 0` Derivatives**:
   Defines the Dirichlet pairing `rankinSelbergL f a s`, the general Eisenstein pairing
   `eisensteinPairedL f E s`, the normalized inert-prime local-density Euler product
   `inertSiegelEulerProd m s`, and the global Siegel product series `siegelProductL f s`. Proves
   exact coprime multiplicativity of `inertSiegelEulerProd`, central-value matching with
   `borcherdsConstTerm` at `s = 0`, exact negative `s = 0` derivative identities (including
   `-deriv (siegelProductL f) 0 = CT⟨polarPart f, krInertFiniteDegree⟩`), strict positivity for
   non-negative polar inputs, and exact `s = 0` Hecke eigen-scaling against Siegel–Eisenstein
   coefficients.
3. **Bruinier–Yang / BHKRY CM-Value Identities & Uniform Decay Bounds**:
   Proves the exact Bruinier–Yang CM-value decomposition equating CM averages of Borcherds lifts to
   `f(0) c₀ - L'(0) + Φ_CM(f)` for general Eisenstein pairings, inert-prime Siegel products, and
   logarithmic Rankin–Selberg series; bridges `BorcherdsSingularLift.borcherdsKRArithLift` to
   `-deriv (siegelProductL f) 0` (exponential remainder bound and large-`y` convergence); and
   establishes uniform `O(R₀^{-d})` (Bruinier harmonic) and exponential `O(e^{-T₀}/T₀)` (Kudla)
   upper bounds on Borcherds Green CM averages.

## Main definitions

* `borcherdsGreenFn`, `borcherdsGreenCMAvg`, `borcherdsGreenCMHeight`: archimedean Borcherds Green
  function, CM zero-cycle average, and arithmetic CM height.
* `rankinSelbergL`, `eisensteinPairedL`, `inertSiegelEulerProd`, `siegelProductL`: Rankin–Selberg
  Dirichlet pairing, general Eisenstein pairing, inert-prime Euler product, and global Siegel
  product series.

## Main results

* `borcherdsGreenCMAvg_eq_constTerm`, `borcherdsGreenCMAvg_harmonic_unitary`,
  `borcherdsGreenCMAvg_kudla_unitary`, `borcherdsGreenCMAvg_heckePolarOp`,
  `borcherdsGreenCMAvg_hecke_eigen`.
* `hasDerivAt_rankinSelbergL_zero`, `neg_deriv_rankinSelbergL_zero`,
  `rankinSelbergL_zero_heckePolarOp_siegel`, `inertSiegelEulerProd_mul_coprime`,
  `hasDerivAt_inertSiegelEulerProd_zero`, `neg_deriv_siegelProductL_zero_eq_krInertPairing`,
  `neg_deriv_siegelProductL_pos`.
* `borcherdsCMValue_eq_neg_deriv_eisenstein_add_green`,
  `borcherdsCMValue_inert_eq_siegelDeriv_add_green`,
  `borcherdsGreenCMHeight_rankinSelberg_log`, `abs_borcherdsKRArithLift_sub_siegelDeriv_le`,
  `tendsto_borcherdsKRArithLift_siegelDeriv`, `borcherdsGreenCMAvg_harmonic_le_inv_pow`,
  `borcherdsGreenCMAvg_kudla_le_exp`.

## References

* J. H. Bruinier, *Borcherds Products on `O(2, l)` and Chern Classes of Heegner Divisors*,
  Lecture Notes in Mathematics **1780**, Springer, Berlin (2002), doi:10.1007/b83278.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), no. 3, 631–681, doi:10.1007/s00222-009-0192-8.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646, doi:10.2307/2952456.
* S. S. Kudla and M. Rapoport, *Special cycles on unitary Shimura varieties I. Unramified local
  theory*, Invent. Math. **184** (2011), no. 3, 629–682, doi:10.1007/s00222-010-0298-z.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125,
  doi:10.24033/ast.1126.
-/

public noncomputable section

open Filter Finset Topology
open PaperLib.BorcherdsSingularLift
open PaperLib.HeckeSpecialDivisor
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.SpecialCycleDegree
open PaperLib.SpecialDivisorGreen
open scoped BigOperators Matrix

namespace PaperLib.BorcherdsGreenHeight

/-! ### Private Polar-Part Helpers -/

private theorem neg_of_mem_polarPart_support {R : Type*} [CommRing R] {f : ℤ →₀ R} {n : ℤ}
    (hn : n ∈ (polarPart f).support) : n < 0 := by
  by_contra hge
  exact Finsupp.mem_support_iff.mp hn (polarPart_apply_of_nonneg f (not_lt.mp hge))

private theorem polarPart_zero_eq {R : Type*} [CommRing R] :
    polarPart (0 : ℤ →₀ R) = 0 := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    exact polarPart_apply_of_neg _ hk0
  · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]
    rfl

private theorem polarPart_add_eq {R : Type*} [CommRing R] (f₁ f₂ : ℤ →₀ R) :
    polarPart (f₁ + f₂) = polarPart f₁ + polarPart f₂ := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    rw [Finsupp.add_apply, polarPart_apply_of_neg _ hk0, polarPart_apply_of_neg _ hk0,
      polarPart_apply_of_neg _ hk0, Finsupp.add_apply]
  · have hge : 0 ≤ n := not_lt.mp hn
    rw [Finsupp.add_apply, polarPart_apply_of_nonneg _ hge, polarPart_apply_of_nonneg _ hge,
      polarPart_apply_of_nonneg _ hge, add_zero]

private theorem polarPart_smul_eq {R : Type*} [CommRing R] (a : R) (f : ℤ →₀ R) :
    polarPart (a • f) = a • polarPart f := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    rw [Finsupp.smul_apply, polarPart_apply_of_neg _ hk0, polarPart_apply_of_neg _ hk0,
      Finsupp.smul_apply]
  · have hge : 0 ≤ n := not_lt.mp hn
    rw [Finsupp.smul_apply, polarPart_apply_of_nonneg _ hge, polarPart_apply_of_nonneg _ hge,
      smul_zero]

private theorem polarPart_single_neg_eq {R : Type*} [CommRing R] {m : ℕ} (hm : 0 < m) (c : R) :
    polarPart (Finsupp.single (-(m : ℤ)) c) = Finsupp.single (-(m : ℤ)) c := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    exact polarPart_apply_of_neg _ hk0
  · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]
    have hne : n ≠ -(m : ℤ) := by omega
    exact (Finsupp.single_eq_of_ne (b := c) hne).symm

private theorem polarPart_heckePolarOp_eq {R : Type*} [CommRing R] (χ : ℕ →* R) (r : ℕ) {p : ℕ}
    (hp : p.Prime) (f : ℤ →₀ R) :
    polarPart (heckePolarOp χ r p f) = heckePolarOp χ r p f := by
  ext n
  by_cases hn : n < 0
  · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
    exact polarPart_apply_of_neg _ hk0
  · have hge : 0 ≤ n := not_lt.mp hn
    rw [polarPart_apply_of_nonneg _ hge, heckePolarOp_apply_of_nonneg χ r hp f hge]

private theorem borcherdsConstTerm_polarPart_natExt_eq_sum {R : Type*} [CommRing R]
    (f : ℤ →₀ R) (a : ℕ → R) :
    borcherdsConstTerm (polarPart f) (natExt a) =
      ∑ n ∈ (polarPart f).support, (polarPart f) n * a (-n).toNat := by
  rw [borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  rw [hm_eq, natExt_natCast]

/-! ### Section 1: Borcherds Green Functions on CM Zero-Cycles & Hecke Equivariance -/

section BorcherdsGreenCM

/-- Pure archimedean Borcherds Green function `Φ(f, z) = ∑_{m > 0} f(-m) Φ_m(z)` attached to a
weakly holomorphic principal-part input `f : ℤ →₀ ℝ` and a family `Φ : ℕ → α → ℝ` of special
divisor Green functions. -/
@[expose]
def borcherdsGreenFn {α : Type*} (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) : ℝ :=
  borcherdsConstTerm (polarPart f) (natExt fun m ↦ Φ m z)

theorem borcherdsGreenFn_eq {α : Type*} (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn f Φ z = borcherdsConstTerm (polarPart f) (natExt fun m ↦ Φ m z) :=
  rfl

@[simp]
theorem borcherdsGreenFn_zero_left {α : Type*} (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn (0 : ℤ →₀ ℝ) Φ z = 0 := by
  rw [borcherdsGreenFn, polarPart_zero_eq, borcherdsConstTerm_zero_left]

theorem borcherdsGreenFn_add_left {α : Type*} (f₁ f₂ : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn (f₁ + f₂) Φ z = borcherdsGreenFn f₁ Φ z + borcherdsGreenFn f₂ Φ z := by
  rw [borcherdsGreenFn, borcherdsGreenFn, borcherdsGreenFn, polarPart_add_eq,
    borcherdsConstTerm_add_left]

theorem borcherdsGreenFn_smul_left {α : Type*} (a : ℝ) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn (a • f) Φ z = a * borcherdsGreenFn f Φ z := by
  rw [borcherdsGreenFn, borcherdsGreenFn, polarPart_smul_eq, borcherdsConstTerm_smul_left]

theorem borcherdsGreenFn_single_neg {α : Type*} {m : ℕ} (hm : 0 < m) (c : ℝ) (Φ : ℕ → α → ℝ)
    (z : α) :
    borcherdsGreenFn (Finsupp.single (-(m : ℤ)) c) Φ z = c * Φ m z := by
  rw [borcherdsGreenFn, polarPart_single_neg_eq hm, borcherdsConstTerm_single, neg_neg,
    natExt_natCast]

theorem borcherdsGreenFn_add_right {α : Type*} (f : ℤ →₀ ℝ) (Φ₁ Φ₂ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn f (fun m w ↦ Φ₁ m w + Φ₂ m w) z =
      borcherdsGreenFn f Φ₁ z + borcherdsGreenFn f Φ₂ z := by
  rw [borcherdsGreenFn, borcherdsGreenFn, borcherdsGreenFn, ← borcherdsConstTerm_add_right]
  rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have hm_eq : -n = ((-n).toNat : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast, natExt_natCast]

theorem borcherdsGreenFn_smul_right {α : Type*} (f : ℤ →₀ ℝ) (a : ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn f (fun m w ↦ a * Φ m w) z = a * borcherdsGreenFn f Φ z := by
  rw [borcherdsGreenFn, borcherdsGreenFn, ← borcherdsConstTerm_smul_right]
  rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have hm_eq : -n = ((-n).toNat : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast]

/-- Normalized CM zero-cycle average of the Borcherds Green function `borcherdsGreenFn f Φ`
over a weighted CM zero-cycle `(C, degWt, pts)`. -/
@[expose]
def borcherdsGreenCMAvg {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) : ℝ :=
  cmCycleAvg C degWt pts (borcherdsGreenFn f Φ)

/-- **Exact Commutation of CM Averaging with the Borcherds Constant Term**:
`borcherdsGreenCMAvg C degWt pts f Φ = CT⟨polarPart f, m ↦ cmCycleAvg C degWt pts (Φ m)⟩`. -/
theorem borcherdsGreenCMAvg_eq_constTerm {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts f Φ =
      borcherdsConstTerm (polarPart f) (natExt fun m ↦ cmCycleAvg C degWt pts (Φ m)) := by
  rw [borcherdsGreenCMAvg]
  have hfn : borcherdsGreenFn f Φ =
      fun z ↦ ∑ n ∈ (polarPart f).support, (polarPart f) n * Φ (-n).toNat z := by
    ext z
    exact borcherdsConstTerm_polarPart_natExt_eq_sum f (fun m ↦ Φ m z)
  rw [hfn, cmCycleAvg_finset_sum, borcherdsConstTerm_polarPart_natExt_eq_sum]

@[simp]
theorem borcherdsGreenCMAvg_zero_left {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts (0 : ℤ →₀ ℝ) Φ = 0 := by
  rw [borcherdsGreenCMAvg_eq_constTerm, polarPart_zero_eq, borcherdsConstTerm_zero_left]

theorem borcherdsGreenCMAvg_add_left {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (f₁ f₂ : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts (f₁ + f₂) Φ =
      borcherdsGreenCMAvg C degWt pts f₁ Φ + borcherdsGreenCMAvg C degWt pts f₂ Φ := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsGreenCMAvg_eq_constTerm,
    borcherdsGreenCMAvg_eq_constTerm, polarPart_add_eq, borcherdsConstTerm_add_left]

theorem borcherdsGreenCMAvg_smul_left {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (a : ℝ) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts (a • f) Φ = a * borcherdsGreenCMAvg C degWt pts f Φ := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsGreenCMAvg_eq_constTerm,
    polarPart_smul_eq, borcherdsConstTerm_smul_left]

theorem borcherdsGreenCMAvg_single_neg {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) {m : ℕ} (hm : 0 < m) (c : ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts (Finsupp.single (-(m : ℤ)) c) Φ =
      c * cmCycleAvg C degWt pts (Φ m) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, polarPart_single_neg_eq hm,
    borcherdsConstTerm_single, neg_neg, natExt_natCast]

/-- Exact degree-weighted combination of `borcherdsGreenCMAvg` over a disjoint union of CM cycles.
-/
theorem borcherdsGreenCMAvg_union_disjoint {κ α : Type*} [DecidableEq κ] {C₁ C₂ : Finset κ}
    (hdisj : Disjoint C₁ C₂) (degWt : κ → ℝ) (pts : κ → α) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ)
    (hd₁ : cmCycleDegree C₁ degWt ≠ 0) (hd₂ : cmCycleDegree C₂ degWt ≠ 0) :
    borcherdsGreenCMAvg (C₁ ∪ C₂) degWt pts f Φ =
      (cmCycleDegree C₁ degWt * borcherdsGreenCMAvg C₁ degWt pts f Φ +
        cmCycleDegree C₂ degWt * borcherdsGreenCMAvg C₂ degWt pts f Φ) /
        (cmCycleDegree C₁ degWt + cmCycleDegree C₂ degWt) :=
  cmCycleAvg_union_disjoint hdisj degWt pts (borcherdsGreenFn f Φ) hd₁ hd₂

/-- Exact `U(d, 1)`-invariance of CM zero-cycle averages for Borcherds Green functions built from
Bruinier harmonic special-divisor Green functions `divisorHarmonicGreen`. -/
theorem borcherdsGreenCMAvg_harmonic_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ)
    (vec : ℕ → ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (f : ℤ →₀ ℝ) :
    borcherdsGreenCMAvg C degWt (fun x ↦ g *ᵥ pts x) f
        (fun m ↦ divisorHarmonicGreen (S m) (wt m) (fun i ↦ g *ᵥ vec m i)) =
      borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ divisorHarmonicGreen (S m) (wt m) (vec m)) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsGreenCMAvg_eq_constTerm]
  congr 1
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    rw [natExt_natCast, natExt_natCast]
    exact cmCycleAvg_divisorHarmonicGreen_unitary C degWt pts (S m) (wt m) (vec m) hg
  · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn)]

/-- Exact `U(d, 1)`-invariance of CM zero-cycle averages for Borcherds Green functions built from
Kudla special-divisor Green functions `divisorKudlaGreen`. -/
theorem borcherdsGreenCMAvg_kudla_unitary {κ ι : Type*} {d : ℕ} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → Fin (d + 1) → ℂ) (S : ℕ → Finset ι) (wt : ℕ → ι → ℝ)
    (vec : ℕ → ι → Fin (d + 1) → ℂ) {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsUnitarySig d g) (f : ℤ →₀ ℝ) :
    borcherdsGreenCMAvg C degWt (fun x ↦ g *ᵥ pts x) f
        (fun m ↦ divisorKudlaGreen (S m) (wt m) (fun i ↦ g *ᵥ vec m i)) =
      borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m)) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsGreenCMAvg_eq_constTerm]
  congr 1
  ext n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    rw [natExt_natCast, natExt_natCast]
    exact cmCycleAvg_divisorKudlaGreen_unitary C degWt pts (S m) (wt m) (vec m) hg
  · rw [natExt_of_neg _ (not_le.mp hn), natExt_of_neg _ (not_le.mp hn)]

/-- **Pointwise Hecke Equivariance of Borcherds Green Functions**: applying `heckePolarOp χ r p`
to the weakly holomorphic input `f` shifts `heckeSeqOp χ r p` onto the special-divisor Green
function sequence `m ↦ Φ m z`. -/
theorem borcherdsGreenFn_heckePolarOp {α : Type*} (χ : ℕ →* ℝ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) (z : α) :
    borcherdsGreenFn (heckePolarOp χ r p f) Φ z =
      borcherdsConstTerm (polarPart f) (natExt (heckeSeqOp χ r p fun m ↦ Φ m z)) := by
  rw [borcherdsGreenFn, polarPart_heckePolarOp_eq χ r hp, borcherdsConstTerm_heckePolarOp]

/-- **CM-Average Hecke Equivariance of Borcherds Green Functions**:
`borcherdsGreenCMAvg C degWt pts (T_p^{pol} f) Φ = CT⟨polarPart f, T_p (m ↦ Φ_m^{CM})⟩`. -/
theorem borcherdsGreenCMAvg_heckePolarOp {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (χ : ℕ →* ℝ) (r : ℕ) {p : ℕ} (hp : p.Prime) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts (heckePolarOp χ r p f) Φ =
      borcherdsConstTerm (polarPart f)
        (natExt (heckeSeqOp χ r p fun m ↦ cmCycleAvg C degWt pts (Φ m))) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, polarPart_heckePolarOp_eq χ r hp,
    borcherdsConstTerm_heckePolarOp]

/-- **Hecke Eigen-Scaling of Borcherds Green CM Averages**: whenever the CM-averaged Green sequence
`m ↦ cmCycleAvg C degWt pts (Φ m)` is a `T_p`-eigenfunction with eigenvalue `μ` on positive indices,
`borcherdsGreenCMAvg C degWt pts (heckePolarOp χ r p f) Φ = μ * borcherdsGreenCMAvg ... f Φ`. -/
theorem borcherdsGreenCMAvg_hecke_eigen {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (χ : ℕ →* ℝ) (r : ℕ) {p : ℕ} (hp : p.Prime) (f : ℤ →₀ ℝ) (Φ : ℕ → α → ℝ)
    {μ : ℝ}
    (heig : ∀ m : ℕ, m ≠ 0 →
      heckeSeqOp χ r p (fun k ↦ cmCycleAvg C degWt pts (Φ k)) m =
        μ * cmCycleAvg C degWt pts (Φ m)) :
    borcherdsGreenCMAvg C degWt pts (heckePolarOp χ r p f) Φ =
      μ * borcherdsGreenCMAvg C degWt pts f Φ := by
  rw [borcherdsGreenCMAvg_heckePolarOp C degWt pts χ r hp, borcherdsGreenCMAvg_eq_constTerm,
    borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  set m : ℕ := (-n).toNat
  have hm_eq : -n = (m : ℤ) := by omega
  have hm_ne : m ≠ 0 := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast, heig m hm_ne]
  ring

/-- Full arithmetic Borcherds CM height combining the constant term `f(0) c₀`, the finite
intersection pairing `CT⟨polarPart f, finCoeff⟩`, and the archimedean CM average
`borcherdsGreenCMAvg C degWt pts f Φ`. -/
@[expose]
def borcherdsGreenCMHeight {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ) (pts : κ → α)
    (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) (Φ : ℕ → α → ℝ) : ℝ :=
  f 0 * c₀ + borcherdsConstTerm (polarPart f) (natExt finCoeff) +
    borcherdsGreenCMAvg C degWt pts f Φ

/-- On any nonzero-degree CM zero-cycle, `borcherdsGreenCMHeight` coincides identically with
`cmCycleAvg C degWt pts (borcherdsPointValue f c₀ finCoeff Φ)`. -/
theorem borcherdsGreenCMHeight_eq_cmCycleAvg {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (hdeg : cmCycleDegree C degWt ≠ 0) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ)
    (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMHeight C degWt pts f c₀ finCoeff Φ =
      cmCycleAvg C degWt pts (borcherdsPointValue f c₀ finCoeff Φ) := by
  rw [borcherdsGreenCMHeight, borcherdsGreenCMAvg_eq_constTerm,
    borcherdsCMValue_decomp C degWt pts hdeg]

theorem borcherdsGreenCMHeight_add_left {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (f₁ f₂ : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMHeight C degWt pts (f₁ + f₂) c₀ finCoeff Φ =
      borcherdsGreenCMHeight C degWt pts f₁ c₀ finCoeff Φ +
        borcherdsGreenCMHeight C degWt pts f₂ c₀ finCoeff Φ := by
  rw [borcherdsGreenCMHeight, borcherdsGreenCMHeight, borcherdsGreenCMHeight,
    Finsupp.add_apply, polarPart_add_eq, borcherdsConstTerm_add_left,
    borcherdsGreenCMAvg_add_left]
  ring

theorem borcherdsGreenCMHeight_smul_left {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (a : ℝ) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMHeight C degWt pts (a • f) c₀ finCoeff Φ =
      a * borcherdsGreenCMHeight C degWt pts f c₀ finCoeff Φ := by
  rw [borcherdsGreenCMHeight, borcherdsGreenCMHeight, Finsupp.smul_apply, smul_eq_mul,
    polarPart_smul_eq, borcherdsConstTerm_smul_left, borcherdsGreenCMAvg_smul_left]
  ring

end BorcherdsGreenCM

/-! ### Section 2: Rankin–Selberg & Siegel Local-Density `L`-Series Derivatives at `s = 0` -/

section RankinSelbergDeriv

/-- Finite Rankin–Selberg Dirichlet pairing `L(f, a; s) = ∑_{m > 0} f(-m) a(m) m^{-s}` attached
to a weakly holomorphic principal-part input `f : ℤ →₀ ℝ` and arithmetic sequence `a : ℕ → ℝ`. -/
@[expose]
def rankinSelbergL (f : ℤ →₀ ℝ) (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ n ∈ (polarPart f).support, (polarPart f) n * a (-n).toNat * (((-n).toNat : ℝ) ^ (-s))

theorem rankinSelbergL_eq_sum (f : ℤ →₀ ℝ) (a : ℕ → ℝ) (s : ℝ) :
    rankinSelbergL f a s =
      ∑ n ∈ (polarPart f).support, (polarPart f) n * a (-n).toNat * (((-n).toNat : ℝ) ^ (-s)) :=
  rfl

@[simp]
theorem rankinSelbergL_zero_left (a : ℕ → ℝ) (s : ℝ) :
    rankinSelbergL (0 : ℤ →₀ ℝ) a s = 0 := by
  rw [rankinSelbergL, polarPart_zero_eq, Finsupp.support_zero, Finset.sum_empty]

theorem rankinSelbergL_single_neg {m : ℕ} (hm : 0 < m) (c : ℝ) (a : ℕ → ℝ) (s : ℝ) :
    rankinSelbergL (Finsupp.single (-(m : ℤ)) c) a s = c * a m * (m : ℝ) ^ (-s) := by
  rw [rankinSelbergL, polarPart_single_neg_eq hm, Finset.sum_eq_single (-(m : ℤ))]
  · simp only [Finsupp.single_eq_same, neg_neg, Int.toNat_natCast]
  · intro k _ hk
    simp [Finsupp.single_eq_of_ne hk]
  · intro hnot
    have hc0 : c = 0 := by simpa using Finsupp.notMem_support_iff.mp hnot
    simp [hc0]

/-- Central value of `rankinSelbergL f a` at `s = 0` matches the Borcherds constant-term pairing
`borcherdsConstTerm (polarPart f) (natExt a)`. -/
theorem rankinSelbergL_zero_eq_constTerm (f : ℤ →₀ ℝ) (a : ℕ → ℝ) :
    rankinSelbergL f a 0 = borcherdsConstTerm (polarPart f) (natExt a) := by
  rw [rankinSelbergL, borcherdsConstTerm_polarPart_natExt_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [neg_zero, Real.rpow_zero, mul_one]

/-- **Exact Central Derivative of `rankinSelbergL` at `s = 0`**:
`d/ds|_{s = 0} (∑_{m > 0} f(-m) a(m) m^{-s}) = -∑_{m > 0} f(-m) a(m) log m`. -/
theorem hasDerivAt_rankinSelbergL_zero (f : ℤ →₀ ℝ) (a : ℕ → ℝ) :
    HasDerivAt (rankinSelbergL f a)
      (-(∑ n ∈ (polarPart f).support,
        (polarPart f) n * a (-n).toNat * Real.log ((-n).toNat : ℝ))) 0 := by
  have hterm :
      ∀ n ∈ (polarPart f).support,
        HasDerivAt (fun s : ℝ ↦ (polarPart f) n * a (-n).toNat * (((-n).toNat : ℝ) ^ (-s)))
          (-((polarPart f) n * a (-n).toNat * Real.log ((-n).toNat : ℝ))) 0 := by
    intro n hn
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have hm_pos : (0 : ℝ) < ((-n).toNat : ℝ) := by
      have : 0 < (-n).toNat := by omega
      exact_mod_cast this
    have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
    have hrpow :
        HasDerivAt (fun s : ℝ ↦ (((-n).toNat : ℝ) ^ (-s)))
          (-Real.log ((-n).toNat : ℝ)) (0 : ℝ) := by
      convert HasDerivAt.const_rpow hm_pos hneg using 1
      simp only [neg_zero, Real.rpow_zero]
      ring
    convert hrpow.const_mul ((polarPart f) n * a (-n).toNat) using 1
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have hfn : rankinSelbergL f a =
      fun s : ℝ ↦ ∑ n ∈ (polarPart f).support,
        (polarPart f) n * a (-n).toNat * (((-n).toNat : ℝ) ^ (-s)) := rfl
  rw [hfn]
  convert hsum using 1
  rw [← Finset.sum_neg_distrib]

/-- Negative central `s = 0` derivative of `rankinSelbergL f a` equals the Borcherds constant-term
pairing against the log-weighted sequence `m ↦ a m * log m`. -/
theorem neg_deriv_rankinSelbergL_zero (f : ℤ →₀ ℝ) (a : ℕ → ℝ) :
    -deriv (rankinSelbergL f a) 0 =
      borcherdsConstTerm (polarPart f) (natExt fun m ↦ a m * Real.log (m : ℝ)) := by
  rw [(hasDerivAt_rankinSelbergL_zero f a).deriv, neg_neg,
    borcherdsConstTerm_polarPart_natExt_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Single prime-power mode specialization of `-deriv (rankinSelbergL · a) 0`:
for `p` prime and `k : ℕ`, `-L'(single (-(p^k)) c, a; 0) = c * a(p^k) * k * log p`. -/
theorem neg_deriv_rankinSelbergL_single_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) (c : ℝ)
    (a : ℕ → ℝ) :
    -deriv (rankinSelbergL (Finsupp.single (-((p ^ k : ℕ) : ℤ)) c) a) 0 =
      c * a (p ^ k) * (k : ℝ) * Real.log (p : ℝ) := by
  rw [neg_deriv_rankinSelbergL_zero, polarPart_single_neg_eq (pow_pos hp.pos k),
    borcherdsConstTerm_single, neg_neg, natExt_natCast, Nat.cast_pow, Real.log_pow]
  ring

/-- **Hecke Eigen-Scaling of `rankinSelbergL` at `s = 0` against Siegel–Eisenstein Coefficients**:
for every prime `p` and weakly holomorphic `f : ℤ →₀ ℝ`,
`L(T_p^{pol} f, a_E; 0) = (χ(p) + p^r) * L(f, a_E; 0)`. -/
theorem rankinSelbergL_zero_heckePolarOp_siegel (χ : ℕ →* ℤ) (r : ℕ) {p : ℕ} (hp : p.Prime)
    (f : ℤ →₀ ℝ) :
    rankinSelbergL (heckePolarOp (Int.castRingHom ℝ |>.toMonoidHom.comp χ) r p f)
        (fun m ↦ (siegelEisensteinCoeff χ r m : ℝ)) 0 =
      ((χ p : ℝ) + (p : ℝ) ^ r) *
        rankinSelbergL f (fun m ↦ (siegelEisensteinCoeff χ r m : ℝ)) 0 := by
  rw [rankinSelbergL_zero_eq_constTerm, rankinSelbergL_zero_eq_constTerm,
    polarPart_heckePolarOp_eq _ r hp, borcherdsConstTerm_heckePolarOp_siegel χ r hp]

/-- General Eisenstein-paired `L`-series `ℒ(f, E; s) = ∑_{m > 0} f(-m) E_m(s)` pairing a weakly
holomorphic principal-part input `f : ℤ →₀ ℝ` against an `s`-dependent coefficient family
`E : ℕ → ℝ → ℝ`. -/
@[expose]
def eisensteinPairedL (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∑ n ∈ (polarPart f).support, (polarPart f) n * E (-n).toNat s

theorem eisensteinPairedL_eq_sum (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) (s : ℝ) :
    eisensteinPairedL f E s =
      ∑ n ∈ (polarPart f).support, (polarPart f) n * E (-n).toNat s :=
  rfl

@[simp]
theorem eisensteinPairedL_zero_left (E : ℕ → ℝ → ℝ) (s : ℝ) :
    eisensteinPairedL (0 : ℤ →₀ ℝ) E s = 0 := by
  rw [eisensteinPairedL, polarPart_zero_eq, Finsupp.support_zero, Finset.sum_empty]

theorem eisensteinPairedL_single_neg {m : ℕ} (hm : 0 < m) (c : ℝ) (E : ℕ → ℝ → ℝ) (s : ℝ) :
    eisensteinPairedL (Finsupp.single (-(m : ℤ)) c) E s = c * E m s := by
  rw [eisensteinPairedL, polarPart_single_neg_eq hm, Finset.sum_eq_single (-(m : ℤ))]
  · simp only [Finsupp.single_eq_same, neg_neg, Int.toNat_natCast]
  · intro k _ hk
    simp [Finsupp.single_eq_of_ne hk]
  · intro hnot
    have hc0 : c = 0 := by simpa using Finsupp.notMem_support_iff.mp hnot
    simp [hc0]

theorem eisensteinPairedL_zero_eq_constTerm (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) :
    eisensteinPairedL f E 0 = borcherdsConstTerm (polarPart f) (natExt fun m ↦ E m 0) :=
  (borcherdsConstTerm_polarPart_natExt_eq_sum f (fun m ↦ E m 0)).symm

/-- Exact `s = 0` derivative of `eisensteinPairedL f E` in terms of termwise local derivatives
`dE : ℕ → ℝ`. -/
theorem hasDerivAt_eisensteinPairedL_zero (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) (dE : ℕ → ℝ)
    (hE : ∀ n ∈ (polarPart f).support, HasDerivAt (E (-n).toNat) (dE (-n).toNat) 0) :
    HasDerivAt (eisensteinPairedL f E) (borcherdsConstTerm (polarPart f) (natExt dE)) 0 := by
  have hterm :
      ∀ n ∈ (polarPart f).support,
        HasDerivAt (fun s : ℝ ↦ (polarPart f) n * E (-n).toNat s)
          ((polarPart f) n * dE (-n).toNat) 0 :=
    fun n hn ↦ (hE n hn).const_mul ((polarPart f) n)
  have hsum := HasDerivAt.fun_sum hterm
  have hfn : eisensteinPairedL f E =
      fun s : ℝ ↦ ∑ n ∈ (polarPart f).support, (polarPart f) n * E (-n).toNat s := rfl
  rw [hfn, borcherdsConstTerm_polarPart_natExt_eq_sum]
  exact hsum

theorem deriv_eisensteinPairedL_zero (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) (dE : ℕ → ℝ)
    (hE : ∀ n ∈ (polarPart f).support, HasDerivAt (E (-n).toNat) (dE (-n).toNat) 0) :
    deriv (eisensteinPairedL f E) 0 = borcherdsConstTerm (polarPart f) (natExt dE) :=
  (hasDerivAt_eisensteinPairedL_zero f E dE hE).deriv

theorem neg_deriv_eisensteinPairedL_zero (f : ℤ →₀ ℝ) (E : ℕ → ℝ → ℝ) (dE : ℕ → ℝ)
    (hE : ∀ n ∈ (polarPart f).support, HasDerivAt (E (-n).toNat) (-dE (-n).toNat) 0) :
    -deriv (eisensteinPairedL f E) 0 = borcherdsConstTerm (polarPart f) (natExt dE) := by
  rw [deriv_eisensteinPairedL_zero f E (fun m ↦ -dE m) hE, borcherdsConstTerm_eq_sum,
    borcherdsConstTerm_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  have hm_eq : -n = ((-n).toNat : ℤ) := by omega
  rw [hm_eq, natExt_natCast, natExt_natCast]
  ring

/-- Normalized inert-prime Siegel local-density Euler product for `m : ℕ`:
`∏_{p ∣ m} (1 + W_p(v_p(m), s) - W_p(v_p(m), 0))`, equal to `1` at `s = 0` and with exact
negative `s = 0` derivative `krInertFiniteDegree m`. -/
@[expose]
def inertSiegelEulerProd (m : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ m.primeFactors,
    (1 + localSiegelDensityFn p (m.factorization p) s -
      localSiegelDensityFn p (m.factorization p) 0)

@[simp]
theorem inertSiegelEulerProd_zero_arg (m : ℕ) : inertSiegelEulerProd m 0 = 1 := by
  simp [inertSiegelEulerProd]

@[simp]
theorem inertSiegelEulerProd_one (s : ℝ) : inertSiegelEulerProd 1 s = 1 := by
  simp [inertSiegelEulerProd]

/-- **Coprime Multiplicativity of the Inert Siegel Euler Product**:
for coprime positive integers `m, n`, `inertSiegelEulerProd (m * n) s =
inertSiegelEulerProd m s * inertSiegelEulerProd n s`. -/
theorem inertSiegelEulerProd_mul_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Nat.Coprime m n) (s : ℝ) :
    inertSiegelEulerProd (m * n) s =
      inertSiegelEulerProd m s * inertSiegelEulerProd n s := by
  rw [inertSiegelEulerProd, inertSiegelEulerProd, inertSiegelEulerProd,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_ndvd_n : ¬ p ∣ n := fun hpn ↦
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpn, hn⟩)
    have hfn : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_n
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_ndvd_m : ¬ p ∣ m := fun hpm ↦
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpm, hm⟩)
    have hfm : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

/-- **Exact Central Derivative of `inertSiegelEulerProd m` at `s = 0`** equals
`-krInertFiniteDegree m`. -/
theorem hasDerivAt_inertSiegelEulerProd_zero (m : ℕ) :
    HasDerivAt (inertSiegelEulerProd m) (-krInertFiniteDegree m) 0 := by
  have hprod_one : ∀ (S : Finset ℕ) (F : ℕ → ℝ → ℝ) (dF : ℕ → ℝ),
      (∀ p ∈ S, F p 0 = 1) → (∀ p ∈ S, HasDerivAt (F p) (dF p) 0) →
      HasDerivAt (fun s : ℝ ↦ ∏ p ∈ S, F p s) (∑ p ∈ S, dF p) 0 := by
    intro S F dF h1 hD
    induction S using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    | @insert a t hat ih =>
      have hfa1 : F a 0 = 1 := h1 a (Finset.mem_insert_self a t)
      have hft1 : ∏ p ∈ t, F p 0 = 1 :=
        Finset.prod_eq_one fun p hp ↦ h1 p (Finset.mem_insert_of_mem hp)
      have hda := hD a (Finset.mem_insert_self a t)
      have hdt := ih (fun p hp ↦ h1 p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hD p (Finset.mem_insert_of_mem hp))
      have hmul := hda.fun_mul hdt
      rw [hfa1, hft1, mul_one, one_mul] at hmul
      simpa only [Finset.prod_insert hat, Finset.sum_insert hat] using hmul
  have hlocal :
      ∀ p ∈ m.primeFactors,
        HasDerivAt
          (fun s : ℝ ↦ 1 + localSiegelDensityFn p (m.factorization p) s -
            localSiegelDensityFn p (m.factorization p) 0)
          (-(Real.log (p : ℝ) * (krInertMult p (m.factorization p) : ℝ))) 0 := by
    intro p hp
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have h1 := hasDerivAt_localSiegelDensityFn_zero hp_pos (m.factorization p)
    exact (h1.const_add (1 : ℝ)).sub_const (localSiegelDensityFn p (m.factorization p) 0)
  have hprod := hprod_one m.primeFactors
    (fun p s ↦ 1 + localSiegelDensityFn p (m.factorization p) s -
      localSiegelDensityFn p (m.factorization p) 0)
    (fun p ↦ -(Real.log (p : ℝ) * (krInertMult p (m.factorization p) : ℝ)))
    (fun _ _ ↦ by ring) hlocal
  have hfn : inertSiegelEulerProd m =
      fun s : ℝ ↦ ∏ p ∈ m.primeFactors,
        (1 + localSiegelDensityFn p (m.factorization p) s -
          localSiegelDensityFn p (m.factorization p) 0) := rfl
  rw [hfn]
  convert hprod using 1
  have hkr_eq : krInertFiniteDegree m =
      ∑ p ∈ m.primeFactors, Real.log (p : ℝ) * (krInertMult p (m.factorization p) : ℝ) := rfl
  rw [hkr_eq, ← Finset.sum_neg_distrib]

/-- Global inert-prime Siegel product `L`-series attached to a weakly holomorphic input
`f : ℤ →₀ ℝ`, pairing `polarPart f` against `inertSiegelEulerProd`. -/
@[expose]
def siegelProductL (f : ℤ →₀ ℝ) (s : ℝ) : ℝ :=
  eisensteinPairedL f inertSiegelEulerProd s

theorem siegelProductL_zero (f : ℤ →₀ ℝ) :
    siegelProductL f 0 = borcherdsConstTerm (polarPart f) (natExt fun _ ↦ (1 : ℝ)) := by
  rw [siegelProductL, eisensteinPairedL_zero_eq_constTerm]
  simp only [inertSiegelEulerProd_zero_arg]

/-- **Exact Central Derivative of `siegelProductL f` at `s = 0`** equals
`-borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree)`. -/
theorem hasDerivAt_siegelProductL_zero (f : ℤ →₀ ℝ) :
    HasDerivAt (siegelProductL f)
      (-borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree)) 0 := by
  have h := hasDerivAt_eisensteinPairedL_zero f inertSiegelEulerProd
    (fun m ↦ -krInertFiniteDegree m)
    (fun n _ ↦ hasDerivAt_inertSiegelEulerProd_zero (-n).toNat)
  have hneg : borcherdsConstTerm (polarPart f) (natExt fun m ↦ -krInertFiniteDegree m) =
      -borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree) := by
    rw [borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
    have hm_eq : -n = ((-n).toNat : ℤ) := by omega
    rw [hm_eq, natExt_natCast, natExt_natCast]
    ring
  rw [hneg] at h
  exact h

/-- **Exact Kudla–Rapoport / Siegel Derivative Identity**:
`-deriv (siegelProductL f) 0 = borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree)`. -/
theorem neg_deriv_siegelProductL_zero_eq_krInertPairing (f : ℤ →₀ ℝ) :
    -deriv (siegelProductL f) 0 =
      borcherdsConstTerm (polarPart f) (natExt krInertFiniteDegree) := by
  rw [(hasDerivAt_siegelProductL_zero f).deriv, neg_neg]

/-- Strict positivity of `-deriv (siegelProductL f) 0` for any non-negative polar input `f` with a
strictly positive coefficient at some `-m₀` (`m₀ > 1`). -/
theorem neg_deriv_siegelProductL_pos {f : ℤ →₀ ℝ} (hnn : ∀ n : ℤ, n < 0 → 0 ≤ f n)
    {m₀ : ℕ} (hm₀ : 1 < m₀) (hpos : 0 < f (-(m₀ : ℤ))) :
    0 < -deriv (siegelProductL f) 0 := by
  rw [neg_deriv_siegelProductL_zero_eq_krInertPairing]
  exact borcherdsConstTerm_krInertFiniteDegree_pos hnn hm₀ hpos

end RankinSelbergDeriv

/-! ### Section 3: Bruinier–Yang / BHKRY CM-Value Identities & Uniform Decay Bounds -/

section BruinierYangHeights

/-- **General Bruinier–Yang CM-Height Identity**: whenever the finite intersection sequence
`finCoeff` matches the negative central `s = 0` derivative of an Eisenstein family `E` on the polar
support of `f`, `borcherdsGreenCMHeight` equals `f(0) c₀ - deriv (eisensteinPairedL f E) 0 + Φ_CM`.
-/
theorem borcherdsGreenCMHeight_eq_neg_deriv_eisenstein_add_green {κ α : Type*} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → α) (f : ℤ →₀ ℝ) (c₀ : ℝ) (finCoeff : ℕ → ℝ) (E : ℕ → ℝ → ℝ)
    (Φ : ℕ → α → ℝ)
    (hE : ∀ n ∈ (polarPart f).support, HasDerivAt (E (-n).toNat) (-finCoeff (-n).toNat) 0) :
    borcherdsGreenCMHeight C degWt pts f c₀ finCoeff Φ =
      f 0 * c₀ - deriv (eisensteinPairedL f E) 0 + borcherdsGreenCMAvg C degWt pts f Φ := by
  rw [borcherdsGreenCMHeight, ← neg_deriv_eisensteinPairedL_zero f E finCoeff hE]
  ring

/-- **Bruinier–Yang CM-Value Decomposition for `borcherdsPointValue`**: on any nonzero-degree CM
zero-cycle, `cmCycleAvg` of `borcherdsPointValue` equals `f(0) c₀ - L'(f, E; 0) + Φ_CM(f)`. -/
theorem borcherdsCMValue_eq_neg_deriv_eisenstein_add_green {κ α : Type*} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → α) (hdeg : cmCycleDegree C degWt ≠ 0) (f : ℤ →₀ ℝ) (c₀ : ℝ)
    (finCoeff : ℕ → ℝ) (E : ℕ → ℝ → ℝ) (Φ : ℕ → α → ℝ)
    (hE : ∀ n ∈ (polarPart f).support, HasDerivAt (E (-n).toNat) (-finCoeff (-n).toNat) 0) :
    cmCycleAvg C degWt pts (borcherdsPointValue f c₀ finCoeff Φ) =
      f 0 * c₀ - deriv (eisensteinPairedL f E) 0 + borcherdsGreenCMAvg C degWt pts f Φ := by
  rw [← borcherdsGreenCMHeight_eq_cmCycleAvg C degWt pts hdeg,
    borcherdsGreenCMHeight_eq_neg_deriv_eisenstein_add_green C degWt pts f c₀ finCoeff E Φ hE]

/-- **Unconditional Inert-Prime BHKRY / Bruinier–Yang CM-Value Formula**: for every nonzero-degree
CM zero-cycle, weakly holomorphic input `f`, constant `c₀`, and Green family `Φ`,
`cmCycleAvg C degWt pts (borcherdsPointValue f c₀ krInertFiniteDegree Φ) =
f(0) c₀ - deriv (siegelProductL f) 0 + borcherdsGreenCMAvg C degWt pts f Φ`. -/
theorem borcherdsCMValue_inert_eq_siegelDeriv_add_green {κ α : Type*} (C : Finset κ)
    (degWt : κ → ℝ) (pts : κ → α) (hdeg : cmCycleDegree C degWt ≠ 0) (f : ℤ →₀ ℝ) (c₀ : ℝ)
    (Φ : ℕ → α → ℝ) :
    cmCycleAvg C degWt pts (borcherdsPointValue f c₀ krInertFiniteDegree Φ) =
      f 0 * c₀ - deriv (siegelProductL f) 0 + borcherdsGreenCMAvg C degWt pts f Φ :=
  borcherdsCMValue_eq_neg_deriv_eisenstein_add_green C degWt pts hdeg f c₀ krInertFiniteDegree
    inertSiegelEulerProd Φ (fun n _ ↦ hasDerivAt_inertSiegelEulerProd_zero (-n).toNat)

/-- Strict archimedean lower separation: for a non-negative polar input `f` with `f(-m₀) > 0`
(`m₀ > 1`), the inert-prime CM height minus `f(0) c₀` strictly exceeds the archimedean Green
average `borcherdsGreenCMAvg`. -/
theorem borcherdsCMValue_inert_sub_const_gt_green {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (hdeg : cmCycleDegree C degWt ≠ 0) {f : ℤ →₀ ℝ}
    (hnn : ∀ n : ℤ, n < 0 → 0 ≤ f n) {m₀ : ℕ} (hm₀ : 1 < m₀) (hpos : 0 < f (-(m₀ : ℤ)))
    (c₀ : ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMAvg C degWt pts f Φ <
      cmCycleAvg C degWt pts (borcherdsPointValue f c₀ krInertFiniteDegree Φ) - f 0 * c₀ := by
  rw [borcherdsCMValue_inert_eq_siegelDeriv_add_green C degWt pts hdeg]
  have hderiv_pos := neg_deriv_siegelProductL_pos hnn hm₀ hpos
  linarith

/-- **Logarithmic Rankin–Selberg Height Decomposition**: when `finCoeff m = a m * log m`,
`borcherdsGreenCMHeight` equals `f(0) c₀ - deriv (rankinSelbergL f a) 0 + Φ_CM(f)`. -/
theorem borcherdsGreenCMHeight_rankinSelberg_log {κ α : Type*} (C : Finset κ) (degWt : κ → ℝ)
    (pts : κ → α) (f : ℤ →₀ ℝ) (c₀ : ℝ) (a : ℕ → ℝ) (Φ : ℕ → α → ℝ) :
    borcherdsGreenCMHeight C degWt pts f c₀ (fun m ↦ a m * Real.log (m : ℝ)) Φ =
      f 0 * c₀ - deriv (rankinSelbergL f a) 0 + borcherdsGreenCMAvg C degWt pts f Φ := by
  rw [borcherdsGreenCMHeight, ← neg_deriv_rankinSelbergL_zero f a]
  ring

/-- **Exponential Remainder Bound for `borcherdsKRArithLift` and `-deriv (siegelProductL f) 0`**:
for every `y > 0`, the arithmetic Kudla–Rapoport lift approximates
`f(0) c₀ - deriv (siegelProductL f) 0` with explicit `O(e^{-4π m y} / (4π m y))` error. -/
theorem abs_borcherdsKRArithLift_sub_siegelDeriv_le (f : ℤ →₀ ℝ) (archGreenCoeff : ℕ → ℝ)
    (c₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    |borcherdsKRArithLift f (fun p k ↦ (krInertMult p k : ℝ)) archGreenCoeff c₀ y -
        (f 0 * c₀ - deriv (siegelProductL f) 0)| ≤
      ∑ n ∈ (polarPart f).support,
        |polarPart f n| * |archGreenCoeff (-n).toNat| *
          Real.exp (-(4 * Real.pi * ((-n).toNat : ℝ) * y)) /
            (4 * Real.pi * ((-n).toNat : ℝ) * y) := by
  have hlim : f 0 * c₀ - deriv (siegelProductL f) 0 =
      f 0 * c₀ + borcherdsConstTerm (polarPart f)
        (natExt (krFiniteDegree fun p k ↦ (krInertMult p k : ℝ))) := by
    have hkr : krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) = krInertFiniteDegree := rfl
    rw [hkr, ← neg_deriv_siegelProductL_zero_eq_krInertPairing]
    ring
  rw [hlim]
  exact abs_borcherdsKRArithLift_sub_finite_le f (fun p k ↦ (krInertMult p k : ℝ))
    archGreenCoeff c₀ hy

/-- **Large-`y` Convergence of `borcherdsKRArithLift` to `f(0) c₀ - deriv (siegelProductL f) 0`**.
-/
theorem tendsto_borcherdsKRArithLift_siegelDeriv (f : ℤ →₀ ℝ) (archGreenCoeff : ℕ → ℝ) (c₀ : ℝ) :
    Tendsto
      (fun y : ℝ ↦ borcherdsKRArithLift f (fun p k ↦ (krInertMult p k : ℝ)) archGreenCoeff c₀ y)
      atTop (𝓝 (f 0 * c₀ - deriv (siegelProductL f) 0)) := by
  have hlim : f 0 * c₀ - deriv (siegelProductL f) 0 =
      f 0 * c₀ + borcherdsConstTerm (polarPart f)
        (natExt (krFiniteDegree fun p k ↦ (krInertMult p k : ℝ))) := by
    have hkr : krFiniteDegree (fun p k ↦ (krInertMult p k : ℝ)) = krInertFiniteDegree := rfl
    rw [hkr, ← neg_deriv_siegelProductL_zero_eq_krInertPairing]
    ring
  rw [hlim]
  exact tendsto_borcherdsKRArithLift f (fun p k ↦ (krInertMult p k : ℝ)) archGreenCoeff c₀

/-- **Uniform `O(R₀^{-d})` CM-Average Decay Bound for Bruinier Harmonic Borcherds Green
Functions**: if `f` has non-negative polar coefficients and every CM point stays at transverse
distance `R(v_{m, i}, pts x) ≥ R₀ > 0` from all divisor components, then
`borcherdsGreenCMAvg ≤ CT⟨polarPart f, m ↦ ∑_{i ∈ S m} wt m i⟩ / (d * R₀^d)`. -/
theorem borcherdsGreenCMAvg_harmonic_le_inv_pow {κ ι : Type*} {d : ℕ} (hd : 1 ≤ d)
    (C : Finset κ) {degWt : κ → ℝ} (pts : κ → Fin (d + 1) → ℂ) (S : ℕ → Finset ι)
    {wt : ℕ → ι → ℝ} (vec : ℕ → ι → Fin (d + 1) → ℂ) {f : ℤ →₀ ℝ} {R₀ : ℝ}
    (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hf : ∀ n : ℤ, n < 0 → 0 ≤ f n) (hwt : ∀ m : ℕ, ∀ i ∈ S m, 0 ≤ wt m i) (hR₀ : 0 < R₀)
    (hge : ∀ n ∈ (polarPart f).support, ∀ x ∈ C, ∀ i ∈ S (-n).toNat,
      R₀ ≤ specialCycleParam (vec (-n).toNat i) (pts x)) :
    borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ divisorHarmonicGreen (S m) (wt m) (vec m)) ≤
      borcherdsConstTerm (polarPart f) (natExt fun m ↦ ∑ i ∈ S m, wt m i) /
        ((d : ℝ) * R₀ ^ d) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum,
    Finset.sum_div]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  set m : ℕ := (-n).toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : -n = (m : ℤ) := by omega
  have hfn_nn : 0 ≤ (polarPart f) n := by
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq, polarPart_apply_of_neg f hm_pos]
    exact hf (-(m : ℤ)) (by omega)
  rw [hm_eq, natExt_natCast, natExt_natCast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (cmCycleAvg_divisorHarmonicGreen_le hd C pts (S m) (vec m) hdeg hw (hwt m) hR₀ (hge n hn))
    hfn_nn

/-- **Uniform Exponential `O(e^{-T₀} / T₀)` CM-Average Decay Bound for Kudla Borcherds Green
Functions**: if `f` has non-negative polar coefficients and every CM point satisfies
`2π q(v_{m, i}) R(v_{m, i}, pts x) ≥ T₀ > 0`, then
`borcherdsGreenCMAvg ≤ CT⟨polarPart f, m ↦ ∑_{i ∈ S m} wt m i⟩ * (exp (-T₀) / T₀)`. -/
theorem borcherdsGreenCMAvg_kudla_le_exp {κ ι : Type*} {d : ℕ} (C : Finset κ) {degWt : κ → ℝ}
    (pts : κ → Fin (d + 1) → ℂ) (S : ℕ → Finset ι) {wt : ℕ → ι → ℝ}
    (vec : ℕ → ι → Fin (d + 1) → ℂ) {f : ℤ →₀ ℝ} {T₀ : ℝ}
    (hdeg : 0 < cmCycleDegree C degWt) (hw : ∀ x ∈ C, 0 ≤ degWt x)
    (hf : ∀ n : ℤ, n < 0 → 0 ≤ f n) (hwt : ∀ m : ℕ, ∀ i ∈ S m, 0 ≤ wt m i) (hT₀ : 0 < T₀)
    (hge : ∀ n ∈ (polarPart f).support, ∀ x ∈ C, ∀ i ∈ S (-n).toNat,
      T₀ ≤ 2 * Real.pi * hermNormSq (vec (-n).toNat i) *
        specialCycleParam (vec (-n).toNat i) (pts x)) :
    borcherdsGreenCMAvg C degWt pts f
        (fun m ↦ divisorKudlaGreen (S m) (wt m) (vec m)) ≤
      borcherdsConstTerm (polarPart f) (natExt fun m ↦ ∑ i ∈ S m, wt m i) *
        (Real.exp (-T₀) / T₀) := by
  rw [borcherdsGreenCMAvg_eq_constTerm, borcherdsConstTerm_eq_sum, borcherdsConstTerm_eq_sum,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_neg : n < 0 := neg_of_mem_polarPart_support hn
  set m : ℕ := (-n).toNat
  have hm_pos : 0 < m := by omega
  have hm_eq : -n = (m : ℤ) := by omega
  have hfn_nn : 0 ≤ (polarPart f) n := by
    have hn_eq : n = -(m : ℤ) := by omega
    rw [hn_eq, polarPart_apply_of_neg f hm_pos]
    exact hf (-(m : ℤ)) (by omega)
  rw [hm_eq, natExt_natCast, natExt_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (cmCycleAvg_divisorKudlaGreen_le C pts (S m) (vec m) hdeg hw (hwt m) hT₀ (hge n hn))
    hfn_nn

end BruinierYangHeights

/-! ### Section 4: Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness confirming the concrete Bruinier–Yang / BHKRY CM-value
decomposition on the Picard 2-ball `B_2` at `f = q^{-6} + 2`, exact negative central Siegel
derivative `4 log 2 + 5 log 3 > 0`, strict positivity of the archimedean Borcherds Green CM
average, and exact Hecke eigen-scaling by `26` under `T_5` for `chiFour` (`r = 2`). -/
private theorem borcherdsGreenHeight_witness :
    let f : ℤ →₀ ℝ := Finsupp.single (-6 : ℤ) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ);
    let z₀ : Fin 2 → ℂ := fun _ ↦ (1 / 2 : ℂ);
    let C : Finset Unit := {()};
    let degWt : Unit → ℝ := fun _ ↦ 1;
    let pts : Unit → Fin 3 → ℂ := fun _ ↦ ballLift z₀;
    let Φ : ℕ → (Fin 3 → ℂ) → ℝ := fun _ ↦ specialHarmonicGreen (stdPosVec (d := 2) 0);
    -deriv (siegelProductL f) 0 = 4 * Real.log 2 + 5 * Real.log 3 ∧
      0 < -deriv (siegelProductL f) 0 ∧
      0 < borcherdsGreenCMAvg C degWt pts f Φ ∧
      cmCycleAvg C degWt pts (borcherdsPointValue f 3 krInertFiniteDegree Φ) =
        6 + (4 * Real.log 2 + 5 * Real.log 3) + borcherdsGreenCMAvg C degWt pts f Φ ∧
      rankinSelbergL (heckePolarOp (Int.castRingHom ℝ |>.toMonoidHom.comp chiFour) 2 5 f)
        (fun m ↦ (siegelEisensteinCoeff chiFour 2 m : ℝ)) 0 =
        26 * rankinSelbergL f (fun m ↦ (siegelEisensteinCoeff chiFour 2 m : ℝ)) 0 := by
  intro f z₀ C degWt pts Φ
  have hpol_f : polarPart f = Finsupp.single (-6 : ℤ) (1 : ℝ) := by
    have hpol0 : polarPart (Finsupp.single (0 : ℤ) (2 : ℝ)) = 0 := by
      ext n
      by_cases hn : n < 0
      · obtain ⟨k, hk0, rfl⟩ : ∃ k : ℕ, 0 < k ∧ n = -(k : ℤ) := ⟨(-n).toNat, by omega, by omega⟩
        rw [polarPart_apply_of_neg _ hk0]
        exact Finsupp.single_eq_of_ne (by omega)
      · rw [polarPart_apply_of_nonneg _ (not_lt.mp hn)]
        rfl
    change polarPart (Finsupp.single (-((6 : ℕ) : ℤ)) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ)) = _
    rw [polarPart_add_eq, polarPart_single_neg_eq (m := 6) (by omega), hpol0, add_zero]
    rfl
  have hf0 : f 0 = 2 := by
    change (Finsupp.single (-6 : ℤ) (1 : ℝ) + Finsupp.single (0 : ℤ) (2 : ℝ)) 0 = 2
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same, zero_add]
  have hderiv : -deriv (siegelProductL f) 0 = 4 * Real.log 2 + 5 * Real.log 3 := by
    rw [neg_deriv_siegelProductL_zero_eq_krInertPairing, hpol_f, borcherdsConstTerm_single]
    change 1 * natExt krInertFiniteDegree ((6 : ℕ) : ℤ) = 4 * Real.log 2 + 5 * Real.log 3
    rw [natExt_natCast, one_mul, krInertFiniteDegree_six]
  have hderiv_pos : 0 < -deriv (siegelProductL f) 0 := by
    rw [hderiv]
    have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hdeg : cmCycleDegree C degWt = 1 := by
    rw [cmCycleDegree_eq_sum]
    simp [C, degWt]
  have hdeg_ne : cmCycleDegree C degWt ≠ 0 := by rw [hdeg]; norm_num
  have hgreen_pos : 0 < borcherdsGreenCMAvg C degWt pts f Φ := by
    rw [borcherdsGreenCMAvg_eq_constTerm, hpol_f, borcherdsConstTerm_single]
    change 0 < 1 * natExt (fun m ↦ cmCycleAvg C degWt pts (Φ m)) ((6 : ℕ) : ℤ)
    rw [natExt_natCast, one_mul, cmCycleAvg_eq_div, hdeg, div_one]
    simp only [C, degWt, pts, Φ, Finset.sum_singleton, one_mul]
    rw [specialHarmonicGreen_eq, specialCycleParam_stdPosVec_ballLift]
    have hz_sum : ∑ j : Fin 2, ‖z₀ j‖ ^ 2 = (1 / 2 : ℝ) := by
      simp only [Fin.sum_univ_two, z₀, one_div, norm_inv, Complex.norm_ofNat]
      norm_num
    have hz0 : ‖z₀ 0‖ ^ 2 = (1 / 4 : ℝ) := by
      simp only [z₀, one_div, norm_inv, Complex.norm_ofNat]
      norm_num
    rw [hz_sum, hz0]
    exact bruinierHarmonicGreen_pos (d := 2) (by omega) (by norm_num)
  have hcm :
      cmCycleAvg C degWt pts (borcherdsPointValue f 3 krInertFiniteDegree Φ) =
        6 + (4 * Real.log 2 + 5 * Real.log 3) + borcherdsGreenCMAvg C degWt pts f Φ := by
    rw [borcherdsCMValue_inert_eq_siegelDeriv_add_green C degWt pts hdeg_ne, hf0]
    linarith
  have hhecke :
      rankinSelbergL (heckePolarOp (Int.castRingHom ℝ |>.toMonoidHom.comp chiFour) 2 5 f)
        (fun m ↦ (siegelEisensteinCoeff chiFour 2 m : ℝ)) 0 =
        26 * rankinSelbergL f (fun m ↦ (siegelEisensteinCoeff chiFour 2 m : ℝ)) 0 := by
    have h := rankinSelbergL_zero_heckePolarOp_siegel chiFour 2 (by decide : Nat.Prime 5) f
    have hchi5 : chiFour 5 = 1 := by decide
    rw [hchi5] at h
    norm_num at h
    exact h
  exact ⟨hderiv, hderiv_pos, hgreen_pos, hcm, hhecke⟩

end PaperLib.BorcherdsGreenHeight
