/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries
public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.KudlaDegreeSeries
public import PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight.FaltingsArakelovPair
public import PaperLib.NumberTheory.ModularForms.Gamma0Eisenstein
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BHKRY Modularity Transfer, Bounded Modular Functionals, and Arakelov Cycle Pairings

Develops the module-valued Hecke modularity transfer, finite-dimensional Borcherds–Kudla dual
factorization, bounded linear functional compatibility on weight-`n` modular form spaces, and
Arakelov intersection degree realizations for special-cycle generating series on unitary Shimura
varieties, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Hecke modularity transfer for cycle generating series**: defines `heckeCycleSeries` (`T_p`)
   and `heckeCycleOp` (`T_l`) on arbitrary `ℂ`-vector-space-valued cycle sequences `Z : ℕ → CH`,
   proving functional equivariance, commutativity and coprime multiplicativity in `CH`, holomorphic
   modularity transfer (`isModularCycleGeneratingSeries_heckeCycleSeries`,
   `isModularCycleGeneratingSeries_heckeCycleOp`), Borcherds dual cycle-relation transfer,
   non-holomorphic BHKRY modularity transfer, and archimedean Kudla–Green Hecke mode convergence.
2. **Borcherds finite-dimensional basis factorization and bounded linear functionals**: proves that
   every finite-dimensional subspace `M ≤ ModularForm Γ k` admits a finite `q`-expansion evaluation
   equivalence `M ≃ₗ[ℂ] (I → ℂ)` of cardinality `finrank ℂ M`, deduces that `Z : ℕ → CH` is modular
   in `M` if and only if `Z` admits a finite basis expansion `Z m = ∑ i, a_m(ϕ_i) • v_i` (yielding
   `finrank (span (range Z)) ≤ finrank M` for arbitrary possibly infinite-dimensional `CH`),
   constructs a canonical normed structure on `M`, upgrades every Fourier-coefficient functional
   `qCoeffFunctional` to a bounded linear functional `qCoeffCLM : M →L[ℂ] ℂ`, and proves exact
   compatibility `Λ (cycleModularFormLinearMap Z ℓ) = ℓ (dualToCycleLift Λ)` across all bounded
   linear functionals `Λ : M →L[ℂ] ℂ`.
3. **Arakelov intersection degree functionals and divisor-convolved Eisenstein compatibility**:
   connects `ArakelovPairing` (`FaltingsArakelovPair`) to special-cycle degree generating series
   `arakelovCycleDeg`, proving principal-divisor invariance under the product formula, Hecke and
   Möbius-deconvolution compatibility with divisor-convolved Eisenstein series, and integration
   with Kudla–Rapoport finite degrees (`krSplitFiniteDegree`, `krInertFiniteDegree`).
4. **Closed `0`-binder non-vacuity witnesses and sharpness**: certifies concrete weight-`4`/`6`
   `SL(2, ℤ)` Eisenstein witnesses with `ArakelovPairing` realizations, a `2`-dimensional level-`2`
   (`Γ₀(2)`) weight-`6` Eisenstein cycle witness in `gamma0EisensteinSubspace 2 6`, and a
   non-holomorphic `c₁ = 1` weight-`12` witness with Kronecker-delta sharpness.

## References

* R. E. Borcherds, *The Gross–Kohnen–Zagier theorem in higher dimensions*, Duke Math. J. **97**
  (1999), 219–233.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. **146**
  (1997), 545–646.
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
-/

public noncomputable section

open Asymptotics Filter Finset Function ModularForm UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.BhkryThetaLift
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ThetaGeneratingSeries
open scoped Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryModularityLift

/-! ### 1. Hecke Action on Cycle Generating Series and Modularity Transfer -/

section CycleHeckeTransfer
variable {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
/-- Weight-`n`, nebentypus-`χ` prime Hecke operator `T_p` acting on a `CH`-valued special-cycle
generating series `Z : ℕ → CH`:
`(T_p Z)(m) = Z(p m) + (χ(p) p^{n - 1}) • (if p ∣ m then Z(m / p) else 0)`. -/
@[expose] def heckeCycleSeries (p n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) : CH :=
  Z (p * m) + (χ p * (p : ℂ) ^ (n - 1)) • if p ∣ m then Z (m / p) else 0
/-- General weight-`n`, nebentypus-`χ` Hecke operator `T_l` acting on `Z : ℕ → CH`:
`(T_l Z)(m) = ∑_{d ∣ gcd(l, m)} (χ(d) d^{n - 1}) • Z(l m / d²)`. -/
@[expose] def heckeCycleOp (l n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) : CH :=
  ∑ d ∈ (Nat.gcd l m).divisors, (χ d * (d : ℂ) ^ (n - 1)) • Z (l * m / d ^ 2)
theorem heckeCycleSeries_apply (p n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) :
    heckeCycleSeries p n χ Z m =
      Z (p * m) + (χ p * (p : ℂ) ^ (n - 1)) • if p ∣ m then Z (m / p) else 0 := rfl
@[simp] theorem heckeCycleSeries_zero (p n : ℕ) (χ : ℕ → ℂ) :
    heckeCycleSeries p n χ (0 : ℕ → CH) = 0 := by
  funext m; simp [heckeCycleSeries]
@[simp] theorem heckeCycleSeries_apply_zero (p n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) :
    heckeCycleSeries p n χ Z 0 = (1 + χ p * (p : ℂ) ^ (n - 1)) • Z 0 := by
  simp only [heckeCycleSeries, mul_zero, dvd_zero, Nat.zero_div, ↓reduceIte, add_smul, one_smul]
theorem heckeCycleOp_apply (l n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) :
    heckeCycleOp l n χ Z m =
      ∑ d ∈ (Nat.gcd l m).divisors, (χ d * (d : ℂ) ^ (n - 1)) • Z (l * m / d ^ 2) := rfl
@[simp] theorem heckeCycleOp_zero (l n : ℕ) (χ : ℕ → ℂ) :
    heckeCycleOp l n χ (0 : ℕ → CH) = 0 := by
  funext m; simp [heckeCycleOp]
@[simp] theorem heckeCycleOp_one (n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (m : ℕ) :
    heckeCycleOp 1 n χ Z m = χ 1 • Z m := by
  simp [heckeCycleOp]
@[simp] theorem heckeCycleOp_apply_zero (l n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) :
    heckeCycleOp l n χ Z 0 = (∑ d ∈ l.divisors, χ d * (d : ℂ) ^ (n - 1)) • Z 0 := by
  simp only [heckeCycleOp, Nat.gcd_zero_right, mul_zero, Nat.zero_div, Finset.sum_smul]
theorem heckeCycleSeries_add (p n : ℕ) (χ : ℕ → ℂ) (Z₁ Z₂ : ℕ → CH) :
    heckeCycleSeries p n χ (Z₁ + Z₂) = heckeCycleSeries p n χ Z₁ + heckeCycleSeries p n χ Z₂ := by
  funext m
  simp only [heckeCycleSeries, Pi.add_apply]
  split_ifs
  · simp only [smul_add]; abel
  · simp only [smul_zero, add_zero]
theorem heckeCycleSeries_smul (p n : ℕ) (χ : ℕ → ℂ) (c : ℂ) (Z : ℕ → CH) :
    heckeCycleSeries p n χ (c • Z) = c • heckeCycleSeries p n χ Z := by
  funext m
  simp only [heckeCycleSeries, Pi.smul_apply]
  split_ifs <;> simp only [smul_add, smul_zero, add_zero]
  rw [smul_comm]
theorem heckeCycleOp_add (l n : ℕ) (χ : ℕ → ℂ) (Z₁ Z₂ : ℕ → CH) :
    heckeCycleOp l n χ (Z₁ + Z₂) = heckeCycleOp l n χ Z₁ + heckeCycleOp l n χ Z₂ := by
  funext m
  simp only [heckeCycleOp, Pi.add_apply, smul_add, Finset.sum_add_distrib]
theorem heckeCycleOp_smul (l n : ℕ) (χ : ℕ → ℂ) (c : ℂ) (Z : ℕ → CH) :
    heckeCycleOp l n χ (c • Z) = c • heckeCycleOp l n χ Z := by
  funext m
  simp only [heckeCycleOp, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ smul_comm _ _ _
/-- Exact linear-functional equivariance `ℓ ((T_p Z)(m)) = (T_p (ℓ ∘ Z))(m)`. -/
theorem map_heckeCycleSeries (p n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) :
    ℓ (heckeCycleSeries p n χ Z m) = heckeOpPrime p n χ (fun r ↦ ℓ (Z r)) m := by
  rw [heckeCycleSeries_apply, map_add, map_smul, smul_eq_mul]
  change _ = ℓ (Z (p * m)) + χ p * (p : ℂ) ^ (n - 1) * if p ∣ m then ℓ (Z (m / p)) else 0
  split_ifs <;> simp
/-- Exact linear-functional equivariance `ℓ ((T_l Z)(m)) = (T_l (ℓ ∘ Z))(m)`. -/
theorem map_heckeCycleOp (l n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) (ℓ : CH →ₗ[ℂ] ℂ) (m : ℕ) :
    ℓ (heckeCycleOp l n χ Z m) = heckeOp l n χ (fun r ↦ ℓ (Z r)) m := by
  rw [heckeCycleOp_apply, map_sum]
  change _ = ∑ d ∈ (Nat.gcd l m).divisors, χ d * (d : ℂ) ^ (n - 1) * ℓ (Z (l * m / d ^ 2))
  refine Finset.sum_congr rfl fun d _ ↦ by rw [map_smul, smul_eq_mul]
/-- Exact identification `heckeCycleOp p = heckeCycleSeries p` at every prime `p` (`χ 1 = 1`). -/
theorem heckeCycleOp_prime {p : ℕ} (hp : p.Prime) (n : ℕ) {χ : ℕ → ℂ} (hχ1 : χ 1 = 1)
    (Z : ℕ → CH) : heckeCycleOp p n χ Z = heckeCycleSeries p n χ Z := by
  funext m; rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]; intro ℓ
  rw [map_sub, map_heckeCycleOp, map_heckeCycleSeries, heckeOp_prime hp n hχ1, sub_self]
/-- Commutativity of `heckeCycleSeries` at distinct primes `p ≠ q` in any `ℂ`-vector space `CH`. -/
theorem heckeCycleSeries_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (n : ℕ) (χ : ℕ → ℂ) (Z : ℕ → CH) :
    heckeCycleSeries p n χ (heckeCycleSeries q n χ Z) =
      heckeCycleSeries q n χ (heckeCycleSeries p n χ Z) := by
  funext m; rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]; intro ℓ
  rw [map_sub, map_heckeCycleSeries, map_heckeCycleSeries]
  have hL : (fun r ↦ ℓ (heckeCycleSeries q n χ Z r)) = heckeOpPrime q n χ (fun r ↦ ℓ (Z r)) :=
    funext (map_heckeCycleSeries q n χ Z ℓ)
  have hR : (fun r ↦ ℓ (heckeCycleSeries p n χ Z r)) = heckeOpPrime p n χ (fun r ↦ ℓ (Z r)) :=
    funext (map_heckeCycleSeries p n χ Z ℓ)
  rw [hL, hR, heckeOpPrime_comm hp hq hpq n χ, sub_self]
/-- Coprime multiplicativity `T_m ∘ T_l = T_{m l}` on `CH`-valued cycle generating series. -/
theorem heckeCycleOp_mul_coprime {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0) (hcop : Nat.Coprime m l)
    (n : ℕ) {χ : ℕ → ℂ} (hχ : ∀ x y : ℕ, Nat.Coprime x y → χ (x * y) = χ x * χ y)
    (Z : ℕ → CH) :
    heckeCycleOp m n χ (heckeCycleOp l n χ Z) = heckeCycleOp (m * l) n χ Z := by
  funext r; rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]; intro ℓ
  rw [map_sub, map_heckeCycleOp, map_heckeCycleOp]
  have hL : (fun s ↦ ℓ (heckeCycleOp l n χ Z s)) = heckeOp l n χ (fun s ↦ ℓ (Z s)) :=
    funext (map_heckeCycleOp l n χ Z ℓ)
  rw [hL, heckeOp_mul_coprime hm hl hcop n hχ, sub_self]
/-- **Holomorphic Hecke Modularity Transfer (`T_p`)**: if `T : ModularForm Γ n →ₗ[ℂ] ModularForm
Γ n` realizes `heckeOpPrime p n χ` on `h`-periodic `q`-expansions, then modularity of `Z` transfers
to `heckeCycleSeries p n χ Z`, with `cycleModularFormLinearMap (T_p Z) = T ∘ₗ
cycleModularFormLinearMap Z` and Borcherds dual cycle-relation compatibility. -/
theorem isModularCycleGeneratingSeries_heckeCycleSeries
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {n : ℕ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {p : ℕ} (χ : ℕ → ℂ)
    (T : ModularForm Γ (n : ℤ) →ₗ[ℂ] ModularForm Γ (n : ℤ))
    (hT : ∀ (ϕ : ModularForm Γ (n : ℤ)) (m : ℕ),
      (UpperHalfPlane.qExpansion h (T ϕ)).coeff m =
        heckeOpPrime p n χ (fun r ↦ (UpperHalfPlane.qExpansion h ϕ).coeff r) m)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h Z) :
    ∃ hTZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h (heckeCycleSeries p n χ Z),
      (∀ ℓ : CH →ₗ[ℂ] ℂ,
        cycleModularFormLinearMap hh hΓ hTZ ℓ = T (cycleModularFormLinearMap hh hΓ hZ ℓ)) ∧
      (∀ (s : Finset ℕ) (c : ℕ → ℂ),
        ∑ m ∈ s, c m • heckeCycleSeries p n χ Z m = 0 ↔
          ∀ ℓ : CH →ₗ[ℂ] ℂ, ∑ m ∈ s, c m *
            (UpperHalfPlane.qExpansion h (T (cycleModularFormLinearMap hh hΓ hZ ℓ))).coeff m = 0) :=
  by
  have hTZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h (heckeCycleSeries p n χ Z) := fun ℓ ↦ by
    obtain ⟨ϕ, hϕ⟩ := hZ ℓ
    refine ⟨T ϕ, fun m ↦ ?_⟩
    rw [hT ϕ m, map_heckeCycleSeries]
    congr 1; exact funext hϕ
  have hmap : ∀ ℓ : CH →ₗ[ℂ] ℂ,
      cycleModularFormLinearMap hh hΓ hTZ ℓ = T (cycleModularFormLinearMap hh hΓ hZ ℓ) := fun ℓ ↦ by
    symm
    rw [eq_cycleModularFormLinearMap_iff hh hΓ hTZ ℓ]
    intro m
    rw [hT _ m, map_heckeCycleSeries]
    congr 1; exact funext (qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ)
  refine ⟨hTZ, hmap, fun s c ↦ ?_⟩
  rw [linear_combination_cycle_eq_zero_iff hh hΓ hTZ s c]
  simp_rw [hmap]
/-- **General Holomorphic Hecke Modularity Transfer (`T_l`)**: transfers modularity and the
canonical modular-form linear map along any operator `T : ModularForm Γ n →ₗ[ℂ] ModularForm Γ n`
realizing `heckeOp l n χ` on `q`-expansions. -/
theorem isModularCycleGeneratingSeries_heckeCycleOp
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] {n : ℕ} {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {l : ℕ} (χ : ℕ → ℂ)
    (T : ModularForm Γ (n : ℤ) →ₗ[ℂ] ModularForm Γ (n : ℤ))
    (hT : ∀ (ϕ : ModularForm Γ (n : ℤ)) (m : ℕ),
      (UpperHalfPlane.qExpansion h (T ϕ)).coeff m =
        heckeOp l n χ (fun r ↦ (UpperHalfPlane.qExpansion h ϕ).coeff r) m)
    {Z : ℕ → CH} (hZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h Z) :
    ∃ hTZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h (heckeCycleOp l n χ Z),
      ∀ ℓ : CH →ₗ[ℂ] ℂ,
        cycleModularFormLinearMap hh hΓ hTZ ℓ = T (cycleModularFormLinearMap hh hΓ hZ ℓ) := by
  have hTZ : IsModularCycleGeneratingSeries Γ (n : ℤ) h (heckeCycleOp l n χ Z) := fun ℓ ↦ by
    obtain ⟨ϕ, hϕ⟩ := hZ ℓ
    refine ⟨T ϕ, fun m ↦ ?_⟩
    rw [hT ϕ m, map_heckeCycleOp]
    congr 1; exact funext hϕ
  refine ⟨hTZ, fun ℓ ↦ ?_⟩
  symm
  rw [eq_cycleModularFormLinearMap_iff hh hΓ hTZ ℓ]
  intro m
  rw [hT _ m, map_heckeCycleOp]
  congr 1; exact funext (qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ)
/-- **Non-Holomorphic BHKRY Hecke Modularity Transfer**: transfers fixed-archimedean-fiber
non-holomorphic modularity `IsNonHolomorphicBhkryGeneratingSeries Γ n h A Z` to
`heckeCycleSeries p n χ Z` along any Hecke-compatible operator on `NonHolomorphicBhkryForm`. -/
theorem isNonHolomorphicBhkryGeneratingSeries_heckeCycleSeries
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {n : ℕ} {h : ℝ} {p : ℕ} (χ : ℕ → ℂ)
    {A A' : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)}
    (T_nh : NonHolomorphicBhkryForm Γ (n : ℤ) h → NonHolomorphicBhkryForm Γ (n : ℤ) h)
    (harch : ∀ (ℓ : CH →ₗ[ℂ] ℂ) (Φ : NonHolomorphicBhkryForm Γ (n : ℤ) h),
      Φ.archPart = A ℓ → (T_nh Φ).archPart = A' ℓ)
    (hhol : ∀ (Φ : NonHolomorphicBhkryForm Γ (n : ℤ) h) (m : ℕ),
      (UpperHalfPlane.qExpansion h (T_nh Φ).holPart).coeff m =
        heckeOpPrime p n χ (fun r ↦ (UpperHalfPlane.qExpansion h Φ.holPart).coeff r) m)
    {Z : ℕ → CH} (hZ : IsNonHolomorphicBhkryGeneratingSeries Γ (n : ℤ) h A Z) :
    IsNonHolomorphicBhkryGeneratingSeries Γ (n : ℤ) h A' (heckeCycleSeries p n χ Z) := fun ℓ ↦ by
  obtain ⟨Φ, hΦ_arch, hΦ_coeff⟩ := hZ ℓ
  refine ⟨T_nh Φ, harch ℓ Φ hΦ_arch, fun m ↦ ?_⟩
  rw [hhol Φ m, map_heckeCycleSeries]
  congr 1; exact funext hΦ_coeff
/-- **Arithmetic Generating-Series Hecke Transfer**: applying `heckeOpPrime p n χ` to both the
finite-degree sequence `a` and archimedean Kudla–Green sequence `g` preserves continuity,
`1`-periodicity, exact horizontal Fourier mode splitting, and `y → ∞` convergence to
`heckeOpPrime p n χ a m`. -/
theorem horizFourierCoeff_and_tendsto_hecke_specialCycleArithSeries
    {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) (χ : ℕ → ℂ) {a g : ℕ → ℂ} {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C₁ * (m : ℝ) ^ r₁) (hg : ∀ m ≥ 1, ‖g m‖ ≤ C₂ * (m : ℝ) ^ r₂)
    {m : ℕ} (hm : 1 ≤ m) :
    Continuous (specialCycleArithSeries (heckeOpPrime p n χ a) (heckeOpPrime p n χ g)) ∧
      Tendsto (specialCycleArithSeries (heckeOpPrime p n χ a) (heckeOpPrime p n χ g))
        atImInfty (𝓝 ((1 + χ p * (p : ℂ) ^ (n - 1)) * a 0)) ∧
      (∀ {y : ℝ}, 0 < y →
        horizFourierCoeff 1
            (specialCycleArithSeries (heckeOpPrime p n χ a) (heckeOpPrime p n χ g)) m y =
          heckeOpPrime p n χ a m + heckeOpPrime p n χ g m *
            ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
              expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
      Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1
          (specialCycleArithSeries (heckeOpPrime p n χ a) (heckeOpPrime p n χ g)) m y)
        atTop (𝓝 (heckeOpPrime p n χ a m)) := by
  have ha' := norm_heckeOpPrime_le hp hn χ a ha
  have hg' := norm_heckeOpPrime_le hp hn χ g hg
  have hmode := horizFourierCoeff_and_tendsto_specialCycleArithSeries ha' hg' hm
  refine ⟨continuous_specialCycleArithSeries ha' hg', ?_, hmode.1, hmode.2⟩
  simpa only [heckeOpPrime_apply_zero] using tendsto_atImInfty_specialCycleArithSeries ha' hg'
end CycleHeckeTransfer

/-! ### 2. Borcherds Finite-Dimensional Basis Factorization & Bounded Modular Functionals -/

section BoundedModularFunctionals
variable {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} {k : ℤ} {h : ℝ}
/-- The `m`-th `h`-periodic Fourier-coefficient linear functional
`ϕ ↦ (UpperHalfPlane.qExpansion h ϕ).coeff m` on `ModularForm Γ k`. -/
@[expose] def qCoeffFunctional [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ)
    (m : ℕ) : ModularForm Γ k →ₗ[ℂ] ℂ where
  toFun ϕ := (UpperHalfPlane.qExpansion h ϕ).coeff m
  map_add' ϕ₁ ϕ₂ := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add hh hΓ, map_add]
  map_smul' c ϕ := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul, smul_eq_mul]
    rfl
@[simp] theorem qCoeffFunctional_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (k : ℤ) (m : ℕ) (ϕ : ModularForm Γ k) :
    qCoeffFunctional hh hΓ k m ϕ = (UpperHalfPlane.qExpansion h ϕ).coeff m := rfl
/-- Finite-index `q`-expansion evaluation map `M →ₗ[ℂ] (I → ℂ)` on a modular-form subspace `M`. -/
@[expose] def qEvalOnFinset [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ) : M →ₗ[ℂ] (I → ℂ) where
  toFun ϕ i := qCoeffFunctional hh hΓ k i.1 ϕ.1
  map_add' ϕ₁ ϕ₂ := funext fun i ↦ map_add (qCoeffFunctional hh hΓ k i.1) ϕ₁.1 ϕ₂.1
  map_smul' c ϕ := funext fun i ↦ by
    simp [Pi.smul_apply]
@[simp] theorem qEvalOnFinset_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (k : ℤ) (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ) (ϕ : M) (i : I) :
    qEvalOnFinset hh hΓ k M I ϕ i = (UpperHalfPlane.qExpansion h ϕ.1).coeff i.1 := rfl
/-- **Finite `q`-Expansion Coordinate Equivalence**: every finite-dimensional subspace
`M ≤ ModularForm Γ k` admits a finite index set `I : Finset ℕ` of cardinality `finrank ℂ M` on
which `q`-expansion evaluation induces a `ℂ`-linear equivalence `M ≃ₗ[ℂ] (I → ℂ)`. -/
theorem exists_finite_qCoeff_equiv_of_finiteDimensional [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) [FiniteDimensional ℂ M] :
    ∃ (I : Finset ℕ), I.card = Module.finrank ℂ M ∧
      Function.Bijective (qEvalOnFinset hh hΓ k M I) := by
  have hstep : ∀ d : ℕ, ∀ I : Finset ℕ,
      Function.Surjective (qEvalOnFinset hh hΓ k M I) →
      Module.finrank ℂ (LinearMap.ker (qEvalOnFinset hh hΓ k M I)) ≤ d →
      ∃ J : Finset ℕ, Function.Bijective (qEvalOnFinset hh hΓ k M J) := by
    intro d
    induction d with
    | zero =>
      intro I hsurj hker
      refine ⟨I, ?_, hsurj⟩
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hker)
    | succ d ih =>
      intro I hsurj hker
      by_cases hbot : LinearMap.ker (qEvalOnFinset hh hΓ k M I) = ⊥
      · exact ⟨I, LinearMap.ker_eq_bot.mp hbot, hsurj⟩
      · obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        have hψ_val_ne : ψ.1 ≠ 0 := fun h0 ↦ hψ_ne (Subtype.ext h0)
        have hq_ne : UpperHalfPlane.qExpansion h ψ.1 ≠ 0 := fun hq0 ↦ hψ_val_ne <|
          ModularForm.qExpansion_injective hh hΓ (by
            change UpperHalfPlane.qExpansion h ψ.1 =
              UpperHalfPlane.qExpansion h ((0 : ModularForm Γ k) : ℍ → ℂ)
            rw [hq0, FunLike.coe_zero, qExpansion_zero])
        have hex_m : ∃ m : ℕ, (UpperHalfPlane.qExpansion h ψ.1).coeff m ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hq_ne (PowerSeries.ext fun m ↦ by simp [hall m])
        obtain ⟨m, hm⟩ := hex_m
        have hsurj' : Function.Surjective (qEvalOnFinset hh hΓ k M (insert m I)) := fun v ↦ by
          obtain ⟨ϕ₀, hϕ₀⟩ := hsurj (fun i : I ↦ v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          set c : ℂ := (v ⟨m, Finset.mem_insert_self m I⟩ -
            (UpperHalfPlane.qExpansion h ϕ₀.1).coeff m) / (UpperHalfPlane.qExpansion h ψ.1).coeff m
          refine ⟨ϕ₀ + c • ψ, funext fun j ↦ ?_⟩
          rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            qEvalOnFinset_apply, qEvalOnFinset_apply]
          rcases Finset.mem_insert.mp j.2 with hj | hj
          · have hj_eq : j = ⟨m, Finset.mem_insert_self m I⟩ := Subtype.ext hj
            subst hj_eq
            dsimp only [c]
            rw [div_mul_cancel₀ _ hm, add_sub_cancel]
          · have hψj : (UpperHalfPlane.qExpansion h ψ.1).coeff j.1 = 0 :=
              congrFun (LinearMap.mem_ker.mp hψ_ker) ⟨j.1, hj⟩
            have hϕ₀j : (UpperHalfPlane.qExpansion h ϕ₀.1).coeff j.1 =
                v ⟨j.1, Finset.mem_insert_of_mem hj⟩ := congrFun hϕ₀ ⟨j.1, hj⟩
            rw [hψj, mul_zero, add_zero, hϕ₀j]
        have hlt : LinearMap.ker (qEvalOnFinset hh hΓ k M (insert m I)) <
            LinearMap.ker (qEvalOnFinset hh hΓ k M I) := by
          refine lt_of_le_of_ne (fun ϕ hϕ ↦ LinearMap.mem_ker.mpr (funext fun i ↦
            congrFun (LinearMap.mem_ker.mp hϕ) ⟨i.1, Finset.mem_insert_of_mem i.2⟩)) ?_
          intro heq
          have hψ' : ψ ∈ LinearMap.ker (qEvalOnFinset hh hΓ k M (insert m I)) := heq ▸ hψ_ker
          exact hm (congrFun (LinearMap.mem_ker.mp hψ') ⟨m, Finset.mem_insert_self m I⟩)
        have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
        exact ih (insert m I) hsurj' (by omega)
  have hsurj0 : Function.Surjective (qEvalOnFinset hh hΓ k M ∅) := fun v ↦
    ⟨0, funext fun i ↦ Finset.notMem_empty i.1 i.2 |>.elim⟩
  obtain ⟨I, hbij⟩ := hstep (Module.finrank ℂ (LinearMap.ker (qEvalOnFinset hh hΓ k M ∅))) ∅
    hsurj0 le_rfl
  refine ⟨I, ?_, hbij⟩
  have heq := (LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij).finrank_eq
  rw [Module.finrank_pi, Fintype.card_coe] at heq
  exact heq.symm
private lemma basis_recon_of_qEval_equiv [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) {I : Finset ℕ}
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) (ϕ : M) :
    let e : M ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij
    ϕ = ∑ i : I, (UpperHalfPlane.qExpansion h ϕ.1).coeff i.1 •
      e.symm (Pi.single i (1 : ℂ)) := by
  intro e
  apply e.injective
  ext j
  rw [map_sum, Finset.sum_apply]
  have hLHS : e ϕ j = (UpperHalfPlane.qExpansion h ϕ.1).coeff j.1 := rfl
  rw [hLHS]
  symm
  rw [Finset.sum_eq_single j]
  · rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, mul_one]
  · intro i _ hij
    rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
/-- **Borcherds–Kudla Dual Basis Decomposition Theorem**: for any finite-dimensional modular
subspace `M ≤ ModularForm Γ k` and arbitrary (possibly infinite-dimensional!) vector space `CH`,
a cycle sequence `Z : ℕ → CH` is modular with realizations in `M` if and only if `Z` admits a
finite modular-basis expansion `Z m = ∑ i, a_m(ϕ_i) • v_i`. -/
theorem isModularCycleGeneratingSeries_in_submodule_iff_basis_expansion [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) [FiniteDimensional ℂ M]
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] (Z : ℕ → CH) :
    (∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ ϕ : M, ∀ m : ℕ, (UpperHalfPlane.qExpansion h ϕ.1).coeff m = ℓ (Z m)) ↔
      ∃ (ι : Type) (_ : Fintype ι) (ϕ : ι → M) (v : ι → CH),
        ∀ m : ℕ, Z m = ∑ i : ι, (UpperHalfPlane.qExpansion h (ϕ i).1).coeff m • v i := by
  constructor
  · intro hZ
    obtain ⟨I, _, hbij⟩ := exists_finite_qCoeff_equiv_of_finiteDimensional hh hΓ M
    let e : M ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij
    let b : I → M := fun i ↦ e.symm (Pi.single i (1 : ℂ))
    refine ⟨{x // x ∈ I}, inferInstance, b, fun i ↦ Z i.1, fun m ↦ ?_⟩
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro ℓ
    obtain ⟨ϕ, hϕ⟩ := hZ ℓ
    have hϕ_eq : ϕ = ∑ i : I, ℓ (Z i.1) • b i := by
      simpa only [hϕ] using basis_recon_of_qEval_equiv hh hΓ M hbij ϕ
    have hm_eval := congrArg (qCoeffFunctional hh hΓ k m) (congrArg Subtype.val hϕ_eq)
    rw [qCoeffFunctional_apply, hϕ m, Submodule.coe_sum, map_sum] at hm_eval
    rw [map_sub, map_sum, hm_eval, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      qCoeffFunctional_apply, mul_comm]
  · rintro ⟨ι, _, ϕ, v, hZ⟩ ℓ
    refine ⟨∑ i : ι, ℓ (v i) • ϕ i, fun m ↦ ?_⟩
    rw [Submodule.coe_sum, ← qCoeffFunctional_apply hh hΓ k m, map_sum, hZ m, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      qCoeffFunctional_apply, mul_comm]
/-- **Finite-Span Dimension Bound in Arbitrary `CH`**: if `Z : ℕ → CH` is modular in a
finite-dimensional subspace `M ≤ ModularForm Γ k`, then `span ℂ (range Z)` is finite-dimensional
with `finrank ℂ (span ℂ (range Z)) ≤ finrank ℂ M`. -/
theorem finiteDimensional_span_range_of_modular_in_submodule [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) [FiniteDimensional ℂ M]
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ ϕ : M, ∀ m : ℕ, (UpperHalfPlane.qExpansion h ϕ.1).coeff m = ℓ (Z m)) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range Z)) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range Z)) ≤ Module.finrank ℂ M := by
  obtain ⟨I, hI_card, hbij⟩ := exists_finite_qCoeff_equiv_of_finiteDimensional hh hΓ M
  let e : M ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij
  let b : I → M := fun i ↦ e.symm (Pi.single i (1 : ℂ))
  have hmem : ∀ m : ℕ, Z m ∈ Submodule.span ℂ (Set.range fun i : I ↦ Z i.1) := fun m ↦ by
    have hexp : Z m = ∑ i : I, (UpperHalfPlane.qExpansion h (b i).1).coeff m • Z i.1 := by
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro ℓ
      obtain ⟨ϕ, hϕ⟩ := hZ ℓ
      have hϕ_eq : ϕ = ∑ i : I, ℓ (Z i.1) • b i := by
        simpa only [hϕ] using basis_recon_of_qEval_equiv hh hΓ M hbij ϕ
      have hm_eval := congrArg (qCoeffFunctional hh hΓ k m) (congrArg Subtype.val hϕ_eq)
      rw [qCoeffFunctional_apply, hϕ m, Submodule.coe_sum, map_sum] at hm_eval
      rw [map_sub, map_sum, hm_eval, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        qCoeffFunctional_apply, mul_comm]
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle : Submodule.span ℂ (Set.range Z) ≤ Submodule.span ℂ (Set.range fun i : I ↦ Z i.1) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have _instFin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : I ↦ Z i.1)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  calc Module.finrank ℂ (Submodule.span ℂ (Set.range Z))
      ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : I ↦ Z i.1)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card I := finrank_range_le_card (fun i : I ↦ Z i.1)
    _ = Module.finrank ℂ M := by rw [Fintype.card_coe, hI_card]
/-- Normed finite-dimensional carrier wrapping a modular-form subspace `M ≤ ModularForm Γ k`
via a finite `q`-expansion coordinate bijection `M ≃ₗ[ℂ] (I → ℂ)`. -/
@[ext] structure ModularNormedCarrier [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) where
  /-- Underlying modular form in `M`. -/
  val : M
/-- Underlying `ℂ`-linear equivalence between `ModularNormedCarrier` and `I → ℂ`. -/
@[expose] def modularNormedCoord [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    ModularNormedCarrier hh hΓ M I hbij → (I → ℂ) :=
  fun x ↦ qEvalOnFinset hh hΓ k M I x.val
@[simp] theorem modularNormedCoord_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    (x : ModularNormedCarrier hh hΓ M I hbij) (i : I) :
    modularNormedCoord hh hΓ M I hbij x i = (UpperHalfPlane.qExpansion h x.val.1).coeff i.1 := rfl
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    Zero (ModularNormedCarrier hh hΓ M I hbij) := ⟨⟨0⟩⟩
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    Add (ModularNormedCarrier hh hΓ M I hbij) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    Neg (ModularNormedCarrier hh hΓ M I hbij) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    Sub (ModularNormedCarrier hh hΓ M I hbij) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    AddCommGroup (ModularNormedCarrier hh hΓ M I hbij) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := ModularNormedCarrier.ext (add_assoc a.val b.val c.val)
  zero_add a := ModularNormedCarrier.ext (zero_add a.val)
  add_zero a := ModularNormedCarrier.ext (add_zero a.val)
  sub_eq_add_neg a b := ModularNormedCarrier.ext (sub_eq_add_neg a.val b.val)
  neg_add_cancel a := ModularNormedCarrier.ext (neg_add_cancel a.val)
  add_comm a b := ModularNormedCarrier.ext (add_comm a.val b.val)
instance [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    Module ℂ (ModularNormedCarrier hh hΓ M I hbij) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ModularNormedCarrier.ext (one_smul ℂ x.val)
  mul_smul c d x := ModularNormedCarrier.ext (mul_smul c d x.val)
  smul_zero c := ModularNormedCarrier.ext (smul_zero c)
  smul_add c x y := ModularNormedCarrier.ext (smul_add c x.val y.val)
  add_smul c d x := ModularNormedCarrier.ext (add_smul c d x.val)
  zero_smul x := ModularNormedCarrier.ext (zero_smul ℂ x.val)
/-- Canonical `ℂ`-linear equivalence `ModularNormedCarrier hh hΓ M I hbij ≃ₗ[ℂ] M`. -/
@[expose] def modularNormedEquiv [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    ModularNormedCarrier hh hΓ M I hbij ≃ₗ[ℂ] M where
  toFun x := x.val
  invFun ϕ := ⟨ϕ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem modularNormedEquiv_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    (x : ModularNormedCarrier hh hΓ M I hbij) :
    modularNormedEquiv hh hΓ M I hbij x = x.val := rfl
/-- Linear packaging of `modularNormedCoord`. -/
@[expose] def modularNormedCoordLinear [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    ModularNormedCarrier hh hΓ M I hbij →ₗ[ℂ] (I → ℂ) :=
  (qEvalOnFinset hh hΓ k M I).comp (modularNormedEquiv hh hΓ M I hbij).toLinearMap
@[simp] theorem modularNormedCoordLinear_apply [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    (x : ModularNormedCarrier hh hΓ M I hbij) :
    modularNormedCoordLinear hh hΓ M I hbij x = qEvalOnFinset hh hΓ k M I x.val := rfl
instance instNormedAddCommGroupModularNormedCarrier [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    NormedAddCommGroup (ModularNormedCarrier hh hΓ M I hbij) :=
  NormedAddCommGroup.induced (ModularNormedCarrier hh hΓ M I hbij) (I → ℂ)
    (modularNormedCoordLinear hh hΓ M I hbij)
    (fun _ _ hxy ↦ ModularNormedCarrier.ext (hbij.1 hxy))
instance instNormedSpaceModularNormedCarrier [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    NormedSpace ℂ (ModularNormedCarrier hh hΓ M I hbij) :=
  NormedSpace.induced ℂ (ModularNormedCarrier hh hΓ M I hbij) (I → ℂ)
    (modularNormedCoordLinear hh hΓ M I hbij)
instance instFiniteDimensionalModularNormedCarrier [Γ.HasDetOne] (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) (M : Submodule ℂ (ModularForm Γ k)) [FiniteDimensional ℂ M]
    (I : Finset ℕ) (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I)) :
    FiniteDimensional ℂ (ModularNormedCarrier hh hΓ M I hbij) :=
  (modularNormedEquiv hh hΓ M I hbij).symm.finiteDimensional
/-- **Exact Norm Identity on `ModularNormedCarrier`**: `‖x‖ = ‖qEvalOnFinset hh hΓ k M I x.val‖`
(`ℓ^∞` Sturm Fourier-coefficient norm). -/
@[simp] theorem norm_modularNormedCarrier [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (M : Submodule ℂ (ModularForm Γ k)) (I : Finset ℕ)
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    (x : ModularNormedCarrier hh hΓ M I hbij) :
    ‖x‖ = ‖qEvalOnFinset hh hΓ k M I x.val‖ := rfl
/-- The `m`-th Fourier-coefficient evaluation upgraded to a **bounded linear functional**
`V →L[ℂ] ℂ` on any finite-dimensional normed model `V ≃ₗ[ℂ] M` of `M ≤ ModularForm Γ k`. -/
@[expose] def qCoeffCLM [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (eV : V ≃ₗ[ℂ] M) (m : ℕ) : V →L[ℂ] ℂ :=
  ((qCoeffFunctional hh hΓ k m).comp (M.subtype.comp eV.toLinearMap)).toContinuousLinearMap
@[simp] theorem qCoeffCLM_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (eV : V ≃ₗ[ℂ] M) (m : ℕ) (x : V) :
    qCoeffCLM hh hΓ eV m x = (UpperHalfPlane.qExpansion h (eV x).1).coeff m := rfl
/-- Operator-norm boundedness of every `m`-th Fourier-coefficient functional on any finite-
dimensional normed model `V ≃ₗ[ℂ] M`. -/
theorem norm_qCoeffFunctional_le [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (eV : V ≃ₗ[ℂ] M) (m : ℕ) (x : V) :
    ‖(UpperHalfPlane.qExpansion h (eV x).1).coeff m‖ ≤ ‖qCoeffCLM hh hΓ eV m‖ * ‖x‖ :=
  (qCoeffCLM hh hΓ eV m).le_opNorm x
/-- **Canonical Bounded-Dual-to-Cycle Lift**: given a finite-dimensional normed model `eV : V ≃ₗ[ℂ]
M`, a finite `q`-expansion coordinate bijection `I` on `M`, and `Z : ℕ → CH`, lifts every bounded
linear functional `Λ : V →L[ℂ] ℂ` to `∑ i : I, Λ (eV.symm (b_i)) • Z(i) ∈ CH`. -/
@[expose] def dualToCycleLift [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (eV : V ≃ₗ[ℂ] M) {I : Finset ℕ} (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] (Z : ℕ → CH) :
    (V →L[ℂ] ℂ) →ₗ[ℂ] CH where
  toFun Λ :=
    let e : M ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij
    ∑ i : I, Λ (eV.symm (e.symm (Pi.single i (1 : ℂ)))) • Z i.1
  map_add' Λ₁ Λ₂ := by
    change ∑ i : I, (Λ₁ _ + Λ₂ _) • Z i.1 = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c Λ := by
    change ∑ i : I, (c • Λ _) • Z i.1 = _
    simp only [smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
@[simp] theorem dualToCycleLift_apply [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (eV : V ≃ₗ[ℂ] M) {I : Finset ℕ} (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] (Z : ℕ → CH) (Λ : V →L[ℂ] ℂ) :
    dualToCycleLift hh hΓ eV hbij Z Λ =
      ∑ i : I, Λ (eV.symm ((LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij).symm
        (Pi.single i (1 : ℂ)))) • Z i.1 := rfl
/-- **Exact Compatibility Between Special-Cycle Degree Functionals and Bounded Linear Functionals
on `ModularForm Γ k`**: for any finite-dimensional normed model `eV : V ≃ₗ[ℂ] M` of `M ≤
ModularForm Γ k` and any cycle generating series `Z : ℕ → CH` modular in `M`, `dualToCycleLift`
satisfies:
1. `ℓ (dualToCycleLift Λ) = Λ (eV.symm ϕ_ℓ)` for EVERY `ℓ : CH →ₗ[ℂ] ℂ` and EVERY bounded linear
   functional `Λ : V →L[ℂ] ℂ`;
2. `dualToCycleLift (qCoeffCLM eV m) = Z m` for every `m : ℕ`;
3. `‖ℓ (dualToCycleLift Λ)‖ ≤ ‖Λ‖ * ‖eV.symm ϕ_ℓ‖` (boundedness of the paired cycle functional). -/
theorem bounded_dual_cycle_compatibility [Γ.HasDetOne] (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    {M : Submodule ℂ (ModularForm Γ k)} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (eV : V ≃ₗ[ℂ] M) {I : Finset ℕ}
    (hbij : Function.Bijective (qEvalOnFinset hh hΓ k M I))
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH] {Z : ℕ → CH}
    (hZ : IsModularCycleGeneratingSeries Γ k h Z)
    (hmem : ∀ ℓ : CH →ₗ[ℂ] ℂ, cycleModularFormLinearMap hh hΓ hZ ℓ ∈ M) :
    (∀ (ℓ : CH →ₗ[ℂ] ℂ) (Λ : V →L[ℂ] ℂ),
      ℓ (dualToCycleLift hh hΓ eV hbij Z Λ) =
        Λ (eV.symm ⟨cycleModularFormLinearMap hh hΓ hZ ℓ, hmem ℓ⟩)) ∧
      (∀ m : ℕ, dualToCycleLift hh hΓ eV hbij Z (qCoeffCLM hh hΓ eV m) = Z m) ∧
      (∀ (ℓ : CH →ₗ[ℂ] ℂ) (Λ : V →L[ℂ] ℂ),
        ‖ℓ (dualToCycleLift hh hΓ eV hbij Z Λ)‖ ≤
          ‖Λ‖ * ‖eV.symm ⟨cycleModularFormLinearMap hh hΓ hZ ℓ, hmem ℓ⟩‖) := by
  let e : M ≃ₗ[ℂ] (I → ℂ) := LinearEquiv.ofBijective (qEvalOnFinset hh hΓ k M I) hbij
  have hpair : ∀ (ℓ : CH →ₗ[ℂ] ℂ) (Λ : V →L[ℂ] ℂ),
      ℓ (dualToCycleLift hh hΓ eV hbij Z Λ) =
        Λ (eV.symm ⟨cycleModularFormLinearMap hh hΓ hZ ℓ, hmem ℓ⟩) := fun ℓ Λ ↦ by
    set ϕ : M := ⟨cycleModularFormLinearMap hh hΓ hZ ℓ, hmem ℓ⟩
    have hϕ_eq : ϕ = ∑ i : I, ℓ (Z i.1) • e.symm (Pi.single i (1 : ℂ)) := by
      refine (basis_recon_of_qEval_equiv hh hΓ M hbij ϕ).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ i.1]
    have hx_eq : eV.symm ϕ = ∑ i : I, ℓ (Z i.1) • eV.symm (e.symm (Pi.single i (1 : ℂ))) := by
      conv_lhs => rw [hϕ_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul eV.symm _ _
    conv_rhs => rw [hx_eq]
    rw [dualToCycleLift_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  refine ⟨hpair, fun m ↦ ?_, fun ℓ Λ ↦ by rw [hpair ℓ Λ]; exact Λ.le_opNorm _⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, hpair ℓ (qCoeffCLM hh hΓ eV m), qCoeffCLM_apply, LinearEquiv.apply_symm_apply,
    qExpansion_coeff_cycleModularFormLinearMap hh hΓ hZ ℓ m, sub_self]
end BoundedModularFunctionals

/-! ### 3. Arakelov Intersection Degree Functionals and Eisenstein Divisor Compatibility -/

section ArakelovEisensteinCompatibility
variable {D G : Type*} [AddCommGroup D] [AddCommGroup G]
/-- Complex-valued Arakelov special-cycle intersection degree sequence
`m ↦ (⟨D_m, D₀⟩_Ar : ℂ)` induced by an `ArakelovPairing P` and a target divisor `D₀`. -/
@[expose] def arakelovCycleDeg (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (D₀ : ArithmeticDivisor D G) (m : ℕ) : ℂ :=
  (P.pair (Z m) D₀ : ℂ)
@[simp] theorem arakelovCycleDeg_apply (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G)
    (D₀ : ArithmeticDivisor D G) (m : ℕ) :
    arakelovCycleDeg P Z D₀ m = (P.pair (Z m) D₀ : ℂ) := rfl
theorem arakelovCycleDeg_add (P : ArakelovPairing D G) (Z₁ Z₂ : ℕ → ArithmeticDivisor D G)
    (D₀ : ArithmeticDivisor D G) (m : ℕ) :
    arakelovCycleDeg P (fun r ↦ Z₁ r + Z₂ r) D₀ m =
      arakelovCycleDeg P Z₁ D₀ m + arakelovCycleDeg P Z₂ D₀ m := by
  simp [arakelovCycleDeg, P.pair_add_left]
/-- **Principal-Divisor Invariance of Arakelov Generating Series**: perturbing any family of
arithmetic special divisors by principal divisors satisfying the multiplicative product formula
leaves both `arakelovCycleDeg` and its analytic `q`-series `specialCycleQSeries` unchanged. -/
theorem arakelovCycleDeg_principal_invariance {V_fin V_arch : Type*}
    (P : ArakelovPairing D G) (Z prin : ℕ → ArithmeticDivisor D G) (D₀ : ArithmeticDivisor D G)
    (S_fin : ℕ → Finset V_fin) (S_arch : ℕ → Finset V_arch)
    (absFin : ℕ → V_fin → ℝ) (absArch : ℕ → V_arch → ℝ)
    (hpos_fin : ∀ m, ∀ v ∈ S_fin m, 0 < absFin m v)
    (hpos_arch : ∀ m, ∀ v ∈ S_arch m, 0 < absArch m v)
    (hfin : ∀ m, P.finPair (prin m).finDiv D₀.finDiv = ∑ v ∈ S_fin m, -Real.log (absFin m v))
    (harch : ∀ m, P.archPair (prin m).archGreen D₀.archGreen =
      ∑ v ∈ S_arch m, -Real.log (absArch m v))
    (hprod : ∀ m, (∏ v ∈ S_fin m, absFin m v) * (∏ v ∈ S_arch m, absArch m v) = 1) :
    arakelovCycleDeg P (fun m ↦ Z m + prin m) D₀ = arakelovCycleDeg P Z D₀ ∧
      specialCycleQSeries (arakelovCycleDeg P (fun m ↦ Z m + prin m) D₀) =
        specialCycleQSeries (arakelovCycleDeg P Z D₀) := by
  have hseq : arakelovCycleDeg P (fun m ↦ Z m + prin m) D₀ = arakelovCycleDeg P Z D₀ := by
    funext m
    rw [arakelovCycleDeg_add, arakelovCycleDeg_apply, arakelovCycleDeg_apply,
      P.principalDivisor_pair_eq_zero_of_productFormula (prin m) D₀ (S_fin m) (S_arch m)
        (absFin m) (absArch m) (hpos_fin m) (hpos_arch m) (hfin m) (harch m) (hprod m),
      Complex.ofReal_zero, add_zero]
  exact ⟨hseq, by rw [hseq]⟩
/-- **Exact Compatibility of Divisor-Convolved Eisenstein Coefficients, Arakelov Degree
Functionals, and Weight-`n` Modular Forms**: when `arakelovCycleDeg P Z D₀` is realized by a
weight-`n` modular form `E + S` (`E` Eisenstein with `a_m(E) = c_E * σ_{n - 1, 1, χ}(m)`, `S` a
cusp form on `[Γ.IsArithmetic]`), then:
1. `arakelovCycleDeg P Z D₀` is modular of weight `n` on `Γ` (in `CH = ℂ`);
2. `heckeOpPrime p n χ` acts on the Eisenstein component by `1 + χ(p) p^{n - 1}`;
3. Möbius deconvolution `mobiusCycleDeconv 1` collapses the Eisenstein component to
   `c_E * χ(m) * m^{n - 1}` up to the deconvolved cuspidal remainder;
4. the cuspidal remainder satisfies uniform Hecke bounds `O(m^{n/2})`. -/
theorem arakelov_eisenstein_divisor_modular_compat
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
    {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods)
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (D₀ : ArithmeticDivisor D G)
    (E : ModularForm Γ (n : ℤ)) (S : CuspForm Γ (n : ℤ))
    (hreal : ∀ m : ℕ, (UpperHalfPlane.qExpansion h (E + CuspForm.toModularFormₗ S)).coeff m =
      arakelovCycleDeg P Z D₀ m)
    (χ : ℕ →* ℂ) (c_E : ℂ)
    (hE : ∀ m ≥ 1, (UpperHalfPlane.qExpansion h E).coeff m =
      c_E * eisensteinDivisorSum 1 χ (n - 1) m) :
    IsModularCycleGeneratingSeries Γ (n : ℤ) h (arakelovCycleDeg P Z D₀) ∧
      (∀ {p : ℕ}, p.Prime → ∀ m : ℕ,
        heckeOpPrime p n χ (fun r ↦ (UpperHalfPlane.qExpansion h E).coeff r) m =
          (1 + χ p * (p : ℂ) ^ (n - 1)) * (UpperHalfPlane.qExpansion h E).coeff m) ∧
      (∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) (arakelovCycleDeg P Z D₀) m =
        c_E * χ m * (m : ℂ) ^ (n - 1) +
          mobiusCycleDeconv (1 : ℕ →* ℂ) (fun r ↦ (UpperHalfPlane.qExpansion h S).coeff r) m) ∧
      ∃ C_cusp : ℝ, 0 ≤ C_cusp ∧ ∀ m ≥ 1,
        ‖arakelovCycleDeg P Z D₀ m - c_E * eisensteinDivisorSum 1 χ (n - 1) m‖ ≤
          Real.sqrt C_cusp * (m : ℝ) ^ ((n : ℝ) / 2) := by
  have hmod : IsModularCycleGeneratingSeries Γ (n : ℤ) h (arakelovCycleDeg P Z D₀) := fun ℓ ↦ by
    refine ⟨ℓ 1 • (E + CuspForm.toModularFormₗ S), fun m ↦ ?_⟩
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul hh hΓ, PowerSeries.coeff_smul, smul_eq_mul,
      show (UpperHalfPlane.qExpansion h ((E + CuspForm.toModularFormₗ S : ModularForm Γ (n : ℤ)) :
        ℍ → ℂ)).coeff m = arakelovCycleDeg P Z D₀ m from hreal m,
      show ℓ (arakelovCycleDeg P Z D₀ m) = arakelovCycleDeg P Z D₀ m * ℓ 1 by
        simpa [smul_eq_mul] using ℓ.map_smul (arakelovCycleDeg P Z D₀ m) (1 : ℂ), mul_comm]
  have hE_seq : (fun r ↦ (UpperHalfPlane.qExpansion h E).coeff r) =
      fun r ↦ if r = 0 then (UpperHalfPlane.qExpansion h E).coeff 0
        else c_E * eisensteinDivisorSum 1 χ (n - 1) r := funext fun r ↦ by
    rcases r with _ | r
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hE (r + 1) (Nat.succ_pos r)
  have hE_hecke : ∀ {p : ℕ}, p.Prime → ∀ m : ℕ,
      heckeOpPrime p n χ (fun r ↦ (UpperHalfPlane.qExpansion h E).coeff r) m =
        (1 + χ p * (p : ℂ) ^ (n - 1)) * (UpperHalfPlane.qExpansion h E).coeff m := fun hp m ↦ by
    have hpt := congrFun hE_seq m
    rw [hE_seq, hpt]
    exact heckeOpPrime_eisenstein_full_seq χ hn hp _ c_E m
  have hsplit : ∀ m ≥ 1, arakelovCycleDeg P Z D₀ m =
      c_E * eisensteinDivisorSum 1 χ (n - 1) m + (UpperHalfPlane.qExpansion h S).coeff m :=
    fun m hm ↦ by
      rw [← hreal m, ModularForm.qExpansion_add hh hΓ, map_add, hE m hm]
      rfl
  have hdeconv : ∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) (arakelovCycleDeg P Z D₀) m =
      c_E * χ m * (m : ℂ) ^ (n - 1) +
        mobiusCycleDeconv (1 : ℕ →* ℂ) (fun r ↦ (UpperHalfPlane.qExpansion h S).coeff r) m := by
    intro m hm
    have hcongr : mobiusCycleDeconv (1 : ℕ →* ℂ) (arakelovCycleDeg P Z D₀) m =
        mobiusCycleDeconv (1 : ℕ →* ℂ)
          ((c_E • eisensteinDivisorSum 1 χ (n - 1)) +
            fun r ↦ (UpperHalfPlane.qExpansion h S).coeff r) m := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hq : 1 ≤ m / d :=
        Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsplit (m / d) hq]
    rw [hcongr, mobiusCycleDeconv_add, mobiusCycleDeconv_smul,
      mobiusCycleDeconv_eisensteinDivisorSum 1 χ (n - 1) hm, smul_eq_mul, mul_assoc]
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods S hh hΓ
  let C_cusp : ℝ := max C₀ 0 * (2 : ℝ) ^ n
  have hC_nn : 0 ≤ C_cusp := by positivity
  refine ⟨hmod, hE_hecke, hdeconv, C_cusp, hC_nn, fun m hm ↦ ?_⟩
  rw [hsplit m hm, add_sub_cancel_left]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt hC_nn, ← Real.rpow_mul_natCast (Nat.cast_pos.mpr hm).le,
    show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hle_m : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
  calc ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ^ 2
      ≤ ∑ r ∈ Finset.range (m + 1), ‖(UpperHalfPlane.qExpansion h S).coeff r‖ ^ 2 :=
        Finset.single_le_sum (f := fun r ↦ ‖(UpperHalfPlane.qExpansion h S).coeff r‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    _ ≤ C₀ * ((m + 1 : ℕ) : ℝ) ^ n := hC₀ (m + 1)
    _ ≤ max C₀ 0 * ((m + 1 : ℕ) : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C₀ 0 * (2 * (m : ℝ)) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle_m n) (le_max_right _ _)
    _ = C_cusp * (m : ℝ) ^ n := by dsimp only [C_cusp]; rw [mul_pow]; ring
/-- **Kudla–Rapoport Finite-Degree Arithmetic Synthesis**: links `krSplitFiniteDegree`,
`krInertFiniteDegree`, `krArithGeneratingSeries`, and `mobiusCycleDeconv` at every prime `p`. -/
theorem krFiniteDegree_generating_series_synthesis {p : ℕ} (hp : p.Prime)
    {archGreenCoeff : ℕ → ℝ} {C : ℝ} {r : ℕ}
    (harch : ∀ m ≥ 1, |archGreenCoeff m| ≤ C * (m : ℝ) ^ r) :
    Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1 (krArithGeneratingSeries (fun _ k ↦ (krSplitMult k : ℝ))
          archGreenCoeff) p y) atTop (𝓝 (2 * (Real.log (p : ℝ) : ℂ))) ∧
      Tendsto (fun y : ℝ ↦
        horizFourierCoeff 1 (krArithGeneratingSeries (fun q k ↦ (krInertMult q k : ℝ))
          archGreenCoeff) p y) atTop (𝓝 (((p : ℂ) + 2) * (Real.log (p : ℝ) : ℂ))) ∧
      mobiusCycleDeconv (1 : ℕ →* ℂ) (fun m ↦ (krSplitFiniteDegree m : ℂ)) p =
        2 * (Real.log (p : ℝ) : ℂ) := by
  have h1 := tendsto_horizFourierCoeff_krSplit_prime_deconv harch hp
  have h2 := tendsto_horizFourierCoeff_krInert_prime_deconv harch hp
  have h3 := (mobiusCycleDeconv_krSplit_and_krInert_prime hp).1
  have hdeconv_log : mobiusCycleDeconv (1 : ℕ →* ℂ)
      (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p = (Real.log (p : ℝ) : ℂ) := by
    have hsplit1 := krSplitFiniteDegree_prime_eq_two_mul_mobiusDeconv hp
    have hsplit2 := krSplitFiniteDegree_prime_eq_two_mul_vonMangoldt hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hsplit2
    have heq : (2 : ℂ) * mobiusCycleDeconv (1 : ℕ →* ℂ)
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0) p = (2 : ℂ) * (Real.log (p : ℝ) : ℂ) :=
      hsplit1.symm.trans (by simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hsplit2)
    exact mul_left_cancel₀ two_ne_zero heq
  rw [hdeconv_log] at h1 h2 h3
  exact ⟨h1, h2, h3⟩
end ArakelovEisensteinCompatibility

/-! ### 4. Closed `0`-Binder Non-Vacuity Realizations and Sharpness -/

section ConcreteRealizations
private lemma E4_qExpansion_eq_eisenstein (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m =
      if m = 0 then (1 : ℂ) else 240 * eisensteinDivisorSum 1 1 3 m := by
  have hc4 : -(2 * (4 : ℂ) / bernoulli 4) = 240 := by
    simpa [EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ 1,
      ArithmeticFunction.sigma_one] using ModularForm.E₄_qExpansion_coeff_one
  rcases m with _ | m
  · simpa [ModularForm.E₄] using
      EisensteinSeries.E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩
  · simp only [Nat.succ_ne_zero, ↓reduceIte, eisensteinDivisorSum_one_left, MonoidHom.one_apply,
      one_mul]
    simpa [ModularForm.E₄, hc4, ArithmeticFunction.sigma_apply] using
      EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ (m + 1)
/-- **Closed `0`-Binder `SL(2, ℤ)` Weight-`4` Realization (Hecke Transfer + Bounded Dual + Arakelov
Pairing)**: realizes `E₄` as an `ArakelovPairing` intersection degree generating series, verifies
exact weight-`4` Hecke transfer `T_2 Z₄ = 9 • Z₄` and Möbius deconvolution collapse `240 m^3`, and
certifies bounded linear functional compatibility on `M_4(SL(2, ℤ))`. -/
theorem sl2z_weight_four_eisenstein_arakelov_bounded_dual_realization :
    ∃ (Z₄ : ℕ → ℂ) (_ : IsModularCycleGeneratingSeries 𝒮ℒ 4 1 Z₄)
      (P : ArakelovPairing ℝ ℝ) (D : ℕ → ArithmeticDivisor ℝ ℝ) (D₀ : ArithmeticDivisor ℝ ℝ),
      (∀ m, arakelovCycleDeg P D D₀ m = Z₄ m) ∧
      heckeCycleSeries 2 4 (1 : ℕ →* ℂ) Z₄ = (9 : ℂ) • Z₄ ∧
      (∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m = 240 * (m : ℂ) ^ 3) ∧
      ∃ (I : Finset ℕ) (hbij : Function.Bijective
          (qEvalOnFinset one_pos one_mem_strictPeriods_SL 4
            (⊤ : Submodule ℂ (ModularForm 𝒮ℒ 4)) I)),
        I.card = 1 ∧
        (∀ m : ℕ, dualToCycleLift one_pos one_mem_strictPeriods_SL
          (modularNormedEquiv one_pos one_mem_strictPeriods_SL
            (⊤ : Submodule ℂ (ModularForm 𝒮ℒ 4)) I hbij) hbij Z₄
          (qCoeffCLM one_pos one_mem_strictPeriods_SL
            (modularNormedEquiv one_pos one_mem_strictPeriods_SL
              (⊤ : Submodule ℂ (ModularForm 𝒮ℒ 4)) I hbij) m) = Z₄ m) := by
  let Z₄ : ℕ → ℂ := fun m ↦ (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff m
  have hZ₄ : IsModularCycleGeneratingSeries 𝒮ℒ 4 1 Z₄ := fun ℓ ↦ ⟨ℓ 1 • ModularForm.E₄, fun m ↦ by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, show ℓ (Z₄ m) = Z₄ m * ℓ 1 by
        simpa [smul_eq_mul] using ℓ.map_smul (Z₄ m) (1 : ℂ), mul_comm]⟩
  let P : ArakelovPairing ℝ ℝ :=
    { finPair := AddMonoidHom.mul
      finPair_symm := mul_comm
      archPair := AddMonoidHom.mul
      archPair_symm := mul_comm
      genDeg := AddMonoidHom.id ℝ }
  let D : ℕ → ArithmeticDivisor ℝ ℝ := fun m ↦
    ArithmeticDivisor.ofFin
      (if m = 0 then (1 : ℝ) else 240 * ((ArithmeticFunction.sigma 3 m : ℕ) : ℝ))
  let D₀ : ArithmeticDivisor ℝ ℝ := ArithmeticDivisor.ofFin 1
  have hAr : ∀ m : ℕ, arakelovCycleDeg P D D₀ m = Z₄ m := fun m ↦ by
    change ((P.finPair (D m).finDiv D₀.finDiv +
      P.archPair (D m).archGreen D₀.archGreen : ℝ) : ℂ) = _
    simp only [P, D, D₀, ArithmeticDivisor.ofFin_finDiv, ArithmeticDivisor.ofFin_archGreen,
      AddMonoidHom.mul_apply, mul_one, mul_zero, add_zero, Z₄, E4_qExpansion_eq_eisenstein]
    rcases m with _ | m
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, eisensteinDivisorSum_one_left, MonoidHom.one_apply,
        one_mul, ArithmeticFunction.sigma_apply, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Nat.cast_sum, Nat.cast_pow, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hT2 : heckeCycleSeries 2 4 (1 : ℕ →* ℂ) Z₄ = (9 : ℂ) • Z₄ := funext fun m ↦ by
    have h1 := eisenstein_hecke_eigenform_and_weight_sharpness.1 m
    rw [heckeOpPrime_apply (by decide : 1 ≤ 4)] at h1
    simpa [heckeCycleSeries, Z₄, Pi.smul_apply, smul_eq_mul] using h1
  have hmob : ∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m = 240 * (m : ℂ) ^ 3 := fun m hm ↦ by
    have hcongr : mobiusCycleDeconv (1 : ℕ →* ℂ) Z₄ m =
        mobiusCycleDeconv (1 : ℕ →* ℂ) ((240 : ℂ) • eisensteinDivisorSum 1 1 3) m := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hq : m / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)).ne'
      simp only [Z₄, E4_qExpansion_eq_eisenstein, hq, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    rw [hcongr, mobiusCycleDeconv_smul, mobiusCycleDeconv_eisensteinDivisorSum 1 1 3 hm,
      MonoidHom.one_apply, one_mul, smul_eq_mul]
  let M : Submodule ℂ (ModularForm 𝒮ℒ 4) := ⊤
  obtain ⟨I, hI_card, hbij⟩ :=
    exists_finite_qCoeff_equiv_of_finiteDimensional one_pos one_mem_strictPeriods_SL M
  have hfin1 : Module.finrank ℂ M = 1 := by
    rw [finrank_top]
    exact Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one
  have hcomp := bounded_dual_cycle_compatibility one_pos one_mem_strictPeriods_SL
    (modularNormedEquiv one_pos one_mem_strictPeriods_SL M I hbij) hbij hZ₄
    (fun _ ↦ Submodule.mem_top)
  exact ⟨Z₄, hZ₄, P, D, D₀, hAr, hT2, hmob, I, hbij, hI_card.trans hfin1, hcomp.2.1⟩
/-- **Closed `0`-Binder Level-`2` (`Γ₀(2)`) Weight-`6` `2`-Dimensional Realization**: constructs a
genuine `2`-dimensional `ℂ × ℂ`-valued Eisenstein cycle generating series in
`gamma0EisensteinSubspace 2 6` spanned by `raisedE6 2 1` and `raisedE6 2 2`, verifying exact
Fourier values `Z 0 = (1, 1), Z 1 = (-504, 0), Z 2 = (-16632, -504)`, `finrank = 2`, and exact
bounded dual compatibility on `gamma0EisensteinSubspace 2 6`. -/
theorem gamma0_two_weight_six_eisenstein_cycle_realization :
    let Γ₂ := (CongruenceSubgroup.Gamma0 2).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    let M₂ := gamma0EisensteinSubspace 2 6 (by norm_num)
    ∃ (Z : ℕ → ℂ × ℂ) (hZ : IsModularCycleGeneratingSeries Γ₂ 6 1 Z)
      (hmem : ∀ ℓ : (ℂ × ℂ) →ₗ[ℂ] ℂ,
        cycleModularFormLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) hZ ℓ ∈ M₂),
      Z 0 = (1, 1) ∧ Z 1 = (-504, 0) ∧ Z 2 = (-16632, -504) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range Z)) = 2 ∧
      ∃ (I : Finset ℕ) (hbij : Function.Bijective
          (qEvalOnFinset one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) 6 M₂ I)),
        I.card = 2 ∧
        ∀ (ℓ : (ℂ × ℂ) →ₗ[ℂ] ℂ)
          (Λ : ModularNormedCarrier one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) M₂ I hbij
            →L[ℂ] ℂ),
          ℓ (dualToCycleLift one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
            (modularNormedEquiv one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) M₂ I hbij)
            hbij Z Λ) =
            Λ ⟨⟨cycleModularFormLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2) hZ ℓ,
              hmem ℓ⟩⟩ := by
  intro Γ₂ M₂
  have h1dvd : (1 : ℕ) ∣ 2 := one_dvd 2
  have h2dvd : (2 : ℕ) ∣ 2 := dvd_refl 2
  let f₁ : ModularForm Γ₂ 6 := ModularForm.raisedE6 2 1 h1dvd
  let f₂ : ModularForm Γ₂ 6 := ModularForm.raisedE6 2 2 h2dvd
  have hf₁_mem : f₁ ∈ M₂ := ModularForm.raisedE6_mem_gamma0EisensteinSubspace 2 1 h1dvd
  have hf₂_mem : f₂ ∈ M₂ := ModularForm.raisedE6_mem_gamma0EisensteinSubspace 2 2 h2dvd
  let Z : ℕ → ℂ × ℂ := fun m ↦
    ((UpperHalfPlane.qExpansion 1 f₁).coeff m, (UpperHalfPlane.qExpansion 1 f₂).coeff m)
  have hΓ₂ := TauCeti.one_mem_strictPeriods_Gamma0_map 2
  have hZ : IsModularCycleGeneratingSeries Γ₂ 6 1 Z := fun ℓ ↦ by
    refine ⟨ℓ (1, 0) • f₁ + ℓ (0, 1) • f₂, fun m ↦ ?_⟩
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓ₂, map_add,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ₂, PowerSeries.coeff_smul,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ₂, PowerSeries.coeff_smul]
    have hsplit : Z m = (UpperHalfPlane.qExpansion 1 f₁).coeff m • ((1 : ℂ), (0 : ℂ)) +
        (UpperHalfPlane.qExpansion 1 f₂).coeff m • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp [Z]
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hmem : ∀ ℓ : (ℂ × ℂ) →ₗ[ℂ] ℂ,
      cycleModularFormLinearMap one_pos hΓ₂ hZ ℓ ∈ M₂ := fun ℓ ↦ by
    have heq : ℓ (1, 0) • f₁ + ℓ (0, 1) • f₂ = cycleModularFormLinearMap one_pos hΓ₂ hZ ℓ :=
      (eq_cycleModularFormLinearMap_iff one_pos hΓ₂ hZ ℓ _).mpr fun m ↦ by
        rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos hΓ₂, map_add,
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ₂, PowerSeries.coeff_smul,
          FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ₂, PowerSeries.coeff_smul]
        have hsplit : Z m = (UpperHalfPlane.qExpansion 1 f₁).coeff m • ((1 : ℂ), (0 : ℂ)) +
            (UpperHalfPlane.qExpansion 1 f₂).coeff m • ((0 : ℂ), (1 : ℂ)) := by
          ext <;> simp [Z]
        rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        ring
    rw [← heq]
    exact M₂.add_mem (M₂.smul_mem _ hf₁_mem) (M₂.smul_mem _ hf₂_mem)
  have hf1_coeff : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₁).coeff n =
      if n = 0 then 1 else if (1 : ℕ) ∣ n then -504 * (ArithmeticFunction.sigma 5 (n / 1) : ℂ)
      else 0 := ModularForm.qExpansion_coeff_raisedE6 2 1 h1dvd
  have hf2_coeff : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f₂).coeff n =
      if n = 0 then 1 else if (2 : ℕ) ∣ n then -504 * (ArithmeticFunction.sigma 5 (n / 2) : ℂ)
      else 0 := ModularForm.qExpansion_coeff_raisedE6 2 2 h2dvd
  have hZ0 : Z 0 = (1, 1) := by ext <;> simp [Z, hf1_coeff, hf2_coeff]
  have hZ1 : Z 1 = (-504, 0) := by
    ext
    · simp [Z, hf1_coeff, ArithmeticFunction.sigma_one]
    · simp [Z, hf2_coeff]
  have hZ2 : Z 2 = (-16632, -504) := by
    have hsig2 : (ArithmeticFunction.sigma 5 2 : ℂ) = 33 := by
      simp only [ArithmeticFunction.sigma_apply, show (2 : ℕ).divisors = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num
    ext
    · simp only [Z, hf1_coeff, OfNat.ofNat_ne_zero, ↓reduceIte, one_dvd, Nat.div_one, hsig2]
      norm_num
    · simp only [Z, hf2_coeff, OfNat.ofNat_ne_zero, ↓reduceIte, dvd_refl,
        Nat.div_self zero_lt_two, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one]
  have hspan_top : Submodule.span ℂ (Set.range Z) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have h0mem : Z 0 ∈ Submodule.span ℂ (Set.range Z) := Submodule.subset_span ⟨0, rfl⟩
    have h1mem : Z 1 ∈ Submodule.span ℂ (Set.range Z) := Submodule.subset_span ⟨1, rfl⟩
    have hcomb : (a, b) = b • Z 0 + ((b - a) / 504) • Z 1 := by
      rw [hZ0, hZ1]; ext <;> simp
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0mem) (Submodule.smul_mem _ _ h1mem)
  have hfin_span : Module.finrank ℂ (Submodule.span ℂ (Set.range Z)) = 2 := by
    rw [hspan_top, finrank_top, Module.finrank_prod, Module.finrank_self]
  have htriv2 : ModularForm.IsTrivialCharLevel 2 := by
    rw [ModularForm.isTrivialCharLevel_iff_exists_pow_two_mul_squarefree]
    exact ⟨1, by decide, 1, odd_one, squarefree_one, by norm_num⟩
  have hfin_M2 : Module.finrank ℂ M₂ = 2 := by
    have hfr := ModularForm.finrank_gamma0EisensteinSubspace_of_isTrivialCharLevel 2 htriv2 6
      (by norm_num) (by decide)
    simpa [M₂, show (2 : ℕ).divisors = {1, 2} by decide] using hfr
  have hspan_eq := ModularForm.span_raisedE6_eq_gamma0EisensteinSubspace 2 htriv2
  have _instFinM2 : FiniteDimensional ℂ M₂ := by
    rw [show M₂ = Submodule.span ℂ (Set.range fun t : (2 : ℕ).divisors ↦
      let _ : NeZero t.1 := ⟨(Nat.pos_of_mem_divisors t.2).ne'⟩
      ModularForm.raisedE6 2 t.1 (Nat.dvd_of_mem_divisors t.2)) from hspan_eq.symm]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨I, hI_card, hbij⟩ := exists_finite_qCoeff_equiv_of_finiteDimensional one_pos hΓ₂ M₂
  have hcomp := bounded_dual_cycle_compatibility one_pos hΓ₂
    (modularNormedEquiv one_pos hΓ₂ M₂ I hbij) hbij hZ hmem
  exact ⟨Z, hZ, hmem, hZ0, hZ1, hZ2, hfin_span, I, hbij, hI_card.trans hfin_M2, hcomp.1⟩
/-- **Closed `0`-Binder Non-Holomorphic Weight-`12` Realization & Modularity Selectivity
Sharpness**: combines the non-holomorphic `c₁ = 1` weight-`12` BHKRY realization (`E'₁₂ + Δ`,
`¬ MDiff`) with the sharpness refutation that `δ₂(m) = if m = 2 then 1 else 0` is NOT modular of
weight `4` on `SL(2, ℤ)`. -/
theorem nonholomorphic_weight_twelve_and_sharpness_realization :
    (∃ (Z₁₂ : ℕ → ℂ) (Φ₁₂ E'₁₂ : NonHolomorphicBhkryForm 𝒮ℒ 12 1)
        (_ : IsNonHolomorphicBhkryGeneratingSeries 𝒮ℒ 12 1 (scalarArchFamily E'₁₂.archPart) Z₁₂),
      ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) ∧ Φ₁₂.archPart = E'₁₂.archPart ∧
      E'₁₂.archPart ≠ 0 ∧ (UpperHalfPlane.qExpansion 1 CuspForm.discriminant).coeff 1 = 1) ∧
      ¬ IsModularCycleGeneratingSeries 𝒮ℒ 4 1 (fun m : ℕ ↦ if m = 2 then (1 : ℂ) else 0) := by
  obtain ⟨_, ⟨Z₁₂, Φ₁₂, E'₁₂, hZ₁₂, hnot, _, harch, hne, _, _, _, _, hΔ1, _⟩⟩ :=
    exists_nonHolomorphic_bhkry_c1_one_sl2z
  refine ⟨⟨Z₁₂, Φ₁₂, E'₁₂, hZ₁₂, hnot, harch, hne, hΔ1⟩, fun hmod ↦ ?_⟩
  exact not_isNonHolomorphicBhkryGeneratingSeries_kronecker_delta_two_sl2z.1
    (hmod.toNonHolomorphicBhkry one_pos one_mem_strictPeriods_SL)
end ConcreteRealizations

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.BhkryModularityLift
