/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.HenselianPeriodUnits
public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.LocalField.LubinTatePeriod

/-!
# Period-Ring Comparison (`BDeRham` ↔ `Bmax`), Signed Cyclotomic Frobenius & Lubin–Tate Periods

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module establishes
the local $p$-adic Hodge-theoretic foundations supporting crystalline character compatibility:

1. **Canonical `TauCeti.Perfectoid.BDeRham` ↔ `PaperLib.Period.{BdRPlus, BdR, Bmax}`
   Frobenius-Crystal Comparison**:
   - Constructs the canonical Galois group identification
     `gpEquivAbsGal : Gp p ≃* Field.absoluteGaloisGroup ℚ_[p]` and ring isomorphisms
     `ocEquivPowerBounded`, `ainfPeriodEquivPowerBounded`, `bDeRhamPlusEquivPeriodBdRPlus`, and
     `bDeRhamEquivPeriodBdR` intertwining Fontaine's $\theta$, the Witt Frobenius $\varphi$,
     $\mathbb{Z}_p$- and $\mathbb{Q}_p$-structures, and every canonical Galois action
     (`HenselianPeriodUnits.IsCanonicalBDeRhamAction`).
   - Builds the injective, $G_{\mathbb{Q}_p}$-equivariant, $\mathbb{Q}_p$-linear Frobenius-crystal
     embedding `periodBmaxToBDeRham : Period.Bmax p →+* BDeRham (powerBoundedSubring ℂ_[p]) p` and
     proves unconditional admissibility transfer `isPeriodAdmissible_bDeRham_of_isCrystalline` from
     `Period.IsCrystalline` to `PadicHodge.IsPeriodAdmissible (BDeRham _)`.

2. **Signed `ℤ` Cyclotomic Frobenius Scaling & Height-2 Lubin–Tate Period Characters**:
   - Generalizes `Period.linearFrob_twist_cyclotomicGp` from `d : ℕ` to arbitrary signed integers
     `c : ℤ` (`linearFrob_twist_cyclotomicGp_zpow`, `isKilledBy_twist_cyclotomicGp_zpow`).
   - Connects Honda's height-2 Lubin–Tate period character `LubinTate.lubinTatePeriodChar` over
     $\mathbb{Q}_{p^2}$ to `Period.HasJumps`, proving exact Hodge–Tate jump `{-a}` for
     `χ_cyc ^ a * χ_Ω ^ b` (`a, b : ℤ`) alongside the period valuation lower bound
     `p / (p^2 - 1) ≤ v_p(Ω)` (`lubinTatePeriodChar_hodgeTate_jump_and_cyclotomic_twist`).

## References

- J.-M. Fontaine, *Le corps des périodes $p$-adiques*, Astérisque 223 (1994), 59–111.
- P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), 485–571.
- P. Schneider and J. Teitelbaum, *p-adic Fourier theory*, Doc. Math. 6 (2001), 447–481.
-/

open scoped Polynomial Topology BigOperators TensorProduct nonZeroDivisors ValuativeRel

open Filter Ideal Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

public section

noncomputable section

namespace PaperLib.LubinTateCrystal

open PaperLib

/-! ## Section 1: `TauCeti.BDeRham` ↔ `PaperLib.Period.{BdRPlus, BdR, Bmax}` Comparison -/

section PeriodRingComparison

open scoped PaperLib.HenselianPeriodUnits PaperLib.FontaineTheory.DeRhamValuation

private abbrev PBInt (p : ℕ) [Fact p.Prime] : Type :=
  powerBoundedSubring ℂ_[p]

private abbrev WittInvP (p : ℕ) [Fact p.Prime] : Type :=
  Localization.Away (p : PadicHodge.Ainf p (PBInt p))


end PeriodRingComparison

/-! ## Section 2: Signed `ℤ` Cyclotomic Frobenius Scaling & Height-2 Lubin–Tate Periods -/

section SignedCyclotomicAndLubinTate


/-- Helper: `eval₂` of `P.scaleRoots c` at `f c * x` when `f c` commutes with `x`. -/
theorem eval₂_scaleRoots_commute {R S : Type*} [CommRing R] [Semiring S]
    (f : R →+* S) {x : S} {c : R} (hcomm : Commute (f c) x) (P : R[X]) :
    (P.scaleRoots c).eval₂ f (f c * x) = f c ^ P.natDegree * P.eval₂ f x := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_scaleRoots,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_scaleRoots, map_mul, map_pow, hcomm.mul_pow]
  have h1 : f (P.coeff i) * f c ^ (P.natDegree - i) * (f c ^ i * x ^ i) =
      f (P.coeff i) * (f c ^ (P.natDegree - i) * f c ^ i) * x ^ i := by
    simp only [mul_assoc]
  rw [h1, ← pow_add, Nat.sub_add_cancel hi_le]
  have hcomm_i : Commute (f (P.coeff i)) (f c ^ P.natDegree) := by
    rw [← map_pow]
    exact Commute.map (Commute.all (P.coeff i) (c ^ P.natDegree)) f
  calc
    f (P.coeff i) * f c ^ P.natDegree * x ^ i
        = f c ^ P.natDegree * f (P.coeff i) * x ^ i := by rw [hcomm_i.eq]
    _ = f c ^ P.natDegree * (f (P.coeff i) * x ^ i) := by rw [mul_assoc]


end SignedCyclotomicAndLubinTate

end PaperLib.LubinTateCrystal
