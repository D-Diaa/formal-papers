/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.LowDimTopology.Heegaard.SpincGrading.Basic
public import TauCeti.LowDimTopology.Heegaard.Admissibility
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram
public import TauCeti.LowDimTopology.Heegaard.RelativeGrading
public import TauCeti.LowDimTopology.Heegaard.StrongAdmissibility

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.LowDimTopology.Heegaard.SpincGrading.MaslovIntegrality
import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-!
# Ozsváth–Szabó Heegaard Floer Complexes, Exact Sequences, and Surgery Triangle

Ozsváth–Szabó Heegaard Floer package for closed oriented 3-manifolds on
`TauCeti.HeegaardRegionSystem` and Mathlib `ChainComplex` / `CochainComplex` over `ZMod 2`:
1. Basepoint-filtered domains (`floerDomains`), admissibility finiteness, `floerCoefficient`,
   `SpincGenerator`, and vanishing on `lensSpace`.
2. Differentials (`cfInfinityDiff`, `cfMinusDiff`, `cfPlusDiff`, `cfHatDiff`), graded submodules,
   `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ` complexes, and `spincCFPlus`.
3. `U`-action and short exact sequences `0 → CF^- → CF^∞ → CF^+ → 0` and
   `0 → CF^hat → CF^+ →[U] CF^+[2] → 0` with homology exact sequences.
4. `IsTowerGrading`, `isTowerGrading_sphereThree_iff` (`d(S³) = 0`), `finrank_hfHat_lensSpace`,
   and `finrank_spinc_hfHat_lensSpace`.
5. Mapping cone comparison (`coneComparisonMap`), `surgeryConnectingMap`, and
   `surgery_exact_triangle` via `CochainComplex.mappingCone` and `HomotopyCategory.homologyFunctor`.

All results hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, doi:10.4007/annals.2004.159.1027.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and three-manifold invariants: Properties and
  applications*, Ann. of Math. **159** (2004), 1159–1245, doi:10.4007/annals.2004.159.1159.
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. **173** (2003), 179–261,
  doi:10.1016/s0001-8708(02)00030-0.
-/

public section

namespace PaperLib.LowDimTopology.Heegaard.OzsvathSzaboThreeManifold

open CategoryTheory Limits TauCeti TauCeti.HeegaardRegionSystem
open scoped BigOperators

universe u

/-! ## Section 1: Basepoint-Filtered Whitney Domains and Admissibility -/

section RegionDomains

variable {n : ℕ} {Point Region Basepoint : Type*}

/-- Nonnegative Whitney disk domains from `x` to `y` on a pointed Heegaard region system `H` with
Maslov index `1` and basepoint multiplicity `m : ℕ` at every basepoint. -/
@[expose] def floerDomains (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (x y : H.Generator) (m : ℕ) : Set (Region → ℤ) :=
  {D | H.IsDomainBetween x y D ∧ (∀ z : Basepoint, D (H.basepoint z) = (m : ℤ)) ∧
    0 ≤ D ∧ H.maslovIndex χ x y D = 1}

/-- Membership characterization for `floerDomains`. -/
lemma mem_floerDomains_iff (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    {χ : Region → ℤ} {x y : H.Generator} {m : ℕ} {D : Region → ℤ} :
    D ∈ floerDomains H χ x y m ↔
      H.IsDomainBetween x y D ∧ (∀ z : Basepoint, D (H.basepoint z) = (m : ℤ)) ∧
        0 ≤ D ∧ H.maslovIndex χ x y D = 1 := Iff.rfl

/-- At basepoint multiplicity `m = 0`, `floerDomains` agrees identically with `H.hatDomains`. -/
@[simp] lemma floerDomains_zero_eq_hatDomains (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) (x y : H.Generator) :
    floerDomains H χ x y 0 = H.hatDomains χ x y := by
  ext D; simp [floerDomains, H.mem_hatDomains_iff]

/-- Under weak admissibility, the set of Maslov-index-`1` domains of fixed basepoint multiplicity
`m` between two generators is finite. -/
theorem finite_floerDomains_of_weaklyAdmissible
    {H : HeegaardRegionSystem n Point Region Basepoint}
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (hW : H.WeaklyAdmissible) (χ : Region → ℤ) (x y : H.Generator) (m : ℕ) :
    (floerDomains H χ x y m).Finite :=
  (hW.finite_setOf_isDomainBetween_basepoint_eq_nonneg x y (fun _ => (m : ℤ))).subset
    fun _ hD => ⟨hD.1, hD.2.1, hD.2.2.1⟩

/-- Under strong admissibility on a singly pointed diagram with Euler-normalized `χ`, only finitely
many basepoint multiplicities `m : ℕ` support a Maslov-index-`1` nonnegative domain from `x` to
`y`. -/
theorem finite_floerDomainMultiplicities_of_stronglyAdmissible
    {H : HeegaardRegionSystem n Point Region Basepoint}
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Subsingleton Basepoint] [Nonempty Basepoint] {χ : Region → ℤ} {y : H.Generator}
    (hχ : ∑ r : Region, χ r - (Fintype.card Point : ℤ) = 2 - 2 * (n : ℤ))
    (hS : H.StronglyAdmissible χ y) (x : H.Generator) :
    {m : ℕ | (floerDomains H χ x y m).Nonempty}.Finite := by
  obtain ⟨z⟩ := ‹Nonempty Basepoint›
  refine ((hS.finite_setOf_isDomainBetween_nonneg_index hχ x 1).image
    (fun D => (D (H.basepoint z)).toNat)).subset ?_
  rintro m ⟨D, hD⟩
  exact ⟨D, ⟨hD.1, hD.2.2.1, hD.2.2.2⟩, by dsimp only; rw [hD.2.1 z]; exact Int.toNat_natCast m⟩

/-- Modulo-`2` count of Maslov-index-`1` domains of basepoint multiplicity `m` from `x` to `y`. -/
@[expose] noncomputable def floerCoefficient (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (x y : H.Generator) (m : ℕ) : ZMod 2 :=
  ((floerDomains H χ x y m).ncard : ZMod 2)

/-- At `m = 0`, `floerCoefficient` coincides with `H.hatCoefficient`. -/
@[simp] lemma floerCoefficient_zero_eq_hatCoefficient
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region] (χ : Region → ℤ) (x y : H.Generator) :
    floerCoefficient H χ x y 0 = H.hatCoefficient χ x y := by
  simp [floerCoefficient, H.hatCoefficient_def]

/-- A nonzero `floerCoefficient` forces both generators into the same `Spin^c` equivalence
class. -/
theorem floerCoefficient_ne_zero_imp_sameSpinc {H : HeegaardRegionSystem n Point Region Basepoint}
    [Fintype Point] [DecidableEq Region] [Fintype Region] {χ : Region → ℤ} {x y : H.Generator}
    {m : ℕ} (h : floerCoefficient H χ x y m ≠ 0) : H.SameSpinc x y := by
  unfold floerCoefficient at h
  obtain ⟨D, hD⟩ := Set.nonempty_of_ncard_ne_zero fun hc => h (by rw [hc, Nat.cast_zero])
  exact H.sameSpinc_iff_exists_isDomainBetween.mpr ⟨D, hD.1⟩

/-- When periodic Maslov indices vanish on a singly pointed diagram, a nonzero `floerCoefficient`
at multiplicity `m` enforces the rational Maslov grading shift `gr(x, y) = 1 - 2m`. -/
theorem floerCoefficient_ne_zero_imp_relativeGrading
    {H : HeegaardRegionSystem n Point Region Basepoint}
    [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] [Unique Basepoint]
    {χ : Region → ℤ}
    (hself : ∀ (w : H.Generator) (E : Region → ℤ), H.IsDomainBetween w w E →
      (H.maslovIndex χ w w) E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ w)
    {x y : H.Generator} (hP : ∀ P ∈ H.periodicDomains, (H.maslovIndex χ x x) P = 0)
    {m : ℕ} (h : floerCoefficient H χ x y m ≠ 0) :
    H.relativeGrading χ x y = 1 - 2 * (m : ℚ) := by
  unfold floerCoefficient at h
  obtain ⟨D, hD⟩ := Set.nonempty_of_ncard_ne_zero fun hc => h (by rw [hc, Nat.cast_zero])
  have hsum : ∑ z : Basepoint, (D (H.basepoint z) : ℚ) = (m : ℚ) := by simp [hD.2.1]
  rw [hD.1.relativeGrading_eq hself hP, hD.2.2.2, hsum]

/-- The subtype of generators lying in a fixed combinatorial `Spin^c` class `s`. -/
@[expose] def SpincGenerator (H : HeegaardRegionSystem n Point Region Basepoint)
    (s : H.SpincQuotient) : Type _ :=
  {x : H.Generator // H.spincMk x = s}

noncomputable instance instFintypeSpincGenerator
    (H : HeegaardRegionSystem n Point Region Basepoint) (s : H.SpincQuotient) :
    Fintype (SpincGenerator H s) :=
  let _ := Classical.decEq H.SpincQuotient
  inferInstanceAs (Fintype {x : H.Generator // H.spincMk x = s})

instance instDecidableEqSpincGenerator [DecidableEq Point]
    (H : HeegaardRegionSystem n Point Region Basepoint) (s : H.SpincQuotient) :
    DecidableEq (SpincGenerator H s) :=
  inferInstanceAs (DecidableEq {x : H.Generator // H.spincMk x = s})

/-- Combinatorial Floer coefficient restricted to a `Spin^c` class `s`. -/
@[expose] noncomputable def spincFloerCoefficient
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (s : H.SpincQuotient) (x y : SpincGenerator H s) (m : ℕ) : ZMod 2 :=
  floerCoefficient H χ x.1 y.1 m

section LensSpaceDomains

/-- Every generator of `lensSpace p q r` is strongly admissible for `χ = 1`. -/
theorem stronglyAdmissible_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p)
    (x : (lensSpace p q r).Generator) : (lensSpace p q r).StronglyAdmissible 1 x := by
  rw [stronglyAdmissible_iff]; intro P hP hne _
  rw [periodicDomains_lensSpace] at hP; exact absurd hP hne

/-- On the canonical genus-one lens-space Heegaard diagram `lensSpace p q r` with `χ = 1`, no
Maslov-index-`1` nonnegative domains exist at any basepoint multiplicity `m : ℕ`. -/
theorem floerDomains_lensSpace_eq_empty (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p)
    (x y : (lensSpace p q r).Generator) (m : ℕ) : floerDomains (lensSpace p q r) 1 x y m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro D hD
  obtain rfl : x = y :=
    (exists_isDomainBetween_lensSpace_iff (p := p) (q := q) (r := r)).mp ⟨D, hD.1⟩
  have hper : D - D ((lensSpace p q r).basepoint ()) • (1 : ZMod p → ℤ) ∈
      (lensSpace p q r).periodicDomains :=
    ((lensSpace p q r).isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains ()).mp hD.1
  rw [periodicDomains_lensSpace, AddSubgroup.mem_bot, sub_eq_zero, hD.2.1 ()] at hper
  have hmaslov_one : ((lensSpace p q r).maslovIndex 1 x x) 1 = 2 := by
    rw [maslovIndex_apply, eulerMeasure_one, generatorPointMeasure_one]; simp [ZMod.card p]; ring
  have hmaslov_D : ((lensSpace p q r).maslovIndex 1 x x) D = 2 * (m : ℚ) := by
    rw [hper, map_zsmul, hmaslov_one, zsmul_eq_mul]; push_cast; ring
  have hm_int : 2 * (m : ℤ) = 1 :=
    Int.cast_injective (α := ℚ) (by push_cast; exact hmaslov_D.symm.trans hD.2.2.2)
  omega

/-- Every combinatorial Floer differential coefficient on `lensSpace p q r` with `χ = 1`
vanishes identically. -/
@[simp] theorem floerCoefficient_lensSpace_eq_zero (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (x y : (lensSpace p q r).Generator) (m : ℕ) :
    floerCoefficient (lensSpace p q r) 1 x y m = 0 := by
  simp [floerCoefficient, floerDomains_lensSpace_eq_empty]

end LensSpaceDomains

end RegionDomains

/-! ## Section 2: Graded Ozsváth–Szabó Floer Chain Complexes via `ChainComplex` -/

section FloerComplexes

/-- Finite support of the `n`-indexed differential coefficients from `x` to `y`. -/
noncomputable def supportFinset {G : Type u} (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) (x y : G) : Finset ℕ :=
  (hfin x y).toFinset

@[simp]
lemma mem_supportFinset {G : Type u} (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) (x y : G) (n : ℕ) :
    n ∈ supportFinset coeff hfin x y ↔ coeff x y n ≠ 0 := by
  simp [supportFinset]

/-- The `CF^∞` differential on `(G × ℤ) →₀ ZMod 2`, sending `[x, i]` to
`∑_{y, n ≥ 0} coeff x y n • [y, i - n]`. -/
noncomputable def cfInfinityDiff {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    ((G × ℤ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℤ) →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun p =>
    LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (∑ y : G, ∑ n ∈ supportFinset coeff hfin p.1 y,
        Finsupp.single (y, p.2 - (n : ℤ)) (coeff p.1 y n))

/-- Basis evaluation of `cfInfinityDiff` on a single generator `[x, i]`. -/
@[simp] lemma cfInfinityDiff_single {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) (x : G) (i : ℤ) (r : ZMod 2) :
    cfInfinityDiff coeff hfin (Finsupp.single (x, i) r) =
      r • ∑ y : G, ∑ n ∈ supportFinset coeff hfin x y,
        Finsupp.single (y, i - (n : ℤ)) (coeff x y n) := by
  simp [cfInfinityDiff]

/-- Square-zero property `(∂^∞)² = 0` from the Floer boundary-degeneration convolution identity. -/
theorem cfInfinityDiff_comp_self {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (cfInfinityDiff coeff hfin).comp (cfInfinityDiff coeff hfin) = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro ⟨x, i⟩; apply LinearMap.ext_ring; ext ⟨z, j⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, Finsupp.zero_apply,
    cfInfinityDiff, Finsupp.lsum_single, map_sum, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  have hre : (∑ y : G, ∑ n ∈ supportFinset coeff hfin x y,
      coeff x y n * ∑ w : G, ∑ k ∈ supportFinset coeff hfin y w,
        if (w, i - (n : ℤ) - (k : ℤ)) = (z, j) then coeff y w k else 0) =
      ∑ y : G, ∑ n ∈ supportFinset coeff hfin x y, coeff x y n *
        ∑ k ∈ supportFinset coeff hfin y z, if i - (n : ℤ) - (k : ℤ) = j then coeff y z k else 0 :=
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ => congrArg _ (by
      rw [Finset.sum_eq_single z]
      · exact Finset.sum_congr rfl fun k _ => by simp
      · exact fun w _ hw => Finset.sum_eq_zero fun k _ => by simp [hw]
      · exact fun hz => absurd (Finset.mem_univ z) hz)
  rw [hre]; by_cases hji : j ≤ i
  · set m : ℕ := (i - j).toNat
    have hm : (m : ℤ) = i - j := Int.toNat_of_nonneg (sub_nonneg.mpr hji)
    have hsum : ∀ y : G, (∑ n ∈ supportFinset coeff hfin x y, coeff x y n *
        ∑ k ∈ supportFinset coeff hfin y z, if i - (n : ℤ) - (k : ℤ) = j then coeff y z k else 0) =
        ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n) := fun y => by
      have hinner : ∀ n : ℕ, (∑ k ∈ supportFinset coeff hfin y z,
          if i - (n : ℤ) - (k : ℤ) = j then coeff y z k else 0) =
          if n ∈ Finset.range (m + 1) then coeff y z (m - n) else 0 := fun n => by
        by_cases hn : n ∈ Finset.range (m + 1)
        · have hle : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [ite_eq_left hn]
          simp_rw [show ∀ k : ℕ, (i - (n : ℤ) - (k : ℤ) = j) ↔ k = m - n from fun k => by omega,
            Finset.sum_ite_eq']
          split_ifs with hmem
          · rfl
          · exact (not_not.mp ((mem_supportFinset coeff hfin y z (m - n)).not.mp hmem)).symm
        · have hgt : m < n :=
            Nat.lt_of_not_ge fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
          rw [ite_eq_right hn]; exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right]; omega
      simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_mem]
      refine Finset.sum_subset Finset.inter_subset_right fun n hn hnot => ?_
      rw [not_not.mp ((mem_supportFinset coeff hfin x y n).not.mp
        fun h => hnot (Finset.mem_inter.mpr ⟨h, hn⟩)), zero_mul]
    rw [Finset.sum_congr rfl fun y _ => hsum y]; exact hdsq x z m
  · exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun n _ => by
      rw [Finset.sum_eq_zero fun k _ => by rw [ite_eq_right]; omega, mul_zero]

/-- The `CF^-` differential on `(G × ℕ) →₀ ZMod 2`, where `(x, k)` represents `[x, -1 - k]`. -/
noncomputable def cfMinusDiff {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    ((G × ℕ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun p => LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
    (∑ y : G, ∑ n ∈ supportFinset coeff hfin p.1 y, Finsupp.single (y, p.2 + n) (coeff p.1 y n))

/-- Basis evaluation of `cfMinusDiff` on a single generator `(x, k)`. -/
@[simp] lemma cfMinusDiff_single {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) (x : G) (k : ℕ) (r : ZMod 2) :
    cfMinusDiff coeff hfin (Finsupp.single (x, k) r) =
      r • ∑ y : G, ∑ n ∈ supportFinset coeff hfin x y, Finsupp.single (y, k + n) (coeff x y n) := by
  simp [cfMinusDiff]

/-- Square-zero property `(∂^-)² = 0` from the Floer boundary-degeneration convolution identity. -/
theorem cfMinusDiff_comp_self {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (cfMinusDiff coeff hfin).comp (cfMinusDiff coeff hfin) = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro ⟨x, k⟩; apply LinearMap.ext_ring; apply Finsupp.ext; intro ⟨z, l⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply, Finsupp.lsingle_apply,
    cfMinusDiff, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    map_sum, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    Prod.mk.injEq]
  have hsum_z : ∀ (y : G) (n : ℕ), (∑ z' : G, ∑ n' ∈ supportFinset coeff hfin y z',
      if z' = z ∧ k + n + n' = l then coeff y z' n' else 0) =
      ∑ n' ∈ supportFinset coeff hfin y z, if k + n + n' = l then coeff y z n' else 0 := by
    intro y n; rw [Finset.sum_eq_single z]
    · simp
    · exact fun z' _ hz' => by simp [hz']
    · exact fun hz => absurd (Finset.mem_univ z) hz
  simp_rw [hsum_z]; by_cases hkl : k ≤ l
  · have hn' : ∀ (y : G) (n : ℕ),
        (∑ n' ∈ supportFinset coeff hfin y z, if k + n + n' = l then coeff y z n' else 0) =
          if n ≤ l - k then coeff y z (l - k - n) else 0 := fun y n => by
      split_ifs with hle
      · simp_rw [show ∀ n' : ℕ, (k + n + n' = l) ↔ n' = l - k - n from fun n' => by omega,
          Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · rw [mem_supportFinset, not_not] at hmem; exact hmem.symm
      · exact Finset.sum_eq_zero fun n' _ => by rw [ite_eq_right]; omega
    simp_rw [hn', mul_ite, mul_zero]
    have hinner : ∀ y : G, (∑ n ∈ supportFinset coeff hfin x y,
        if n ≤ l - k then coeff x y n * coeff y z (l - k - n) else 0) =
        ∑ n ∈ Finset.range (l - k + 1), coeff x y n * coeff y z (l - k - n) := fun y => by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (fun n hn =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hn).2)) fun n hn hnot => ?_
      simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.mem_filter, not_and] at hn hnot
      simp [not_not.mp ((mem_supportFinset coeff hfin x y n).not.mp fun h => hnot h hn)]
    simp_rw [hinner]; exact hdsq x z (l - k)
  · exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun n _ => by
      rw [Finset.sum_eq_zero fun n' _ => ite_eq_right (by omega), mul_zero]

/-- The `CF^+` differential on `(G × ℕ) →₀ ZMod 2`, where `(x, k)` represents `[x, k]` with
`k ≥ 0`. -/
noncomputable def cfPlusDiff {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2) :
    ((G × ℕ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun p => LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
    (∑ y : G, ∑ n ∈ Finset.range (p.2 + 1), Finsupp.single (y, p.2 - n) (coeff p.1 y n))

/-- Basis evaluation of `cfPlusDiff` on a single generator `[x, k]`. -/
@[simp] lemma cfPlusDiff_single {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (x : G) (k : ℕ) (r : ZMod 2) :
    cfPlusDiff coeff (Finsupp.single (x, k) r) =
      r • ∑ y : G, ∑ n ∈ Finset.range (k + 1), Finsupp.single (y, k - n) (coeff x y n) := by
  simp [cfPlusDiff]

/-- Square-zero property `(∂^+)² = 0` from the Floer boundary-degeneration convolution identity. -/
theorem cfPlusDiff_comp_self {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (cfPlusDiff coeff).comp (cfPlusDiff coeff) = 0 := by
  classical
  apply Finsupp.lhom_ext'; rintro ⟨x, k⟩; apply LinearMap.ext_ring; ext ⟨z, j⟩
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, Finsupp.zero_apply,
    cfPlusDiff, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    map_sum, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases hjk : j ≤ k
  · have hsub : ∀ y : G, (∑ n ∈ Finset.range (k + 1), coeff x y n * ∑ z' : G,
        ∑ n' ∈ Finset.range (k - n + 1), if (z', k - n - n') = (z, j) then coeff y z' n' else 0) =
        ∑ n ∈ Finset.range (k - j + 1), coeff x y n * coeff y z (k - j - n) := fun y => by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k - j + 1 ≤ k + 1))]
      · refine Finset.sum_congr rfl fun n hn => ?_; rw [Finset.mem_range] at hn; congr 1
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single (k - j - n)]
          · simp only [show k - n - (k - j - n) = j by omega, ↓reduceIte]
          · intro n' hn' _; rw [Finset.mem_range] at hn'
            simp only [Prod.mk.injEq, true_and, ite_eq_right_iff]; intro h; omega
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · intro z' _ hne; exact Finset.sum_eq_zero fun n' _ => by simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ z) hmem
      · intro n hn hnot; rw [Finset.mem_range] at hn hnot
        rw [Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun n' _ => by
          simp only [Prod.mk.injEq, ite_eq_right_iff]; intro ⟨_, h⟩; omega, mul_zero]
    simp_rw [hsub]; exact hdsq x z (k - j)
  · exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun n _ => by
      rw [Finset.sum_eq_zero fun z' _ => Finset.sum_eq_zero fun n' _ => by
        simp only [Prod.mk.injEq, ite_eq_right_iff]; intro ⟨_, h⟩; omega, mul_zero]

/-- The `CF^hat` differential on `G →₀ ZMod 2`, counting only `n_z = 0` disks. -/
noncomputable def cfHatDiff {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2) :
    (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun x => LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
    (∑ y : G, Finsupp.single y (coeff x y 0))

/-- Basis evaluation of `cfHatDiff` on a single generator `x`. -/
@[simp] lemma cfHatDiff_single {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (x : G) (r : ZMod 2) :
    cfHatDiff coeff (Finsupp.single x r) = r • ∑ y : G, Finsupp.single y (coeff x y 0) := by
  simp [cfHatDiff]

/-- Square-zero property `(∂^hat)² = 0` from the `m = 0` Floer convolution identity. -/
theorem cfHatDiff_comp_self {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (cfHatDiff coeff).comp (cfHatDiff coeff) = 0 := by
  classical
  apply Finsupp.lhom_ext'; intro x; apply LinearMap.ext_ring; ext z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, cfHatDiff,
    Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum,
    Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  simpa using hdsq x z 0

/-! ### Homogeneous Maslov-degree submodules and `ChainComplex (ModuleCat (ZMod 2)) ℤ` -/

/-- Maslov-degree-`k` homogeneous submodule of `CF^∞`. -/
noncomputable def cfInfinitySubmodule {G : Type u} (gr : G → ℤ) (k : ℤ) :
    Submodule (ZMod 2) ((G × ℤ) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {p : G × ℤ | gr p.1 + 2 * p.2 = k}

/-- Maslov-degree-`k` homogeneous submodule of `CF^-`. -/
noncomputable def cfMinusSubmodule {G : Type u} (gr : G → ℤ) (k : ℤ) :
    Submodule (ZMod 2) ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {p : G × ℕ | gr p.1 - 2 * ((p.2 : ℤ) + 1) = k}

/-- Maslov-degree-`k` homogeneous submodule of `CF^+`. -/
noncomputable def cfPlusSubmodule {G : Type u} (gr : G → ℤ) (k : ℤ) :
    Submodule (ZMod 2) ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {p : G × ℕ | gr p.1 + 2 * (p.2 : ℤ) = k}

/-- Maslov-degree-`k` homogeneous submodule of `CF^hat`. -/
noncomputable def cfHatSubmodule {G : Type u} (gr : G → ℤ) (k : ℤ) :
    Submodule (ZMod 2) (G →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {x : G | gr x = k}

lemma mem_cfInfinitySubmodule_iff {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℤ) →₀ ZMod 2} :
    c ∈ cfInfinitySubmodule gr k ↔ ∀ p ∈ c.support, gr p.1 + 2 * p.2 = k := by
  simp [cfInfinitySubmodule, Finsupp.mem_supported, Set.subset_def]

lemma mem_cfMinusSubmodule_iff {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℕ) →₀ ZMod 2} :
    c ∈ cfMinusSubmodule gr k ↔ ∀ p ∈ c.support, gr p.1 - 2 * ((p.2 : ℤ) + 1) = k := by
  simp [cfMinusSubmodule, Finsupp.mem_supported, Set.subset_def]

lemma mem_cfPlusSubmodule_iff {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℕ) →₀ ZMod 2} :
    c ∈ cfPlusSubmodule gr k ↔ ∀ p ∈ c.support, gr p.1 + 2 * (p.2 : ℤ) = k := by
  simp [cfPlusSubmodule, Finsupp.mem_supported, Set.subset_def]

lemma mem_cfHatSubmodule_iff {G : Type u} {gr : G → ℤ} {k : ℤ} {c : G →₀ ZMod 2} :
    c ∈ cfHatSubmodule gr k ↔ ∀ x ∈ c.support, gr x = k := by
  simp [cfHatSubmodule, Finsupp.mem_supported, Set.subset_def]

lemma single_mem_cfInfinitySubmodule_of_eq {G : Type u} {gr : G → ℤ} {k : ℤ} {p : G × ℤ}
    (r : ZMod 2) (hp : gr p.1 + 2 * p.2 = k) : Finsupp.single p r ∈ cfInfinitySubmodule gr k :=
  mem_cfInfinitySubmodule_iff.mpr fun _ hq =>
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hq)) ▸ hp

lemma single_mem_cfPlusSubmodule_of_eq {G : Type u} {gr : G → ℤ} {k : ℤ} {p : G × ℕ}
    (r : ZMod 2) (hp : gr p.1 + 2 * (p.2 : ℤ) = k) : Finsupp.single p r ∈ cfPlusSubmodule gr k :=
  mem_cfPlusSubmodule_iff.mpr fun _ hq =>
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hq)) ▸ hp

private lemma lsum_double_single_support {α β γ ι : Type*} [Fintype γ]
    {c : α →₀ ZMod 2} {s : α → γ → Finset ι} {f : α → γ → ι → β} {w : α → γ → ι → ZMod 2} {q : β}
    (hq : q ∈ (Finsupp.lsum (ZMod 2) (fun a => LinearMap.smulRight
      (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (∑ y : γ, ∑ n ∈ s a y, Finsupp.single (f a y n) (w a y n))) c).support) :
    ∃ a ∈ c.support, ∃ y : γ, ∃ n ∈ s a y, q = f a y n ∧ w a y n ≠ 0 := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply'] at hq
  obtain ⟨a, ha, hqa⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_apply'] at hqa
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hqa)
  obtain ⟨n, hn, hqn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hwn : w a y n ≠ 0 := fun h0 => hqn (by simp [h0])
  obtain rfl : q = f a y n :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hqn))
  exact ⟨a, ha, y, n, hn, rfl, hwn⟩

lemma cfInfinityDiff_mem_submodule {G : Type u} [Fintype G] {gr : G → ℤ}
    {coeff : G → G → ℕ → ZMod 2} {hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite}
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    {i j : ℤ} (hij : j + 1 = i) {c : (G × ℤ) →₀ ZMod 2} (hc : c ∈ cfInfinitySubmodule gr i) :
    cfInfinityDiff coeff hfin c ∈ cfInfinitySubmodule gr j := by
  classical
  refine mem_cfInfinitySubmodule_iff.mpr fun q hq => ?_
  obtain ⟨p, hp, y, n, hn, rfl, _⟩ := lsum_double_single_support hq
  have hpi := mem_cfInfinitySubmodule_iff.mp hc p hp
  have hshift := hgr p.1 y n ((mem_supportFinset coeff hfin p.1 y n).mp hn); dsimp only; linarith

lemma cfMinusDiff_mem_submodule {G : Type u} [Fintype G] {gr : G → ℤ}
    {coeff : G → G → ℕ → ZMod 2} {hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite}
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    {i j : ℤ} (hij : j + 1 = i) {c : (G × ℕ) →₀ ZMod 2} (hc : c ∈ cfMinusSubmodule gr i) :
    cfMinusDiff coeff hfin c ∈ cfMinusSubmodule gr j := by
  classical
  refine mem_cfMinusSubmodule_iff.mpr fun q hq => ?_
  obtain ⟨p, hp, y, n, hn, rfl, _⟩ := lsum_double_single_support hq
  have hpi := mem_cfMinusSubmodule_iff.mp hc p hp
  have hshift := hgr p.1 y n ((mem_supportFinset coeff hfin p.1 y n).mp hn)
  dsimp only; push_cast; linarith

lemma cfPlusDiff_mem_submodule {G : Type u} [Fintype G] {gr : G → ℤ}
    {coeff : G → G → ℕ → ZMod 2}
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    {i j : ℤ} (hij : j + 1 = i) {c : (G × ℕ) →₀ ZMod 2} (hc : c ∈ cfPlusSubmodule gr i) :
    cfPlusDiff coeff c ∈ cfPlusSubmodule gr j := by
  classical
  refine mem_cfPlusSubmodule_iff.mpr fun q hq => ?_
  obtain ⟨p, hp, y, n, hn, rfl, hn_ne⟩ := lsum_double_single_support hq
  have hle : n ≤ p.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hpi := mem_cfPlusSubmodule_iff.mp hc p hp
  have hshift := hgr p.1 y n hn_ne; dsimp only; rw [Nat.cast_sub hle]; linarith

lemma cfHatDiff_mem_submodule {G : Type u} [Fintype G] {gr : G → ℤ}
    {coeff : G → G → ℕ → ZMod 2}
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    {i j : ℤ} (hij : j + 1 = i) {c : G →₀ ZMod 2} (hc : c ∈ cfHatSubmodule gr i) :
    cfHatDiff coeff c ∈ cfHatSubmodule gr j := by
  classical
  refine mem_cfHatSubmodule_iff.mpr fun q hq => ?_
  rw [Finsupp.mem_support_iff, cfHatDiff, Finsupp.lsum_apply, Finsupp.sum,
    Finset.sum_apply'] at hq
  obtain ⟨x, hx, hqx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_apply'] at hqx
  obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hqx)
  have h0_ne : coeff x y 0 ≠ 0 := fun h0 => hy (by simp [h0])
  obtain rfl : q = y :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hy))
  have hxi := mem_cfHatSubmodule_iff.mp hc x hx
  have hshift := hgr x q 0 h0_ne; push_cast at hshift; linarith

/-- Graded `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ` built from degreewise submodules `sub`
and a degree-`-1` square-zero differential `diff`. -/
@[expose] noncomputable def mkGradedChainComplex {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]
    (sub : ℤ → Submodule (ZMod 2) M) (diff : M →ₗ[ZMod 2] M)
    (hmem : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub i, diff c ∈ sub j) (hsq : diff.comp diff = 0) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ where
  X k := ModuleCat.of (ZMod 2) (sub k)
  d i j := if h : j + 1 = i then ModuleCat.ofHom ((diff.comp (sub i).subtype).codRestrict (sub j)
      fun x => show (diff.comp (sub i).subtype) x ∈ sub j from hmem h x.1 x.2) else 0
  shape i j hij := by rw [ComplexShape.down_Rel] at hij; simp [hij]
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.down_Rel] at hij hjk
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      ZeroMemClass.coe_zero, hij, hjk, ↓reduceDIte, ModuleCat.hom_ofHom]
    exact LinearMap.congr_fun hsq x.1

private lemma mkGradedChainComplex_d_eq_zero_of {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]
    (sub : ℤ → Submodule (ZMod 2) M) (diff : M →ₗ[ZMod 2] M)
    (hmem : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub i, diff c ∈ sub j)
    (hsq : diff.comp diff = 0) (h0 : diff = 0) (a b : ℤ) :
    (mkGradedChainComplex sub diff hmem hsq).d a b = 0 := by
  by_cases hab : b + 1 = a
  · dsimp only [mkGradedChainComplex]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply Subtype.ext; simp only [hab, ↓reduceDIte, ModuleCat.hom_ofHom]
    exact congrArg (fun f : M →ₗ[ZMod 2] M => f x.1) h0
  · exact (mkGradedChainComplex sub diff hmem hsq).shape a b
      (by rw [ComplexShape.down_Rel]; exact hab)

/-- Differential evaluation on `mkGradedChainComplex` (and `cfInfinityComplex`, `cfMinusComplex`,
`cfPlusComplex`, `cfHatComplex`) when `j + 1 = i`. -/
lemma mkGradedChainComplex_d_val {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]
    (sub : ℤ → Submodule (ZMod 2) M) (diff : M →ₗ[ZMod 2] M)
    (hmem : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub i, diff c ∈ sub j) (hsq : diff.comp diff = 0)
    {i j : ℤ} (hij : j + 1 = i) (x : sub i) :
    Subtype.val (((mkGradedChainComplex sub diff hmem hsq).d i j).hom x) = diff x.1 := by
  dsimp only [mkGradedChainComplex]; split_ifs; rfl

/-- The graded `CF^∞` chain complex in `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def cfInfinityComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ :=
  mkGradedChainComplex (cfInfinitySubmodule gr) (cfInfinityDiff coeff hfin)
    (fun h _ hc => cfInfinityDiff_mem_submodule hgr h hc) (cfInfinityDiff_comp_self coeff hfin hdsq)

/-- The graded `CF^-` chain complex in `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def cfMinusComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ :=
  mkGradedChainComplex (cfMinusSubmodule gr) (cfMinusDiff coeff hfin)
    (fun h _ hc => cfMinusDiff_mem_submodule hgr h hc) (cfMinusDiff_comp_self coeff hfin hdsq)

/-- The graded `CF^+` chain complex in `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def cfPlusComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ :=
  mkGradedChainComplex (cfPlusSubmodule gr) (cfPlusDiff coeff)
    (fun h _ hc => cfPlusDiff_mem_submodule hgr h hc) (cfPlusDiff_comp_self coeff hdsq)

/-- The graded `CF^hat` chain complex in `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def cfHatComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ :=
  mkGradedChainComplex (cfHatSubmodule gr) (cfHatDiff coeff)
    (fun h _ hc => cfHatDiff_mem_submodule hgr h hc) (cfHatDiff_comp_self coeff hdsq)

/-- Degree-`-2` shift of a `ℤ`-indexed chain complex of `ZMod 2`-modules, placing `C_{k - 2}` in
degree `k` (so `U : CF^+ ⟶ shiftTwoChainComplex CF^+` has degree `0`). -/
@[expose] noncomputable def shiftTwoChainComplex (C : ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ where
  X k := C.X (k - 2)
  d i j := C.d (i - 2) (j - 2)
  shape i j hij := C.shape (i - 2) (j - 2) (by simp only [ComplexShape.down_Rel] at hij ⊢; omega)
  d_comp_d' i j k _ _ := C.d_comp_d (i - 2) (j - 2) (k - 2)

/-- The degree-`k` infinity-flavor Heegaard Floer homology `HF^∞_k`. -/
noncomputable abbrev HFInfinity {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (k : ℤ) : ModuleCat.{u} (ZMod 2) := (cfInfinityComplex gr coeff hfin hgr hdsq).homology k

/-- The degree-`k` minus-flavor Heegaard Floer homology `HF^-_k`. -/
noncomputable abbrev HFMinus {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (k : ℤ) : ModuleCat.{u} (ZMod 2) := (cfMinusComplex gr coeff hfin hgr hdsq).homology k

/-- The degree-`k` plus-flavor Heegaard Floer homology `HF^+_k`. -/
noncomputable abbrev HFPlus {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (k : ℤ) : ModuleCat.{u} (ZMod 2) := (cfPlusComplex gr coeff hgr hdsq).homology k

/-- The degree-`k` hat-flavor Heegaard Floer homology `HF^hat_k`. -/
noncomputable abbrev HFHat {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (k : ℤ) : ModuleCat.{u} (ZMod 2) := (cfHatComplex gr coeff hgr hdsq).homology k

end FloerComplexes

/-! ## Section 3: The `U`-Action and Fundamental Exact Sequences -/

section ExactSequences

/-- The canonical inclusion `ι^- : CF^- → CF^∞` sending `(x, k) ↦ [x, -1 - k]`. -/
noncomputable def iotaMinusLinear {G : Type u} :
    ((G × ℕ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℤ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, -((p.2 : ℤ) + 1))

/-- The canonical projection `π^+ : CF^∞ → CF^+` sending `[x, i] ↦ (x, i.toNat)` for `i ≥ 0`
and `0` for `i < 0`. -/
noncomputable def piPlusLinear {G : Type u} : ((G × ℤ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun p =>
    if 0 ≤ p.2 then LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (Finsupp.single (p.1, p.2.toNat) 1) else 0

/-- The canonical inclusion `ι^hat : CF^hat → CF^+` sending `x ↦ [x, 0]`. -/
noncomputable def iotaHatLinear {G : Type u} : (G →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun x => (x, 0)

/-- The `U`-action on `CF^∞`, sending `[x, i] ↦ [x, i - 1]`. -/
noncomputable def uActionInfLinear {G : Type u} :
    ((G × ℤ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℤ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, p.2 - 1)

/-- The `U`-action on `CF^-`, sending `(x, k) ↦ (x, k + 1)` (i.e. `[x, -1 - k] ↦ [x, -2 - k]`). -/
noncomputable def uActionMinusLinear {G : Type u} :
    ((G × ℕ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, p.2 + 1)

/-- The `U`-action on `CF^+`, sending `[x, 0] ↦ 0` and `[x, k + 1] ↦ [x, k]`. -/
noncomputable def uActionPlusLinear {G : Type u} :
    ((G × ℕ) →₀ ZMod 2) →ₗ[ZMod 2] ((G × ℕ) →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun p =>
    match p.2 with
    | 0 => 0
    | k + 1 => LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
        (Finsupp.single (p.1, k) 1)

@[simp] lemma iotaMinusLinear_single {G : Type u} (x : G) (k : ℕ) (r : ZMod 2) :
    iotaMinusLinear (Finsupp.single (x, k) r) = Finsupp.single (x, -((k : ℤ) + 1)) r := by
  simp [iotaMinusLinear]

@[simp] lemma iotaHatLinear_single {G : Type u} (x : G) (r : ZMod 2) :
    iotaHatLinear (Finsupp.single x r) = Finsupp.single (x, 0) r := by
  simp [iotaHatLinear]

@[simp] lemma uActionInfLinear_single {G : Type u} (x : G) (i : ℤ) (r : ZMod 2) :
    uActionInfLinear (Finsupp.single (x, i) r) = Finsupp.single (x, i - 1) r := by
  simp [uActionInfLinear]

@[simp] lemma uActionMinusLinear_single {G : Type u} (x : G) (k : ℕ) (r : ZMod 2) :
    uActionMinusLinear (Finsupp.single (x, k) r) = Finsupp.single (x, k + 1) r := by
  simp [uActionMinusLinear]

@[simp]
lemma piPlusLinear_apply {G : Type u} (f : (G × ℤ) →₀ ZMod 2) (x : G) (k : ℕ) :
    piPlusLinear f (x, k) = f (x, (k : ℤ)) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single p r =>
    rcases p with ⟨y, i⟩; simp only [piPlusLinear, Finsupp.lsum_single]
    split_ifs with hi
    · simp only [LinearMap.smulRight_apply, LinearMap.id_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
      by_cases hxy : y = x
      · subst hxy; simp [show i.toNat = k ↔ i = (k : ℤ) by omega]
      · simp [hxy]
    · simp only [LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply,
        Prod.mk.injEq]
      rw [ite_eq_right]; rintro ⟨_, rfl⟩; omega

@[simp]
lemma uActionPlusLinear_apply {G : Type u} (f : (G × ℕ) →₀ ZMod 2) (x : G) (k : ℕ) :
    uActionPlusLinear f (x, k) = f (x, k + 1) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single p r => rcases p with ⟨y, m⟩; cases m <;> simp [uActionPlusLinear, Finsupp.single_apply]

lemma iotaMinusLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    (cfInfinityDiff coeff hfin).comp iotaMinusLinear =
      iotaMinusLinear.comp (cfMinusDiff coeff hfin) := by
  apply Finsupp.lhom_ext'; intro ⟨x, k⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cfMinusDiff, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum, iotaMinusLinear,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cfInfinityDiff]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ =>
    congrArg (fun m => Finsupp.single (y, m) (coeff x y n)) (by push_cast; ring)

lemma piPlusLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    (cfPlusDiff coeff).comp piPlusLinear = piPlusLinear.comp (cfInfinityDiff coeff hfin) := by
  classical
  apply Finsupp.lhom_ext'; intro ⟨x, i⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cfInfinityDiff, piPlusLinear,
    Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum]
  by_cases hi : 0 ≤ i
  · simp only [hi, ↓reduceIte, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      cfPlusDiff, Finsupp.lsum_single]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hite : ∀ n : ℕ, (if 0 ≤ i - (n : ℤ) then LinearMap.smulRight
        (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (Finsupp.single (y, (i - (n : ℤ)).toNat) 1)
        else 0) (coeff x y n) =
        if 0 ≤ i - (n : ℤ) then Finsupp.single (y, (i - (n : ℤ)).toNat) (coeff x y n) else 0 :=
      fun n => by split_ifs <;> simp [Finsupp.smul_single]
    simp_rw [hite]
    have hL : ∑ n ∈ Finset.range (i.toNat + 1), Finsupp.single (y, i.toNat - n) (coeff x y n) =
        ∑ n ∈ (Finset.range (i.toNat + 1)).filter (· ∈ supportFinset coeff hfin x y),
          Finsupp.single (y, i.toNat - n) (coeff x y n) := by
      symm; apply Finset.sum_filter_of_ne; intro n _ hne; by_contra hmem
      exact hne (by simp [not_not.mp ((mem_supportFinset coeff hfin x y n).not.mp hmem)])
    have hR : ∑ n ∈ supportFinset coeff hfin x y,
          (if 0 ≤ i - (n : ℤ) then Finsupp.single (y, (i - (n : ℤ)).toNat) (coeff x y n) else 0) =
        ∑ n ∈ (supportFinset coeff hfin x y).filter (· ∈ Finset.range (i.toNat + 1)),
          Finsupp.single (y, i.toNat - n) (coeff x y n) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]
        exact and_congr_right fun _ => by omega) fun n hn => ?_
      rw [Finset.mem_filter] at hn; rw [show (i - (n : ℤ)).toNat = i.toNat - n by omega]
    rw [hL, hR]; exact Finset.sum_congr (by ext n; simp [and_comm]) fun _ _ => rfl
  · simp only [hi, ↓reduceIte, LinearMap.zero_apply, map_zero]
    exact (Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun n _ => by
      rw [ite_eq_right (by omega)]; simp).symm

lemma iotaHatLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2) :
    (cfPlusDiff coeff).comp iotaHatLinear = iotaHatLinear.comp (cfHatDiff coeff) :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp [LinearMap.comp_apply, cfHatDiff, cfPlusDiff, iotaHatLinear, Finsupp.lsum_single,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum]

lemma uActionInfLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    (cfInfinityDiff coeff hfin).comp uActionInfLinear =
      uActionInfLinear.comp (cfInfinityDiff coeff hfin) := by
  apply Finsupp.lhom_ext'; intro ⟨x, i⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, uActionInfLinear,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cfInfinityDiff, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ =>
    congrArg (fun m => Finsupp.single (y, m) (coeff x y n)) (by ring)

lemma uActionMinusLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) :
    (cfMinusDiff coeff hfin).comp uActionMinusLinear =
      uActionMinusLinear.comp (cfMinusDiff coeff hfin) := by
  apply Finsupp.lhom_ext'; intro ⟨x, k⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, uActionMinusLinear,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, cfMinusDiff, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ =>
    congrArg (fun m => Finsupp.single (y, m) (coeff x y n)) (by omega)

lemma uActionPlusLinear_comm {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2) :
    (cfPlusDiff coeff).comp uActionPlusLinear = uActionPlusLinear.comp (cfPlusDiff coeff) := by
  apply Finsupp.lhom_ext'; intro ⟨x, k⟩; apply LinearMap.ext_ring
  cases k with
  | zero => simp [LinearMap.comp_apply, uActionPlusLinear, cfPlusDiff, Finsupp.lsum_single]
  | succ m =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, cfPlusDiff, Finsupp.lsum_single,
      LinearMap.smulRight_apply, LinearMap.id_apply, one_smul, map_sum]
    rw [show uActionPlusLinear (Finsupp.single (x, m + 1) (1 : ZMod 2)) =
      Finsupp.single (x, m) 1 by simp [uActionPlusLinear]]
    simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show uActionPlusLinear (Finsupp.single (y, m + 1 - (m + 1)) (coeff x y (m + 1))) = 0 by
      simp [uActionPlusLinear], add_zero]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]; simp [uActionPlusLinear]

lemma uActionInfLinear_comp_iotaMinusLinear {G : Type u} :
    uActionInfLinear.comp (iotaMinusLinear (G := G)) =
      iotaMinusLinear.comp uActionMinusLinear := by
  apply Finsupp.lhom_ext'; intro ⟨x, k⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, iotaMinusLinear, uActionInfLinear,
    uActionMinusLinear, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun m => Finsupp.single (x, m) 1) (by push_cast; ring)

lemma piPlusLinear_comp_uActionInfLinear {G : Type u} :
    piPlusLinear.comp (uActionInfLinear (G := G)) =
      uActionPlusLinear.comp piPlusLinear := by
  apply Finsupp.lhom_ext'; intro ⟨x, i⟩; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, uActionInfLinear,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, piPlusLinear, Finsupp.lsum_single]
  by_cases hi1 : 0 ≤ i - 1
  · have hi : 0 ≤ i := by omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k + 1 : ℤ) := ⟨(i - 1).toNat, by omega⟩
    simp [hi, show ((k + 1 : ℤ)).toNat = k + 1 by omega, uActionPlusLinear]
  · simp only [hi1, ↓reduceIte, LinearMap.zero_apply]
    by_cases hi : 0 ≤ i
    · obtain rfl : i = 0 := by omega
      simp [uActionPlusLinear]
    · simp only [hi, ↓reduceIte, LinearMap.zero_apply, map_zero]

lemma iotaMinusLinear_injective {G : Type u} : Function.Injective (iotaMinusLinear (G := G)) :=
  Finsupp.mapDomain_injective fun ⟨_, _⟩ ⟨_, _⟩ h =>
    Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)

lemma piPlusLinear_surjective {G : Type u} : Function.Surjective (piPlusLinear (G := G)) := by
  classical
  intro c
  refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun p : G × ℕ => (p.1, (p.2 : ℤ))) c, ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single p r =>
    rcases p with ⟨x, k⟩; ext ⟨y, m⟩
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, piPlusLinear_apply,
      Finsupp.single_apply]

lemma range_iotaMinusLinear_eq_ker_piPlusLinear {G : Type u} :
    LinearMap.range (iotaMinusLinear (G := G)) = LinearMap.ker (piPlusLinear (G := G)) := by
  classical
  ext c; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩; ext ⟨x, k⟩
    simp only [piPlusLinear_apply, iotaMinusLinear, Finsupp.lmapDomain_apply, Finsupp.coe_zero,
      Pi.zero_apply]
    exact Finsupp.mapDomain_of_notMem_range a (x, (k : ℤ))
      fun ⟨_, hm⟩ => by have := (Prod.mk.inj hm).2; omega
  · intro hc
    let f : G × ℕ → G × ℤ := fun p => (p.1, -((p.2 : ℤ) + 1))
    have hf : Function.Injective f := fun _ _ h =>
      Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)
    refine ⟨Finsupp.comapDomain f c hf.injOn, ?_⟩
    rw [iotaMinusLinear, Finsupp.lmapDomain_apply]; apply Finsupp.mapDomain_comapDomain f hf
    rintro ⟨y, i⟩ hi; refine ⟨(y, (-i - 1).toNat), ?_⟩
    have hneg : i < 0 := by_contra fun h => by
      have h0 : c (y, i) = 0 := by
        have := piPlusLinear_apply c y i.toNat
        rw [hc, Finsupp.coe_zero, Pi.zero_apply, Int.toNat_of_nonneg (not_lt.mp h)] at this
        exact this.symm
      exact (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hi)) h0
    exact Prod.ext rfl (by dsimp [f]; omega)

lemma iotaHatLinear_injective {G : Type u} : Function.Injective (iotaHatLinear (G := G)) :=
  Finsupp.mapDomain_injective fun _ _ h => (Prod.mk.inj h).1

lemma uActionPlusLinear_surjective {G : Type u} :
    Function.Surjective (uActionPlusLinear (G := G)) := by
  classical
  intro c
  refine ⟨Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun p : G × ℕ => (p.1, p.2 + 1)) c, ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single p r =>
    rcases p with ⟨x, k⟩; ext ⟨y, m⟩
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, uActionPlusLinear_apply,
      Finsupp.single_apply]

lemma range_iotaHatLinear_eq_ker_uActionPlusLinear {G : Type u} :
    LinearMap.range (iotaHatLinear (G := G)) = LinearMap.ker (uActionPlusLinear (G := G)) := by
  classical
  ext c; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨a, rfl⟩; ext ⟨x, k⟩
    simp only [uActionPlusLinear_apply, iotaHatLinear, Finsupp.lmapDomain_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    exact Finsupp.mapDomain_of_notMem_range a (x, k + 1)
      fun ⟨_, hy⟩ => by have := (Prod.mk.inj hy).2; omega
  · intro hc
    have hf : Function.Injective (fun x : G => (x, 0)) := fun _ _ h => (Prod.mk.inj h).1
    refine ⟨Finsupp.comapDomain (fun x : G => (x, 0)) c hf.injOn, ?_⟩
    rw [iotaHatLinear, Finsupp.lmapDomain_apply]; apply Finsupp.mapDomain_comapDomain _ hf
    rintro ⟨y, m⟩ hm; cases m with
    | zero => exact ⟨y, rfl⟩
    | succ k =>
      exact absurd (by rw [← uActionPlusLinear_apply c y k, hc]; simp)
        (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hm))

/-! ### Degreewise preservation and `ChainComplex` short exact sequences -/

lemma iotaMinusLinear_mem_submodule {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℕ) →₀ ZMod 2}
    (hc : c ∈ cfMinusSubmodule gr k) : iotaMinusLinear c ∈ cfInfinitySubmodule gr k := by
  classical
  refine mem_cfInfinitySubmodule_iff.mpr fun q hq => ?_
  rw [iotaMinusLinear, Finsupp.lmapDomain_apply] at hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  have hp' := mem_cfMinusSubmodule_iff.mp hc p hp; dsimp only; linarith

lemma piPlusLinear_mem_submodule {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℤ) →₀ ZMod 2}
    (hc : c ∈ cfInfinitySubmodule gr k) : piPlusLinear c ∈ cfPlusSubmodule gr k := by
  classical
  refine mem_cfPlusSubmodule_iff.mpr fun ⟨x, m⟩ hm => ?_
  rw [Finsupp.mem_support_iff, piPlusLinear_apply] at hm
  exact mem_cfInfinitySubmodule_iff.mp hc (x, (m : ℤ)) (Finsupp.mem_support_iff.mpr hm)

lemma iotaHatLinear_mem_submodule {G : Type u} {gr : G → ℤ} {k : ℤ} {c : G →₀ ZMod 2}
    (hc : c ∈ cfHatSubmodule gr k) : iotaHatLinear c ∈ cfPlusSubmodule gr k := by
  classical
  refine mem_cfPlusSubmodule_iff.mpr fun q hq => ?_
  rw [iotaHatLinear, Finsupp.lmapDomain_apply] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
  have hx' := mem_cfHatSubmodule_iff.mp hc x hx; dsimp only; push_cast; linarith

lemma uActionPlusLinear_mem_submodule {G : Type u} {gr : G → ℤ} {k : ℤ} {c : (G × ℕ) →₀ ZMod 2}
    (hc : c ∈ cfPlusSubmodule gr k) : uActionPlusLinear c ∈ cfPlusSubmodule gr (k - 2) := by
  classical
  refine mem_cfPlusSubmodule_iff.mpr fun ⟨x, m⟩ hm => ?_
  rw [Finsupp.mem_support_iff, uActionPlusLinear_apply] at hm
  have hmem := mem_cfPlusSubmodule_iff.mp hc (x, m + 1) (Finsupp.mem_support_iff.mpr hm)
  dsimp only at hmem ⊢; push_cast at hmem; linarith

/-- Degree-`0` chain morphism between graded chain complexes induced by a commuting linear map. -/
@[expose] noncomputable def mkGradedChainMap {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [AddCommGroup M₂] [Module (ZMod 2) M₂]
    {sub₁ : ℤ → Submodule (ZMod 2) M₁} {diff₁ : M₁ →ₗ[ZMod 2] M₁}
    {hmem₁ : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub₁ i, diff₁ c ∈ sub₁ j} {hsq₁ : diff₁.comp diff₁ = 0}
    {sub₂ : ℤ → Submodule (ZMod 2) M₂} {diff₂ : M₂ →ₗ[ZMod 2] M₂}
    {hmem₂ : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub₂ i, diff₂ c ∈ sub₂ j} {hsq₂ : diff₂.comp diff₂ = 0}
    (f : M₁ →ₗ[ZMod 2] M₂) (hfmem : ∀ k c, c ∈ sub₁ k → f c ∈ sub₂ k)
    (hcomm : diff₂.comp f = f.comp diff₁) :
    mkGradedChainComplex sub₁ diff₁ hmem₁ hsq₁ ⟶ mkGradedChainComplex sub₂ diff₂ hmem₂ hsq₂ where
  f k := ModuleCat.ofHom ((f.comp (sub₁ k).subtype).codRestrict (sub₂ k) fun x =>
    show (f.comp (sub₁ k).subtype) x ∈ sub₂ k from hfmem k x.1 x.2)
  comm' i j hij := by
    rw [ComplexShape.down_Rel] at hij; dsimp only [mkGradedChainComplex]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    simp only [hij, ↓reduceDIte, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.codRestrict_apply, Submodule.coe_subtype]
    have h := LinearMap.congr_fun hcomm x.1; simp only [LinearMap.comp_apply] at h; exact h

/-- Degree-`0` chain morphism `C ⟶ shiftTwoChainComplex C` induced by a degree-`-2` map. -/
@[expose] noncomputable def mkGradedShiftChainMap {M : Type u}
    [AddCommGroup M] [Module (ZMod 2) M] {sub : ℤ → Submodule (ZMod 2) M} {diff : M →ₗ[ZMod 2] M}
    {hmem : ∀ {i j : ℤ}, j + 1 = i → ∀ c ∈ sub i, diff c ∈ sub j} {hsq : diff.comp diff = 0}
    (f : M →ₗ[ZMod 2] M) (hfmem : ∀ k c, c ∈ sub k → f c ∈ sub (k - 2))
    (hcomm : diff.comp f = f.comp diff) :
    mkGradedChainComplex sub diff hmem hsq ⟶
      shiftTwoChainComplex (mkGradedChainComplex sub diff hmem hsq) where
  f k := ModuleCat.ofHom ((f.comp (sub k).subtype).codRestrict (sub (k - 2)) fun x =>
    show (f.comp (sub k).subtype) x ∈ sub (k - 2) from hfmem k x.1 x.2)
  comm' i j hij := by
    rw [ComplexShape.down_Rel] at hij; have hij2 : j - 2 + 1 = i - 2 := by omega
    dsimp only [shiftTwoChainComplex, mkGradedChainComplex]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
    simp only [hij, hij2, ↓reduceDIte, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype]
    have h := LinearMap.congr_fun hcomm x.1; simp only [LinearMap.comp_apply] at h; exact h

/-- Degree-`0` chain map `ι^- : CF^- ⟶ CF^∞`. -/
@[expose] noncomputable def iotaMinusMap {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    cfMinusComplex gr coeff hfin hgr hdsq ⟶ cfInfinityComplex gr coeff hfin hgr hdsq :=
  mkGradedChainMap iotaMinusLinear (fun _ _ hc => iotaMinusLinear_mem_submodule hc)
    (iotaMinusLinear_comm coeff hfin)

/-- Degree-`0` chain map `π^+ : CF^∞ ⟶ CF^+`. -/
@[expose] noncomputable def piPlusMap {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    cfInfinityComplex gr coeff hfin hgr hdsq ⟶ cfPlusComplex gr coeff hgr hdsq :=
  mkGradedChainMap piPlusLinear (fun _ _ hc => piPlusLinear_mem_submodule hc)
    (piPlusLinear_comm coeff hfin)

/-- Degree-`0` chain map `ι^hat : CF^hat ⟶ CF^+`. -/
@[expose] noncomputable def iotaHatMap {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    cfHatComplex gr coeff hgr hdsq ⟶ cfPlusComplex gr coeff hgr hdsq :=
  mkGradedChainMap iotaHatLinear (fun _ _ hc => iotaHatLinear_mem_submodule hc)
    (iotaHatLinear_comm coeff)

/-- Degree-lowering `U`-action chain map `CF^+ ⟶ CF^+[2]`. -/
@[expose] noncomputable def uActionPlusMap {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    cfPlusComplex gr coeff hgr hdsq ⟶ shiftTwoChainComplex (cfPlusComplex gr coeff hgr hdsq) :=
  mkGradedShiftChainMap uActionPlusLinear (fun _ _ hc => uActionPlusLinear_mem_submodule hc)
    (uActionPlusLinear_comm coeff)

private lemma submodule_exact {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module (ZMod 2) M₁] [AddCommGroup M₂] [Module (ZMod 2) M₂]
    [AddCommGroup M₃] [Module (ZMod 2) M₃]
    {sub₁ : Submodule (ZMod 2) M₁} {sub₂ : Submodule (ZMod 2) M₂} {sub₃ : Submodule (ZMod 2) M₃}
    (f : M₁ →ₗ[ZMod 2] M₂) (g : M₂ →ₗ[ZMod 2] M₃)
    (hfmem : ∀ a ∈ sub₁, f a ∈ sub₂) (hgmem : ∀ b ∈ sub₂, g b ∈ sub₃)
    (hker : LinearMap.range f = LinearMap.ker g)
    (hpull : ∀ {a x}, f a = x → x ∈ sub₂ → a ∈ sub₁) :
    Function.Exact
      ((f.comp sub₁.subtype).codRestrict sub₂ fun x =>
        show (f.comp sub₁.subtype) x ∈ sub₂ from hfmem x.1 x.2)
      ((g.comp sub₂.subtype).codRestrict sub₃ fun x =>
        show (g.comp sub₂.subtype) x ∈ sub₃ from hgmem x.1 x.2) := by
  rw [LinearMap.exact_iff]; ext ⟨x, hx⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h0
    have hx0 : g x = 0 := congrArg Subtype.val h0
    obtain ⟨a, ha⟩ := hker ▸ LinearMap.mem_ker.mpr hx0
    exact ⟨⟨a, hpull ha hx⟩, Subtype.ext ha⟩
  · rintro ⟨⟨a, _⟩, ha⟩; apply Subtype.ext
    have hax : f a = x := congrArg Subtype.val ha
    change g x = 0; rw [← hax, ← LinearMap.mem_ker, ← hker]; exact ⟨a, rfl⟩

/-- The fundamental short complex `0 → CF^- → CF^∞ → CF^+ → 0` in
`ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def minusInfinityPlusShortComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ) :=
  ShortComplex.mk (iotaMinusMap gr coeff hfin hgr hdsq) (piPlusMap gr coeff hfin hgr hdsq) (by
    ext k x
    dsimp only [iotaMinusMap, piPlusMap, mkGradedChainMap, cfMinusComplex, cfInfinityComplex,
      cfPlusComplex, mkGradedChainComplex]
    apply Subtype.ext; change piPlusLinear (iotaMinusLinear x.1) = 0
    rw [← LinearMap.mem_ker, ← range_iotaMinusLinear_eq_ker_piPlusLinear]; exact ⟨x.1, rfl⟩)

/-- Exactness of `0 → CF^- → CF^∞ → CF^+ → 0` in `ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
theorem minusInfinityPlusShortComplex_shortExact {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (minusInfinityPlusShortComplex gr coeff hfin hgr hdsq).ShortExact := by
  classical
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃, ShortComplex.map_f,
    ShortComplex.map_g, HomologicalComplex.eval_obj, HomologicalComplex.eval_map,
    minusInfinityPlusShortComplex, iotaMinusMap, piPlusMap, mkGradedChainMap, cfMinusComplex,
    cfInfinityComplex, cfPlusComplex, mkGradedChainComplex]
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · refine submodule_exact iotaMinusLinear piPlusLinear
      (fun _ hc => iotaMinusLinear_mem_submodule hc) (fun _ hc => piPlusLinear_mem_submodule hc)
      range_iotaMinusLinear_eq_ker_piPlusLinear fun {a x} ha hx => ?_
    rw [mem_cfMinusSubmodule_iff]; intro p hp
    have hp_sup : (p.1, -((p.2 : ℤ) + 1)) ∈ x.support := by
      rw [← ha, Finsupp.mem_support_iff, iotaMinusLinear, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single p]
      · simpa using Finsupp.mem_support_iff.mp hp
      · intro q _ hne; rw [Finsupp.single_apply, ite_eq_right]
        exact fun h => absurd (Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega)) hne
      · exact fun hnp => absurd hp hnp
    have hpx := mem_cfInfinitySubmodule_iff.mp hx _ hp_sup; dsimp only at hpx; linarith
  · exact fun a b hab => Subtype.ext (iotaMinusLinear_injective (congrArg Subtype.val hab))
  · intro ⟨c, hc⟩; obtain ⟨b, hb⟩ := piPlusLinear_surjective c
    let b' : (G × ℤ) →₀ ZMod 2 := b.filter (fun p => 0 ≤ p.2 ∧ gr p.1 + 2 * p.2 = k)
    have hb'_mem : b' ∈ cfInfinitySubmodule gr k := mem_cfInfinitySubmodule_iff.mpr fun p hp => by
      rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp; split_ifs at hp with h <;> tauto
    refine ⟨⟨b', hb'_mem⟩, Subtype.ext (Finsupp.ext fun ⟨y, m⟩ => ?_)⟩
    change piPlusLinear b' (y, m) = c (y, m); rw [piPlusLinear_apply, Finsupp.filter_apply]
    by_cases hcond : 0 ≤ (m : ℤ) ∧ gr y + 2 * (m : ℤ) = k
    · rw [ite_eq_left hcond, ← piPlusLinear_apply b y m, hb]
    · have hc0 : c (y, m) = 0 := by_contra fun hcne => hcond ⟨Int.natCast_nonneg m,
        mem_cfPlusSubmodule_iff.mp hc (y, m) (Finsupp.mem_support_iff.mpr hcne)⟩
      rw [ite_eq_right hcond, hc0]

/-- Exactness of the homology sequence of `0 → CF^- → CF^∞ → CF^+ → 0` in `ModuleCat (ZMod 2)`. -/
theorem minusInfinityPlus_homology_exact {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (i j : ℤ) (hij : j + 1 = i) :
    (HomologicalComplex.HomologySequence.composableArrows₅
      (minusInfinityPlusShortComplex_shortExact gr coeff hfin hgr hdsq) i j
      (by rw [ComplexShape.down_Rel]; exact hij)).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact _ i j
    (by rw [ComplexShape.down_Rel]; exact hij)

/-- The fundamental `U`-action short complex `0 → CF^hat → CF^+ →[U] CF^+[2] → 0` in
`ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ`. -/
@[expose] noncomputable def hatPlusPlusShortComplex {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) ℤ) :=
  ShortComplex.mk (iotaHatMap gr coeff hgr hdsq) (uActionPlusMap gr coeff hgr hdsq) (by
    ext k x
    dsimp only [iotaHatMap, uActionPlusMap, mkGradedChainMap, mkGradedShiftChainMap,
      shiftTwoChainComplex, cfHatComplex, cfPlusComplex, mkGradedChainComplex]
    apply Subtype.ext; change uActionPlusLinear (iotaHatLinear x.1) = 0
    rw [← LinearMap.mem_ker, ← range_iotaHatLinear_eq_ker_uActionPlusLinear]; exact ⟨x.1, rfl⟩)

/-- Exactness of `0 → CF^hat → CF^+ →[U] CF^+[2] → 0` in `ChainComplex (ModuleCat (ZMod 2)) ℤ`. -/
theorem hatPlusPlusShortComplex_shortExact {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0) :
    (hatPlusPlusShortComplex gr coeff hgr hdsq).ShortExact := by
  classical
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k => ?_
  dsimp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃, ShortComplex.map_f,
    ShortComplex.map_g, HomologicalComplex.eval_obj, HomologicalComplex.eval_map,
    hatPlusPlusShortComplex, iotaHatMap, uActionPlusMap, mkGradedChainMap, mkGradedShiftChainMap,
    shiftTwoChainComplex, cfHatComplex, cfPlusComplex, mkGradedChainComplex]
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · refine submodule_exact iotaHatLinear uActionPlusLinear
      (fun _ hc => iotaHatLinear_mem_submodule hc) (fun _ hc => uActionPlusLinear_mem_submodule hc)
      range_iotaHatLinear_eq_ker_uActionPlusLinear fun {a x} ha hx => ?_
    rw [mem_cfHatSubmodule_iff]; intro y hy
    have hy_sup : (y, 0) ∈ x.support := by
      rw [← ha, Finsupp.mem_support_iff, iotaHatLinear, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single y]
      · simpa using Finsupp.mem_support_iff.mp hy
      · intro z _ hne; rw [Finsupp.single_apply, ite_eq_right]
        exact fun h => absurd (Prod.mk.inj h).1 hne
      · exact fun hny => absurd hy hny
    have hpx := mem_cfPlusSubmodule_iff.mp hx _ hy_sup
    dsimp only at hpx; push_cast at hpx; linarith
  · exact fun a b hab => Subtype.ext (iotaHatLinear_injective (congrArg Subtype.val hab))
  · intro ⟨c, hc⟩; obtain ⟨b, hb⟩ := uActionPlusLinear_surjective c
    let b' : (G × ℕ) →₀ ZMod 2 := b.filter (fun p => gr p.1 + 2 * (p.2 : ℤ) = k)
    have hb'_mem : b' ∈ cfPlusSubmodule gr k := mem_cfPlusSubmodule_iff.mpr fun p hp => by
      rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hp; split_ifs at hp with h <;> tauto
    refine ⟨⟨b', hb'_mem⟩, Subtype.ext (Finsupp.ext fun ⟨y, m⟩ => ?_)⟩
    change uActionPlusLinear b' (y, m) = c (y, m)
    rw [uActionPlusLinear_apply, Finsupp.filter_apply]
    by_cases hcond : gr y + 2 * ((m + 1 : ℕ) : ℤ) = k
    · rw [ite_eq_left hcond, ← uActionPlusLinear_apply b y m, hb]
    · have hc0 : c (y, m) = 0 := by_contra fun hcne => hcond (by
        have hmem := mem_cfPlusSubmodule_iff.mp hc (y, m) (Finsupp.mem_support_iff.mpr hcne)
        push_cast at hmem ⊢; linarith)
      rw [ite_eq_right hcond, hc0]

/-- Exactness of the homology sequence of `0 → CF^hat → CF^+ →[U] CF^+[2] → 0` in `ModuleCat`. -/
theorem hatPlusPlus_homology_exact {G : Type u} [Fintype G] (gr : G → ℤ)
    (coeff : G → G → ℕ → ZMod 2) (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (i j : ℤ) (hij : j + 1 = i) :
    (HomologicalComplex.HomologySequence.composableArrows₅
      (hatPlusPlusShortComplex_shortExact gr coeff hgr hdsq) i j
      (by rw [ComplexShape.down_Rel]; exact hij)).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact _ i j
    (by rw [ComplexShape.down_Rel]; exact hij)

end ExactSequences

/-! ## Section 4: `U`-Tower, Correction Term `d(Y, s)`, and Lens-Space Computations -/

section Computations

/-- A rational number `q` is a `U`-tower grading (relative to an absolute rational shift `d₀ : ℚ`)
if there is an integer degree `k` with `d₀ + k = q` at which the induced map
`π^+_* : HF^∞_k → HF^+_k` is nonzero. The Ozsváth–Szabó correction term `d(Y, s)` is the minimum
of this set. -/
@[expose] def IsTowerGrading {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (d₀ q : ℚ) : Prop :=
  ∃ k : ℤ, d₀ + (k : ℚ) = q ∧
    ∃ y : HFInfinity gr coeff hfin hgr hdsq k,
      (HomologicalComplex.homologyMap (piPlusMap gr coeff hfin hgr hdsq) k).hom y ≠ 0

/-- Characterization of `IsTowerGrading` by existence of a degree `k` with nonzero `π^+_*`. -/
lemma isTowerGrading_iff {G : Type u} [Fintype G] (gr : G → ℤ) (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m,
      (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (d₀ q : ℚ) :
    IsTowerGrading gr coeff hfin hgr hdsq d₀ q ↔
      ∃ k : ℤ, d₀ + (k : ℚ) = q ∧ ∃ y : HFInfinity gr coeff hfin hgr hdsq k,
        (HomologicalComplex.homologyMap (piPlusMap gr coeff hfin hgr hdsq) k).hom y ≠ 0 :=
  Iff.rfl

private lemma cfInfinityDiff_eq_zero_of {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite) (h0 : ∀ x y n, coeff x y n = 0) :
    cfInfinityDiff coeff hfin = 0 :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring <| by simp [cfInfinityDiff, h0]

private lemma cfPlusDiff_eq_zero_of {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (h0 : ∀ x y n, coeff x y n = 0) : cfPlusDiff coeff = 0 :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring <| by simp [cfPlusDiff, h0]

private lemma cfHatDiff_eq_zero_of {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (h0 : ∀ x y n, coeff x y n = 0) : cfHatDiff coeff = 0 :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring <| by simp [cfHatDiff, h0]

/-- Integer-valued relative Maslov grading on a `Spin^c` summand `s` anchored at `x₀` when
periodic Maslov indices vanish. -/
noncomputable def spincIntGrading {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Fintype Basepoint] [Unique Basepoint] (χ : Region → ℤ) (s : H.SpincQuotient)
    (x₀ : SpincGenerator H s) (hχ : ∑ r : Region, χ r - (Fintype.card Point : ℤ) = 2 - 2 * (n : ℤ))
    (hP : ∀ x : H.Generator, H.spincMk x = s → ∀ P ∈ H.periodicDomains, (H.maslovIndex χ x x) P = 0)
    (x : SpincGenerator H s) : ℤ :=
  (H.relativeGrading_mem_zmultiples_one default hχ (hP x.1 x.2) x₀.1).choose

lemma spincIntGrading_cast {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Fintype Basepoint] [Unique Basepoint] (χ : Region → ℤ) (s : H.SpincQuotient)
    (x₀ : SpincGenerator H s) (hχ : ∑ r : Region, χ r - (Fintype.card Point : ℤ) = 2 - 2 * (n : ℤ))
    (hP : ∀ x : H.Generator, H.spincMk x = s → ∀ P ∈ H.periodicDomains, (H.maslovIndex χ x x) P = 0)
    (x : SpincGenerator H s) :
    (spincIntGrading H χ s x₀ hχ hP x : ℚ) = H.relativeGrading χ x.1 x₀.1 := by
  simpa [spincIntGrading, zsmul_eq_mul, mul_one] using
    (H.relativeGrading_mem_zmultiples_one default hχ (hP x.1 x.2) x₀.1).choose_spec

/-- Compatibility of `spincIntGrading` with `spincFloerCoefficient` shifts `1 - 2m`. -/
lemma spincFloerCoefficient_grading_shift {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Fintype Basepoint] [Unique Basepoint] (χ : Region → ℤ) (s : H.SpincQuotient)
    (x₀ : SpincGenerator H s) (hχ : ∑ r : Region, χ r - (Fintype.card Point : ℤ) = 2 - 2 * (n : ℤ))
    (hself : ∀ (w : H.Generator) (E : Region → ℤ), H.IsDomainBetween w w E →
      (H.maslovIndex χ w w) E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ w)
    (hP : ∀ x : H.Generator, H.spincMk x = s → ∀ P ∈ H.periodicDomains, (H.maslovIndex χ x x) P = 0)
    (x y : SpincGenerator H s) (m : ℕ) (h : spincFloerCoefficient H χ s x y m ≠ 0) :
    spincIntGrading H χ s x₀ hχ hP x - spincIntGrading H χ s x₀ hχ hP y = 1 - 2 * (m : ℤ) := by
  have hxy := floerCoefficient_ne_zero_imp_relativeGrading hself (hP x.1 x.2) h
  obtain ⟨D₁, hD₁⟩ :=
    H.sameSpinc_iff_exists_isDomainBetween.mp (floerCoefficient_ne_zero_imp_sameSpinc h)
  obtain ⟨D₂, hD₂⟩ :=
    H.sameSpinc_iff_exists_isDomainBetween.mp (H.spincMk_eq_iff.mp (y.2.trans x₀.2.symm))
  have hadd := hD₁.relativeGrading_add hself (hP x.1 x.2) hD₂
  exact Int.cast_injective (by
    push_cast; rw [spincIntGrading_cast, spincIntGrading_cast, ← hadd, hxy]; push_cast; ring)

/-- Direct `TauCeti.HeegaardRegionSystem` construction of `CF^+(H, s)` when periodic Maslov
indices vanish and `floerCoefficient` satisfies `∂² = 0`. -/
@[expose] noncomputable def spincCFPlus {n : ℕ} {Point Region Basepoint : Type*}
    (H : HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    [Fintype Basepoint] [Unique Basepoint] (χ : Region → ℤ) (s : H.SpincQuotient)
    (x₀ : SpincGenerator H s) (hχ : ∑ r : Region, χ r - (Fintype.card Point : ℤ) = 2 - 2 * (n : ℤ))
    (hself : ∀ (w : H.Generator) (E : Region → ℤ), H.IsDomainBetween w w E →
      (H.maslovIndex χ w w) E - 2 * ∑ z, (E (H.basepoint z) : ℚ) ∈ H.periodicMaslovIndices χ w)
    (hP : ∀ x : H.Generator, H.spincMk x = s → ∀ P ∈ H.periodicDomains, (H.maslovIndex χ x x) P = 0)
    (hdsq : ∀ x z m, (∑ y : SpincGenerator H s, ∑ k ∈ Finset.range (m + 1),
      spincFloerCoefficient H χ s x y k * spincFloerCoefficient H χ s y z (m - k)) = 0) :
    ChainComplex (ModuleCat (ZMod 2)) ℤ :=
  cfPlusComplex (spincIntGrading H χ s x₀ hχ hP) (spincFloerCoefficient H χ s)
    (spincFloerCoefficient_grading_shift H χ s x₀ hχ hself hP) hdsq

/-- On the canonical genus-one Heegaard diagram `lensSpace 1 1 0` for `S³` (`χ = 1`, `d₀ = 0`),
the `U`-tower gradings are precisely the nonnegative even integers `2m`, giving `d(S³) = 0`. -/
theorem isTowerGrading_sphereThree_iff (q : ℚ) :
    IsTowerGrading (G := (lensSpace 1 1 0).Generator) (fun _ => 0)
      (floerCoefficient (lensSpace 1 1 0) 1)
      (fun _ _ => by simp [floerCoefficient_lensSpace_eq_zero])
      (fun _ _ _ h => by simp [floerCoefficient_lensSpace_eq_zero] at h)
      (fun _ _ _ => by simp [floerCoefficient_lensSpace_eq_zero]) 0 q ↔
    ∃ m : ℕ, q = 2 * (m : ℚ) := by
  let gr : (lensSpace 1 1 0).Generator → ℤ := fun _ => 0
  let coeff := floerCoefficient (lensSpace 1 1 0) 1
  let hfin : ∀ x y, {n : ℕ | coeff x y n ≠ 0}.Finite := fun _ _ => by simp [coeff]
  let hgr : ∀ x y n, coeff x y n ≠ 0 → gr x - gr y = 1 - 2 * (n : ℤ) := fun _ _ _ h => by
    simp [coeff] at h
  let hdsq : ∀ x z m, (∑ y, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0 :=
    fun _ _ _ => by simp [coeff]
  let Cinf := cfInfinityComplex gr coeff hfin hgr hdsq
  let Cplus := cfPlusComplex gr coeff hgr hdsq
  have hdInf : ∀ a b, Cinf.d a b = 0 := mkGradedChainComplex_d_eq_zero_of _ _ _ _
    (cfInfinityDiff_eq_zero_of _ hfin (floerCoefficient_lensSpace_eq_zero 1 1 0))
  have hdPlus : ∀ a b, Cplus.d a b = 0 := mkGradedChainComplex_d_eq_zero_of _ _ _ _
    (cfPlusDiff_eq_zero_of _ (floerCoefficient_lensSpace_eq_zero 1 1 0))
  constructor
  · rintro ⟨k, hk, _, hy⟩
    have : Nontrivial (Cplus.homology k) := ⟨⟨_, 0, hy⟩⟩
    have hXne : Nontrivial (cfPlusSubmodule gr k) :=
      (Cplus.XIsoHomologyOfDEqZero k (hdPlus _ _) (hdPlus _ _)).toLinearEquiv.nontrivial
    obtain ⟨c, hc⟩ := exists_ne (0 : cfPlusSubmodule gr k)
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.mpr fun h0 => hc (Subtype.ext h0)
    have hpk := mem_cfPlusSubmodule_iff.mp c.2 p hp
    refine ⟨p.2, ?_⟩; dsimp only [gr] at hpk; rw [← hk, zero_add, ← hpk, zero_add]; push_cast; rfl
  · rintro ⟨m, rfl⟩
    refine ⟨2 * (m : ℤ), by push_cast; ring, ?_⟩
    let k : ℤ := 2 * (m : ℤ); let x₀ := lensSpaceGenerator 1 1 0 0
    let genInf : Cinf.X k := ⟨Finsupp.single (x₀, (m : ℤ)) 1,
      single_mem_cfInfinitySubmodule_of_eq 1 (by dsimp only [gr]; ring)⟩
    let isoInf := Cinf.XIsoHomologyOfDEqZero k (hdInf _ _) (hdInf _ _)
    let isoPlus := Cplus.XIsoHomologyOfDEqZero k (hdPlus _ _) (hdPlus _ _)
    refine ⟨isoInf.hom genInf, fun h0 => ?_⟩
    have hnat := HomologicalComplex.XIsoHomologyOfDEqZero_hom_naturality
      (piPlusMap gr coeff hfin hgr hdsq) k (hdInf _ _) (hdInf _ _) (hdPlus _ _) (hdPlus _ _)
    have hmap : (HomologicalComplex.homologyMap (piPlusMap gr coeff hfin hgr hdsq) k).hom
        (isoInf.hom genInf) = isoPlus.hom ((piPlusMap gr coeff hfin hgr hdsq).f k genInf) := by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) genInf
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h; exact h.symm
    rw [hmap] at h0
    have hfx0 : (piPlusMap gr coeff hfin hgr hdsq).f k genInf = 0 :=
      isoPlus.toLinearEquiv.injective (by simpa using h0)
    have hval := congrArg (fun u : cfPlusSubmodule gr k => u.1 (x₀, m)) hfx0
    change piPlusLinear (Finsupp.single (x₀, (m : ℤ)) 1) (x₀, m) = 0 at hval
    rw [piPlusLinear_apply, Finsupp.single_eq_same] at hval; exact one_ne_zero hval

private lemma cfHat_finrank_zero_of_zero {G : Type u} [Fintype G] (coeff : G → G → ℕ → ZMod 2)
    (hgr : ∀ x y n, coeff x y n ≠ 0 → (0 : ℤ) - 0 = 1 - 2 * (n : ℤ))
    (hdsq : ∀ x z m, (∑ y : G, ∑ n ∈ Finset.range (m + 1), coeff x y n * coeff y z (m - n)) = 0)
    (h0 : ∀ x y n, coeff x y n = 0) :
    Module.finrank (ZMod 2) (HFHat (fun _ : G => (0 : ℤ)) coeff hgr hdsq 0) = Fintype.card G := by
  let Chat := cfHatComplex (fun _ : G => (0 : ℤ)) coeff hgr hdsq
  have hd_zero : ∀ a b, Chat.d a b = 0 :=
    mkGradedChainComplex_d_eq_zero_of _ _ _ _ (cfHatDiff_eq_zero_of _ h0)
  let isoH := (Chat.XIsoHomologyOfDEqZero 0 (hd_zero _ _) (hd_zero _ _)).toLinearEquiv
  have htop : cfHatSubmodule (fun _ : G => (0 : ℤ)) 0 = ⊤ := by ext c; simp [mem_cfHatSubmodule_iff]
  let eSub : Chat.X 0 ≃ₗ[ZMod 2] (G →₀ ZMod 2) :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  rw [← isoH.finrank_eq,
    (eSub.trans (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) G)).finrank_eq,
    Module.finrank_pi]

/-- On the canonical genus-one Heegaard diagram `lensSpace p q r` (`p > 0`) with `χ = 1`, the hat
Heegaard Floer homology `HF^hat(L(p, q))` has `ZMod 2`-dimension `p`. -/
theorem finrank_hfHat_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p) :
    Module.finrank (ZMod 2) (HFHat (fun _ : (lensSpace p q r).Generator => (0 : ℤ))
      (floerCoefficient (lensSpace p q r) 1)
      (fun _ _ _ h => by simp [floerCoefficient_lensSpace_eq_zero] at h)
      (fun _ _ _ => by simp [floerCoefficient_lensSpace_eq_zero]) 0) = p := by
  rw [cfHat_finrank_zero_of_zero (floerCoefficient (lensSpace p q r) 1) _ _
    (floerCoefficient_lensSpace_eq_zero p q r), Fintype.card_congr (Equiv.ofBijective
      (lensSpaceGenerator p q r) (@lensSpaceGenerator_bijective p _ q r)).symm, ZMod.card]

/-- Each `Spin^c` summand of `HF^hat(lensSpace p q r)` has `ZMod 2`-dimension `1`. -/
theorem finrank_spinc_hfHat_lensSpace (p : ℕ) [NeZero p] (q : (ZMod p)ˣ) (r : ZMod p)
    (s : (lensSpace p q r).SpincQuotient) :
    Module.finrank (ZMod 2) (HFHat (fun _ : SpincGenerator (lensSpace p q r) s => (0 : ℤ))
      (spincFloerCoefficient (lensSpace p q r) 1 s)
      (fun _ _ _ h => by simp [spincFloerCoefficient] at h)
      (fun _ _ _ => by simp [spincFloerCoefficient]) 0) = 1 := by
  obtain ⟨x₀, hx₀⟩ := (lensSpace p q r).spincMk_surjective s
  have hsub : Subsingleton (SpincGenerator (lensSpace p q r) s) := ⟨fun a b => Subtype.ext <|
    (exists_isDomainBetween_lensSpace_iff (p := p) (q := q) (r := r)).mp
      ((lensSpace p q r).sameSpinc_iff_exists_isDomainBetween.mp
        ((lensSpace p q r).spincMk_eq_iff.mp (a.2.trans b.2.symm)))⟩
  let _ : Unique (SpincGenerator (lensSpace p q r) s) :=
    ⟨⟨⟨x₀, hx₀⟩⟩, fun _ => Subsingleton.elim _ _⟩
  rw [cfHat_finrank_zero_of_zero (spincFloerCoefficient (lensSpace p q r) 1 s) _ _
    (fun x y n => floerCoefficient_lensSpace_eq_zero p q r x.1 y.1 n), Fintype.card_unique]

end Computations

/-! ## Section 5: Mapping Cone and the Ozsváth–Szabó Surgery Exact Triangle -/

section SurgeryTriangle

variable {C₀ C₁ C₂ : CochainComplex (ModuleCat.{u} (ZMod 2)) ℤ}

private lemma range_eq_ker_of_iso {X₁ X₂ X₃ Y₁ Y₂ Y₃ : ModuleCat.{u} (ZMod 2)}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {f' : Y₁ ⟶ Y₂} {g' : Y₂ ⟶ Y₃}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃)
    (hf : f' = e₁.inv ≫ f ≫ e₂.hom) (hg : g' = e₂.inv ≫ g ≫ e₃.hom)
    (hex : LinearMap.range f.hom = LinearMap.ker g.hom) :
    LinearMap.range f'.hom = LinearMap.ker g'.hom := by
  ext y; rw [hf, hg]
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply]
  have he2_inv : ∀ w, e₂.inv.hom (e₂.hom.hom w) = w := fun w => by simp
  have he2_hom : ∀ w, e₂.hom.hom (e₂.inv.hom w) = w := fun w => by simp
  have he1_inv : ∀ w, e₁.inv.hom (e₁.hom.hom w) = w := fun w => by simp
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩
    have hx : g.hom (f.hom (e₁.inv.hom x)) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨_, rfl⟩)
    rw [he2_inv, hx, map_zero]
  · obtain ⟨z, hz⟩ := hex ▸ LinearMap.mem_ker.mpr ((ModuleCat.mono_iff_injective e₃.hom).mp
      inferInstance (by simpa [map_zero] using hy))
    exact ⟨e₁.hom.hom z, by rw [he1_inv, hz, he2_hom]⟩

/-- Given cochain maps `f₁ : C₀ ⟶ C₁`, `f₂ : C₁ ⟶ C₂`, and a nullhomotopy
`h : Homotopy (f₁ ≫ f₂) 0`, the induced cochain map `CochainComplex.mappingCone f₁ ⟶ C₂` built
via Mathlib's `CochainComplex.mappingCone.desc`. -/
noncomputable def coneComparisonMap (f₁ : C₀ ⟶ C₁) (f₂ : C₁ ⟶ C₂)
    (h : Homotopy (f₁ ≫ f₂) 0) : CochainComplex.mappingCone f₁ ⟶ C₂ :=
  CochainComplex.mappingCone.desc f₁ (CochainComplex.HomComplex.Cochain.ofHomotopy h) f₂
    (by simp [CochainComplex.HomComplex.δ_ofHomotopy])

/-- Precomposing `coneComparisonMap f₁ f₂ h` with `CochainComplex.mappingCone.inr f₁` gives `f₂`. -/
@[simp] theorem coneComparisonMap_inr (f₁ : C₀ ⟶ C₁) (f₂ : C₁ ⟶ C₂) (h : Homotopy (f₁ ≫ f₂) 0) :
    CochainComplex.mappingCone.inr f₁ ≫ coneComparisonMap f₁ f₂ h = f₂ :=
  CochainComplex.mappingCone.inr_desc f₁ _ f₂ _

/-- The connecting homomorphism `δ : H^{n₀}(C₂) ⟶ H^{n₁}(C₀)` (for `n₀ + 1 = n₁`) obtained by
transporting the distinguished-triangle connecting map of `CochainComplex.mappingCone.triangleh f₁`
along an isomorphism `e : (CochainComplex.mappingCone f₁).homology n₀ ≅ C₂.homology n₀`. -/
noncomputable def surgeryConnectingMap (f₁ : C₀ ⟶ C₁) {n₀ n₁ : ℤ} (hn : n₀ + 1 = n₁)
    (e : (CochainComplex.mappingCone f₁).homology n₀ ≅ C₂.homology n₀) :
    C₂.homology n₀ ⟶ C₀.homology n₁ :=
  let fac := HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} (ZMod 2)) (ComplexShape.up ℤ)
  e.inv ≫ ((fac n₀).app (CochainComplex.mappingCone f₁)).inv ≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} (ZMod 2)) (ComplexShape.up ℤ)
      0).homologySequenceδ (CochainComplex.mappingCone.triangleh f₁) n₀ n₁ hn ≫
    ((fac n₁).app C₀).hom

/-- **Ozsváth–Szabó Triangle Detection / Surgery Exact Triangle**:
Given cochain maps `f₁ : C₀ ⟶ C₁`, `f₂ : C₁ ⟶ C₂` with a nullhomotopy `h : Homotopy (f₁ ≫ f₂) 0`
such that `coneComparisonMap f₁ f₂ h : Cone(f₁) ⟶ C₂` induces an isomorphism
`e : H^{n₀}(Cone(f₁)) ≅ H^{n₀}(C₂)` matching `HomologicalComplex.homologyMap`, the triangle
`H^{n₀}(C₀) →[f₁_*] H^{n₀}(C₁) →[f₂_*] H^{n₀}(C₂) →[δ] H^{n₁}(C₀)` is exact at all three
vertices. -/
theorem surgery_exact_triangle (f₁ : C₀ ⟶ C₁) (f₂ : C₁ ⟶ C₂)
    (h : Homotopy (f₁ ≫ f₂) 0) {n₀ n₁ : ℤ} (hn : n₀ + 1 = n₁)
    (e : (CochainComplex.mappingCone f₁).homology n₀ ≅ C₂.homology n₀)
    (he : e.hom = HomologicalComplex.homologyMap (coneComparisonMap f₁ f₂ h) n₀) :
    LinearMap.range (HomologicalComplex.homologyMap f₁ n₀).hom =
      LinearMap.ker (HomologicalComplex.homologyMap f₂ n₀).hom ∧
    LinearMap.range (HomologicalComplex.homologyMap f₂ n₀).hom =
      LinearMap.ker (surgeryConnectingMap f₁ hn e).hom ∧
    LinearMap.range (surgeryConnectingMap f₁ hn e).hom =
      LinearMap.ker (HomologicalComplex.homologyMap f₁ n₁).hom := by
  let F := HomotopyCategory.homologyFunctor (ModuleCat.{u} (ZMod 2)) (ComplexShape.up ℤ) 0
  let fac := HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} (ZMod 2)) (ComplexShape.up ℤ)
  let T := CochainComplex.mappingCone.triangleh f₁
  have hT : T ∈ Pretriangulated.distinguishedTriangles :=
    HomotopyCategory.mappingCone_triangleh_distinguished f₁
  have hf₂_eq : HomologicalComplex.homologyMap f₂ n₀ =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.inr f₁) n₀ ≫ e.hom := by
    rw [he, ← HomologicalComplex.homologyMap_comp, coneComparisonMap_inr]
  have hnat₁ : ∀ {m : ℤ}, HomologicalComplex.homologyMap f₁ m =
      ((fac m).app C₀).inv ≫ (F.shift m).map T.mor₁ ≫ ((fac m).app C₁).hom := fun {m} => by
    rw [Iso.eq_inv_comp]; exact ((fac m).hom.naturality f₁).symm
  have hnat₂ : HomologicalComplex.homologyMap f₂ n₀ = ((fac n₀).app C₁).inv ≫
      (F.shift n₀).map T.mor₂ ≫ (((fac n₀).app (CochainComplex.mappingCone f₁)).trans e).hom := by
    rw [hf₂_eq, Iso.trans_hom, Iso.eq_inv_comp, ← Category.assoc]
    exact congrArg (· ≫ e.hom) ((fac n₀).hom.naturality (CochainComplex.mappingCone.inr f₁)).symm
  have hδ : surgeryConnectingMap f₁ hn e =
      (((fac n₀).app (CochainComplex.mappingCone f₁)).trans e).inv ≫
        F.homologySequenceδ T n₀ n₁ hn ≫ ((fac n₁).app C₀).hom := by
    dsimp only [surgeryConnectingMap, Iso.trans_inv, F, fac, T]; simp only [Category.assoc]
  exact ⟨
    range_eq_ker_of_iso ((fac n₀).app C₀) ((fac n₀).app C₁)
      (((fac n₀).app (CochainComplex.mappingCone f₁)).trans e) hnat₁ hnat₂
      (Functor.homologySequence_exact₂ F T hT n₀).moduleCat_range_eq_ker,
    range_eq_ker_of_iso ((fac n₀).app C₁)
      (((fac n₀).app (CochainComplex.mappingCone f₁)).trans e) ((fac n₁).app C₀) hnat₂ hδ
      (Functor.homologySequence_exact₃ F T hT n₀ n₁ hn).moduleCat_range_eq_ker,
    range_eq_ker_of_iso (((fac n₀).app (CochainComplex.mappingCone f₁)).trans e)
      ((fac n₁).app C₀) ((fac n₁).app C₁) hδ hnat₁
      (Functor.homologySequence_exact₁ F T hT n₀ n₁ hn).moduleCat_range_eq_ker⟩

end SurgeryTriangle

end PaperLib.LowDimTopology.Heegaard.OzsvathSzaboThreeManifold
