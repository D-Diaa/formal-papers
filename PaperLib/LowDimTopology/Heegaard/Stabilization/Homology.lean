/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Heegaard.Stabilization.Basic
public import PaperLib.KnotTheory.FloerHomology.HeegaardAlexander

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chain Complex Isomorphism, Hat Homology Invariance, and Iterated Stabilization

Building on `PaperLib.LowDimTopology.Heegaard.Stabilization.Basic` and
`PaperLib.KnotTheory.FloerHomology.HeegaardAlexander`, this module establishes chain-level and
homology-level invariance of combinatorial hat Heegaard Floer homology under index-one and `k`-fold
iterated punctured-torus stabilization:

1. **Chain complex isomorphism (`stabilizeChainLinearEquiv`)**: induces a canonical `ZMod 2`-linear
   isomorphism on generator chain modules via
   `Finsupp.domLCongr (H.stabilizeGeneratorEquiv r₀)`.
2. **Hat homology invariance (`stabilizeHatHomologyLinearEquiv`)**: proves strict equality of
   `hatDomains` and `hatCoefficient`, chain-map intertwining with `hatDifferential`, linear
   isomorphisms on `hatCycles` and `hatHomology`, dimension preservation
   `finrank_hatHomology_stabilize`, and preservation of vanishing and square-zero differentials.
3. **Iterated `k`-fold stabilization and high-genus witnesses (`stabilizeIter`, `stabilizeChiIter`,
   `stabilizeIterHatHomologyLinearEquiv`)**: iterates stabilization `k` times along any region
   sequence `r : Fin k → Region` and constructs arbitrary-genus `(1 + k)` witnesses on
   `circleTimesSphere 0`, `lensSpace`, and singly pointed `trefoil`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.HeegaardRegionSystem.Homology.stabilizeChainLinearEquiv`: canonical `ZMod 2`-linear
  chain isomorphism induced by `stabilizeGeneratorEquiv`.
- `PaperLib.HeegaardRegionSystem.Homology.stabilizeHatCyclesLinearEquiv`: induced `ZMod 2`-linear
  isomorphism on hat cycles.
- `PaperLib.HeegaardRegionSystem.Homology.stabilizeHatHomologyLinearEquiv`: induced `ZMod 2`-linear
  isomorphism on hat Heegaard Floer homology.
- `PaperLib.HeegaardRegionSystem.Homology.IteratedOption`,
  `PaperLib.HeegaardRegionSystem.Homology.instFintypeIteratedOption`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeIter`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeChiIter`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeIterGeneratorEquiv`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeIterHatHomologyLinearEquiv`: `k`-fold iterated
  stabilization data, generator bijection, and hat homology isomorphism.

## Main results

- `PaperLib.HeegaardRegionSystem.Homology.isDomainBetween_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.Homology.weaklyAdmissible_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.Homology.cornerCount_stabilize_eq`,
  `PaperLib.HeegaardRegionSystem.Homology.maslovIndex_stabilize`,
  `PaperLib.HeegaardRegionSystem.Homology.isNice_stabilize_iff`: single-step stabilization
  invariance of connecting domains, weak admissibility, corner counts, Maslov index, and niceness.
- `PaperLib.HeegaardRegionSystem.Homology.hatDomains_stabilize`,
  `PaperLib.HeegaardRegionSystem.Homology.hatCoefficient_stabilize`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeChainLinearEquiv_comp_hatDifferential`,
  `PaperLib.HeegaardRegionSystem.Homology.stabilizeChainLinearEquiv_hatDifferential`,
  `PaperLib.HeegaardRegionSystem.Homology.finrank_hatHomology_stabilize`,
  `PaperLib.HeegaardRegionSystem.Homology.hatDifferential_stabilize_eq_zero_iff`,
  `PaperLib.HeegaardRegionSystem.Homology.hatDifferential_stabilize_comp_self_eq_zero_iff`:
  chain-map intertwining, hat homology invariance, and vanishing/square-zero equivalences.
- `PaperLib.HeegaardRegionSystem.Homology.weaklyAdmissible_stabilizeIter_iff`,
  `PaperLib.HeegaardRegionSystem.Homology.isNice_stabilizeIter_iff`,
  `PaperLib.HeegaardRegionSystem.Homology.finrank_hatHomology_stabilizeIter`: iterated
  stabilization invariance for weak admissibility, niceness, and hat homology dimension.
- `isNice_and_finrank_hatHomology_circleTimesSphere_stabilizeIter`,
  `finrank_hatHomology_lensSpace_stabilizeIter`, and
  `hatDifferential_ne_zero_and_finrank_trefoil_unit_torus_stabilizeIter` (in
  `PaperLib.HeegaardRegionSystem.Homology`): arbitrary-genus `(1 + k)` witnesses on
  `circleTimesSphere 0`, `lensSpace`, and singly pointed `trefoil`.

## References

- P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), no. 3, 1027--1158,
  doi:10.4007/annals.2004.159.1027.
- S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), no. 2, 1213--1236, doi:10.4007/annals.2010.171.1213.
- P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/208.
-/

public section

namespace PaperLib.HeegaardRegionSystem.Homology

open TauCeti.HeegaardRegionSystem

section StabilizationHelpers

private theorem alphaArcBoundary_alphaBoundary_stabilize_none {n : ℕ}
    {Point Region Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (r₀ : Region) (D : Region → ℤ) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) none = 0 := by
  simp

private theorem alphaArcBoundary_alphaBoundary_stabilize_some {n : ℕ}
    {Point Region Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (r₀ : Region) (D : Region → ℤ) (p : Point) :
    (H.stabilize r₀).alphaArcBoundary ((H.stabilize r₀).alphaBoundary D) (some p) =
      H.alphaArcBoundary (H.alphaBoundary D) p := by
  simp

private theorem betaArcBoundary_betaBoundary_stabilize_none {n : ℕ}
    {Point Region Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (r₀ : Region) (D : Region → ℤ) :
    (H.stabilize r₀).betaArcBoundary ((H.stabilize r₀).betaBoundary D) none = 0 := by
  simp

private theorem betaArcBoundary_betaBoundary_stabilize_some {n : ℕ}
    {Point Region Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (r₀ : Region) (D : Region → ℤ) (p : Point) :
    (H.stabilize r₀).betaArcBoundary ((H.stabilize r₀).betaBoundary D) (some p) =
      H.betaArcBoundary (H.betaBoundary D) p := by
  simp

/-- Connecting domains between corresponding generators are preserved and reflected by
index-one stabilization at any region `r₀`. -/
theorem isDomainBetween_stabilize_iff {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region)
    (x y : H.Generator) (D : Region → ℤ) :
    (H.stabilize r₀).IsDomainBetween ((H.stabilizeGeneratorEquiv r₀).symm x)
      ((H.stabilizeGeneratorEquiv r₀).symm y) D ↔ H.IsDomainBetween x y D := by
  have hgen : ∀ z : H.Generator,
      (H.stabilize r₀).generatorChain ((H.stabilizeGeneratorEquiv r₀).symm z) =
        Option.elim' 1 (H.generatorChain z) := fun z ↦
    H.toHeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm z
  rw [isDomainBetween_iff, isDomainBetween_iff, hgen, hgen]
  simp only [funext_iff, Option.forall, Pi.sub_apply, Option.elim'_none, Option.elim'_some,
    alphaArcBoundary_alphaBoundary_stabilize_none, alphaArcBoundary_alphaBoundary_stabilize_some,
    betaArcBoundary_betaBoundary_stabilize_none, betaArcBoundary_betaBoundary_stabilize_some,
    sub_self, true_and]

/-- Index-one stabilization at any region `r₀` preserves and reflects weak admissibility. -/
theorem weaklyAdmissible_stabilize_iff {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region) :
    (H.stabilize r₀).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  have hper : (H.stabilize r₀).periodicDomains = H.periodicDomains := by
    ext P
    simp [mem_periodicDomains_iff, funext_iff, Option.forall]
  simp [weaklyAdmissible_iff, hper]

private theorem pointMeasure_stabilize_none {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region) (D : Region → ℤ) :
    (H.stabilize r₀).pointMeasure D none = D r₀ := by
  rw [pointMeasure_apply]
  simp only [stabilize_alphaNext_symm_none, stabilize_alphaLeft_none, stabilize_alphaRight_none]
  ring

private theorem pointMeasure_stabilize_some {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region) (D : Region → ℤ)
    (p : Point) :
    (H.stabilize r₀).pointMeasure D (some p) = H.pointMeasure D p := by
  rw [pointMeasure_apply, pointMeasure_apply]
  simp only [stabilize_alphaNext_symm_some, stabilize_alphaLeft_some, stabilize_alphaRight_some]

private theorem generatorPointMeasure_stabilize {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (r₀ : Region) (x : H.Generator)
    (D : Region → ℤ) :
    (H.stabilize r₀).generatorPointMeasure ((H.stabilizeGeneratorEquiv r₀).symm x) D =
      H.generatorPointMeasure x D + D r₀ := by
  rw [generatorPointMeasure_apply, Fin.sum_univ_castSucc, generatorPointMeasure_apply]
  have hcast : ∀ i : Fin n,
      (H.stabilize r₀).point ((H.stabilizeGeneratorEquiv r₀).symm x) i.castSucc =
        some (H.point x i) :=
    H.toHeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_castSucc x
  have hlast :
      (H.stabilize r₀).point ((H.stabilizeGeneratorEquiv r₀).symm x) (Fin.last n) = none :=
    H.toHeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_last x
  simp only [hcast, hlast, pointMeasure_stabilize_some, pointMeasure_stabilize_none]

private theorem cornerCount_stabilize_eq {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] (r₀ r : Region) :
    (H.stabilize r₀).cornerCount r = H.cornerCount r + if r₀ = r then 4 else 0 := by
  have hnone : ∀ j : Fin 4, (H.stabilize r₀).cornerRegion none j = r₀ := fun j ↦ by
    fin_cases j <;> simp [cornerRegion_eq]
  have hsome : ∀ (p : Point) (j : Fin 4),
      (H.stabilize r₀).cornerRegion (some p) j = H.cornerRegion p j :=
    fun p j ↦ by fin_cases j <;> simp [cornerRegion_eq]
  rw [cornerCount_eq_card, cornerCount_eq_card]
  have h1 :
      (Finset.univ.filter fun c : Option Point × Fin 4 ↦
        (H.stabilize r₀).cornerRegion c.1 c.2 = r).card =
      ∑ q : Option Point, ∑ j : Fin 4,
        if (H.stabilize r₀).cornerRegion q j = r then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have h2 :
      (Finset.univ.filter fun c : Point × Fin 4 ↦ H.cornerRegion c.1 c.2 = r).card =
      ∑ p : Point, ∑ j : Fin 4, if H.cornerRegion p j = r then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [h1, h2, Fintype.sum_option]
  simp only [hnone, hsome, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> omega

private theorem cornerCount_stabilize_of_ne {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] {r₀ r : Region} (hne : r ≠ r₀) :
    (H.stabilize r₀).cornerCount r = H.cornerCount r := by
  rw [cornerCount_stabilize_eq H r₀ r, ite_eq_right hne.symm, add_zero]

private theorem maslovIndex_stabilize {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] [Fintype Region]
    (χ : Region → ℤ) (r₀ : Region) (x y : H.Generator) (D : Region → ℤ) :
    (H.stabilize r₀).maslovIndex (H.stabilizeChi χ r₀)
      ((H.stabilizeGeneratorEquiv r₀).symm x)
      ((H.stabilizeGeneratorEquiv r₀).symm y) D = H.maslovIndex χ x y D := by
  have heuler :
      (H.stabilize r₀).eulerMeasure (H.stabilizeChi χ r₀) D =
        H.eulerMeasure χ D - 2 * D r₀ := by
    rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
      Fintype.sum_option]
    have h1 := Finset.add_sum_erase Finset.univ
      (fun r ↦ (H.stabilizeChi χ r₀ r : ℚ) * D r) (Finset.mem_univ r₀)
    have h2 := Finset.add_sum_erase Finset.univ
      (fun r ↦ (χ r : ℚ) * D r) (Finset.mem_univ r₀)
    have herase :
        ∑ r ∈ Finset.univ.erase r₀, (H.stabilizeChi χ r₀ r : ℚ) * D r =
          ∑ r ∈ Finset.univ.erase r₀, (χ r : ℚ) * D r :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [stabilizeChi_of_ne H χ (Finset.ne_of_mem_erase hr)]
    rw [stabilizeChi_self, herase] at h1
    push_cast at h1
    simp only [pointMeasure_stabilize_none, pointMeasure_stabilize_some]
    linarith
  rw [maslovIndex_apply, maslovIndex_apply, heuler,
    generatorPointMeasure_stabilize, generatorPointMeasure_stabilize]
  ring

private theorem isNice_stabilize_iff {n : ℕ} {Point Region Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    [Fintype Point] [DecidableEq Region] {χ : Region → ℤ} {r₀ : Region}
    (hb : ∃ z, H.basepoint z = r₀) :
    (H.stabilize r₀).IsNice (H.stabilizeChi χ r₀) ↔ H.IsNice χ := by
  obtain ⟨z₀, hz₀⟩ := hb
  rw [isNice_iff, isNice_iff]
  refine forall_congr' fun r ↦ ?_
  simp only [stabilize_basepoint]
  refine imp_congr_right fun hr ↦ ?_
  have hne : r ≠ r₀ := fun h ↦ hr z₀ (hz₀.trans h.symm)
  rw [stabilizeChi_of_ne H χ hne, cornerCount_stabilize_of_ne H hne]

end StabilizationHelpers

/-! ### Chain complex isomorphism and hat homology invariance under stabilization -/

section ChainEquiv

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)

/-- Explicit `ZMod 2`-linear isomorphism between the finitely supported generator chain modules of
`H.stabilize r₀` and `H`, induced by `H.stabilizeGeneratorEquiv r₀`. -/
noncomputable def stabilizeChainLinearEquiv (r₀ : Region) :
    ((H.stabilize r₀).Generator →₀ ZMod 2) ≃ₗ[ZMod 2] (H.Generator →₀ ZMod 2) :=
  Finsupp.domLCongr (H.stabilizeGeneratorEquiv r₀)

/-- Defining formula for `PaperLib.HeegaardRegionSystem.Homology.stabilizeChainLinearEquiv`. -/
theorem stabilizeChainLinearEquiv_def (r₀ : Region) :
    stabilizeChainLinearEquiv H r₀ = Finsupp.domLCongr (H.stabilizeGeneratorEquiv r₀) := by rfl

/-- Action of `stabilizeChainLinearEquiv H r₀` on a basis singleton `Finsupp.single g a`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_single (r₀ : Region)
    (g : (H.stabilize r₀).Generator) (a : ZMod 2) :
    stabilizeChainLinearEquiv H r₀ (Finsupp.single g a) =
      Finsupp.single (H.stabilizeGeneratorEquiv r₀ g) a :=
  Finsupp.domLCongr_single (H.stabilizeGeneratorEquiv r₀) g a

/-- Action of `(stabilizeChainLinearEquiv H r₀).symm` on a basis singleton `Finsupp.single x a`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_symm_single (r₀ : Region) (x : H.Generator) (a : ZMod 2) :
    (stabilizeChainLinearEquiv H r₀).symm (Finsupp.single x a) =
      Finsupp.single ((H.stabilizeGeneratorEquiv r₀).symm x) a := by
  rw [stabilizeChainLinearEquiv_def, Finsupp.domLCongr_symm]
  exact Finsupp.domLCongr_single (H.stabilizeGeneratorEquiv r₀).symm x a

/-- Coordinate evaluation of `stabilizeChainLinearEquiv H r₀ c` at a generator `x`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_apply (r₀ : Region)
    (c : (H.stabilize r₀).Generator →₀ ZMod 2) (x : H.Generator) :
    stabilizeChainLinearEquiv H r₀ c x = c ((H.stabilizeGeneratorEquiv r₀).symm x) := by
  rw [stabilizeChainLinearEquiv_def, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]

/-- Coordinate evaluation of `(stabilizeChainLinearEquiv H r₀).symm c` at a stabilized generator
`g`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_symm_apply (r₀ : Region)
    (c : H.Generator →₀ ZMod 2) (g : (H.stabilize r₀).Generator) :
    (stabilizeChainLinearEquiv H r₀).symm c g = c (H.stabilizeGeneratorEquiv r₀ g) := by
  rw [stabilizeChainLinearEquiv_def, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm]

end ChainEquiv

section HatHomologyInvariance

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
  [Fintype Point] [DecidableEq Region] [Fintype Region]

/-- Counted index-one positive domains avoiding the basepoints are strictly identical on
`(H.stabilize r₀, H.stabilizeChi χ r₀)` and `(H, χ)` for any region `r₀`. -/
@[simp, grind =]
theorem hatDomains_stabilize (χ : Region → ℤ) (r₀ : Region) (x y : H.Generator) :
    (H.stabilize r₀).hatDomains (H.stabilizeChi χ r₀)
      ((H.stabilizeGeneratorEquiv r₀).symm x)
      ((H.stabilizeGeneratorEquiv r₀).symm y) =
      H.hatDomains χ x y := by
  ext D
  rw [mem_hatDomains_iff, mem_hatDomains_iff]
  simp only [isDomainBetween_stabilize_iff, stabilize_basepoint, maslovIndex_stabilize]

/-- Modulo-two hat matrix coefficients are strictly invariant under stabilization at `r₀`. -/
@[simp, grind =]
theorem hatCoefficient_stabilize (χ : Region → ℤ) (r₀ : Region) (x y : H.Generator) :
    (H.stabilize r₀).hatCoefficient (H.stabilizeChi χ r₀)
      ((H.stabilizeGeneratorEquiv r₀).symm x)
      ((H.stabilizeGeneratorEquiv r₀).symm y) =
      H.hatCoefficient χ x y := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_stabilize H χ r₀ x y]

/-- Forward `hatCoefficient` identity on arbitrary stabilized generators via
`stabilizeGeneratorEquiv`. -/
theorem hatCoefficient_stabilize_apply (χ : Region → ℤ) (r₀ : Region)
    (g g' : (H.stabilize r₀).Generator) :
    (H.stabilize r₀).hatCoefficient (H.stabilizeChi χ r₀) g g' =
      H.hatCoefficient χ (H.stabilizeGeneratorEquiv r₀ g) (H.stabilizeGeneratorEquiv r₀ g') := by
  have hg := (H.stabilizeGeneratorEquiv r₀).symm_apply_apply g
  have hg' := (H.stabilizeGeneratorEquiv r₀).symm_apply_apply g'
  conv_lhs => rw [← hg, ← hg']
  exact hatCoefficient_stabilize H χ r₀
    (H.stabilizeGeneratorEquiv r₀ g) (H.stabilizeGeneratorEquiv r₀ g')

/-- **Chain-map intertwining of `hatDifferential` under stabilization**: the linear equivalence
`stabilizeChainLinearEquiv H r₀` intertwines
`(H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀)` with `H.hatDifferential χ`. -/
theorem stabilizeChainLinearEquiv_comp_hatDifferential (χ : Region → ℤ) (r₀ : Region) :
    (stabilizeChainLinearEquiv H r₀).toLinearMap ∘ₗ
        (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) =
      H.hatDifferential χ ∘ₗ (stabilizeChainLinearEquiv H r₀).toLinearMap := by
  ext g y
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply,
    stabilizeChainLinearEquiv_apply, hatDifferential_single_apply,
    stabilizeChainLinearEquiv_single, hatCoefficient_stabilize_apply H χ r₀ g,
    Equiv.apply_symm_apply]

/-- Pointwise chain-map identity for `stabilizeChainLinearEquiv H r₀` and `hatDifferential`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_hatDifferential (χ : Region → ℤ) (r₀ : Region)
    (c : (H.stabilize r₀).Generator →₀ ZMod 2) :
    stabilizeChainLinearEquiv H r₀ ((H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) c) =
      H.hatDifferential χ (stabilizeChainLinearEquiv H r₀ c) :=
  LinearMap.congr_fun (stabilizeChainLinearEquiv_comp_hatDifferential H χ r₀) c

/-- Pointwise chain-map identity for `(stabilizeChainLinearEquiv H r₀).symm` and
`hatDifferential`. -/
@[simp, grind =]
theorem stabilizeChainLinearEquiv_symm_hatDifferential (χ : Region → ℤ) (r₀ : Region)
    (c : H.Generator →₀ ZMod 2) :
    (stabilizeChainLinearEquiv H r₀).symm (H.hatDifferential χ c) =
      (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀)
        ((stabilizeChainLinearEquiv H r₀).symm c) := by
  apply (stabilizeChainLinearEquiv H r₀).injective
  rw [LinearEquiv.apply_symm_apply, stabilizeChainLinearEquiv_hatDifferential H χ r₀,
    LinearEquiv.apply_symm_apply]

/-- A chain on `H.stabilize r₀` is a hat cycle if and only if its image under
`stabilizeChainLinearEquiv H r₀` is a hat cycle on `H`. -/
@[grind =]
theorem stabilizeChainLinearEquiv_mem_hatCycles_iff (χ : Region → ℤ) (r₀ : Region)
    (c : (H.stabilize r₀).Generator →₀ ZMod 2) :
    stabilizeChainLinearEquiv H r₀ c ∈ H.hatCycles χ ↔
      c ∈ (H.stabilize r₀).hatCycles (H.stabilizeChi χ r₀) := by
  rw [mem_hatCycles_iff, mem_hatCycles_iff, ← stabilizeChainLinearEquiv_hatDifferential H χ r₀ c,
    LinearEquiv.map_eq_zero_iff]

/-- A chain on `H` is a hat cycle if and only if its inverse image under
`stabilizeChainLinearEquiv H r₀` is a hat cycle on `H.stabilize r₀`. -/
@[grind =]
theorem stabilizeChainLinearEquiv_symm_mem_hatCycles_iff (χ : Region → ℤ) (r₀ : Region)
    (c : H.Generator →₀ ZMod 2) :
    (stabilizeChainLinearEquiv H r₀).symm c ∈ (H.stabilize r₀).hatCycles (H.stabilizeChi χ r₀) ↔
      c ∈ H.hatCycles χ := by
  rw [← stabilizeChainLinearEquiv_mem_hatCycles_iff H χ r₀, LinearEquiv.apply_symm_apply]

/-- `stabilizeChainLinearEquiv H r₀` maps `hatBoundaries` of `H.stabilize r₀` onto `hatBoundaries`
of `H`. -/
@[grind =]
theorem stabilizeChainLinearEquiv_mem_hatBoundaries_iff (χ : Region → ℤ) (r₀ : Region)
    (c : (H.stabilize r₀).Generator →₀ ZMod 2) :
    stabilizeChainLinearEquiv H r₀ c ∈ H.hatBoundaries χ ↔
      c ∈ (H.stabilize r₀).hatBoundaries (H.stabilizeChi χ r₀) := by
  rw [mem_hatBoundaries_iff, mem_hatBoundaries_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨(stabilizeChainLinearEquiv H r₀).symm b, ?_⟩, fun ⟨b, h⟩ ↦
    ⟨stabilizeChainLinearEquiv H r₀ b, by rw [← h, stabilizeChainLinearEquiv_hatDifferential]⟩⟩
  apply (stabilizeChainLinearEquiv H r₀).injective
  rw [stabilizeChainLinearEquiv_hatDifferential H χ r₀, LinearEquiv.apply_symm_apply, hb]

/-- Induced `ZMod 2`-linear isomorphism on `hatCycles` under stabilization. -/
noncomputable def stabilizeHatCyclesLinearEquiv (χ : Region → ℤ) (r₀ : Region) :
    (H.stabilize r₀).hatCycles (H.stabilizeChi χ r₀) ≃ₗ[ZMod 2] H.hatCycles χ where
  toFun z := ⟨stabilizeChainLinearEquiv H r₀ z.1,
    (stabilizeChainLinearEquiv_mem_hatCycles_iff H χ r₀ z.1).mpr z.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun z := ⟨(stabilizeChainLinearEquiv H r₀).symm z.1,
    (stabilizeChainLinearEquiv_symm_mem_hatCycles_iff H χ r₀ z.1).mpr z.2⟩
  left_inv z := Subtype.ext ((stabilizeChainLinearEquiv H r₀).symm_apply_apply z.1)
  right_inv z := Subtype.ext ((stabilizeChainLinearEquiv H r₀).apply_symm_apply z.1)

/-- Underlying generator chain of `stabilizeHatCyclesLinearEquiv H χ r₀ z`. -/
@[simp, grind =]
theorem coe_stabilizeHatCyclesLinearEquiv_apply (χ : Region → ℤ) (r₀ : Region)
    (z : (H.stabilize r₀).hatCycles (H.stabilizeChi χ r₀)) :
    (stabilizeHatCyclesLinearEquiv H χ r₀ z : H.Generator →₀ ZMod 2) =
      stabilizeChainLinearEquiv H r₀ z := by rfl

/-- Underlying stabilized generator chain of `(stabilizeHatCyclesLinearEquiv H χ r₀).symm z`. -/
@[simp, grind =]
theorem coe_stabilizeHatCyclesLinearEquiv_symm_apply (χ : Region → ℤ) (r₀ : Region)
    (z : H.hatCycles χ) :
    ((stabilizeHatCyclesLinearEquiv H χ r₀).symm z : (H.stabilize r₀).Generator →₀ ZMod 2) =
      (stabilizeChainLinearEquiv H r₀).symm z := by rfl

/-- `stabilizeHatCyclesLinearEquiv` maps `hatBoundariesInCycles` of `H.stabilize r₀` onto
`hatBoundariesInCycles` of `H`. -/
theorem map_hatBoundariesInCycles_stabilize (χ : Region → ℤ) (r₀ : Region) :
    ((H.stabilize r₀).hatBoundariesInCycles (H.stabilizeChi χ r₀)).map
      (stabilizeHatCyclesLinearEquiv H χ r₀ : _ →ₗ[ZMod 2] _) = H.hatBoundariesInCycles χ := by
  ext z
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_hatBoundariesInCycles_iff]
  refine ⟨fun ⟨w, hw, h⟩ ↦
      h ▸ (stabilizeChainLinearEquiv_mem_hatBoundaries_iff H χ r₀ w.1).mpr hw,
    fun hz ↦ ⟨(stabilizeHatCyclesLinearEquiv H χ r₀).symm z, ?_,
      (stabilizeHatCyclesLinearEquiv H χ r₀).apply_symm_apply z⟩⟩
  rwa [← stabilizeChainLinearEquiv_mem_hatBoundaries_iff H χ r₀,
    coe_stabilizeHatCyclesLinearEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Combinatorial hat Heegaard Floer homology invariance under index-one stabilization**: for
every region incidence system `H`, region Euler-characteristic assignment `χ`, and stabilization
region `r₀`, `stabilizeChainLinearEquiv H r₀` descends to a canonical `ZMod 2`-linear isomorphism
between `(H.stabilize r₀).hatHomology (H.stabilizeChi χ r₀)` and `H.hatHomology χ`. -/
noncomputable def stabilizeHatHomologyLinearEquiv (χ : Region → ℤ) (r₀ : Region) :
    (H.stabilize r₀).hatHomology (H.stabilizeChi χ r₀) ≃ₗ[ZMod 2] H.hatHomology χ :=
  Submodule.Quotient.equiv
    ((H.stabilize r₀).hatBoundariesInCycles (H.stabilizeChi χ r₀))
    (H.hatBoundariesInCycles χ) (stabilizeHatCyclesLinearEquiv H χ r₀)
    (map_hatBoundariesInCycles_stabilize H χ r₀)

/-- Action of `stabilizeHatHomologyLinearEquiv` on homology classes of stabilized hat cycles. -/
@[simp, grind =]
theorem stabilizeHatHomologyLinearEquiv_apply_mk (χ : Region → ℤ) (r₀ : Region)
    (z : (H.stabilize r₀).hatCycles (H.stabilizeChi χ r₀)) :
    stabilizeHatHomologyLinearEquiv H χ r₀
      ((H.stabilize r₀).hatHomologyMk (H.stabilizeChi χ r₀) z) =
      H.hatHomologyMk χ (stabilizeHatCyclesLinearEquiv H χ r₀ z) := by rfl

/-- Action of `(stabilizeHatHomologyLinearEquiv H χ r₀).symm` on hat homology classes of `H`. -/
@[simp, grind =]
theorem stabilizeHatHomologyLinearEquiv_symm_apply_mk (χ : Region → ℤ) (r₀ : Region)
    (z : H.hatCycles χ) :
    (stabilizeHatHomologyLinearEquiv H χ r₀).symm (H.hatHomologyMk χ z) =
      (H.stabilize r₀).hatHomologyMk (H.stabilizeChi χ r₀)
        ((stabilizeHatCyclesLinearEquiv H χ r₀).symm z) := by rfl

/-- Stabilization preserves the `ZMod 2`-dimension (`Module.finrank`) of `hatHomology`. -/
@[simp]
theorem finrank_hatHomology_stabilize (χ : Region → ℤ) (r₀ : Region) :
    Module.finrank (ZMod 2) ((H.stabilize r₀).hatHomology (H.stabilizeChi χ r₀)) =
      Module.finrank (ZMod 2) (H.hatHomology χ) :=
  (stabilizeHatHomologyLinearEquiv H χ r₀).finrank_eq

/-- Stabilization preserves and reflects vanishing of `hatDifferential`. -/
@[simp, grind =]
theorem hatDifferential_stabilize_eq_zero_iff (χ : Region → ℤ) (r₀ : Region) :
    (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) = 0 ↔ H.hatDifferential χ = 0 := by
  rw [hatDifferential_eq_zero_iff, hatDifferential_eq_zero_iff]
  constructor
  · intro h x y
    simpa only [hatCoefficient_stabilize] using
      h ((H.stabilizeGeneratorEquiv r₀).symm x) ((H.stabilizeGeneratorEquiv r₀).symm y)
  · intro h g g'
    rw [hatCoefficient_stabilize_apply H χ r₀ g g', h]

/-- Stabilization preserves the square-zero property `hatDifferential ∘ₗ hatDifferential = 0`. -/
@[simp, grind =]
theorem hatDifferential_stabilize_comp_self_eq_zero_iff (χ : Region → ℤ) (r₀ : Region) :
    (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) ∘ₗ
        (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) = 0 ↔
      H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  constructor
  · intro hd; ext x y
    have himg := congrArg (stabilizeChainLinearEquiv H r₀)
      (LinearMap.congr_fun hd ((stabilizeChainLinearEquiv H r₀).symm (Finsupp.single x 1)))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero,
      stabilizeChainLinearEquiv_hatDifferential, LinearEquiv.apply_symm_apply] at himg
    exact DFunLike.congr_fun himg y
  · intro hd; ext g g'
    have hc := LinearMap.congr_fun hd (stabilizeChainLinearEquiv H r₀ (Finsupp.single g 1))
    rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hc
    have h0 : stabilizeChainLinearEquiv H r₀
        (((H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀) ∘ₗ
          (H.stabilize r₀).hatDifferential (H.stabilizeChi χ r₀)) (Finsupp.single g 1)) = 0 := by
      rw [LinearMap.coe_comp, Function.comp_apply,
        stabilizeChainLinearEquiv_hatDifferential H χ r₀,
        stabilizeChainLinearEquiv_hatDifferential H χ r₀, hc]
    exact DFunLike.congr_fun ((stabilizeChainLinearEquiv H r₀).map_eq_zero_iff.mp h0) g'

end HatHomologyInvariance

/-! ### Iterated `k`-fold stabilization and high-genus witnesses -/

section IteratedStabilization

/-- `k`-fold iterated intersection-point carrier `Option^[k] Point`. -/
@[expose] def IteratedOption : ℕ → Type* → Type _
  | 0, P => P
  | k + 1, P => Option (IteratedOption k P)

/-- `Fintype` instance on `IteratedOption k Point`. -/
instance instFintypeIteratedOption {Point : Type*} [Fintype Point] :
    (k : ℕ) → Fintype (IteratedOption k Point)
  | 0 => inferInstanceAs (Fintype Point)
  | k + 1 =>
    let _ := instFintypeIteratedOption (Point := Point) k
    inferInstanceAs (Fintype (Option (IteratedOption k Point)))

/-- `k`-fold iterated index-one stabilization of a pointed Heegaard region incidence system `H`
along a sequence of regions `r : Fin k → Region`. -/
@[expose] def stabilizeIter {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    ∀ (k : ℕ), (Fin k → Region) →
      TauCeti.HeegaardRegionSystem (n + k) (IteratedOption k Point) Region Basepoint
  | 0, _ => H
  | k + 1, r => (stabilizeIter H k (Fin.init r)).stabilize (r (Fin.last k))

/-- `k`-fold iterated region Euler-characteristic update along `r : Fin k → Region`. -/
@[expose] def stabilizeChiIter {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
    [DecidableEq Region] (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (χ : Region → ℤ) :
    ∀ (k : ℕ), (Fin k → Region) → Region → ℤ
  | 0, _ => χ
  | k + 1, r => (stabilizeIter H k (Fin.init r)).stabilizeChi
      (stabilizeChiIter H χ k (Fin.init r)) (r (Fin.last k))

/-- Explicit `k`-fold generator bijection `(stabilizeIter H k r).Generator ≃ H.Generator`. -/
@[expose] def stabilizeIterGeneratorEquiv {n : ℕ} {Point : Type*} {Region : Type*}
    {Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    ∀ (k : ℕ) (r : Fin k → Region), (stabilizeIter H k r).Generator ≃ H.Generator
  | 0, _ => Equiv.refl H.Generator
  | k + 1, r =>
    ((stabilizeIter H k (Fin.init r)).stabilizeGeneratorEquiv (r (Fin.last k))).trans
      (stabilizeIterGeneratorEquiv H k (Fin.init r))

/-- `k`-fold iterated stabilization preserves weak admissibility. -/
theorem weaklyAdmissible_stabilizeIter_iff {n : ℕ} {Point : Type*} {Region : Type*}
    {Basepoint : Type*} (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    ∀ (k : ℕ) (r : Fin k → Region), (stabilizeIter H k r).WeaklyAdmissible ↔ H.WeaklyAdmissible
  | 0, _ => Iff.rfl
  | k + 1, r =>
    (weaklyAdmissible_stabilize_iff (stabilizeIter H k (Fin.init r))
      (r (Fin.last k))).trans (weaklyAdmissible_stabilizeIter_iff H k (Fin.init r))

/-- `k`-fold iterated stabilization preserves `IsNice` whenever every stabilization region contains
a basepoint. -/
theorem isNice_stabilizeIter_iff {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
    [Fintype Point] [DecidableEq Region]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (χ : Region → ℤ) :
    ∀ (k : ℕ) (r : Fin k → Region),
      (∀ j : Fin k, ∃ z, H.basepoint z = r j) →
      ((stabilizeIter H k r).IsNice (stabilizeChiIter H χ k r) ↔ H.IsNice χ)
  | 0, _, _ => Iff.rfl
  | k + 1, r, hb => by
    have hbase : ∀ (m : ℕ) (s : Fin m → Region), (stabilizeIter H m s).basepoint = H.basepoint := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro s; exact ih (Fin.init s)
    exact (isNice_stabilize_iff (stabilizeIter H k (Fin.init r))
      (hbase k (Fin.init r) ▸ hb (Fin.last k))).trans
      (isNice_stabilizeIter_iff H χ k (Fin.init r) fun j ↦ hb j.castSucc)

/-- Canonical `ZMod 2`-linear isomorphism on `hatHomology` across `k`-fold iterated stabilization
along any sequence of regions `r : Fin k → Region`. -/
noncomputable def stabilizeIterHatHomologyLinearEquiv {n : ℕ} {Point : Type*} {Region : Type*}
    {Basepoint : Type*} [Fintype Point] [DecidableEq Region] [Fintype Region]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (χ : Region → ℤ) :
    ∀ (k : ℕ) (r : Fin k → Region),
      (stabilizeIter H k r).hatHomology (stabilizeChiIter H χ k r) ≃ₗ[ZMod 2] H.hatHomology χ
  | 0, _ => LinearEquiv.refl (ZMod 2) (H.hatHomology χ)
  | k + 1, r =>
    (stabilizeHatHomologyLinearEquiv (stabilizeIter H k (Fin.init r))
      (stabilizeChiIter H χ k (Fin.init r)) (r (Fin.last k))).trans
      (stabilizeIterHatHomologyLinearEquiv H χ k (Fin.init r))

/-- `k`-fold iterated stabilization preserves the `ZMod 2`-dimension of `hatHomology`. -/
@[simp]
theorem finrank_hatHomology_stabilizeIter {n : ℕ} {Point : Type*} {Region : Type*}
    {Basepoint : Type*} [Fintype Point] [DecidableEq Region] [Fintype Region]
    (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) (χ : Region → ℤ)
    (k : ℕ) (r : Fin k → Region) :
    Module.finrank (ZMod 2) ((stabilizeIter H k r).hatHomology (stabilizeChiIter H χ k r)) =
      Module.finrank (ZMod 2) (H.hatHomology χ) :=
  (stabilizeIterHatHomologyLinearEquiv H χ k r).finrank_eq

/-- **Arbitrary-genus `(1 + k)` nice weakly admissible `S¹ × S²` witness**: stabilizing
`circleTimesSphere 0` `k` times inside the basepoint annulus `0` yields a nice, weakly admissible
genus-`(1 + k)` diagram whose hat Heegaard Floer homology has `ZMod 2`-dimension `2`. -/
theorem isNice_and_finrank_hatHomology_circleTimesSphere_stabilizeIter (k : ℕ) :
    (stabilizeIter (circleTimesSphere 0) k (fun _ ↦ 0)).WeaklyAdmissible ∧
      (stabilizeIter (circleTimesSphere 0) k (fun _ ↦ 0)).IsNice
        (stabilizeChiIter (circleTimesSphere 0) ![0, 1, 1] k (fun _ ↦ 0)) ∧
      Module.finrank (ZMod 2)
        ((stabilizeIter (circleTimesSphere 0) k (fun _ ↦ 0)).hatHomology
          (stabilizeChiIter (circleTimesSphere 0) ![0, 1, 1] k (fun _ ↦ 0))) = 2 :=
  ⟨(weaklyAdmissible_stabilizeIter_iff (circleTimesSphere 0) k (fun _ ↦ 0)).mpr
      weaklyAdmissible_circleTimesSphere_zero,
   (isNice_stabilizeIter_iff (circleTimesSphere 0) ![0, 1, 1] k (fun _ ↦ 0)
      fun _ ↦ ⟨(), circleTimesSphere_basepoint 0 ()⟩).mpr
      ((isNice_circleTimesSphere_iff 0).mpr rfl),
   by rw [finrank_hatHomology_stabilizeIter, finrank_hatHomology_circleTimesSphere_zero]⟩

/-- **Arbitrary-genus `(1 + k)` lens space `L(p, q)` witness**: `k`-fold stabilization of
`lensSpace p q r` along any region sequence `s : Fin k → ZMod p` has `ZMod 2`-dimension `p`. -/
theorem finrank_hatHomology_lensSpace_stabilizeIter (p : ℕ) [NeZero p] (q : (ZMod p)ˣ)
    (r : ZMod p) (k : ℕ) (s : Fin k → ZMod p) :
    Module.finrank (ZMod 2)
      ((stabilizeIter (lensSpace p q r) k s).hatHomology
        (stabilizeChiIter (lensSpace p q r) 1 k s)) = p := by
  rw [finrank_hatHomology_stabilizeIter, finrank_hatHomology_lensSpace]

/-- **Arbitrary-genus `(1 + k)` non-vanishing differential witness**: `k`-fold stabilization of
singly pointed `trefoil (fun _ : Unit ↦ 1)` with `χ = ![-1, 1, 1]` has non-vanishing square-zero
hat differential and `ZMod 2`-dimension `1`. -/
theorem hatDifferential_ne_zero_and_finrank_trefoil_unit_torus_stabilizeIter
    (k : ℕ) (s : Fin k → Fin 3) :
    ((stabilizeIter (trefoil (fun _ : Unit ↦ 1)) k s).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] k s) ≠ 0) ∧
      ((stabilizeIter (trefoil (fun _ : Unit ↦ 1)) k s).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] k s) ∘ₗ
      (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) k s).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] k s) = 0) ∧
      Module.finrank (ZMod 2)
        ((stabilizeIter (trefoil (fun _ : Unit ↦ 1)) k s).hatHomology
          (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] k s)) = 1 := by
  have hne : ∀ (m : ℕ) (t : Fin m → Fin 3),
      (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) m t).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] m t) ≠ 0 := by
    intro m; induction m with
    | zero =>
      intro _ h0
      have h1 := (hatDifferential_eq_zero_iff.mp h0)
        (trefoilGenerator _ 0) (trefoilGenerator _ 2)
      have hc : (trefoil (fun _ : Unit ↦ 1)).hatCoefficient ![-1, 1, 1]
          (trefoilGenerator _ 0) (trefoilGenerator _ 2) = 1 := by
        refine (hatCoefficient_eq_one_iff_of_periodicDomains_eq_bot periodicDomains_trefoil).mpr
          ⟨Pi.single 2 1, mem_hatDomains_iff.mpr ⟨isDomainBetween_trefoil_single_two,
            fun _ ↦ by rw [trefoil_basepoint]; decide, Pi.single_nonneg.mpr zero_le_one, ?_⟩⟩
        norm_num +decide [maslovIndex_apply, eulerMeasure_apply, generatorPointMeasure_apply,
          pointMeasure_apply, Pi.single_apply, Fin.sum_univ_three]
      exact one_ne_zero (hc.symm.trans h1)
    | succ m ih =>
      intro t h0
      exact ih (Fin.init t)
        ((hatDifferential_stabilize_eq_zero_iff
            (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) m (Fin.init t))
            (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] m (Fin.init t))
            (t (Fin.last m))).mp h0)
  have hsq : ∀ (m : ℕ) (t : Fin m → Fin 3),
      (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) m t).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] m t) ∘ₗ
      (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) m t).hatDifferential
        (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] m t) = 0 := by
    intro m; induction m with
    | zero => intro _; exact hatDifferential_trefoil_unit_torus_comp_self
    | succ m ih =>
      intro t
      exact (hatDifferential_stabilize_comp_self_eq_zero_iff
          (stabilizeIter (trefoil (fun _ : Unit ↦ 1)) m (Fin.init t))
          (stabilizeChiIter (trefoil (fun _ : Unit ↦ 1)) ![-1, 1, 1] m (Fin.init t))
          (t (Fin.last m))).mpr (ih (Fin.init t))
  exact ⟨hne k s, hsq k s, by
    rw [finrank_hatHomology_stabilizeIter, finrank_hatHomology_trefoil_unit_torus]⟩

end IteratedStabilization

end PaperLib.HeegaardRegionSystem.Homology
