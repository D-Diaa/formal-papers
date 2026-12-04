/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.FloerHomology.HeegaardAlexander

/-!
# Structural Equivalences (`congr`) of Pointed Heegaard Diagrams

This module develops structural equivalences (`congr`) for finite pointed Heegaard intersection
and region incidence systems (`TauCeti.HeegaardIntersectionSystem` and
`TauCeti.HeegaardRegionSystem`), proved unconditionally under standard Lean axioms. Relabelling
the `α`- and `β`-curve indices independently, together with intersection points, complementary
regions, and basepoints along bijections, induces canonical bijections on generators
(`PaperLib.HeegaardIntersectionSystem.congrGeneratorEquiv`), additive isomorphisms on periodic
domains (`PaperLib.HeegaardRegionSystem.periodicDomainsCongrEquiv`), invariance of domains, weak
admissibility, corner counts, point measures, Euler measures, combinatorial Maslov indices,
niceness, `hatCoefficient`s, and square-zero differentials
(`PaperLib.HeegaardRegionSystem.hatDifferential_congr_comp_self_eq_zero_iff`), and a chain
isomorphism `PaperLib.HeegaardRegionSystem.congrChainLinearEquiv` intertwining `hatDifferential`
and descending to `PaperLib.HeegaardRegionSystem.congrHatHomologyLinearEquiv` on `hatHomology`.

## Main definitions

* `PaperLib.HeegaardIntersectionSystem.congr`,
  `PaperLib.HeegaardIntersectionSystem.congrGeneratorEquiv`: structural equivalence on finite
  Heegaard intersection systems and their generators.
* `PaperLib.HeegaardRegionSystem.congr`,
  `PaperLib.HeegaardRegionSystem.congrGeneratorEquiv`,
  `PaperLib.HeegaardRegionSystem.periodicDomainsCongrEquiv`,
  `PaperLib.HeegaardRegionSystem.congrChainLinearEquiv`,
  `PaperLib.HeegaardRegionSystem.congrHatCyclesLinearEquiv`,
  `PaperLib.HeegaardRegionSystem.congrHatHomologyLinearEquiv`: structural equivalence on pointed
  Heegaard region systems and induced periodic-domain, chain, cycle, and homology isomorphisms.

## Main results

* `PaperLib.HeegaardIntersectionSystem.congr_refl`,
  `PaperLib.HeegaardIntersectionSystem.congr_trans`,
  `PaperLib.HeegaardIntersectionSystem.generatorChain_congrGeneratorEquiv`: functoriality of
  intersection-system transport and preservation of generator `0`-chains.
* `PaperLib.HeegaardRegionSystem.congr_refl`,
  `PaperLib.HeegaardRegionSystem.congr_trans`,
  `PaperLib.HeegaardRegionSystem.isDomainBetween_congr_iff`,
  `PaperLib.HeegaardRegionSystem.weaklyAdmissible_congr_iff`,
  `PaperLib.HeegaardRegionSystem.maslovIndex_congr`,
  `PaperLib.HeegaardRegionSystem.isNice_congr_iff`,
  `PaperLib.HeegaardRegionSystem.hatDomains_congr`,
  `PaperLib.HeegaardRegionSystem.hatCoefficient_congr`,
  `PaperLib.HeegaardRegionSystem.hatDifferential_comp_congrChainLinearEquiv`,
  `PaperLib.HeegaardRegionSystem.hatDifferential_congr_comp_self_eq_zero_iff`: transport of
  connecting domains, weak admissibility, Maslov indices, niceness, hat coefficients, and the
  square-zero differential condition.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), arXiv:math/0101206, §§2–4.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), arXiv:math/0502404, §4.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), arXiv:math/0607777, §3.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), arXiv:0912.0830.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/208.

## Tags

Heegaard diagram, Heegaard Floer homology, structural equivalence, Maslov index, niceness
-/

public section

namespace PaperLib

namespace HeegaardIntersectionSystem

/-! ### Structural equivalences (`congr`) on intersection systems -/

section Congr

open TauCeti.HeegaardIntersectionSystem

variable {n m k : ℕ} {Point Point' Point'' : Type*}

/-- Transport a finite Heegaard intersection system `D` along curve-index equivalences
`eCurveA`, `eCurveB` and an intersection-point equivalence `ePoint`. -/
@[expose]
def congr (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') :
    TauCeti.HeegaardIntersectionSystem m Point' where
  pointFintype := @Fintype.ofEquiv Point' Point D.pointFintype ePoint
  alpha p := eCurveA (D.alpha (ePoint.symm p))
  beta p := eCurveB (D.beta (ePoint.symm p))

/-- Defining formula for `PaperLib.HeegaardIntersectionSystem.congr`. -/
theorem congr_def (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') :
    congr D eCurveA eCurveB ePoint =
      { pointFintype := @Fintype.ofEquiv Point' Point D.pointFintype ePoint
        alpha := fun p ↦ eCurveA (D.alpha (ePoint.symm p))
        beta := fun p ↦ eCurveB (D.beta (ePoint.symm p)) } := rfl

/-- The `α`-curve label at `p` in `congr D eCurveA eCurveB ePoint`. -/
@[simp, grind =]
theorem congr_alpha (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (p : Point') :
    (congr D eCurveA eCurveB ePoint).alpha p = eCurveA (D.alpha (ePoint.symm p)) := rfl

/-- The `β`-curve label at `p` in `congr D eCurveA eCurveB ePoint`. -/
@[simp, grind =]
theorem congr_beta (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (p : Point') :
    (congr D eCurveA eCurveB ePoint).beta p = eCurveB (D.beta (ePoint.symm p)) := rfl

/-- Transporting an intersection system along identity equivalences is the identity. -/
@[simp]
theorem congr_refl (D : TauCeti.HeegaardIntersectionSystem n Point) :
    congr D (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) (Equiv.refl Point) = D := by
  ext p
  · exact Subsingleton.elim _ _
  · rfl
  · rfl

/-- Functoriality of `PaperLib.HeegaardIntersectionSystem.congr` under composition of
equivalences. -/
@[simp]
theorem congr_trans (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (fCurveA fCurveB : Fin m ≃ Fin k) (fPoint : Point' ≃ Point'') :
    congr (congr D eCurveA eCurveB ePoint) fCurveA fCurveB fPoint =
      congr D (eCurveA.trans fCurveA) (eCurveB.trans fCurveB) (ePoint.trans fPoint) := by
  ext p
  · exact Subsingleton.elim _ _
  · rfl
  · rfl

/-- Explicit bijection between the generators of `D` and the generators of
`congr D eCurveA eCurveB ePoint`. -/
def congrGeneratorEquiv (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') :
    D.Generator ≃ (congr D eCurveA eCurveB ePoint).Generator where
  toFun g := (congr D eCurveA eCurveB ePoint).generatorOf
    (eCurveA.symm.trans (g.1.trans eCurveB))
    (fun i ↦ ePoint (D.point g (eCurveA.symm i))) (fun _ ↦ by simp) (fun _ ↦ by simp)
  invFun g := D.generatorOf
    (eCurveA.trans (g.1.trans eCurveB.symm))
    (fun i ↦ ePoint.symm ((congr D eCurveA eCurveB ePoint).point g (eCurveA i)))
    (fun i ↦ eCurveA.injective <| by
      simpa using (congr D eCurveA eCurveB ePoint).alpha_coe g (eCurveA i))
    (fun i ↦ by
      simpa using congrArg eCurveB.symm ((congr D eCurveA eCurveB ePoint).beta_coe g (eCurveA i)))
  left_inv g := D.point_injective <| funext fun i ↦ by
    simp only [point_apply, generatorOf_val, Equiv.symm_apply_apply]
    exact congrArg (fun j ↦ (g.2 j : Point)) (eCurveA.symm_apply_apply i)
  right_inv g := (congr D eCurveA eCurveB ePoint).point_injective <| funext fun i ↦ by
    simp only [point_apply, generatorOf_val, Equiv.apply_symm_apply]
    exact congrArg (fun j ↦ (g.2 j : Point')) (eCurveA.apply_symm_apply i)

/-- Forward formula for `PaperLib.HeegaardIntersectionSystem.congrGeneratorEquiv`. -/
theorem congrGeneratorEquiv_apply (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (g : D.Generator) :
    congrGeneratorEquiv D eCurveA eCurveB ePoint g =
      (congr D eCurveA eCurveB ePoint).generatorOf
        (eCurveA.symm.trans (g.1.trans eCurveB))
        (fun i ↦ ePoint (D.point g (eCurveA.symm i))) (fun _ ↦ by simp) (fun _ ↦ by simp) := by
  rfl

/-- Inverse formula for `PaperLib.HeegaardIntersectionSystem.congrGeneratorEquiv`. -/
theorem congrGeneratorEquiv_symm_apply (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (g : (congr D eCurveA eCurveB ePoint).Generator) :
    (congrGeneratorEquiv D eCurveA eCurveB ePoint).symm g =
      D.generatorOf
        (eCurveA.trans (g.1.trans eCurveB.symm))
        (fun i ↦ ePoint.symm ((congr D eCurveA eCurveB ePoint).point g (eCurveA i)))
        (fun i ↦ eCurveA.injective <| by
          simpa using (congr D eCurveA eCurveB ePoint).alpha_coe g (eCurveA i))
        (fun i ↦ by
          simpa using congrArg eCurveB.symm
            ((congr D eCurveA eCurveB ePoint).beta_coe g (eCurveA i))) := by
  rfl

/-- Chosen intersection point of `congrGeneratorEquiv` on curve `i`. -/
theorem point_congrGeneratorEquiv (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (g : D.Generator) (i : Fin m) :
    (congr D eCurveA eCurveB ePoint).point (congrGeneratorEquiv D eCurveA eCurveB ePoint g) i =
      ePoint (D.point g (eCurveA.symm i)) := by
  simp [congrGeneratorEquiv_apply]

/-- Underlying intersection point on curve `i` of `congrGeneratorEquiv` applied to `g`. -/
@[simp]
theorem coe_snd_congrGeneratorEquiv (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (g : D.Generator) (i : Fin m) :
    (((congrGeneratorEquiv D eCurveA eCurveB ePoint g).2 i : Point')) =
      ePoint (g.2 (eCurveA.symm i)) := by
  simpa only [point_apply] using point_congrGeneratorEquiv D eCurveA eCurveB ePoint g i

/-- Chosen intersection point of `(congrGeneratorEquiv _ _ _ _).symm` on curve `i`. -/
theorem point_congrGeneratorEquiv_symm (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (g : (congr D eCurveA eCurveB ePoint).Generator) (i : Fin n) :
    D.point ((congrGeneratorEquiv D eCurveA eCurveB ePoint).symm g) i =
      ePoint.symm ((congr D eCurveA eCurveB ePoint).point g (eCurveA i)) := by
  simp [congrGeneratorEquiv_symm_apply]

/-- Underlying intersection point on curve `i` of `(congrGeneratorEquiv _ _ _ _).symm g`. -/
@[simp]
theorem coe_snd_congrGeneratorEquiv_symm (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (g : (congr D eCurveA eCurveB ePoint).Generator) (i : Fin n) :
    ((((congrGeneratorEquiv D eCurveA eCurveB ePoint).symm g).2 i : Point)) =
      ePoint.symm (g.2 (eCurveA i)) := by
  simpa only [point_apply] using point_congrGeneratorEquiv_symm D eCurveA eCurveB ePoint g i

/-- Transport of the generator `0`-chain along `congrGeneratorEquiv`. -/
@[simp]
theorem generatorChain_congrGeneratorEquiv (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point') (g : D.Generator) (p : Point') :
    (congr D eCurveA eCurveB ePoint).generatorChain
        (congrGeneratorEquiv D eCurveA eCurveB ePoint g) p =
      D.generatorChain g (ePoint.symm p) := by
  classical
  rw [generatorChain_apply, generatorChain_apply, congr_alpha, point_congrGeneratorEquiv,
    Equiv.symm_apply_apply]
  simp [← ePoint.eq_symm_apply]

/-- Transport of the generator `0`-chain along `(congrGeneratorEquiv _ _ _ _).symm`. -/
@[simp]
theorem generatorChain_congrGeneratorEquiv_symm (D : TauCeti.HeegaardIntersectionSystem n Point)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (g : (congr D eCurveA eCurveB ePoint).Generator) (p : Point) :
    D.generatorChain ((congrGeneratorEquiv D eCurveA eCurveB ePoint).symm g) p =
      (congr D eCurveA eCurveB ePoint).generatorChain g (ePoint p) := by
  have h := generatorChain_congrGeneratorEquiv D eCurveA eCurveB ePoint
    ((congrGeneratorEquiv D eCurveA eCurveB ePoint).symm g) (ePoint p)
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h
  exact h.symm

end Congr

end HeegaardIntersectionSystem

namespace HeegaardRegionSystem

/-! ### Structural equivalences (`congr`) of pointed Heegaard region systems -/

section CongrDefs

open TauCeti.HeegaardRegionSystem

variable {n m k : ℕ}
  {Point Point' Point'' : Type*}
  {Region Region' Region'' : Type*}
  {Basepoint Basepoint' Basepoint'' : Type*}

private theorem symm_permCongr_symm_apply (e : Point ≃ Point') (σ : Equiv.Perm Point) (p : Point') :
    e.symm ((e.permCongr σ).symm p) = σ.symm (e.symm p) := by
  simp [Equiv.permCongr_def]

/-- Transport a pointed Heegaard region incidence system along independent `α`- and `β`-curve
index equivalences `eCurveA`, `eCurveB` and equivalences of intersection points, complementary
regions, and basepoints. -/
@[expose]
def congr (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (eRegion : Region ≃ Region') (eBase : Basepoint ≃ Basepoint') :
    TauCeti.HeegaardRegionSystem m Point' Region' Basepoint' where
  toHeegaardIntersectionSystem :=
    HeegaardIntersectionSystem.congr H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint
  alphaNext := ePoint.permCongr H.alphaNext
  alphaNext_isCycleOn i := by
    convert (H.alphaNext_isCycleOn (eCurveA.symm i)).permCongr ePoint using 1
    ext p
    refine ⟨fun hp ↦
      ⟨ePoint.symm p, eCurveA.injective (by simpa using hp), ePoint.apply_symm_apply p⟩,
      by rintro ⟨q, hq, rfl⟩; simpa using congrArg eCurveA hq⟩
  betaNext := ePoint.permCongr H.betaNext
  betaNext_isCycleOn j := by
    convert (H.betaNext_isCycleOn (eCurveB.symm j)).permCongr ePoint using 1
    ext p
    refine ⟨fun hp ↦
      ⟨ePoint.symm p, eCurveB.injective (by simpa using hp), ePoint.apply_symm_apply p⟩,
      by rintro ⟨q, hq, rfl⟩; simpa using congrArg eCurveB hq⟩
  alphaLeft p := eRegion (H.alphaLeft (ePoint.symm p))
  alphaRight p := eRegion (H.alphaRight (ePoint.symm p))
  betaLeft p := eRegion (H.betaLeft (ePoint.symm p))
  betaRight p := eRegion (H.betaRight (ePoint.symm p))
  regionNonempty := @Nonempty.map _ _ eRegion H.regionNonempty
  crossingCompatible p := by
    have hA : ePoint.symm ((ePoint.permCongr H.alphaNext).symm p) =
        H.alphaNext.symm (ePoint.symm p) := by simp [Equiv.permCongr_def]
    have hB : ePoint.symm ((ePoint.permCongr H.betaNext).symm p) =
        H.betaNext.symm (ePoint.symm p) := by simp [Equiv.permCongr_def]
    simp only [hA, hB, eRegion.apply_eq_iff_eq]
    exact H.crossingCompatible (ePoint.symm p)
  regionCovered r := by
    rcases H.regionCovered (eRegion.symm r) with ⟨q, hq | hq | hq | hq⟩ | ⟨hEmpty, _⟩
    · exact Or.inl ⟨ePoint q, Or.inl (by simp [hq])⟩
    · exact Or.inl ⟨ePoint q, Or.inr (Or.inl (by simp [hq]))⟩
    · exact Or.inl ⟨ePoint q, Or.inr (Or.inr (Or.inl (by simp [hq])))⟩
    · exact Or.inl ⟨ePoint q, Or.inr (Or.inr (Or.inr (by simp [hq])))⟩
    · exact Or.inr ⟨@Function.isEmpty _ _ hEmpty ePoint.symm, eRegion.symm.subsingleton⟩
  basepoint z := eRegion (H.basepoint (eBase.symm z))

/-- Transporting a pointed Heegaard region system along identity equivalences is the identity. -/
@[simp]
theorem congr_refl (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint) :
    congr H (Equiv.refl (Fin n)) (Equiv.refl (Fin n)) (Equiv.refl Point)
      (Equiv.refl Region) (Equiv.refl Basepoint) = H := by ext <;> simp [congr]

/-- Functoriality of `PaperLib.HeegaardRegionSystem.congr` under composition of equivalences. -/
@[simp]
theorem congr_trans (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
    (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
    (eRegion : Region ≃ Region') (eBase : Basepoint ≃ Basepoint')
    (fCurveA fCurveB : Fin m ≃ Fin k) (fPoint : Point' ≃ Point'')
    (fRegion : Region' ≃ Region'') (fBase : Basepoint' ≃ Basepoint'') :
    congr (congr H eCurveA eCurveB ePoint eRegion eBase)
        fCurveA fCurveB fPoint fRegion fBase =
      congr H (eCurveA.trans fCurveA) (eCurveB.trans fCurveB) (ePoint.trans fPoint)
        (eRegion.trans fRegion) (eBase.trans fBase) := by ext <;> simp [congr]

end CongrDefs

section CongrAPI

open TauCeti.HeegaardRegionSystem

variable {n m : ℕ} {Point Point' Region Region' Basepoint Basepoint' : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)
  (eCurveA eCurveB : Fin n ≃ Fin m) (ePoint : Point ≃ Point')
  (eRegion : Region ≃ Region') (eBase : Basepoint ≃ Basepoint')

/-- Underlying intersection system of `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
theorem congr_toHeegaardIntersectionSystem :
    (congr H eCurveA eCurveB ePoint eRegion eBase).toHeegaardIntersectionSystem =
      HeegaardIntersectionSystem.congr
        H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint := rfl

/-- The `α`-curve label at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_alpha (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alpha p =
      eCurveA (H.alpha (ePoint.symm p)) := rfl

/-- The `β`-curve label at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_beta (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).beta p =
      eCurveB (H.beta (ePoint.symm p)) := rfl

/-- The `α`-arc successor permutation of `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_alphaNext :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaNext =
      ePoint.permCongr H.alphaNext := rfl

/-- The `β`-arc successor permutation of `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_betaNext :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaNext =
      ePoint.permCongr H.betaNext := rfl

/-- The left `α`-side region at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_alphaLeft (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaLeft p =
      eRegion (H.alphaLeft (ePoint.symm p)) := rfl

/-- The right `α`-side region at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_alphaRight (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaRight p =
      eRegion (H.alphaRight (ePoint.symm p)) := rfl

/-- The left `β`-side region at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_betaLeft (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaLeft p =
      eRegion (H.betaLeft (ePoint.symm p)) := rfl

/-- The right `β`-side region at `p` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_betaRight (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaRight p =
      eRegion (H.betaRight (ePoint.symm p)) := rfl

/-- The basepoint region at `z` in `congr H eCurveA eCurveB ePoint eRegion eBase`. -/
@[simp, grind =]
theorem congr_basepoint (z : Basepoint') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).basepoint z =
      eRegion (H.basepoint (eBase.symm z)) := rfl

/-- Explicit bijection between the generators of `H` and the generators of
`congr H eCurveA eCurveB ePoint eRegion eBase`. -/
abbrev congrGeneratorEquiv :
    H.Generator ≃ (congr H eCurveA eCurveB ePoint eRegion eBase).Generator :=
  HeegaardIntersectionSystem.congrGeneratorEquiv
    H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint

/-- The `ZMod 2`-linear chain isomorphism on generator chains induced by `congr`. -/
noncomputable def congrChainLinearEquiv :
    (H.Generator →₀ ZMod 2) ≃ₗ[ZMod 2]
      ((congr H eCurveA eCurveB ePoint eRegion eBase).Generator →₀ ZMod 2) :=
  Finsupp.domLCongr (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase)

/-- Action of `congrChainLinearEquiv` on a basis singleton `Finsupp.single x a`. -/
@[simp]
theorem congrChainLinearEquiv_single (x : H.Generator) (a : ZMod 2) :
    congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase (Finsupp.single x a) =
      Finsupp.single (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x) a := by
  exact Finsupp.domLCongr_single _ x a

/-- Action of `(congrChainLinearEquiv _ _ _ _ _ _).symm` on a basis singleton
`Finsupp.single x a`. -/
@[simp]
theorem congrChainLinearEquiv_symm_single
    (x : (congr H eCurveA eCurveB ePoint eRegion eBase).Generator) (a : ZMod 2) :
    (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm (Finsupp.single x a) =
      Finsupp.single ((congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase).symm x) a := by
  rw [congrChainLinearEquiv, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]

/-- Coordinate evaluation of `congrChainLinearEquiv` at a transported generator `y`. -/
@[simp]
theorem congrChainLinearEquiv_apply_apply (c : H.Generator →₀ ZMod 2)
    (y : (congr H eCurveA eCurveB ePoint eRegion eBase).Generator) :
    congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase c y =
      c ((congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase).symm y) := by
  rfl

/-- Coordinate evaluation of `(congrChainLinearEquiv _ _ _ _ _ _).symm` at a generator `x`. -/
@[simp]
theorem congrChainLinearEquiv_symm_apply_apply
    (c : (congr H eCurveA eCurveB ePoint eRegion eBase).Generator →₀ ZMod 2) (x : H.Generator) :
    (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm c x =
      c (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x) := by
  rfl

/-- Transport of `alphaBoundary` across `congr`. -/
theorem alphaBoundary_congr (D : Region' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaBoundary D p =
      H.alphaBoundary (D ∘ eRegion) (ePoint.symm p) := by simp [alphaBoundary_apply]

/-- Transport of `betaBoundary` across `congr`. -/
theorem betaBoundary_congr (D : Region' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaBoundary D p =
      H.betaBoundary (D ∘ eRegion) (ePoint.symm p) := by simp [betaBoundary_apply]

/-- Transport of `alphaArcBoundary` across `congr`. -/
theorem alphaArcBoundary_congr (c : Point' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaArcBoundary c p =
      H.alphaArcBoundary (c ∘ ePoint) (ePoint.symm p) := by
  simp [alphaArcBoundary_apply, Equiv.permCongr_def]

/-- Transport of `betaArcBoundary` across `congr`. -/
theorem betaArcBoundary_congr (c : Point' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaArcBoundary c p =
      H.betaArcBoundary (c ∘ ePoint) (ePoint.symm p) := by
  simp [betaArcBoundary_apply, Equiv.permCongr_def]

private theorem alphaArcBoundary_alphaBoundary_congr (D : Region' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).alphaArcBoundary
        ((congr H eCurveA eCurveB ePoint eRegion eBase).alphaBoundary D) p =
      H.alphaArcBoundary (H.alphaBoundary (D ∘ eRegion)) (ePoint.symm p) := by
  rw [alphaArcBoundary_congr]
  exact congrFun (congrArg H.alphaArcBoundary (funext fun _ ↦ by simp)) (ePoint.symm p)

private theorem betaArcBoundary_betaBoundary_congr (D : Region' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).betaArcBoundary
        ((congr H eCurveA eCurveB ePoint eRegion eBase).betaBoundary D) p =
      H.betaArcBoundary (H.betaBoundary (D ∘ eRegion)) (ePoint.symm p) := by
  rw [betaArcBoundary_congr]
  exact congrFun (congrArg H.betaArcBoundary (funext fun _ ↦ by simp)) (ePoint.symm p)

/-- Transport of the domain-connecting relation `IsDomainBetween` across `congr`. -/
theorem isDomainBetween_congr_iff {x y : H.Generator} {D : Region' → ℤ} :
    (congr H eCurveA eCurveB ePoint eRegion eBase).IsDomainBetween
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) D ↔
      H.IsDomainBetween x y (D ∘ eRegion) := by
  rw [isDomainBetween_iff, isDomainBetween_iff]
  simp only [funext_iff, Pi.sub_apply, alphaArcBoundary_alphaBoundary_congr,
    betaArcBoundary_betaBoundary_congr]
  have hgx : ∀ p, (congr H eCurveA eCurveB ePoint eRegion eBase).generatorChain
      (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x) p =
      H.generatorChain x (ePoint.symm p) :=
    HeegaardIntersectionSystem.generatorChain_congrGeneratorEquiv
      H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint x
  have hgy : ∀ p, (congr H eCurveA eCurveB ePoint eRegion eBase).generatorChain
      (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) p =
      H.generatorChain y (ePoint.symm p) :=
    HeegaardIntersectionSystem.generatorChain_congrGeneratorEquiv
      H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint y
  simp only [hgx, hgy]
  exact and_congr
    ⟨fun h q ↦ by simpa using h (ePoint q), fun h p ↦ h (ePoint.symm p)⟩
    ⟨fun h q ↦ by simpa using h (ePoint q), fun h p ↦ h (ePoint.symm p)⟩

/-- Membership characterization for `periodicDomains` across `congr`. -/
theorem mem_periodicDomains_congr_iff {P : Region' → ℤ} :
    P ∈ (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains ↔
      P ∘ eRegion ∈ H.periodicDomains := by
  simp only [mem_periodicDomains_iff, funext_iff, Pi.zero_apply, congr_basepoint,
    Function.comp_apply, alphaArcBoundary_alphaBoundary_congr, betaArcBoundary_betaBoundary_congr]
  exact and_congr ⟨fun h z ↦ by simpa using h (eBase z), fun h z' ↦ h (eBase.symm z')⟩
    (and_congr ⟨fun h q ↦ by simpa using h (ePoint q), fun h p ↦ h (ePoint.symm p)⟩
      ⟨fun h q ↦ by simpa using h (ePoint q), fun h p ↦ h (ePoint.symm p)⟩)

/-- Additive isomorphism between the periodic domain subgroups of `H` and
`congr H eCurveA eCurveB ePoint eRegion eBase`. -/
def periodicDomainsCongrEquiv :
    H.periodicDomains ≃+ (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains where
  toFun P := ⟨P.1 ∘ eRegion.symm, by
    rw [mem_periodicDomains_congr_iff]
    convert P.2; ext r; simp⟩
  invFun P := ⟨P.1 ∘ eRegion, (mem_periodicDomains_congr_iff H
    eCurveA eCurveB ePoint eRegion eBase).mp P.2⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ rfl

/-- Underlying domain function of `periodicDomainsCongrEquiv _ _ _ _ _ _ P`. -/
@[simp]
theorem coe_periodicDomainsCongrEquiv_apply (P : H.periodicDomains) :
    ((periodicDomainsCongrEquiv H eCurveA eCurveB ePoint eRegion eBase P :
        (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains) : Region' → ℤ) =
      P.1 ∘ eRegion.symm := by
  rfl

/-- Underlying domain function of `(periodicDomainsCongrEquiv _ _ _ _ _ _).symm P`. -/
@[simp]
theorem coe_periodicDomainsCongrEquiv_symm_apply
    (P : (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains) :
    ((periodicDomainsCongrEquiv H eCurveA eCurveB ePoint eRegion eBase).symm P : Region → ℤ) =
      P.1 ∘ eRegion := by
  rfl

/-- Weak admissibility is invariant under structural equivalence `congr`. -/
@[simp]
theorem weaklyAdmissible_congr_iff :
    (congr H eCurveA eCurveB ePoint eRegion eBase).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp only [weaklyAdmissible_iff]
  refine ⟨fun h P hP hP0 ↦ ?_, fun h P hP hP0 ↦ ?_⟩
  · have hP' : P ∘ eRegion.symm ∈
        (congr H eCurveA eCurveB ePoint eRegion eBase).periodicDomains := by
      rw [mem_periodicDomains_congr_iff]; convert hP; ext r; simp
    have h0 := h (P ∘ eRegion.symm) hP' (fun r ↦ hP0 (eRegion.symm r))
    exact funext fun r ↦ by simpa using congrFun h0 (eRegion r)
  · have h0 := h (P ∘ eRegion)
      ((mem_periodicDomains_congr_iff H eCurveA eCurveB ePoint eRegion eBase).mp hP)
      (fun r ↦ hP0 (eRegion r))
    exact funext fun r ↦ by simpa using congrFun h0 (eRegion.symm r)

/-- Transport of the four-corner neighborhood `cornerRegion` across `congr`. -/
@[simp]
theorem cornerRegion_congr (p : Point') (i : Fin 4) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).cornerRegion p i =
      eRegion (H.cornerRegion (ePoint.symm p) i) := by
  fin_cases i <;> simp [cornerRegion_eq, symm_permCongr_symm_apply]

/-- Point measures of domains are preserved under `congr`. -/
theorem pointMeasure_congr (D : Region' → ℤ) (p : Point') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).pointMeasure D p =
      H.pointMeasure (D ∘ eRegion) (ePoint.symm p) := by
  simp [pointMeasure_apply, symm_permCongr_symm_apply]

/-- Generator point measures of domains are preserved under `congr`. -/
theorem generatorPointMeasure_congr (x : H.Generator) (D : Region' → ℤ) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).generatorPointMeasure
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x) D =
      H.generatorPointMeasure x (D ∘ eRegion) := by
  rw [generatorPointMeasure_apply, generatorPointMeasure_apply, ← Equiv.sum_comp eCurveA.symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pointMeasure_congr]
  have hp : (congr H eCurveA eCurveB ePoint eRegion eBase).point
      (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x) i =
      ePoint (H.point x (eCurveA.symm i)) :=
    HeegaardIntersectionSystem.point_congrGeneratorEquiv
      H.toHeegaardIntersectionSystem eCurveA eCurveB ePoint x i
  rw [hp, Equiv.symm_apply_apply]

/-- Corner counts of complementary regions are preserved under `congr`. -/
@[simp]
theorem cornerCount_congr [Fintype Point] [Fintype Point']
    [DecidableEq Region] [DecidableEq Region'] (r : Region') :
    (congr H eCurveA eCurveB ePoint eRegion eBase).cornerCount r =
      H.cornerCount (eRegion.symm r) := by
  rw [cornerCount_eq_card, cornerCount_eq_card]
  refine Finset.card_equiv (Equiv.prodCongr ePoint.symm (Equiv.refl (Fin 4))) fun ⟨p, i⟩ ↦ ?_
  simp [cornerRegion_congr, ← eRegion.eq_symm_apply]

/-- Niceness is invariant under structural equivalence `congr`. -/
@[simp]
theorem isNice_congr_iff [Fintype Point] [Fintype Point']
    [DecidableEq Region] [DecidableEq Region'] {χ : Region → ℤ} :
    (congr H eCurveA eCurveB ePoint eRegion eBase).IsNice (χ ∘ eRegion.symm) ↔ H.IsNice χ := by
  simp only [isNice_iff, congr_basepoint, Function.comp_apply, cornerCount_congr]
  constructor
  · intro h r hr
    simpa using h (eRegion r) fun z' hz' ↦ hr (eBase.symm z') (eRegion.injective hz')
  · intro h r' hr'
    exact h (eRegion.symm r') fun z hz ↦ hr' (eBase z) (by simp [hz])

section HatCongr

variable [Fintype Point] [Fintype Point']
  [DecidableEq Region] [DecidableEq Region'] [Fintype Region] [Fintype Region']

/-- Euler measures of domains are preserved under `congr`. -/
theorem eulerMeasure_congr (χ : Region → ℤ) (D : Region' → ℤ) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).eulerMeasure (χ ∘ eRegion.symm) D =
      H.eulerMeasure χ (D ∘ eRegion) := by
  rw [eulerMeasure_apply, eulerMeasure_apply, ← Equiv.sum_comp eRegion]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

/-- Combinatorial Maslov indices are preserved under `congr`. -/
theorem maslovIndex_congr (χ : Region → ℤ) (x y : H.Generator) (D : Region' → ℤ) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).maslovIndex (χ ∘ eRegion.symm)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) D =
      H.maslovIndex χ x y (D ∘ eRegion) := by
  rw [maslovIndex_apply, maslovIndex_apply, eulerMeasure_congr,
    generatorPointMeasure_congr, generatorPointMeasure_congr]

/-- Membership in `hatDomains` is preserved under `congr`. -/
theorem mem_hatDomains_congr_iff (χ : Region → ℤ) (x y : H.Generator) (D : Region' → ℤ) :
    D ∈ (congr H eCurveA eCurveB ePoint eRegion eBase).hatDomains (χ ∘ eRegion.symm)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) ↔
      D ∘ eRegion ∈ H.hatDomains χ x y := by
  simp only [mem_hatDomains_iff, isDomainBetween_congr_iff, congr_basepoint, maslovIndex_congr,
    Pi.le_def, Pi.zero_apply, Function.comp_apply]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h z ↦ by simpa using h (eBase z), fun h z' ↦ h (eBase.symm z')⟩
    (and_congr ⟨fun h r ↦ h (eRegion r), fun h r' ↦ by simpa using h (eRegion.symm r')⟩ Iff.rfl))

/-- Transport of the set `hatDomains` of Maslov-index-one nonnegative domains across `congr`. -/
theorem hatDomains_congr (χ : Region → ℤ) (x y : H.Generator) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).hatDomains (χ ∘ eRegion.symm)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) =
      (Equiv.arrowCongr eRegion (Equiv.refl ℤ)) '' H.hatDomains χ x y := by
  ext D
  rw [mem_hatDomains_congr_iff]
  exact ⟨fun hD ↦ ⟨D ∘ eRegion, hD, funext fun _ ↦ by simp [Equiv.arrowCongr_apply]⟩,
    by rintro ⟨E, hE, rfl⟩; convert hE; ext r; simp [Equiv.arrowCongr_apply]⟩

/-- Matrix coefficients `hatCoefficient` of the hat differential are preserved under `congr`. -/
@[simp]
theorem hatCoefficient_congr (χ : Region → ℤ) (x y : H.Generator) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).hatCoefficient (χ ∘ eRegion.symm)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase x)
        (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase y) =
      H.hatCoefficient χ x y := by
  rw [hatCoefficient_def, hatCoefficient_def, hatDomains_congr,
    Set.ncard_image_of_injective _ (Equiv.arrowCongr eRegion (Equiv.refl ℤ)).injective]

/-- `congrChainLinearEquiv` intertwines the combinatorial hat differentials of `H` and
`congr H`. -/
theorem hatDifferential_comp_congrChainLinearEquiv (χ : Region → ℤ) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).hatDifferential (χ ∘ eRegion.symm) ∘ₗ
        (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).toLinearMap =
      (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).toLinearMap ∘ₗ
        H.hatDifferential χ := by
  ext x y'
  obtain ⟨y, rfl⟩ := (congrGeneratorEquiv H eCurveA eCurveB ePoint eRegion eBase).surjective y'
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lsingle_apply,
    congrChainLinearEquiv_single, hatDifferential_single_apply, hatCoefficient_congr,
    congrChainLinearEquiv_apply_apply, Equiv.symm_apply_apply]

/-- Pointwise chain-map identity for `congrChainLinearEquiv` and `hatDifferential`. -/
@[simp]
theorem hatDifferential_congrChainLinearEquiv_apply (χ : Region → ℤ)
    (c : H.Generator →₀ ZMod 2) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).hatDifferential (χ ∘ eRegion.symm)
        (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase c) =
      congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase (H.hatDifferential χ c) :=
  LinearMap.congr_fun
    (hatDifferential_comp_congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ) c

/-- Pointwise chain-map identity for `(congrChainLinearEquiv _ _ _ _ _ _).symm` and
`hatDifferential`. -/
@[simp]
theorem hatDifferential_congrChainLinearEquiv_symm_apply (χ : Region → ℤ)
    (c : (congr H eCurveA eCurveB ePoint eRegion eBase).Generator →₀ ZMod 2) :
    H.hatDifferential χ
        ((congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm c) =
      (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm
        ((congr H eCurveA eCurveB ePoint eRegion eBase).hatDifferential
          (χ ∘ eRegion.symm) c) := by
  apply (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).injective
  rw [LinearEquiv.apply_symm_apply, ← hatDifferential_congrChainLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Structural equivalence `congr` preserves and reflects the square-zero condition
`hatDifferential ∘ₗ hatDifferential = 0`. -/
@[simp]
theorem hatDifferential_congr_comp_self_eq_zero_iff (χ : Region → ℤ) :
    (congr H eCurveA eCurveB ePoint eRegion eBase).hatDifferential (χ ∘ eRegion.symm) ∘ₗ
        (congr H eCurveA eCurveB ePoint eRegion eBase).hatDifferential (χ ∘ eRegion.symm) = 0 ↔
      H.hatDifferential χ ∘ₗ H.hatDifferential χ = 0 := by
  let Φ := congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase
  constructor
  · intro hd
    refine LinearMap.ext fun c ↦ Φ.injective ?_
    have hc := LinearMap.congr_fun hd (Φ c)
    simpa only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero,
      hatDifferential_congrChainLinearEquiv_apply] using hc
  · intro hd
    refine LinearMap.ext fun c' ↦ ?_
    obtain ⟨c, rfl⟩ := Φ.surjective c'
    have hc := congrArg Φ (LinearMap.congr_fun hd c)
    simpa only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, map_zero,
      hatDifferential_congrChainLinearEquiv_apply] using hc

/-- Linear isomorphism between hat cycle submodules induced by `congr`. -/
noncomputable def congrHatCyclesLinearEquiv (χ : Region → ℤ) :
    H.hatCycles χ ≃ₗ[ZMod 2]
      (congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles (χ ∘ eRegion.symm) :=
  LinearEquiv.ofLinearMap
    (((congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).toLinearMap.comp
      (H.hatCycles χ).subtype).codRestrict
      ((congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles (χ ∘ eRegion.symm)) fun z ↦ by
        rw [mem_hatCycles_iff, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
          hatDifferential_congrChainLinearEquiv_apply, mem_hatCycles_iff.mp z.2, map_zero])
    (((congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm.toLinearMap.comp
      ((congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles
        (χ ∘ eRegion.symm)).subtype).codRestrict
      (H.hatCycles χ) fun z ↦ by
        rw [mem_hatCycles_iff, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
          hatDifferential_congrChainLinearEquiv_symm_apply, mem_hatCycles_iff.mp z.2, map_zero])
    (LinearMap.ext fun _ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply])
    (LinearMap.ext fun _ ↦ Subtype.ext <| by
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.id_apply])

/-- Underlying transported generator chain of `congrHatCyclesLinearEquiv _ _ _ _ _ _ χ z`. -/
@[simp]
theorem coe_congrHatCyclesLinearEquiv_apply (χ : Region → ℤ) (z : H.hatCycles χ) :
    ((congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ z :
        (congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles (χ ∘ eRegion.symm)) :
        (congr H eCurveA eCurveB ePoint eRegion eBase).Generator →₀ ZMod 2) =
      congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase z.1 := by
  rfl

/-- Underlying generator chain of `(congrHatCyclesLinearEquiv _ _ _ _ _ _ χ).symm z`. -/
@[simp]
theorem coe_congrHatCyclesLinearEquiv_symm_apply (χ : Region → ℤ)
    (z : (congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles (χ ∘ eRegion.symm)) :
    ((congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).symm z :
        H.Generator →₀ ZMod 2) =
      (congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm z.1 := by
  rfl

/-- Canonical `ZMod 2`-linear isomorphism on combinatorial hat Heegaard Floer homology induced by
structural equivalence `congr`. -/
noncomputable def congrHatHomologyLinearEquiv (χ : Region → ℤ) :
    H.hatHomology χ ≃ₗ[ZMod 2]
      (congr H eCurveA eCurveB ePoint eRegion eBase).hatHomology (χ ∘ eRegion.symm) :=
  LinearEquiv.ofLinearMap
    ((H.hatBoundariesInCycles χ).mapQ
      ((congr H eCurveA eCurveB ePoint eRegion eBase).hatBoundariesInCycles (χ ∘ eRegion.symm))
      (congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).toLinearMap
      (by rintro z ⟨b, hb⟩
          refine ⟨congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase b, ?_⟩
          rw [hatDifferential_congrChainLinearEquiv_apply, hb]; rfl))
    (((congr H eCurveA eCurveB ePoint eRegion eBase).hatBoundariesInCycles
        (χ ∘ eRegion.symm)).mapQ
      (H.hatBoundariesInCycles χ)
      (congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).symm.toLinearMap
      (by rintro z ⟨b, hb⟩
          refine ⟨(congrChainLinearEquiv H eCurveA eCurveB ePoint eRegion eBase).symm b, ?_⟩
          rw [hatDifferential_congrChainLinearEquiv_symm_apply, hb]; rfl))
    (LinearMap.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact congrArg Submodule.Quotient.mk
        ((congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).apply_symm_apply z))
    (LinearMap.ext fun q ↦ by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact congrArg Submodule.Quotient.mk
        ((congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).symm_apply_apply z))

/-- Action of `congrHatHomologyLinearEquiv` on the homology class of a hat cycle `z`. -/
@[simp]
theorem congrHatHomologyLinearEquiv_apply_mk (χ : Region → ℤ) (z : H.hatCycles χ) :
    congrHatHomologyLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ (H.hatHomologyMk χ z) =
      (congr H eCurveA eCurveB ePoint eRegion eBase).hatHomologyMk (χ ∘ eRegion.symm)
        (congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ z) := by
  rfl

/-- Action of `(congrHatHomologyLinearEquiv _ _ _ _ _ _ χ).symm` on a transported homology
class. -/
@[simp]
theorem congrHatHomologyLinearEquiv_symm_apply_mk (χ : Region → ℤ)
    (z : (congr H eCurveA eCurveB ePoint eRegion eBase).hatCycles (χ ∘ eRegion.symm)) :
    (congrHatHomologyLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).symm
        ((congr H eCurveA eCurveB ePoint eRegion eBase).hatHomologyMk (χ ∘ eRegion.symm) z) =
      H.hatHomologyMk χ
        ((congrHatCyclesLinearEquiv H eCurveA eCurveB ePoint eRegion eBase χ).symm z) := by
  rfl

end HatCongr

end CongrAPI

section Witnesses

open TauCeti.HeegaardRegionSystem

-- Concrete non-vacuity witness on the singly pointed trefoil diagram with nontrivial point and
-- region relabellings (`Equiv.swap 0 1` and `Equiv.swap 0 2`), witnessing preservation of weak
-- admissibility, non-vanishing differential coefficient, square-zero differential, and homology
-- dimension `1`.
example :
    let H := trefoil (fun _ : Unit ↦ (1 : Fin 3))
    let ePoint : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    let eRegion : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
    let H' := congr H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint eRegion (Equiv.refl Unit)
    let χ : Fin 3 → ℤ := ![-1, 1, 1]
    H'.WeaklyAdmissible ∧
      H'.hatDifferential (χ ∘ eRegion.symm) ∘ₗ H'.hatDifferential (χ ∘ eRegion.symm) = 0 ∧
      Module.finrank (ZMod 2) (H'.hatHomology (χ ∘ eRegion.symm)) = 1 ∧
      H'.hatCoefficient 1
        (congrGeneratorEquiv H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint
          eRegion (Equiv.refl Unit) (trefoilGenerator _ 0))
        (congrGeneratorEquiv H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint
          eRegion (Equiv.refl Unit) (trefoilGenerator _ 2)) = 1 := by
  intro H ePoint eRegion H' χ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (weaklyAdmissible_congr_iff H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint eRegion
      (Equiv.refl Unit)).mpr (weaklyAdmissible_trefoil (b := fun _ : Unit ↦ 1))
  · exact (hatDifferential_congr_comp_self_eq_zero_iff H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1))
      ePoint eRegion (Equiv.refl Unit) χ).mpr hatDifferential_trefoil_unit_torus_comp_self
  · rw [← (congrHatHomologyLinearEquiv H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint eRegion
      (Equiv.refl Unit) χ).finrank_eq]
    exact finrank_hatHomology_trefoil_unit_torus
  · simpa using (hatCoefficient_congr H (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1)) ePoint eRegion
      (Equiv.refl Unit) 1 (trefoilGenerator _ 0) (trefoilGenerator _ 2)).trans
      hatCoefficient_trefoil_unit_zero_two

end Witnesses

end HeegaardRegionSystem

end PaperLib

end
