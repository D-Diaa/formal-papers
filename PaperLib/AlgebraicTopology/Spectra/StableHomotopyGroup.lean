module

public import PaperLib.AlgebraicTopology.Spectra.SequentialDirectLimit
public import PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum
public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree

import TauCeti.AlgebraicTopology.EilenbergMacLane.LoopSpace
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.AlgebraicTopology.Homotopy.KillHomotopyGroups

/-!
# $\mathbb{Z}$-Graded Stable Homotopy Groups, Freudenthal Stabilization, and $H\mathbb{Z}$

$\mathbb{Z}$-graded stable homotopy groups $\pi_k^{\mathrm{st}}(E)$ of
`PaperLib.TopSequentialSpectrum` via `PaperLib.AddCommGroup.StepDirectLimit`, stable
$\pi_*$-equivalences, shift/loop natural isomorphisms, Freudenthal stabilization,
$\Omega$-spectrum evaluation, the integral Eilenberg–Mac Lane spectrum $H\mathbb{Z}$, and
separation witnesses under standard Lean axioms.

## Main definitions

* `PaperLib.TopSequentialSpectrum.stemSpaceStart`, `PaperLib.TopSequentialSpectrum.stemDegOffset`:
  starting level $n_0(k) = \max(0, 2 - k)$ and degree offset $d_0(k) = \max(0, k - 2)$.
* `PaperLib.TopSequentialSpectrum.basedPiAddHom`,
  `PaperLib.TopSequentialSpectrum.basedLoopShiftAddEquiv`,
  `PaperLib.TopSequentialSpectrum.bondingHom`,
  `PaperLib.TopSequentialSpectrum.stemStageGroup`,
  `PaperLib.TopSequentialSpectrum.stemBondingHom`,
  `PaperLib.TopSequentialSpectrum.stableHomotopyGroup`,
  `PaperLib.TopSequentialSpectrum.stableHomotopyGroupOf`,
  `PaperLib.TopSequentialSpectrum.stemStageMap`,
  `PaperLib.TopSequentialSpectrum.stableHomotopyGroupMap`,
  `PaperLib.TopSequentialSpectrum.stableHomotopyGroupFunctor`: sequential direct-limit stable
  homotopy groups and induced functorial homomorphisms.
* `PaperLib.TopSequentialSpectrum.stablePiEquivalences`,
  `PaperLib.TopSequentialSpectrum.IsFreudenthalStabilized`: stable $\pi_*$-equivalences and
  Freudenthal $N$-stabilization.
* `PaperLib.TopSequentialSpectrum.shiftOneStableHomotopyGroupAddEquiv`,
  `PaperLib.TopSequentialSpectrum.shiftOneStableHomotopyGroupNatIso`,
  `PaperLib.TopSequentialSpectrum.loopStableHomotopyGroupAddEquiv`,
  `PaperLib.TopSequentialSpectrum.loopStableHomotopyGroupNatIso`,
  `PaperLib.TopSequentialSpectrum.freudenthalStageAddEquiv`,
  `PaperLib.TopSequentialSpectrum.omegaStageZeroAddEquiv`,
  `PaperLib.TopSequentialSpectrum.omegaStableHomotopyGroupNatAddTwoAddEquiv`,
  `PaperLib.TopSequentialSpectrum.omegaStableHomotopyGroupAddEquivOfTwoLe`,
  `PaperLib.TopSequentialSpectrum.omegaStableHomotopyGroupNegNatAddEquiv`,
  `PaperLib.TopSequentialSpectrum.positiveOmegaStageOneAddEquiv`,
  `PaperLib.TopSequentialSpectrum.positiveOmegaStageZeroAddEquiv`: shift, loop, Freudenthal, and
  $\Omega$-spectrum stage evaluations.
* `PaperLib.TopSequentialSpectrum.intEMSpectrum`,
  `PaperLib.TopSequentialSpectrum.intEMToUnitIntervalSpectrum`,
  `PaperLib.TopSequentialSpectrum.constantSphereTwoSpectrum`: concrete $H\mathbb{Z}$ and separation
  witnesses.

## Main results

* `PaperLib.TopSequentialSpectrum.stablePiEquivalences_two_out_of_six`,
  `PaperLib.TopSequentialSpectrum.positiveLevelWeakEquivalences_le_stablePiEquivalences`,
  `PaperLib.TopSequentialSpectrum.levelWeakEquivalences_le_stablePiEquivalences`,
  `PaperLib.TopSequentialSpectrum.mem_stablePiEquivalences_stabilizationHom`: closure and
  two-out-of-six properties of stable $\pi_*$-equivalences and stabilization equivalence.
* `PaperLib.TopSequentialSpectrum.bijective_stableHomotopyGroupOf_of_isFreudenthalStabilized`,
  `IsOmegaSpectrum.bijective_stableHomotopyGroupOf_zero`,
  `IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_one`,
  `IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_zero_of_le_one`: Freudenthal and
  (positive) $\Omega$-spectrum stage stabilization.
* `PaperLib.TopSequentialSpectrum` concentration for Eilenberg–Mac Lane spectra and
  $H\mathbb{Z}$: `nonempty_stableHomotopyGroup_zero_addEquiv_of_isEilenbergMacLaneSpace`,
  `subsingleton_stableHomotopyGroup_of_isEilenbergMacLaneSpace`,
  `nonempty_stableHomotopyGroup_zero_intEMSpectrum`,
  `subsingleton_stableHomotopyGroup_intEMSpectrum`.
* `PaperLib.TopSequentialSpectrum` separation and non-stabilization witnesses:
  `not_mem_stablePiEquivalences_intEMToUnitIntervalSpectrum`,
  `mem_stablePiEquivalences_stabilizationHom_boolZeroUnitIntervalSpectrum`,
  `not_mem_levelWeakEquivalences_stabilizationHom_boolZeroUnitIntervalSpectrum`,
  `not_isFreudenthalStabilized_constantSphereTwoSpectrum`.

## References

* J. F. Adams, *Stable homotopy and generalised homology*, Univ. Chicago Press, 1974.
* H. Freudenthal, *Über die Klassen der Sphärenabbildungen I. Große Dimensionen*, Compos. Math.
  5 (1938), 299–314.
* A. Hatcher, *Algebraic topology*, Cambridge Univ. Press, 2002, ISBN 0-521-79540-0.
* R. M. Switzer, *Algebraic Topology — Homotopy and Homology*, Springer-Verlag, 1975,
  doi:10.1007/978-3-642-61923-6.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.MorphismProperty Metric Topology
open scoped Topology.Homotopy ContinuousMap
universe u v

/-! ### 1. $\mathbb{Z}$-Graded Stable Homotopy Groups and Freudenthal Stabilization -/

namespace PaperLib.TopSequentialSpectrum
open TauCeti PaperLib.AddCommGroup PaperLib.BasedTopologicalSpace
open PaperLib.TopSequentialSpectrum.IsOmegaSpectrum
open PaperLib.TopSequentialSpectrum.IsPositiveOmegaSpectrum
/-- Starting spectrum level $n_0(k) = \max(0, 2 - k) \in \mathbb{N}$ for stem $k \in \mathbb{Z}$. -/
@[expose] def stemSpaceStart (k : ℤ) : ℕ := (max 0 (2 - k)).natAbs

/-- Starting degree offset $d_0(k) = \max(0, k - 2) \in \mathbb{N}$ for stem $k \in \mathbb{Z}$. -/
@[expose] def stemDegOffset (k : ℤ) : ℕ := (max 0 (k - 2)).natAbs

/-- Definitional formula for `stemSpaceStart k`. -/
theorem stemSpaceStart_def (k : ℤ) : stemSpaceStart k = (max 0 (2 - k)).natAbs := rfl

/-- Definitional formula for `stemDegOffset k`. -/
theorem stemDegOffset_def (k : ℤ) : stemDegOffset k = (max 0 (k - 2)).natAbs := rfl

/-- Coercing `stemSpaceStart k` to `ℤ` yields `max 0 (2 - k)`. -/
@[simp, grind =] theorem coe_stemSpaceStart (k : ℤ) : (stemSpaceStart k : ℤ) = max 0 (2 - k) := by
  rw [stemSpaceStart_def, Int.natCast_natAbs, abs_of_nonneg (le_max_left 0 (2 - k))]

/-- Coercing `stemDegOffset k` to `ℤ` yields `max 0 (k - 2)`. -/
@[simp, grind =] theorem coe_stemDegOffset (k : ℤ) : (stemDegOffset k : ℤ) = max 0 (k - 2) := by
  rw [stemDegOffset_def, Int.natCast_natAbs, abs_of_nonneg (le_max_left 0 (k - 2))]

/-- Stem identity $(d_0(k) + 2 : \mathbb{Z}) = k + n_0(k)$ in $\mathbb{Z}$. -/
theorem stemDegOffset_add_two_eq (k : ℤ) :
    ((stemDegOffset k : ℤ) + 2) = k + (stemSpaceStart k : ℤ) := by
  have := coe_stemSpaceStart k; have := coe_stemDegOffset k; omega

/-- Stagewise stem identity $(d_0(k) + r + 2 : \mathbb{Z}) = k + (n_0(k) + r : \mathbb{Z})$. -/
theorem stemDegOffset_add_stage_add_two_eq (k : ℤ) (r : ℕ) :
    ((stemDegOffset k + r + 2 : ℕ) : ℤ) = k + ((stemSpaceStart k + r : ℕ) : ℤ) := by
  have := stemDegOffset_add_two_eq k; push_cast; omega

private lemma stemSpaceStart_of_le_two {k : ℤ} (hk : k ≤ 2) : (stemSpaceStart k : ℤ) = 2 - k := by
  rw [coe_stemSpaceStart, max_eq_right (by omega)]

private lemma stemSpaceStart_eq_zero_of_two_le {k : ℤ} (hk : 2 ≤ k) : stemSpaceStart k = 0 :=
  Nat.cast_injective <| by rw [coe_stemSpaceStart, max_eq_left (by omega)]; rfl

private lemma stemDegOffset_eq_zero_of_le_two {k : ℤ} (hk : k ≤ 2) : stemDegOffset k = 0 :=
  Nat.cast_injective <| by rw [coe_stemDegOffset, max_eq_left (by omega)]; rfl

private lemma stemDegOffset_of_two_le {k : ℤ} (hk : 2 ≤ k) : (stemDegOffset k : ℤ) = k - 2 := by
  rw [coe_stemDegOffset, max_eq_right (by omega)]

/-- At stem `0`, the starting spectrum level is `2`. -/
@[simp, grind =] theorem stemSpaceStart_zero : stemSpaceStart 0 = 2 := by decide

/-- At stem `0`, the starting degree offset is `0`. -/
@[simp, grind =] theorem stemDegOffset_zero : stemDegOffset 0 = 0 := by decide

/-- At nonpositive stem `-m`, the starting spectrum level is `m + 2`. -/
@[simp, grind =] theorem stemSpaceStart_neg_natCast (m : ℕ) : stemSpaceStart (-(m : ℤ)) = m + 2 :=
  Nat.cast_injective <| by rw [coe_stemSpaceStart]; push_cast; omega

/-- At nonpositive stem `-m`, the starting degree offset is `0`. -/
@[simp, grind =] theorem stemDegOffset_neg_natCast (m : ℕ) : stemDegOffset (-(m : ℤ)) = 0 :=
  stemDegOffset_eq_zero_of_le_two (by omega)

/-- At stem `m + 2`, the starting spectrum level is `0`. -/
@[simp, grind =] theorem stemSpaceStart_natCast_add_two (m : ℕ) :
    stemSpaceStart ((m : ℤ) + 2) = 0 := stemSpaceStart_eq_zero_of_two_le (by omega)

/-- At stem `m + 2`, the starting degree offset is `m`. -/
@[simp, grind =] theorem stemDegOffset_natCast_add_two (m : ℕ) :
    stemDegOffset ((m : ℤ) + 2) = m := Nat.cast_injective <| by rw [coe_stemDegOffset]; omega

private lemma bijective_homotopyGroupMap_iff_of_eq {N X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : C(X, Y)) (hy : f x = y) :
    Function.Bijective (HomotopyGroup.map (N := N) f hy) ↔
      Function.Bijective (HomotopyGroup.map (N := N) (x := x) f rfl) := by subst hy; rfl
section BasedPi
variable {X Y Z : BasedTopologicalSpace.{u}}
/-- Additive group homomorphism on $\pi_{d+2}$ induced by a pointed morphism `g : X ⟶ Y`. -/
@[expose] def basedPiAddHom (d : ℕ) (g : X ⟶ Y) :
    Additive (π_ (d + 2) X.carrier X.basepoint) →+ Additive (π_ (d + 2) Y.carrier Y.basepoint) :=
  (HomotopyGroup.mapHom (N := Fin (d + 2)) g.toContinuousMap g.map_basepoint).toAdditive

/-- Definitional expansion of `basedPiAddHom d g` via `HomotopyGroup.mapHom`. -/
theorem basedPiAddHom_def (d : ℕ) (g : X ⟶ Y) : basedPiAddHom d g =
    (HomotopyGroup.mapHom (N := Fin (d + 2)) g.toContinuousMap g.map_basepoint).toAdditive := rfl

/-- Pointwise evaluation of `basedPiAddHom d g`. -/
@[simp, grind =] theorem basedPiAddHom_apply (d : ℕ) (g : X ⟶ Y)
    (a : Additive (π_ (d + 2) X.carrier X.basepoint)) : basedPiAddHom d g a = Additive.ofMul
      (HomotopyGroup.map (N := Fin (d + 2)) g.toContinuousMap g.map_basepoint (Additive.toMul a)) :=
  rfl

/-- `basedPiAddHom d` sends `BasedTopologicalSpace.Hom.id X` to the identity homomorphism. -/
@[simp, grind =] theorem basedPiAddHom_hom_id (X : BasedTopologicalSpace.{u}) (d : ℕ) :
    basedPiAddHom d (BasedTopologicalSpace.Hom.id X) =
      AddMonoidHom.id (Additive (π_ (d + 2) X.carrier X.basepoint)) :=
  AddMonoidHom.ext fun a ↦ (congrArg Additive.ofMul ((HomotopyGroup.map_congr (N := Fin (d + 2))
    (BasedTopologicalSpace.Hom.toContinuousMap_id X) (BasedTopologicalSpace.Hom.id X).map_basepoint
    (rfl : ContinuousMap.id X.carrier X.basepoint = X.basepoint) (Additive.toMul a)).trans
    (HomotopyGroup.map_id_apply (Additive.toMul a)))).trans (ofMul_toMul a)

/-- `basedPiAddHom d` sends the categorical identity `𝟙 X` to the identity homomorphism. -/
theorem basedPiAddHom_id (X : BasedTopologicalSpace.{u}) (d : ℕ) : basedPiAddHom d (𝟙 X) =
    AddMonoidHom.id (Additive (π_ (d + 2) X.carrier X.basepoint)) := by
  rw [BasedTopologicalSpace.id_eq_hom_id, basedPiAddHom_hom_id]

/-- `basedPiAddHom d` preserves composition of pointed maps. -/
@[simp, grind =] theorem basedPiAddHom_hom_comp (d : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    basedPiAddHom d (g.comp f) = (basedPiAddHom d g).comp (basedPiAddHom d f) :=
  AddMonoidHom.ext fun a ↦ by
    rw [basedPiAddHom_apply, AddMonoidHom.comp_apply, basedPiAddHom_apply, basedPiAddHom_apply,
      toMul_ofMul, HomotopyGroup.map_comp_apply]
    exact congrArg Additive.ofMul (HomotopyGroup.map_congr (N := Fin (d + 2))
      (BasedTopologicalSpace.Hom.toContinuousMap_comp g f) _ _ (Additive.toMul a))

/-- `basedPiAddHom d` preserves categorical composition `f ≫ g`. -/
theorem basedPiAddHom_comp (d : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    basedPiAddHom d (f ≫ g) = (basedPiAddHom d g).comp (basedPiAddHom d f) := by
  rw [BasedTopologicalSpace.comp_eq_hom_comp, basedPiAddHom_hom_comp]

private lemma basedPiAddHom_eq_zero_of_const (d : ℕ) (g : X ⟶ Y)
    (hg : g.toContinuousMap = ContinuousMap.const X.carrier Y.basepoint) : basedPiAddHom d g = 0 :=
  AddMonoidHom.ext fun a ↦ by
    have hc := (HomotopyGroup.map_congr (N := Fin (d + 2)) hg g.map_basepoint rfl
      (Additive.toMul a)).trans (HomotopyGroup.map_continuousMap_const_apply_eq_one
        (x := X.basepoint) Y.basepoint rfl (Additive.toMul a))
    rw [basedPiAddHom_apply, AddMonoidHom.zero_apply, hc, ofMul_one]

/-- A pointed weak homotopy equivalence induces a bijection on `basedPiAddHom d`. -/
theorem bijective_basedPiAddHom_of_isWeakHomotopyEquivalence (d : ℕ) {g : X ⟶ Y}
    (hg : g.toContinuousMap.IsWeakHomotopyEquivalence) : Function.Bijective (basedPiAddHom d g) :=
  Additive.ofMul.bijective.comp (((bijective_homotopyGroupMap_iff_of_eq g.toContinuousMap
    g.map_basepoint).2 (hg.bijective (d + 2) X.basepoint)).comp Additive.toMul.bijective)

/-- Additive loop-space shift isomorphism $\pi_{d+2}(\Omega X) \simeq_+ \pi_{d+3}(X)$. -/
@[expose] def basedLoopShiftAddEquiv (X : BasedTopologicalSpace.{u}) (d : ℕ) :
    Additive (π_ (d + 2) (BasedTopologicalSpace.loopFunctor.obj X).carrier
      (BasedTopologicalSpace.loopFunctor.obj X).basepoint) ≃+
      Additive (π_ (d + 3) X.carrier X.basepoint) :=
  (HomotopyGroup.pathLoopSpaceMulEquiv (X := X.carrier) (x := X.basepoint) (d + 1)).toAdditive

/-- Definitional expansion of `basedLoopShiftAddEquiv X d`. -/
theorem basedLoopShiftAddEquiv_def (X : BasedTopologicalSpace.{u}) (d : ℕ) :
    basedLoopShiftAddEquiv X d = (HomotopyGroup.pathLoopSpaceMulEquiv
      (X := X.carrier) (x := X.basepoint) (d + 1)).toAdditive := rfl

/-- Pointwise evaluation of `basedLoopShiftAddEquiv X d`. -/
@[grind =] theorem basedLoopShiftAddEquiv_apply (X : BasedTopologicalSpace.{u}) (d : ℕ)
    (a : Additive (π_ (d + 2) (BasedTopologicalSpace.loopFunctor.obj X).carrier
      (BasedTopologicalSpace.loopFunctor.obj X).basepoint)) : basedLoopShiftAddEquiv X d a =
    Additive.ofMul (HomotopyGroup.pathLoopSpaceMulEquiv (d + 1) (Additive.toMul a)) := rfl

/-- Pointwise evaluation of `(basedLoopShiftAddEquiv X d).symm`. -/
@[grind =] theorem basedLoopShiftAddEquiv_symm_apply (X : BasedTopologicalSpace.{u}) (d : ℕ)
    (b : Additive (π_ (d + 3) X.carrier X.basepoint)) : (basedLoopShiftAddEquiv X d).symm b =
    Additive.ofMul ((HomotopyGroup.pathLoopSpaceMulEquiv (d + 1)).symm (Additive.toMul b)) := rfl

/-- Naturality of `basedLoopShiftAddEquiv` with respect to pointed morphisms `g : X ⟶ Y`. -/
theorem basedLoopShiftAddEquiv_naturality (d : ℕ) (g : X ⟶ Y) :
    (basedPiAddHom (d + 1) g).comp (basedLoopShiftAddEquiv X d).toAddMonoidHom =
      (basedLoopShiftAddEquiv Y d).toAddMonoidHom.comp
        (basedPiAddHom d (BasedTopologicalSpace.loopFunctor.map g)) :=
  AddMonoidHom.ext fun a ↦ by
    let F : C(Ω X.carrier X.basepoint, Ω Y.carrier Y.basepoint) :=
      (BasedTopologicalSpace.loopFunctor.map g).toContinuousMap
    have hF (γ : Ω X.carrier X.basepoint) (t : unitInterval) : F γ t = g.toContinuousMap (γ t) := by
      dsimp only [F]; rw [BasedTopologicalSpace.loopFunctor_map_toContinuousMap]
      exact g.toContinuousMap.loopMap_apply g.map_basepoint γ t
    exact congrArg Additive.ofMul ((ContinuousMap.pathLoopSpaceMulEquiv_map g.toContinuousMap
      g.map_basepoint F hF (d + 1) (Additive.toMul a)).symm.trans
      (congrArg (HomotopyGroup.pathLoopSpaceMulEquiv (d + 1))
        (HomotopyGroup.map_congr rfl _ _ (Additive.toMul a))))
end BasedPi
section SpectrumGroups
variable (E : TopSequentialSpectrum.{u})
/-- Abelian-range bonding homomorphism $\pi_{d+2}(X_n, x_n) \to \pi_{d+3}(X_{n+1}, x_{n+1})$. -/
@[expose] def bondingHom (d n : ℕ) :
    Additive (π_ (d + 2) (E.level n).carrier (E.level n).basepoint) →+
      Additive (π_ (d + 3) (E.level (n + 1)).carrier (E.level (n + 1)).basepoint) :=
  (basedLoopShiftAddEquiv (E.level (n + 1)) d).toAddMonoidHom.comp
    (basedPiAddHom d (E.adjointStructureMap n))

/-- Definitional expansion of `E.bondingHom d n`. -/
theorem bondingHom_def (d n : ℕ) : E.bondingHom d n =
    (basedLoopShiftAddEquiv (E.level (n + 1)) d).toAddMonoidHom.comp
      (basedPiAddHom d (E.adjointStructureMap n)) := rfl

/-- Pointwise evaluation of `E.bondingHom d n`. -/
@[simp, grind =] theorem bondingHom_apply (d n : ℕ)
    (a : Additive (π_ (d + 2) (E.level n).carrier (E.level n).basepoint)) : E.bondingHom d n a =
    basedLoopShiftAddEquiv (E.level (n + 1)) d (basedPiAddHom d (E.adjointStructureMap n) a) := rfl

/-- If `E.adjointStructureMap n` is a weak homotopy equivalence, `E.bondingHom d n` is bijective. -/
theorem bijective_bondingHom_of_isWeakHomotopyEquivalence (d n : ℕ)
    (h : (E.adjointStructureMap n).toContinuousMap.IsWeakHomotopyEquivalence) :
    Function.Bijective (E.bondingHom d n) :=
  (basedLoopShiftAddEquiv (E.level (n + 1)) d).bijective.comp
    (bijective_basedPiAddHom_of_isWeakHomotopyEquivalence d h)

/-- Stage abelian group $A_{k, r}(E) = \pi_{d_0(k)+r+2}(X_{n_0(k)+r}, x_{n_0(k)+r})$. -/
abbrev stemStageGroup (k : ℤ) (r : ℕ) : Type u := Additive (π_ (stemDegOffset k + r + 2)
  (E.level (stemSpaceStart k + r)).carrier (E.level (stemSpaceStart k + r)).basepoint)

private def stageCastAddEquiv {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    [Nontrivial (Fin d₁)] [Nontrivial (Fin d₂)] :
    Additive (π_ d₁ (E.level n₁).carrier (E.level n₁).basepoint) ≃+
      Additive (π_ d₂ (E.level n₂).carrier (E.level n₂).basepoint) := by
  cases hd; cases hn; exact AddEquiv.refl _

private lemma stageCastAddEquiv_eq_cast {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂)
    [Nontrivial (Fin d₁)] [Nontrivial (Fin d₂)]
    (x : Additive (π_ d₁ (E.level n₁).carrier (E.level n₁).basepoint)) :
    stageCastAddEquiv E hd hn x = cast (by rw [hd, hn]) x := by cases hd; cases hn; rfl

private def levelStageCongrAddEquiv {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂) :
    Additive (π_ (d₁ + 2) (E.level n₁).carrier (E.level n₁).basepoint) ≃+
      Additive (π_ (d₂ + 2) (E.level n₂).carrier (E.level n₂).basepoint) :=
  stageCastAddEquiv E (congrArg (· + 2) hd) hn

private theorem levelStageCongrAddEquiv_bondingHom {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂) :
    (E.bondingHom d₂ n₂).comp (levelStageCongrAddEquiv E hd hn).toAddMonoidHom =
      (levelStageCongrAddEquiv E (congrArg (· + 1) hd) (congrArg (· + 1) hn)).toAddMonoidHom.comp
        (E.bondingHom d₁ n₁) := by cases hd; cases hn; rfl

/-- Stage-transition bonding homomorphism $\tau_{k, r}^E \colon A_{k, r}(E) \to A_{k, r+1}(E)$. -/
@[expose] def stemBondingHom (k : ℤ) (r : ℕ) : E.stemStageGroup k r →+ E.stemStageGroup k (r + 1) :=
  E.bondingHom (stemDegOffset k + r) (stemSpaceStart k + r)

/-- Definitional expansion of `E.stemBondingHom k r`. -/
theorem stemBondingHom_def (k : ℤ) (r : ℕ) :
    E.stemBondingHom k r = E.bondingHom (stemDegOffset k + r) (stemSpaceStart k + r) := rfl

/-- Stable homotopy group $\pi_k^{\mathrm{st}}(E) := \varinjlim_r (A_{k, r}(E), \tau_{k, r}^E)$. -/
abbrev stableHomotopyGroup (k : ℤ) : Type u :=
  StepDirectLimit (E.stemStageGroup k) (E.stemBondingHom k)

/-- Canonical colimit insertion $\iota_r \colon A_{k, r}(E) \to \pi_k^{\mathrm{st}}(E)$. -/
@[expose] def stableHomotopyGroupOf (k : ℤ) (r : ℕ) :
    E.stemStageGroup k r →+ E.stableHomotopyGroup k :=
  StepDirectLimit.of (E.stemStageGroup k) (E.stemBondingHom k) r

/-- Definitional expansion of `E.stableHomotopyGroupOf k r` as `StepDirectLimit.of`. -/
theorem stableHomotopyGroupOf_def (k : ℤ) (r : ℕ) : E.stableHomotopyGroupOf k r =
    StepDirectLimit.of (E.stemStageGroup k) (E.stemBondingHom k) r := rfl

/-- The colimit insertions intertwine `E.stemBondingHom k r` with the stage-$r$ insertion. -/
@[simp, grind =] theorem stableHomotopyGroupOf_stemBondingHom (k : ℤ) (r : ℕ)
    (x : E.stemStageGroup k r) : E.stableHomotopyGroupOf k (r + 1) (E.stemBondingHom k r x) =
      E.stableHomotopyGroupOf k r x := StepDirectLimit.of_step r x
end SpectrumGroups
section SpectrumMaps
variable {E F : TopSequentialSpectrum.{u}}
/-- Naturality of `bondingHom` with respect to `f : E ⟶ F`. -/
theorem bondingHom_naturality (f : E ⟶ F) (d n : ℕ) :
    (F.bondingHom d n).comp (basedPiAddHom d (f.app n)) =
      (basedPiAddHom (d + 1) (f.app (n + 1))).comp (E.bondingHom d n) := by
  rw [bondingHom_def, bondingHom_def, AddMonoidHom.comp_assoc, ← basedPiAddHom_comp, ← f.comm n,
    basedPiAddHom_comp, ← AddMonoidHom.comp_assoc, ← basedLoopShiftAddEquiv_naturality,
    AddMonoidHom.comp_assoc]

private theorem levelStageCongrAddEquiv_naturality (f : E ⟶ F)
    {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ = d₂) (hn : n₁ = n₂) :
    (basedPiAddHom d₂ (f.app n₂)).comp (levelStageCongrAddEquiv E hd hn).toAddMonoidHom =
      (levelStageCongrAddEquiv F hd hn).toAddMonoidHom.comp (basedPiAddHom d₁ (f.app n₁)) := by
  cases hd; cases hn; rfl

/-- Stagewise homomorphism $(f_{n_0(k)+r})_* \colon A_{k, r}(E) \to A_{k, r}(F)$. -/
@[expose] def stemStageMap (f : E ⟶ F) (k : ℤ) (r : ℕ) :
    E.stemStageGroup k r →+ F.stemStageGroup k r :=
  basedPiAddHom (stemDegOffset k + r) (f.app (stemSpaceStart k + r))

/-- Definitional expansion of `stemStageMap f k r`. -/
theorem stemStageMap_def (f : E ⟶ F) (k : ℤ) (r : ℕ) :
    stemStageMap f k r = basedPiAddHom (stemDegOffset k + r) (f.app (stemSpaceStart k + r)) := rfl

/-- Stagewise maps `stemStageMap f k r` commute with `stemBondingHom`. -/
theorem stemBondingHom_comp_stemStageMap (f : E ⟶ F) (k : ℤ) (r : ℕ) :
    (F.stemBondingHom k r).comp (stemStageMap f k r) =
      (stemStageMap f k (r + 1)).comp (E.stemBondingHom k r) :=
  bondingHom_naturality f (stemDegOffset k + r) (stemSpaceStart k + r)

/-- Induced homomorphism $\pi_k^{\mathrm{st}}(f) \colon \pi_k^{\mathrm{st}}(E) \to
\pi_k^{\mathrm{st}}(F)$. -/
@[expose] def stableHomotopyGroupMap (f : E ⟶ F) (k : ℤ) :
    E.stableHomotopyGroup k →+ F.stableHomotopyGroup k :=
  StepDirectLimit.map (stemStageMap f k) (stemBondingHom_comp_stemStageMap f k)

/-- Definitional expansion of `stableHomotopyGroupMap f k` as `StepDirectLimit.map`. -/
theorem stableHomotopyGroupMap_def (f : E ⟶ F) (k : ℤ) : stableHomotopyGroupMap f k =
    StepDirectLimit.map (stemStageMap f k) (stemBondingHom_comp_stemStageMap f k) := rfl

/-- Pointwise action of `stableHomotopyGroupMap f k` on a stage-$r$ colimit generator. -/
@[simp, grind =] theorem stableHomotopyGroupMap_of (f : E ⟶ F) (k : ℤ) (r : ℕ)
    (x : E.stemStageGroup k r) : stableHomotopyGroupMap f k (E.stableHomotopyGroupOf k r x) =
      F.stableHomotopyGroupOf k r (stemStageMap f k r x) := rfl

/-- Homomorphism-level naturality of `stableHomotopyGroupMap f k` with colimit insertions. -/
@[simp, grind =] theorem stableHomotopyGroupMap_comp_of (f : E ⟶ F) (k : ℤ) (r : ℕ) :
    (stableHomotopyGroupMap f k).comp (E.stableHomotopyGroupOf k r) =
      (F.stableHomotopyGroupOf k r).comp (stemStageMap f k r) := rfl
end SpectrumMaps

/-- At every stage, `stemStageMap (𝟙 E) k r` is the identity homomorphism. -/
@[simp, grind =] theorem stemStageMap_id (E : TopSequentialSpectrum.{u}) (k : ℤ) (r : ℕ) :
    stemStageMap (𝟙 E) k r = AddMonoidHom.id (E.stemStageGroup k r) := by
  rw [stemStageMap_def, id_app, basedPiAddHom_id]

/-- At every stage, `stemStageMap` preserves composition of spectrum morphisms. -/
@[simp, grind =] theorem stemStageMap_comp {E F G : TopSequentialSpectrum.{u}} (f : E ⟶ F)
    (g : F ⟶ G) (k : ℤ) (r : ℕ) :
    stemStageMap (f ≫ g) k r = (stemStageMap g k r).comp (stemStageMap f k r) := by
  rw [stemStageMap_def, comp_app, basedPiAddHom_comp]; rfl

/-- Stable $\pi_*$-equivalences: morphisms inducing bijections on all $\pi_k^{\mathrm{st}}$. -/
@[expose] def stablePiEquivalences : MorphismProperty TopSequentialSpectrum.{u} :=
  fun _ _ f ↦ ∀ k : ℤ, Function.Bijective (stableHomotopyGroupMap f k)

/-- Membership in `stablePiEquivalences` means bijectivity on `stableHomotopyGroupMap f k` for
every stem $k \in \mathbb{Z}$. -/
@[grind =] theorem mem_stablePiEquivalences_iff
    {E F : TopSequentialSpectrum.{u}} {f : E ⟶ F} :
    stablePiEquivalences f ↔ ∀ k : ℤ, Function.Bijective (stableHomotopyGroupMap f k) := Iff.rfl

/-- `E` is Freudenthal $N$-stabilized if `E.bondingHom d n` is bijective for $(d + 2) + N < 2 n$. -/
class IsFreudenthalStabilized (E : TopSequentialSpectrum.{u}) (N : ℕ) : Prop where
  /-- Bijectivity of `E.bondingHom d n` throughout $(d + 2) + N < 2 n$. -/
  bijective_bondingHom : ∀ ⦃d n : ℕ⦄, (d + 2) + N < 2 * n → Function.Bijective (E.bondingHom d n)

/-- `E.IsFreudenthalStabilized N` holds iff `E.bondingHom d n` is bijective whenever
$(d + 2) + N < 2 n$. -/
@[grind =] theorem isFreudenthalStabilized_iff (E : TopSequentialSpectrum.{u}) (N : ℕ) :
    E.IsFreudenthalStabilized N ↔
      ∀ ⦃d n : ℕ⦄, (d + 2) + N < 2 * n → Function.Bijective (E.bondingHom d n) :=
  ⟨fun h ↦ h.bijective_bondingHom, fun h ↦ ⟨h⟩⟩

/-- Upward monotonicity of `IsFreudenthalStabilized` in the offset $N$. -/
theorem IsFreudenthalStabilized.mono {E : TopSequentialSpectrum.{u}} {N₁ N₂ : ℕ}
    (hE : E.IsFreudenthalStabilized N₁) (hN : N₁ ≤ N₂) : E.IsFreudenthalStabilized N₂ :=
  ⟨fun _ _ hdn ↦ hE.bijective_bondingHom (by omega)⟩

/-! ### 2. Functoriality, Closure of Stable Equivalences, and Loop/Shift Isomorphisms -/

/-- Identity law $\pi_k^{\mathrm{st}}(\mathrm{id}_E) = \mathrm{id}_{\pi_k^{\mathrm{st}}(E)}$. -/
@[simp, grind =] theorem stableHomotopyGroupMap_id (E : TopSequentialSpectrum.{u}) (k : ℤ) :
    stableHomotopyGroupMap (𝟙 E) k = AddMonoidHom.id (E.stableHomotopyGroup k) :=
  StepDirectLimit.hom_ext fun r ↦ by
    rw [← stableHomotopyGroupOf_def, stableHomotopyGroupMap_comp_of, stemStageMap_id,
      AddMonoidHom.comp_id, AddMonoidHom.id_comp]

/-- Functorial composition law for `stableHomotopyGroupMap`. -/
@[simp, grind =] theorem stableHomotopyGroupMap_comp {E F G : TopSequentialSpectrum.{u}}
    (f : E ⟶ F) (g : F ⟶ G) (k : ℤ) : stableHomotopyGroupMap (f ≫ g) k =
      (stableHomotopyGroupMap g k).comp (stableHomotopyGroupMap f k) :=
  StepDirectLimit.hom_ext fun r ↦ by
    rw [← stableHomotopyGroupOf_def, stableHomotopyGroupMap_comp_of, stemStageMap_comp,
      AddMonoidHom.comp_assoc, stableHomotopyGroupMap_comp_of, ← AddMonoidHom.comp_assoc,
      ← AddMonoidHom.comp_assoc, stableHomotopyGroupMap_comp_of]

/-- The $k$-th stable homotopy group functor $\mathsf{Sp}^{\mathbb{N}} \to \mathbf{Ab}$. -/
@[expose] def stableHomotopyGroupFunctor (k : ℤ) :
    TopSequentialSpectrum.{u} ⥤ AddCommGrpCat.{u} where
  obj E := AddCommGrpCat.of (E.stableHomotopyGroup k)
  map f := AddCommGrpCat.ofHom (stableHomotopyGroupMap f k)
  map_id E := AddCommGrpCat.hom_ext (stableHomotopyGroupMap_id E k)
  map_comp f g := AddCommGrpCat.hom_ext (stableHomotopyGroupMap_comp f g k)

/-- On objects, `stableHomotopyGroupFunctor k` sends `E` to `E.stableHomotopyGroup k`. -/
@[simp, grind =] theorem stableHomotopyGroupFunctor_obj (k : ℤ) (E : TopSequentialSpectrum.{u}) :
    (stableHomotopyGroupFunctor k).obj E = AddCommGrpCat.of (E.stableHomotopyGroup k) := rfl

/-- On morphisms, `stableHomotopyGroupFunctor k` sends `f` to `stableHomotopyGroupMap f k`. -/
@[simp, grind =] theorem stableHomotopyGroupFunctor_map (k : ℤ) {E F : TopSequentialSpectrum.{u}}
    (f : E ⟶ F) :
    (stableHomotopyGroupFunctor k).map f = AddCommGrpCat.ofHom (stableHomotopyGroupMap f k) := rfl

/-- Two-out-of-three property for `stablePiEquivalences`. -/
instance instHasTwoOutOfThreeStablePiEquivalences :
    stablePiEquivalences.{u}.HasTwoOutOfThreeProperty where
  comp_mem f g hf hg k := by
    rw [stableHomotopyGroupMap_comp, AddMonoidHom.coe_comp]; exact (hg k).comp (hf k)
  of_postcomp f g hg hfg k := by
    have h := hfg k; rw [stableHomotopyGroupMap_comp, AddMonoidHom.coe_comp] at h
    exact (Function.Bijective.of_comp_iff' (hg k) _).1 h
  of_precomp f g hf hfg k := by
    have h := hfg k; rw [stableHomotopyGroupMap_comp, AddMonoidHom.coe_comp] at h
    exact (Function.Bijective.of_comp_iff _ (hf k)).1 h

/-- Multiplicative closure (identities and compositions) of `stablePiEquivalences`. -/
instance instIsMultiplicativeStablePiEquivalences :
    stablePiEquivalences.{u}.IsMultiplicative where
  comp_mem := stablePiEquivalences.comp_mem
  id_mem E k := by rw [stableHomotopyGroupMap_id]; exact Function.bijective_id

/-- Stability of `stablePiEquivalences` under retracts in the arrow category. -/
instance instIsStableUnderRetractsStablePiEquivalences :
    stablePiEquivalences.{u}.IsStableUnderRetracts where
  of_retract {_ _ G H f g} h hg k := by
    have hiso : isomorphisms AddCommGrpCat.{u} ((stableHomotopyGroupFunctor k).map g) :=
      (isomorphisms.iff _).2 (AddEquiv.toAddCommGrpIso (X := (stableHomotopyGroupFunctor k).obj G)
        (Y := (stableHomotopyGroupFunctor k).obj H)
        (AddEquiv.ofBijective (stableHomotopyGroupMap g k) (hg k))).isIso_hom
    have hfiso := MorphismProperty.of_retract (h.map (stableHomotopyGroupFunctor k)) hiso
    rw [isomorphisms.iff] at hfiso
    exact (asIso ((stableHomotopyGroupFunctor k).map f)).addCommGroupIsoToAddEquiv.bijective

/-- Every isomorphism of sequential spectra is a stable $\pi_*$-equivalence. -/
theorem stablePiEquivalences_isomorphisms_le :
    isomorphisms TopSequentialSpectrum.{u} ≤ stablePiEquivalences.{u} :=
  isomorphisms_le_of_containsIdentities stablePiEquivalences.{u}

/-- Two-out-of-six property for `stablePiEquivalences`. -/
theorem stablePiEquivalences_two_out_of_six {X Y Z W : TopSequentialSpectrum.{u}}
    {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ W}
    (huv : stablePiEquivalences (u ≫ v)) (hvw : stablePiEquivalences (v ≫ w)) :
    stablePiEquivalences u ∧ stablePiEquivalences v ∧
      stablePiEquivalences w ∧ stablePiEquivalences (u ≫ v ≫ w) := by
  have hv : stablePiEquivalences v := fun k ↦
    ⟨(show Function.Injective (⇑(stableHomotopyGroupMap w k) ∘ ⇑(stableHomotopyGroupMap v k)) by
        simpa [stableHomotopyGroupMap_comp] using (hvw k).1).of_comp,
     (show Function.Surjective (⇑(stableHomotopyGroupMap v k) ∘ ⇑(stableHomotopyGroupMap u k)) by
        simpa [stableHomotopyGroupMap_comp] using (huv k).2).of_comp⟩
  have hu := stablePiEquivalences.of_postcomp u v hv huv
  exact ⟨hu, hv, stablePiEquivalences.of_precomp v w hv hvw,
    stablePiEquivalences.comp_mem u (v ≫ w) hu hvw⟩

/-- Every positive levelwise weak equivalence is a stable $\pi_*$-equivalence. -/
theorem positiveLevelWeakEquivalences_le_stablePiEquivalences :
    positiveLevelWeakEquivalences.{u} ≤ stablePiEquivalences.{u} := fun _ _ f hf k ↦
  StepDirectLimit.bijective_map_of_eventually_bijective (stemStageMap f k)
    (stemBondingHom_comp_stemStageMap f k) 1 fun r hr ↦
    have haux (n) (hn : 1 ≤ n) :
        Function.Bijective (basedPiAddHom (stemDegOffset k + r) (f.app n)) := by
      obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
      exact bijective_basedPiAddHom_of_isWeakHomotopyEquivalence _ (hf s)
    haux _ (by omega)

/-- Every levelwise weak equivalence is a stable $\pi_*$-equivalence. -/
theorem levelWeakEquivalences_le_stablePiEquivalences :
    levelWeakEquivalences.{u} ≤ stablePiEquivalences.{u} :=
  levelWeakEquivalences_le_positiveLevelWeakEquivalences.trans
    positiveLevelWeakEquivalences_le_stablePiEquivalences
section DirectLimitNaturality
variable {A B C D : ℕ → Type u} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, AddCommGroup (D n)]
  {gA : ∀ n, A n →+ A (n + 1)} {gB : ∀ n, B n →+ B (n + 1)}
  {gC : ∀ n, C n →+ C (n + 1)} {gD : ∀ n, D n →+ D (n + 1)}
private lemma congrAddEquiv_map_comm {φ : ∀ n, A n →+ C n} {ψ : ∀ n, B n →+ D n}
    {hφ : ∀ n, (gC n).comp (φ n) = (φ (n + 1)).comp (gA n)}
    {hψ : ∀ n, (gD n).comp (ψ n) = (ψ (n + 1)).comp (gB n)}
    {eA : ∀ n, A n ≃+ B n} {eC : ∀ n, C n ≃+ D n}
    {heA : ∀ n, (gB n).comp (eA n).toAddMonoidHom = (eA (n + 1)).toAddMonoidHom.comp (gA n)}
    {heC : ∀ n, (gD n).comp (eC n).toAddMonoidHom = (eC (n + 1)).toAddMonoidHom.comp (gC n)}
    (hnat : ∀ n x, ψ n (eA n x) = eC n (φ n x)) :
    (StepDirectLimit.map ψ hψ).comp (StepDirectLimit.congrAddEquiv eA heA : _ →+ _) =
      (StepDirectLimit.congrAddEquiv eC heC : _ →+ _).comp (StepDirectLimit.map φ hφ) :=
  StepDirectLimit.hom_ext fun r ↦ AddMonoidHom.ext fun x ↦ by
    change StepDirectLimit.map ψ hψ (StepDirectLimit.congrAddEquiv eA heA
      (StepDirectLimit.of A gA r x)) = StepDirectLimit.congrAddEquiv eC heC
        (StepDirectLimit.of C gC r (φ r x))
    rw [StepDirectLimit.congrAddEquiv_of, StepDirectLimit.congrAddEquiv_of,
      StepDirectLimit.map_of, hnat]

private lemma congrAddEquiv_shiftOne_map_comm {φ : ∀ n, A n →+ C n} {ψ : ∀ n, B n →+ D n}
    {hφ : ∀ n, (gC n).comp (φ n) = (φ (n + 1)).comp (gA n)}
    {hψ : ∀ n, (gD n).comp (ψ n) = (ψ (n + 1)).comp (gB n)}
    {eA : ∀ n, A n ≃+ B (n + 1)} {eC : ∀ n, C n ≃+ D (n + 1)}
    {heA : ∀ n, (gB (n + 1)).comp (eA n).toAddMonoidHom = (eA (n + 1)).toAddMonoidHom.comp (gA n)}
    {heC : ∀ n, (gD (n + 1)).comp (eC n).toAddMonoidHom = (eC (n + 1)).toAddMonoidHom.comp (gC n)}
    (hnat : ∀ n x, ψ (n + 1) (eA n x) = eC n (φ n x)) :
    (StepDirectLimit.map ψ hψ).comp (((StepDirectLimit.congrAddEquiv eA heA).trans
        (StepDirectLimit.shiftOneAddEquiv B gB)) : _ →+ _) =
      (((StepDirectLimit.congrAddEquiv eC heC).trans
        (StepDirectLimit.shiftOneAddEquiv D gD)) : _ →+ _).comp (StepDirectLimit.map φ hφ) :=
  StepDirectLimit.hom_ext fun r ↦ AddMonoidHom.ext fun x ↦ by
    change StepDirectLimit.map ψ hψ (StepDirectLimit.shiftOneAddEquiv B gB
        (StepDirectLimit.congrAddEquiv eA heA (StepDirectLimit.of A gA r x))) =
      StepDirectLimit.shiftOneAddEquiv D gD (StepDirectLimit.congrAddEquiv eC heC
        (StepDirectLimit.of C gC r (φ r x)))
    rw [StepDirectLimit.congrAddEquiv_of, StepDirectLimit.shiftOneAddEquiv_of,
      StepDirectLimit.map_of, StepDirectLimit.congrAddEquiv_of,
      StepDirectLimit.shiftOneAddEquiv_of, hnat]
end DirectLimitNaturality
private def shiftOneStageEquiv (E : TopSequentialSpectrum.{u}) (k : ℤ) (r s : ℕ)
    (hd : stemDegOffset k + r = stemDegOffset (k - 1) + s)
    (hn : stemSpaceStart k + r + 1 = stemSpaceStart (k - 1) + s) :
    ((shiftFunctor 1).obj E).stemStageGroup k r ≃+ E.stemStageGroup (k - 1) s :=
  levelStageCongrAddEquiv E hd hn

private theorem shiftOneStageEquiv_bonding (E : TopSequentialSpectrum.{u}) (k : ℤ) (r s : ℕ)
    (hd : stemDegOffset k + r = stemDegOffset (k - 1) + s)
    (hn : stemSpaceStart k + r + 1 = stemSpaceStart (k - 1) + s) :
    (E.stemBondingHom (k - 1) s).comp (shiftOneStageEquiv E k r s hd hn).toAddMonoidHom =
      (shiftOneStageEquiv E k (r + 1) (s + 1) (by omega) (by omega)).toAddMonoidHom.comp
        (((shiftFunctor 1).obj E).stemBondingHom k r) :=
  levelStageCongrAddEquiv_bondingHom E hd hn

private theorem shiftOneStageEquiv_naturality {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (k : ℤ)
    (r s : ℕ) (hd hn) (x : ((shiftFunctor 1).obj E).stemStageGroup k r) :
    stemStageMap f (k - 1) s (shiftOneStageEquiv E k r s hd hn x) =
      shiftOneStageEquiv F k r s hd hn (stemStageMap ((shiftFunctor 1).map f) k r x) :=
  DFunLike.congr_fun (levelStageCongrAddEquiv_naturality f hd hn) x

/-- Additive isomorphism $\pi_k^{\mathrm{st}}(E[1]) \simeq_+ \pi_{k-1}^{\mathrm{st}}(E)$. -/
def shiftOneStableHomotopyGroupAddEquiv (E : TopSequentialSpectrum.{u}) (k : ℤ) :
    ((shiftFunctor 1).obj E).stableHomotopyGroup k ≃+ E.stableHomotopyGroup (k - 1) :=
  if hk : k ≤ 2 then
    StepDirectLimit.congrAddEquiv (fun r ↦ shiftOneStageEquiv E k r r
      (by rw [stemDegOffset_eq_zero_of_le_two hk, stemDegOffset_eq_zero_of_le_two (by omega)])
      (by have := stemSpaceStart_of_le_two hk
          have := stemSpaceStart_of_le_two (k := k - 1) (by omega); omega))
      (fun r ↦ shiftOneStageEquiv_bonding E k r r _ _)
  else
    (StepDirectLimit.congrAddEquiv (fun r ↦ shiftOneStageEquiv E k r (r + 1)
      (by have := stemDegOffset_of_two_le (k := k) (by omega)
          have := stemDegOffset_of_two_le (k := k - 1) (by omega); omega)
      (by rw [stemSpaceStart_eq_zero_of_two_le (by omega),
            stemSpaceStart_eq_zero_of_two_le (by omega)]; omega))
      (fun r ↦ shiftOneStageEquiv_bonding E k r (r + 1) _ _)).trans
      (StepDirectLimit.shiftOneAddEquiv (E.stemStageGroup (k - 1)) (E.stemBondingHom (k - 1)))

/-- Naturality of `shiftOneStableHomotopyGroupAddEquiv` with respect to `f : E ⟶ F`. -/
@[simp, grind =] theorem shiftOneStableHomotopyGroupAddEquiv_naturality
    {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (k : ℤ) :
    (stableHomotopyGroupMap f (k - 1)).comp (shiftOneStableHomotopyGroupAddEquiv E k : _ →+ _) =
      (shiftOneStableHomotopyGroupAddEquiv F k : _ →+ _).comp
        (stableHomotopyGroupMap ((shiftFunctor 1).map f) k) := by
  dsimp only [shiftOneStableHomotopyGroupAddEquiv]; split_ifs with hk
  · exact congrAddEquiv_map_comm fun r x ↦ shiftOneStageEquiv_naturality f k r r _ _ x
  · exact congrAddEquiv_shiftOne_map_comm fun r x ↦ shiftOneStageEquiv_naturality f k r _ _ _ x

/-- Natural isomorphism $\pi_k^{\mathrm{st}}((-)[1]) \cong \pi_{k-1}^{\mathrm{st}}$. -/
def shiftOneStableHomotopyGroupNatIso (k : ℤ) :
    shiftFunctor.{u} 1 ⋙ stableHomotopyGroupFunctor k ≅ stableHomotopyGroupFunctor (k - 1) :=
  NatIso.ofComponents (fun E ↦ AddEquiv.toAddCommGrpIso (shiftOneStableHomotopyGroupAddEquiv E k))
    fun f ↦ AddCommGrpCat.hom_ext (shiftOneStableHomotopyGroupAddEquiv_naturality f k).symm

/-- Forward component of `shiftOneStableHomotopyGroupNatIso k` at `E`. -/
@[simp, grind =] theorem shiftOneStableHomotopyGroupNatIso_hom_app (k : ℤ)
    (E : TopSequentialSpectrum.{u}) : (shiftOneStableHomotopyGroupNatIso k).hom.app E =
      AddCommGrpCat.ofHom (shiftOneStableHomotopyGroupAddEquiv E k : _ →+ _) := by
  dsimp only [shiftOneStableHomotopyGroupNatIso]; rfl

/-- Inverse component of `shiftOneStableHomotopyGroupNatIso k` at `E`. -/
@[simp, grind =] theorem shiftOneStableHomotopyGroupNatIso_inv_app (k : ℤ)
    (E : TopSequentialSpectrum.{u}) : (shiftOneStableHomotopyGroupNatIso k).inv.app E =
      AddCommGrpCat.ofHom ((shiftOneStableHomotopyGroupAddEquiv E k).symm : _ →+ _) := by
  dsimp only [shiftOneStableHomotopyGroupNatIso]; rfl

private theorem loopSpectrum_bondingHom_intertwine (E : TopSequentialSpectrum.{u}) (d n : ℕ) :
    (E.bondingHom (d + 1) n).comp (basedLoopShiftAddEquiv (E.level n) d).toAddMonoidHom =
      (basedLoopShiftAddEquiv (E.level (n + 1)) (d + 1)).toAddMonoidHom.comp
        ((loopFunctor.obj E).bondingHom d n) := by
  rw [bondingHom_def, bondingHom_def, AddMonoidHom.comp_assoc]
  exact congrArg (basedLoopShiftAddEquiv (E.level (n + 1)) (d + 1)).toAddMonoidHom.comp
    (basedLoopShiftAddEquiv_naturality d (E.adjointStructureMap n))

private def loopStageEquiv (E : TopSequentialSpectrum.{u}) (k : ℤ) (r s : ℕ)
    (hd : stemDegOffset k + r + 1 = stemDegOffset (k + 1) + s)
    (hn : stemSpaceStart k + r = stemSpaceStart (k + 1) + s) :
    (loopFunctor.obj E).stemStageGroup k r ≃+ E.stemStageGroup (k + 1) s :=
  (basedLoopShiftAddEquiv (E.level (stemSpaceStart k + r)) (stemDegOffset k + r)).trans
    (levelStageCongrAddEquiv E hd hn)

private theorem loopStageEquiv_bonding (E : TopSequentialSpectrum.{u}) (k : ℤ) (r s : ℕ)
    (hd : stemDegOffset k + r + 1 = stemDegOffset (k + 1) + s)
    (hn : stemSpaceStart k + r = stemSpaceStart (k + 1) + s) :
    (E.stemBondingHom (k + 1) s).comp (loopStageEquiv E k r s hd hn).toAddMonoidHom =
      (loopStageEquiv E k (r + 1) (s + 1) (by omega) (by omega)).toAddMonoidHom.comp
        ((loopFunctor.obj E).stemBondingHom k r) :=
  AddMonoidHom.ext fun x ↦
    (DFunLike.congr_fun (levelStageCongrAddEquiv_bondingHom E hd hn) _).trans
      (congrArg (levelStageCongrAddEquiv E _ _)
        (DFunLike.congr_fun (loopSpectrum_bondingHom_intertwine E _ _) x))

private theorem loopStageEquiv_naturality {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (k : ℤ)
    (r s : ℕ) (hd hn) (x : (loopFunctor.obj E).stemStageGroup k r) :
    stemStageMap f (k + 1) s (loopStageEquiv E k r s hd hn x) =
      loopStageEquiv F k r s hd hn (stemStageMap (loopFunctor.map f) k r x) :=
  (DFunLike.congr_fun (levelStageCongrAddEquiv_naturality f hd hn) _).trans
    (congrArg (levelStageCongrAddEquiv F hd hn)
      (DFunLike.congr_fun (basedLoopShiftAddEquiv_naturality _ (f.app _)) x))

/-- Additive isomorphism $\pi_k^{\mathrm{st}}(\Omega E) \simeq_+ \pi_{k+1}^{\mathrm{st}}(E)$. -/
def loopStableHomotopyGroupAddEquiv (E : TopSequentialSpectrum.{u}) (k : ℤ) :
    (loopFunctor.obj E).stableHomotopyGroup k ≃+ E.stableHomotopyGroup (k + 1) :=
  if hk : 2 ≤ k then
    StepDirectLimit.congrAddEquiv (fun r ↦ loopStageEquiv E k r r
      (by have := stemDegOffset_of_two_le hk
          have := stemDegOffset_of_two_le (k := k + 1) (by omega); omega)
      (by rw [stemSpaceStart_eq_zero_of_two_le hk, stemSpaceStart_eq_zero_of_two_le (by omega)]))
      (fun r ↦ loopStageEquiv_bonding E k r r _ _)
  else
    (StepDirectLimit.congrAddEquiv (fun r ↦ loopStageEquiv E k r (r + 1)
      (by rw [stemDegOffset_eq_zero_of_le_two (by omega),
            stemDegOffset_eq_zero_of_le_two (by omega)]; omega)
      (by have := stemSpaceStart_of_le_two (k := k) (by omega)
          have := stemSpaceStart_of_le_two (k := k + 1) (by omega); omega))
      (fun r ↦ loopStageEquiv_bonding E k r (r + 1) _ _)).trans
      (StepDirectLimit.shiftOneAddEquiv (E.stemStageGroup (k + 1)) (E.stemBondingHom (k + 1)))

/-- Naturality of `loopStableHomotopyGroupAddEquiv` with respect to `f : E ⟶ F`. -/
@[simp, grind =] theorem loopStableHomotopyGroupAddEquiv_naturality
    {E F : TopSequentialSpectrum.{u}} (f : E ⟶ F) (k : ℤ) :
    (stableHomotopyGroupMap f (k + 1)).comp (loopStableHomotopyGroupAddEquiv E k : _ →+ _) =
      (loopStableHomotopyGroupAddEquiv F k : _ →+ _).comp
        (stableHomotopyGroupMap (loopFunctor.map f) k) := by
  dsimp only [loopStableHomotopyGroupAddEquiv]; split_ifs with hk
  · exact congrAddEquiv_map_comm fun r x ↦ loopStageEquiv_naturality f k r r _ _ x
  · exact congrAddEquiv_shiftOne_map_comm fun r x ↦ loopStageEquiv_naturality f k r _ _ _ x

/-- Natural isomorphism $\pi_k^{\mathrm{st}}(\Omega(-)) \cong \pi_{k+1}^{\mathrm{st}}$. -/
def loopStableHomotopyGroupNatIso (k : ℤ) :
    loopFunctor.{u} ⋙ stableHomotopyGroupFunctor k ≅ stableHomotopyGroupFunctor (k + 1) :=
  NatIso.ofComponents (fun E ↦ AddEquiv.toAddCommGrpIso (loopStableHomotopyGroupAddEquiv E k))
    fun f ↦ AddCommGrpCat.hom_ext (loopStableHomotopyGroupAddEquiv_naturality f k).symm

/-- Forward component of `loopStableHomotopyGroupNatIso k` at `E`. -/
@[simp, grind =] theorem loopStableHomotopyGroupNatIso_hom_app (k : ℤ)
    (E : TopSequentialSpectrum.{u}) : (loopStableHomotopyGroupNatIso k).hom.app E =
      AddCommGrpCat.ofHom (loopStableHomotopyGroupAddEquiv E k : _ →+ _) := by
  dsimp only [loopStableHomotopyGroupNatIso]; rfl

/-- Inverse component of `loopStableHomotopyGroupNatIso k` at `E`. -/
@[simp, grind =] theorem loopStableHomotopyGroupNatIso_inv_app (k : ℤ)
    (E : TopSequentialSpectrum.{u}) : (loopStableHomotopyGroupNatIso k).inv.app E =
      AddCommGrpCat.ofHom ((loopStableHomotopyGroupAddEquiv E k).symm : _ →+ _) := by
  dsimp only [loopStableHomotopyGroupNatIso]; rfl

private def stabilizationStageEquiv (E : TopSequentialSpectrum.{u}) (k : ℤ) (r : ℕ) :
    (loopFunctor.obj ((shiftFunctor 1).obj E)).stemStageGroup k r ≃+ E.stemStageGroup k (r + 1) :=
  basedLoopShiftAddEquiv (E.level (stemSpaceStart k + (r + 1))) (stemDegOffset k + r)

private theorem stabilizationStageEquiv_bonding (E : TopSequentialSpectrum.{u}) (k : ℤ) (r : ℕ) :
    (E.stemBondingHom k (r + 1)).comp (stabilizationStageEquiv E k r).toAddMonoidHom =
      (stabilizationStageEquiv E k (r + 1)).toAddMonoidHom.comp
        ((loopFunctor.obj ((shiftFunctor 1).obj E)).stemBondingHom k r) :=
  loopSpectrum_bondingHom_intertwine ((shiftFunctor 1).obj E) _ _

/-- The canonical stabilization morphism $\tilde{\sigma}^E \colon E \to \Omega(E[1])$ is
unconditionally a stable $\pi_*$-equivalence for every sequential spectrum `E`. -/
theorem mem_stablePiEquivalences_stabilizationHom (E : TopSequentialSpectrum.{u}) :
    stablePiEquivalences E.stabilizationHom := fun k ↦ by
  let eLim := StepDirectLimit.congrAddEquiv (stabilizationStageEquiv E k)
    (stabilizationStageEquiv_bonding E k)
  let sMap := StepDirectLimit.map (A := E.stemStageGroup k) (g := E.stemBondingHom k)
    (B := fun r ↦ E.stemStageGroup k (r + 1)) (h := fun r ↦ E.stemBondingHom k (r + 1))
    (fun r ↦ E.stemBondingHom k r) (fun _ ↦ rfl)
  have hcomp : eLim.toAddMonoidHom.comp (stableHomotopyGroupMap E.stabilizationHom k) = sMap :=
    StepDirectLimit.hom_ext fun r ↦ AddMonoidHom.ext fun x ↦ by
      change eLim (StepDirectLimit.of _ _ r (stemStageMap E.stabilizationHom k r x)) =
        StepDirectLimit.of _ _ r (E.stemBondingHom k r x)
      rw [StepDirectLimit.congrAddEquiv_of]; refine congrArg (StepDirectLimit.of _ _ r) ?_
      change basedLoopShiftAddEquiv _ _ (basedPiAddHom _ (E.stabilizationHom.app _) x) =
        E.bondingHom _ _ x
      rw [stabilizationHom_app, bondingHom_apply]; rfl
  exact (Function.Bijective.of_comp_iff' eLim.bijective _).1
    ((funext (DFunLike.congr_fun hcomp) :
      ⇑eLim ∘ ⇑(stableHomotopyGroupMap E.stabilizationHom k) = ⇑sMap) ▸
      StepDirectLimit.bijective_stepMap)

/-! ### 3. Freudenthal Stabilization, $\Omega$-Spectra, and Eilenberg--Mac Lane Spectra -/

section Freudenthal
variable (E : TopSequentialSpectrum.{u}) (N : ℕ) [E.IsFreudenthalStabilized N]
/-- Freudenthal stabilization: if $(d_0(k) + r + 2) + N < 2 (n_0(k) + r)$, then
$\iota_r \colon A_{k, r}(E) \to \pi_k^{\mathrm{st}}(E)$ is bijective. -/
theorem bijective_stableHomotopyGroupOf_of_isFreudenthalStabilized (k : ℤ) {r : ℕ}
    (hr : (stemDegOffset k + r + 2) + N < 2 * (stemSpaceStart k + r)) :
    Function.Bijective (E.stableHomotopyGroupOf k r) :=
  StepDirectLimit.bijective_of_of_eventually_bijective (A := E.stemStageGroup k)
    (g := E.stemBondingHom k) (fun s hs ↦ IsFreudenthalStabilized.bijective_bondingHom
      (E := E) (N := N) (d := stemDegOffset k + s) (n := stemSpaceStart k + s) (by omega))
    (le_refl r)

/-- Bundled Freudenthal-range isomorphism $A_{k, r}(E) \simeq_+ \pi_k^{\mathrm{st}}(E)$. -/
@[expose] def freudenthalStageAddEquiv (k : ℤ) {r : ℕ}
    (hr : (stemDegOffset k + r + 2) + N < 2 * (stemSpaceStart k + r)) :
    E.stemStageGroup k r ≃+ E.stableHomotopyGroup k :=
  AddEquiv.ofBijective (E.stableHomotopyGroupOf k r)
    (E.bijective_stableHomotopyGroupOf_of_isFreudenthalStabilized N k hr)

/-- Definitional expansion of `E.freudenthalStageAddEquiv N k hr`. -/
theorem freudenthalStageAddEquiv_def (k : ℤ) {r : ℕ}
    (hr : (stemDegOffset k + r + 2) + N < 2 * (stemSpaceStart k + r)) :
    E.freudenthalStageAddEquiv N k hr = AddEquiv.ofBijective (E.stableHomotopyGroupOf k r)
      (E.bijective_stableHomotopyGroupOf_of_isFreudenthalStabilized N k hr) := rfl

/-- Pointwise evaluation of `E.freudenthalStageAddEquiv N k hr` agrees with `stableHomotopyGroupOf`.
-/
@[simp, grind =] theorem freudenthalStageAddEquiv_apply (k : ℤ) {r : ℕ}
    (hr : (stemDegOffset k + r + 2) + N < 2 * (stemSpaceStart k + r)) (x : E.stemStageGroup k r) :
    E.freudenthalStageAddEquiv N k hr x = E.stableHomotopyGroupOf k r x := rfl
end Freudenthal

section OmegaEval
variable (E : TopSequentialSpectrum.{u}) [IsOmegaSpectrum E]

namespace IsOmegaSpectrum

/-- Every $\Omega$-spectrum is Freudenthal $0$-stabilized. -/
instance isFreudenthalStabilized_zero : E.IsFreudenthalStabilized 0 where
  bijective_bondingHom d n _ := E.bijective_bondingHom_of_isWeakHomotopyEquivalence d n
    (IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap (E := E) n)

/-- For an $\Omega$-spectrum `E`, `E.stableHomotopyGroupOf k 0` is bijective. -/
theorem bijective_stableHomotopyGroupOf_zero (k : ℤ) :
    Function.Bijective (E.stableHomotopyGroupOf k 0) :=
  StepDirectLimit.bijective_of_of_eventually_bijective (A := E.stemStageGroup k)
    (g := E.stemBondingHom k) (fun s _ ↦ E.bijective_bondingHom_of_isWeakHomotopyEquivalence
      (stemDegOffset k + s) (stemSpaceStart k + s)
      (IsOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap (E := E) _)) (le_refl 0)

end IsOmegaSpectrum

/-- Stage-$0$ evaluation isomorphism $A_{k, 0}(E) \simeq_+ \pi_k^{\mathrm{st}}(E)$. -/
@[expose] def omegaStageZeroAddEquiv (k : ℤ) : E.stemStageGroup k 0 ≃+ E.stableHomotopyGroup k :=
  AddEquiv.ofBijective (E.stableHomotopyGroupOf k 0)
    (IsOmegaSpectrum.bijective_stableHomotopyGroupOf_zero E k)

/-- Definitional expansion of `E.omegaStageZeroAddEquiv k`. -/
theorem omegaStageZeroAddEquiv_def (k : ℤ) : E.omegaStageZeroAddEquiv k = AddEquiv.ofBijective
    (E.stableHomotopyGroupOf k 0) (IsOmegaSpectrum.bijective_stableHomotopyGroupOf_zero E k) := rfl

/-- Pointwise evaluation of `E.omegaStageZeroAddEquiv k` agrees with `stableHomotopyGroupOf`. -/
@[simp, grind =] theorem omegaStageZeroAddEquiv_apply (k : ℤ) (x : E.stemStageGroup k 0) :
    E.omegaStageZeroAddEquiv k x = E.stableHomotopyGroupOf k 0 x := rfl

/-- Positive-stem evaluation $\pi_{m+2}^{\mathrm{st}}(E) \simeq_+ \pi_{m+2}(X_0, x_0)$. -/
def omegaStableHomotopyGroupNatAddTwoAddEquiv (m : ℕ) : E.stableHomotopyGroup ((m : ℤ) + 2) ≃+
    Additive (π_ (m + 2) (E.level 0).carrier (E.level 0).basepoint) :=
  (E.omegaStageZeroAddEquiv ((m : ℤ) + 2)).symm.trans
    (levelStageCongrAddEquiv E (by simp) (by simp))

/-- Action of `E.omegaStableHomotopyGroupNatAddTwoAddEquiv m` on a stage-$0$ colimit generator. -/
@[simp, grind =] theorem omegaStableHomotopyGroupNatAddTwoAddEquiv_of (m : ℕ)
    (x : E.stemStageGroup ((m : ℤ) + 2) 0) : E.omegaStableHomotopyGroupNatAddTwoAddEquiv m
      (E.stableHomotopyGroupOf ((m : ℤ) + 2) 0 x) = cast (by
        dsimp only [stemStageGroup]
        rw [stemDegOffset_natCast_add_two, stemSpaceStart_natCast_add_two])
      x := by
  rw [omegaStableHomotopyGroupNatAddTwoAddEquiv, AddEquiv.trans_apply,
    ← omegaStageZeroAddEquiv_apply, AddEquiv.symm_apply_apply, levelStageCongrAddEquiv,
    stageCastAddEquiv_eq_cast]

/-- Inverse action of `E.omegaStableHomotopyGroupNatAddTwoAddEquiv m`. -/
@[simp, grind =] theorem omegaStableHomotopyGroupNatAddTwoAddEquiv_symm_apply (m : ℕ)
    (x : Additive (π_ (m + 2) (E.level 0).carrier (E.level 0).basepoint)) :
    (E.omegaStableHomotopyGroupNatAddTwoAddEquiv m).symm x = E.stableHomotopyGroupOf ((m : ℤ) + 2) 0
      (cast (by
        dsimp only [stemStageGroup]
        rw [stemDegOffset_natCast_add_two, stemSpaceStart_natCast_add_two])
        x) :=
  (E.omegaStableHomotopyGroupNatAddTwoAddEquiv m).injective <| by
    rw [AddEquiv.apply_symm_apply, omegaStableHomotopyGroupNatAddTwoAddEquiv_of, cast_cast, cast_eq]

/-- Positive-stem evaluation $\pi_k^{\mathrm{st}}(E) \simeq_+ \pi_k(X_0, x_0)$ ($k \ge 2$). -/
def omegaStableHomotopyGroupAddEquivOfTwoLe {k : ℤ} (hk : 2 ≤ k) :
    have : Nontrivial (Fin k.natAbs) := Fin.nontrivial_iff_two_le.2 (by omega)
    E.stableHomotopyGroup k ≃+ Additive (π_ k.natAbs (E.level 0).carrier (E.level 0).basepoint) :=
  have : Nontrivial (Fin k.natAbs) := Fin.nontrivial_iff_two_le.2 (by omega)
  (E.omegaStageZeroAddEquiv k).symm.trans (stageCastAddEquiv E
    (by have := stemDegOffset_of_two_le hk; omega) (by rw [stemSpaceStart_eq_zero_of_two_le hk]))

/-- Action of `E.omegaStableHomotopyGroupAddEquivOfTwoLe hk` on a stage-$0$ colimit generator. -/
@[simp, grind =] theorem omegaStableHomotopyGroupAddEquivOfTwoLe_of {k : ℤ} (hk : 2 ≤ k)
    (x : E.stemStageGroup k 0) :
    E.omegaStableHomotopyGroupAddEquivOfTwoLe hk (E.stableHomotopyGroupOf k 0 x) = cast (by
      dsimp only [stemStageGroup]
      rw [show stemDegOffset k + 0 + 2 = k.natAbs by have := coe_stemDegOffset k; omega,
        show stemSpaceStart k + 0 = 0 by have := coe_stemSpaceStart k; omega]) x := by
  have : Nontrivial (Fin k.natAbs) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [omegaStableHomotopyGroupAddEquivOfTwoLe, AddEquiv.trans_apply,
    ← omegaStageZeroAddEquiv_apply, AddEquiv.symm_apply_apply, stageCastAddEquiv_eq_cast]

/-- Inverse action of `E.omegaStableHomotopyGroupAddEquivOfTwoLe hk`. -/
@[simp] theorem omegaStableHomotopyGroupAddEquivOfTwoLe_symm_apply {k : ℤ} (hk : 2 ≤ k)
    (x : Additive (π_ k.natAbs (E.level 0).carrier (E.level 0).basepoint)) :
    have : Nontrivial (Fin k.natAbs) := Fin.nontrivial_iff_two_le.2 (by omega)
    (E.omegaStableHomotopyGroupAddEquivOfTwoLe hk).symm x = E.stableHomotopyGroupOf k 0 (cast (by
      dsimp only [stemStageGroup]
      rw [show stemDegOffset k + 0 + 2 = k.natAbs by have := coe_stemDegOffset k; omega,
        show stemSpaceStart k + 0 = 0 by have := coe_stemSpaceStart k; omega]) x) := by
  have : Nontrivial (Fin k.natAbs) := Fin.nontrivial_iff_two_le.2 (by omega)
  exact (E.omegaStableHomotopyGroupAddEquivOfTwoLe hk).injective <| by
    rw [AddEquiv.apply_symm_apply, omegaStableHomotopyGroupAddEquivOfTwoLe_of, cast_cast, cast_eq]

/-- Negative-stem evaluation $\pi_{-m}^{\mathrm{st}}(E) \simeq_+ \pi_2(X_{m+2}, x_{m+2})$. -/
def omegaStableHomotopyGroupNegNatAddEquiv (m : ℕ) : E.stableHomotopyGroup (-(m : ℤ)) ≃+
    Additive (π_ 2 (E.level (m + 2)).carrier (E.level (m + 2)).basepoint) :=
  (E.omegaStageZeroAddEquiv (-(m : ℤ))).symm.trans (levelStageCongrAddEquiv E (by simp) (by simp))

/-- Action of `E.omegaStableHomotopyGroupNegNatAddEquiv m` on a stage-$0$ colimit generator. -/
@[simp, grind =] theorem omegaStableHomotopyGroupNegNatAddEquiv_of (m : ℕ)
    (x : E.stemStageGroup (-(m : ℤ)) 0) : E.omegaStableHomotopyGroupNegNatAddEquiv m
      (E.stableHomotopyGroupOf (-(m : ℤ)) 0 x) = cast (by
        dsimp only [stemStageGroup]
        rw [stemDegOffset_neg_natCast, stemSpaceStart_neg_natCast]) x := by
  rw [omegaStableHomotopyGroupNegNatAddEquiv, AddEquiv.trans_apply, ← omegaStageZeroAddEquiv_apply,
    AddEquiv.symm_apply_apply, levelStageCongrAddEquiv, stageCastAddEquiv_eq_cast]

/-- Inverse action of `E.omegaStableHomotopyGroupNegNatAddEquiv m`. -/
@[simp, grind =] theorem omegaStableHomotopyGroupNegNatAddEquiv_symm_apply (m : ℕ)
    (x : Additive (π_ 2 (E.level (m + 2)).carrier (E.level (m + 2)).basepoint)) :
    (E.omegaStableHomotopyGroupNegNatAddEquiv m).symm x = E.stableHomotopyGroupOf (-(m : ℤ)) 0
      (cast (by
        dsimp only [stemStageGroup]
        rw [stemDegOffset_neg_natCast, stemSpaceStart_neg_natCast]) x) :=
  (E.omegaStableHomotopyGroupNegNatAddEquiv m).injective <| by
    rw [AddEquiv.apply_symm_apply, omegaStableHomotopyGroupNegNatAddEquiv_of, cast_cast, cast_eq]
end OmegaEval

private def addMultAddEquiv (A : Type v) [AddCommGroup A] : Additive (Multiplicative A) ≃+ A where
  toFun x := Multiplicative.toAdd (Additive.toMul x)
  invFun a := Additive.ofMul (Multiplicative.ofAdd a)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

section PositiveOmegaEval
variable (E : TopSequentialSpectrum.{u}) [IsPositiveOmegaSpectrum E]

namespace IsPositiveOmegaSpectrum

/-- Every positive $\Omega$-spectrum is Freudenthal $2$-stabilized. -/
instance isFreudenthalStabilized_two : E.IsFreudenthalStabilized 2 where
  bijective_bondingHom d n hdn := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact E.bijective_bondingHom_of_isWeakHomotopyEquivalence d (m + 1)
      (IsPositiveOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap_succ (E := E) m)

end IsPositiveOmegaSpectrum

private lemma bijective_posOmega_bonding (k : ℤ) {s : ℕ} (hs : 1 ≤ stemSpaceStart k + s) :
    Function.Bijective (E.stemBondingHom k s) :=
  have haux (n) (hn : 1 ≤ n) : Function.Bijective (E.bondingHom (stemDegOffset k + s) n) := by
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
    exact E.bijective_bondingHom_of_isWeakHomotopyEquivalence _ _
      (IsPositiveOmegaSpectrum.isWeakHomotopyEquivalence_adjointStructureMap_succ (E := E) t)
  haux _ hs

namespace IsPositiveOmegaSpectrum

/-- For a positive $\Omega$-spectrum `E`, `E.stableHomotopyGroupOf k 1` is bijective. -/
theorem bijective_stableHomotopyGroupOf_one (k : ℤ) :
    Function.Bijective (E.stableHomotopyGroupOf k 1) :=
  StepDirectLimit.bijective_of_of_eventually_bijective (A := E.stemStageGroup k)
    (g := E.stemBondingHom k) (fun _ hs ↦ bijective_posOmega_bonding E k (by omega)) (le_refl 1)

end IsPositiveOmegaSpectrum

/-- Stage-$1$ evaluation isomorphism $A_{k, 1}(E) \simeq_+ \pi_k^{\mathrm{st}}(E)$. -/
@[expose] def positiveOmegaStageOneAddEquiv (k : ℤ) :
    E.stemStageGroup k 1 ≃+ E.stableHomotopyGroup k :=
  AddEquiv.ofBijective (E.stableHomotopyGroupOf k 1)
    (IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_one E k)

/-- Definitional expansion of `E.positiveOmegaStageOneAddEquiv k`. -/
theorem positiveOmegaStageOneAddEquiv_def (k : ℤ) : E.positiveOmegaStageOneAddEquiv k =
    AddEquiv.ofBijective (E.stableHomotopyGroupOf k 1)
      (IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_one E k) := rfl

/-- Pointwise evaluation of `E.positiveOmegaStageOneAddEquiv k` agrees with `stableHomotopyGroupOf`.
-/
@[simp, grind =] theorem positiveOmegaStageOneAddEquiv_apply (k : ℤ) (x : E.stemStageGroup k 1) :
    E.positiveOmegaStageOneAddEquiv k x = E.stableHomotopyGroupOf k 1 x := rfl

namespace IsPositiveOmegaSpectrum

/-- Stage-$0$ insertion is bijective for positive $\Omega$-spectra when $k \le 1$. -/
theorem bijective_stableHomotopyGroupOf_zero_of_le_one {k : ℤ}
    (hk : k ≤ 1) : Function.Bijective (E.stableHomotopyGroupOf k 0) :=
  have : 1 ≤ stemSpaceStart k := by have := stemSpaceStart_of_le_two (k := k) (by omega); omega
  StepDirectLimit.bijective_of_of_eventually_bijective (A := E.stemStageGroup k)
    (g := E.stemBondingHom k) (fun _ _ ↦ bijective_posOmega_bonding E k (by omega)) (le_refl 0)

end IsPositiveOmegaSpectrum

/-- Stage-$0$ evaluation isomorphism $A_{k, 0}(E) \simeq_+ \pi_k^{\mathrm{st}}(E)$ ($k \le 1$). -/
@[expose] def positiveOmegaStageZeroAddEquiv {k : ℤ} (hk : k ≤ 1) :
    E.stemStageGroup k 0 ≃+ E.stableHomotopyGroup k :=
  AddEquiv.ofBijective (E.stableHomotopyGroupOf k 0)
    (IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_zero_of_le_one E hk)

/-- Definitional expansion of `E.positiveOmegaStageZeroAddEquiv hk`. -/
theorem positiveOmegaStageZeroAddEquiv_def {k : ℤ} (hk : k ≤ 1) :
    E.positiveOmegaStageZeroAddEquiv hk = AddEquiv.ofBijective (E.stableHomotopyGroupOf k 0)
      (IsPositiveOmegaSpectrum.bijective_stableHomotopyGroupOf_zero_of_le_one E hk) := rfl

/-- Pointwise evaluation of `E.positiveOmegaStageZeroAddEquiv hk` agrees with
`stableHomotopyGroupOf`. -/
@[simp, grind =] theorem positiveOmegaStageZeroAddEquiv_apply {k : ℤ} (hk : k ≤ 1)
    (x : E.stemStageGroup k 0) :
    E.positiveOmegaStageZeroAddEquiv hk x = E.stableHomotopyGroupOf k 0 x := rfl

/-- Degree-$0$ concentration: a positive $\Omega$-spectrum with $K(G, n)$ levels ($n \ge 1$) has
$\pi_0^{\mathrm{st}}(E) \cong G$. -/
theorem nonempty_stableHomotopyGroup_zero_addEquiv_of_isEilenbergMacLaneSpace
    (G : Type v) [CommGroup G] (hEM : ∀ (n : ℕ) [NeZero n], IsEilenbergMacLaneSpace G n
      (E.level n).carrier (E.level n).basepoint) :
    Nonempty (E.stableHomotopyGroup 0 ≃+ Additive G) := by
  obtain ⟨e⟩ := (hEM 2).nonempty_homotopyGroupMulEquiv
  exact ⟨(E.positiveOmegaStageZeroAddEquiv (k := 0) (by omega)).symm.trans
    ((levelStageCongrAddEquiv E (by simp) (by simp)).trans e.toAdditive)⟩

/-- Stem vanishing: a positive $\Omega$-spectrum with $K(G, n)$ levels ($n \ge 1$) has
$\pi_k^{\mathrm{st}}(E) = 0$ for all $k \ne 0$. -/
theorem subsingleton_stableHomotopyGroup_of_isEilenbergMacLaneSpace
    (G : Type v) [CommGroup G] (hEM : ∀ (n : ℕ) [NeZero n], IsEilenbergMacLaneSpace G n
      (E.level n).carrier (E.level n).basepoint)
    {k : ℤ} (hk : k ≠ 0) : Subsingleton (E.stableHomotopyGroup k) := by
  have hne : stemDegOffset k + 1 + 2 ≠ stemSpaceStart k + 1 := fun heq ↦ by
    have := stemDegOffset_add_stage_add_two_eq k 1; omega
  exact (E.positiveOmegaStageOneAddEquiv k).toEquiv.subsingleton_congr.1
    (Additive.ofMul.symm.subsingleton_congr.1
      ((hEM (stemSpaceStart k + 1)).subsingleton_homotopyGroup hne))

/-- Additive-group degree-$0$ concentration for `A` via `Multiplicative A`. -/
theorem nonempty_stableHomotopyGroup_zero_addEquiv_of_addCommGroup
    (A : Type v) [AddCommGroup A] (hEM : ∀ (n : ℕ) [NeZero n],
      IsEilenbergMacLaneSpace (Multiplicative A) n (E.level n).carrier (E.level n).basepoint) :
    Nonempty (E.stableHomotopyGroup 0 ≃+ A) :=
  (E.nonempty_stableHomotopyGroup_zero_addEquiv_of_isEilenbergMacLaneSpace
    (Multiplicative A) hEM).map fun e ↦ e.trans (addMultAddEquiv A)
end PositiveOmegaEval

/-! ### 4. Concrete Nontrivial Eilenberg--Mac Lane and Separation Witnesses -/

section Witnesses
private abbrev sphereSpace (m : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1

private abbrev sphereBase (m : ℕ) : sphereSpace m := sphereNorthPole (m + 2)

private lemma subsingleton_pi_sphereSpace (m k : ℕ) (hk : k < m + 2) :
    Subsingleton (HomotopyGroup (Fin k) (sphereSpace m) (sphereBase m)) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := m + 2) (finrank_euclideanSpace_fin (n := m + 3))
    (by simpa using hk) (sphereBase m)

private lemma pathConnected_sphereSpace (m : ℕ) : PathConnectedSpace (sphereSpace m) :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (sphereBase m)).2
    (subsingleton_pi_sphereSpace m 0 (by omega))

private lemma exists_sphereGenLoop_addEquiv (m : ℕ) :
    ∃ e : Additive (HomotopyGroup (Fin (m + 2)) (sphereSpace m) (sphereBase m)) ≃+ ℤ,
      e.symm 1 = Additive.ofMul
        (⟦sphereGenLoop (m + 2)⟧ : HomotopyGroup (Fin (m + 2)) (sphereSpace m) (sphereBase m)) := by
  let g : HomotopyGroup (Fin (m + 2)) (sphereSpace m) (sphereBase m) := ⟦sphereGenLoop (m + 2)⟧
  let hEq := HomotopyGroup.hurewiczAddEquiv (subsingleton_pi_sphereSpace m)
  let eZ := (asIso (_root_.GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
    (sphereGenLoop (m + 2)))).toLinearEquiv
  have hgen : hEq (Additive.ofMul g) = eZ 1 := by
    rw [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul]
    change (_root_.HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (m + 1) g).hom 1 = _
    rw [HomotopyGroup.hurewicz_mk, Iso.toLinearEquiv_apply, asIso_hom]
  exact ⟨hEq.trans eZ.symm.toAddEquiv, hEq.injective <| by
    rw [AddEquiv.symm_trans_apply, AddEquiv.apply_symm_apply]; exact hgen.symm⟩

private def intEMHigherLevel (m : ℕ) : BasedTopologicalSpace.{0} :=
  ⟨killHomotopyGroups (m + 3) (TopCat.of (sphereSpace m)) (sphereBase m),
   killHomotopyGroupsIncl (m + 3) (TopCat.of (sphereSpace m)) (sphereBase m) (sphereBase m)⟩

private lemma isEM_intEMHigherLevel (m : ℕ) : IsEilenbergMacLaneSpace (Multiplicative ℤ) (m + 2)
    (intEMHigherLevel m).carrier (intEMHigherLevel m).basepoint := by
  have := pathConnected_sphereSpace m; obtain ⟨eS, _⟩ := exists_sphereGenLoop_addEquiv m
  exact (isEilenbergMacLaneSpace_killHomotopyGroups (m + 2) (TopCat.of (sphereSpace m))
    (sphereBase m) fun k _ hk ↦ subsingleton_pi_sphereSpace m k hk).of_mulEquiv eS.toMultiplicative

private lemma exists_intEMStep (m : ℕ) :
    ∃ f : intEMHigherLevel m ⟶ BasedTopologicalSpace.loopFunctor.obj (intEMHigherLevel (m + 1)),
      f.toContinuousMap.IsWeakHomotopyEquivalence := by
  have := pathConnected_sphereSpace m
  let target := BasedTopologicalSpace.loopFunctor.obj (intEMHigherLevel (m + 1))
  have hT : IsEilenbergMacLaneSpace (Multiplicative ℤ) (m + 2) target.carrier target.basepoint :=
    (isEM_intEMHigherLevel (m + 1)).loopSpace
  obtain ⟨eT⟩ := hT.nonempty_homotopyGroupMulEquiv
  obtain ⟨eS, heS⟩ := exists_sphereGenLoop_addEquiv m
  let gClass : π_ (m + 2) target.carrier target.basepoint := eT.symm (Multiplicative.ofAdd (1 : ℤ))
  let gLoop : Ω^ (Fin (m + 2)) target.carrier target.basepoint := Quotient.out gClass
  let gMap : TopCat.of (sphereSpace m) ⟶ TopCat.of target.carrier :=
    TopCat.ofHom (_root_.GenLoop.toSphere gLoop)
  have hgBase : gMap (sphereBase m) = target.basepoint :=
    _root_.GenLoop.toSphere_sphereNorthPole gLoop
  have hgGen : HomotopyGroup.map (N := Fin (m + 2)) gMap.hom hgBase ⟦sphereGenLoop (m + 2)⟧ =
      gClass := (HomotopyGroup.map_mk _ _ _).trans <|
    (congrArg Quotient.mk'' (_root_.GenLoop.map_toSphere_sphereGenLoop gLoop)).trans
      (Quotient.out_eq gClass)
  have hgBij : Function.Bijective
      (HomotopyGroup.map (N := Fin (m + 2)) (x := sphereBase m) gMap.hom rfl) := by
    let φ := (HomotopyGroup.mapHom (N := Fin (m + 2)) gMap.hom hgBase).toAdditive
    let ω : ℤ →+ ℤ := (addMultAddEquiv ℤ).toAddMonoidHom.comp
      (eT.toAdditive.toAddMonoidHom.comp (φ.comp eS.symm.toAddMonoidHom))
    have hω1 : ω 1 = 1 := by
      change addMultAddEquiv ℤ (eT.toAdditive (φ (eS.symm 1))) = 1; rw [heS]
      change Multiplicative.toAdd (eT (HomotopyGroup.map (N := Fin (m + 2)) gMap.hom hgBase
        ⟦sphereGenLoop (m + 2)⟧)) = 1; rw [hgGen, MulEquiv.apply_symm_apply, toAdd_ofAdd]
    have hω (k : ℤ) : ω k = k := by simpa [hω1] using ω.map_zsmul k (1 : ℤ)
    have hφBij : Function.Bijective φ := (Function.Bijective.of_comp_iff _ eS.symm.bijective).1
      ((Function.Bijective.of_comp_iff' (eT.toAdditive.trans (addMultAddEquiv ℤ)).bijective _).1
        ⟨fun a b h ↦ (hω a).symm.trans (h.trans (hω b)), fun k ↦ ⟨k, hω k⟩⟩)
    exact (bijective_homotopyGroupMap_iff_of_eq gMap.hom hgBase).1
      ((rfl : HomotopyGroup.map (N := Fin (m + 2)) gMap.hom hgBase =
        Additive.toMul ∘ ⇑φ ∘ Additive.ofMul) ▸
        Additive.toMul.bijective.comp (hφBij.comp Additive.ofMul.bijective))
  obtain ⟨F, hF, hFwe⟩ := gMap.exists_killHomotopyGroupsIncl_comp_eq_and_isWeakHomotopyEquivalence
    (fun k _ hk ↦ subsingleton_pi_sphereSpace m k hk) (by rw [hgBase]; exact hT) hgBij
  exact ⟨⟨F.hom, (ConcreteCategory.congr_hom hF (sphereBase m)).trans hgBase⟩, hFwe⟩

private def intEMLevel : ℕ → BasedTopologicalSpace.{0}
  | 0 => BasedTopologicalSpace.loopFunctor.obj
      (BasedTopologicalSpace.loopFunctor.obj (intEMHigherLevel 0))
  | 1 => BasedTopologicalSpace.loopFunctor.obj (intEMHigherLevel 0)
  | m + 2 => intEMHigherLevel m

/-- Topological Eilenberg--Mac Lane $\Omega$-spectrum $H\mathbb{Z}$ on nontrivial carriers. -/
def intEMSpectrum : TopSequentialSpectrum.{0} where
  level := intEMLevel
  adjointStructureMap | 0 => 𝟙 _ | 1 => 𝟙 _ | m + 2 => (exists_intEMStep m).choose

/-- `intEMSpectrum` is an $\Omega$-spectrum (and hence a positive $\Omega$-spectrum). -/
instance isOmegaSpectrum_intEMSpectrum : IsOmegaSpectrum intEMSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap
    | 0 => BasedTopologicalSpace.isWeakHomotopyEquivalence_id (intEMLevel 0)
    | 1 => BasedTopologicalSpace.isWeakHomotopyEquivalence_id (intEMLevel 1)
    | m + 2 => (exists_intEMStep m).choose_spec

/-- Every positive level $n \ge 1$ of `intEMSpectrum` is of type $K(\mathbb{Z}, n)$. -/
theorem isEilenbergMacLaneSpace_intEMSpectrum (n : ℕ) [NeZero n] :
    IsEilenbergMacLaneSpace (Multiplicative ℤ) n
      (intEMSpectrum.level n).carrier (intEMSpectrum.level n).basepoint := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  dsimp only [intEMSpectrum]
  cases k with
  | zero => exact (isEM_intEMHigherLevel 0).loopSpace | succ m => exact isEM_intEMHigherLevel m

private lemma nontrivial_of_nontrivial_homotopyGroup {N X : Type*} [TopologicalSpace X] {x : X}
    (h : Nontrivial (HomotopyGroup N X x)) : Nontrivial X := not_subsingleton_iff_nontrivial.1
  fun hsub ↦ @not_subsingleton _ h (@HomotopyGroup.subsingleton_of_subsingleton N X _ x hsub)

/-- Every level space of `intEMSpectrum` is nontrivial. -/
instance instNontrivialIntEMSpectrumLevel (n : ℕ) :
    Nontrivial (intEMSpectrum.level n).carrier := by
  cases n with
  | zero =>
    dsimp only [intEMSpectrum, intEMLevel]
    obtain ⟨e⟩ := (isEM_intEMHigherLevel 0).nonempty_homotopyGroupMulEquiv
    obtain ⟨a, b, hab⟩ := ((zerothHomotopyDoubleLoopSpaceEquiv (intEMHigherLevel 0).basepoint).trans
      e.toEquiv).nontrivial
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    exact ⟨x, y, fun hxy ↦ hab (congrArg ZerothHomotopy.mk hxy)⟩
  | succ k =>
    obtain ⟨e⟩ := (isEilenbergMacLaneSpace_intEMSpectrum (k + 1)).nonempty_homotopyGroupMulEquiv
    exact nontrivial_of_nontrivial_homotopyGroup e.toEquiv.nontrivial

/-- $\pi_0^{\mathrm{st}}(H\mathbb{Z}) \cong \mathbb{Z}$ for `intEMSpectrum`. -/
theorem nonempty_stableHomotopyGroup_zero_intEMSpectrum :
    Nonempty (intEMSpectrum.stableHomotopyGroup 0 ≃+ ℤ) :=
  intEMSpectrum.nonempty_stableHomotopyGroup_zero_addEquiv_of_addCommGroup ℤ
    isEilenbergMacLaneSpace_intEMSpectrum

/-- `intEMSpectrum.stableHomotopyGroup 0` is nontrivial. -/
instance instNontrivialStableHomotopyGroupZeroIntEMSpectrum :
    Nontrivial (intEMSpectrum.stableHomotopyGroup 0) :=
  let ⟨e⟩ := nonempty_stableHomotopyGroup_zero_intEMSpectrum; e.toEquiv.nontrivial

/-- $\pi_k^{\mathrm{st}}(H\mathbb{Z}) = 0$ for every $k \ne 0$. -/
theorem subsingleton_stableHomotopyGroup_intEMSpectrum {k : ℤ} (hk : k ≠ 0) :
    Subsingleton (intEMSpectrum.stableHomotopyGroup k) :=
  intEMSpectrum.subsingleton_stableHomotopyGroup_of_isEilenbergMacLaneSpace (Multiplicative ℤ)
    isEilenbergMacLaneSpace_intEMSpectrum hk

/-- Levelwise constant morphism `intEMSpectrum ⟶ unitIntervalSpectrum`. -/
def intEMToUnitIntervalSpectrum : intEMSpectrum ⟶ unitIntervalSpectrum where
  app n := ⟨ContinuousMap.const _ (unitIntervalSpectrum.level n).basepoint, rfl⟩
  comm n := BasedTopologicalSpace.Hom.ext (ContinuousMap.ext fun x ↦ by
    rw [BasedTopologicalSpace.comp_eq_hom_comp, BasedTopologicalSpace.comp_eq_hom_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp,
      BasedTopologicalSpace.Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
      ContinuousMap.comp_apply, BasedTopologicalSpace.loopFunctor_map]
    exact Path.ext (funext fun t ↦ BasedTopologicalSpace.Hom.loopSpace_apply'
      (⟨ContinuousMap.const _ basedUnitInterval.basepoint, rfl⟩ :
        intEMSpectrum.level (n + 1) ⟶ basedUnitInterval)
      ((intEMSpectrum.adjointStructureMap n).toContinuousMap x) t))

/-- Every level component of `intEMToUnitIntervalSpectrum` is the constant map to the basepoint. -/
@[simp, grind =] theorem intEMToUnitIntervalSpectrum_app_toContinuousMap (n : ℕ) :
    (intEMToUnitIntervalSpectrum.app n).toContinuousMap = ContinuousMap.const
      (intEMSpectrum.level n).carrier (unitIntervalSpectrum.level n).basepoint := by
  dsimp only [intEMToUnitIntervalSpectrum]

/-- `intEMToUnitIntervalSpectrum` is not a stable $\pi_*$-equivalence. -/
theorem not_mem_stablePiEquivalences_intEMToUnitIntervalSpectrum :
    ¬ stablePiEquivalences intEMToUnitIntervalSpectrum := fun h ↦ by
  have hzero : stableHomotopyGroupMap intEMToUnitIntervalSpectrum 0 = 0 :=
    StepDirectLimit.hom_ext fun r ↦ by
      rw [← stableHomotopyGroupOf_def, stableHomotopyGroupMap_comp_of, stemStageMap_def,
        basedPiAddHom_eq_zero_of_const _ _ (intEMToUnitIntervalSpectrum_app_toContinuousMap _),
        AddMonoidHom.comp_zero, AddMonoidHom.zero_comp]
  have hbij := h 0; rw [hzero] at hbij
  obtain ⟨x, y, hxy⟩ := instNontrivialStableHomotopyGroupZeroIntEMSpectrum; exact hxy (hbij.1 rfl)

/-- `boolZeroUnitIntervalSpectrum.stabilizationHom` is a stable $\pi_*$-equivalence. -/
theorem mem_stablePiEquivalences_stabilizationHom_boolZeroUnitIntervalSpectrum :
    stablePiEquivalences boolZeroUnitIntervalSpectrum.stabilizationHom :=
  mem_stablePiEquivalences_stabilizationHom boolZeroUnitIntervalSpectrum

/-- `boolZeroUnitIntervalSpectrum.stabilizationHom` is a positive levelwise weak equivalence. -/
theorem mem_positiveLevelWeakEquivalences_stabilizationHom_boolZeroUnitIntervalSpectrum :
    positiveLevelWeakEquivalences boolZeroUnitIntervalSpectrum.stabilizationHom :=
  (isPositiveOmegaSpectrum_iff_mem_positiveLevelWeakEquivalences_stabilizationHom _).1 inferInstance

/-- `boolZeroUnitIntervalSpectrum.stabilizationHom` is not a levelwise weak equivalence. -/
theorem not_mem_levelWeakEquivalences_stabilizationHom_boolZeroUnitIntervalSpectrum :
    ¬ levelWeakEquivalences boolZeroUnitIntervalSpectrum.stabilizationHom := fun h ↦
  not_isOmegaSpectrum_boolZeroUnitIntervalSpectrum
    ((isOmegaSpectrum_iff_mem_levelWeakEquivalences_stabilizationHom _).2 h)

private def basedSphereTwo : BasedTopologicalSpace.{0} := ⟨sphereSpace 0, sphereBase 0⟩

/-- Constant sequential spectrum with level $(S^2, e_2)$ and constant adjoint bonding maps. -/
def constantSphereTwoSpectrum : TopSequentialSpectrum.{0} where
  level _ := basedSphereTwo
  adjointStructureMap _ := ⟨ContinuousMap.const basedSphereTwo.carrier (Path.refl _), rfl⟩

/-- Every level space of `constantSphereTwoSpectrum` is nontrivial. -/
instance instNontrivialConstantSphereTwoSpectrumLevel (n : ℕ) :
    Nontrivial (constantSphereTwoSpectrum.level n).carrier := by
  dsimp only [constantSphereTwoSpectrum, basedSphereTwo]
  obtain ⟨eS, _⟩ := exists_sphereGenLoop_addEquiv 0
  exact nontrivial_of_nontrivial_homotopyGroup
    (Additive.ofMul.symm.nontrivial_congr.1 eS.toEquiv.nontrivial)

/-- For every $N \in \mathbb{N}$, `constantSphereTwoSpectrum` is not Freudenthal $N$-stabilized. -/
theorem not_isFreudenthalStabilized_constantSphereTwoSpectrum (N : ℕ) :
    ¬ constantSphereTwoSpectrum.IsFreudenthalStabilized N := fun h ↦ by
  have hbij := h.bijective_bondingHom (d := 0) (n := N + 2) (by omega)
  have hzero : constantSphereTwoSpectrum.bondingHom 0 (N + 2) = 0 := by
    rw [bondingHom_def, basedPiAddHom_eq_zero_of_const _ _ rfl, AddMonoidHom.comp_zero]
  rw [hzero] at hbij; dsimp only [constantSphereTwoSpectrum, basedSphereTwo] at hbij
  obtain ⟨eS, _⟩ := exists_sphereGenLoop_addEquiv 0
  obtain ⟨x, y, hxy⟩ := eS.toEquiv.nontrivial; exact hxy (hbij.1 rfl)

/-- For every $N \in \mathbb{N}$, `unitIntervalSpectrum` is Freudenthal $N$-stabilized. -/
theorem isFreudenthalStabilized_unitIntervalSpectrum (N : ℕ) :
    unitIntervalSpectrum.IsFreudenthalStabilized N :=
  (IsOmegaSpectrum.isFreudenthalStabilized_zero unitIntervalSpectrum).mono (Nat.zero_le N)
end Witnesses
end PaperLib.TopSequentialSpectrum
