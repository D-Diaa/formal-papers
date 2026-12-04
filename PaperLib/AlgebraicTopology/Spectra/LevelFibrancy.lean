module

public import PaperLib.AlgebraicTopology.Spectra.FreeSmash.Basic
public import PaperLib.AlgebraicTopology.Spectra.FreeSmash.Multiplicativity
public import PaperLib.AlgebraicTopology.Spectra.FreeSmash.Shift
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Basic
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Comparison
public import PaperLib.AlgebraicTopology.Spectra.Sequential.Fibrancy
public import TauCeti.AlgebraicTopology.Spectra.EilenbergMacLane
public import TauCeti.AlgebraicTopology.Spectra.LevelFactorization
public import TauCeti.AlgebraicTopology.Spectra.Limits

import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Fibration
import TauCeti.AlgebraicTopology.Spectra.Suspension

/-!
# Level Fibrancy of Symmetric Spectra

A symmetric spectrum `E` is *level fibrant* (`TauCeti.SymmetricSpectrum.IsLevelFibrant E`) when the
underlying simplicial set of every level `E_n` is a Kan complex. This module develops the basic API,
recognizes level fibrancy via level fibrations to terminal spectra and via the underlying sequential
spectrum, establishes permanence under terminal spectra, cotensors, higher free function spectra,
and shifts, proves that Eilenberg–MacLane symmetric spectra `HR` and `HM` are level fibrant via
Moore's theorem (with a `[Nontrivial]` witness on `Hℤ`), and shows that the sphere spectrum `𝕊`
(and `F₀(S⁰)`) is not level fibrant because its level `1` is isomorphic to `S¹`.

## Main declarations

* `TauCeti.SymmetricSpectrum.IsLevelFibrant`, `isLevelFibrant_iff`, `kanComplex_right_of_iso`,
  `IsLevelFibrant.of_iso`, `isLevelFibrant_iff_of_iso`: level fibrancy of symmetric spectra and
  invariance under isomorphism.
* `TauCeti.SymmetricSpectrum.isLevelFibrant_iff_levelFibrations_of_isTerminal`,
  `isLevelFibrant_iff_levelFibrations_terminal_from`, `isLevelFibrant_iff_toSequentialSpectrum`,
  `isLevelFibrant_toSequentialSpectrum`: characterization via level fibrations to a terminal
  spectrum and agreement with sequential level fibrancy.
* `TauCeti.SymmetricSpectrum.isLevelFibrant_of_isTerminal`, `isLevelFibrant_terminal`,
  `isLevelFibrant_cotensor`, `isLevelFibrant_freeInternalHom`, `isLevelFibrant_shift`: permanence
  of level fibrancy under terminal objects, cotensors, higher free function spectra, and shifts.
* `TauCeti.SymmetricSpectrum.isLevelFibrant_eilenbergMacLane`,
  `isLevelFibrant_eilenbergMacLaneModule`, `nontrivial_eilenbergMacLane_int_level_zero`: level
  fibrancy of Eilenberg–MacLane ring and module spectra `HR` and `HM`, with a `[Nontrivial]`
  witness on `Hℤ`.
* `TauCeti.SymmetricSpectrum.not_isLevelFibrant_unit`,
  `not_isLevelFibrant_free_zero_unit`: non-fibrancy of the sphere spectrum `𝕊` and `F₀(S⁰)`.
-/

public section

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open SSet.modelCategoryQuillen
open scoped TensorProduct

namespace TauCeti.SymmetricSpectrum

/-! ### Definition and isomorphism invariance -/

/-- A symmetric spectrum `E` is *level fibrant* if the underlying simplicial set of every level
`E_n` is a Kan complex. -/
class IsLevelFibrant (E : SymmetricSpectrum) : Prop where
  /-- Every level `E_n` has a Kan-complex underlying simplicial set. -/
  kanComplex_level (n : ℕ) : SSet.KanComplex ((evaluation n).obj E).right

attribute [instance] IsLevelFibrant.kanComplex_level

/-- Characterization of `IsLevelFibrant E` as the Kan condition on every level `E_n`. -/
@[simp, grind =]
lemma isLevelFibrant_iff (E : SymmetricSpectrum) :
    E.IsLevelFibrant ↔ ∀ n : ℕ, SSet.KanComplex ((evaluation n).obj E).right :=
  ⟨fun h ↦ h.kanComplex_level, fun h ↦ ⟨h⟩⟩

/-- Transport the Kan-complex condition on underlying simplicial sets along an isomorphism of
pointed simplicial sets. -/
lemma kanComplex_right_of_iso {X Y : PointedSSet.{0}} (e : X ≅ Y)
    [SSet.KanComplex X.right] : SSet.KanComplex Y.right :=
  let e' : X.right ≅ Y.right := PointedSSet.forgetBasepoint.mapIso e
  HomotopicalAlgebra.isFibrant_of_fibration (p := e'.inv)

/-- Level fibrancy is transported along isomorphisms of symmetric spectra. -/
lemma IsLevelFibrant.of_iso {E F : SymmetricSpectrum} (e : E ≅ F) [E.IsLevelFibrant] :
    F.IsLevelFibrant where
  kanComplex_level n := kanComplex_right_of_iso ((evaluation n).mapIso e)

/-- Isomorphic symmetric spectra are simultaneously level fibrant. -/
lemma isLevelFibrant_iff_of_iso {E F : SymmetricSpectrum} (e : E ≅ F) :
    E.IsLevelFibrant ↔ F.IsLevelFibrant :=
  ⟨fun _ ↦ IsLevelFibrant.of_iso e, fun _ ↦ IsLevelFibrant.of_iso e.symm⟩

/-! ### Characterization via level fibrations and sequential spectra -/

/-- Level `n` of a terminal symmetric spectrum has a terminal underlying simplicial set. -/
private noncomputable def isTerminal_evaluation_right {T : SymmetricSpectrum} (hT : IsTerminal T)
    (n : ℕ) : IsTerminal ((evaluation n).obj T).right :=
  have : (evaluation n ⋙ PointedSSet.forgetBasepoint).IsRightAdjoint :=
    (freeAddBasepointAdjunction n).isRightAdjoint
  hT.isTerminalObj (evaluation n ⋙ PointedSSet.forgetBasepoint) T

/-- A symmetric spectrum `E` is level fibrant iff any morphism `p : E ⟶ T` to a terminal symmetric
spectrum `T` is a level fibration. -/
theorem isLevelFibrant_iff_levelFibrations_of_isTerminal {E T : SymmetricSpectrum}
    (hT : IsTerminal T) (p : E ⟶ T) :
    E.IsLevelFibrant ↔ levelFibrations p := by
  rw [isLevelFibrant_iff, levelFibrations_iff]
  exact forall_congr' fun n ↦
    HomotopicalAlgebra.isFibrant_iff_of_isTerminal ((evaluation n).map p).right
      (isTerminal_evaluation_right hT n)

/-- A symmetric spectrum `E` is level fibrant iff `terminal.from E` is a level fibration. -/
theorem isLevelFibrant_iff_levelFibrations_terminal_from (E : SymmetricSpectrum) :
    E.IsLevelFibrant ↔ levelFibrations (terminal.from E) :=
  isLevelFibrant_iff_levelFibrations_of_isTerminal terminalIsTerminal (terminal.from E)

/-- A symmetric spectrum `E` is level fibrant iff its underlying sequential spectrum
`toSequentialSpectrum.obj E` is level fibrant. -/
theorem isLevelFibrant_iff_toSequentialSpectrum (E : SymmetricSpectrum) :
    E.IsLevelFibrant ↔ (toSequentialSpectrum.obj E).IsLevelFibrant :=
  (isLevelFibrant_iff E).trans
    (SequentialSpectrum.isLevelFibrant_iff (toSequentialSpectrum.obj E)).symm

/-- The underlying sequential spectrum of a level-fibrant symmetric spectrum is level fibrant. -/
instance isLevelFibrant_toSequentialSpectrum (E : SymmetricSpectrum) [E.IsLevelFibrant] :
    (toSequentialSpectrum.obj E).IsLevelFibrant :=
  (isLevelFibrant_iff_toSequentialSpectrum E).1 inferInstance

/-! ### Permanence under terminal spectra, cotensors, function spectra, and shifts -/

/-- Every terminal symmetric spectrum is level fibrant. -/
lemma isLevelFibrant_of_isTerminal {T : SymmetricSpectrum} (hT : IsTerminal T) :
    T.IsLevelFibrant where
  kanComplex_level n := SSet.kanComplex_of_isTerminal (isTerminal_evaluation_right hT n)

/-- The canonical terminal symmetric spectrum `⊤_ SymmetricSpectrum` is level fibrant. -/
instance isLevelFibrant_terminal : (⊤_ SymmetricSpectrum).IsLevelFibrant :=
  isLevelFibrant_of_isTerminal terminalIsTerminal

/-- The cotensor `(cotensor K).obj E` of a level-fibrant symmetric spectrum `E` by any pointed
simplicial set `K` is level fibrant. -/
instance isLevelFibrant_cotensor (K : PointedSSet.{0}) (E : SymmetricSpectrum) [E.IsLevelFibrant] :
    ((cotensor K).obj E).IsLevelFibrant where
  kanComplex_level n :=
    have : SSet.KanComplex ((CategoryTheory.ihom K).obj ((evaluation n).obj E)).right :=
      PointedSSet.kanComplex_ihom K ((evaluation n).obj E)
    kanComplex_right_of_iso (cotensorLevelIso K E n).symm

/-- The higher free function spectrum `(Mod.internalHom ((free m).obj K)).obj E` into a
level-fibrant symmetric spectrum `E` is level fibrant for all `m : ℕ` and `K : PointedSSet`. -/
instance isLevelFibrant_freeInternalHom (m : ℕ) (K : PointedSSet.{0}) (E : SymmetricSpectrum)
    [E.IsLevelFibrant] :
    IsLevelFibrant ((Mod.internalHom ((free m).obj K)).obj E) where
  kanComplex_level n :=
    have : SSet.KanComplex ((CategoryTheory.ihom K).obj ((evaluation (m + n)).obj E)).right :=
      PointedSSet.kanComplex_ihom K ((evaluation (m + n)).obj E)
    kanComplex_right_of_iso (freeInternalHomLevelIso m K E n).symm

/-- The `m`-fold shift spectrum `(shift m).obj E` of a level-fibrant symmetric spectrum `E` is
level fibrant. -/
instance isLevelFibrant_shift (m : ℕ) (E : SymmetricSpectrum) [E.IsLevelFibrant] :
    ((shift m).obj E).IsLevelFibrant where
  kanComplex_level n := kanComplex_right_of_iso (shiftLevelIso m E n).symm

/-! ### Level fibrancy of Eilenberg–MacLane spectra -/

@[instance_reducible]
private noncomputable def addGroupReducedFree (R : Type) [Ring R] (X : PointedSSet.{0})
    (k : SimplexCategoryᵒᵖ) : AddGroup (((PointedSSet.reducedFree R).obj X).right.obj k) :=
  inferInstanceAs (AddGroup (ReducedFreeModule R (X.point k)))

@[instance_reducible]
private noncomputable def addGroupReducedFreeTensor (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] (X : PointedSSet.{0}) (k : SimplexCategoryᵒᵖ) :
    AddGroup (((PointedSSet.reducedFreeTensor R M).obj X).right.obj k) :=
  inferInstanceAs (AddGroup (ReducedFreeModule R (X.point k) ⊗[R] M))

/-- The reduced free `R`-module on any pointed simplicial set has a Kan-complex underlying
simplicial set by Moore's theorem. -/
private lemma kanComplex_reducedFree (R : Type) [Ring R] (X : PointedSSet.{0}) :
    SSet.KanComplex ((PointedSSet.reducedFree R).obj X).right :=
  @SSet.kanComplex_of_addGroup ((PointedSSet.reducedFree R).obj X).right
    (addGroupReducedFree R X) fun _ _ f (x y : ReducedFreeModule R _) ↦
      map_add (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f)) x y

/-- The reduced free `R`-module with coefficients in `M` on any pointed simplicial set has a
Kan-complex underlying simplicial set by Moore's theorem. -/
private lemma kanComplex_reducedFreeTensor (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] (X : PointedSSet.{0}) :
    SSet.KanComplex ((PointedSSet.reducedFreeTensor R M).obj X).right :=
  @SSet.kanComplex_of_addGroup ((PointedSSet.reducedFreeTensor R M).obj X).right
    (addGroupReducedFreeTensor R M X) fun _ _ f (x y : ReducedFreeModule R _ ⊗[R] M) ↦
      map_add (LinearMap.rTensor M (ReducedFreeModule.map R (X.right.map f ·) (X.map_point f))) x y

/-- For every commutative ring `R`, the Eilenberg–MacLane symmetric spectrum `HR` is level
fibrant by Moore's theorem, since each level `R~[Sⁿ]` is a simplicial `R`-module. -/
instance isLevelFibrant_eilenbergMacLane (R : Type) [CommRing R] :
    (eilenbergMacLane R).IsLevelFibrant where
  kanComplex_level n := kanComplex_reducedFree R (PointedSSet.circle.smashPow (Fin n))

/-- For every commutative ring `R` and `R`-module `M`, the Eilenberg–MacLane symmetric spectrum
`HM` is level fibrant by Moore's theorem, since each level `R~[Sⁿ] ⊗_R M` is a simplicial
`R`-module. -/
instance isLevelFibrant_eilenbergMacLaneModule (R : Type) [CommRing R] (M : Type)
    [AddCommGroup M] [Module R M] :
    (eilenbergMacLaneModule R M).IsLevelFibrant where
  kanComplex_level n := kanComplex_reducedFreeTensor R M (PointedSSet.circle.smashPow (Fin n))

/-- Level `0` of the integral Eilenberg–MacLane spectrum `Hℤ` has `[Nontrivial]` `0`-simplices,
providing a non-degenerate witness that `IsLevelFibrant` is inhabited. -/
instance nontrivial_eilenbergMacLane_int_level_zero :
    Nontrivial (((evaluation 0).obj (eilenbergMacLane ℤ)).right _⦋0⦌) := by
  classical
  let s0 : (PointedSSet.circle.smashPow (Fin 0)).right _⦋0⦌ :=
    PointedSSet.smashPowMk isEmptyElim
  let pt : (PointedSSet.circle.smashPow (Fin 0)).right _⦋0⦌ :=
    (PointedSSet.circle.smashPow (Fin 0)).point (op ⦋0⦌)
  have hs0 : s0 ≠ pt := fun h ↦ by
    rw [PointedSSet.smashPowMk_eq_point_iff] at h
    rcases h with ⟨i, -⟩
    exact i.elim0
  refine ⟨⟨ReducedFreeModule.mk ℤ s0, (0 : ReducedFreeModule ℤ pt), fun h ↦ ?_⟩⟩
  let φ : ReducedFreeModule ℤ pt →ₗ[ℤ] ℤ :=
    ReducedFreeModule.lift ℤ (fun y ↦ if y = pt then (0 : ℤ) else 1) (by simp)
  have h1 : φ (ReducedFreeModule.mk ℤ s0) = 1 := by
    simp [φ, hs0]
  have h0 : φ (ReducedFreeModule.mk ℤ s0) = 0 := (congrArg φ h).trans (map_zero φ)
  exact one_ne_zero (h1.symm.trans h0)

/-! ### Non-fibrancy of the sphere spectrum -/

/-- The sphere spectrum `𝟙_ SymmetricSpectrum` is not level fibrant because its level `1` is
isomorphic to `S¹`, which is not a Kan complex. -/
theorem not_isLevelFibrant_unit : ¬ (𝟙_ SymmetricSpectrum).IsLevelFibrant := by
  intro h
  have : SSet.KanComplex (PointedSSet.circle.smashPow (Fin 1)).right := h.kanComplex_level 1
  have hS1 : SSet.KanComplex SSet.S1 :=
    kanComplex_right_of_iso (PointedSSet.smashPowUniqueIso PointedSSet.circle (Fin 1))
  exact not_kanComplex_S1 hS1

/-- The free spectrum `F₀(S⁰) ≅ 𝟙_ SymmetricSpectrum` is not level fibrant. -/
theorem not_isLevelFibrant_free_zero_unit :
    ¬ ((free 0).obj (𝟙_ PointedSSet.{0})).IsLevelFibrant := by
  rw [isLevelFibrant_iff_of_iso suspensionUnitIso]
  exact not_isLevelFibrant_unit

end TauCeti.SymmetricSpectrum
