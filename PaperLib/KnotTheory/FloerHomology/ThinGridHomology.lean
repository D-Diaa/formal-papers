module

public import PaperLib.Meta.Megatheorem
public import PaperLib.KnotTheory.FloerHomology.BigradedStabilization
public import PaperLib.KnotTheory.FloerHomology.SliceConcordance

import PaperLib.KnotTheory.Grid.GridNumber
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.KnotTheory.Grid.XHomotopy.SimplyBlocked

/-!
# Homological Thinness and Torsion-Order Unknot Detection

This module builds on `PaperLib.Topology.FloerKnotHomology.BigradedStabilization` (re-exported
publicly) to develop the bigraded specialization long exact sequence, the (Lean with standard
axioms) `δ`-thinness
torsion-order theorem, and `@[megatheorem_corollary]` unknot-detection theorems:

1. **Bigraded specialization long exact sequence** (under standard Lean axioms):
   the concrete `R`-linear specialization map `GH⁻ → G-hat` has bidegree `(0, 0)` and the concrete
   `R`-linear connecting homomorphism `δ : G-hat → GH⁻` has bidegree `(+1, +1)`.
2. **standard Lean axioms `δ`-thinness theorem** (under standard Lean axioms):
   every homologically thin knot grid (`G-hat` supported on a single diagonal `m - a = c`) satisfies
   vanishing of `GH⁻` above the diagonal `c`, `hG.torsionOrder K ≤ 1`, and
   `GH⁻(G; K) ≃ₗ[K[X]] K[X] × (K[X] / (X))^k` (together with `GridLink`-level thinness and unknot
   witnesses).
3. **Torsion-order, total-rank, and thin-knot unknot detection** (`@[megatheorem_corollary]`):
   combining universal-coefficient invariance, bigraded stabilization, marking-swap Alexander
   symmetry, Ozsváth--Szabó genus detection, and Ghiggini--Ni fiberedness detection yields
   `hG.torsionOrder R = 0 ↔ SmoothAmbientIsotopic K unknot`,
   `totalDim(G-hat(G, i; R)) = 1 ↔ SmoothAmbientIsotopic K unknot`, and `hG.torsionOrder R = 1`
   for every nontrivial homologically thin knot over every characteristic-two field `R`.
-/

public section

open CategoryTheory MvPolynomial Polynomial Metric Set
open scoped Manifold

namespace TauCeti

open PaperLib.KnotTheory.FloerHomology
open PaperLib.KnotTheory.FloerHomology.GenusFiberedness
open PaperLib.KnotTheory.FloerHomology.SliceConcordance
  (maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot)

/-! ### Part 1: Bigraded specialization LES and (under standard Lean axioms) `δ`-thinness theorem -/

section BigradedLESAndThinness

private lemma simplyBlockedSpecialization_C_smul {n : ℕ} (R : Type*) [CommRing R] (i : Fin n)
    (r : R) (c : GridChainMinus R n) :
    simplyBlockedSpecialization R i ((MvPolynomial.C r : MvPolynomial (Fin n) R) • c) =
      (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} R) •
        simplyBlockedSpecialization R i c := by
  simpa using (simplyBlockedSpecialization R i).map_smulₛₗ (MvPolynomial.C r) c

/-- The concrete `R`-linear specialization map `GH⁻(G; R) → G-hat(G, i; R)` sending the class of
an unblocked cycle `w` to the class of its specialization at `V_i = 0`. -/
noncomputable def GridDiagram.simplyBlockedSpecializationMap {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) :
    G.unblockedHomology R →ₗ[R]
      (ModuleCat.restrictScalars (MvPolynomial.C : R →+* MvPolynomial {c : Fin n // c ≠ i} R)).obj
        ((G.simplyBlockedComplex R i).homology ()) :=
  let φ : LinearMap.ker (G.unblockedDifferential R) →ₗ[R]
      (ModuleCat.restrictScalars (MvPolynomial.C : R →+* MvPolynomial {c : Fin n // c ≠ i} R)).obj
        ((G.simplyBlockedComplex R i).homology ()) :=
    { toFun := fun w ↦ G.oneVariableSpecializationHomologyClass R i
        ⟨(G.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i w.1), by
          rw [G.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
            ← GridDiagram.simplyBlockedSpecialization_unblockedDifferential,
            LinearMap.mem_ker.mp w.2, map_zero]⟩
      map_add' := fun w₁ w₂ ↦ by
        change G.oneVariableSpecializationHomologyClass R i _ =
          G.oneVariableSpecializationHomologyClass R i _ +
            G.oneVariableSpecializationHomologyClass R i _
        rw [← map_add]; congr 1; apply Subtype.ext
        change (G.simplyBlockedChainEquiv R i).symm
          (simplyBlockedSpecialization R i (w₁.1 + w₂.1)) = _
        rw [map_add, map_add]; rfl
      map_smul' := fun r w ↦ by
        change G.oneVariableSpecializationHomologyClass R i _ =
          (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} R) •
            G.oneVariableSpecializationHomologyClass R i _
        rw [← map_smul]; congr 1; apply Subtype.ext
        change (G.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i (r • w).1) = _
        rw [Submodule.coe_smul_of_tower, ← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) R),
          MvPolynomial.algebraMap_eq, simplyBlockedSpecialization_C_smul, map_smul]; rfl }
  (Submodule.liftQ _ φ fun w hw ↦ by
    obtain ⟨u, hu⟩ := (G.unblockedHomologyClass_eq_zero_iff R w).mp (LinearMap.mem_ker.mp hw)
    change G.oneVariableSpecializationHomologyClass R i _ = 0
    refine (G.oneVariableSpecializationHomologyClass_eq_zero_iff R i _).mpr
      ((G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff R i _).mpr ?_)
    rw [LinearEquiv.apply_symm_apply, ← hu,
      GridDiagram.simplyBlockedSpecialization_unblockedDifferential]
    exact ⟨simplyBlockedSpecialization R i u, rfl⟩).comp
    (LinearMap.quotKerEquivOfSurjective ((G.unblockedHomologyClass R).restrictScalars R)
      (G.unblockedHomologyClass_surjective R)).symm.toLinearMap

/-- Evaluation of `simplyBlockedSpecializationMap` on an unblocked cycle class. -/
@[simp]
theorem GridDiagram.simplyBlockedSpecializationMap_unblockedHomologyClass {n : ℕ}
    (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2] (i : Fin n)
    (w : LinearMap.ker (G.unblockedDifferential R)) :
    G.simplyBlockedSpecializationMap R i (G.unblockedHomologyClass R w) =
      G.oneVariableSpecializationHomologyClass R i
        ⟨(G.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i w.1), by
          rw [G.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
            ← GridDiagram.simplyBlockedSpecialization_unblockedDifferential,
            LinearMap.mem_ker.mp w.2, map_zero]⟩ := by
  let f := (G.unblockedHomologyClass R).restrictScalars R
  have hsymm : (f.quotKerEquivOfSurjective (G.unblockedHomologyClass_surjective R)).symm (f w) =
      Submodule.Quotient.mk w :=
    (f.quotKerEquivOfSurjective (G.unblockedHomologyClass_surjective R)).symm_apply_apply
      (Submodule.Quotient.mk w)
  rw [GridDiagram.simplyBlockedSpecializationMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Submodule.liftQ _ _ _)
    ((f.quotKerEquivOfSurjective (G.unblockedHomologyClass_surjective R)).symm (f w)) = _
  rw [hsymm]; rfl

/-- **Exactness at the middle `GH⁻(G)`**: a class killed by `simplyBlockedSpecializationMap` is a
multiple of `V_i`. -/
theorem GridDiagram.exact_X_smul_simplyBlockedSpecializationMap {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) :
    Function.Exact
      (fun x : G.unblockedHomology R ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) • x)
      (G.simplyBlockedSpecializationMap R i) := by
  intro y; obtain ⟨z, rfl⟩ := G.unblockedHomologyClass_surjective R y
  constructor
  · intro h0
    rw [G.simplyBlockedSpecializationMap_unblockedHomologyClass] at h0
    change G.oneVariableSpecializationHomologyClass R i _ = 0 at h0
    rw [G.oneVariableSpecializationHomologyClass_eq_zero_iff,
      G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff,
      LinearEquiv.apply_symm_apply] at h0
    obtain ⟨b, hb⟩ := h0; obtain ⟨u, rfl⟩ := simplyBlockedSpecialization_surjective R i b
    have hspec : simplyBlockedSpecialization R i (z.1 - G.unblockedDifferential R u) = 0 := by
      rw [map_sub, GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hb, sub_self]
    obtain ⟨w, hw⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hspec; dsimp only at hw
    have hw_ker : w ∈ LinearMap.ker (G.unblockedDifferential R) := by
      rw [LinearMap.mem_ker]; apply X_smul_gridChainMinus_injective R i; dsimp only
      have hdd : G.unblockedDifferential R (G.unblockedDifferential R u) = 0 :=
        LinearMap.congr_fun (G.unblockedDifferential_comp_self_eq_zero R) u
      rw [smul_zero, ← map_smul, hw, map_sub, LinearMap.mem_ker.mp z.2, hdd, sub_self]
    refine ⟨G.unblockedHomologyClass R ⟨w, hw_ker⟩, ?_⟩
    dsimp only; rw [← map_smul, ← sub_eq_zero, ← map_sub, G.unblockedHomologyClass_eq_zero_iff]
    exact ⟨-u, by simp [hw]⟩
  · rintro ⟨x, hx⟩; obtain ⟨w, rfl⟩ := G.unblockedHomologyClass_surjective R x
    dsimp only at hx; rw [← hx, ← map_smul, G.simplyBlockedSpecializationMap_unblockedHomologyClass]
    change G.oneVariableSpecializationHomologyClass R i _ = 0
    refine (G.oneVariableSpecializationHomologyClass_eq_zero_iff R i _).mpr
      ((G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff R i _).mpr ?_)
    rw [LinearEquiv.apply_symm_apply, Submodule.coe_smul_of_tower,
      simplyBlockedSpecialization_X_smul]
    exact ⟨0, map_zero _⟩

private lemma connecting_cycle_exists {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (i : Fin n)
    (z : LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom) (c : GridChainMinus R n)
    (hc : simplyBlockedSpecialization R i c = G.simplyBlockedChainEquiv R i z.1) :
    ∃ w : LinearMap.ker (G.unblockedDifferential R),
      (MvPolynomial.X i : MvPolynomial (Fin n) R) • w.1 = G.unblockedDifferential R c := by
  have hspec : simplyBlockedSpecialization R i (G.unblockedDifferential R c) = 0 := by
    rw [GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hc]
    exact (G.mem_ker_simplyBlockedComplex_d_iff R i z.1).mp z.2
  obtain ⟨w, hw⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hspec; dsimp only at hw
  refine ⟨⟨w, ?_⟩, hw⟩
  rw [LinearMap.mem_ker]; apply X_smul_gridChainMinus_injective R i; dsimp only
  rw [smul_zero, ← map_smul, hw]
  exact LinearMap.congr_fun (G.unblockedDifferential_comp_self_eq_zero R) c

private lemma connecting_class_unique {n : ℕ} (G : GridDiagram n) (R : Type*)
    [CommRing R] [CharP R 2] (i : Fin n)
    {z₁ z₂ : LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom}
    (hz : G.oneVariableSpecializationHomologyClass R i z₁ =
      G.oneVariableSpecializationHomologyClass R i z₂)
    {c₁ c₂ : GridChainMinus R n}
    (hc₁ : simplyBlockedSpecialization R i c₁ = G.simplyBlockedChainEquiv R i z₁.1)
    (hc₂ : simplyBlockedSpecialization R i c₂ = G.simplyBlockedChainEquiv R i z₂.1)
    {w₁ w₂ : LinearMap.ker (G.unblockedDifferential R)}
    (hw₁ : (MvPolynomial.X i : MvPolynomial (Fin n) R) • w₁.1 = G.unblockedDifferential R c₁)
    (hw₂ : (MvPolynomial.X i : MvPolynomial (Fin n) R) • w₂.1 = G.unblockedDifferential R c₂) :
    G.unblockedHomologyClass R w₁ = G.unblockedHomologyClass R w₂ := by
  rw [← sub_eq_zero, ← map_sub, G.unblockedHomologyClass_eq_zero_iff]
  obtain ⟨b, hb⟩ := (G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff R i (z₁ - z₂)).mp
    ((G.oneVariableSpecializationHomologyClass_eq_iff R i z₁ z₂).mp hz)
  obtain ⟨u, rfl⟩ := simplyBlockedSpecialization_surjective R i b
  have hspec : simplyBlockedSpecialization R i (c₁ - c₂ - G.unblockedDifferential R u) = 0 := by
    rw [map_sub, map_sub, hc₁, hc₂, GridDiagram.simplyBlockedSpecialization_unblockedDifferential,
      hb, Submodule.coe_sub, map_sub, sub_self]
  obtain ⟨v, hv⟩ := (exact_X_smul_simplyBlockedSpecialization R i _).mp hspec; dsimp only at hv
  refine ⟨v, X_smul_gridChainMinus_injective R i ?_⟩; dsimp only
  have hdd : G.unblockedDifferential R (G.unblockedDifferential R u) = 0 :=
    LinearMap.congr_fun (G.unblockedDifferential_comp_self_eq_zero R) u
  rw [← map_smul, hv, map_sub, map_sub, hdd, sub_zero, ← hw₁, ← hw₂, ← smul_sub]; rfl

/-- The concrete `R`-linear connecting homomorphism `δ : G-hat(G, i; R) → GH⁻(G; R)` of the
specialization short exact sequence `0 → GC⁻ --V_i--> GC⁻ → GC^ → 0`. -/
noncomputable def GridDiagram.simplyBlockedConnectingMap {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) :
    (ModuleCat.restrictScalars (MvPolynomial.C : R →+* MvPolynomial {c : Fin n // c ≠ i} R)).obj
        ((G.simplyBlockedComplex R i).homology ()) →ₗ[R]
      G.unblockedHomology R :=
  let liftVal :
      (ModuleCat.restrictScalars (MvPolynomial.C : R →+* MvPolynomial {c : Fin n // c ≠ i} R)).obj
          ((G.simplyBlockedComplex R i).homology ()) → G.unblockedHomology R := fun y ↦
    let z := (G.oneVariableSpecializationHomologyClass_surjective R i y).choose
    let c := (simplyBlockedSpecialization_surjective R i (G.simplyBlockedChainEquiv R i z.1)).choose
    let hc := (simplyBlockedSpecialization_surjective R i
      (G.simplyBlockedChainEquiv R i z.1)).choose_spec
    G.unblockedHomologyClass R (connecting_cycle_exists G R i z c hc).choose
  have hval : ∀ (z : LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom)
      (c : GridChainMinus R n)
      (_ : simplyBlockedSpecialization R i c = G.simplyBlockedChainEquiv R i z.1)
      (w : LinearMap.ker (G.unblockedDifferential R))
      (_ : (MvPolynomial.X i : MvPolynomial (Fin n) R) • w.1 = G.unblockedDifferential R c),
      liftVal (G.oneVariableSpecializationHomologyClass R i z) =
        G.unblockedHomologyClass R w := fun z c hc w hw ↦
    let z' := (G.oneVariableSpecializationHomologyClass_surjective R i
      (G.oneVariableSpecializationHomologyClass R i z)).choose
    let hz' := (G.oneVariableSpecializationHomologyClass_surjective R i
      (G.oneVariableSpecializationHomologyClass R i z)).choose_spec
    let c' := (simplyBlockedSpecialization_surjective R i
      (G.simplyBlockedChainEquiv R i z'.1)).choose
    let hc' := (simplyBlockedSpecialization_surjective R i
      (G.simplyBlockedChainEquiv R i z'.1)).choose_spec
    connecting_class_unique G R i hz' hc' hc
      (connecting_cycle_exists G R i z' c' hc').choose_spec hw
  { toFun := liftVal
    map_add' := fun y₁ y₂ ↦ by
      obtain ⟨z₁, rfl⟩ := G.oneVariableSpecializationHomologyClass_surjective R i y₁
      obtain ⟨z₂, rfl⟩ := G.oneVariableSpecializationHomologyClass_surjective R i y₂
      obtain ⟨c₁, hc₁⟩ :=
        simplyBlockedSpecialization_surjective R i (G.simplyBlockedChainEquiv R i z₁.1)
      obtain ⟨c₂, hc₂⟩ :=
        simplyBlockedSpecialization_surjective R i (G.simplyBlockedChainEquiv R i z₂.1)
      obtain ⟨w₁, hw₁⟩ := connecting_cycle_exists G R i z₁ c₁ hc₁
      obtain ⟨w₂, hw₂⟩ := connecting_cycle_exists G R i z₂ c₂ hc₂
      rw [hval z₁ c₁ hc₁ w₁ hw₁, hval z₂ c₂ hc₂ w₂ hw₂, ← map_add]
      change liftVal (G.oneVariableSpecializationHomologyClass R i z₁ +
        G.oneVariableSpecializationHomologyClass R i z₂) = _
      rw [← map_add]
      exact hval (z₁ + z₂) (c₁ + c₂) (by rw [map_add, hc₁, hc₂, ← map_add]; rfl) (w₁ + w₂)
        (by rw [Submodule.coe_add, smul_add, hw₁, hw₂, map_add])
    map_smul' := fun r y ↦ by
      obtain ⟨z, rfl⟩ := G.oneVariableSpecializationHomologyClass_surjective R i y
      obtain ⟨c, hc⟩ :=
        simplyBlockedSpecialization_surjective R i (G.simplyBlockedChainEquiv R i z.1)
      obtain ⟨w, hw⟩ := connecting_cycle_exists G R i z c hc
      rw [RingHom.id_apply, hval z c hc w hw, ← (G.unblockedHomologyClass R).map_smul_of_tower r w]
      change liftVal ((MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} R) •
        G.oneVariableSpecializationHomologyClass R i z) = _
      rw [← map_smul]
      refine hval ((MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} R) • z)
        ((MvPolynomial.C r : MvPolynomial (Fin n) R) • c)
        (by rw [simplyBlockedSpecialization_C_smul, hc, ← map_smul]; rfl) (r • w) ?_
      rw [Submodule.coe_smul_of_tower,
        ← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) R) r w.1,
        MvPolynomial.algebraMap_eq, smul_comm, hw, map_smul] }

/-- Explicit lift-based evaluation formula for `simplyBlockedConnectingMap`. -/
theorem GridDiagram.simplyBlockedConnectingMap_apply_of_lift {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n)
    (z : LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom) (c : GridChainMinus R n)
    (hc : simplyBlockedSpecialization R i c = G.simplyBlockedChainEquiv R i z.1)
    (w : LinearMap.ker (G.unblockedDifferential R))
    (hw : (MvPolynomial.X i : MvPolynomial (Fin n) R) • w.1 = G.unblockedDifferential R c) :
    G.simplyBlockedConnectingMap R i (G.oneVariableSpecializationHomologyClass R i z) =
      G.unblockedHomologyClass R w := by
  unfold GridDiagram.simplyBlockedConnectingMap; dsimp only
  let z' := (G.oneVariableSpecializationHomologyClass_surjective R i
    (G.oneVariableSpecializationHomologyClass R i z)).choose
  let hz' := (G.oneVariableSpecializationHomologyClass_surjective R i
    (G.oneVariableSpecializationHomologyClass R i z)).choose_spec
  let c' := (simplyBlockedSpecialization_surjective R i
    (G.simplyBlockedChainEquiv R i z'.1)).choose
  let hc' := (simplyBlockedSpecialization_surjective R i
    (G.simplyBlockedChainEquiv R i z'.1)).choose_spec
  exact connecting_class_unique G R i hz' hc' hc
    (connecting_cycle_exists G R i z' c' hc').choose_spec hw

/-- **Exactness at the outer `GH⁻(G)`**: a class annihilated by `V_i` lies in the image of
`simplyBlockedConnectingMap`. -/
theorem GridDiagram.exact_simplyBlockedConnectingMap_X_smul {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) :
    Function.Exact (G.simplyBlockedConnectingMap R i)
      (fun x : G.unblockedHomology R ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) • x) := by
  intro y; obtain ⟨w, rfl⟩ := G.unblockedHomologyClass_surjective R y
  constructor
  · intro h0; dsimp only at h0
    rw [← map_smul, G.unblockedHomologyClass_eq_zero_iff] at h0; obtain ⟨c, hc⟩ := h0
    have hker : (G.simplyBlockedChainEquiv R i).symm (simplyBlockedSpecialization R i c) ∈
        LinearMap.ker ((G.simplyBlockedComplex R i).d () ()).hom := by
      rw [G.mem_ker_simplyBlockedComplex_d_iff, LinearEquiv.apply_symm_apply,
        ← GridDiagram.simplyBlockedSpecialization_unblockedDifferential, hc]
      exact simplyBlockedSpecialization_X_smul R i w.1
    exact ⟨G.oneVariableSpecializationHomologyClass R i ⟨_, hker⟩,
      G.simplyBlockedConnectingMap_apply_of_lift R i ⟨_, hker⟩ c
        (by rw [LinearEquiv.apply_symm_apply]) w hc.symm⟩
  · rintro ⟨z, hz⟩; obtain ⟨z', rfl⟩ := G.oneVariableSpecializationHomologyClass_surjective R i z
    obtain ⟨c, hc⟩ :=
      simplyBlockedSpecialization_surjective R i (G.simplyBlockedChainEquiv R i z'.1)
    obtain ⟨w', hw'⟩ := connecting_cycle_exists G R i z' c hc
    dsimp only; rw [← hz, G.simplyBlockedConnectingMap_apply_of_lift R i z' c hc w' hw',
      ← map_smul, G.unblockedHomologyClass_eq_zero_iff]
    exact ⟨c, hw'.symm⟩

/-- **The specialization map `GH⁻ → G-hat` has bidegree `(0, 0)`**. -/
theorem OddComponentGridDiagram.simplyBlockedSpecializationMap_mem_bigradedHatHomologyPiece
    {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2] (i : Fin n)
    {g : ℤ × ℤ} {y : G.1.unblockedHomology R}
    (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    G.1.simplyBlockedSpecializationMap R i y ∈ G.bigradedHatHomologyPiece R i g := by
  obtain ⟨w, hw_deg, rfl⟩ := (G.mem_bigradedUnblockedHomologyPiece_iff R).mp hy
  rw [G.1.simplyBlockedSpecializationMap_unblockedHomologyClass]
  refine G.oneVariableSpecializationHomologyClass_mem_bigradedHatHomologyPiece R i ?_
  simpa using G.simplyBlockedSpecialization_mem_bigradedChainHatPiece i hw_deg

/-- **The connecting map `δ : G-hat → GH⁻` has bidegree `(+1, +1)`**. -/
theorem OddComponentGridDiagram.simplyBlockedConnectingMap_mem_bigradedUnblockedHomologyPiece
    {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommRing R] [CharP R 2] (i : Fin n)
    {g : ℤ × ℤ}
    {y : (ModuleCat.restrictScalars
      (MvPolynomial.C : R →+* MvPolynomial {c : Fin n // c ≠ i} R)).obj
        ((G.1.simplyBlockedComplex R i).homology ())}
    (hy : y ∈ G.bigradedHatHomologyPiece R i g) :
    G.1.simplyBlockedConnectingMap R i y ∈ G.bigradedUnblockedHomologyPiece R (g + (1, 1)) := by
  obtain ⟨wHat, hwHat_deg, rfl⟩ := (G.mem_bigradedHatHomologyPiece_iff R i).mp hy
  obtain ⟨c, hc_deg, hc_spec⟩ := G.mem_bigradedChainHatPiece_iff_exists.mp hwHat_deg
  obtain ⟨w, hw⟩ := connecting_cycle_exists G.1 R i wHat c hc_spec
  rw [G.1.simplyBlockedConnectingMap_apply_of_lift R i wHat c hc_spec w hw]
  refine G.unblockedHomologyClass_mem_bigradedUnblockedHomologyPiece R ?_
  rw [← G.X_smul_mem_bigradedChainMinusPiece_iff i, hw,
    show g + (1, 1) - (2, 1) = g - (1, 0) from Prod.ext (by dsimp; omega) (by dsimp; omega)]
  exact G.unblockedDifferential_mem_bigradedChainMinusPiece hc_deg

/-- **Homological `δ`-thinness of a knot grid**: the simply blocked grid homology `G-hat(G, i; K)`
is supported on a single diagonal `m - a = c`. -/
def GridDiagram.IsKnot.IsHomologicallyThin {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (i : Fin n) : Prop :=
  ∃ c : ℤ, ∀ m a : ℤ,
    hG.toOddComponentGridDiagram.bigradedHatHomologyPiece K i (m, a) ≠ ⊥ → m - a = c

/-- Defining formula for `GridDiagram.IsKnot.IsHomologicallyThin`. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_def {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (i : Fin n) :
    hG.IsHomologicallyThin K i ↔
      ∃ c : ℤ, ∀ m a : ℤ,
        hG.toOddComponentGridDiagram.bigradedHatHomologyPiece K i (m, a) ≠ ⊥ → m - a = c :=
  Iff.rfl

/-- A knot grid is homologically thin if and only if the support of its simply blocked Poincaré
series lies on a single diagonal `g.1 - g.2 = c`. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_iff_support {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] (i : Fin n) :
    hG.IsHomologicallyThin K i ↔
      ∃ c : ℤ, ∀ g ∈ (hG.bigradedSimplyBlockedHomologyPoincareSeries K i).coeff.support,
        g.1 - g.2 = c := by
  have _ := hG.finite_restrictScalars_simplyBlockedHomology K i
  have hmem : ∀ m a : ℤ,
      (m, a) ∈ (hG.bigradedSimplyBlockedHomologyPoincareSeries K i).coeff.support ↔
        hG.toOddComponentGridDiagram.bigradedHatHomologyPiece K i (m, a) ≠ ⊥ := fun m a ↦ by
    rw [Finsupp.mem_support_iff, hG.coeff_bigradedSimplyBlockedHomologyPoincareSeries, ne_eq,
      Module.finrank_zero_iff]
    exact ⟨fun h hbot ↦ h (by rw [hbot]; infer_instance), fun h hsub ↦ h (by
      rw [Submodule.eq_bot_iff]; intro x hx; exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0))⟩
  exact exists_congr fun c ↦ ⟨fun h ⟨m, a⟩ hg ↦ h m a ((hmem m a).mp hg),
    fun h m a hne ↦ h (m, a) ((hmem m a).mpr hne)⟩

private lemma exists_alexander_upper_bound {n : ℕ} (G : OddComponentGridDiagram n)
    (K : Type*) [CommRing K] [CharP K 2] :
    ∃ A : ℤ, ∀ m a : ℤ, A < a → G.bigradedUnblockedHomologyPiece K (m, a) = ⊥ := by
  let A : ℤ := Finset.univ.sup' ⟨⟨1⟩, Finset.mem_univ _⟩ G.alexanderℤ
  refine ⟨A, fun m a hlt ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := (G.mem_bigradedUnblockedHomologyPiece_iff K).mp hy
  have hz0 : z = 0 := Subtype.ext (Finsupp.ext fun x ↦ by
    change z.1 x = 0; rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hdeg := congrArg Prod.snd ((G.mem_bigradedChainMinusPiece.mp hz) x e he)
    simp only [OddComponentGridDiagram.monomialBidegree_snd] at hdeg
    have hle : G.alexanderℤ x ≤ A := Finset.le_sup' G.alexanderℤ (Finset.mem_univ x)
    omega)
  rw [hz0, map_zero]

private lemma X_pow_smul_mem_bigradedUnblockedHomologyPiece {n : ℕ} (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) (k : ℕ) {g : ℤ × ℤ}
    {y : G.1.unblockedHomology R} (hy : y ∈ G.bigradedUnblockedHomologyPiece R g) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ k) • y ∈
      G.bigradedUnblockedHomologyPiece R (g - (2 * (k : ℤ), (k : ℤ))) := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul]; convert hy using 2; exact Prod.ext (by simp) (by simp)
  | succ k ih =>
    rw [pow_succ', mul_smul]
    convert G.X_smul_mem_bigradedUnblockedHomologyPiece R i ih using 2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- **Diagonal vanishing above `c` in `GH⁻` for `δ`-thin knots**: if `G-hat(G, i; K)` is supported
on the diagonal `m - a = c`, then `GH⁻(G; K)` vanishes in every bidegree `(m, a)` with
`c < m - a`. -/
theorem GridDiagram.IsKnot.IsHomologicallyThin.bigradedUnblockedHomologyPiece_eq_bot_of_gt
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} {K : Type*} [Field K] [CharP K 2] {i : Fin n}
    {c : ℤ} (hc : ∀ m a : ℤ,
      hG.toOddComponentGridDiagram.bigradedHatHomologyPiece K i (m, a) ≠ ⊥ → m - a = c)
    {m a : ℤ} (hgt : c < m - a) :
    hG.toOddComponentGridDiagram.bigradedUnblockedHomologyPiece K (m, a) = ⊥ := by
  classical
  let Go := hG.toOddComponentGridDiagram
  let GM := Go.bigradedUnblockedHomologyGrading K
  let mulX : G.unblockedHomology K →+ G.unblockedHomology K :=
    DistribSMul.toAddMonoidHom _ (MvPolynomial.X i : MvPolynomial (Fin n) K)
  have hmulX : ∀ p x, x ∈ GM.piece p → mulX x ∈ GM.piece (p + -(2, 1)) := fun p x hx ↦ by
    rw [OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece] at hx ⊢
    rw [← sub_eq_add_neg]; exact Go.X_smul_mem_bigradedUnblockedHomologyPiece K i hx
  have hlift : ∀ N : ℕ, ∀ (m' a' : ℤ), c < m' - a' →
      ∀ x ∈ Go.bigradedUnblockedHomologyPiece K (m', a'),
        ∃ y ∈ Go.bigradedUnblockedHomologyPiece K (m' + 2 * (N : ℤ), a' + (N : ℤ)),
          ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ N) • y = x := by
    intro N; induction N with
    | zero => intro m' a' _ x hx; exact ⟨x, by simpa using hx, by simp⟩
    | succ N ih =>
      intro m' a' hgt' x hx
      have hhat0 : Go.bigradedHatHomologyPiece K i (m', a') = ⊥ := by
        by_contra hne; have := hc m' a' hne; omega
      have hmap0 : G.simplyBlockedSpecializationMap K i x = 0 := by
        have hmem := Go.simplyBlockedSpecializationMap_mem_bigradedHatHomologyPiece K i hx
        rw [hhat0] at hmem; exact (Submodule.mem_bot K).mp hmem
      obtain ⟨w, hw⟩ := (G.exact_X_smul_simplyBlockedSpecializationMap K i x).mp hmap0
      dsimp only at hw
      let w' : G.unblockedHomology K := DirectSum.decompose GM.piece w (m' + 2, a' + 1)
      have hw'_mem : w' ∈ Go.bigradedUnblockedHomologyPiece K (m' + 2, a' + 1) := by
        rw [← OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece]
        exact (DirectSum.decompose GM.piece w (m' + 2, a' + 1)).2
      have hw'_eq : (MvPolynomial.X i : MvPolynomial (Fin n) K) • w' = x := by
        have hdec := DirectSum.map_decompose_shift GM.piece GM.piece mulX (· + -(2, 1))
          (add_left_injective _) hmulX (m' + 2, a' + 1) w
        have hidx : (m' + 2, a' + 1) + -(2, 1) = (m', a') := Prod.ext (by simp) (by simp)
        rw [hidx] at hdec; change mulX w' = x
        rw [hdec, show mulX w = x from hw, DirectSum.decompose_of_mem_same GM.piece
          (by rwa [OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece])]
      obtain ⟨y, hy_mem, hy_eq⟩ := ih (m' + 2) (a' + 1) (by omega) w' hw'_mem
      refine ⟨y, ?_, by rw [pow_succ', mul_smul, hy_eq, hw'_eq]⟩
      convert hy_mem using 2; exact Prod.ext (by push_cast; omega) (by push_cast; omega)
  obtain ⟨A, hA⟩ := exists_alexander_upper_bound Go K
  rw [Submodule.eq_bot_iff]; intro x hx
  let N : ℕ := (A + 1 - a).toNat
  obtain ⟨y, hy_mem, rfl⟩ := hlift N m a hgt x hx
  have hbot : Go.bigradedUnblockedHomologyPiece K (m + 2 * (N : ℤ), a + (N : ℤ)) = ⊥ :=
    hA _ _ (by omega)
  rw [hbot, Submodule.mem_bot] at hy_mem; rw [hy_mem, smul_zero]

/-- **standard Lean axioms `δ`-thinness theorem**: every homologically thin knot grid diagram
has polynomial
torsion order at most `1`. -/
theorem GridDiagram.IsKnot.IsHomologicallyThin.torsionOrder_le_one {n : ℕ} {G : GridDiagram n}
    {hG : G.IsKnot} {K : Type*} [Field K] [CharP K 2] {i : Fin n}
    (hthin : hG.IsHomologicallyThin K i) :
    hG.torsionOrder K ≤ 1 := by
  classical
  obtain ⟨c, hc⟩ := hthin
  let _ := hG.unblockedHomologyModule K
  let Go := hG.toOddComponentGridDiagram
  let GM := Go.bigradedUnblockedHomologyGrading K
  let GH := Go.bigradedHatHomologyGrading K i
  have hhom_kill : ∀ (g : ℤ × ℤ) (y : G.unblockedHomology K),
      y ∈ Go.bigradedUnblockedHomologyPiece K g → Module.HasXPowTorsion K y →
      (Polynomial.X : Polynomial K) • y = 0 := by
    intro g y hy htor; by_contra hXy
    have hgt1 : 1 < Module.polyTorsionElemOrder K y :=
      (Module.lt_polyTorsionElemOrder_iff htor 1).mpr (by simpa using hXy)
    set k := Module.polyTorsionElemOrder K y
    let z : G.unblockedHomology K :=
      ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (k - 2)) • y
    have hsmul_pow : ∀ r : ℕ, ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ r) • y =
        (Polynomial.X ^ r : Polynomial K) • y := fun r ↦ by
      rw [← hG.aeval_smul_unblockedHomology]; simp
    have hXz_ne : (MvPolynomial.X i : MvPolynomial (Fin n) K) • z ≠ 0 := by
      have heq : (MvPolynomial.X i : MvPolynomial (Fin n) K) • z =
          (Polynomial.X ^ (k - 1) : Polynomial K) • y := by
        dsimp only [z]; rw [← mul_smul, ← pow_succ', show k - 2 + 1 = k - 1 by omega, hsmul_pow]
      rw [heq]; exact (Module.lt_polyTorsionElemOrder_iff htor (k - 1)).mp (by omega)
    have hX2z : (MvPolynomial.X i : MvPolynomial (Fin n) K) •
        ((MvPolynomial.X i : MvPolynomial (Fin n) K) • z) = 0 := by
      have heq : (MvPolynomial.X i : MvPolynomial (Fin n) K) •
          ((MvPolynomial.X i : MvPolynomial (Fin n) K) • z) =
          (Polynomial.X ^ k : Polynomial K) • y := by
        dsimp only [z]
        rw [← mul_smul, ← mul_smul, mul_assoc, ← pow_succ', ← pow_succ',
          show k - 2 + 1 + 1 = k by omega, hsmul_pow]
      rw [heq]; exact Module.X_pow_polyTorsionElemOrder_smul htor
    obtain ⟨w, hw⟩ := (G.exact_simplyBlockedConnectingMap_X_smul K i _).mp hX2z
    let g' := g - (2 * ((k - 2 : ℕ) : ℤ), ((k - 2 : ℕ) : ℤ))
    have hz_mem : z ∈ Go.bigradedUnblockedHomologyPiece K g' :=
      X_pow_smul_mem_bigradedUnblockedHomologyPiece Go K i (k - 2) hy
    have hXz_mem : (MvPolynomial.X i : MvPolynomial (Fin n) K) • z ∈
        Go.bigradedUnblockedHomologyPiece K (g' - (2, 1)) :=
      Go.X_smul_mem_bigradedUnblockedHomologyPiece K i hz_mem
    let wPiece := DirectSum.decompose GH.piece w (g' - (3, 2))
    have hδ_w : G.simplyBlockedConnectingMap K i wPiece.1 =
        (MvPolynomial.X i : MvPolynomial (Fin n) K) • z := by
      have hdec := DirectSum.map_decompose_shift GH.piece GM.piece
        (G.simplyBlockedConnectingMap K i).toAddMonoidHom (· + (1, 1)) (add_left_injective _)
        (fun p x hx ↦ by
          rw [OddComponentGridDiagram.bigradedHatHomologyGrading_piece] at hx
          rw [OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece]
          exact Go.simplyBlockedConnectingMap_mem_bigradedUnblockedHomologyPiece K i hx)
        (g' - (3, 2)) w
      have hidx : g' - (3, 2) + (1, 1) = g' - (2, 1) := Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [hidx] at hdec; change (G.simplyBlockedConnectingMap K i).toAddMonoidHom wPiece.1 = _
      rw [hdec, show (G.simplyBlockedConnectingMap K i).toAddMonoidHom w =
          (MvPolynomial.X i : MvPolynomial (Fin n) K) • z from hw,
        DirectSum.decompose_of_mem_same GM.piece
          (by rwa [OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece])]
    have hpiece_ne : Go.bigradedHatHomologyPiece K i (g'.1 - 3, g'.2 - 2) ≠ ⊥ := by
      intro hbot; apply hXz_ne
      have hmem : wPiece.1 ∈ Go.bigradedHatHomologyPiece K i (g'.1 - 3, g'.2 - 2) :=
        (OddComponentGridDiagram.bigradedHatHomologyGrading_piece Go K i (g' - (3, 2))) ▸ wPiece.2
      rw [hbot] at hmem; rw [← hδ_w, (Submodule.mem_bot K).mp hmem, map_zero]
    have hdiag := hc (g'.1 - 3) (g'.2 - 2) hpiece_ne
    have hz_bot := bigradedUnblockedHomologyPiece_eq_bot_of_gt hc (m := g'.1) (a := g'.2) (by omega)
    have hz0 : z = 0 := by rw [hz_bot, Submodule.mem_bot] at hz_mem; exact hz_mem
    exact hXz_ne (by rw [hz0, smul_zero])
  have hiff := hG.torsionOrder_le_iff K 1; dsimp only at hiff
  rw [hiff, Module.isXPowTorsionBoundedBy_iff]
  intro y hy
  have htor := (hG.hasBoundedXPowTorsion_unblockedHomology K).hasXPowTorsion_of_mem_torsion hy
  obtain ⟨N, hNy⟩ := Module.hasXPowTorsion_iff.mp htor
  have hNy' : ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ N) • y = 0 := by
    rw [← show MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial K))
      ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ N) = Polynomial.X ^ N by simp,
      hG.aeval_smul_unblockedHomology] at hNy; exact hNy
  let mulXN : G.unblockedHomology K →+ G.unblockedHomology K :=
    DistribSMul.toAddMonoidHom _ ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ N)
  have hmulXN : ∀ p x, x ∈ GM.piece p → mulXN x ∈ GM.piece (p + -(2 * (N : ℤ), (N : ℤ))) :=
    fun p x hx ↦ by
      rw [OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece] at hx ⊢
      rw [← sub_eq_add_neg]; exact X_pow_smul_mem_bigradedUnblockedHomologyPiece Go K i N hx
  rw [pow_one, ← DirectSum.sum_support_decompose GM.piece y, Finset.smul_sum]
  refine Finset.sum_eq_zero fun g _ ↦ hhom_kill g _
    (by rw [← OddComponentGridDiagram.bigradedUnblockedHomologyGrading_piece]
        exact (DirectSum.decompose GM.piece y g).2) (Module.hasXPowTorsion_iff.mpr ⟨N, ?_⟩)
  rw [← show MvPolynomial.aeval (fun _ : Fin n ↦ (Polynomial.X : Polynomial K))
      ((MvPolynomial.X i : MvPolynomial (Fin n) K) ^ N) = Polynomial.X ^ N by simp,
    hG.aeval_smul_unblockedHomology]
  change mulXN (DirectSum.decompose GM.piece y g : G.unblockedHomology K) = 0
  rw [DirectSum.map_decompose_shift GM.piece GM.piece mulXN (· + -(2 * (N : ℤ), (N : ℤ)))
    (add_left_injective _) hmulXN g y, show mulXN y = 0 from hNy',
    DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- Every homologically thin knot grid diagram has `GH⁻(G; K) ≃ₗ[K[X]] K[X] × (K[X] / (X))^k`
for some `k : ℕ`. -/
theorem GridDiagram.IsKnot.IsHomologicallyThin.exists_unblockedHomology_equiv_quotient_X
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} {K : Type*} [Field K] [CharP K 2] {i : Fin n}
    (hthin : hG.IsHomologicallyThin K i) :
    let _ := hG.unblockedHomologyModule K
    ∃ k : ℕ, Nonempty (G.unblockedHomology K ≃ₗ[Polynomial K]
      Polynomial K × (Fin k → Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)})) :=
  (hG.torsionOrder_le_one_iff_exists_unblockedHomology_equiv_quotient_X K).mp
    hthin.torsionOrder_le_one

/-- **Homological `δ`-thinness at the grid-link level**: a knot grid link is homologically thin
over `K` if it is presented by a homologically thin knot grid diagram. -/
def GridLink.IsKnot.IsHomologicallyThin {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] : Prop :=
  ∃ (n : ℕ) (G : GridDiagram n) (hGL : G.toGridLink = L) (i : Fin n),
    ((GridLink.isKnot_toGridLink G).mp (hGL.symm ▸ hL)).IsHomologicallyThin K i

/-- Characterization of `GridLink.IsKnot.IsHomologicallyThin` via presenting knot grid diagrams. -/
theorem GridLink.IsKnot.isHomologicallyThin_def {L : GridLink} (hL : L.IsKnot)
    (K : Type*) [Field K] [CharP K 2] :
    hL.IsHomologicallyThin K ↔
      ∃ (n : ℕ) (G : GridDiagram n) (hG : G.IsKnot) (i : Fin n),
        G.toGridLink = L ∧ hG.IsHomologicallyThin K i :=
  ⟨fun ⟨n, G, hGL, i, h⟩ ↦ ⟨n, G, (GridLink.isKnot_toGridLink G).mp (hGL.symm ▸ hL), i, hGL, h⟩,
    fun ⟨n, G, _, i, hGL, h⟩ ↦ ⟨n, G, hGL, i, h⟩⟩

/-- Every homologically thin knot grid diagram presents a homologically thin knot grid link. -/
theorem GridDiagram.IsKnot.IsHomologicallyThin.toGridLink {n : ℕ} {G : GridDiagram n}
    {hG : G.IsKnot} {K : Type*} [Field K] [CharP K 2] {i : Fin n}
    (hthin : hG.IsHomologicallyThin K i) :
    ((GridLink.isKnot_toGridLink G).mpr hG).IsHomologicallyThin K :=
  ⟨n, G, rfl, i, hthin⟩

/-- Every homologically thin knot grid link has polynomial torsion order at most `1`. -/
theorem GridLink.IsKnot.IsHomologicallyThin.torsionOrder_le_one {L : GridLink} {hL : L.IsKnot}
    {K : Type*} [Field K] [CharP K 2] (hthin : hL.IsHomologicallyThin K) :
    hL.torsionOrder K ≤ 1 := by
  obtain ⟨n, G, hGL, i, hGthin⟩ := hthin
  rw [hL.torsionOrder_eq_of_toGridLink_eq _ _ hGL]; exact hGthin.torsionOrder_le_one

/-- Every knot grid with `totalDim(G-hat(G, i; K)) = 1` is homologically thin. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_of_totalDim_eq_one {n : ℕ} {G : GridDiagram n}
    (hG : G.IsKnot) (K : Type*) [Field K] [CharP K 2] (i : Fin n)
    (htot : Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries K i) = 1) :
    hG.IsHomologicallyThin K i := by
  obtain ⟨m₀, a₀, hP⟩ := (Bigraded.totalDim_eq_one_iff _).mp htot
  rw [hG.isHomologicallyThin_iff_support K i]
  refine ⟨m₀ - a₀, fun g hg ↦ ?_⟩
  rw [hP, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_apply] at hg
  split_ifs at hg with h
  · rw [← h]
  · exact (hg rfl).elim

/-- **Under standard Lean axioms, unknot witness**: every standard unknot grid `GridDiagram.unknot
n` is homologically
thin over every field `K` of characteristic two. -/
theorem GridDiagram.IsKnot.isHomologicallyThin_unknot (n : ℕ) (K : Type*) [Field K] [CharP K 2] :
    (GridDiagram.isKnot_unknot n).IsHomologicallyThin K 0 :=
  (GridDiagram.isKnot_unknot n).isHomologicallyThin_of_totalDim_eq_one K 0 (by
    rw [bigradedSimplyBlockedHomologyPoincareSeries_unknot, map_one])

/-- **Under standard Lean axioms, unknot grid-link witness**: `GridLink.unknot` is homologically
thin over every field
`K` of characteristic two. -/
theorem GridLink.IsKnot.isHomologicallyThin_unknot (K : Type*) [Field K] [CharP K 2] :
    GridLink.isKnot_unknot.IsHomologicallyThin K :=
  (GridLink.isKnot_unknot.isHomologicallyThin_def K).mpr
    ⟨2, GridDiagram.unknot 0, GridDiagram.isKnot_unknot 0, 0, GridDiagram.toGridLink_unknot 0,
      GridDiagram.IsKnot.isHomologicallyThin_unknot 0 K⟩

end BigradedLESAndThinness

/-! ### Part 2: `@[megatheorem_corollary]` unknot detection for torsion order and thin knots -/

section UnknotDetectionCorollaries

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **Torsion-order unknot detection**: for any knot grid diagram `G` presenting a smooth knot
`K : S¹ → S³` and any field `R` of characteristic two (in any universe), `hG.torsionOrder R = 0`
if and only if `K` is smoothly ambient isotopic to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem torsionOrder_eq_zero_iff_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    hG.torsionOrder R = 0 ↔ SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hG.torsionOrder_eq_torsionOrder_zmod_two R]
  let i0 : Fin n :=
    ⟨0, by have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega⟩
  rw [hG.torsionOrder_eq_zero_iff_totalDim_simplyBlocked_eq_one (ZMod 2) i0]
  constructor
  · intro htot
    obtain ⟨g, -, hdeg⟩ := ozsvathSzabo_knotGenus_detection hG i0 (ZMod 2) K hGK
    have hneg := hG.maxAlexanderDegree_swapMarkings_neg_of_totalDim_eq_one i0 htot hdeg
    obtain ⟨g', -, hdeg'⟩ :=
      ozsvathSzabo_knotGenus_detection (G.isKnot_swapMarkings.mpr hG) i0 (ZMod 2) K hGK.swapMarkings
    have hg0 : g = 0 := by
      have heq : (-(g : ℤ) : ℤ) = (g' : ℤ) := WithBot.coe_injective (hneg.symm.trans hdeg')
      omega
    rw [hg0, Nat.cast_zero] at hdeg
    exact (maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot i0 (ZMod 2) hGK).mp hdeg
  · intro hiso
    have hdeg0 :=
      (maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot i0 (ZMod 2) hGK).mpr hiso
    have hdeg0_swap :=
      (maxAlexanderDegree_eq_zero_iff_smoothAmbientIsotopic_unknot i0 (ZMod 2)
        hGK.swapMarkings).mpr hiso
    have hpos : ∀ a : ℤ, 0 < a →
        Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i0) a = 0 :=
      fun a ha ↦ Bigraded.alexanderDim_eq_zero_of_gt_maxAlexanderDegree
        (hdeg0 ▸ WithBot.coe_lt_coe.mpr ha)
    have hneg : ∀ a : ℤ, a < 0 →
        Bigraded.alexanderDim (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i0) a = 0 :=
      by
        simpa only [neg_zero] using hG.alexanderDim_simplyBlocked_eq_zero_of_neg_gt i0 (g := 0)
          fun b hb ↦ Bigraded.alexanderDim_eq_zero_of_gt_maxAlexanderDegree
            (hdeg0_swap ▸ WithBot.coe_lt_coe.mpr hb)
    have hfib : IsFiberedKnot (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (isFiberedKnot_iff_of_smoothAmbientIsotopic hiso).mpr isFiberedKnot_unknot
    have htop1 : Bigraded.topAlexanderDim
        (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i0) = 1 :=
      (ozsvathSzabo_ni_fiberedness_detection hG i0 (ZMod 2) K hGK).mp hfib
    have halex0 : Bigraded.alexanderDim
        (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i0) 0 = 1 := by
      rwa [Bigraded.topAlexanderDim_eq_alexanderDim_of_maxAlexanderDegree_eq hdeg0] at htop1
    rw [← Bigraded.sum_alexanderDim_eq_totalDim]
    have h0mem : (0 : ℤ) ∈
        (hG.bigradedSimplyBlockedHomologyPoincareSeries (ZMod 2) i0).coeff.support.image Prod.snd :=
      by
        obtain ⟨m, hm⟩ := (Bigraded.alexanderDim_pos_iff _ 0).mp
          (by rw [halex0]; exact Nat.zero_lt_one)
        exact Finset.mem_image.mpr ⟨(m, 0), Finsupp.mem_support_iff.mpr hm, rfl⟩
    rw [Finset.sum_eq_single (0 : ℤ) (fun a _ ha ↦ by
      rcases lt_or_gt_of_ne ha with hlt | hgt
      · exact hneg a hlt
      · exact hpos a hgt) (fun h ↦ (h h0mem).elim)]
    exact halex0

/-- **Total-rank unknot detection for `G-hat`**: for any knot grid diagram `G` presenting a smooth
knot `K : S¹ → S³`, any blocked column `i`, and any field `R` of characteristic two,
`totalDim(G-hat(G, i; R)) = 1` if and only if `K` is smoothly ambient isotopic to
`TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem totalDim_simplyBlocked_eq_one_iff_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) :
    Bigraded.totalDim (hG.bigradedSimplyBlockedHomologyPoincareSeries R i) = 1 ↔
      SmoothEmbedding.SmoothAmbientIsotopic K unknot :=
  (hG.torsionOrder_eq_zero_iff_totalDim_simplyBlocked_eq_one R i).symm.trans
    (torsionOrder_eq_zero_iff_smoothAmbientIsotopic_unknot R hGK)

/-- **Exact torsion order `1` for nontrivial knots with `t_R(G) ≤ 1`**: if `G` presents a
nontrivial smooth knot `K` and `hG.torsionOrder R ≤ 1`, then `hG.torsionOrder R = 1`. -/
@[megatheorem_corollary]
theorem torsionOrder_eq_one_of_le_one_of_not_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (hle : hG.torsionOrder R ≤ 1)
    (hK : ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    hG.torsionOrder R = 1 := by
  have hne : hG.torsionOrder R ≠ 0 :=
    fun h0 ↦ hK ((torsionOrder_eq_zero_iff_smoothAmbientIsotopic_unknot R hGK).mp h0)
  omega

/-- **Exact torsion order `1` for nontrivial homologically thin knots**: if `G` presents a
nontrivial smooth knot `K` and is homologically thin over `R`, then `hG.torsionOrder R = 1`. -/
@[megatheorem_corollary]
theorem torsionOrder_eq_one_of_isHomologicallyThin_of_not_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot} (i : Fin n)
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) (hthin : hG.IsHomologicallyThin R i)
    (hK : ¬ SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    hG.torsionOrder R = 1 :=
  torsionOrder_eq_one_of_le_one_of_not_smoothAmbientIsotopic_unknot R hGK
    hthin.torsionOrder_le_one hK

/-- **Unknot detection from the thin PID decomposition rank `k`**: if `G` presents `K` and
`GH⁻(G; R) ≃ₗ[R[X]] R[X] × (R[X] / (X))^k`, then `k = 0` if and only if `K` is smoothly ambient
isotopic to `TauCeti.unknot`. -/
@[megatheorem_corollary]
theorem thin_decomposition_index_eq_zero_iff_smoothAmbientIsotopic_unknot
    {n : ℕ} {G : GridDiagram n} {hG : G.IsKnot}
    (R : Type*) [Field R] [CharP R 2]
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hGK : GridDiagram.IsKnot.Presents hG K) {k : ℕ}
    (e : let _ := hG.unblockedHomologyModule R
      G.unblockedHomology R ≃ₗ[Polynomial R]
        Polynomial R × (Fin k → Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R)})) :
    k = 0 ↔ SmoothEmbedding.SmoothAmbientIsotopic K unknot := by
  let _ := hG.unblockedHomologyModule R
  let i0 : Fin n :=
    ⟨0, by have h2 := G.two_mul_componentCount_le; rw [G.isKnot_def.mp hG] at h2; omega⟩
  let e' : G.unblockedHomology R ≃ₗ[Polynomial R]
      Polynomial R ×
        (∀ _ : Fin k, Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ 1}) :=
    e.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
      (LinearEquiv.piCongrRight fun _ ↦ Submodule.quotEquivOfEq _ _ (by simp)))
  have hdim := hG.totalDim_bigradedSimplyBlockedHomologyPoincareSeries_eq R i0
    (m := fun _ ↦ 1) (fun _ ↦ le_rfl) e'
  rw [← totalDim_simplyBlocked_eq_one_iff_smoothAmbientIsotopic_unknot i0 R hGK, hdim]
  omega

end UnknotDetectionCorollaries

end TauCeti
