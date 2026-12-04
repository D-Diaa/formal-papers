module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FundamentalCycle
public import PaperLib.AlgebraicGeometry.HodgeStructure.HodgeLocus
public import PaperLib.AlgebraicTopology.PoincareDuality.ShriekPushforward.Umkehr
public import TauCeti.AlgebraicGeometry.Chow.Basic

import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# Cycle-Class Assignments, Cattani–Deligne–Kaplan Algebraicity, and Base Witnesses

This module defines abstract pure Hodge families, algebraic cycle-class assignments compatible (up
to orientation sign `±1`) with topological Poincaré duality along canonical reduced point-closure
subschemes, the Hodge–Tate pure Hodge family and its algebraicity theorem for
`PaperLib.AlgebraicGeometry.pureHodgeLocusOn`, and explicit base-case and negative-codimension
witnesses on `Spec PUnit`, `Spec ℂ`, and `Spec (ℂ × ℂ)` under standard Lean axioms.

## Main declarations

* **`PaperLib.AlgebraicGeometry.PureHodgeFamily`,
  `PaperLib.AlgebraicGeometry.CycleClassAssignment`,
  `PaperLib.AlgebraicGeometry.CycleClassAssignment.ratCycleClassMap`**: pure weight-`2p` Hodge
  families on smooth proper complex schemes and compatible cycle-class maps
  `Z_k(X) →+ H^{2p}(X^{an}; ℤ)`.
* **Hodge–Tate and base-case algebraicity witnesses**:
  `PaperLib.AlgebraicGeometry.hodgeTatePureHodgeFamily`,
  `PaperLib.AlgebraicGeometry.isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_hodgeTate`,
  `PaperLib.AlgebraicGeometry.isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_punit`,
  `PaperLib.AlgebraicGeometry.hasPureAlgebraicCodimension_spec_complex_univ`,
  `PaperLib.AlgebraicGeometry.isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_complex`,
  `PaperLib.AlgebraicGeometry.isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_prod_complex`,
  `PaperLib.AlgebraicGeometry.not_hasPureAlgebraicCodimension_spec_complex`, and
  `PaperLib.AlgebraicGeometry.not_hasPureAlgebraicCodimension_spec_prod_complex`.

## References

* E. H. Cattani, P. Deligne, and A. G. Kaplan, *On the locus of Hodge classes*,
  J. Amer. Math. Soc. (1995), DOI: 10.1090/s0894-0347-1995-1273413-2.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry II*, Cambridge University Press, 2003,
  DOI: 10.1017/cbo9780511615177.
* J. A. Carlson, S. J. Müller-Stach, and C. A. M. Peters, *Period Mappings and Period Domains*,
  Cambridge University Press, 2017, DOI: 10.1017/9781316995846.
* B. Bakker, B. Klingler, and J. Tsimerman, *Tame topology of arithmetic quotients and
  algebraicity of Hodge loci*, J. Amer. Math. Soc. (2020), DOI: 10.1090/jams/952.
-/

public section

namespace PaperLib

open CategoryTheory Opposite TopologicalSpace Topology
open _root_.AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry

/-! ### 1. Pure Hodge families and algebraic cycle-class assignments -/

section CycleAssignmentSection

/-- Type of assignments equipping every smooth proper complex scheme `X` and `p : ℕ` with a
pure weight-`2p` Hodge structure on `ℂ ⊗[ℤ] H^{2p}(X^{an}; ℤ)`. -/
abbrev PureHodgeFamily : Type 1 :=
  ∀ (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] (p : ℕ),
    TauCeti.Hodge.HodgeStructure (Scheme.analytificationIsBaseChangeC X (2 * p))
      ((2 * p : ℕ) : ℤ)

/-- An algebraic **cycle-class assignment** relative to a pure Hodge family `H`, sending
`k`-cycles on a smooth proper `n`-dimensional complex scheme (`k + p = n`) to pure integral
`(p, p)`-Hodge classes in `H^{2p}(X^{an}; ℤ)` and matching `TopologicalSpace.poincareDualClass`
up to sign `±1` on canonical reduced integral closed subschemes `V(I_{closure {x}})` whenever both
analytifications are `ℤ`-Poincaré duality spaces. -/
structure CycleClassAssignment (H : PureHodgeFamily) : Type 1 where
  /-- Cycle class homomorphism `Z_k(X) →+ H^{2p}(X^{an}; ℤ)` for `k + p = n`. -/
  cycleClassMap :
    ∀ (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
      [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
      (n k p : ℕ), k + p = n →
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ) →+
        Scheme.analytificationIntegralCohomology X (2 * p)
  /-- Every cycle class is a pure integral `(p, p)`-Hodge class with respect to `H`. -/
  isPureIntegralHodgeClass_cycleClassMap :
    ∀ (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
      [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
      (n k p : ℕ) (hkp : k + p = n)
      (Z : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ)),
      Scheme.IsPureIntegralHodgeClass X (H X p) (cycleClassMap X n k p hkp Z)
  /-- Compatibility (up to sign `±1`) with `TopologicalSpace.poincareDualClass` on canonical
  reduced integral closed subschemes `V(I_{closure {x}})`. -/
  poincareDual_ofIntegralSubscheme :
    ∀ (X : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
      [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
      (n k p : ℕ) (hkp : k + p = n) (x : X)
      (hx_mem : AlgebraicCycle.primeCycle x ∈
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ)),
      let I := _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {x}, isClosed_closure⟩
      let _ : _root_.AlgebraicGeometry.Scheme.Over I.subscheme (Spec (.of ℂ)) :=
        ⟨I.subschemeι ≫ (X ↘ Spec (.of ℂ))⟩
      let _ : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
      ∀ [TopologicalSpace.IsPoincareDualitySpace ℤ (2 * k) (I.subscheme.Analytification ℂ)]
        [TopologicalSpace.IsPoincareDualitySpace ℤ (2 * n) (X.Analytification ℂ)],
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          cycleClassMap X n k p hkp ⟨AlgebraicCycle.primeCycle x, hx_mem⟩ =
            ε • cast
              (by
                rw [Scheme.analytificationIntegralCohomology_def]
                exact congrArg
                  (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
                    ↥(@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
                      (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ)
                      (TopCat.of (X.Analytification ℂ)) (2 * p)))
                  (by
                    have h : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := fun L₁ L₂ ↦ by
                      cases L₁; cases L₂; congr; funext A B; exact Subsingleton.elim _ _
                    exact h _ _))
              (TopologicalSpace.poincareDualClass ℤ (2 * k) (2 * n)
                (Y := I.subscheme.Analytification ℂ) (M := X.Analytification ℂ)
                (I.subschemeι.analytificationContinuousMap (K := ℂ)) (m := 2 * p)
                (Nat.zero_add (2 * k)) (by omega))

/-- Rationalized cycle class map `Z_k(X) →+ ℚ ⊗[ℤ] H^{2p}(X^{an}; ℤ)`. -/
noncomputable def CycleClassAssignment.ratCycleClassMap {H : PureHodgeFamily}
    (C : CycleClassAssignment H) (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n) :
    TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ) →+
      ℚ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p) :=
  (Scheme.analytificationCohomologyToRat X (2 * p)).toAddMonoidHom.comp
    (C.cycleClassMap X n k p hkp)

/-- Definitional unfolding of `CycleClassAssignment.ratCycleClassMap`. -/
theorem CycleClassAssignment.ratCycleClassMap_def {H : PureHodgeFamily}
    (C : CycleClassAssignment H) (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n) :
    C.ratCycleClassMap X n k p hkp =
      (Scheme.analytificationCohomologyToRat X (2 * p)).toAddMonoidHom.comp
        (C.cycleClassMap X n k p hkp) := by
  rfl

/-- Application formula for `CycleClassAssignment.ratCycleClassMap`. -/
theorem CycleClassAssignment.ratCycleClassMap_apply {H : PureHodgeFamily}
    (C : CycleClassAssignment H) (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n)
    (Z : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ)) :
    C.ratCycleClassMap X n k p hkp Z =
      Scheme.analytificationCohomologyToRat X (2 * p) (C.cycleClassMap X n k p hkp Z) := by
  rfl

/-- Every rationalized cycle class is a pure rational `(p, p)`-Hodge class. -/
theorem CycleClassAssignment.isPureRationalHodgeClass_ratCycleClassMap {H : PureHodgeFamily}
    (C : CycleClassAssignment H) (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n)
    (Z : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ)) :
    Scheme.IsPureRationalHodgeClass X (H X p) (C.ratCycleClassMap X n k p hkp Z) :=
  (C.isPureIntegralHodgeClass_cycleClassMap X n k p hkp Z).toRat

/-- Under `CycleClassAssignment`, the topological Poincaré dual class of the canonical reduced
integral closed subscheme `V(I_{closure {x}})` is a pure rational `(p, p)`-Hodge class after
rationalization. -/
theorem CycleClassAssignment.isPureRationalHodgeClass_poincareDualClass {H : PureHodgeFamily}
    (C : CycleClassAssignment H) (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n) (x : X)
    (hx_mem : AlgebraicCycle.primeCycle x ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (k : ℤ)) :
    let I := _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {x}, isClosed_closure⟩
    let _ : _root_.AlgebraicGeometry.Scheme.Over I.subscheme (Spec (.of ℂ)) :=
      ⟨I.subschemeι ≫ (X ↘ Spec (.of ℂ))⟩
    let _ : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    ∀ [TopologicalSpace.IsPoincareDualitySpace ℤ (2 * k) (I.subscheme.Analytification ℂ)]
      [TopologicalSpace.IsPoincareDualitySpace ℤ (2 * n) (X.Analytification ℂ)],
      Scheme.IsPureRationalHodgeClass X (H X p)
        (Scheme.analytificationCohomologyToRat X (2 * p)
          (cast
            (by
              rw [Scheme.analytificationIntegralCohomology_def]
              exact congrArg
                (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
                  ↥(@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
                    (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ)
                    (TopCat.of (X.Analytification ℂ)) (2 * p)))
                (by
                  have h : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := fun L₁ L₂ ↦ by
                    cases L₁; cases L₂; congr; funext A B; exact Subsingleton.elim _ _
                  exact h _ _))
            (TopologicalSpace.poincareDualClass ℤ (2 * k) (2 * n)
              (Y := I.subscheme.Analytification ℂ) (M := X.Analytification ℂ)
              (I.subschemeι.analytificationContinuousMap (K := ℂ)) (m := 2 * p)
              (Nat.zero_add (2 * k)) (by omega)))) := by
  intro I _ _ _ _
  obtain ⟨ε, hε, hpd⟩ := C.poincareDual_ofIntegralSubscheme X n k p hkp x hx_mem
  have hrat := C.isPureRationalHodgeClass_ratCycleClassMap X n k p hkp
    ⟨AlgebraicCycle.primeCycle x, hx_mem⟩
  rw [CycleClassAssignment.ratCycleClassMap_apply, hpd, map_zsmul] at hrat
  rcases hε with rfl | rfl
  · rwa [one_zsmul] at hrat
  · rw [← Int.cast_smul_eq_zsmul ℚ] at hrat
    have hsmul := Scheme.isPureRationalHodgeClass_smul (-1 : ℚ) hrat
    simpa [smul_smul] using hsmul

end CycleAssignmentSection

/-! ### 2. Base-case and non-vacuity witnesses under standard Lean axioms -/

section Witnesses

/-- Under standard Lean axioms, the canonical Hodge–Tate pure weight-`2p` Hodge family placing
the entire cohomology in bidegree `(p, p)` (`F^q = ⊤` for `q ≤ p` and `F^q = ⊥` for `q > p`). -/
noncomputable def hodgeTatePureHodgeFamily : PureHodgeFamily :=
  fun X _ _ _ p ↦
    let Vℂ := ℂ ⊗[ℤ] Scheme.analytificationIntegralCohomology X (2 * p)
    { F := fun q ↦ if q ≤ (p : ℤ) then (⊤ : Submodule ℂ Vℂ) else ⊥
      F_antitone := fun q₁ q₂ hq ↦ by
        dsimp only
        split_ifs with h2 h1
        · exact le_rfl
        · omega
        · exact bot_le
        · exact le_rfl
      F_top := ⟨(p : ℤ), by simp⟩
      opposed := fun q ↦ by
        by_cases hq : q ≤ (p : ℤ)
        · have hopp : ¬ ((2 * p : ℕ) : ℤ) + 1 - q ≤ (p : ℤ) := by omega
          have hl : (if q ≤ (p : ℤ) then (⊤ : Submodule ℂ Vℂ) else ⊥) = ⊤ :=
            ite_eq_left_iff.mpr fun h ↦ absurd hq h
          have hr : (if ((2 * p : ℕ) : ℤ) + 1 - q ≤ (p : ℤ) then (⊤ : Submodule ℂ Vℂ) else ⊥) =
              ⊥ :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hopp
          rw [hl, hr, Submodule.map_bot]
          exact isCompl_top_bot
        · have hopp : ((2 * p : ℕ) : ℤ) + 1 - q ≤ (p : ℤ) := by omega
          have hl : (if q ≤ (p : ℤ) then (⊤ : Submodule ℂ Vℂ) else ⊥) = ⊥ :=
            ite_eq_right_iff.mpr fun h ↦ absurd h hq
          have hr : (if ((2 * p : ℕ) : ℤ) + 1 - q ≤ (p : ℤ) then (⊤ : Submodule ℂ Vℂ) else ⊥) =
              ⊤ :=
            ite_eq_left_iff.mpr fun h ↦ absurd hopp h
          rw [hl, hr]
          simpa using (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ Vℂ) ⊤) }

/-- Definitional unfolding of `hodgeTatePureHodgeFamily` on Hodge filtration pieces `F q`. -/
@[simp]
theorem hodgeTatePureHodgeFamily_apply_F (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] (p : ℕ) (q : ℤ) :
    (hodgeTatePureHodgeFamily X p).F q = if q ≤ (p : ℤ) then ⊤ else ⊥ := by
  rfl

/-- Definitional unfolding of `hodgeTatePureHodgeFamily`. -/
theorem hodgeTatePureHodgeFamily_def :
    hodgeTatePureHodgeFamily =
      fun X [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))]
        [IsProper (X ↘ Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))] p ↦
        hodgeTatePureHodgeFamily X p := by
  rfl

private noncomputable def hodgeTatePointPD (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] (n k p : ℕ) (hkp : k + p = n)
    (x : X) : Scheme.analytificationIntegralCohomology X (2 * p) := by
  classical
  let I := _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {x}, isClosed_closure⟩
  let _ : _root_.AlgebraicGeometry.Scheme.Over I.subscheme (Spec (.of ℂ)) :=
    ⟨I.subschemeι ≫ (X ↘ Spec (.of ℂ))⟩
  let _ : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  exact if hPD : TopologicalSpace.IsPoincareDualitySpace ℤ (2 * k)
      (I.subscheme.Analytification ℂ) ∧
    TopologicalSpace.IsPoincareDualitySpace ℤ (2 * n) (X.Analytification ℂ) then
    have : TopologicalSpace.IsPoincareDualitySpace ℤ (2 * k) (I.subscheme.Analytification ℂ) :=
      hPD.1
    have : TopologicalSpace.IsPoincareDualitySpace ℤ (2 * n) (X.Analytification ℂ) := hPD.2
    cast
      (by
        rw [Scheme.analytificationIntegralCohomology_def]
        exact congrArg
          (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
            ↥(@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
              (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ)
              (TopCat.of (X.Analytification ℂ)) (2 * p)))
          (by
            have h : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := fun L₁ L₂ ↦ by
              cases L₁; cases L₂; congr; funext A B; exact Subsingleton.elim _ _
            exact h _ _))
      (TopologicalSpace.poincareDualClass ℤ (2 * k) (2 * n)
        (Y := I.subscheme.Analytification ℂ) (M := X.Analytification ℂ)
        (I.subschemeι.analytificationContinuousMap (K := ℂ)) (m := 2 * p)
        (Nat.zero_add (2 * k)) (by omega))
  else 0

private noncomputable def hodgeTateCycleSum (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n) (c : AlgebraicCycle X ℤ) :
    Scheme.analytificationIntegralCohomology X (2 * p) :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
  ∑ x ∈ (Function.locallyFinsupp.finite_support c).toFinset,
    (c x) • hodgeTatePointPD X n k p hkp x

private lemma hodgeTateCycleSum_eq_sum_of_subset (X : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over X (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    (n k p : ℕ) (hkp : k + p = n) (c : AlgebraicCycle X ℤ) (S : Finset X)
    (hS : c.support ⊆ (S : Set X)) :
    hodgeTateCycleSum X n k p hkp c = ∑ x ∈ S, (c x) • hodgeTatePointPD X n k p hkp x := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
  refine Finset.sum_subset (fun x hx ↦ hS (by simpa using hx)) fun x _ hx ↦ ?_
  have hc0 : c x = 0 := by
    by_contra hne
    exact hx (by simpa [Function.mem_support] using hne)
  rw [hc0, zero_zsmul]

private noncomputable def hodgeTateCycleClassAssignment :
    CycleClassAssignment hodgeTatePureHodgeFamily where
  cycleClassMap X _ _ _ n k p hkp :=
    { toFun := fun Z ↦ hodgeTateCycleSum X n k p hkp Z.1
      map_zero' := by
        rw [hodgeTateCycleSum_eq_sum_of_subset X n k p hkp _ ∅ (fun x hx ↦ by
          simp [Function.mem_support] at hx)]
        simp
      map_add' := fun Z₁ Z₂ ↦ by
        classical
        have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
        let S : Finset X := (Function.locallyFinsupp.finite_support Z₁.1).toFinset ∪
          (Function.locallyFinsupp.finite_support Z₂.1).toFinset
        have h1 : Z₁.1.support ⊆ (S : Set X) := fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_union_left _ (by simpa using hx))
        have h2 : Z₂.1.support ⊆ (S : Set X) := fun x hx ↦
          Finset.mem_coe.mpr (Finset.mem_union_right _ (by simpa using hx))
        have h12 : (Z₁ + Z₂).1.support ⊆ (S : Set X) := fun x hx ↦ by
          simp only [Function.mem_support, AddSubgroup.coe_add,
            Function.locallyFinsuppWithin.coe_add, Pi.add_apply, ne_eq] at hx
          by_cases hx1 : Z₁.1 x = 0
          · rw [hx1, zero_add] at hx; exact h2 hx
          · exact h1 hx1
        rw [hodgeTateCycleSum_eq_sum_of_subset X n k p hkp _ S h12,
          hodgeTateCycleSum_eq_sum_of_subset X n k p hkp _ S h1,
          hodgeTateCycleSum_eq_sum_of_subset X n k p hkp _ S h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact add_zsmul (hodgeTatePointPD X n k p hkp x) (Z₁.1 x) (Z₂.1 x) }
  isPureIntegralHodgeClass_cycleClassMap X _ _ _ n k p hkp Z := by
    rw [Scheme.isPureIntegralHodgeClass_iff_mem_F, hodgeTatePureHodgeFamily_apply_F]
    simp only [le_refl, ↓reduceIte, Submodule.mem_top]
  poincareDual_ofIntegralSubscheme X _ _ _ n k p hkp x hx_mem := by
    intro I _ _ _ _
    refine ⟨1, Or.inl rfl, ?_⟩
    change hodgeTateCycleSum X n k p hkp (AlgebraicCycle.primeCycle x) = _
    rw [hodgeTateCycleSum_eq_sum_of_subset X n k p hkp (AlgebraicCycle.primeCycle x) {x}
        (by rw [AlgebraicCycle.support_primeCycle, Finset.coe_singleton]),
      Finset.sum_singleton, AlgebraicCycle.primeCycle_apply_self, one_zsmul, one_zsmul]
    dsimp only [hodgeTatePointPD]
    split_ifs with hPD
    · rfl
    · exact absurd ⟨inferInstance, inferInstance⟩ hPD

private theorem witness_cycleClassAssignment_hodgeTate :
    ∃ (C : CycleClassAssignment hodgeTatePureHodgeFamily)
      (hx : AlgebraicCycle.primeCycle (default : Spec (.of ℂ)) ∈
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension (Spec (.of ℂ)) (0 : ℤ)),
      have : IsProper (Spec (.of ℂ) ↘ Spec (.of ℂ)) := by
        have h : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
          simp [specOverSpec_over]
        rw [h]; infer_instance
      have : Smooth (Spec (.of ℂ) ↘ Spec (.of ℂ)) := by
        have h : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by
          simp [specOverSpec_over]
        rw [h]; infer_instance
      C.cycleClassMap (Spec (.of ℂ)) 0 0 0 rfl
        ⟨AlgebraicCycle.primeCycle default, hx⟩ ≠ 0 := by
  let x : Spec (.of ℂ) := default
  have hx : AlgebraicCycle.primeCycle x ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension (Spec (.of ℂ)) (0 : ℤ) := by
    rw [AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff,
      TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
    exact ⟨0, Order.height_eq_zero.mpr
      (isMin_iff_forall_not_lt.mpr fun y hy ↦ hy.ne (Subsingleton.elim y x)), rfl⟩
  have hProper : IsProper (Spec (.of ℂ) ↘ Spec (.of ℂ)) := by
    have h : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by simp [specOverSpec_over]
    rw [h]; infer_instance
  have hSmooth : Smooth (Spec (.of ℂ) ↘ Spec (.of ℂ)) := by
    have h : (Spec (.of ℂ) ↘ Spec (.of ℂ)) = 𝟙 (Spec (.of ℂ)) := by simp [specOverSpec_over]
    rw [h]; infer_instance
  refine ⟨hodgeTateCycleClassAssignment, hx, ?_⟩
  intro _ _ hzero
  let I := _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
    ⟨closure {x}, isClosed_closure⟩
  let _ : _root_.AlgebraicGeometry.Scheme.Over I.subscheme (Spec (.of ℂ)) :=
    ⟨I.subschemeι ≫ (Spec (.of ℂ) ↘ Spec (.of ℂ))⟩
  let _ : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have hclosed : ({ carrier := closure {x}, isClosed' := isClosed_closure } :
      TopologicalSpace.Closeds (Spec (.of ℂ))) = ⊤ :=
    TopologicalSpace.Closeds.ext (Set.eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y x]
      exact subset_closure (Set.mem_singleton x))
  have hI : I = ⊥ := by
    change _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {x}, isClosed_closure⟩ = ⊥
    rw [hclosed, _root_.AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_top,
      _root_.AlgebraicGeometry.Scheme.nilradical_eq_bot]
  have hiso : IsIso I.subschemeι := by rw [hI]; infer_instance
  let e : I.subscheme ≅ Spec (.of ℂ) := asIso I.subschemeι
  have : e.hom.IsOver (Spec (.of ℂ)) := inferInstanceAs (I.subschemeι.IsOver (Spec (.of ℂ)))
  let he : I.subscheme.Analytification ℂ ≃ₜ (Spec (.of ℂ)).Analytification ℂ :=
    _root_.AlgebraicGeometry.Scheme.Iso.analytificationHomeomorph e
  let hX_punit : (Spec (.of ℂ)).Analytification ℂ ≃ₜ PUnit.{1} :=
    { toEquiv := ⟨fun _ ↦ PUnit.unit, fun _ ↦ default, fun y ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  have hPD_X : TopologicalSpace.IsPoincareDualitySpace ℤ 0
      ((Spec (.of ℂ)).Analytification ℂ) :=
    (TopologicalSpace.Homeomorph.isPoincareDualitySpace_iff hX_punit).mpr
      (TopologicalSpace.isPoincareDualitySpace_punit ℤ)
  have hPD_I : TopologicalSpace.IsPoincareDualitySpace ℤ 0 (I.subscheme.Analytification ℂ) :=
    (TopologicalSpace.Homeomorph.isPoincareDualitySpace_iff he).mpr hPD_X
  obtain ⟨ε, hε, hpd⟩ := hodgeTateCycleClassAssignment.poincareDual_ofIntegralSubscheme
    (Spec (.of ℂ)) 0 0 0 rfl x hx
  rw [hzero] at hpd
  have hne : TopologicalSpace.poincareDualClass ℤ 0 0
      (I.subschemeι.analytificationContinuousMap (K := ℂ)) (Nat.zero_add 0) (Nat.zero_add 0) ≠
      0 := by
    intro hpd0
    let Y_top := TopCat.of (I.subscheme.Analytification ℂ)
    have huniq_I : Unique (I.subscheme.Analytification ℂ) :=
      { default := he.symm default
        uniq := fun z ↦ he.injective (Subsingleton.elim _ _) }
    have hback :=
      congrArg
        (TopologicalSpace.poincareShriek ℤ 0 0
          (⟨he.symm, he.symm.continuous⟩ :
            C((Spec (.of ℂ)).Analytification ℂ, I.subscheme.Analytification ℂ))
          (Nat.zero_add 0) (Nat.zero_add 0))
        hpd0
    rw [map_zero, TopologicalSpace.poincareDualClass_def,
      ← TopologicalSpace.poincareShriek_comp_apply] at hback
    have hcomp :
        (⟨he.symm, he.symm.continuous⟩ :
          C((Spec (.of ℂ)).Analytification ℂ, I.subscheme.Analytification ℂ)).comp
          (I.subschemeι.analytificationContinuousMap (K := ℂ)) =
        ContinuousMap.id (I.subscheme.Analytification ℂ) :=
      ContinuousMap.ext fun z ↦ (huniq_I.uniq _).trans (huniq_I.uniq z).symm
    rw [hcomp, TopologicalSpace.poincareShriek_id, LinearMap.id_apply] at hback
    have hunit :
        ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)),
          ((@TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _
              (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ) Y_top).homologyπ 0
            (@TopCat.constSingularCocycle (ModuleCat.{0} ℤ) _ _ _
              (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) Y_top ℤ _ L (𝟙 (ModuleCat.of ℤ ℤ))) :
            @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
              (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ) Y_top 0) ≠ 0 := by
      intro L h0
      have h1 := congrArg
        (fun α : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ) Y_top 0 ↦
          (@TauCeti.singularCohomologyPointZeroIso (ModuleCat.{0} ℤ) _ _ _
            (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ ℤ) Y_top huniq_I).hom α 1)
        h0
      rw [TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle, map_zero] at h1
      simp at h1
    exact hunit _ hback
  have h0' := congrArg (fun z ↦ (ε : ℤ) • z) hpd.symm
  rw [smul_smul, show ε * ε = 1 from by rcases hε with rfl | rfl <;> norm_num, one_zsmul,
    smul_zero] at h0'
  exact hne ((cast_eq _ _).symm.trans h0')

/-- **General Hodge–Tate algebraicity theorem**: for every smooth proper family `π : Y ⟶ S` over
a locally finite-type quasi-compact `ℂ`-scheme `S`, every `p : ℕ`, every open `U ⊆ S^{an}`, and
every rational cohomology section `σ` on `π⁻¹(U)`, the Hodge locus with respect to
`hodgeTatePureHodgeFamily` equals `U` and is locally an algebraic analytic subset of `S` on `U`. -/
theorem isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_hodgeTate
    (Y S : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    (π : Y ⟶ S) [π.IsOver (Spec (.of ℂ))] [Smooth π] [IsProper π]
    (p : ℕ) (U : Set (S.Analytification ℂ)) (hU : IsOpen U)
    (σ : FiberPreimageRatCohomology π U (2 * p)) :
    IsLocallyAlgebraicAnalyticSubset S U
      (pureHodgeLocusOn π
        (fun t ↦
          have := Scheme.isProper_fiber π t
          have := Scheme.smooth_fiber π t
          hodgeTatePureHodgeFamily (Limits.pullback π t.hom) p)
        U σ) := by
  have hlocus :
      pureHodgeLocusOn π
        (fun t ↦
          have := Scheme.isProper_fiber π t
          have := Scheme.smooth_fiber π t
          hodgeTatePureHodgeFamily (Limits.pullback π t.hom) p)
        U σ = U := by
    ext t
    simp only [mem_pureHodgeLocusOn_iff, Scheme.isPureRationalHodgeClass_iff_mem_F,
      hodgeTatePureHodgeFamily_apply_F, le_refl, ↓reduceIte, Submodule.mem_top]
    exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, trivial⟩⟩
  rw [hlocus, isLocallyAlgebraicAnalyticSubset_iff]
  intro t ht
  refine ⟨U, hU, ht, Set.Subset.rfl, S, inferInstance, inferInstance, inferInstance, 𝟙 S,
    inferInstance, inferInstance, ?_⟩
  ext s
  simp only [Set.mem_inter_iff, Set.mem_range, Scheme.Hom.analytificationContinuousMap_id,
    ContinuousMap.id_apply, exists_eq, true_and, and_self]

/-- **Empty base witness (`Spec PUnit`)**: every smooth proper family over `Spec PUnit` has a
locally algebraic Hodge locus under standard Lean axioms. -/
theorem isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_punit (H : PureHodgeFamily)
    (Y : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (π : Y ⟶ Spec (.of PUnit)) [π.IsOver (Spec (.of ℂ))] [Smooth π] [IsProper π]
    (p : ℕ) (U : Set ((Spec (.of PUnit)).Analytification ℂ))
    (σ : FiberPreimageRatCohomology π U (2 * p)) :
    IsLocallyAlgebraicAnalyticSubset (Spec (.of PUnit)) U
      (pureHodgeLocusOn π
        (fun t ↦
          have := Scheme.isProper_fiber π t
          have := Scheme.smooth_fiber π t
          H (Limits.pullback π t.hom) p)
        U σ) := by
  rw [isLocallyAlgebraicAnalyticSubset_iff]
  intro t _
  exact False.elim (isEmptyElim t.toScheme)

private lemma nonempty_unique_spec_complex_carrier :
    Nonempty (Unique (Spec (.of ℂ)).carrier) :=
  ⟨⟨⟨IsLocalRing.closedPoint ℂ⟩, fun p ↦ Subsingleton.elim p _⟩⟩

/-- **Singleton base witness (`Spec ℂ`)**: `Set.univ` has pure algebraic codimension `0` on
`Spec ℂ`. -/
theorem hasPureAlgebraicCodimension_spec_complex_univ :
    HasPureAlgebraicCodimension (Spec (.of ℂ)) 0 0 Set.univ := by
  obtain ⟨huniq⟩ := nonempty_unique_spec_complex_carrier
  have : Unique (Spec (.of ℂ)).carrier := huniq
  have : DiscreteTopology (Spec (.of ℂ)).carrier := inferInstance
  exact hasPureAlgebraicCodimension_self_of_isPureDimensional (Spec (.of ℂ))
    (TauCeti.isPureDimensional_zero_of_discreteTopology _)

/-- **Singleton base witness (`Spec ℂ`)**: every smooth proper family over `Spec ℂ` has a locally
algebraic Hodge locus under standard Lean axioms. -/
theorem isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_complex (H : PureHodgeFamily)
    (Y : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (π : Y ⟶ Spec (.of ℂ)) [π.IsOver (Spec (.of ℂ))] [Smooth π] [IsProper π]
    (p : ℕ) (U : Set ((Spec (.of ℂ)).Analytification ℂ))
    (σ : FiberPreimageRatCohomology π U (2 * p)) :
    IsLocallyAlgebraicAnalyticSubset (Spec (.of ℂ)) U
      (pureHodgeLocusOn π
        (fun t ↦
          have := Scheme.isProper_fiber π t
          have := Scheme.smooth_fiber π t
          H (Limits.pullback π t.hom) p)
        U σ) := by
  have hU : IsOpen U := isOpen_discrete U
  let Z := pureHodgeLocusOn π (fun t ↦
    have := Scheme.isProper_fiber π t
    have := Scheme.smooth_fiber π t
    H (Limits.pullback π t.hom) p) U σ
  have hZU : Z ⊆ U := pureHodgeLocusOn_subset π _ U σ
  change IsLocallyAlgebraicAnalyticSubset (Spec (.of ℂ)) U Z
  refine isLocallyAlgebraicAnalyticSubset_of_hasLocalPureAlgebraicCodimension
    (M := 0) (c := 0) hU hZU ?_
  by_cases hZ : Z.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hZ
    have hUuniv : U = Set.univ := by ext x; simp [Subsingleton.elim x t₀, hZU ht₀]
    have hZuniv : Z = Set.univ := by ext x; simp [Subsingleton.elim x t₀, ht₀]
    rw [hUuniv, hZuniv, hasLocalPureAlgebraicCodimension_univ_iff]
    exact hasPureAlgebraicCodimension_spec_complex_univ
  · rw [Set.not_nonempty_iff_eq_empty] at hZ
    rw [hZ]
    exact hasLocalPureAlgebraicCodimension_empty (Spec (.of ℂ)) (le_refl 0) U

private lemma prodComplex_idempotent_eq (φ : ℂ × ℂ →ₐ[ℂ] ℂ) :
    φ (1, 0) = 1 ∨ φ (1, 0) = 0 := by
  have hsum : ((1, 0) : ℂ × ℂ) + (0, 1) = 1 := by ext <;> simp
  have h01 : φ (0, 1) = 1 - φ (1, 0) := by
    have h1 := congrArg φ hsum
    rw [map_add, map_one] at h1
    linear_combination h1
  have hidem : φ (1, 0) * (1 - φ (1, 0)) = 0 := by
    have h : φ (((1, 0) : ℂ × ℂ) * (0, 1)) = 0 := by
      rw [show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp, map_zero]
    rwa [map_mul, h01] at h
  rcases mul_eq_zero.mp hidem with h10 | h01'
  · exact Or.inr h10
  · exact Or.inl (sub_eq_zero.mp h01').symm

private noncomputable def specProdComplexFstHom : Spec (.of ℂ) ⟶ Spec (.of (ℂ × ℂ)) :=
  Spec.map (CommRingCat.ofHom (RingHom.fst ℂ ℂ))

private noncomputable def specProdComplexSndHom : Spec (.of ℂ) ⟶ Spec (.of (ℂ × ℂ)) :=
  Spec.map (CommRingCat.ofHom (RingHom.snd ℂ ℂ))

private lemma isOver_specProdComplexFstHom : specProdComplexFstHom.IsOver (Spec (.of ℂ)) where
  comp_over := by
    change Spec.map (CommRingCat.ofHom (RingHom.fst ℂ ℂ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ))) =
      Spec (.of ℂ) ↘ Spec (.of ℂ)
    rw [← Spec.map_comp, specOverSpec_over]
    congr 1

private lemma isOver_specProdComplexSndHom : specProdComplexSndHom.IsOver (Spec (.of ℂ)) where
  comp_over := by
    change Spec.map (CommRingCat.ofHom (RingHom.snd ℂ ℂ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ))) =
      Spec (.of ℂ) ↘ Spec (.of ℂ)
    rw [← Spec.map_comp, specOverSpec_over]
    congr 1

private lemma isClosedImmersion_specProdComplexFstHom :
    IsClosedImmersion specProdComplexFstHom :=
  IsClosedImmersion.spec_of_surjective _ Prod.fst_surjective

private lemma isClosedImmersion_specProdComplexSndHom :
    IsClosedImmersion specProdComplexSndHom :=
  IsClosedImmersion.spec_of_surjective _ Prod.snd_surjective

private lemma prodComplex_point_mem_range (t : (Spec (.of (ℂ × ℂ))).Analytification ℂ) :
    have := isOver_specProdComplexFstHom
    have := isOver_specProdComplexSndHom
    t ∈ Set.range (specProdComplexFstHom.analytificationContinuousMap (K := ℂ)) ∨
      t ∈ Set.range (specProdComplexSndHom.analytificationContinuousMap (K := ℂ)) := by
  have := isOver_specProdComplexFstHom
  have := isOver_specProdComplexSndHom
  have eval_pt (g : Spec (.of ℂ) ⟶ Spec (.of (ℂ × ℂ))) [g.IsOver (Spec (.of ℂ))]
      (φ : CommRingCat.of (ℂ × ℂ) ⟶ CommRingCat.of ℂ) (hg : g = Spec.map φ) (x : ℂ × ℂ) :
      Spec.analytificationEquivAlgHom (g.analytificationMap (K := ℂ) default) x = φ x := by
    have h1 : (g.analytificationMap (K := ℂ) default).evalTop
        ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (ℂ × ℂ))).inv x) =
        Spec.analytificationEquivAlgHom (g.analytificationMap (K := ℂ) default) x := by
      rw [Spec.analytificationEquivAlgHom_apply]
    rw [← h1, _root_.AlgebraicGeometry.Scheme.Hom.evalTop_analytificationMap,
      _root_.AlgebraicGeometry.Scheme.Analytification.evalTop_apply]
    change (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).hom
      ((default : (Spec (.of ℂ)).Analytification ℂ).hom.appTop
        (g.appTop ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (ℂ × ℂ))).inv x))) = φ x
    have hdef : (default : (Spec (.of ℂ)).Analytification ℂ).hom = 𝟙 (Spec (.of ℂ)) := rfl
    rw [hdef, _root_.AlgebraicGeometry.Scheme.Hom.id_appTop, CategoryTheory.id_apply, hg]
    have hnat : ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (ℂ × ℂ))).inv ≫
          (Spec.map φ).appTop) x =
        (φ ≫ (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv) x :=
      congrArg (fun f : CommRingCat.of (ℂ × ℂ) ⟶ _ ↦ f x)
        (_root_.AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality φ).symm
    change (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).hom
        (((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of (ℂ × ℂ))).inv ≫
          (Spec.map φ).appTop) x) = φ x
    rw [hnat]
    change ((_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (.of ℂ)).hom) (φ x) = φ x
    rw [Iso.inv_hom_id]
    rfl
  rcases prodComplex_idempotent_eq (Spec.analytificationEquivAlgHom t) with h1 | h0
  · left
    refine ⟨default, Spec.analytificationEquivAlgHom.injective ?_⟩
    ext x
    rw [_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap_apply,
      eval_pt specProdComplexFstHom _ rfl x]
    have h01 : Spec.analytificationEquivAlgHom t (0, 1) = 0 := by
      have hs := congrArg (Spec.analytificationEquivAlgHom t)
        (show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp)
      rw [map_add, map_one, h1] at hs; linear_combination hs
    have hx : x = algebraMap ℂ (ℂ × ℂ) x.1 + algebraMap ℂ (ℂ × ℂ) (x.2 - x.1) * (0, 1) := by
      ext <;> simp
    conv_rhs => rw [hx, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, h01, mul_zero,
      add_zero]
    rfl
  · right
    refine ⟨default, Spec.analytificationEquivAlgHom.injective ?_⟩
    ext x
    rw [_root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap_apply,
      eval_pt specProdComplexSndHom _ rfl x]
    have hx : x = algebraMap ℂ (ℂ × ℂ) x.2 + algebraMap ℂ (ℂ × ℂ) (x.1 - x.2) * (1, 0) := by
      ext <;> simp
    conv_rhs => rw [hx, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, h0, mul_zero,
      add_zero]
    rfl

private lemma finite_t1_discrete_spec_prod_complex :
    DiscreteTopology ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := by
  have := isOver_specProdComplexFstHom
  have := isOver_specProdComplexSndHom
  let f : Bool → (Spec (.of (ℂ × ℂ))).Analytification ℂ := fun b ↦
    if b then specProdComplexFstHom.analytificationMap (K := ℂ) default
    else specProdComplexSndHom.analytificationMap (K := ℂ) default
  have hsurj : Function.Surjective f := fun t ↦ by
    rcases prodComplex_point_mem_range t with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact ⟨true, by simpa [f, Subsingleton.elim q default] using hq⟩
    · exact ⟨false, by simpa [f, Subsingleton.elim q default] using hq⟩
  have : Finite ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := Finite.of_surjective f hsurj
  have : T1Space ((Spec (.of (ℂ × ℂ))).Analytification ℂ) :=
    (Spec.isEmbedding_analytificationEquivAlgHom (K := ℂ) (A := ℂ × ℂ)).t1Space
  exact discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    isClosed_compl_iff.mp (Set.toFinite ({x}ᶜ)).isClosed

private lemma discrete_spec_prod_complex_carrier :
    DiscreteTopology (Spec (.of (ℂ × ℂ))).carrier := by
  let p₁ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.fst ℂ ℂ),
    RingHom.ker_isPrime (RingHom.fst ℂ ℂ)⟩
  let p₂ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.snd ℂ ℂ),
    RingHom.ker_isPrime (RingHom.snd ℂ ℂ)⟩
  have hmem (p : PrimeSpectrum (ℂ × ℂ)) : p = p₁ ∨ p = p₂ := by
    have hmul : ((1, 0) : ℂ × ℂ) * (0, 1) ∈ p.asIdeal := by
      rw [show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp]; exact p.asIdeal.zero_mem
    rcases p.isPrime.mem_or_mem hmul with h10 | h01
    · right; apply PrimeSpectrum.ext; refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [RingHom.mem_ker, RingHom.coe_snd]; by_contra hx2
        have hunit : ((0, 1) : ℂ × ℂ) ∈ p.asIdeal := by
          have h := p.asIdeal.mul_mem_left ((0, x.2⁻¹) : ℂ × ℂ)
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_right x h10) (p.asIdeal.mul_mem_left (0, 1) hx))
          rwa [show ((0, x.2⁻¹) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) = (0, 1) by
            ext <;> simp [inv_mul_cancel₀ hx2]] at h
        exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa [show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp] using
            p.asIdeal.add_mem h10 hunit))
      · rw [RingHom.mem_ker, RingHom.coe_snd] at hx
        rw [show x = (x.1, 0) * (1, 0) by ext <;> simp [hx]]
        exact p.asIdeal.mul_mem_left _ h10
    · left; apply PrimeSpectrum.ext; refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [RingHom.mem_ker, RingHom.coe_fst]; by_contra hx1
        have hunit : ((1, 0) : ℂ × ℂ) ∈ p.asIdeal := by
          have h := p.asIdeal.mul_mem_left ((x.1⁻¹, 0) : ℂ × ℂ)
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left (1, 0) hx) (p.asIdeal.mul_mem_right x h01))
          rwa [show ((x.1⁻¹, 0) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) = (1, 0) by
            ext <;> simp [inv_mul_cancel₀ hx1]] at h
        exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
          (by simpa [show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp] using
            p.asIdeal.add_mem hunit h01))
      · rw [RingHom.mem_ker, RingHom.coe_fst] at hx
        rw [show x = (0, x.2) * (0, 1) by ext <;> simp [hx]]
        exact p.asIdeal.mul_mem_left _ h01
  have : Finite (Spec (.of (ℂ × ℂ))).carrier :=
    Finite.of_surjective (fun b : Bool ↦ if b then p₁ else p₂) fun p ↦ by
      rcases hmem p with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  have : T1Space (Spec (.of (ℂ × ℂ))).carrier := by
    refine ⟨fun p ↦ (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr ?_⟩
    rcases hmem p with rfl | rfl
    · exact RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective
    · exact RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective
  exact discreteTopology_iff_isOpen_singleton.mpr fun x ↦
    isClosed_compl_iff.mp (Set.toFinite ({x}ᶜ)).isClosed

private lemma locallyOfFiniteType_spec_prod_complex :
    LocallyOfFiniteType (Spec (.of (ℂ × ℂ)) ↘ Spec (.of ℂ)) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (Module.Finite.finiteType (R := ℂ) (A := ℂ × ℂ)))

/-- **Nontrivial two-point base witness (`Spec (ℂ × ℂ)`)**: every smooth proper family over
`Spec (ℂ × ℂ)` has a locally algebraic Hodge locus under standard Lean axioms. -/
theorem isLocallyAlgebraicAnalyticSubset_pureHodgeLocusOn_spec_prod_complex (H : PureHodgeFamily)
    (Y : Scheme.{0}) [_root_.AlgebraicGeometry.Scheme.Over Y (Spec (.of ℂ))]
    (π : Y ⟶ Spec (.of (ℂ × ℂ))) [π.IsOver (Spec (.of ℂ))] [Smooth π] [IsProper π]
    (p : ℕ) (U : Set ((Spec (.of (ℂ × ℂ))).Analytification ℂ))
    (σ : FiberPreimageRatCohomology π U (2 * p)) :
    IsLocallyAlgebraicAnalyticSubset (Spec (.of (ℂ × ℂ))) U
      (pureHodgeLocusOn π
        (fun t ↦
          have := Scheme.isProper_fiber π t
          have := Scheme.smooth_fiber π t
          H (Limits.pullback π t.hom) p)
        U σ) := by
  let Z := pureHodgeLocusOn π (fun t ↦
    have := Scheme.isProper_fiber π t
    have := Scheme.smooth_fiber π t
    H (Limits.pullback π t.hom) p) U σ
  have hZU : Z ⊆ U := pureHodgeLocusOn_subset π _ U σ
  have : DiscreteTopology ((Spec (.of (ℂ × ℂ))).Analytification ℂ) :=
    finite_t1_discrete_spec_prod_complex
  obtain ⟨huniq⟩ := nonempty_unique_spec_complex_carrier
  have : Unique (Spec (.of ℂ)).carrier := huniq
  have : _root_.AlgebraicGeometry.Scheme.Hom.IsOver specProdComplexFstHom (Spec (.of ℂ)) :=
    isOver_specProdComplexFstHom
  have : _root_.AlgebraicGeometry.Scheme.Hom.IsOver specProdComplexSndHom (Spec (.of ℂ)) :=
    isOver_specProdComplexSndHom
  have : IsClosedImmersion specProdComplexFstHom := isClosedImmersion_specProdComplexFstHom
  have : IsClosedImmersion specProdComplexSndHom := isClosedImmersion_specProdComplexSndHom
  change IsLocallyAlgebraicAnalyticSubset (Spec (.of (ℂ × ℂ))) U Z
  rw [isLocallyAlgebraicAnalyticSubset_iff]
  intro t htZ
  refine ⟨{t}, isOpen_discrete {t}, Set.mem_singleton t, Set.singleton_subset_iff.mpr (hZU htZ), ?_⟩
  rcases prodComplex_point_mem_range t with ⟨q, hqt⟩ | ⟨q, hqt⟩
  · refine ⟨Spec (.of ℂ), inferInstance, inferInstance, inferInstance,
      specProdComplexFstHom, inferInstance, inferInstance, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun ⟨_, rfl⟩ ↦ ⟨htZ, rfl⟩, fun ⟨_, hx⟩ ↦ ⟨⟨q, by rw [hx, hqt]⟩, hx⟩⟩
  · refine ⟨Spec (.of ℂ), inferInstance, inferInstance, inferInstance,
      specProdComplexSndHom, inferInstance, inferInstance, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun ⟨_, rfl⟩ ↦ ⟨htZ, rfl⟩, fun ⟨_, hx⟩ ↦ ⟨⟨q, by rw [hx, hqt]⟩, hx⟩⟩

private noncomputable def specComplexZeroIntegralEquiv :
    Scheme.analytificationIntegralCohomology (Spec (.of ℂ)) 0 ≃+ ℤ :=
  ((TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (TopCat.of ((Spec (.of ℂ)).Analytification ℂ))).toLinearEquiv.trans
      (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toAddEquiv

private lemma specComplexZeroIntegralEquiv_apply
    (x : (TopCat.of ((Spec (.of ℂ)).Analytification ℂ)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0) :
    specComplexZeroIntegralEquiv x =
      (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (TopCat.of ((Spec (.of ℂ)).Analytification ℂ))).hom x 1 := rfl

/-- **Non-vacuity `[Nontrivial]` Hodge-locus witness (`Spec (ℂ × ℂ)`)**: under standard Lean axioms,
for `Y = S = Spec (ℂ × ℂ)`, `π = 𝟙`, and the nonzero constant `H⁰`-section `σ ≠ 0` over `Set.univ`,
`pureHodgeLocusOn` with respect to `hodgeTatePureHodgeFamily` equals `Set.univ` and has pure
algebraic codimension `0` in `Spec (ℂ × ℂ)`. -/
private theorem witness_pureHodgeLocusOn_spec_prod_complex :
    let S := Spec (.of (ℂ × ℂ))
    Nontrivial (S.Analytification ℂ) ∧
    ∃ σ : FiberPreimageRatCohomology (𝟙 S) Set.univ 0,
      σ ≠ 0 ∧
      pureHodgeLocusOn (𝟙 S)
        (fun t ↦
          have := Scheme.isProper_fiber (𝟙 S) t
          have := Scheme.smooth_fiber (𝟙 S) t
          hodgeTatePureHodgeFamily (Limits.pullback (𝟙 S) t.hom) 0)
        Set.univ σ = Set.univ ∧
      HasPureAlgebraicCodimension S 0 0
        (pureHodgeLocusOn (𝟙 S)
          (fun t ↦
            have := Scheme.isProper_fiber (𝟙 S) t
            have := Scheme.smooth_fiber (𝟙 S) t
            hodgeTatePureHodgeFamily (Limits.pullback (𝟙 S) t.hom) 0)
          Set.univ σ) := by
  let S := Spec (.of (ℂ × ℂ))
  let U_top := TopCat.of
    { y : S.Analytification ℂ //
      _root_.AlgebraicGeometry.Scheme.Hom.analytificationContinuousMap (K := ℂ) (𝟙 S) y ∈
        Set.univ }
  let c₀ : FiberPreimageIntCohomology (𝟙 S) Set.univ 0 :=
    (U_top.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ 0
      (U_top.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ ℤ)))
  let σ : FiberPreimageRatCohomology (𝟙 S) Set.univ 0 := (1 : ℚ) ⊗ₜ[ℤ] c₀
  have hσ_ne : σ ≠ 0 := by
    intro h0
    obtain ⟨t₀, _, _⟩ := nontrivial_analytification_spec_prod_complex.exists_pair_ne
    let pt := TopCat.of ((Spec (.of ℂ)).Analytification ℂ)
    let f : pt ⟶ U_top := TopCat.ofHom ⟨fun _ ↦ ⟨t₀, trivial⟩, continuous_const⟩
    let φℤ : FiberPreimageIntCohomology (𝟙 S) Set.univ 0 →ₗ[ℤ] ℤ :=
      AddMonoidHom.toIntLinearMap
        (specComplexZeroIntegralEquiv.toAddMonoidHom.comp
          { toFun := fun c ↦
              TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
                (M := ModuleCat.of ℤ ℤ) f 0 c
            map_zero' := map_zero _
            map_add' := fun a b ↦ map_add _ a b })
    let φℚ : FiberPreimageRatCohomology (𝟙 S) Set.univ 0 →ₗ[ℚ] ℚ :=
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap.comp (LinearMap.baseChange ℚ φℤ)
    have hval : φℚ σ = 1 := by
      have hc : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
          (M := ModuleCat.of ℤ ℤ) f 0 c₀ =
          (pt.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ 0
            (pt.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ ℤ))) :=
        TopCat.singularCohomologyMap_homologyπ_constSingularCocycle (R := ModuleCat.of ℤ ℤ)
          (k := ℤ) (M := ModuleCat.of ℤ ℤ) f (𝟙 (ModuleCat.of ℤ ℤ))
      have hiso : specComplexZeroIntegralEquiv
          ((pt.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ 0
            (pt.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ ℤ)))) = 1 := by
        rw [specComplexZeroIntegralEquiv_apply,
          TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle]
        rfl
      change (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ) ((1 : ℚ) ⊗ₜ[ℤ] φℤ c₀) = 1
      have hφc : φℤ c₀ = 1 := by
        change specComplexZeroIntegralEquiv
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
            (M := ModuleCat.of ℤ ℤ) f 0 c₀) = 1
        rw [hc, hiso]
      simp [hφc]
    rw [h0, map_zero] at hval
    exact zero_ne_one hval
  have hlocus :
      pureHodgeLocusOn (𝟙 S)
        (fun t ↦
          have := Scheme.isProper_fiber (𝟙 S) t
          have := Scheme.smooth_fiber (𝟙 S) t
          hodgeTatePureHodgeFamily (Limits.pullback (𝟙 S) t.hom) 0)
        Set.univ σ = Set.univ := by
    ext t
    simp only [mem_pureHodgeLocusOn_iff, Set.mem_univ, exists_true_left,
      Scheme.isPureRationalHodgeClass_iff_mem_F, Nat.mul_zero, CharP.cast_eq_zero,
      hodgeTatePureHodgeFamily_apply_F, le_refl, ↓reduceIte, Submodule.mem_top]
  have : LocallyOfFiniteType (S ↘ Spec (.of ℂ)) := locallyOfFiniteType_spec_prod_complex
  have : DiscreteTopology S.carrier := discrete_spec_prod_complex_carrier
  have hcodim := hasPureAlgebraicCodimension_self_of_isPureDimensional S
    (TauCeti.isPureDimensional_zero_of_discreteTopology S.carrier)
  exact ⟨nontrivial_analytification_spec_prod_complex, σ, hσ_ne, hlocus, by rwa [hlocus]⟩

private lemma topologicalKrullDim_projectiveSpace_complex (n : ℕ) :
    topologicalKrullDim (projectiveSpace ℂ n) = n := by
  have hsm : SmoothOfRelativeDimension n (projectiveSpace ℂ n ↘ Spec (.of ℂ)) := by
    let chartι (i : Fin (n + 1)) : Spec (.of (MvPolynomial (Fin n) ℂ)) ⟶ projectiveSpace ℂ n :=
      (projectiveSpaceChartIsoSpec ℂ n i).inv ≫ projectiveSpaceChartι ℂ n i
    have hcov (p : projectiveSpace ℂ n) : ∃ i q, chartι i q = p := by
      have hp : p ∈ (⊤ : (projectiveSpace ℂ n).Opens) := trivial
      rw [← iSup_projectiveSpaceBasicOpen ℂ n, Opens.mem_iSup] at hp
      obtain ⟨i, hi⟩ := hp
      let x : (projectiveSpaceBasicOpen ℂ n i).toScheme := ⟨p, hi⟩
      refine ⟨i, (projectiveSpaceChartIsoSpec ℂ n i).hom x, ?_⟩
      have hx : (projectiveSpaceChartIsoSpec ℂ n i).inv
          ((projectiveSpaceChartIsoSpec ℂ n i).hom x) = x := by
        rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
      change projectiveSpaceChartι ℂ n i
        ((projectiveSpaceChartIsoSpec ℂ n i).inv ((projectiveSpaceChartIsoSpec ℂ n i).hom x)) = p
      rw [hx, projectiveSpaceChartι_def, _root_.AlgebraicGeometry.Scheme.Opens.ι_apply]
    let 𝒰 : (projectiveSpace ℂ n).OpenCover :=
      _root_.AlgebraicGeometry.Scheme.Cover.mkOfCovers (Fin (n + 1)) _ chartι hcov
    have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
    refine HasRingHomProperty.of_source_openCover (P := @SmoothOfRelativeDimension n) 𝒰 fun i ↦ ?_
    refine (HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)).mp ?_
    change SmoothOfRelativeDimension n (chartι i ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ)))
    have hover : chartι i ≫ (projectiveSpace ℂ n ↘ Spec (.of ℂ)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin n) ℂ))) := by
      have : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (projectiveSpaceChartι ℂ n i)
          (Spec (.of ℂ)) :=
        instIsOverProjectiveSpaceChartι ℂ n i
      have : _root_.AlgebraicGeometry.Scheme.Hom.IsOver (projectiveSpaceChartIsoSpec ℂ n i).inv
          (Spec (.of ℂ)) :=
        instIsOverProjectiveSpaceChartIsoSpecInv ℂ n i
      dsimp only [chartι]
      rw [Category.assoc, comp_over (projectiveSpaceChartι ℂ n i) (Spec (.of ℂ)),
        comp_over (projectiveSpaceChartIsoSpec ℂ n i).inv (Spec (.of ℂ)), specOverSpec_over]
    rw [hover, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    have hstd : Algebra.IsStandardSmoothOfRelativeDimension n ℂ (MvPolynomial (Fin n) ℂ) := by
      simpa using Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial ℂ (Fin n)
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr hstd)
  have : IsIntegral (projectiveSpace ℂ n) :=
    IsIntegral.of_isIso (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℂ (Fin (n + 1)))).hom
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    (projectiveSpace ℂ n ↘ Spec (.of ℂ))

/-- **Projective-space witness (`projectiveSpace ℂ n`)**: under standard Lean axioms, for every
`n : ℕ` and open `U ⊆ (projectiveSpace ℂ n).Analytification ℂ`, the zero-section Hodge locus of
`𝟙 (projectiveSpace ℂ n)` with respect to `hodgeTatePureHodgeFamily` equals `U`; moreover,
`Set.univ` has pure algebraic codimension `0` in dimension `n`, and `(projectiveSpace ℂ 1)` has
nontrivial analytification. -/
private theorem witness_pureHodgeLocusOn_projectiveSpace_zero (n p : ℕ)
    (U : Set ((projectiveSpace ℂ n).Analytification ℂ)) :
    Nontrivial ((projectiveSpace ℂ 1).Analytification ℂ) ∧
    pureHodgeLocusOn (𝟙 (projectiveSpace ℂ n))
      (fun t ↦
        have := Scheme.isProper_fiber (𝟙 (projectiveSpace ℂ n)) t
        have := Scheme.smooth_fiber (𝟙 (projectiveSpace ℂ n)) t
        hodgeTatePureHodgeFamily (Limits.pullback (𝟙 (projectiveSpace ℂ n)) t.hom) p)
      U 0 = U ∧
    HasPureAlgebraicCodimension (projectiveSpace ℂ n) n 0 Set.univ := by
  have hint : IsIntegral (projectiveSpace ℂ n) :=
    IsIntegral.of_isIso (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun ℂ (Fin (n + 1)))).hom
  have hdim : TauCeti.IsPureDimensional n (projectiveSpace ℂ n) := by
    rw [TauCeti.isPureDimensional_iff]
    intro Z hZ
    have hZ_eq : Z = Set.univ := by
      have hirr : IrreducibleSpace (projectiveSpace ℂ n) := inferInstance
      exact (irreducibleComponents_eq_singleton (X := projectiveSpace ℂ n)).symm ▸ hZ |>
        Set.mem_singleton_iff.mp
    subst hZ_eq
    have he : (Set.univ : Set (projectiveSpace ℂ n)) ≃ₜ projectiveSpace ℂ n :=
      Homeomorph.Set.univ (projectiveSpace ℂ n)
    rw [he.isHomeomorph.topologicalKrullDim_eq, topologicalKrullDim_projectiveSpace_complex n]
  exact ⟨inferInstance, pureHodgeLocusOn_zero _ _ U,
    hasPureAlgebraicCodimension_self_of_isPureDimensional (projectiveSpace ℂ n) hdim⟩

private lemma not_hasPureAlgebraicCodimension_one_zero_of_finite_t1 (S : Scheme.{0})
    [_root_.AlgebraicGeometry.Scheme.Over S (Spec (.of ℂ))] [hdis : DiscreteTopology S.carrier]
    {Z : Set (S.Analytification ℂ)} (hZ : Z.Nonempty) :
    ¬ HasPureAlgebraicCodimension S 1 0 Z := by
  intro h
  rw [hasPureAlgebraicCodimension_iff] at h
  obtain ⟨_, N, _, _, _, g, _, hgI, hdim, hrange⟩ := h
  obtain ⟨t, htZ⟩ := hZ
  rw [← hrange] at htZ
  obtain ⟨x, _⟩ := htZ
  have hN_ne : Nonempty N := ⟨x.toScheme⟩
  have hN_disc : DiscreteTopology N := hgI.isEmbedding.discreteTopology
  have hdim0 : TauCeti.IsPureDimensional 0 N := TauCeti.isPureDimensional_zero_of_discreteTopology N
  exact absurd (hdim0.unique hdim) (by decide)

/-- **Negative pure-codimension witness (`Spec ℂ`)**: `Set.univ` neither has pure algebraic
codimension `1` in ambient dimension `0` nor pure algebraic codimension `0` in ambient dimension
`1`. -/
theorem not_hasPureAlgebraicCodimension_spec_complex :
    ¬ HasPureAlgebraicCodimension (Spec (.of ℂ)) 0 1 Set.univ ∧
      ¬ HasPureAlgebraicCodimension (Spec (.of ℂ)) 1 0 Set.univ := by
  obtain ⟨huniq⟩ := nonempty_unique_spec_complex_carrier
  have : Unique (Spec (.of ℂ)).carrier := huniq
  have : DiscreteTopology (Spec (.of ℂ)).carrier := inferInstance
  refine ⟨fun h ↦ by have := ((hasPureAlgebraicCodimension_iff _ _ _ _).mp h).1; omega,
    not_hasPureAlgebraicCodimension_one_zero_of_finite_t1 (Spec (.of ℂ)) Set.univ_nonempty⟩

/-- **Negative pure-codimension witness (`Spec (ℂ × ℂ)`)**: `Set.univ` neither has pure algebraic
codimension `1` in ambient dimension `0` nor pure algebraic codimension `0` in ambient dimension
`1`. -/
theorem not_hasPureAlgebraicCodimension_spec_prod_complex :
    ¬ HasPureAlgebraicCodimension (Spec (.of (ℂ × ℂ))) 0 1 Set.univ ∧
      ¬ HasPureAlgebraicCodimension (Spec (.of (ℂ × ℂ))) 1 0 Set.univ := by
  have : DiscreteTopology (Spec (.of (ℂ × ℂ))).carrier := discrete_spec_prod_complex_carrier
  obtain ⟨t₀, _, _⟩ := nontrivial_analytification_spec_prod_complex.exists_pair_ne
  have hne : (Set.univ : Set ((Spec (.of (ℂ × ℂ))).Analytification ℂ)).Nonempty := ⟨t₀, trivial⟩
  refine ⟨fun h ↦ by have := ((hasPureAlgebraicCodimension_iff _ _ _ _).mp h).1; omega,
    not_hasPureAlgebraicCodimension_one_zero_of_finite_t1 (Spec (.of (ℂ × ℂ))) hne⟩

end Witnesses

end AlgebraicGeometry

end PaperLib

end
