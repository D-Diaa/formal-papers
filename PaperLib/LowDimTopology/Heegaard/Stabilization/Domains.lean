/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LowDimTopology.Heegaard.Stabilization.Basic
public import TauCeti.LowDimTopology.Heegaard.AlexanderGrading
public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere
public import TauCeti.LowDimTopology.Heegaard.CurveHomology

/-!
# Stabilization Invariance of Domains, Curve Homology, Maslov Index, and Niceness

Building on `PaperLib.LowDimTopology.Heegaard.Stabilization.Basic`, this module proves exact
combinatorial invariance of domains, periodic domains, curve homology, Lipshitz Maslov indices,
admissibility, relative Maslov and Alexander gradings, and niceness under index-one punctured-torus
stabilization. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Domains, periodic domains, weak admissibility, and curve homology**: boundary annihilation at
   the stabilized self-loop `none`, domain-connectivity equivalence `isDomainBetween_stabilize_iff`,
   strict equality of `periodicDomains` and `WeaklyAdmissible`, and the additive isomorphism
   `stabilizeCurveHomologyEquiv : (stabilize H r₀).CurveHomology ≃+ H.CurveHomology` intertwining
   the Ozsváth–Szabó class `epsilon`.
2. **Universal Maslov index invariance, admissibility, relative gradings, and niceness**: point
   measure shift `+ D r₀`, corner count shift `+ 4` at `r₀`, Euler measure shift `-2 * D r₀`,
   universal Lipshitz Maslov identity `maslovIndex_stabilize` for all integral domains
   `D : Region → ℤ`, invariance of `WeaklyAdmissibleAt`, `StronglyAdmissible`,
   `periodicMaslovIndices`, `relativeGrading`, `periodicAlexanderValues`, and
   `relativeAlexanderGrading`, basepoint-region niceness equivalence `isNice_stabilize_iff`, and a
   negative witness on `circleTimesSphere 0` showing that stabilizing in a non-basepoint bigon
   breaks `IsNice`.

## Main definitions

* `PaperLib.HeegaardRegionSystem.unstabilizeArcChain`,
  `PaperLib.HeegaardRegionSystem.stabilizeArcChain`,
  `PaperLib.HeegaardRegionSystem.unstabilizeArcCyclesHom`,
  `PaperLib.HeegaardRegionSystem.stabilizeArcCyclesHom`,
  `PaperLib.HeegaardRegionSystem.stabilizeCurveHomologyEquiv`: restriction and zero-extension maps
  on arc `1`-chains and `1`-cycles, inducing the curve-homology isomorphism under stabilization.

## Main results

* `PaperLib.HeegaardRegionSystem.isDomainBetween_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.periodicDomains_stabilize`,
  `PaperLib.HeegaardRegionSystem.weaklyAdmissible_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.stabilizeCurveHomologyEquiv_epsilon_symm`,
  `PaperLib.HeegaardRegionSystem.stabilizeCurveHomologyEquiv_epsilon`: invariance of connecting
  domains, periodic domains, weak admissibility, and Ozsváth–Szabó `epsilon` classes.
* `PaperLib.HeegaardRegionSystem.pointMeasure_stabilize_none`,
  `PaperLib.HeegaardRegionSystem.pointMeasure_stabilize_some`,
  `PaperLib.HeegaardRegionSystem.generatorPointMeasure_stabilize`,
  `PaperLib.HeegaardRegionSystem.cornerCount_stabilize_self`,
  `PaperLib.HeegaardRegionSystem.cornerCount_stabilize_of_ne`,
  `PaperLib.HeegaardRegionSystem.eulerMeasure_stabilize`,
  `PaperLib.HeegaardRegionSystem.maslovIndex_stabilize`: point-measure, corner-count, and
  Euler-measure shifts yielding universal invariance of Lipshitz's Maslov index.
* `PaperLib.HeegaardRegionSystem.weaklyAdmissibleAt_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.stronglyAdmissible_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.periodicMaslovIndices_stabilize`,
  `PaperLib.HeegaardRegionSystem.coe_relativeGrading_stabilize`,
  `PaperLib.HeegaardRegionSystem.relativeGrading_stabilize`,
  `PaperLib.HeegaardRegionSystem.periodicAlexanderValues_stabilize`,
  `PaperLib.HeegaardRegionSystem.coe_relativeAlexanderGrading_stabilize`,
  `PaperLib.HeegaardRegionSystem.relativeAlexanderGrading_stabilize`,
  `PaperLib.HeegaardRegionSystem.isNice_stabilize_iff`,
  `PaperLib.HeegaardRegionSystem.isNice_circleTimesSphere_zero_and_not_isNice_stabilize_one`:
  invariance of admissibility, relative Maslov/Alexander gradings, and basepoint-region niceness,
  with non-basepoint bigon counterexample on `circleTimesSphere 0`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), no. 3, 1027–1158,
  doi:10.4007/annals.2004.159.1027, §10.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955–1096, doi:10.2140/gt.2006.10.955, arXiv:math/0502404.
* S. Sarkar and J. Wang, *An algorithm for computing some Heegaard Floer homologies*, Ann. of
  Math. **171** (2010), no. 2, 1213–1236, doi:10.4007/annals.2010.171.1213, arXiv:math/0607777.
* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs **208**, American Mathematical Society, Providence, RI, 2015,
  doi:10.1090/surv/208.

## Tags

Heegaard diagram, Heegaard Floer homology, stabilization, Maslov index, curve homology, niceness
-/

public section

namespace PaperLib.HeegaardRegionSystem

open TauCeti
open TauCeti.HeegaardRegionSystem (CurveHomology circleTimesSphere cornerCount_eq_card
  cornerRegion_eq eulerMeasure_eq_sub_sum_pointMeasure generatorPointMeasure_apply
  isConnectingChain_iff isDomainBetween_iff isNice_circleTimesSphere_iff isNice_iff
  maslovIndex_apply mem_arcCycles_iff mem_arcRelations_iff mem_curveCycles_iff
  mem_periodicAlexanderValues_iff mem_periodicDomains_iff mem_periodicMaslovIndices_iff
  periodicMaslovIndices_eq_bot_iff pointMeasure_apply
  relativeAlexanderGrading_of_forall_not_isDomainBetween
  relativeGrading_of_forall_not_isDomainBetween stronglyAdmissible_iff weaklyAdmissibleAt_iff
  weaklyAdmissible_iff)
open _root_.HeegaardRegionSystem (stabilize stabilizeChi stabilizeChi_of_ne stabilizeChi_self
  stabilizeGeneratorEquiv stabilize_alphaLeft_none stabilize_alphaLeft_some
  stabilize_alphaNext_symm_none stabilize_alphaNext_symm_some stabilize_alphaRight_none
  stabilize_alphaRight_some stabilize_basepoint sum_stabilizeChi_sub_card_eq_two_sub_two_mul)

/-! ### Domains, periodic domains, weak admissibility, and curve homology under stabilization -/

section DomainsAndCurveHomology

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)

/-- The `α`-boundary of any domain vanishes on the stabilized self-loop arc `none`. -/
@[grind =] theorem alphaBoundary_stabilize_none (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).alphaBoundary D none = 0 := by simp

/-- On `some p`, the `α`-boundary in `stabilize H r₀` agrees with `H.alphaBoundary D p`. -/
@[grind =] theorem alphaBoundary_stabilize_some (r₀ : Region) (D : Region → ℤ)
    (p : Point) : (stabilize H r₀).alphaBoundary D (some p) = H.alphaBoundary D p := by simp

/-- The `β`-boundary of any domain vanishes on the stabilized self-loop arc `none`. -/
@[grind =] theorem betaBoundary_stabilize_none (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).betaBoundary D none = 0 := by simp

/-- On `some p`, the `β`-boundary in `stabilize H r₀` agrees with `H.betaBoundary D p`. -/
@[grind =] theorem betaBoundary_stabilize_some (r₀ : Region) (D : Region → ℤ)
    (p : Point) : (stabilize H r₀).betaBoundary D (some p) = H.betaBoundary D p := by simp

/-- The `α`-arc boundary of any `1`-chain vanishes at the stabilized singleton cycle `none`. -/
@[grind =] theorem alphaArcBoundary_stabilize_none (r₀ : Region)
    (c : Option Point → ℤ) : (stabilize H r₀).alphaArcBoundary c none = 0 := by simp

/-- On `some p`, the `α`-arc boundary in `stabilize H r₀` evaluates along `H.alphaNext`. -/
@[grind =] theorem alphaArcBoundary_stabilize_some (r₀ : Region)
    (c : Option Point → ℤ) (p : Point) :
    (stabilize H r₀).alphaArcBoundary c (some p) =
      c (some (H.alphaNext.symm p)) - c (some p) := by simp

/-- The `β`-arc boundary of any `1`-chain vanishes at the stabilized singleton cycle `none`. -/
@[grind =] theorem betaArcBoundary_stabilize_none (r₀ : Region)
    (c : Option Point → ℤ) : (stabilize H r₀).betaArcBoundary c none = 0 := by simp

/-- On `some p`, the `β`-arc boundary in `stabilize H r₀` evaluates along `H.betaNext`. -/
@[grind =] theorem betaArcBoundary_stabilize_some (r₀ : Region)
    (c : Option Point → ℤ) (p : Point) :
    (stabilize H r₀).betaArcBoundary c (some p) =
      c (some (H.betaNext.symm p)) - c (some p) := by simp

/-- Iterated `α`-boundary of any domain vanishes at `none` in `stabilize H r₀`. -/
@[grind =] theorem alphaArcBoundary_alphaBoundary_stabilize_none (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).alphaArcBoundary ((stabilize H r₀).alphaBoundary D) none = 0 := by simp

/-- On `some p`, the iterated `α`-boundary in `stabilize H r₀` agrees with that in `H`. -/
@[grind =] theorem alphaArcBoundary_alphaBoundary_stabilize_some (r₀ : Region) (D : Region → ℤ)
    (p : Point) :
    (stabilize H r₀).alphaArcBoundary ((stabilize H r₀).alphaBoundary D) (some p) =
      H.alphaArcBoundary (H.alphaBoundary D) p := by simp

/-- Iterated `β`-boundary of any domain vanishes at `none` in `stabilize H r₀`. -/
@[grind =] theorem betaArcBoundary_betaBoundary_stabilize_none (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).betaArcBoundary ((stabilize H r₀).betaBoundary D) none = 0 := by simp

/-- On `some p`, the iterated `β`-boundary in `stabilize H r₀` agrees with that in `H`. -/
@[grind =] theorem betaArcBoundary_betaBoundary_stabilize_some (r₀ : Region) (D : Region → ℤ)
    (p : Point) :
    (stabilize H r₀).betaArcBoundary ((stabilize H r₀).betaBoundary D) (some p) =
      H.betaArcBoundary (H.betaBoundary D) p := by simp

/-- Generator `0`-chain formula on `stabilize H r₀` for `(stabilizeGeneratorEquiv H r₀).symm x`. -/
theorem generatorChain_stabilize_symm (r₀ : Region) (x : H.Generator) :
    (stabilize H r₀).generatorChain ((stabilizeGeneratorEquiv H r₀).symm x) =
      Option.elim' 1 (H.generatorChain x) :=
  _root_.HeegaardIntersectionSystem.generatorChain_stabilizeGeneratorEquiv_symm
    H.toHeegaardIntersectionSystem x

/-- Domain-connectivity invariance under stabilization: `D` connects the stabilized lifts of `x`
and `y` in `stabilize H r₀` if and only if `D` connects `x` to `y` in `H`. -/
@[grind =]
theorem isDomainBetween_stabilize_iff (r₀ : Region) (x y : H.Generator) (D : Region → ℤ) :
    (stabilize H r₀).IsDomainBetween
      ((stabilizeGeneratorEquiv H r₀).symm x)
      ((stabilizeGeneratorEquiv H r₀).symm y) D ↔
      H.IsDomainBetween x y D := by
  rw [isDomainBetween_iff, isDomainBetween_iff, generatorChain_stabilize_symm,
    generatorChain_stabilize_symm]
  simp only [funext_iff, Option.forall, Pi.sub_apply, Option.elim'_none, Option.elim'_some,
    alphaArcBoundary_alphaBoundary_stabilize_none, alphaArcBoundary_alphaBoundary_stabilize_some,
    betaArcBoundary_betaBoundary_stabilize_none, betaArcBoundary_betaBoundary_stabilize_some,
    sub_self, true_and]

/-- Periodic domains are strictly unchanged by stabilization at any region `r₀`. -/
@[simp, grind =]
theorem periodicDomains_stabilize (r₀ : Region) :
    (stabilize H r₀).periodicDomains = H.periodicDomains := by
  ext P; simp [mem_periodicDomains_iff, funext_iff, Option.forall]

/-- Weak admissibility is invariant under stabilization at any region `r₀`. -/
@[simp, grind =]
theorem weaklyAdmissible_stabilize_iff (r₀ : Region) :
    (stabilize H r₀).WeaklyAdmissible ↔ H.WeaklyAdmissible := by
  simp [weaklyAdmissible_iff]

/-- Restrict a `1`-chain on `stabilize H r₀` to a `1`-chain on `H` by evaluating at `some`. -/
def unstabilizeArcChain :
    ((Option Point → ℤ) × (Option Point → ℤ)) →+ (Point → ℤ) × (Point → ℤ) where
  toFun c := (fun p ↦ c.1 (some p), fun p ↦ c.2 (some p))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- First component of `unstabilizeArcChain c` at `p`. -/
@[simp]
theorem fst_unstabilizeArcChain (c : (Option Point → ℤ) × (Option Point → ℤ)) (p : Point) :
    (unstabilizeArcChain c).1 p = c.1 (some p) := by rfl

/-- Second component of `unstabilizeArcChain c` at `p`. -/
@[simp]
theorem snd_unstabilizeArcChain (c : (Option Point → ℤ) × (Option Point → ℤ)) (p : Point) :
    (unstabilizeArcChain c).2 p = c.2 (some p) := by rfl

/-- Extend a `1`-chain on `H` to `stabilize H r₀` by zero at `none`. -/
def stabilizeArcChain :
    ((Point → ℤ) × (Point → ℤ)) →+ (Option Point → ℤ) × (Option Point → ℤ) where
  toFun c := (Option.elim' 0 c.1, Option.elim' 0 c.2)
  map_zero' := by ext (_ | _) <;> rfl
  map_add' _ _ := by ext (_ | _) <;> simp

/-- First component of `stabilizeArcChain c` vanishes at `none`. -/
@[simp]
theorem fst_stabilizeArcChain_none (c : (Point → ℤ) × (Point → ℤ)) :
    (stabilizeArcChain c).1 none = 0 := by rfl

/-- First component of `stabilizeArcChain c` at `some p`. -/
@[simp]
theorem fst_stabilizeArcChain_some (c : (Point → ℤ) × (Point → ℤ)) (p : Point) :
    (stabilizeArcChain c).1 (some p) = c.1 p := by rfl

/-- Second component of `stabilizeArcChain c` vanishes at `none`. -/
@[simp]
theorem snd_stabilizeArcChain_none (c : (Point → ℤ) × (Point → ℤ)) :
    (stabilizeArcChain c).2 none = 0 := by rfl

/-- Second component of `stabilizeArcChain c` at `some p`. -/
@[simp]
theorem snd_stabilizeArcChain_some (c : (Point → ℤ) × (Point → ℤ)) (p : Point) :
    (stabilizeArcChain c).2 (some p) = c.2 p := by rfl

/-- `unstabilizeArcChain` maps `1`-cycles of `stabilize H r₀` to `1`-cycles of `H`. -/
theorem unstabilizeArcChain_mem_arcCycles {r₀ : Region}
    {c : (Option Point → ℤ) × (Option Point → ℤ)} (hc : c ∈ (stabilize H r₀).arcCycles) :
    unstabilizeArcChain c ∈ H.arcCycles := by
  rw [mem_arcCycles_iff, funext_iff] at hc ⊢
  intro p
  simpa using hc (some p)

/-- `stabilizeArcChain` maps `1`-cycles of `H` to `1`-cycles of `stabilize H r₀`. -/
theorem stabilizeArcChain_mem_arcCycles (r₀ : Region)
    {c : (Point → ℤ) × (Point → ℤ)} (hc : c ∈ H.arcCycles) :
    stabilizeArcChain c ∈ (stabilize H r₀).arcCycles := by
  rw [mem_arcCycles_iff, funext_iff] at hc ⊢
  rintro (_ | p)
  · simp
  · simpa using hc p

/-- `unstabilizeArcChain` maps `arcRelations` of `stabilize H r₀` into `arcRelations` of `H`. -/
theorem unstabilizeArcChain_mem_arcRelations {r₀ : Region}
    {c : (Option Point → ℤ) × (Option Point → ℤ)} (hc : c ∈ (stabilize H r₀).arcRelations) :
    unstabilizeArcChain c ∈ H.arcRelations := by
  rw [mem_arcRelations_iff] at hc ⊢
  obtain ⟨D, hD⟩ := hc
  refine ⟨D, ?_⟩
  rw [mem_curveCycles_iff, funext_iff, funext_iff] at hD ⊢
  exact ⟨fun p ↦ by simpa using hD.1 (some p), fun p ↦ by simpa using hD.2 (some p)⟩

/-- `stabilizeArcChain` maps `arcRelations` of `H` into `arcRelations` of `stabilize H r₀`. -/
theorem stabilizeArcChain_mem_arcRelations (r₀ : Region)
    {c : (Point → ℤ) × (Point → ℤ)} (hc : c ∈ H.arcRelations) :
    stabilizeArcChain c ∈ (stabilize H r₀).arcRelations := by
  rw [mem_arcRelations_iff] at hc ⊢
  obtain ⟨D, hD⟩ := hc
  rw [mem_curveCycles_iff, funext_iff, funext_iff] at hD
  refine ⟨D, mem_curveCycles_iff.mpr ⟨funext ?_, funext ?_⟩⟩
  · rintro (_ | p)
    · simp
    · simpa using hD.1 p
  · rintro (_ | p)
    · simp
    · simpa using hD.2 p

private theorem sub_stabilizeArcChain_unstabilizeArcChain_mem_curveCycles (r₀ : Region)
    (c : (Option Point → ℤ) × (Option Point → ℤ)) :
    c - stabilizeArcChain (unstabilizeArcChain c) ∈ (stabilize H r₀).curveCycles :=
  mem_curveCycles_iff.mpr
    ⟨by ext (_ | p) <;> simp, by ext (_ | p) <;> simp⟩

/-- Restrict `1`-cycles on `stabilize H r₀` to `1`-cycles on `H`. -/
def unstabilizeArcCyclesHom (r₀ : Region) : (stabilize H r₀).arcCycles →+ H.arcCycles where
  toFun c := ⟨unstabilizeArcChain c.1, unstabilizeArcChain_mem_arcCycles H c.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Underlying `1`-chain of `unstabilizeArcCyclesHom H r₀ c`. -/
@[simp]
theorem coe_unstabilizeArcCyclesHom (r₀ : Region) (c : (stabilize H r₀).arcCycles) :
    (unstabilizeArcCyclesHom H r₀ c : (Point → ℤ) × (Point → ℤ)) =
      unstabilizeArcChain c.1 := by rfl

/-- Extend `1`-cycles on `H` by zero at `none` to `1`-cycles on `stabilize H r₀`. -/
def stabilizeArcCyclesHom (r₀ : Region) : H.arcCycles →+ (stabilize H r₀).arcCycles where
  toFun c := ⟨stabilizeArcChain c.1, stabilizeArcChain_mem_arcCycles H r₀ c.2⟩
  map_zero' := by ext (_ | _) <;> rfl
  map_add' _ _ := by ext (_ | _) <;> simp

/-- Underlying `1`-chain of `stabilizeArcCyclesHom H r₀ c`. -/
@[simp]
theorem coe_stabilizeArcCyclesHom (r₀ : Region) (c : H.arcCycles) :
    (stabilizeArcCyclesHom H r₀ c : (Option Point → ℤ) × (Option Point → ℤ)) =
      stabilizeArcChain c.1 := by rfl

/-- Additive isomorphism between the curve homology of `stabilize H r₀` and `H.CurveHomology`,
induced by restricting `1`-cycles from `Option Point` to `Point` (with explicit inverse extending
`1`-cycles by zero at `none`). -/
def stabilizeCurveHomologyEquiv (r₀ : Region) :
    (stabilize H r₀).CurveHomology ≃+ H.CurveHomology :=
  AddMonoidHom.toAddEquiv
    (CurveHomology.lift (stabilize H r₀)
      ((CurveHomology.mk H).comp (unstabilizeArcCyclesHom H r₀))
      fun c hc ↦
        (CurveHomology.mk_eq_zero_iff H).mpr (unstabilizeArcChain_mem_arcRelations H hc))
    (CurveHomology.lift H
      ((CurveHomology.mk (stabilize H r₀)).comp (stabilizeArcCyclesHom H r₀))
      fun c hc ↦ (CurveHomology.mk_eq_zero_iff (stabilize H r₀)).mpr
        (stabilizeArcChain_mem_arcRelations H r₀ hc))
    (CurveHomology.hom_ext (stabilize H r₀) <| AddMonoidHom.ext fun c ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, CurveHomology.lift_mk,
        AddMonoidHom.id_apply, CurveHomology.mk_eq_mk_iff]
      have hneg :
          stabilizeArcChain
            (unstabilizeArcChain (c : (Option Point → ℤ) × (Option Point → ℤ))) - c ∈
          (stabilize H r₀).curveCycles := by
        simpa only [neg_sub] using (stabilize H r₀).curveCycles.neg_mem
          (sub_stabilizeArcChain_unstabilizeArcChain_mem_curveCycles H r₀ c)
      exact (stabilize H r₀).curveCycles_le_arcRelations hneg)
    (CurveHomology.hom_ext H <| AddMonoidHom.ext fun c ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, CurveHomology.lift_mk,
        AddMonoidHom.id_apply]
      exact congrArg (CurveHomology.mk H)
        (Subtype.ext (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl))))

/-- Evaluation of `stabilizeCurveHomologyEquiv H r₀` on a stabilized `1`-cycle class. -/
@[simp]
theorem stabilizeCurveHomologyEquiv_mk (r₀ : Region) (c : (stabilize H r₀).arcCycles) :
    stabilizeCurveHomologyEquiv H r₀ (CurveHomology.mk (stabilize H r₀) c) =
      CurveHomology.mk H (unstabilizeArcCyclesHom H r₀ c) := by
  simp [stabilizeCurveHomologyEquiv]

/-- Evaluation of `(stabilizeCurveHomologyEquiv H r₀).symm` on a `1`-cycle class of `H`. -/
@[simp]
theorem stabilizeCurveHomologyEquiv_symm_mk (r₀ : Region) (c : H.arcCycles) :
    (stabilizeCurveHomologyEquiv H r₀).symm (CurveHomology.mk H c) =
      CurveHomology.mk (stabilize H r₀) (stabilizeArcCyclesHom H r₀ c) := by
  simp [stabilizeCurveHomologyEquiv]

/-- `stabilizeCurveHomologyEquiv` intertwines the Ozsváth–Szabó class `epsilon` on stabilized
generators with `H.epsilon`. -/
@[simp, grind =]
theorem stabilizeCurveHomologyEquiv_epsilon_symm (r₀ : Region) (x y : H.Generator) :
    stabilizeCurveHomologyEquiv H r₀
      ((stabilize H r₀).epsilon
        ((stabilizeGeneratorEquiv H r₀).symm x)
        ((stabilizeGeneratorEquiv H r₀).symm y)) =
      H.epsilon x y := by
  obtain ⟨c, hc⟩ := H.exists_isConnectingChain x y
  have hc_stab : (stabilize H r₀).IsConnectingChain
      ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y)
      (stabilizeArcChain c) := by
    rw [isConnectingChain_iff] at hc ⊢
    rw [generatorChain_stabilize_symm, generatorChain_stabilize_symm]
    refine ⟨?_, ?_⟩ <;> ext (_ | p)
    · simp [stabilizeArcChain]
    · simpa [stabilizeArcChain] using congrFun hc.1 p
    · simp [stabilizeArcChain]
    · simpa [stabilizeArcChain] using congrFun hc.2 p
  rw [hc_stab.epsilon_eq, stabilizeCurveHomologyEquiv_mk, hc.epsilon_eq]
  exact congrArg (CurveHomology.mk H)
    (Subtype.ext (Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)))

/-- `stabilizeCurveHomologyEquiv` intertwines `epsilon` on arbitrary generators of
`stabilize H r₀` with `H.epsilon` on their unstabilized images. -/
theorem stabilizeCurveHomologyEquiv_epsilon (r₀ : Region) (g g' : (stabilize H r₀).Generator) :
    stabilizeCurveHomologyEquiv H r₀ ((stabilize H r₀).epsilon g g') =
      H.epsilon (stabilizeGeneratorEquiv H r₀ g) (stabilizeGeneratorEquiv H r₀ g') := by
  have hg := (stabilizeGeneratorEquiv H r₀).symm_apply_apply g
  have hg' := (stabilizeGeneratorEquiv H r₀).symm_apply_apply g'
  conv_lhs => rw [← hg, ← hg']
  exact stabilizeCurveHomologyEquiv_epsilon_symm H r₀
    (stabilizeGeneratorEquiv H r₀ g) (stabilizeGeneratorEquiv H r₀ g')

end DomainsAndCurveHomology

/-! ### Maslov index, admissibility, gradings, and niceness under stabilization -/

section MaslovAndNiceness

variable {n : ℕ} {Point : Type*} {Region : Type*} {Basepoint : Type*}
  (H : TauCeti.HeegaardRegionSystem n Point Region Basepoint)

/-- All four local corners around the stabilized self-crossing `none` lie in `r₀`. -/
@[simp, grind =] theorem cornerRegion_stabilize_none (r₀ : Region) (j : Fin 4) :
    (stabilize H r₀).cornerRegion none j = r₀ := by fin_cases j <;> simp [cornerRegion_eq]

/-- Around any original crossing `some p`, local corners in `stabilize H r₀` agree with `H`. -/
@[simp, grind =] theorem cornerRegion_stabilize_some (r₀ : Region) (p : Point) (j : Fin 4) :
    (stabilize H r₀).cornerRegion (some p) j = H.cornerRegion p j := by
  fin_cases j <;> simp [cornerRegion_eq]

/-- At the stabilized self-crossing `none`, all four corners belong to `r₀`, so the point measure
of every domain `D` at `none` equals `D r₀`. -/
@[grind =]
theorem pointMeasure_stabilize_none (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).pointMeasure D none = D r₀ := by
  rw [pointMeasure_apply]
  simp only [stabilize_alphaNext_symm_none, stabilize_alphaLeft_none, stabilize_alphaRight_none]
  ring

/-- At any original crossing `some p`, the point measure in `stabilize H r₀` coincides with
`H.pointMeasure D p`. -/
@[grind =]
theorem pointMeasure_stabilize_some (r₀ : Region) (D : Region → ℤ) (p : Point) :
    (stabilize H r₀).pointMeasure D (some p) = H.pointMeasure D p := by
  rw [pointMeasure_apply, pointMeasure_apply]
  simp only [stabilize_alphaNext_symm_some, stabilize_alphaLeft_some, stabilize_alphaRight_some]

/-- Generator point-measure shift under stabilization: because
`(stabilizeGeneratorEquiv H r₀).symm x` adjoins `none` on `Fin.last n`, its point measure on any
domain `D` shifts by `+ D r₀`. -/
@[grind =]
theorem generatorPointMeasure_stabilize (r₀ : Region) (x : H.Generator) (D : Region → ℤ) :
    (stabilize H r₀).generatorPointMeasure ((stabilizeGeneratorEquiv H r₀).symm x) D =
      H.generatorPointMeasure x D + D r₀ := by
  rw [generatorPointMeasure_apply, Fin.sum_univ_castSucc, generatorPointMeasure_apply]
  have hcast : ∀ i : Fin n,
      (stabilize H r₀).point ((stabilizeGeneratorEquiv H r₀).symm x) i.castSucc =
        some (H.point x i) :=
    _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_castSucc
      H.toHeegaardIntersectionSystem x
  have hlast :
      (stabilize H r₀).point ((stabilizeGeneratorEquiv H r₀).symm x) (Fin.last n) = none :=
    _root_.HeegaardIntersectionSystem.point_stabilizeGeneratorEquiv_symm_last
      H.toHeegaardIntersectionSystem x
  simp only [hcast, hlast, pointMeasure_stabilize_some, pointMeasure_stabilize_none]

section CornerAndEuler

variable [Fintype Point] [DecidableEq Region]

private theorem cornerCount_stabilize_eq (r₀ r : Region) :
    (stabilize H r₀).cornerCount r = H.cornerCount r + if r₀ = r then 4 else 0 := by
  rw [cornerCount_eq_card, cornerCount_eq_card]
  have h1 :
      (Finset.univ.filter fun c : Option Point × Fin 4 ↦
        (stabilize H r₀).cornerRegion c.1 c.2 = r).card =
      ∑ q : Option Point, ∑ j : Fin 4,
        if (stabilize H r₀).cornerRegion q j = r then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have h2 :
      (Finset.univ.filter fun c : Point × Fin 4 ↦ H.cornerRegion c.1 c.2 = r).card =
      ∑ p : Point, ∑ j : Fin 4, if H.cornerRegion p j = r then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [h1, h2, Fintype.sum_option]
  simp only [cornerRegion_stabilize_none, cornerRegion_stabilize_some, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  split_ifs <;> omega

/-- Stabilizing at `r₀` adds four new corners to `r₀` (around the self-crossing `none`). -/
@[simp, grind =]
theorem cornerCount_stabilize_self (r₀ : Region) :
    (stabilize H r₀).cornerCount r₀ = H.cornerCount r₀ + 4 := by
  rw [cornerCount_stabilize_eq H r₀ r₀, ite_eq_left rfl]

/-- Stabilizing at `r₀` leaves the corner count of every region `r ≠ r₀` unchanged. -/
@[simp, grind =]
theorem cornerCount_stabilize_of_ne {r₀ r : Region} (hne : r ≠ r₀) :
    (stabilize H r₀).cornerCount r = H.cornerCount r := by
  rw [cornerCount_stabilize_eq H r₀ r, ite_eq_right hne.symm, add_zero]

section FintypeRegion

variable [Fintype Region]

/-- Euler-measure shift under stabilization: decreasing `χ r₀` by `1` and adding `4` corners to `r₀`
shifts the Euler measure of any domain `D` by `-2 * D r₀`. -/
@[grind =]
theorem eulerMeasure_stabilize (χ : Region → ℤ) (r₀ : Region) (D : Region → ℤ) :
    (stabilize H r₀).eulerMeasure (stabilizeChi H χ r₀) D =
      H.eulerMeasure χ D - 2 * D r₀ := by
  rw [eulerMeasure_eq_sub_sum_pointMeasure, eulerMeasure_eq_sub_sum_pointMeasure,
    Fintype.sum_option]
  have h1 := Finset.add_sum_erase Finset.univ
    (fun r ↦ (stabilizeChi H χ r₀ r : ℚ) * D r) (Finset.mem_univ r₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun r ↦ (χ r : ℚ) * D r) (Finset.mem_univ r₀)
  have herase :
      ∑ r ∈ Finset.univ.erase r₀, (stabilizeChi H χ r₀ r : ℚ) * D r =
        ∑ r ∈ Finset.univ.erase r₀, (χ r : ℚ) * D r :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [stabilizeChi_of_ne H χ (Finset.ne_of_mem_erase hr)]
  rw [stabilizeChi_self, herase] at h1
  push_cast at h1
  simp only [pointMeasure_stabilize_none, pointMeasure_stabilize_some]
  linarith

/-- **Universal Maslov index invariance under stabilization**: for *every* integral domain
`D : Region → ℤ` (without requiring `D` to avoid `r₀` or connect `x` to `y`), the Euler-measure
shift `-2 * D r₀` cancels the two generator point-measure shifts `+ D r₀ + D r₀`, so
`maslovIndex` is strictly preserved. -/
@[grind =]
theorem maslovIndex_stabilize (χ : Region → ℤ) (r₀ : Region) (x y : H.Generator)
    (D : Region → ℤ) :
    (stabilize H r₀).maslovIndex (stabilizeChi H χ r₀)
      ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) D =
      H.maslovIndex χ x y D := by
  rw [maslovIndex_apply, maslovIndex_apply, eulerMeasure_stabilize,
    generatorPointMeasure_stabilize, generatorPointMeasure_stabilize]
  ring

/-- Spin^c-specific weak admissibility at a generator is invariant under stabilization at `r₀`. -/
@[simp, grind =]
theorem weaklyAdmissibleAt_stabilize_iff (χ : Region → ℤ) (r₀ : Region) (x : H.Generator) :
    (stabilize H r₀).WeaklyAdmissibleAt (stabilizeChi H χ r₀)
      ((stabilizeGeneratorEquiv H r₀).symm x) ↔ H.WeaklyAdmissibleAt χ x := by
  rw [weaklyAdmissibleAt_iff, weaklyAdmissibleAt_iff]
  simp only [periodicDomains_stabilize, maslovIndex_stabilize]

/-- Strong admissibility at a generator is invariant under stabilization at any region `r₀`. -/
@[simp, grind =]
theorem stronglyAdmissible_stabilize_iff (χ : Region → ℤ) (r₀ : Region) (x : H.Generator) :
    (stabilize H r₀).StronglyAdmissible (stabilizeChi H χ r₀)
      ((stabilizeGeneratorEquiv H r₀).symm x) ↔ H.StronglyAdmissible χ x := by
  rw [stronglyAdmissible_iff, stronglyAdmissible_iff]
  simp only [periodicDomains_stabilize, maslovIndex_stabilize]

/-- The subgroup of periodic Maslov indices at a generator is strictly preserved under
stabilization at any region `r₀`. -/
@[simp, grind =]
theorem periodicMaslovIndices_stabilize (χ : Region → ℤ) (r₀ : Region) (x : H.Generator) :
    (stabilize H r₀).periodicMaslovIndices (stabilizeChi H χ r₀)
      ((stabilizeGeneratorEquiv H r₀).symm x) = H.periodicMaslovIndices χ x := by
  ext q
  rw [mem_periodicMaslovIndices_iff, mem_periodicMaslovIndices_iff]
  simp only [periodicDomains_stabilize, maslovIndex_stabilize]

/-- Relative Maslov grading invariance under stabilization modulo `periodicMaslovIndices`. -/
theorem coe_relativeGrading_stabilize [Fintype Basepoint] [Subsingleton Basepoint]
    {χ : Region → ℤ} (r₀ : Region) (z : Basepoint)
    (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ)) (x y : H.Generator) :
    ((stabilize H r₀).relativeGrading (stabilizeChi H χ r₀)
        ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) :
      ℚ ⧸ H.periodicMaslovIndices χ x) =
      (H.relativeGrading χ x y : ℚ ⧸ H.periodicMaslovIndices χ x) := by
  by_cases hdom : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := hdom
    have hD' := (isDomainBetween_stabilize_iff H r₀ x y D).mpr hD
    have h1 := hD'.coe_relativeGrading_eq
      ((stabilize H r₀).maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton z
        (sum_stabilizeChi_sub_card_eq_two_sub_two_mul H r₀ hχ))
    rw [periodicMaslovIndices_stabilize H χ r₀ x, maslovIndex_stabilize H χ r₀ x y D] at h1
    simp only [stabilize_basepoint] at h1
    exact h1.trans (hD.coe_relativeGrading_eq
      (H.maslovIndex_sub_two_mul_sum_mem_periodicMaslovIndices_of_subsingleton z hχ)).symm
  · push Not at hdom
    have hdom' : ∀ D, ¬(stabilize H r₀).IsDomainBetween
        ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) D :=
      fun D hD ↦ hdom D ((isDomainBetween_stabilize_iff H r₀ x y D).mp hD)
    rw [relativeGrading_of_forall_not_isDomainBetween hdom',
      relativeGrading_of_forall_not_isDomainBetween hdom]

/-- Exact `ℚ`-valued relative Maslov grading invariance under stabilization when periodic Maslov
indices at `x` vanish. -/
theorem relativeGrading_stabilize [Fintype Basepoint] [Subsingleton Basepoint] {χ : Region → ℤ}
    (r₀ : Region) (z : Basepoint) (hχ : ∑ r, χ r - Fintype.card Point = 2 - 2 * (n : ℤ))
    {x y : H.Generator} (hP : ∀ P ∈ H.periodicDomains, H.maslovIndex χ x x P = 0) :
    (stabilize H r₀).relativeGrading (stabilizeChi H χ r₀)
      ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) =
      H.relativeGrading χ x y := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp (coe_relativeGrading_stabilize H r₀ z hχ x y)
  rwa [periodicMaslovIndices_eq_bot_iff.mpr hP, AddSubgroup.mem_bot, sub_eq_zero] at h

end FintypeRegion

/-- Niceness invariance when stabilizing inside a basepoint region: if `r₀` contains a basepoint,
then `IsNice` is preserved and reflected under `(stabilize H r₀, stabilizeChi H χ r₀)` because the
only modified region `r₀` is exempt from the non-basepoint bigon/square condition. -/
theorem isNice_stabilize_iff {χ : Region → ℤ} {r₀ : Region} (hb : ∃ z, H.basepoint z = r₀) :
    (stabilize H r₀).IsNice (stabilizeChi H χ r₀) ↔ H.IsNice χ := by
  obtain ⟨z₀, hz₀⟩ := hb
  rw [isNice_iff, isNice_iff]
  refine forall_congr' fun r ↦ ?_
  simp only [stabilize_basepoint]
  refine imp_congr_right fun hr ↦ ?_
  have hne : r ≠ r₀ := fun h ↦ hr z₀ (hz₀.trans h.symm)
  rw [stabilizeChi_of_ne H χ hne, cornerCount_stabilize_of_ne H hne]

end CornerAndEuler

/-- The subgroup of periodic Alexander values for any basepoint pair `(w, z)` is strictly preserved
under stabilization at any region `r₀`. -/
@[simp, grind =]
theorem periodicAlexanderValues_stabilize (r₀ : Region) (w z : Basepoint) :
    (stabilize H r₀).periodicAlexanderValues w z = H.periodicAlexanderValues w z := by
  ext k; simp [mem_periodicAlexanderValues_iff, funext_iff, Option.forall]

/-- Modulo `periodicAlexanderValues w z`, the relative Alexander grading of stabilized generators
coincides with `H.relativeAlexanderGrading w z x y`. -/
theorem coe_relativeAlexanderGrading_stabilize (r₀ : Region) (w z : Basepoint) (x y : H.Generator) :
    ((stabilize H r₀).relativeAlexanderGrading w z
        ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) :
      ℤ ⧸ H.periodicAlexanderValues w z) =
      (H.relativeAlexanderGrading w z x y : ℤ ⧸ H.periodicAlexanderValues w z) := by
  by_cases hdom : ∃ D, H.IsDomainBetween x y D
  · obtain ⟨D, hD⟩ := hdom
    have hD' := (isDomainBetween_stabilize_iff H r₀ x y D).mpr hD
    have h1 := hD'.coe_relativeAlexanderGrading_eq (w := w) (z := z)
    rw [periodicAlexanderValues_stabilize H r₀ w z, stabilize_basepoint, stabilize_basepoint] at h1
    exact h1.trans (hD.coe_relativeAlexanderGrading_eq (w := w) (z := z)).symm
  · push Not at hdom
    have hdom' : ∀ D, ¬(stabilize H r₀).IsDomainBetween
        ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) D :=
      fun D hD ↦ hdom D ((isDomainBetween_stabilize_iff H r₀ x y D).mp hD)
    rw [relativeAlexanderGrading_of_forall_not_isDomainBetween hdom',
      relativeAlexanderGrading_of_forall_not_isDomainBetween hdom]

/-- Exact `ℤ`-valued relative Alexander grading invariance under stabilization when
`periodicAlexanderValues w z = ⊥`. -/
theorem relativeAlexanderGrading_stabilize (r₀ : Region) {w z : Basepoint}
    (hA : H.periodicAlexanderValues w z = ⊥) (x y : H.Generator) :
    (stabilize H r₀).relativeAlexanderGrading w z
      ((stabilizeGeneratorEquiv H r₀).symm x) ((stabilizeGeneratorEquiv H r₀).symm y) =
      H.relativeAlexanderGrading w z x y := by
  have h := QuotientAddGroup.eq_iff_sub_mem.mp (coe_relativeAlexanderGrading_stabilize H r₀ w z x y)
  rwa [hA, AddSubgroup.mem_bot, sub_eq_zero] at h

/-- **Negative witness for `isNice_stabilize_iff` without basepoint hypothesis**: the genus-one
diagram `circleTimesSphere 0` (pointed in the annulus `0`) is nice for `![0, 1, 1]`, whereas
stabilizing in the non-basepoint bigon `1` drops `χ 1` from `1` to `0` (a punctured bigon with
`6` corners), breaking `IsNice`. -/
theorem isNice_circleTimesSphere_zero_and_not_isNice_stabilize_one :
    (circleTimesSphere 0).IsNice ![0, 1, 1] ∧
      ¬ (stabilize (circleTimesSphere 0) 1).IsNice
          (stabilizeChi (circleTimesSphere 0) ![0, 1, 1] 1) := by
  refine ⟨(isNice_circleTimesSphere_iff 0).mpr rfl, fun hnice ↦ ?_⟩
  have h1 := (isNice_iff.mp hnice) 1 (fun _ ↦ by simp)
  have hχ1 : stabilizeChi (circleTimesSphere 0) ![0, 1, 1] 1 1 = 0 := by simp
  omega

end MaslovAndNiceness

end PaperLib.HeegaardRegionSystem
