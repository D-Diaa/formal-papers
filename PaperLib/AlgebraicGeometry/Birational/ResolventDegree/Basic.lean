module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import PaperLib.AlgebraicGeometry.FiniteEtale.GenericallyFinitePushforward
public import PaperLib.AlgebraicGeometry.Variety.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Constructible.Basic

/-!
# Essential Dimension and Resolvent Degree of Morphisms of Varieties

This module develops the essential dimension `PaperLib.AlgebraicGeometry.essentialDim` and
resolvent degree `PaperLib.AlgebraicGeometry.resolventDegree` of generically finite morphisms of
algebraic varieties over a field `K`, together with the dominant resolvent degree
`PaperLib.AlgebraicGeometry.dominantResolventDegree` for arbitrary dominant morphisms via
Zariski-dense families of rational multisections.

## Main definitions

* `PaperLib.AlgebraicGeometry.HasEssentialDimLe`, `PaperLib.AlgebraicGeometry.essentialDim`:
  essential dimension bound and value for generically finite `K`-morphisms of `K`-varieties.
* `PaperLib.AlgebraicGeometry.chainComp`, `PaperLib.AlgebraicGeometry.HasResolventDegreeLe`,
  `PaperLib.AlgebraicGeometry.resolventDegree`: finite-tower resolvent degree bound and value.
* `PaperLib.AlgebraicGeometry.HasDominantResolventDegreeLe`,
  `PaperLib.AlgebraicGeometry.dominantResolventDegree`: resolvent degree of arbitrary dominant
  `K`-morphisms via rational multisections.

## Main results

* `PaperLib.AlgebraicGeometry.exists_nonempty_open_isFinite_of_isGenericallyFinite`: open finite
  shrinking of generically finite morphisms of varieties.
* `PaperLib.AlgebraicGeometry.hasEssentialDimLe_varietyDim`,
  `PaperLib.AlgebraicGeometry.HasEssentialDimLe.hasResolventDegreeLe`,
  `PaperLib.AlgebraicGeometry.HasEssentialDimLe.of_isBirational`,
  `PaperLib.AlgebraicGeometry.HasEssentialDimLe.of_birationalOver`,
  `PaperLib.AlgebraicGeometry.HasResolventDegreeLe.of_birationalOver`: dimension upper bounds and
  birational invariance.
* `PaperLib.AlgebraicGeometry.hasEssentialDimLe_zero_iff_isBirational`,
  `PaperLib.AlgebraicGeometry.hasResolventDegreeLe_zero_iff_isBirational`,
  `PaperLib.AlgebraicGeometry.one_le_resolventDegree_of_not_isBirational`: characterization of
  essential dimension and resolvent degree `0` over algebraically closed fields.
* `PaperLib.AlgebraicGeometry.genericPoint_Spec_eq_bot`,
  `PaperLib.AlgebraicGeometry.isGenericallyFinite_of_isBirational`,
  `PaperLib.AlgebraicGeometry.isVarietyOver_of_isFinite_target`,
  `PaperLib.AlgebraicGeometry.exists_nonempty_open_preimage_le_of_isGenericallyFinite`,
  `PaperLib.AlgebraicGeometry.isBirational_of_comp_left_of_isGenericallyFinite`,
  `PaperLib.AlgebraicGeometry.hasEssentialDimLe_cast_eq`,
  `PaperLib.AlgebraicGeometry.hasResolventDegreeLe_snoc_step`,
  `PaperLib.AlgebraicGeometry.hasEssentialDimLe_of_closed_pullback`,
  `PaperLib.AlgebraicGeometry.hasEssentialDimLe_comp_opens_of_closed_pullback`: transfer and
  pullback building blocks for tower composition (`Birational.ResolventDegree.Composition`).

## References

* J. Buhler and Z. Reichstein, *On the essential dimension of a finite group*, Compositio Math.
  106 (1997), 159–179 (`doi:10.1023/a:1000144403695`).
* Z. Reichstein, *On the notion of essential dimension for algebraic groups*, Transform. Groups 5
  (2000), 265–304 (`doi:10.1007/bf01679716`).
* A. S. Merkurjev, *Essential dimension: a survey*, Transform. Groups 18 (2013), 415–481
  (`doi:10.1007/s00031-013-9216-y`).
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Core Definitions: Essential Dimension and Resolvent Degree -/

section CoreDefs

/-- A morphism `f : X ⟶ Y` between `K`-schemes has essential dimension at most `d` if it is a
generically finite `K`-morphism of `K`-varieties that is birational over `Y` to a closed
subvariety `P ↪ W ×_Z U` of the pullback of a finite dominant `K`-morphism `g : W ⟶ Z` with
`Z.varietyDim K ≤ d` along a `K`-morphism `h : U ⟶ Z` from a nonempty open `U ⊆ Y`, such that
`πU : P ⟶ U` is dominant. -/
@[expose] def HasEssentialDimLe (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) (d : ℕ) : Prop :=
  IsGenericallyFinite f ∧ X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧
    Scheme.Hom.IsOver f (Spec (.of K)) ∧
  ∃ (U : Y.Opens) (_ : Nonempty U) (W Z : Scheme.{u})
      (instW : W.Over (Spec (.of K))) (instZ : Z.Over (Spec (.of K)))
      (_ : @Scheme.IsVarietyOver W K _ instW) (hZ : @Scheme.IsVarietyOver Z K _ instZ),
    @Scheme.varietyDim K _ Z instZ (@Scheme.IsVarietyOver.toIsIntegral Z K _ instZ hZ) ≤ d ∧
    ∃ (g : W ⟶ Z) (h : U.toScheme ⟶ Z),
      IsFinite g ∧ IsDominant g ∧
      @Scheme.Hom.IsOver _ _ g (Spec (.of K)) instW instZ ∧
      @Scheme.Hom.IsOver _ _ h (Spec (.of K)) _ instZ ∧
      ∃ (P : Scheme.{u}) (instP : P.Over (Spec (.of K))),
        @Scheme.IsVarietyOver P K _ instP ∧
        ∃ (πW : P ⟶ W) (πU : P ⟶ U.toScheme),
          IsDominant πU ∧
          @Scheme.Hom.IsOver _ _ πW (Spec (.of K)) instP instW ∧
          @Scheme.Hom.IsOver _ _ πU (Spec (.of K)) instP _ ∧
          ∃ hcomm : πW ≫ g = πU ≫ h,
            IsClosedImmersion (Limits.pullback.lift πW πU hcomm) ∧
            Scheme.BirationalOver (πU ≫ U.ι) f

/-- Characterization of `PaperLib.AlgebraicGeometry.HasEssentialDimLe`. -/
@[grind =]
theorem hasEssentialDimLe_iff (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) (d : ℕ) :
    HasEssentialDimLe K f d ↔
      IsGenericallyFinite f ∧ X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧
        Scheme.Hom.IsOver f (Spec (.of K)) ∧
      ∃ (U : Y.Opens) (_ : Nonempty U) (W Z : Scheme.{u})
          (instW : W.Over (Spec (.of K))) (instZ : Z.Over (Spec (.of K)))
          (_ : @Scheme.IsVarietyOver W K _ instW) (hZ : @Scheme.IsVarietyOver Z K _ instZ),
        @Scheme.varietyDim K _ Z instZ (@Scheme.IsVarietyOver.toIsIntegral Z K _ instZ hZ) ≤ d ∧
        ∃ (g : W ⟶ Z) (h : U.toScheme ⟶ Z),
          IsFinite g ∧ IsDominant g ∧
          @Scheme.Hom.IsOver _ _ g (Spec (.of K)) instW instZ ∧
          @Scheme.Hom.IsOver _ _ h (Spec (.of K)) _ instZ ∧
          ∃ (P : Scheme.{u}) (instP : P.Over (Spec (.of K))),
            @Scheme.IsVarietyOver P K _ instP ∧
            ∃ (πW : P ⟶ W) (πU : P ⟶ U.toScheme),
              IsDominant πU ∧
              @Scheme.Hom.IsOver _ _ πW (Spec (.of K)) instP instW ∧
              @Scheme.Hom.IsOver _ _ πU (Spec (.of K)) instP _ ∧
              ∃ hcomm : πW ≫ g = πU ≫ h,
                IsClosedImmersion (Limits.pullback.lift πW πU hcomm) ∧
                Scheme.BirationalOver (πU ≫ U.ι) f :=
  Iff.rfl

/-- Monotonicity of `HasEssentialDimLe` in the dimension bound. -/
theorem HasEssentialDimLe.mono {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {f : X ⟶ Y} {d₁ d₂ : ℕ}
    (hf : HasEssentialDimLe K f d₁) (hd : d₁ ≤ d₂) : HasEssentialDimLe K f d₂ := by
  rcases hf with ⟨hgf, hX, hY, hfK, U, hU, W, Z, instW, instZ, hW, hZ, hdim, rest⟩
  exact ⟨hgf, hX, hY, hfK, U, hU, W, Z, instW, instZ, hW, hZ, hdim.trans hd, rest⟩

/-- The essential dimension of a morphism `f : X ⟶ Y` of `K`-schemes, defined as the infimum of
all `d : ℕ` satisfying `HasEssentialDimLe K f d`. -/
noncomputable def essentialDim (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) : ℕ :=
  sInf {d | HasEssentialDimLe K f d}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.essentialDim`. -/
theorem essentialDim_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) :
    essentialDim K f = sInf {d | HasEssentialDimLe K f d} := by
  rfl

/-- Composition of a finite chain of morphisms `step i : E i.succ ⟶ E i.castSucc` from the top
scheme `E (Fin.last r)` down to the base `E 0`. -/
@[expose] def chainComp : ∀ {r : ℕ} {E : Fin (r + 1) → Scheme.{u}},
    (∀ i : Fin r, E i.succ ⟶ E i.castSucc) → (E (Fin.last r) ⟶ E 0)
  | 0, _, _ => 𝟙 _
  | r + 1, E, step =>
      step (Fin.last r) ≫
        chainComp (r := r) (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc)

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.chainComp` at length zero. -/
@[simp]
theorem chainComp_zero {E : Fin 1 → Scheme.{u}}
    (step : ∀ i : Fin 0, E i.succ ⟶ E i.castSucc) :
    chainComp step = 𝟙 (E 0) := by
  rfl

/-- Peeling off the top morphism `step (Fin.last r)` from `chainComp`. -/
theorem chainComp_succ {r : ℕ} {E : Fin (r + 2) → Scheme.{u}}
    (step : ∀ i : Fin (r + 1), E i.succ ⟶ E i.castSucc) :
    chainComp step =
      step (Fin.last r) ≫
        chainComp (r := r) (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc) := by
  rfl

/-- A morphism `f : X ⟶ Y` between `K`-schemes has resolvent degree at most `d` if it is a
generically finite `K`-morphism of `K`-varieties and there exist a nonempty open `U ⊆ Y`, a finite
tower `E r ⟶ ⋯ ⟶ E 0 ≅ U` of `K`-varieties whose step morphisms all have essential dimension at
most `d`, and a dominant `K`-morphism `toX : E r ⟶ X` compatible with `f`. -/
@[expose] def HasResolventDegreeLe (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) (d : ℕ) : Prop :=
  IsGenericallyFinite f ∧ X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧
    Scheme.Hom.IsOver f (Spec (.of K)) ∧
  ∃ (U : Y.Opens) (_ : Nonempty U) (r : ℕ) (E : Fin (r + 1) → Scheme.{u})
      (instE : ∀ i, (E i).Over (Spec (.of K))),
    (∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i)) ∧
    ∃ (e0 : E 0 ≅ U.toScheme),
      @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _ ∧
      ∃ (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc),
        (∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
          (instE i.succ) (instE i.castSucc) (step i) d) ∧
        ∃ (toX : E (Fin.last r) ⟶ X),
          @Scheme.Hom.IsOver _ _ toX (Spec (.of K)) (instE (Fin.last r)) _ ∧
          IsDominant toX ∧
          toX ≫ f = chainComp step ≫ e0.hom ≫ U.ι

/-- Characterization of `PaperLib.AlgebraicGeometry.HasResolventDegreeLe`. -/
@[grind =]
theorem hasResolventDegreeLe_iff (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) (d : ℕ) :
    HasResolventDegreeLe K f d ↔
      IsGenericallyFinite f ∧ X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧
        Scheme.Hom.IsOver f (Spec (.of K)) ∧
      ∃ (U : Y.Opens) (_ : Nonempty U) (r : ℕ) (E : Fin (r + 1) → Scheme.{u})
          (instE : ∀ i, (E i).Over (Spec (.of K))),
        (∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i)) ∧
        ∃ (e0 : E 0 ≅ U.toScheme),
          @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _ ∧
          ∃ (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc),
            (∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
              (instE i.succ) (instE i.castSucc) (step i) d) ∧
            ∃ (toX : E (Fin.last r) ⟶ X),
              @Scheme.Hom.IsOver _ _ toX (Spec (.of K)) (instE (Fin.last r)) _ ∧
              IsDominant toX ∧
              toX ≫ f = chainComp step ≫ e0.hom ≫ U.ι :=
  Iff.rfl

/-- Monotonicity of `HasResolventDegreeLe` in the degree bound. -/
theorem HasResolventDegreeLe.mono {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {f : X ⟶ Y} {d₁ d₂ : ℕ}
    (hf : HasResolventDegreeLe K f d₁) (hd : d₁ ≤ d₂) : HasResolventDegreeLe K f d₂ := by
  rcases hf with ⟨hgf, hX, hY, hfK, U, hU, r, E, instE, hE, e0, he0, step, hstep, toX, htoX⟩
  exact ⟨hgf, hX, hY, hfK, U, hU, r, E, instE, hE, e0, he0, step,
    fun i ↦ (hstep i).mono hd, toX, htoX⟩

/-- The resolvent degree of a generically finite morphism `f : X ⟶ Y` of `K`-varieties, defined as
the infimum of all `d : ℕ` satisfying `HasResolventDegreeLe K f d`. -/
noncomputable def resolventDegree (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) : ℕ :=
  sInf {d | HasResolventDegreeLe K f d}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.resolventDegree`. -/
theorem resolventDegree_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (f : X ⟶ Y) :
    resolventDegree K f = sInf {d | HasResolventDegreeLe K f d} := by
  rfl

/-- A dominant `K`-morphism `pi : X ⟶ Y` of `K`-varieties has dominant resolvent degree at most
`d` if `X` admits a Zariski-dense family of closed subvarieties `ι : M ⟶ X` (rational
multisections) such that `ι ≫ pi : M ⟶ Y` is generically finite of resolvent degree at most `d`.
-/
@[expose] def HasDominantResolventDegreeLe (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (pi : X ⟶ Y) (d : ℕ) : Prop :=
  X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧ Scheme.Hom.IsOver pi (Spec (.of K)) ∧ IsDominant pi ∧
  ∀ O : X.Opens, Nonempty O →
    ∃ (M : Scheme.{u}) (instM : M.Over (Spec (.of K))),
      @Scheme.IsVarietyOver M K _ instM ∧
      ∃ (ι : M ⟶ X),
        IsClosedImmersion ι ∧
        @Scheme.Hom.IsOver _ _ ι (Spec (.of K)) instM _ ∧
        (Set.range ι ∩ (O : Set X)).Nonempty ∧
        @HasResolventDegreeLe K _ M Y instM _ (ι ≫ pi) d

/-- Characterization of `PaperLib.AlgebraicGeometry.HasDominantResolventDegreeLe`. -/
@[grind =]
theorem hasDominantResolventDegreeLe_iff (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (pi : X ⟶ Y) (d : ℕ) :
    HasDominantResolventDegreeLe K pi d ↔
      X.IsVarietyOver K ∧ Y.IsVarietyOver K ∧ Scheme.Hom.IsOver pi (Spec (.of K)) ∧
        IsDominant pi ∧
      ∀ O : X.Opens, Nonempty O →
        ∃ (M : Scheme.{u}) (instM : M.Over (Spec (.of K))),
          @Scheme.IsVarietyOver M K _ instM ∧
          ∃ (ι : M ⟶ X),
            IsClosedImmersion ι ∧
            @Scheme.Hom.IsOver _ _ ι (Spec (.of K)) instM _ ∧
            (Set.range ι ∩ (O : Set X)).Nonempty ∧
            @HasResolventDegreeLe K _ M Y instM _ (ι ≫ pi) d :=
  Iff.rfl

/-- Monotonicity of `HasDominantResolventDegreeLe` in the degree bound. -/
theorem HasDominantResolventDegreeLe.mono {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {pi : X ⟶ Y} {d₁ d₂ : ℕ}
    (hpi : HasDominantResolventDegreeLe K pi d₁) (hd : d₁ ≤ d₂) :
    HasDominantResolventDegreeLe K pi d₂ := by
  rcases hpi with ⟨hX, hY, hpiK, hdom, hm⟩
  refine ⟨hX, hY, hpiK, hdom, fun O hO ↦ ?_⟩
  obtain ⟨M, instM, hM, ι, hci, hιK, hmeet, hrd⟩ := hm O hO
  exact ⟨M, instM, hM, ι, hci, hιK, hmeet, hrd.mono hd⟩

/-- The dominant resolvent degree of a dominant `K`-morphism `pi : X ⟶ Y` of `K`-varieties, defined
as the infimum of all `d : ℕ` satisfying `HasDominantResolventDegreeLe K pi d`. -/
noncomputable def dominantResolventDegree (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (pi : X ⟶ Y) : ℕ :=
  sInf {d | HasDominantResolventDegreeLe K pi d}

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.dominantResolventDegree`. -/
theorem dominantResolventDegree_def (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (pi : X ⟶ Y) :
    dominantResolventDegree K pi = sInf {d | HasDominantResolventDegreeLe K pi d} := by
  rfl

end CoreDefs

/-! ### 2. Open Finite Shrinking and Birational Transfer Helpers -/

section OpenFiniteShrinking

/-- Generic point of `Spec R` is `⊥` for any integral domain `R`. -/
theorem genericPoint_Spec_eq_bot (R : Type u) [CommRing R] [IsDomain R] :
    genericPoint (Spec (.of R)) = (⊥ : PrimeSpectrum R) :=
  (genericPoint_spec _).eq (by
    change closure {(⊥ : PrimeSpectrum R)} = Set.univ
    rw [PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot)

private lemma isDominant_morphismRestrict {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] (U : Y.Opens) [Nonempty U] :
    IsDominant (f ∣_ U) := by
  have : Nonempty (f ⁻¹ᵁ U) := f.nonempty_preimage_of_isDominant U
  have : IrreducibleSpace (f ⁻¹ᵁ U).toScheme := IsOpenImmersion.irreducibleSpace (f ⁻¹ᵁ U).ι
  have : IrreducibleSpace U.toScheme := IsOpenImmersion.irreducibleSpace U.ι
  rw [isDominant_iff_genericPoint_eq]
  apply U.ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply,
    genericPoint_eq_of_isOpenImmersion (f ⁻¹ᵁ U).ι, f.genericPoint_eq_of_isDominant,
    genericPoint_eq_of_isOpenImmersion U.ι]

private lemma isGenericallyFinite_of_birationalOver {X X' Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral X'] [IsIntegral Y]
    {f : X ⟶ Y} {f' : X' ⟶ Y} (hf : IsGenericallyFinite f) (hbir : Scheme.BirationalOver f f') :
    IsGenericallyFinite f' := by
  have := hf.isDominant; obtain ⟨e, he⟩ := hbir
  have he' : e.iso.hom ≫ e.target.ι ≫ f' = e.source.ι ≫ f := he
  have : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  have : Nonempty e.target := ⟨⟨_, e.dense_target.nonempty.some_mem⟩⟩
  have : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have : IsDominant (e.iso.hom ≫ e.target.ι ≫ f') := by rw [he']; infer_instance
  have : IsIntegral e.source.toScheme := isIntegral_of_isOpenImmersion e.source.ι
  have : IsIntegral e.target.toScheme := isIntegral_of_isOpenImmersion e.target.ι
  have hdom' : IsDominant f' := by
    rw [isDominant_iff_genericPoint_eq, ← genericPoint_eq_of_isOpenImmersion
      (e.iso.hom ≫ e.target.ι), ← Scheme.Hom.comp_apply (e.iso.hom ≫ e.target.ι) f']
    exact (e.iso.hom ≫ e.target.ι ≫ f').genericPoint_eq_of_isDominant
  refine ⟨inferInstance, inferInstance, hdom', ?_⟩
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  let _ : Algebra Y.functionField X'.functionField := f'.functionFieldMap.hom.toAlgebra
  have : IsBirational e.source.ι := inferInstance; have : IsBirational e.target.ι := inferInstance
  have : IsBirational e.iso.hom := inferInstance
  have hcongr {A B : Scheme.{u}} [IrreducibleSpace A] [IrreducibleSpace B]
      {g₁ g₂ : A ⟶ B} [IsDominant g₁] [IsDominant g₂] (h : g₁ = g₂) :
      g₁.functionFieldMap = g₂.functionFieldMap := by subst h; rfl
  have hff_eq := hcongr he'
  rw [Scheme.Hom.functionFieldMap_comp, Scheme.Hom.functionFieldMap_comp,
    Scheme.Hom.functionFieldMap_comp] at hff_eq
  let θ : X'.functionField ≃ₐ[Y.functionField] X.functionField :=
    AlgEquiv.ofRingEquiv (f := (IsBirational.functionFieldRingEquiv e.target.ι).trans
      ((IsBirational.functionFieldRingEquiv e.iso.hom).trans
        (IsBirational.functionFieldRingEquiv e.source.ι).symm)) fun y ↦ by
      change (IsBirational.functionFieldRingEquiv e.source.ι).symm
        (e.iso.hom.functionFieldMap (e.target.ι.functionFieldMap (f'.functionFieldMap y))) =
        f.functionFieldMap y
      rw [RingEquiv.symm_apply_eq]; exact ConcreteCategory.congr_hom hff_eq y
  have := hf.finiteDimensional_functionField
  exact Module.Finite.equiv θ.symm.toLinearEquiv

/-- Any integral scheme finite over a `K`-variety is a `K`-variety. -/
theorem isVarietyOver_of_isFinite_target {K : Type u} [Field K] {P U : Scheme.{u}}
    [U.Over (Spec (.of K))] [hU : U.IsVarietyOver K] [IsIntegral P] (π : P ⟶ U) [IsFinite π] :
    let _ : P.Over (Spec (.of K)) := ⟨π ≫ (U ↘ Spec (.of K))⟩; P.IsVarietyOver K :=
  let _ : P.Over (Spec (.of K)) := ⟨π ≫ (U ↘ Spec (.of K))⟩
  { toIsSeparated := MorphismProperty.comp_mem @IsSeparated π _ inferInstance hU.toIsSeparated
    toLocallyOfFiniteType :=
      MorphismProperty.comp_mem @LocallyOfFiniteType π _ inferInstance hU.toLocallyOfFiniteType
    toQuasiCompact :=
      MorphismProperty.comp_mem @QuasiCompact π _ inferInstance hU.toQuasiCompact
    toIsIntegral := ‹_› }

private lemma trdeg_residueField_lt_varietyDim_of_ne_genericPoint
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [hX : X.IsVarietyOver K] {x : X} (hx : have := hX.toIsIntegral; x ≠ genericPoint X) :
    have := hX.toIsIntegral; Algebra.trdeg K (X.residueField x) < (X.varietyDim K : Cardinal) := by
  have := hX.toIsIntegral
  obtain ⟨_, ⟨U', hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.Opens := U'; have hU' : IsAffineOpen U := hU; have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let _ : Algebra K Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
  have hft : Algebra.FiniteType K Γ(X, U) :=
    Scheme.Hom.finiteType_ΓSpecIso_inv_comp_appLE (X ↘ Spec (.of K)) hU'
  have : IsDomain Γ(X, U) :=
    (affine_isIntegral_iff Γ(X, U)).mp (isIntegral_of_isOpenImmersion hU'.fromSpec)
  have htower : IsScalarTower K Γ(X, U) X.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K X U)
  have hfrac := functionField_isFractionRing_of_isAffineOpen X U hU'
  have hdim_ring : ringKrullDim Γ(X, U) = X.varietyDim K := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing K Γ(X, U) X.functionField,
      Scheme.varietyDim_def]
  let y : Spec (.of Γ(X, U)) := hU'.isoSpec.hom ⟨x, hxU⟩
  have hy_from : hU'.fromSpec y = x := by
    have hcomp : hU'.isoSpec.hom ≫ hU'.isoSpec.inv = 𝟙 (Scheme.Opens.toScheme U) :=
      hU'.isoSpec.hom_inv_id
    have h2 : hU'.isoSpec.inv ≫ U.ι = hU'.fromSpec := by rw [IsAffineOpen.isoSpec_inv]; rfl
    calc
      hU'.fromSpec (hU'.isoSpec.hom ⟨x, hxU⟩)
          = (hU'.isoSpec.hom ≫ hU'.isoSpec.inv ≫ U.ι) ⟨x, hxU⟩ := by rw [h2]; rfl
      _ = x := by rw [← Category.assoc, hcomp, Category.id_comp]; rfl
  have hy_ne_bot : y.asIdeal ≠ ⊥ := fun hbot ↦ hx <| by
    have : IsDominant hU'.fromSpec := IsOpenImmersion.isDominant hU'.fromSpec
    have hy_eq : y = (⊥ : PrimeSpectrum Γ(X, U)) := PrimeSpectrum.ext hbot
    rw [← hy_from, hy_eq, ← genericPoint_Spec_eq_bot Γ(X, U)]
    exact hU'.fromSpec.genericPoint_eq_of_isDominant
  have := y.isPrime
  have hy_ht : 0 < y.asIdeal.height := pos_iff_ne_zero.mpr fun h0 ↦ hy_ne_bot <| by
    have hmin := Ideal.height_eq_zero_iff.mp h0
    rwa [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmin
  have hdim_form := Ideal.height_add_ringKrullDim_quotient_of_finiteType K y.asIdeal
  rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField K y.asIdeal, hdim_ring] at hdim_form
  have hlt_nat : (Algebra.trdeg K y.asIdeal.ResidueField).toNat < X.varietyDim K := by
    have h1 : (y.asIdeal.height : WithBot ℕ∞) +
        ((Algebra.trdeg K y.asIdeal.ResidueField).toNat : WithBot ℕ∞) =
        (X.varietyDim K : WithBot ℕ∞) := hdim_form
    have hht_lt : y.asIdeal.height ≠ ⊤ := fun htop ↦ by
      rw [htop] at h1
      have htop' : (⊤ : WithBot ℕ∞) = (X.varietyDim K : WithBot ℕ∞) := by
        simpa [WithBot.coe_top] using h1
      exact ENat.natCast_ne_top (X.varietyDim K) (WithBot.coe_inj.mp htop').symm
    lift y.asIdeal.height to ℕ using hht_lt with n hn
    have hnat : n + (Algebra.trdeg K y.asIdeal.ResidueField).toNat = X.varietyDim K := by
      exact_mod_cast h1
    have hnpos : 0 < n := Nat.cast_pos (α := ℕ∞).mp hy_ht; omega
  have : IsDomain (Γ(X, U) ⧸ y.asIdeal) :=
    (Ideal.Quotient.isDomain_iff_prime y.asIdeal).mpr y.isPrime
  have : FaithfulSMul K (Γ(X, U) ⧸ y.asIdeal) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have hft_quot : Algebra.FiniteType K (Γ(X, U) ⧸ y.asIdeal) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K y.asIdeal)
  have hlt_aleph : Algebra.trdeg K y.asIdeal.ResidueField < Cardinal.aleph0 := by
    have := trdeg_lt_aleph0_of_finiteType (R := K) (S := Γ(X, U) ⧸ y.asIdeal)
    have : Algebra.IsAlgebraic (Γ(X, U) ⧸ y.asIdeal) y.asIdeal.ResidueField :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    have htr := lift_trdeg_add_eq K (Γ(X, U) ⧸ y.asIdeal) y.asIdeal.ResidueField
    rw [trdeg_eq_zero (R := Γ(X, U) ⧸ y.asIdeal) (A := y.asIdeal.ResidueField),
      Cardinal.lift_zero, add_zero] at htr
    simp only [Cardinal.lift_id] at htr; rwa [← htr]
  have he := hU'.fromSpec.residueFieldAlgEquivOfIsOpenImmersion
    (CommRingCat.ofHom (algebraMap K Γ(X, U)))
    (hU'.fromSpec_comp_eq_SpecMap (X ↘ Spec (.of K))).symm y
  have htr_res : ∀ z : X, z = hU'.fromSpec y →
      Algebra.trdeg K (X.residueField z) = Algebra.trdeg K y.asIdeal.ResidueField := by
    rintro _ rfl; exact he.trdeg_eq
  rw [htr_res x hy_from.symm, ← Cardinal.cast_toNat_of_lt_aleph0 hlt_aleph]
  exact Nat.cast_lt.mpr hlt_nat

private noncomputable def functionFieldAlgEquivResidueFieldGenericPoint
    (K : Type u) [Field K] (Y : Scheme.{u}) [Y.Over (Spec (.of K))] [IsIntegral Y] :
    Y.functionField ≃ₐ[K] Y.residueField (genericPoint Y) := by
  have hbij : Function.Bijective (Y.residue (genericPoint Y)).hom :=
    ⟨(Y.residue (genericPoint Y)).hom.injective, IsLocalRing.residue_surjective⟩
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ hbij) fun c ↦ ?_
  change (Y.residue (genericPoint Y)) (Y.baseRingToFunctionField K c) =
    (Y.residue (genericPoint Y)).hom (Y.baseRingToStalk K (genericPoint Y) c)
  rw [Scheme.baseRingToFunctionField_apply, Scheme.baseRingToStalk_apply,
    ← Y.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := genericPoint Y) trivial _]

private lemma varietyDim_eq_of_isGenericallyFinite {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))] :
    X.varietyDim K = Y.varietyDim K := by
  have := hf.isDominant
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  have : FiniteDimensional Y.functionField X.functionField := hf.finiteDimensional_functionField
  have : IsScalarTower K Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.functionFieldMap_algebraMap K c).symm
  have : Algebra.IsAlgebraic Y.functionField X.functionField := Algebra.IsAlgebraic.of_finite _ _
  have htr := lift_trdeg_add_eq K Y.functionField X.functionField
  rw [trdeg_eq_zero (R := Y.functionField) (A := X.functionField),
    Cardinal.lift_zero, add_zero] at htr
  simp only [Cardinal.lift_id] at htr; rw [Scheme.varietyDim_def, Scheme.varietyDim_def, htr]

/-- Any nonempty open of the source of a generically finite morphism contains the preimage of a
nonempty target open. -/
theorem exists_nonempty_open_preimage_le_of_isGenericallyFinite
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))]
    (W : X.Opens) [Nonempty W] : ∃ (U : Y.Opens) (_ : Nonempty U), f ⁻¹ᵁ U ≤ W := by
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hf.isDominant
  have : IsNoetherian X := Scheme.IsVarietyOver.isNoetherian K
  have : IsNoetherian Y := Scheme.IsVarietyOver.isNoetherian K
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of K))) := by
      rw [comp_over f (Spec (.of K))]; exact hX.toLocallyOfFiniteType
    exact locallyOfFiniteType_of_comp f (Y ↘ Spec (.of K))
  have : QuasiCompact f := inferInstance
  let Z : Set X := (W : Set X)ᶜ
  have himg_cons : Topology.IsConstructible (f '' Z) := f.isConstructible_image
    ((show IsRetrocompact (W : Set X) from
      fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _).isConstructible W.isOpen).compl
  have hnot_dense : ¬ Dense (f '' Z) := fun hdense ↦ by
    obtain ⟨y, hy⟩ := (himg_cons.dense_interior hdense).nonempty
    obtain ⟨x, hxZ, hfx⟩ :=
      interior_subset ((genericPoint_specializes y).mem_open isOpen_interior hy)
    have hx_ne : x ≠ genericPoint X := fun heq ↦ hxZ <| heq ▸
      (genericPoint_specializes (Classical.arbitrary W).1).mem_open W.isOpen
        (Classical.arbitrary W).2
    have hlt := trdeg_residueField_lt_varietyDim_of_ne_genericPoint (K := K) hx_ne
    have hle : Algebra.trdeg K (Y.residueField (f x)) ≤ Algebra.trdeg K (X.residueField x) := by
      let ψ : Y.residueField (f x) →ₐ[K] X.residueField x :=
        { __ := (f.residueFieldMap x).hom, commutes' := fun c ↦ f.residueFieldMap_algebraMap K x c }
      let _ : Algebra (Y.residueField (f x)) (X.residueField x) := ψ.toRingHom.toAlgebra
      have : IsScalarTower K (Y.residueField (f x)) (X.residueField x) :=
        IsScalarTower.of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
      exact trdeg_le_of_injective ψ ψ.injective
    have htr_y : ∀ y : Y, y = genericPoint Y →
        Algebra.trdeg K (Y.residueField y) = Algebra.trdeg K Y.functionField := by
      rintro _ rfl; exact (functionFieldAlgEquivResidueFieldGenericPoint K Y).symm.trdeg_eq
    rw [htr_y (f x) hfx, ← Scheme.cast_varietyDim_eq_trdeg_functionField K,
      ← varietyDim_eq_of_isGenericallyFinite f hf] at hle
    exact (hle.trans_lt hlt).false
  have hne_compl : (closure (f '' Z) : Set Y)ᶜ.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    exact hnot_dense (dense_iff_closure_eq.mpr hempty)
  obtain ⟨u, hu⟩ := hne_compl
  refine ⟨⟨(closure (f '' Z))ᶜ, isClosed_closure.isOpen_compl⟩, ⟨⟨u, hu⟩⟩, fun x hx ↦ ?_⟩
  by_contra hnx; exact hx (subset_closure ⟨x, hnx, rfl⟩)

private lemma exists_poly_eval₂_eq_zero_of_isAlgebraic {A B K L : Type u}
    [CommRing A] [CommRing B] [Field K] [Field L] [IsDomain A]
    [Algebra A B] [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsFractionRing B L] [Algebra.IsAlgebraic K L] (b : B) :
    ∃ q : Polynomial A, q ≠ 0 ∧ q.eval₂ (algebraMap A B) b = 0 := by
  obtain ⟨P, hP0, hPb⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (algebraMap B L b)
  choose num den hPcoeff using fun n ↦
    (IsLocalization.exists_mk'_eq (nonZeroDivisors A) (P.coeff n)).imp
      fun num h ↦ h.imp fun den h' ↦ h'.symm
  let D : A := ∏ n ∈ P.support, (den n : A)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦ nonZeroDivisors.ne_zero (den n).2
  let q : Polynomial A := ∑ n ∈ P.support,
    Polynomial.monomial n (num n * ∏ m ∈ P.support.erase n, (den m : A))
  have hqmap : q.map (algebraMap A K) = Polynomial.C (algebraMap A K D) * P := by
    dsimp only [q]; rw [Polynomial.map_sum]; simp_rw [Polynomial.map_monomial]; ext n
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]; simp_rw [Polynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp only [Finsupp.single_eq_same, map_mul, map_prod, D]
        rw [hPcoeff n, ← Finset.mul_prod_erase P.support (fun m ↦ algebraMap A K (den m : A)) hn,
          IsFractionRing.mk'_eq_div, mul_comm (algebraMap A K ↑(den n)), mul_assoc,
          mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den n).2),
          mul_comm]
      · intro m _ hm; simp [hm]
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
      intro m hm; simp [show m ≠ n from fun h ↦ hn (h ▸ hm)]
  have hCD : Polynomial.C (algebraMap A K D) ≠ 0 := Polynomial.C_ne_zero.mpr
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hD0))
  refine ⟨q, fun h0 ↦ mul_ne_zero hCD hP0 (by rw [← hqmap, h0, Polynomial.map_zero]),
    IsFractionRing.injective B L ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  have hcomp : (algebraMap B L).comp (algebraMap A B) = (algebraMap K L).comp (algebraMap A K) :=
    RingHom.ext fun a ↦ by
      simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A B L,
        ← IsScalarTower.algebraMap_apply A K L]
  rw [hcomp, ← Polynomial.eval₂_map, hqmap, Polynomial.eval₂_mul]
  change _ * Polynomial.aeval (algebraMap B L b) P = 0; rw [hPb, mul_zero]

/-- **Open finite shrinking**: any generically finite `K`-morphism `f : X ⟶ Y` between `K`-varieties
restricts over some nonempty open `U : Y.Opens` to a finite dominant morphism `f ∣_ U`. -/
theorem exists_nonempty_open_isFinite_of_isGenericallyFinite
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))] :
    ∃ (U : Y.Opens) (_ : Nonempty U), IsFinite (f ∣_ U) ∧ IsDominant (f ∣_ U) := by
  classical
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hf.isDominant
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of K))) := by
      rw [comp_over f (Spec (.of K))]; exact hX.toLocallyOfFiniteType
    exact locallyOfFiniteType_of_comp f (Y ↘ Spec (.of K))
  obtain ⟨_, ⟨V₀', hV₀, rfl⟩, hηV₀, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint Y)) isOpen_univ
  let V₀ : Y.Opens := V₀'; have hV₀' : IsAffineOpen V₀ := hV₀
  have hη_fV₀ : genericPoint X ∈ f ⁻¹ᵁ V₀ := by
    rw [Scheme.Hom.mem_preimage, f.genericPoint_eq_of_isDominant]; exact hηV₀
  obtain ⟨_, ⟨W₀', hW₀, rfl⟩, hηW₀, hW₀_le'⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hη_fV₀ (f ⁻¹ᵁ V₀).isOpen
  let W₀ : X.Opens := W₀'; have hW₀' : IsAffineOpen W₀ := hW₀
  have hW₀_le : W₀ ≤ f ⁻¹ᵁ V₀ := hW₀_le'
  have : Nonempty W₀ := ⟨⟨genericPoint X, hηW₀⟩⟩
  obtain ⟨U₁, _, hU₁_le⟩ := exists_nonempty_open_preimage_le_of_isGenericallyFinite (K := K) f hf W₀
  have hηU₁V₀ : genericPoint Y ∈ U₁ ⊓ V₀ :=
    ⟨(genericPoint_specializes (Classical.arbitrary U₁).1).mem_open U₁.isOpen
      (Classical.arbitrary U₁).2, hηV₀⟩
  obtain ⟨a, ha_le, hη_a⟩ := hV₀'.exists_basicOpen_le ⟨genericPoint Y, hηU₁V₀⟩ hηV₀
  let V₁ : Y.Opens := Y.basicOpen a
  have hV₁ : IsAffineOpen V₁ := hV₀'.basicOpen a; have : Nonempty V₁ := ⟨⟨genericPoint Y, hη_a⟩⟩
  have hPre_le_W₀ : f ⁻¹ᵁ V₁ ≤ W₀ := (f.preimage_mono (ha_le.trans inf_le_left)).trans hU₁_le
  have hPre_eq : f ⁻¹ᵁ V₁ = X.basicOpen (f.appLE V₀ W₀ hW₀_le a) := by
    change f ⁻¹ᵁ Y.basicOpen a = _; rw [f.preimage_basicOpen a]
    have hres := X.basicOpen_res (f.app V₀ a) (homOfLE hW₀_le).op
    change X.basicOpen (f.appLE V₀ W₀ hW₀_le a) = W₀ ⊓ X.basicOpen (f.app V₀ a) at hres
    rw [hres, inf_eq_right.mpr (by rw [← f.preimage_basicOpen a]; exact hPre_le_W₀)]
  have hPre : IsAffineOpen (f ⁻¹ᵁ V₁) := hPre_eq ▸ hW₀'.basicOpen _
  have : Nonempty (f ⁻¹ᵁ V₁) := f.nonempty_preimage_of_isDominant V₁
  let _ : Algebra Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) := (f.app V₁).hom.toAlgebra
  have hft_A₁B₁ : Algebra.FiniteType Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) := by
    rw [← RingHom.finiteType_algebraMap, RingHom.algebraMap_toAlgebra, f.app_eq_appLE]
    exact f.finiteType_appLE hV₁ hPre le_rfl
  obtain ⟨s, hs⟩ := hft_A₁B₁.out
  have : IsDomain Γ(Y, V₁) :=
    (affine_isIntegral_iff Γ(Y, V₁)).mp (isIntegral_of_isOpenImmersion hV₁.fromSpec)
  have : IsDomain Γ(X, f ⁻¹ᵁ V₁) :=
    (affine_isIntegral_iff Γ(X, f ⁻¹ᵁ V₁)).mp (isIntegral_of_isOpenImmersion hPre.fromSpec)
  have := functionField_isFractionRing_of_isAffineOpen Y V₁ hV₁
  have := functionField_isFractionRing_of_isAffineOpen X (f ⁻¹ᵁ V₁) hPre
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  let _ : Algebra Γ(Y, V₁) X.functionField :=
    (Y.germToFunctionField V₁ ≫ f.functionFieldMap).hom.toAlgebra
  have : IsScalarTower Γ(Y, V₁) Y.functionField X.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) X.functionField := .of_algebraMap_eq fun r ↦ by
    change f.functionFieldMap (Y.germToFunctionField V₁ r) =
      X.germToFunctionField (f ⁻¹ᵁ V₁) (f.app V₁ r)
    rw [← CommRingCat.comp_apply, f.germToFunctionField_functionFieldMap V₁, CommRingCat.comp_apply]
  have : FiniteDimensional Y.functionField X.functionField := hf.finiteDimensional_functionField
  have : Algebra.IsAlgebraic Y.functionField X.functionField := Algebra.IsAlgebraic.of_finite _ _
  choose q hq0 hq_eval using fun b : s ↦ exists_poly_eval₂_eq_zero_of_isAlgebraic
    (A := Γ(Y, V₁)) (B := Γ(X, f ⁻¹ᵁ V₁)) (K := Y.functionField) (L := X.functionField) b.1
  let c : Γ(Y, V₁) := ∏ b : s, (q b).leadingCoeff
  have hc0 : c ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ Polynomial.leadingCoeff_ne_zero.mpr (hq0 b)
  let U : Y.Opens := Y.basicOpen c; have hUV₁ : U ≤ V₁ := Y.basicOpen_le c
  have hηU : genericPoint Y ∈ U := by
    rw [hV₁.mem_basicOpen_iff_notMem_primeIdealOf ⟨genericPoint Y, hη_a⟩ c]; intro hmem
    have hfrom : hV₁.fromSpec (⊥ : PrimeSpectrum Γ(Y, V₁)) = genericPoint Y := by
      have : IsDominant hV₁.fromSpec := IsOpenImmersion.isDominant hV₁.fromSpec
      rw [← genericPoint_Spec_eq_bot Γ(Y, V₁)]; exact hV₁.fromSpec.genericPoint_eq_of_isDominant
    have hpeq := hV₁.fromSpec.isOpenEmbedding.injective
      ((hV₁.fromSpec_primeIdealOf ⟨genericPoint Y, hη_a⟩).trans hfrom.symm)
    rw [congrArg PrimeSpectrum.asIdeal hpeq] at hmem; exact hc0 (Ideal.mem_bot.mp hmem)
  have : Nonempty U := ⟨⟨genericPoint Y, hηU⟩⟩
  have hU : IsAffineOpen U := hV₁.basicOpen c
  have hfU_eq : f ⁻¹ᵁ U = X.basicOpen (f.app V₁ c) := f.preimage_basicOpen c
  have hfU : IsAffineOpen (f ⁻¹ᵁ U) := hfU_eq ▸ hPre.basicOpen (f.app V₁ c)
  have hPre_le : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V₁ := f.preimage_mono hUV₁
  let _ : Algebra Γ(Y, V₁) Γ(Y, U) := (Y.presheaf.map (homOfLE hUV₁).op).hom.toAlgebra
  let _ : Algebra Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) :=
    (X.presheaf.map (homOfLE hPre_le).op).hom.toAlgebra
  let _ : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let _ : Algebra Γ(Y, V₁) Γ(X, f ⁻¹ᵁ U) :=
    (Y.presheaf.map (homOfLE hUV₁).op ≫ f.app U).hom.toAlgebra
  have : IsScalarTower Γ(Y, V₁) Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) := .of_algebraMap_eq fun r ↦ by
    change (f.app U) (Y.presheaf.map (homOfLE hUV₁).op r) =
      X.presheaf.map (homOfLE hPre_le).op (f.app V₁ r)
    rw [← CommRingCat.comp_apply, f.naturality (homOfLE hUV₁).op, CommRingCat.comp_apply]; rfl
  have hlocY : IsLocalization.Away c Γ(Y, U) := hV₁.isLocalization_basicOpen c
  have hlocX : IsLocalization.Away (algebraMap Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) c) Γ(X, f ⁻¹ᵁ U) := by
    let e : Γ(X, X.basicOpen (f.app V₁ c)) ≃ₐ[Γ(X, f ⁻¹ᵁ V₁)] Γ(X, f ⁻¹ᵁ U) :=
      AlgEquiv.ofRingEquiv
        (f := (X.presheaf.mapIso (eqToIso hfU_eq).op).commRingCatIsoToRingEquiv) fun r ↦ by
          change X.presheaf.map (eqToHom hfU_eq).op
            (X.presheaf.map (homOfLE (X.basicOpen_le _)).op r) =
            X.presheaf.map (homOfLE hPre_le).op r
          rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
    exact have := hPre.isLocalization_basicOpen (f.app V₁ c)
      IsLocalization.isLocalization_of_algEquiv (.powers (f.app V₁ c)) e
  have hint_s : ∀ b : s,
      _root_.IsIntegral Γ(Y, U) (algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) b.1) := fun b ↦ by
    have hunit_lc : IsUnit (algebraMap Γ(Y, V₁) Γ(Y, U) (q b).leadingCoeff) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun x : s ↦ (q x).leadingCoeff)
        (Finset.mem_univ b))) (IsLocalization.Away.algebraMap_isUnit c)
    have : IsDomain Γ(Y, U) :=
      (affine_isIntegral_iff Γ(Y, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
    have hmap_lc : ((q b).map (algebraMap Γ(Y, V₁) Γ(Y, U))).leadingCoeff =
        algebraMap Γ(Y, V₁) Γ(Y, U) (q b).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hunit_lc.ne_zero
    refine ⟨Polynomial.C (↑hunit_lc.unit⁻¹ : Γ(Y, U)) * (q b).map (algebraMap Γ(Y, V₁) Γ(Y, U)),
      by rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul' (by
          rw [Polynomial.leadingCoeff_C, hmap_lc]; exact ((Units.isUnit _).mul hunit_lc).ne_zero),
          Polynomial.leadingCoeff_C, hmap_lc]; exact hunit_lc.unit.inv_mul, ?_⟩
    have hcomm : (algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U)).comp (algebraMap Γ(Y, V₁) Γ(Y, U)) =
        (algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U)).comp (algebraMap Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁)) :=
      RingHom.ext fun r ↦ by
        simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(Y, U)
          Γ(X, f ⁻¹ᵁ U), ← IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U)]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomm, ← Polynomial.hom_eval₂, hq_eval b,
      map_zero, mul_zero]
  have hint_B₁ : ∀ b : Γ(X, f ⁻¹ᵁ V₁),
      _root_.IsIntegral Γ(Y, U) (algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) b) := fun b ↦ by
    refine Algebra.adjoin_induction (fun x hx ↦ hint_s ⟨x, hx⟩) (fun r ↦ ?_)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact hx.add hy)
      (fun _ _ _ _ hx hy ↦ by rw [map_mul]; exact hx.mul hy) (show b ∈ _ by rw [hs]; trivial)
    rw [← IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U),
      IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(Y, U) Γ(X, f ⁻¹ᵁ U)]; exact isIntegral_algebraMap
  have hint_all : Algebra.IsIntegral Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := ⟨fun x ↦ by
    obtain ⟨n, b, hx⟩ := IsLocalization.Away.surj (algebraMap Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) c) x
    have hunit_c : IsUnit (algebraMap Γ(Y, V₁) Γ(Y, U) c) := IsLocalization.Away.algebraMap_isUnit c
    let uc_inv : Γ(Y, U) := ↑hunit_c.unit⁻¹
    have hmul : algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) (uc_inv ^ n) *
        algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) (algebraMap Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) c) ^ n = 1 := by
      rw [map_pow, ← IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U),
        IsScalarTower.algebraMap_apply Γ(Y, V₁) Γ(Y, U) Γ(X, f ⁻¹ᵁ U), ← mul_pow, ← map_mul,
        ← hunit_c.unit_spec, Units.inv_mul, map_one, one_pow]
    rw [show x = algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) (uc_inv ^ n) *
        algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U) b by
      calc x = x * (algebraMap Γ(X, f ⁻¹ᵁ V₁) Γ(X, f ⁻¹ᵁ U)
            (algebraMap Γ(Y, V₁) Γ(X, f ⁻¹ᵁ V₁) c) ^ n *
            algebraMap Γ(Y, U) Γ(X, f ⁻¹ᵁ U) (uc_inv ^ n)) := by
              rw [mul_comm (_ ^ n), hmul, mul_one]
        _ = _ := by rw [← mul_assoc, hx, mul_comm]]
    exact isIntegral_algebraMap.mul (hint_B₁ b)⟩
  refine ⟨U, inferInstance, ?_, isDominant_morphismRestrict f U⟩
  have hfin_app : (f.app U).hom.Finite := by
    rw [RingHom.finite_iff_isIntegral_and_finiteType]
    exact ⟨algebraMap_isIntegral_iff.mpr hint_all,
      by rw [f.app_eq_appLE]; exact f.finiteType_appLE hU hfU le_rfl⟩
  have heq : hfU.isoSpec.inv ≫ (f ∣_ U) ≫ hU.isoSpec.hom = Spec.map (f.app U) := by
    rw [← cancel_mono hU.isoSpec.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      ← Category.assoc hfU.isoSpec.inv, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι,
      f.app_eq_appLE]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec f hU hfU le_rfl).symm
  have : MorphismProperty.RespectsIso @IsFinite.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (MorphismProperty.cancel_left_of_respectsIso @IsFinite.{u} hfU.isoSpec.inv _).mp
    ((MorphismProperty.cancel_right_of_respectsIso @IsFinite.{u} _ hU.isoSpec.hom).mp
      (heq ▸ (IsFinite.SpecMap_iff _).mpr hfin_app))

end OpenFiniteShrinking

/-! ### 3. Birational Invariance, Dimension Bounds, and Zero Characterization -/

section BirationalAndDimBounds

/-- Every birational morphism between integral schemes is generically finite. -/
theorem isGenericallyFinite_of_isBirational {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsBirational f] :
    IsGenericallyFinite f := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  let _ : Algebra Y.functionField X.functionField := f.functionFieldMap.hom.toAlgebra
  exact Module.Finite.of_surjective (Algebra.linearMap Y.functionField X.functionField) fun z ↦
    ⟨(IsBirational.functionFieldRingEquiv f).symm z,
      IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply f z⟩

private lemma isBirational_of_birationalOver {K : Type u} [Field K] {X X' Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hX' : Scheme.IsVarietyOver (X := X') K]
    [hY : Scheme.IsVarietyOver (X := Y) K]
    {f : X ⟶ Y} {f' : X' ⟶ Y}
    [Scheme.Hom.IsOver f' (Spec (.of K))]
    (hf : IsBirational f) (hbir : Scheme.BirationalOver f f') :
    IsBirational f' := by
  have := hX.toIsIntegral; have := hX'.toIsIntegral; have := hY.toIsIntegral
  have hf' : IsGenericallyFinite f' :=
    isGenericallyFinite_of_birationalOver (isGenericallyFinite_of_isBirational f) hbir
  have := hf'.isDominant; obtain ⟨e, he⟩ := hbir
  have : Nonempty e.target := ⟨⟨_, e.dense_target.nonempty.some_mem⟩⟩
  have : IsDominant e.source.ι := Opens.isDominant_ι e.dense_source
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have hbir_tf' : IsBirational (e.target.ι ≫ f') := by
    have h1 : IsBirational (e.iso.inv ≫ e.source.ι ≫ f) := inferInstance
    rwa [← (by rw [← (he : e.iso.hom ≫ e.target.ι ≫ f' = e.source.ι ≫ f), Iso.inv_hom_id_assoc] :
      e.iso.inv ≫ e.source.ι ≫ f = e.target.ι ≫ f')]
  obtain ⟨W, hW, _, hisoW⟩ := hbir_tf'.exists_isIso_morphismRestrict
  obtain ⟨U₁, hU₁, hU₁_le⟩ :=
    exists_nonempty_open_preimage_le_of_isGenericallyFinite (K := K) f' hf' e.target
  obtain ⟨u₁, hu₁⟩ := hU₁
  let V : Y.Opens := W ⊓ U₁
  have hηV : genericPoint Y ∈ V :=
    ⟨(genericPoint_specializes hW.nonempty.some).mem_open W.isOpen hW.nonempty.some_mem,
      (genericPoint_specializes u₁).mem_open U₁.isOpen hu₁⟩
  have : Nonempty V := ⟨⟨genericPoint Y, hηV⟩⟩
  have hiso_comp : IsIso ((e.target.ι ∣_ (f' ⁻¹ᵁ V)) ≫ (f' ∣_ V)) := by
    rw [← morphismRestrict_comp]
    exact IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
      hisoW inf_le_left
  have : IsIso (e.target.ι ∣_ (f' ⁻¹ᵁ V)) :=
    e.target.ι.isIso_morphismRestrict_of_le_opensRange
      (by rw [e.target.opensRange_ι]; exact (f'.preimage_mono inf_le_right).trans hU₁_le)
  obtain ⟨x, hx⟩ := f'.nonempty_preimage_of_isDominant V
  exact ⟨⟨V, V.isOpen.dense ⟨genericPoint Y, hηV⟩, (f' ⁻¹ᵁ V).isOpen.dense ⟨x, hx⟩,
    IsIso.of_isIso_comp_left (e.target.ι ∣_ (f' ⁻¹ᵁ V)) (f' ∣_ V)⟩⟩

private lemma isBirational_chainComp {r : ℕ} {E : Fin (r + 1) → Scheme.{u}}
    (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc) (hstep : ∀ i : Fin r, IsBirational (step i)) :
    IsBirational (chainComp step) := by
  induction r with
  | zero => rw [chainComp_zero]; exact IsBirational.of_isIso (𝟙 (E 0))
  | succ r ih =>
    rw [chainComp_succ]; have := hstep (Fin.last r)
    have hih : IsBirational (chainComp (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc)) :=
      ih (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc) (fun i ↦ hstep i.castSucc)
    exact IsBirational.comp (step (Fin.last r))
      (chainComp (E := fun i ↦ E i.castSucc) (fun i ↦ step i.castSucc))

private lemma isIso_pullback_snd_of_isIso {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsIso f] : IsIso (Limits.pullback.snd f g) := by
  refine ⟨⟨Limits.pullback.lift (g ≫ inv f) (𝟙 Y) (by simp), ?_, Limits.pullback.lift_snd _ _ _⟩⟩
  apply Limits.pullback.hom_ext <;> simp [← cancel_mono f, Limits.pullback.condition]

private lemma isIso_pullback_lift_of_snd_eq_id {W Z U : Scheme.{u}} {g : W ⟶ Z} {h : U ⟶ Z}
    [IsIso g] {πW : U ⟶ W} (hcomm : πW ≫ g = 𝟙 U ≫ h) :
    IsIso (Limits.pullback.lift πW (𝟙 U) hcomm) := by
  have := isIso_pullback_snd_of_isIso g h
  have : IsIso (Limits.pullback.lift πW (𝟙 U) hcomm ≫ Limits.pullback.snd g h) := by
    rw [Limits.pullback.lift_snd]; exact inferInstance
  exact IsIso.of_isIso_comp_right (Limits.pullback.lift πW (𝟙 U) hcomm) (Limits.pullback.snd g h)

private lemma isIso_pullback_lift_of_fst_eq_id {P Z U : Scheme.{u}} {g : P ⟶ Z} {h : U ⟶ Z}
    [IsIso h] {πU : P ⟶ U} (hcomm : 𝟙 P ≫ g = πU ≫ h) :
    IsIso (Limits.pullback.lift (𝟙 P) πU hcomm) := by
  have : IsIso (Limits.pullback.fst g h) := ⟨⟨Limits.pullback.lift (𝟙 P) (g ≫ inv h) (by simp),
    by apply Limits.pullback.hom_ext <;> simp [← cancel_mono h, Limits.pullback.condition],
    Limits.pullback.lift_fst _ _ _⟩⟩
  have : IsIso (Limits.pullback.lift (𝟙 P) πU hcomm ≫ Limits.pullback.fst g h) := by
    rw [Limits.pullback.lift_fst]; exact inferInstance
  exact IsIso.of_isIso_comp_right (Limits.pullback.lift (𝟙 P) πU hcomm) (Limits.pullback.fst g h)

private lemma isClosedImmersion_of_comp_eq_id_of_isSeparated {W V : Scheme.{u}} [V.IsSeparated]
    (g : V ⟶ W) (σ : W ⟶ V) (hσ : σ ≫ g = 𝟙 W) : IsClosedImmersion σ := by
  have hfork : σ ≫ (g ≫ σ) = σ ≫ 𝟙 V := by
    rw [← Category.assoc, hσ, Category.id_comp, Category.comp_id]
  let l := Limits.equalizer.lift σ hfork
  have hl : l ≫ Limits.equalizer.ι (g ≫ σ) (𝟙 V) = σ := Limits.equalizer.lift_ι _ _
  have : IsIso l := ⟨⟨Limits.equalizer.ι (g ≫ σ) (𝟙 V) ≫ g, by rw [← Category.assoc, hl, hσ], by
    rw [← cancel_mono (Limits.equalizer.ι (g ≫ σ) (𝟙 V)), Category.id_comp, Category.assoc,
      Category.assoc, hl, Limits.equalizer.condition, Category.comp_id]⟩⟩
  rw [← hl]; infer_instance

/-- Essential dimension bounds are invariant under `Y`-birational equivalence of sources. -/
theorem HasEssentialDimLe.of_birationalOver {K : Type u} [Field K] {X X' Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f : X ⟶ Y} {f' : X' ⟶ Y} {d : ℕ}
    (hf : HasEssentialDimLe K f d) [hX' : Scheme.IsVarietyOver (X := X') K]
    [hf'K : Scheme.Hom.IsOver f' (Spec (.of K))] (hbir : Scheme.BirationalOver f f') :
    HasEssentialDimLe K f' d := by
  rcases hf with ⟨hgf, hX, hY, _, U, hU, W, Z, instW, instZ, hW, hZ, hdim,
    g, h, hfin, hdom_g, hgK, hhK, P, instP, hP, πW, πU, hdom_πU, hπWK, hπUK, hcomm, hci, hbir_P⟩
  have := hX.toIsIntegral; have := hX'.toIsIntegral; have := hY.toIsIntegral
  exact ⟨isGenericallyFinite_of_birationalOver hgf hbir, hX', hY, hf'K, U, hU, W, Z, instW, instZ,
    hW, hZ, hdim, g, h, hfin, hdom_g, hgK, hhK, P, instP, hP, πW, πU, hdom_πU, hπWK, hπUK,
    hcomm, hci, hbir_P.trans hbir⟩

/-- Transport of `HasEssentialDimLe` along scheme equalities. -/
theorem hasEssentialDimLe_cast_eq {K : Type u} [Field K] {X X' Y Y' : Scheme.{u}}
    (hX : X' = X) (hY : Y' = Y)
    [instX : Scheme.Over X (Spec (.of K))] [instX' : Scheme.Over X' (Spec (.of K))]
    [instY : Scheme.Over Y (Spec (.of K))] [instY' : Scheme.Over Y' (Spec (.of K))]
    (hOX : eqToHom hX ≫ instX.hom = instX'.hom) (hOY : eqToHom hY ≫ instY.hom = instY'.hom)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf_eq : f' = eqToHom hX ≫ f ≫ eqToHom hY.symm)
    {d : ℕ} (hf : HasEssentialDimLe K f d) : HasEssentialDimLe K f' d := by
  subst hX hY hf_eq
  have h1 : instX = instX' := by cases instX; cases instX'; congr 1
  have h2 : instY = instY' := by cases instY; cases instY'; congr 1
  subst h1 h2; simpa using hf

private lemma chainComp_congr_eqToHom {r : ℕ} {E₁ E₂ : Fin (r + 1) → Scheme.{u}}
    (hE : ∀ i, E₂ i = E₁ i) (step₁ : ∀ i : Fin r, E₁ i.succ ⟶ E₁ i.castSucc) :
    chainComp (fun i : Fin r ↦ eqToHom (hE i.succ) ≫ step₁ i ≫ eqToHom (hE i.castSucc).symm) =
      eqToHom (hE (Fin.last r)) ≫ chainComp step₁ ≫ eqToHom (hE 0).symm := by
  induction r with
  | zero => simp [chainComp_zero]
  | succ r ih =>
    rw [chainComp_succ, chainComp_succ, ih (fun i ↦ hE i.castSucc) (fun i ↦ step₁ i.castSucc)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl

/-- Appending a step of essential dimension at most `d` to the top of a tower. -/
theorem hasResolventDegreeLe_snoc_step {K : Type u} [Field K] {d r : ℕ}
    {U_Y : Scheme.{u}} [Scheme.Over U_Y (Spec (.of K))]
    (E : Fin (r + 1) → Scheme.{u}) (instE : ∀ i, (E i).Over (Spec (.of K)))
    (hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i))
    (e0 : E 0 ≅ U_Y) (he0 : @Scheme.Hom.IsOver _ _ e0.hom (Spec (.of K)) (instE 0) _)
    (step : ∀ i : Fin r, E i.succ ⟶ E i.castSucc)
    (hstep : ∀ i : Fin r, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
      (instE i.succ) (instE i.castSucc) (step i) d)
    (T : Scheme.{u}) [instT : Scheme.Over T (Spec (.of K))] [hT : Scheme.IsVarietyOver (X := T) K]
    (bridge : T ⟶ E (Fin.last r))
    (hbridge : @HasEssentialDimLe K _ T (E (Fin.last r)) instT (instE (Fin.last r)) bridge d) :
    ∃ (E' : Fin (r + 2) → Scheme.{u}) (instE' : ∀ i, (E' i).Over (Spec (.of K))),
      (∀ i, @Scheme.IsVarietyOver (E' i) K _ (instE' i)) ∧
      ∃ (e0' : E' 0 ≅ U_Y), @Scheme.Hom.IsOver _ _ e0'.hom (Spec (.of K)) (instE' 0) _ ∧
      ∃ (step' : ∀ i : Fin (r + 1), E' i.succ ⟶ E' i.castSucc),
        (∀ i : Fin (r + 1), @HasEssentialDimLe K _ (E' i.succ) (E' i.castSucc)
          (instE' i.succ) (instE' i.castSucc) (step' i) d) ∧
        ∃ (hlast : E' (Fin.last (r + 1)) = T),
          eqToHom hlast ≫ instT.hom = (instE' (Fin.last (r + 1))).hom ∧
          chainComp step' ≫ e0'.hom = eqToHom hlast ≫ bridge ≫ chainComp step ≫ e0.hom := by
  let E' : Fin (r + 2) → Scheme.{u} := Fin.snoc (α := fun _ ↦ Scheme.{u}) E T
  have hcast : ∀ i : Fin (r + 1), E' i.castSucc = E i := fun i ↦ by simp [E']
  have hlast : E' (Fin.last (r + 1)) = T := by simp [E']
  let sE' : ∀ i : Fin (r + 2), E' i ⟶ Spec (.of K) := fun i ↦
    if h : i.val ≤ r then eqToHom (hcast ⟨i.val, Nat.lt_succ_of_le h⟩) ≫
      (instE ⟨i.val, Nat.lt_succ_of_le h⟩).hom
    else eqToHom (by rw [show i = Fin.last (r + 1) by ext; simp; omega]; exact hlast) ≫ instT.hom
  let instE' : ∀ i, (E' i).Over (Spec (.of K)) := fun i ↦ ⟨sE' i⟩
  have heq_cast : ∀ i : Fin (r + 1), eqToHom (hcast i) ≫ (instE i).hom = (instE' i.castSucc).hom :=
    fun i ↦ by
      have hi : i.castSucc.val ≤ r := Nat.le_of_lt_succ i.isLt
      change eqToHom (hcast i) ≫ _ = sE' i.castSucc; simp only [sE', hi, ↓reduceDIte]
  have heq_last : eqToHom hlast ≫ instT.hom = (instE' (Fin.last (r + 1))).hom := by
    change eqToHom hlast ≫ instT.hom = sE' (Fin.last (r + 1))
    simp only [sE', Fin.val_last, Nat.not_succ_le_self, ↓reduceDIte]
  have hE' : ∀ i, @Scheme.IsVarietyOver (E' i) K _ (instE' i) := fun i ↦ by
    by_cases h : i.val ≤ r
    · let j : Fin (r + 1) := ⟨i.val, Nat.lt_succ_of_le h⟩
      rw [show i = j.castSucc by ext; rfl]
      exact (@Scheme.isVarietyOver_iff_of_iso K _ (E' j.castSucc) (E j) (instE' j.castSucc)
        (instE j) (eqToIso (hcast j)) (by rw [@Scheme.Hom.isOver_iff]; exact heq_cast j)).mpr (hE j)
    · rw [show i = Fin.last (r + 1) by ext; simp only [Fin.val_last]; omega]
      exact (@Scheme.isVarietyOver_iff_of_iso K _ (E' (Fin.last (r + 1))) T
        (instE' (Fin.last (r + 1))) instT (eqToIso hlast)
        (by rw [@Scheme.Hom.isOver_iff]; exact heq_last)).mpr hT
  let step' : ∀ i : Fin (r + 1), E' i.succ ⟶ E' i.castSucc := fun i ↦
    if h : i.val < r then
      let j : Fin r := ⟨i.val, h⟩; eqToHom (hcast j.succ) ≫ step j ≫ eqToHom (hcast j.castSucc).symm
    else eqToHom (show E' i.succ = T by
        rw [show i = Fin.last r by ext; simp only [Fin.val_last]; omega]; exact hlast) ≫
      bridge ≫ eqToHom (show E (Fin.last r) = E' i.castSucc by
        rw [show i = Fin.last r by ext; simp only [Fin.val_last]; omega]
        exact (hcast (Fin.last r)).symm)
  have hstep' : ∀ i : Fin (r + 1), @HasEssentialDimLe K _ (E' i.succ) (E' i.castSucc)
      (instE' i.succ) (instE' i.castSucc) (step' i) d := fun i ↦ by
    by_cases h : i.val < r
    · let j : Fin r := ⟨i.val, h⟩
      exact hasEssentialDimLe_cast_eq (hcast j.succ) (hcast j.castSucc) (heq_cast j.succ)
        (heq_cast j.castSucc) (by simp only [step', h, ↓reduceDIte]; rfl) (hstep j)
    · have hi : i = Fin.last r := by ext; simp only [Fin.val_last]; omega
      exact hasEssentialDimLe_cast_eq (by rw [hi]; exact hlast)
        (by rw [hi]; exact hcast (Fin.last r)) (by subst hi; exact heq_last)
        (by subst hi; exact heq_cast (Fin.last r)) (by simp only [step', h, ↓reduceDIte]) hbridge
  let e0' : E' 0 ≅ U_Y := eqToIso (hcast 0) ≪≫ e0
  refine ⟨E', instE', hE', e0',
    ⟨(Category.assoc _ _ _).trans ((congrArg (eqToHom (hcast 0) ≫ ·) he0.comp_over).trans
      (heq_cast 0))⟩,
    step', hstep', hlast, heq_last, ?_⟩
  rw [chainComp_succ]
  have hsub : (fun j : Fin r ↦ step' j.castSucc) =
      (fun j : Fin r ↦ eqToHom (hcast j.succ) ≫ step j ≫ eqToHom (hcast j.castSucc).symm) := by
    funext j; simp only [step', Fin.val_castSucc, j.isLt, ↓reduceDIte]
  have hlast_s : step' (Fin.last r) =
      eqToHom hlast ≫ bridge ≫ eqToHom (hcast (Fin.last r)).symm := by
    simp only [step', Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [hlast_s, hsub, chainComp_congr_eqToHom hcast step]
  dsimp only [e0', Iso.trans_hom, eqToIso]; simp only [Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h0' : E' 0 = E 0 := hcast 0
  change eqToHom hlast ≫ bridge ≫ chainComp step ≫ eqToHom h0'.symm ≫ eqToHom h0' ≫ e0.hom = _
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Essential dimension is invariant under `Y`-birational equivalence of sources. -/
theorem essentialDim_eq_of_birationalOver {K : Type u} [Field K] {X X' Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f : X ⟶ Y} {f' : X' ⟶ Y} [Scheme.IsVarietyOver (X := X) K]
    [Scheme.IsVarietyOver (X := X') K] [Scheme.Hom.IsOver f (Spec (.of K))]
    [Scheme.Hom.IsOver f' (Spec (.of K))] (hbir : Scheme.BirationalOver f f') :
    essentialDim K f = essentialDim K f' := by
  rw [essentialDim_def, essentialDim_def]; congr 1; ext d
  exact ⟨fun hd ↦ hd.of_birationalOver hbir, fun hd ↦ hd.of_birationalOver hbir.symm⟩

/-- Every birational `K`-morphism between `K`-varieties has essential dimension `0`. -/
theorem HasEssentialDimLe.of_isBirational {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) [IsBirational f] [hfK : Scheme.Hom.IsOver f (Spec (.of K))] :
    HasEssentialDimLe K f 0 := by
  have := hX.toIsIntegral; have := hY.toIsIntegral
  let U : Y.Opens := ⊤; have : Nonempty U := ⟨⟨genericPoint Y, trivial⟩⟩
  have hS_var : (Spec (.of K)).IsVarietyOver K :=
    (Scheme.isAffineVarietyOver_spec_self K).toIsVarietyOver
  have hcomm : (U.toScheme ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) =
      𝟙 U.toScheme ≫ (U.toScheme ↘ Spec (.of K)) := by simp
  have : IsIso (Limits.pullback.lift (U.toScheme ↘ Spec (.of K)) (𝟙 U.toScheme) hcomm) :=
    isIso_pullback_lift_of_snd_eq_id hcomm
  have hbir : Scheme.BirationalOver (𝟙 U.toScheme ≫ U.ι) f := by
    rw [Category.id_comp]
    exact (U.birationalOver_of_dense (𝟙 Y) dense_univ).trans (IsBirational.birationalOver f).symm
  refine ⟨isGenericallyFinite_of_isBirational f, hX, hY, hfK, U, inferInstance,
    Spec (.of K), Spec (.of K), inferInstance, inferInstance, hS_var, hS_var,
    by rw [Scheme.varietyDim_spec_self], 𝟙 _, (U.toScheme ↘ Spec (.of K)),
    inferInstance, inferInstance, inferInstance, ⟨by rw [specOverSpec_over]; simp⟩,
    U.toScheme, inferInstance, inferInstance,
    (U.toScheme ↘ Spec (.of K)), 𝟙 U.toScheme, inferInstance,
    ⟨by rw [specOverSpec_over]; simp⟩, ⟨Category.id_comp _⟩, hcomm, inferInstance, hbir⟩

/-- Constructing `HasEssentialDimLe` over an ambient scheme from an open closed-pullback model. -/
theorem hasEssentialDimLe_comp_opens_of_closed_pullback {K : Type u} [Field K] {d : ℕ}
    {P Y' W Z : Scheme.{u}}
    [Scheme.Over P (Spec (.of K))] [Scheme.Over Y' (Spec (.of K))]
    [instW : Scheme.Over W (Spec (.of K))] [instZ : Scheme.Over Z (Spec (.of K))]
    [hP : Scheme.IsVarietyOver (X := P) K] [hY' : Scheme.IsVarietyOver (X := Y') K]
    [hW : Scheme.IsVarietyOver (X := W) K] [hZ : Scheme.IsVarietyOver (X := Z) K]
    (hdim : @Scheme.varietyDim K _ Z instZ hZ.toIsIntegral ≤ d)
    (V : Y'.Opens) (hV : Nonempty V) (g : W ⟶ Z) (h : V.toScheme ⟶ Z) [IsFinite g] [IsDominant g]
    [hgK : Scheme.Hom.IsOver g (Spec (.of K))] [hhK : Scheme.Hom.IsOver h (Spec (.of K))]
    (πW : P ⟶ W) (πU : P ⟶ V.toScheme) [IsFinite πU] [IsDominant πU]
    [hπUK : Scheme.Hom.IsOver (πU ≫ V.ι) (Spec (.of K))]
    (hcomm : πW ≫ g = πU ≫ h) (hci : IsClosedImmersion (Limits.pullback.lift πW πU hcomm)) :
    HasEssentialDimLe K (πU ≫ V.ι) d := by
  have := hP.toIsIntegral; have := hY'.toIsIntegral; have ⟨v₀, hv₀⟩ := hV
  have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨v₀, hv₀⟩)
  have : IsBirational V.ι := IsBirational.of_isOpenImmersion_of_isDominant V.ι
  have hgf_πU : IsGenericallyFinite (πU ≫ V.ι) :=
    (IsGenericallyFinite.of_isFinite_of_isDominant πU).comp
      (isGenericallyFinite_of_isBirational V.ι)
  have hπU_over : Scheme.Hom.IsOver πU (Spec (.of K)) :=
    ⟨by rw [← Scheme.Opens.ι_comp_over, ← Category.assoc, hπUK.comp_over]⟩
  have hπW_over : Scheme.Hom.IsOver πW (Spec (.of K)) :=
    ⟨by rw [← hgK.comp_over, ← Category.assoc, hcomm, Category.assoc, hhK.comp_over,
      hπU_over.comp_over]⟩
  exact ⟨hgf_πU, hP, hY', hπUK, V, hV, W, Z,
    instW, instZ, hW, hZ, hdim, g, h, ‹_›, ‹_›, hgK, hhK, P, inferInstance, hP,
    πW, πU, ‹_›, hπW_over, hπU_over, hcomm, hci, Scheme.BirationalOver.refl _⟩

/-- Constructing `HasEssentialDimLe` directly from a closed immersion into a pullback. -/
theorem hasEssentialDimLe_of_closed_pullback {K : Type u} [Field K] {d : ℕ}
    {P E W Z : Scheme.{u}}
    [Scheme.Over P (Spec (.of K))] [Scheme.Over E (Spec (.of K))]
    [instW : Scheme.Over W (Spec (.of K))] [instZ : Scheme.Over Z (Spec (.of K))]
    [hP : Scheme.IsVarietyOver (X := P) K] [hE : Scheme.IsVarietyOver (X := E) K]
    [hW : Scheme.IsVarietyOver (X := W) K] [hZ : Scheme.IsVarietyOver (X := Z) K]
    (hdim : @Scheme.varietyDim K _ Z instZ hZ.toIsIntegral ≤ d)
    (g : W ⟶ Z) (h : E ⟶ Z) [IsFinite g] [IsDominant g]
    [hgK : Scheme.Hom.IsOver g (Spec (.of K))] [hhK : Scheme.Hom.IsOver h (Spec (.of K))]
    (πW : P ⟶ W) (πU : P ⟶ E) [IsFinite πU] [IsDominant πU]
    [hπUK : Scheme.Hom.IsOver πU (Spec (.of K))]
    (hcomm : πW ≫ g = πU ≫ h) (hci : IsClosedImmersion (Limits.pullback.lift πW πU hcomm)) :
    HasEssentialDimLe K πU d := by
  have := hP.toIsIntegral; have := hE.toIsIntegral
  let T : E.Opens := ⊤
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E); have : Nonempty T := ⟨⟨e₀, trivial⟩⟩
  let h' : T.toScheme ⟶ Z := T.ι ≫ h
  have hh'K : h'.IsOver (Spec (.of K)) := by
    let _ := instZ
    rw [Scheme.Hom.isOver_iff, Category.assoc, comp_over h (Spec (.of K)),
      comp_over T.ι (Spec (.of K))]
  let πU' : P ⟶ T.toScheme := πU ≫ E.topIso.inv
  have hTι : T.ι = E.topIso.hom := rfl
  have hcomm' : πW ≫ g = πU' ≫ h' := by
    rw [hcomm]; dsimp only [πU', h']
    rw [Category.assoc, ← Category.assoc E.topIso.inv, hTι, Iso.inv_hom_id, Category.id_comp]
  have : IsIso (T.ι : T.toScheme ⟶ E) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, ⟨fun x ↦ ⟨⟨x, trivial⟩, rfl⟩⟩⟩
  let mp := Limits.pullback.map g h' g h (𝟙 W) T.ι (𝟙 Z) (by simp) (by simp [h'])
  have hpb_eq : Limits.pullback.lift πW πU' hcomm' ≫ mp = Limits.pullback.lift πW πU hcomm := by
    apply Limits.pullback.hom_ext <;> simp [mp, πU', hTι]
  have : IsIso mp := ⟨⟨Limits.pullback.map g h g h' (𝟙 W) (inv T.ι) (𝟙 Z) (by simp) (by simp [h']),
    by apply Limits.pullback.hom_ext <;> simp [mp], by apply Limits.pullback.hom_ext <;> simp [mp]⟩⟩
  have hci' : IsClosedImmersion (Limits.pullback.lift πW πU' hcomm') := by
    have : IsClosedImmersion (Limits.pullback.lift πW πU' hcomm' ≫ mp) := by
      rw [hpb_eq]; exact hci
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).mp this
  have hbir_πU : Scheme.BirationalOver (πU' ≫ T.ι) πU := by
    dsimp [πU']; rw [Category.assoc, hTι, Iso.inv_hom_id, Category.comp_id]
    exact Scheme.BirationalOver.refl πU
  have hπU'_over : Scheme.Hom.IsOver πU' (Spec (.of K)) :=
    ⟨by dsimp [πU']; rw [Category.assoc, ← Scheme.Opens.ι_comp_over, hTι, Iso.inv_hom_id_assoc,
      hπUK.comp_over]⟩
  have hπW_over : Scheme.Hom.IsOver πW (Spec (.of K)) :=
    ⟨by rw [← hgK.comp_over, ← Category.assoc, hcomm, Category.assoc, hhK.comp_over,
      hπUK.comp_over]⟩
  exact ⟨IsGenericallyFinite.of_isFinite_of_isDominant πU, hP, hE, hπUK, T, inferInstance, W, Z,
    instW, instZ, hW, hZ, hdim, g, h', inferInstance, inferInstance, hgK, hh'K, P, inferInstance,
    hP, πW, πU', inferInstance, hπW_over, hπU'_over, hcomm', hci', hbir_πU⟩

/-- A morphism of essential dimension at most `d` has resolvent degree at most `d` (witnessed by a
length-`1` tower). -/
theorem HasEssentialDimLe.hasResolventDegreeLe {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] {f : X ⟶ Y} {d : ℕ}
    (hf : HasEssentialDimLe K f d) : HasResolventDegreeLe K f d := by
  rcases hf with ⟨hgf, hX, hY, hfK, U, hU, W, Z, instW, instZ, hW, hZ, hdim,
    g, h, hfin, hdom_g, hgK, hhK, P, instP, hP, πW, πU, hdom_πU, hπWK, hπUK, hcomm, hci, hbir⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hP.toIsIntegral; have : Nonempty U := hU
  have : IsFinite g := hfin
  have : IsFinite πU := by rw [← Limits.pullback.lift_snd πW πU hcomm]; infer_instance
  have hed_πU : @HasEssentialDimLe K _ P U.toScheme instP _ πU d :=
    @hasEssentialDimLe_of_closed_pullback K _ d P U.toScheme W Z instP _ instW instZ hP
      inferInstance hW hZ hdim g h hfin hdom_g hgK hhK πW πU inferInstance hdom_πU
      hπUK hcomm hci
  obtain ⟨e, he⟩ := hbir
  have hne_src : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  let E : Fin 2 → Scheme.{u} := fun i ↦ match i with | 0 => U.toScheme | 1 => e.source.toScheme
  let instE : ∀ i, (E i).Over (Spec (.of K)) := fun i ↦ match i with
    | 0 => inferInstance | 1 => ⟨e.source.ι ≫ (let _ := instP; P ↘ Spec (.of K))⟩
  have hE : ∀ i, @Scheme.IsVarietyOver (E i) K _ (instE i) := fun i ↦ match i with
    | 0 => inferInstance | 1 => @Scheme.instIsVarietyOverOpens K _ P instP hP e.source hne_src
  let step : ∀ i : Fin 1, E i.succ ⟶ E i.castSucc := fun i ↦ match i with | 0 => e.source.ι ≫ πU
  have hstep : ∀ i : Fin 1, @HasEssentialDimLe K _ (E i.succ) (E i.castSucc)
      (instE i.succ) (instE i.castSucc) (step i) d := fun i ↦ by
    fin_cases i
    exact @HasEssentialDimLe.of_birationalOver K _ P e.source.toScheme U.toScheme
      instP (instE 1) inferInstance πU (e.source.ι ≫ πU) d hed_πU (hE 1)
      (by rw [@Scheme.Hom.isOver_iff, Category.assoc, hπUK.comp_over]; rfl)
      ((@Scheme.Opens.birationalOver_of_dense P U.toScheme e.source πU e.dense_source).symm)
  let toX : E (Fin.last 1) ⟶ X := e.iso.hom ≫ e.target.ι
  have htoXK : @Scheme.Hom.IsOver _ _ toX (Spec (.of K)) (instE (Fin.last 1)) _ := by
    rw [Scheme.Hom.isOver_iff]
    calc (e.iso.hom ≫ e.target.ι) ≫ (X ↘ Spec (.of K))
        = (e.iso.hom ≫ e.target.ι ≫ f) ≫ (Y ↘ Spec (.of K)) := by
          simp only [comp_over f (Spec (.of K)), Category.assoc]
      _ = (e.source.ι ≫ πU ≫ U.ι) ≫ (Y ↘ Spec (.of K)) := by rw [he]
      _ = e.source.ι ≫ (let _ := instP; P ↘ Spec (.of K)) := by
          simp only [Category.assoc, Scheme.Opens.ι_comp_over, hπUK.comp_over]
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have hcompat : toX ≫ f = chainComp step ≫ (Iso.refl (E 0)).hom ≫ U.ι := by
    simpa [chainComp_succ, chainComp_zero, toX, step, Category.assoc] using he
  exact ⟨hgf, hX, hY, hfK, U, hU, 1, E, instE, hE, Iso.refl _, ⟨Category.id_comp _⟩, step, hstep,
    toX, htoXK, inferInstance, hcompat⟩

/-- Resolvent degree bounds are invariant under `Y`-birational equivalence of sources. -/
theorem HasResolventDegreeLe.of_birationalOver {K : Type u} [Field K] {X X' Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f : X ⟶ Y} {f' : X' ⟶ Y} {d : ℕ}
    (hf : HasResolventDegreeLe K f d) [hX' : Scheme.IsVarietyOver (X := X') K]
    [hf'K : Scheme.Hom.IsOver f' (Spec (.of K))] (hbir : Scheme.BirationalOver f f') :
    HasResolventDegreeLe K f' d := by
  have hbir' : Scheme.BirationalOver f f' := hbir
  rcases hf with ⟨hgf, hX, hY, _, U, hU, r, E, instE, hE, e0, he0, step, hstep,
    toX, htoXK, hdom_toX, hcompat⟩
  have := hX.toIsIntegral; have := hX'.toIsIntegral; have := hY.toIsIntegral
  obtain ⟨e, he⟩ := hbir
  let V : (E (Fin.last r)).Opens := toX ⁻¹ᵁ e.source
  have : Nonempty e.source := ⟨⟨_, e.dense_source.nonempty.some_mem⟩⟩
  have hneV : Nonempty V := toX.nonempty_preimage_of_isDominant e.source
  have ⟨v₀, hv₀⟩ := hneV; have : Nonempty U := hU; let _ := instE (Fin.last r)
  have hV_var : V.toScheme.IsVarietyOver K :=
    @Scheme.instIsVarietyOverOpens K _ (E (Fin.last r)) (instE (Fin.last r))
      (hE (Fin.last r)) V hneV
  have hV_ed : @HasEssentialDimLe K _ V.toScheme (E (Fin.last r))
      inferInstance (instE (Fin.last r)) V.ι d := by
    have : IsIntegral (E (Fin.last r)) := (hE (Fin.last r)).toIsIntegral
    have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨v₀, hv₀⟩)
    exact (@HasEssentialDimLe.of_isBirational K _ V.toScheme (E (Fin.last r))
      inferInstance (instE (Fin.last r)) hV_var (hE (Fin.last r)) V.ι _
      ((Scheme.Hom.isOver_iff (Spec (.of K))).mpr rfl)).mono (Nat.zero_le d)
  obtain ⟨E', instE', hE', e0', he0', step', hstep', hlast, htopK, hchain⟩ :=
    hasResolventDegreeLe_snoc_step E instE hE e0 he0 step hstep V.toScheme V.ι hV_ed
  let toX' : E' (Fin.last (r + 1)) ⟶ X' :=
    eqToHom hlast ≫ (toX ∣_ e.source) ≫ e.iso.hom ≫ e.target.ι
  have htoX'K : @Scheme.Hom.IsOver _ _ toX' (Spec (.of K)) (instE' (Fin.last (r + 1))) _ := by
    rw [@Scheme.Hom.isOver_iff]
    calc toX' ≫ (X' ↘ Spec (.of K))
        = eqToHom hlast ≫ (toX ∣_ e.source) ≫ (e.iso.hom ≫ e.target.ι ≫ f') ≫
            (Y ↘ Spec (.of K)) := by simp only [toX', comp_over f' (Spec (.of K)), Category.assoc]
      _ = eqToHom hlast ≫ (toX ∣_ e.source) ≫ (e.source.ι ≫ f) ≫ (Y ↘ Spec (.of K)) := by rw [he]
      _ = eqToHom hlast ≫ (V.toScheme ↘ Spec (.of K)) := by
          simp only [Category.assoc, comp_over f (Spec (.of K))]
          rw [← Category.assoc (toX ∣_ e.source), morphismRestrict_ι, Category.assoc,
            htoXK.comp_over]; rfl
      _ = let _ := instE' (Fin.last (r + 1)); E' (Fin.last (r + 1)) ↘ Spec (.of K) := htopK
  have : IsIntegral (E (Fin.last r)) := (hE (Fin.last r)).toIsIntegral
  have : IsDominant (toX ∣_ e.source) := isDominant_morphismRestrict toX e.source
  have : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have hcompat' : toX' ≫ f' = chainComp step' ≫ e0'.hom ≫ U.ι := by
    calc toX' ≫ f'
        = eqToHom hlast ≫ (toX ∣_ e.source) ≫ (e.iso.hom ≫ e.target.ι ≫ f') := by
          simp only [toX', Category.assoc]
      _ = eqToHom hlast ≫ V.ι ≫ toX ≫ f := by
          rw [he, ← Category.assoc (toX ∣_ e.source), morphismRestrict_ι, Category.assoc]
      _ = (eqToHom hlast ≫ V.ι ≫ chainComp step ≫ e0.hom) ≫ U.ι := by
          rw [hcompat]; simp only [Category.assoc]
      _ = chainComp step' ≫ e0'.hom ≫ U.ι := by rw [← hchain, Category.assoc]
  exact ⟨isGenericallyFinite_of_birationalOver hgf hbir', hX', hY, hf'K, U, hU, r + 1, E',
    instE', hE', e0', he0', step', hstep', toX', htoX'K, inferInstance, hcompat'⟩

/-- Resolvent degree is invariant under `Y`-birational equivalence of sources. -/
theorem resolventDegree_eq_of_birationalOver {K : Type u} [Field K] {X X' Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over X' (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {f : X ⟶ Y} {f' : X' ⟶ Y} [Scheme.IsVarietyOver (X := X) K]
    [Scheme.IsVarietyOver (X := X') K] [Scheme.Hom.IsOver f (Spec (.of K))]
    [Scheme.Hom.IsOver f' (Spec (.of K))] (hbir : Scheme.BirationalOver f f') :
    resolventDegree K f = resolventDegree K f' := by
  rw [resolventDegree_def, resolventDegree_def]; congr 1; ext d
  exact ⟨fun hd ↦ hd.of_birationalOver hbir, fun hd ↦ hd.of_birationalOver hbir.symm⟩

/-- Every generically finite `K`-morphism `f : X ⟶ Y` of `K`-varieties has essential dimension at
most `Y.varietyDim K`. -/
theorem hasEssentialDimLe_varietyDim {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [hfK : Scheme.Hom.IsOver f (Spec (.of K))] :
    have : IsIntegral Y := hY.toIsIntegral
    HasEssentialDimLe K f (Y.varietyDim K) := by
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hf.isDominant
  obtain ⟨U, hU, hfin, hdom⟩ := exists_nonempty_open_isFinite_of_isGenericallyFinite (K := K) f hf
  have : Nonempty U := hU; obtain ⟨p₀, hp₀⟩ := f.nonempty_preimage_of_isDominant U
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨p₀, hp₀⟩⟩
  have hcomm : 𝟙 (f ⁻¹ᵁ U).toScheme ≫ (f ∣_ U) = (f ∣_ U) ≫ 𝟙 U.toScheme := by simp
  have : IsIso (Limits.pullback.lift (𝟙 (f ⁻¹ᵁ U).toScheme) (f ∣_ U) hcomm) :=
    isIso_pullback_lift_of_fst_eq_id hcomm
  have hgfK : (f ∣_ U).IsOver (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff]; change (f ∣_ U) ≫ U.ι ≫ (Y ↘ Spec (.of K)) = _
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over f (Spec (.of K))]; rfl
  have hbir : Scheme.BirationalOver ((f ∣_ U) ≫ U.ι) f := by
    rw [morphismRestrict_ι]
    exact (f ⁻¹ᵁ U).birationalOver_of_dense f ((f ⁻¹ᵁ U).isOpen.dense ⟨p₀, hp₀⟩)
  exact ⟨hf, hX, hY, hfK, U, hU, (f ⁻¹ᵁ U).toScheme, U.toScheme,
    inferInstance, inferInstance, inferInstance, inferInstance, (Scheme.varietyDim_opens K U).le,
    f ∣_ U, 𝟙 U.toScheme, hfin, hdom, hgfK, inferInstance,
    (f ⁻¹ᵁ U).toScheme, inferInstance, inferInstance,
    𝟙 _, f ∣_ U, hdom, inferInstance, hgfK, hcomm, inferInstance, hbir⟩

/-- Essential dimension of a generically finite `K`-morphism is at most `Y.varietyDim K`. -/
theorem essentialDim_le_varietyDim {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))] :
    have : IsIntegral Y := hY.toIsIntegral
    essentialDim K f ≤ Y.varietyDim K :=
  have := hY.toIsIntegral; Nat.sInf_le (hasEssentialDimLe_varietyDim f hf)

/-- Resolvent degree is at most essential dimension. -/
theorem resolventDegree_le_essentialDim {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))] :
    resolventDegree K f ≤ essentialDim K f :=
  have := hY.toIsIntegral
  Nat.sInf_le (Nat.sInf_mem (s := {d | HasEssentialDimLe K f d})
    ⟨Y.varietyDim K, hasEssentialDimLe_varietyDim f hf⟩).hasResolventDegreeLe

/-- Resolvent degree of a generically finite `K`-morphism is at most `Y.varietyDim K`. -/
theorem resolventDegree_le_varietyDim {K : Type u} [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))] :
    have : IsIntegral Y := hY.toIsIntegral
    resolventDegree K f ≤ Y.varietyDim K :=
  have := hY.toIsIntegral
  (resolventDegree_le_essentialDim f hf).trans (essentialDim_le_varietyDim f hf)

private lemma isIso_over_of_varietyDim_eq_zero {K : Type u} [Field K] [IsAlgClosed K]
    (Z : Scheme.{u}) [Scheme.Over Z (Spec (.of K))] [hZ : Z.IsVarietyOver K]
    (hdim : @Scheme.varietyDim K _ Z _ hZ.toIsIntegral = 0) : IsIso (Z ↘ Spec (.of K)) := by
  have := hZ.toIsIntegral
  have hsub : Subsingleton Z := (Scheme.varietyDim_eq_zero_iff_subsingleton K).mp hdim
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨_, ⟨U', hU', rfl⟩, hz₀, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z₀) isOpen_univ
  let U : Z.Opens := U'; have hU : IsAffineOpen U := hU'; have : Nonempty U := ⟨⟨z₀, hz₀⟩⟩
  have hiso_U : IsIso U.ι := (isIso_iff_isOpenImmersion_and_surjective U.ι).mpr
    ⟨inferInstance, ⟨fun z ↦ ⟨⟨z₀, hz₀⟩, Subsingleton.elim z₀ z⟩⟩⟩
  let _ : Algebra K Γ(Z, U) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (Z ↘ Spec (.of K)).appLE ⊤ U le_top).hom.toAlgebra
  have : IsDomain Γ(Z, U) :=
    (affine_isIntegral_iff Γ(Z, U)).mp (isIntegral_of_isOpenImmersion hU.fromSpec)
  have : IsScalarTower K Γ(Z, U) Z.functionField :=
    .of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE K Z U)
  have := functionField_isFractionRing_of_isAffineOpen Z U hU
  have halg : Algebra.IsAlgebraic K Z.functionField := by
    rw [← trdeg_eq_zero_iff]
    have hcast : (Z.varietyDim K : Cardinal) = Algebra.trdeg K Z.functionField :=
      Scheme.cast_varietyDim_eq_trdeg_functionField K
    rw [hdim, Nat.cast_zero] at hcast; exact hcast.symm
  have : IsIso (CommRingCat.ofHom (algebraMap K Γ(Z, U))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨RingHom.injective _, fun a ↦ by
      obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
        (K := Z.functionField)).2 (algebraMap Γ(Z, U) Z.functionField a)
      exact ⟨c, IsFractionRing.injective Γ(Z, U) Z.functionField (by
        change algebraMap Γ(Z, U) Z.functionField (algebraMap K Γ(Z, U) c) = _
        rw [← IsScalarTower.algebraMap_apply K Γ(Z, U) Z.functionField, hc])⟩⟩
  have : IsIso hU.fromSpec := by rw [← hU.isoSpec_inv_ι]; infer_instance
  have : IsIso (hU.fromSpec ≫ (Z ↘ Spec (.of K))) := by
    rw [hU.fromSpec_comp_eq_SpecMap (Z ↘ Spec (.of K))]; infer_instance
  exact IsIso.of_isIso_comp_left hU.fromSpec (Z ↘ Spec (.of K))

/-- Left cancellation of birationality for generically finite morphisms of `K`-varieties. -/
theorem isBirational_of_comp_left_of_isGenericallyFinite {K : Type u} [Field K]
    {E X Y : Scheme.{u}} [Scheme.Over E (Spec (.of K))] [Scheme.Over X (Spec (.of K))]
    [Scheme.Over Y (Spec (.of K))] [hE : Scheme.IsVarietyOver (X := E) K]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (toX : E ⟶ X) (f : X ⟶ Y) (hf : IsGenericallyFinite f)
    [Scheme.Hom.IsOver f (Spec (.of K))]
    [hcomp : IsBirational (toX ≫ f)] : IsBirational f := by
  have := hE.toIsIntegral; have := hX.toIsIntegral; have := hY.toIsIntegral; have := hf.isDominant
  obtain ⟨W, hW, _, hisoW⟩ := hcomp.exists_isIso_morphismRestrict
  obtain ⟨w₀, hw₀⟩ := hW.nonempty; have : Nonempty W := ⟨⟨w₀, hw₀⟩⟩
  obtain ⟨v₀, hv₀⟩ := f.nonempty_preimage_of_isDominant W
  have : Nonempty (f ⁻¹ᵁ W) := ⟨⟨v₀, hv₀⟩⟩
  have : IsIso ((toX ∣_ (f ⁻¹ᵁ W)) ≫ (f ∣_ W)) := by rw [← morphismRestrict_comp]; exact hisoW
  let σ := inv ((toX ∣_ (f ⁻¹ᵁ W)) ≫ (f ∣_ W)) ≫ (toX ∣_ (f ⁻¹ᵁ W))
  have hσ : σ ≫ (f ∣_ W) = 𝟙 W.toScheme := by dsimp [σ]; rw [Category.assoc, IsIso.inv_hom_id]
  have hsepX : X.IsSeparated := Scheme.IsVarietyOver.isSeparated_scheme K
  have hsepV : (f ⁻¹ᵁ W).toScheme.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (f ⁻¹ᵁ W).ι]; infer_instance⟩
  have hci : IsClosedImmersion σ := isClosedImmersion_of_comp_eq_id_of_isSeparated (f ∣_ W) σ hσ
  have hσK : Scheme.Hom.IsOver σ (Spec (.of K)) := by
    rw [Scheme.Hom.isOver_iff]
    have hcomp_f : (f ∣_ W) ≫ (W.toScheme ↘ Spec (.of K)) = (f ⁻¹ᵁ W).toScheme ↘ Spec (.of K) := by
      change (f ∣_ W) ≫ W.ι ≫ (Y ↘ Spec (.of K)) = (f ⁻¹ᵁ W).ι ≫ (X ↘ Spec (.of K))
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, comp_over f (Spec (.of K))]
    rw [← hcomp_f, ← Category.assoc, hσ, Category.id_comp]
  have hrange : Set.range σ = Set.univ := by
    by_contra hne
    have hlt := Scheme.varietyDim_lt_of_isClosedImmersion K σ hne
    rw [Scheme.varietyDim_opens K W, Scheme.varietyDim_opens K (f ⁻¹ᵁ W),
      varietyDim_eq_of_isGenericallyFinite f hf] at hlt
    exact (lt_irrefl _) hlt
  have : IsDominant σ := ⟨by rw [DenseRange, hrange]; exact dense_univ⟩
  have : IsSchemeTheoreticallyDominant σ := .of_isDominant σ
  have : IsIso σ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr σ.ker_eq_bot
  have hiso_fW : IsIso (f ∣_ W) := by
    have : IsIso (σ ≫ (f ∣_ W)) := by rw [hσ]; exact inferInstance
    exact IsIso.of_isIso_comp_left σ (f ∣_ W)
  exact ⟨⟨W, hW, (f ⁻¹ᵁ W).isOpen.dense ⟨v₀, hv₀⟩, hiso_fW⟩⟩

/-- Over an algebraically closed field `K`, a generically finite `K`-morphism of `K`-varieties has
essential dimension `0` if and only if it is birational. -/
theorem hasEssentialDimLe_zero_iff_isBirational {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) [hfK : Scheme.Hom.IsOver f (Spec (.of K))] :
    HasEssentialDimLe K f 0 ↔ IsBirational f := by
  refine ⟨fun hf0 ↦ ?_, fun _ ↦ HasEssentialDimLe.of_isBirational f⟩
  rcases hf0 with ⟨_, _, _, _, U, hU, W, Z, instW, instZ, hW, hZ, hdim,
    g, h, hfin, hdom_g, hgK, _, P, instP, hP, πW, πU, hdom_πU, hπWK, hπUK, hcomm, hci, hbir⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral; have := hW.toIsIntegral
  have := hZ.toIsIntegral; have := hP.toIsIntegral; have : Nonempty U := hU
  have : IsIso (let _ := instZ; Z ↘ Spec (.of K)) :=
    @isIso_over_of_varietyDim_eq_zero K _ _ Z instZ hZ (Nat.le_zero.mp hdim)
  have hdim_W : @Scheme.varietyDim K _ W instW hW.toIsIntegral = 0 := by
    have heq := @varietyDim_eq_of_isGenericallyFinite K _ W Z instW instZ hW.toIsIntegral
      hZ.toIsIntegral g (IsGenericallyFinite.of_isFinite_of_isDominant g) hgK; omega
  have : IsIso (let _ := instW; W ↘ Spec (.of K)) :=
    @isIso_over_of_varietyDim_eq_zero K _ _ W instW hW hdim_W
  have hiso_g : IsIso g := by
    have : IsIso (g ≫ (let _ := instZ; Z ↘ Spec (.of K))) := by
      let _ := instZ; rw [hgK.comp_over]; exact inferInstance
    exact IsIso.of_isIso_comp_right g (let _ := instZ; Z ↘ Spec (.of K))
  have hiso_snd : IsIso (Limits.pullback.snd g h) := isIso_pullback_snd_of_isIso g h
  have : IsDominant (Limits.pullback.lift πW πU hcomm) := by
    have hcomp_dom : IsDominant (Limits.pullback.lift πW πU hcomm ≫ Limits.pullback.snd g h) := by
      rw [Limits.pullback.lift_snd]; exact hdom_πU
    rw [← Category.comp_id (Limits.pullback.lift πW πU hcomm), ← IsIso.hom_inv_id
      (Limits.pullback.snd g h), ← Category.assoc]; infer_instance
  have : IsReduced (Limits.pullback g h) := isReduced_of_isOpenImmersion (Limits.pullback.snd g h)
  have : IsSchemeTheoreticallyDominant (Limits.pullback.lift πW πU hcomm) := .of_isDominant _
  have : IsIso (Limits.pullback.lift πW πU hcomm) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr (Limits.pullback.lift πW πU hcomm).ker_eq_bot
  have hiso_πU : IsIso πU := by
    rw [← Limits.pullback.lift_snd πW πU hcomm]; exact IsIso.comp_isIso
  obtain ⟨u₀, hu₀⟩ := hU
  have hbir_comp : IsBirational (πU ≫ U.ι) := by
    have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
    exact IsBirational.comp _ _
  exact @isBirational_of_birationalOver K _ P X Y instP _ _ hP hX hY
    (πU ≫ U.ι) f hfK hbir_comp hbir

/-- Over an algebraically closed field `K`, a generically finite `K`-morphism of `K`-varieties has
resolvent degree `0` if and only if it is birational. -/
theorem hasResolventDegreeLe_zero_iff_isBirational {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) [hfK : Scheme.Hom.IsOver f (Spec (.of K))] :
    HasResolventDegreeLe K f 0 ↔ IsBirational f := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ (HasEssentialDimLe.of_isBirational f).hasResolventDegreeLe⟩
  rcases h0 with ⟨hgf, _, _, _, U, hU, r, E, instE, hE, e0, _, step, hstep, toX, _, _, hcompat⟩
  have := hX.toIsIntegral; have := hY.toIsIntegral
  have hbir_chain : IsBirational (chainComp step) := isBirational_chainComp step fun i ↦
    (@hasEssentialDimLe_zero_iff_isBirational K _ _ (E i.succ) (E i.castSucc)
      (instE i.succ) (instE i.castSucc) (hE i.succ) (hE i.castSucc) (step i)
      (hstep i).2.2.2.1).mp (hstep i)
  obtain ⟨u₀, hu₀⟩ := hU
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨u₀, hu₀⟩)
  have : IsBirational e0.hom := IsBirational.of_isIso e0.hom
  have : IsBirational U.ι := IsBirational.of_isOpenImmersion_of_isDominant U.ι
  have : IsBirational (e0.hom ≫ U.ι) := IsBirational.comp e0.hom U.ι
  have hbir_comp : IsBirational (toX ≫ f) := by
    rw [hcompat]; exact IsBirational.comp (chainComp step) (e0.hom ≫ U.ι)
  exact @isBirational_of_comp_left_of_isGenericallyFinite K _ (E (Fin.last r)) X Y
    (instE (Fin.last r)) _ _ (hE (Fin.last r)) hX hY toX f hgf hfK hbir_comp

/-- Over an algebraically closed field `K`, any non-birational generically finite `K`-morphism of
`K`-varieties has resolvent degree at least `1`. -/
theorem one_le_resolventDegree_of_not_isBirational {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [hX : Scheme.IsVarietyOver (X := X) K] [hY : Scheme.IsVarietyOver (X := Y) K]
    (f : X ⟶ Y) (hf : IsGenericallyFinite f) [Scheme.Hom.IsOver f (Spec (.of K))]
    (hnb : ¬ IsBirational f) : 1 ≤ resolventDegree K f := by
  have := hX.toIsIntegral; have := hY.toIsIntegral
  refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ hnb ?_)
  have hmem : HasResolventDegreeLe K f (resolventDegree K f) :=
    Nat.sInf_mem (s := {d | HasResolventDegreeLe K f d})
      ⟨Y.varietyDim K, (hasEssentialDimLe_varietyDim f hf).hasResolventDegreeLe⟩
  rw [h0] at hmem; exact (hasResolventDegreeLe_zero_iff_isBirational f).mp hmem

end BirationalAndDimBounds

end PaperLib.AlgebraicGeometry
