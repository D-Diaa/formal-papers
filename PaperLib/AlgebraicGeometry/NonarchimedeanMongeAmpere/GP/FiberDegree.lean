module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Envelope
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Orthogonality
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.AlgebraicGeometry.WeilDivisor.FinitePushforward

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.FiberMultiplicity
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GaussLocalization
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.GraphCompactification
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelDomination
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelSeparation
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.SnapperProjection
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Algebraic Model Case of the Gubler–Chambert–Loir Projection Formula

Proves the projection formula for Chambert–Loir measures on algebraic semipositive model metrics
over a complete nontrivially valued non-Archimedean field `K` (`projection_formula_algebraicModel`),
combining:

1. **Special-fiber component lifting**: given a model morphism `ψ : 𝒴' ⟶ 𝒳'` over `Spec K°`
   mapping `η ∈ 𝒴'_s` to `ξ ∈ 𝒳'_s`, the integral closed subscheme `W` with generic point `η` lifts
   to a dominant `κ(K°)`-morphism `g : W ⟶ V` to the integral closed subscheme `V` with generic
   point `ξ`, whose function-field degree `[κ(W) : g^* κ(V)]` matches `[κ(η) : ψ^* κ(ξ)]`.
2. **Finite-support measure comparison**: in a Hausdorff (`T2Space`) Berkovich analytification, two
   finite Borel measures with null complement outside a finite set `T` agree if and only if they
   assign equal mass to every singleton `{x}` (`x ∈ T`).
3. **Top-dimensional concentration**: for an integral proper flat model `(𝒳, j)` and vertically nef
   line bundles `(ℒs i)` inducing `(ms i)`, the Chambert–Loir measure `μ Ls ms` is concentrated on
   the finite set of top-dimensional maximal reduction points (`AbhyankarFiniteness`).
4. **Pointwise mass identity**: separating `T := S_X ∪ φ^an '' S_Y` via `ModelSeparation`, the
   pushforward mass at each `x ∈ T` reduces via `FiberMultiplicity` and `SnapperProjection` to
   `deg(φ)` times the target mass.
-/

public section

universe u

open CategoryTheory MeasureTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.GaussLocalization
open AlgebraicGeometry.GraphCompactification
open AlgebraicGeometry.FiberMultiplicity
open scoped ENNReal

namespace AlgebraicGeometry.FiberDegree

/-! ### Part 1: Lifting Morphisms Between Integral Special-Fiber Components -/

private noncomputable def pullback_congr_iso {W V 𝒳' 𝒴' : Scheme.{u}}
    (g : W ⟶ V) (ιV : V ⟶ 𝒳') (ιW : W ⟶ 𝒴') (ψ : 𝒴' ⟶ 𝒳')
    (hsq : g ≫ ιV = ιW ≫ ψ) (ℒ : InvertibleSheaf 𝒳') :
    (InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj ℒ) ≅
      (InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj ℒ) :=
  let eMod : ((InvertibleSheaf.pullback ιW).obj ((InvertibleSheaf.pullback ψ).obj ℒ)).obj ≅
      ((InvertibleSheaf.pullback g).obj ((InvertibleSheaf.pullback ιV).obj ℒ)).obj :=
    ((Scheme.Modules.pullbackComp ιW ψ).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackCongr hsq.symm).app ℒ.obj) ≪≫
    ((Scheme.Modules.pullbackComp g ιV).app ℒ.obj).symm
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible W) eMod

private lemma not_isUnit_germ_congr {𝒳' : Scheme.{u}} (U : 𝒳'.Opens) (s : Γ(𝒳', U))
    {a b : 𝒳'} (h : a = b) (ha : a ∈ U) (hb : b ∈ U) :
    ¬ IsUnit (𝒳'.presheaf.germ U a ha s) → ¬ IsUnit (𝒳'.presheaf.germ U b hb s) := by
  subst h; exact id

private lemma ker_le_comp_of_genericPoint_eq {𝒳' 𝒴' V W : Scheme.{u}}
    [IsIntegral V] [IsIntegral W]
    (ψ : 𝒴' ⟶ 𝒳') (ιV : V ⟶ 𝒳') (ιW : W ⟶ 𝒴')
    {ξ : 𝒳'} {η : 𝒴'} (hgenV : ιV (genericPoint V) = ξ) (hgenW : ιW (genericPoint W) = η)
    (hψη : ψ η = ξ) :
    ιV.ker ≤ (ιW ≫ ψ).ker := by
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U s hs ↦ ?_
  rw [RingHom.mem_ker]
  have hs0 : ιV.app U.1 s = 0 := RingHom.mem_ker.mp (ιV.ideal_ker_le U hs)
  have hmap_gen : (ιW ≫ ψ) (genericPoint W) = ξ := by
    rw [Scheme.Hom.comp_apply, hgenW, hψη]
  by_cases hξU : ξ ∈ U.1
  · have hgV : ιV (genericPoint V) ∈ U.1 := hgenV.symm ▸ hξU
    have hgW : (ιW ≫ ψ) (genericPoint W) ∈ U.1 := hmap_gen.symm ▸ hξU
    have hstV : ιV.stalkMap (genericPoint V)
        (𝒳'.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) = 0 := by
      rw [Scheme.Hom.germ_stalkMap_apply, hs0, map_zero]
    have hnuV : ¬ IsUnit (𝒳'.presheaf.germ U.1 (ιV (genericPoint V)) hgV s) := fun hu ↦
      not_isUnit_zero (hstV ▸ hu.map (ιV.stalkMap (genericPoint V)).hom)
    have hnuW : ¬ IsUnit (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s) :=
      not_isUnit_germ_congr U.1 s (hgenV.trans hmap_gen.symm) hgV hgW hnuV
    have hstW : (ιW ≫ ψ).stalkMap (genericPoint W)
        (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s) = 0 := by
      by_contra hne
      have hu : IsUnit ((ιW ≫ ψ).stalkMap (genericPoint W)
          (𝒳'.presheaf.germ U.1 ((ιW ≫ ψ) (genericPoint W)) hgW s)) :=
        isUnit_iff_ne_zero.mpr hne
      exact hnuW (isUnit_of_map_unit ((ιW ≫ ψ).stalkMap (genericPoint W)).hom _ hu)
    rw [Scheme.Hom.germ_stalkMap_apply] at hstW
    have h0 : W.presheaf.germ ((ιW ≫ ψ) ⁻¹ᵁ U.1) (genericPoint W) hgW 0 = 0 := map_zero _
    exact germ_injective_of_isIntegral (X := W) (genericPoint W) hgW (hstW.trans h0.symm)
  · have hbot : (ιW ≫ ψ) ⁻¹ᵁ U.1 = ⊥ := by
      apply Opens.ext
      exact Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have hgen_mem : genericPoint W ∈ (ιW ≫ ψ) ⁻¹ᵁ U.1 :=
          ((genericPoint_spec W).mem_open_set_iff ((ιW ≫ ψ) ⁻¹ᵁ U.1).isOpen).mpr ⟨w, trivial, hw⟩
        have : (ιW ≫ ψ) (genericPoint W) ∈ U.1 := hgen_mem
        exact hξU (hmap_gen ▸ this)
    have hsub : Subsingleton Γ(W, (ιW ≫ ψ) ⁻¹ᵁ U.1) := hbot ▸ inferInstance
    exact Subsingleton.elim _ 0

private lemma isIso_residue_genericPoint (V : Scheme.{u}) [IsIntegral V] :
    IsIso (V.residue (genericPoint V)) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(V.residue (genericPoint V)).hom.injective, Ideal.Quotient.mk_surjective⟩

private lemma stalkSpecializes_comp_residue {V : Scheme.{u}} {a b : V} (h : a = b) :
    V.presheaf.stalkSpecializes (specializes_of_eq h) ≫ V.residue a =
      V.residue b ≫ (V.residueFieldCongr h.symm).hom := by
  subst h; simp

private lemma functionFieldDegree_eq_residueDegree_self {W V : Scheme.{u}}
    [IsIntegral W] [IsIntegral V] (g : W ⟶ V) [IsDominant g] :
    SchemeWeilDivisor.functionFieldDegree g =
      Module.finrank (g.residueFieldMap (genericPoint W)).hom.fieldRange
        (W.residueField (genericPoint W)) := by
  rw [SchemeWeilDivisor.functionFieldDegree_def]
  have hgen : g (genericPoint W) = genericPoint V := g.genericPoint_eq_of_isDominant
  have _ : IsIso (V.residue (genericPoint V)) := isIso_residue_genericPoint V
  have _ : IsIso (W.residue (genericPoint W)) := isIso_residue_genericPoint W
  let e₁ : V.functionField ≃+* V.residueField (g (genericPoint W)) :=
    (asIso (V.residue (genericPoint V)) ≪≫ V.residueFieldCongr hgen.symm).commRingCatIsoToRingEquiv
  let e₂ : W.functionField ≃+* W.residueField (genericPoint W) :=
    (asIso (W.residue (genericPoint W))).commRingCatIsoToRingEquiv
  have hdef : V.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ g.stalkMap (genericPoint W) =
      g.functionFieldMap := by
    rw [Scheme.Hom.eq_functionFieldMap_iff, Spec.map_comp_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hcompat : ∀ x : V.functionField,
      e₂ (g.functionFieldMap.hom x) = (g.residueFieldMap (genericPoint W)).hom (e₁ x) := fun x ↦ by
    change (g.functionFieldMap ≫ W.residue (genericPoint W)) x =
      (V.residue (genericPoint V) ≫ (V.residueFieldCongr hgen.symm).hom ≫
        g.residueFieldMap (genericPoint W)) x
    have hcomp : g.functionFieldMap ≫ W.residue (genericPoint W) =
        V.residue (genericPoint V) ≫ (V.residueFieldCongr hgen.symm).hom ≫
          g.residueFieldMap (genericPoint W) := by
      rw [← hdef, Category.assoc, ← Scheme.residue_residueFieldMap g (genericPoint W),
        ← Category.assoc, stalkSpecializes_comp_residue hgen, Category.assoc]
    exact ConcreteCategory.congr_hom hcomp x
  exact finrank_field_eq_of_ringEquiv_compat e₁ e₂
    g.functionFieldMap.hom (g.residueFieldMap (genericPoint W)).hom hcompat

private lemma finrank_residueFieldMap_congr {𝒴' 𝒳' : Scheme.{u}} (ψ : 𝒴' ⟶ 𝒳')
    {a b : 𝒴'} (h : a = b) :
    Module.finrank (ψ.residueFieldMap a).hom.fieldRange (𝒴'.residueField a) =
      Module.finrank (ψ.residueFieldMap b).hom.fieldRange (𝒴'.residueField b) := by
  subst h; rfl

private lemma residueDegree_eq_of_closed_square {W V 𝒴' 𝒳' : Scheme.{u}}
    (g : W ⟶ V) (ιW : W ⟶ 𝒴') (ιV : V ⟶ 𝒳') (ψ : 𝒴' ⟶ 𝒳')
    (hsq : ιW ≫ ψ = g ≫ ιV) [IsClosedImmersion ιW] [IsClosedImmersion ιV] (w : W) :
    Module.finrank (g.residueFieldMap w).hom.fieldRange (W.residueField w) =
      Module.finrank (ψ.residueFieldMap (ιW w)).hom.fieldRange (𝒴'.residueField (ιW w)) := by
  have _ : IsIso (ιW.residueFieldMap w) := inferInstance
  have _ : IsIso (ιV.residueFieldMap (g w)) := inferInstance
  have heq : ψ (ιW w) = ιV (g w) := congrArg (fun f : W ⟶ 𝒳' ↦ f w) hsq
  have hres := Scheme.Hom.residueFieldMap_congr hsq w
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at hres
  let e₁ : 𝒳'.residueField (ψ (ιW w)) ≃+* V.residueField (g w) :=
    (𝒳'.residueFieldCongr heq ≪≫ asIso (ιV.residueFieldMap (g w))).commRingCatIsoToRingEquiv
  let e₂ : 𝒴'.residueField (ιW w) ≃+* W.residueField w :=
    (asIso (ιW.residueFieldMap w)).commRingCatIsoToRingEquiv
  have hcompat : ∀ x : 𝒳'.residueField (ψ (ιW w)),
      e₂ ((ψ.residueFieldMap (ιW w)).hom x) = (g.residueFieldMap w).hom (e₁ x) := fun x ↦
    ConcreteCategory.congr_hom hres x
  exact (finrank_field_eq_of_ringEquiv_compat e₁ e₂
    (ψ.residueFieldMap (ιW w)).hom (g.residueFieldMap w).hom hcompat).symm

/-- Given integral closed subschemes `ιV : V ⟶ 𝒳'` and `ιW : W ⟶ 𝒴'` of the special fibers with
generic points `ξ` and `η` satisfying `ψ η = ξ`, `ιW ≫ ψ` lifts uniquely to a dominant
`κ`-morphism `g : W ⟶ V` whose function-field degree equals `[κ(η) : ψ^* κ(ξ)]`. -/
private lemma exists_lift_specialFiber_component {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳' 𝒴' V W : Scheme.{u}}
    [Scheme.Over 𝒳' (Spec (.of R))] [Scheme.Over 𝒴' (Spec (.of R))]
    [Scheme.Over V (Spec (.of (IsLocalRing.ResidueField R)))]
    [Scheme.Over W (Spec (.of (IsLocalRing.ResidueField R)))]
    [IsIntegral V] [IsIntegral W]
    (ψ : 𝒴' ⟶ 𝒳') (hψ_over : ψ ≫ (𝒳' ↘ Spec (.of R)) = 𝒴' ↘ Spec (.of R))
    (ιV : V ⟶ 𝒳') [IsClosedImmersion ιV]
    (ιW : W ⟶ 𝒴') [IsClosedImmersion ιW]
    (hfacV : ιV ≫ (𝒳' ↘ Spec (.of R)) =
      (V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (hfacW : ιW ≫ (𝒴' ↘ Spec (.of R)) =
      (W ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {ξ : 𝒳'} {η : 𝒴'} (hgenV : ιV (genericPoint V) = ξ) (hgenW : ιW (genericPoint W) = η)
    (hψη : ψ η = ξ) :
    ∃ (g : W ⟶ V),
      g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) ∧
      IsDominant g ∧
      g ≫ ιV = ιW ≫ ψ ∧
      ∀ [IsDominant g],
        SchemeWeilDivisor.functionFieldDegree g =
          Module.finrank (ψ.residueFieldMap η).hom.fieldRange (𝒴'.residueField η) := by
  have hker : ιV.ker ≤ (ιW ≫ ψ).ker :=
    ker_le_comp_of_genericPoint_eq ψ ιV ιW hgenV hgenW hψη
  let g : W ⟶ V := IsClosedImmersion.lift ιV (ιW ≫ ψ) hker
  have hsq : g ≫ ιV = ιW ≫ ψ := IsClosedImmersion.lift_fac ιV (ιW ≫ ψ) hker
  let iκ : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  have _ : IsClosedImmersion iκ :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hover : g.IsOver (Spec (.of (IsLocalRing.ResidueField R))) := by
    rw [Scheme.Hom.isOver_iff]
    apply (cancel_mono iκ).mp
    calc (g ≫ (V ↘ Spec (.of (IsLocalRing.ResidueField R)))) ≫ iκ
        = g ≫ ((V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ) := Category.assoc _ _ _
      _ = g ≫ (ιV ≫ (𝒳' ↘ Spec (.of R))) := by rw [← hfacV]
      _ = (g ≫ ιV) ≫ (𝒳' ↘ Spec (.of R)) := (Category.assoc _ _ _).symm
      _ = (ιW ≫ ψ) ≫ (𝒳' ↘ Spec (.of R)) := by rw [hsq]
      _ = ιW ≫ (ψ ≫ (𝒳' ↘ Spec (.of R))) := Category.assoc _ _ _
      _ = ιW ≫ (𝒴' ↘ Spec (.of R)) := by rw [hψ_over]
      _ = (W ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫ iκ := hfacW
  have hgen_g : g (genericPoint W) = genericPoint V := by
    apply ιV.isClosedEmbedding.injective
    have h1 : ιV (g (genericPoint W)) = (g ≫ ιV) (genericPoint W) :=
      (Scheme.Hom.comp_apply g ιV (genericPoint W)).symm
    rw [h1, hsq, Scheme.Hom.comp_apply, hgenW, hψη, hgenV]
  have hdom : IsDominant g := ⟨by
    change Dense (Set.range g)
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro v
    have hsub_g : ({genericPoint V} : Set V) ⊆ Set.range g :=
      Set.singleton_subset_iff.mpr ⟨genericPoint W, hgen_g⟩
    have hcl_V : closure ({genericPoint V} : Set V) = Set.univ := genericPoint_spec V
    exact closure_mono hsub_g (hcl_V.symm ▸ trivial)⟩
  refine ⟨g, hover, hdom, hsq, ?_⟩
  intro _
  rw [functionFieldDegree_eq_residueDegree_self g,
    residueDegree_eq_of_closed_square g ιW ιV ψ hsq.symm (genericPoint W),
    finrank_residueFieldMap_congr ψ hgenW]

/-! ### Part 2: Finite-Support Measure Utilities -/

private lemma measure_eq_of_inter_eq {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {S A B : Set α} (hS : ν Sᶜ = 0) (heq : A ∩ S = B ∩ S) : ν A = ν B := by
  have hle : ∀ {P Q : Set α}, P ∩ S ⊆ Q → ν P ≤ ν Q := fun {P Q} hPQ ↦ by
    calc ν P ≤ ν (P ∩ S ∪ Sᶜ) := measure_mono fun z hz ↦ by
          by_cases h : z ∈ S
          · exact Or.inl ⟨hz, h⟩
          · exact Or.inr h
      _ ≤ ν (P ∩ S) + ν Sᶜ := measure_union_le _ _
      _ = ν (P ∩ S) := by rw [hS, add_zero]
      _ ≤ ν Q := measure_mono hPQ
  exact le_antisymm (hle (heq ▸ Set.inter_subset_left))
    (hle (heq.symm ▸ Set.inter_subset_left))

private lemma measure_eq_zero_of_real_eq_zero {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] {A : Set α} (h : ν.real A = 0) : ν A = 0 := by
  have hfin : ν A ≠ ∞ := measure_ne_top ν A
  rw [Measure.real_def] at h
  exact ((ENNReal.toReal_eq_zero_iff (ν A)).mp h).resolve_right hfin

private lemma measure_eq_of_real_eq_nat_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν₁ : Measure α) (ν₂ : Measure β) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {A : Set α} {B : Set β} (c : ℕ)
    (h : ν₁.real A = (c : ℝ) * ν₂.real B) :
    ν₁ A = ((c : ℕ) : ℝ≥0∞) * ν₂ B := by
  have h1 : ν₁ A ≠ ∞ := measure_ne_top ν₁ A
  have h2 : ν₂ B ≠ ∞ := measure_ne_top ν₂ B
  rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h2,
    ← Measure.real_def, ← Measure.real_def, h,
    ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast]

private lemma measure_eq_of_finite_support {α : Type*} [TopologicalSpace α] [T1Space α]
    [MeasurableSpace α] [BorelSpace α]
    {ν₁ ν₂ : Measure α} {T : Set α} (hT : T.Finite)
    (h1 : ν₁ Tᶜ = 0) (h2 : ν₂ Tᶜ = 0)
    (hpt : ∀ x ∈ T, ν₁ {x} = ν₂ {x}) : ν₁ = ν₂ := by
  ext s hs
  have hs1 : ν₁ s = ν₁ (s ∩ T) :=
    measure_eq_of_inter_eq ν₁ h1 (by rw [Set.inter_assoc, Set.inter_self])
  have hs2 : ν₂ s = ν₂ (s ∩ T) :=
    measure_eq_of_inter_eq ν₂ h2 (by rw [Set.inter_assoc, Set.inter_self])
  rw [hs1, hs2]
  have hST : (s ∩ T).Finite := hT.subset Set.inter_subset_right
  let F : Finset α := hST.toFinset
  have hU : s ∩ T = ⋃ x ∈ F, ({x} : Set α) := by
    ext x
    simp [F]
  have hdisj : (F : Set α).PairwiseDisjoint (fun x ↦ ({x} : Set α)) := fun x _ y _ hxy ↦
    Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ x ∈ F, MeasurableSet ({x} : Set α) := fun _ _ ↦ isClosed_singleton.measurableSet
  rw [hU, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun x hx ↦ hpt x ?_
  exact (hST.mem_toFinset.mp hx).2

/-! ### Part 3: Top-Dimensional Concentration of Chambert–Loir Measures -/

private lemma measure_topDim_compl_eq_zero {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {Z 𝒵 : Scheme.{u}}
    [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over 𝒵 (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral Z] [IsIntegral 𝒵] [LocallyOfFiniteType (Z ↘ Spec (.of K))]
    {j : Z ⟶ 𝒵} (h𝒵 : IsProperFlatModelOver K Z 𝒵 j)
    {n : ℕ} (hdim : Z.varietyDim K = n)
    (μ : ChambertLoirFamily K Z n) (hμ : IsChambertLoirMeasureFamily K n μ)
    (Ls : Fin n → InvertibleSheaf Z) (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs : Fin n → InvertibleSheaf 𝒵)
    (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i)
    (hnef : ∀ i, IsVerticallyNefOver K 𝒵 (ℒs i))
    (hind : ∀ i, IsInducedByModel h𝒵 (ℒs i) (es i) (ms i)) :
    (μ Ls ms : Measure (Z.BerkovichAnalytification K))
      {p : Z.BerkovichAnalytification K |
        Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of (NormedField.valuationSubring K))) z =
          IsLocalRing.closedPoint (NormedField.valuationSubring K)) (reductionCenter h𝒵 p) ∧
        (let _ := (specialFiberResidueFieldHom K 𝒵
          (reductionCenter_over_eq_closedPoint h𝒵 p)).toAlgebra
         Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
           (𝒵.residueField (reductionCenter h𝒵 p)) = (Z.varietyDim K : Cardinal))}ᶜ = 0 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let ν : Measure (Z.BerkovichAnalytification K) := (μ Ls ms : Measure _)
  have _ : IsProper (𝒵 ↘ Spec (.of R)) := h𝒵.isProper_model
  have hax7 := ((isChambertLoirMeasureFamily_def K n μ).mp hμ).2.2.2.2.2.2.1
    𝒵 j h𝒵 Ls ms ℒs es hnef hind
  let S_max : Set (Z.BerkovichAnalytification K) :=
    {p | Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
      (reductionCenter h𝒵 p)}
  have hmax_null : ν S_maxᶜ = 0 := by
    have hS_eq : S_maxᶜ = {p | Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z =
        (𝒵 ↘ Spec (.of R)) (reductionCenter h𝒵 p)) (reductionCenter h𝒵 p)}ᶜ := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, S_max]
      rw [reductionCenter_over_eq_closedPoint h𝒵 p]
    exact hS_eq.symm ▸ hax7.1
  let M : Set 𝒵 := {ξ : 𝒵 | (𝒵 ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R ∧
    Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ}
  have hM_fin : M.Finite := finite_maximal_specialFiber K 𝒵
  let Mlt : Set 𝒵 := {ξ : 𝒵 | ∃ hξ : ξ ∈ M,
    let _ := (specialFiberResidueFieldHom K 𝒵 hξ.1).toAlgebra
    Algebra.trdeg κ (𝒵.residueField ξ) < (Z.varietyDim K : Cardinal)}
  have hMlt_fin : Mlt.Finite := hM_fin.subset fun _ h ↦ h.1
  have hsub : {p : Z.BerkovichAnalytification K |
      Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒵 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒵
        (reductionCenter_over_eq_closedPoint h𝒵 p)).toAlgebra
       Algebra.trdeg κ (𝒵.residueField (reductionCenter h𝒵 p)) =
         (Z.varietyDim K : Cardinal))}ᶜ ⊆
      S_maxᶜ ∪ ⋃ ξ ∈ Mlt, {p : Z.BerkovichAnalytification K | reductionCenter h𝒵 p = ξ} := by
    intro p hp
    by_cases hpm : Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒵 p)
    · right
      refine Set.mem_biUnion ?_ rfl
      refine ⟨⟨reductionCenter_over_eq_closedPoint h𝒵 p, hpm⟩, ?_⟩
      have hle := trdeg_residueField_le_varietyDim_of_model K h𝒵
        (reductionCenter_over_eq_closedPoint h𝒵 p)
      have hne : ¬ (let _ := (specialFiberResidueFieldHom K 𝒵
          (reductionCenter_over_eq_closedPoint h𝒵 p)).toAlgebra
        Algebra.trdeg κ (𝒵.residueField (reductionCenter h𝒵 p)) =
          (Z.varietyDim K : Cardinal)) := fun heq ↦ hp ⟨hpm, heq⟩
      exact lt_of_le_of_ne hle hne
    · exact Or.inl hpm
  refine measure_mono_null hsub (measure_union_null hmax_null ?_)
  refine (measure_biUnion_null_iff hMlt_fin.countable).mpr fun ξ hξlt ↦ ?_
  obtain ⟨⟨hξs, hξmax⟩, hlt⟩ := hξlt
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒵 hξs
  have hVlt : V.varietyDim κ < n := by
    have hcard : (V.varietyDim κ : Cardinal) < (n : Cardinal) := by
      rw [hdimV, ← hdim]
      exact hlt
    exact Nat.cast_lt.mp hcard
  have hsnap : snapperIntersection κ n (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs i)) = 0 :=
    snapperIntersection_eq_zero_of_varietyDim_lt κ hVlt _
  have hmaxV : Maximal (fun z : 𝒵 ↦ (𝒵 ↘ Spec (.of R)) z =
      (𝒵 ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
    rw [hgenV, hξs]; exact hξmax
  have hreal := hax7.2 V ιV hfacV hmaxV
  rw [hgenV, hsnap, Int.cast_zero, mul_zero] at hreal
  exact measure_eq_zero_of_real_eq_zero ν hreal

/-! ### Part 4: Pointwise Mass Evaluation (Subcase `trdeg < d` and Subcase `trdeg = d`) -/

private lemma mass_eq_zero_of_trdeg_lt {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳' 𝒴' : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒴']
    [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] (hdim : Y.varietyDim K = X.varietyDim K)
    {jX' : X ⟶ 𝒳'} {jY' : Y ⟶ 𝒴'}
    (h𝒳' : IsProperFlatModelOver K X 𝒳' jX') (h𝒴' : IsProperFlatModelOver K Y 𝒴' jY')
    (ψ : 𝒴' ⟶ 𝒳')
    (hψ_over : ψ ≫ (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴' ↘ Spec (.of (NormedField.valuationSubring K)))
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳')
    (esX' : ∀ i, (InvertibleSheaf.pullback jX').obj (ℒs' i) ≅ Ls i)
    (hnefX' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i))
    (hindX' : ∀ i, IsInducedByModel h𝒳' (ℒs' i) (esX' i) (ms i))
    (esY' : ∀ i, (InvertibleSheaf.pullback jY').obj ((InvertibleSheaf.pullback ψ).obj (ℒs' i)) ≅
      (InvertibleSheaf.pullback φ).obj (Ls i))
    (hnefY' : ∀ i, IsVerticallyNefOver K 𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i)))
    (hindY' : ∀ i, IsInducedByModel h𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i))
      (esY' i) ((ms i).pullback φ))
    {ξ : 𝒳'} (hξ : (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (hlt : let _ := (specialFiberResidueFieldHom K 𝒳' hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳'.residueField ξ) < (X.varietyDim K : Cardinal)) :
    (μX Ls ms : Measure (X.BerkovichAnalytification K))
      {p | reductionCenter h𝒳' p = ξ} = 0 ∧
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K))
      {q | ψ (reductionCenter h𝒴' q) = ξ} = 0 := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  have _ : IsProper (𝒴' ↘ Spec (.of R)) := h𝒴'.isProper_model
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳' hξ
  have hVlt : V.varietyDim κ < d :=
    Nat.cast_lt.mp (by rw [hdimV]; exact hlt)
  have haxX := ((isChambertLoirMeasureFamily_def K d μX).mp hμX).2.2.2.2.2.2.1
    𝒳' jX' h𝒳' Ls ms ℒs' esX' hnefX' hindX'
  have haxY := ((isChambertLoirMeasureFamily_def K d μY).mp hμY).2.2.2.2.2.2.1
    𝒴' jY' h𝒴' (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) (fun i ↦ (ms i).pullback φ)
    (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs' i)) esY' hnefY' hindY'
  constructor
  · by_cases hmax : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ
    · have hmaxV : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z =
          (𝒳' ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
        rw [hgenV, hξ]; exact hmax
      have hreal := haxX.2 V ιV hfacV hmaxV
      have hsnap := snapperIntersection_eq_zero_of_varietyDim_lt κ hVlt
        (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' i))
      rw [hgenV, hsnap, Int.cast_zero, mul_zero] at hreal
      exact measure_eq_zero_of_real_eq_zero _ hreal
    · refine measure_mono_null (fun p hp ↦ ?_) haxX.1
      change ¬ Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z =
        (𝒳' ↘ Spec (.of R)) (reductionCenter h𝒳' p)) (reductionCenter h𝒳' p)
      have hp' : reductionCenter h𝒳' p = ξ := hp
      rw [hp', hξ]
      exact hmax
  · let MY : Set 𝒴' := {η : 𝒴' | (𝒴' ↘ Spec (.of R)) η = IsLocalRing.closedPoint R ∧
      Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) η}
    have hMY_fin : MY.Finite := finite_maximal_specialFiber K 𝒴'
    let Mξ : Set 𝒴' := {η : 𝒴' | η ∈ MY ∧ ψ η = ξ}
    have hMξ_fin : Mξ.Finite := hMY_fin.subset fun _ h ↦ h.1
    let SmaxY : Set (Y.BerkovichAnalytification K) :=
      {q | Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒴' q)}
    have hmaxY_null : (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure _) SmaxYᶜ = 0 := by
      have hS_eq : SmaxYᶜ = {q | Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z =
          (𝒴' ↘ Spec (.of R)) (reductionCenter h𝒴' q)) (reductionCenter h𝒴' q)}ᶜ := by
        ext q
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, SmaxY]
        rw [reductionCenter_over_eq_closedPoint h𝒴' q]
      exact hS_eq.symm ▸ haxY.1
    have hsub : {q : Y.BerkovichAnalytification K | ψ (reductionCenter h𝒴' q) = ξ} ⊆
        SmaxYᶜ ∪ ⋃ η ∈ Mξ, {q | reductionCenter h𝒴' q = η} := by
      intro q hq
      by_cases hqm : Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
          (reductionCenter h𝒴' q)
      · exact Or.inr (Set.mem_biUnion ⟨⟨reductionCenter_over_eq_closedPoint h𝒴' q, hqm⟩, hq⟩ rfl)
      · exact Or.inl hqm
    refine measure_mono_null hsub (measure_union_null hmaxY_null ?_)
    refine (measure_biUnion_null_iff hMξ_fin.countable).mpr fun η hη ↦ ?_
    obtain ⟨⟨hηs, hηmax⟩, hψη⟩ := hη
    obtain ⟨W, _, _, ιW, _, _, hfacW, hgenW, hdimW⟩ :=
      exists_integral_specialFiber_component K 𝒴' hηs
    have hWle : W.varietyDim κ ≤ d := by
      have h1 : (W.varietyDim κ : Cardinal) ≤ (Y.varietyDim K : Cardinal) := by
        rw [hdimW]
        exact trdeg_residueField_le_varietyDim_of_model K h𝒴' hηs
      rw [hdim] at h1
      exact Nat.cast_le.mp h1
    obtain ⟨g, _, _, hsq, _⟩ :=
      exists_lift_specialFiber_component ψ hψ_over ιV ιW hfacV hfacW hgenV hgenW hψη
    have hsnap : snapperIntersection κ d
        (fun i ↦ (InvertibleSheaf.pullback ιW).obj
          ((InvertibleSheaf.pullback ψ).obj (ℒs' i))) = 0 := by
      rw [snapperIntersection_congr_iso κ
        (fun i ↦ (pullback_congr_iso g ιV ιW ψ hsq (ℒs' i)).symm)]
      exact snapperIntersection_pullback_eq_zero_of_target_varietyDim_lt κ g hWle hVlt _
    have hmaxW : Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z =
        (𝒴' ↘ Spec (.of R)) (ιW (genericPoint W))) (ιW (genericPoint W)) := by
      rw [hgenW, hηs]; exact hηmax
    have hreal := haxY.2 W ιW hfacW hmaxW
    rw [hgenW, hsnap, Int.cast_zero, mul_zero] at hreal
    exact measure_eq_zero_of_real_eq_zero _ hreal

private lemma mass_eq_degree_mul_of_trdeg_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y 𝒳' 𝒴' : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [Scheme.Over 𝒳' (Spec (.of (NormedField.valuationSubring K)))]
    [Scheme.Over 𝒴' (Spec (.of (NormedField.valuationSubring K)))]
    [IsIntegral X] [IsIntegral Y] [IsIntegral 𝒳'] [IsIntegral 𝒴']
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    [IsSeparated (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ] (hdim : Y.varietyDim K = X.varietyDim K)
    {jX' : X ⟶ 𝒳'} {jY' : Y ⟶ 𝒴'}
    (h𝒳' : IsProperFlatModelOver K X 𝒳' jX') (h𝒴' : IsProperFlatModelOver K Y 𝒴' jY')
    (ψ : 𝒴' ⟶ 𝒳')
    (hψ_over : ψ ≫ (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) =
      𝒴' ↘ Spec (.of (NormedField.valuationSubring K)))
    (hcomm : jY' ≫ ψ = φ ≫ jX')
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (ℒs' : Fin (X.varietyDim K) → InvertibleSheaf 𝒳')
    (esX' : ∀ i, (InvertibleSheaf.pullback jX').obj (ℒs' i) ≅ Ls i)
    (hnefX' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i))
    (hindX' : ∀ i, IsInducedByModel h𝒳' (ℒs' i) (esX' i) (ms i))
    (esY' : ∀ i, (InvertibleSheaf.pullback jY').obj ((InvertibleSheaf.pullback ψ).obj (ℒs' i)) ≅
      (InvertibleSheaf.pullback φ).obj (Ls i))
    (hnefY' : ∀ i, IsVerticallyNefOver K 𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i)))
    (hindY' : ∀ i, IsInducedByModel h𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i))
      (esY' i) ((ms i).pullback φ))
    {ξ : 𝒳'} (hξ : (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) ξ =
      IsLocalRing.closedPoint (NormedField.valuationSubring K))
    (htrdeg : let _ := (specialFiberResidueFieldHom K 𝒳' hξ).toAlgebra
      Algebra.trdeg (IsLocalRing.ResidueField (NormedField.valuationSubring K))
        (𝒳'.residueField ξ) = (X.varietyDim K : Cardinal)) :
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K))
      {q | ψ (reductionCenter h𝒴' q) = ξ} =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) *
        (μX Ls ms : Measure (X.BerkovichAnalytification K))
          {p | reductionCenter h𝒳' p = ξ} := by
  classical
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let νX : Measure (X.BerkovichAnalytification K) := (μX Ls ms : Measure _)
  let νY : Measure (Y.BerkovichAnalytification K) :=
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ) : Measure _)
  have _ : IsProper (𝒳' ↘ Spec (.of R)) := h𝒳'.isProper_model
  have _ : IsProper (𝒴' ↘ Spec (.of R)) := h𝒴'.isProper_model
  let _ : T2Space (Y.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  -- Maximal special fiber component `V` on `𝒳'` with generic point `ξ`
  have hmaxξ : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R) ξ :=
    maximal_specialFiber_of_trdeg_ge K 𝒳' d
      (fun w hw ↦ trdeg_residueField_le_varietyDim_of_model K h𝒳' hw) hξ htrdeg.ge
  obtain ⟨V, _, _, ιV, _, _, hfacV, hgenV, hdimV⟩ :=
    exists_integral_specialFiber_component K 𝒳' hξ
  have hVdim : V.varietyDim κ = d :=
    Nat.cast_inj.mp (hdimV.trans htrdeg)
  -- Preimage finiteness and fiber multiplicity formula
  obtain ⟨_, hpre_fin, hpre_pt⟩ :=
    preimage_maximal_and_finite K φ hdim h𝒳' h𝒴' ψ hψ_over hcomm hξ htrdeg
  obtain ⟨_, hdeg_formula⟩ :=
    sum_fiberMultiplicity_mul_residueDegree_eq_degree_mul K φ hdim h𝒳' h𝒴' ψ
      hψ_over hcomm hξ htrdeg
  let _ : Fintype (ψ ⁻¹' {ξ}) := hpre_fin.fintype
  -- Intersect with finite top-dim set `SY'` so every fiber piece is finite, closed, and measurable
  let SY' : Set (Y.BerkovichAnalytification K) :=
    {q : Y.BerkovichAnalytification K |
      Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒴' q) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒴'
        (reductionCenter_over_eq_closedPoint h𝒴' q)).toAlgebra
       Algebra.trdeg κ (𝒴'.residueField (reductionCenter h𝒴' q)) =
         (Y.varietyDim K : Cardinal))}
  have hSY'_fin : SY'.Finite := (finite_topDim_reduction_points h𝒴').1
  have hSY'_null : νY SY'ᶜ = 0 :=
    measure_topDim_compl_eq_zero h𝒴' hdim μY hμY
      (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) (fun i ↦ (ms i).pullback φ)
      (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs' i)) esY' hnefY' hindY'
  have hdecomp : {q : Y.BerkovichAnalytification K | ψ (reductionCenter h𝒴' q) = ξ} ∩ SY' =
      ⋃ η ∈ hpre_fin.toFinset, ({q | reductionCenter h𝒴' q = η} ∩ SY') := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hqS⟩; exact ⟨reductionCenter h𝒴' q, hq, rfl, hqS⟩
    · rintro ⟨η, hη, rfl, hqS⟩; exact ⟨hη, hqS⟩
  have hdisj : (hpre_fin.toFinset : Set 𝒴').PairwiseDisjoint
      (fun η ↦ {q : Y.BerkovichAnalytification K | reductionCenter h𝒴' q = η} ∩ SY') := by
    intro η₁ _ η₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro q h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hmeas : ∀ η ∈ hpre_fin.toFinset,
      MeasurableSet ({q : Y.BerkovichAnalytification K | reductionCenter h𝒴' q = η} ∩ SY') :=
    fun _ _ ↦ (hSY'_fin.subset Set.inter_subset_right).isClosed.measurableSet
  have hsum_enn : νY {q | ψ (reductionCenter h𝒴' q) = ξ} =
      ∑ η : ψ ⁻¹' {ξ}, νY {q | reductionCenter h𝒴' q = η.1} := by
    have h1 : νY {q | ψ (reductionCenter h𝒴' q) = ξ} =
        νY ({q | ψ (reductionCenter h𝒴' q) = ξ} ∩ SY') :=
      measure_eq_of_inter_eq νY hSY'_null (by rw [Set.inter_assoc, Set.inter_self])
    rw [h1, hdecomp, measure_biUnion_finset hdisj hmeas]
    have h2 : ∑ η ∈ hpre_fin.toFinset, νY ({q | reductionCenter h𝒴' q = η} ∩ SY') =
        ∑ η ∈ hpre_fin.toFinset, νY {q | reductionCenter h𝒴' q = η} :=
      Finset.sum_congr rfl fun η _ ↦
        (measure_eq_of_inter_eq νY hSY'_null (by rw [Set.inter_assoc, Set.inter_self])).symm
    rw [h2]
    exact (Finset.sum_coe_sort hpre_fin.toFinset
      (fun η ↦ νY {q | reductionCenter h𝒴' q = η})).symm.trans
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ hpre_fin.mem_toFinset) _ _ fun _ ↦ rfl)
  -- Convert to `Measure.real`
  have hsum_real : νY.real {q | ψ (reductionCenter h𝒴' q) = ξ} =
      ∑ η : ψ ⁻¹' {ξ}, νY.real {q | reductionCenter h𝒴' q = η.1} := by
    simp only [Measure.real_def]
    rw [hsum_enn, ENNReal.toReal_sum fun η _ ↦ measure_ne_top νY _]
  -- Evaluate Axiom 7b on `𝒳'` and each `η ∈ ψ⁻¹(ξ)` on `𝒴'`
  have haxX := ((isChambertLoirMeasureFamily_def K d μX).mp hμX).2.2.2.2.2.2.1
    𝒳' jX' h𝒳' Ls ms ℒs' esX' hnefX' hindX'
  have haxY := ((isChambertLoirMeasureFamily_def K d μY).mp hμY).2.2.2.2.2.2.1
    𝒴' jY' h𝒴' (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) (fun i ↦ (ms i).pullback φ)
    (fun i ↦ (InvertibleSheaf.pullback ψ).obj (ℒs' i)) esY' hnefY' hindY'
  have hmaxV : Maximal (fun z : 𝒳' ↦ (𝒳' ↘ Spec (.of R)) z =
      (𝒳' ↘ Spec (.of R)) (ιV (genericPoint V))) (ιV (genericPoint V)) := by
    rw [hgenV, hξ]; exact hmaxξ
  have hmassX : νX.real {p | reductionCenter h𝒳' p = ξ} =
      ((𝒳' ↘ Spec (.of R)).fiberMultiplicity ξ : ℝ) *
        (snapperIntersection κ d (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' i)) : ℝ) := by
    have h := haxX.2 V ιV hfacV hmaxV
    rwa [hgenV] at h
  have hterm : ∀ η : ψ ⁻¹' {ξ},
      νY.real {q | reductionCenter h𝒴' q = η.1} =
        (((𝒴' ↘ Spec (.of R)).fiberMultiplicity η.1 *
          Module.finrank (ψ.residueFieldMap η.1).hom.fieldRange (𝒴'.residueField η.1) : ℕ) : ℝ) *
          (snapperIntersection κ d (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' i)) : ℝ) := by
    intro η
    obtain ⟨hηs, hηmax, hηtr⟩ := hpre_pt η.1 η.2
    obtain ⟨W, _, _, ιW, _, _, hfacW, hgenW, hdimW⟩ :=
      exists_integral_specialFiber_component K 𝒴' hηs
    have hWdim : W.varietyDim κ = d :=
      Nat.cast_inj.mp (hdimW.trans hηtr)
    obtain ⟨g, _, _, hsq, hdeg_g⟩ :=
      exists_lift_specialFiber_component ψ hψ_over ιV ιW hfacV hfacW hgenV hgenW η.2
    have hsnap : snapperIntersection κ d
        (fun i ↦ (InvertibleSheaf.pullback ιW).obj
          ((InvertibleSheaf.pullback ψ).obj (ℒs' i))) =
        (Module.finrank (ψ.residueFieldMap η.1).hom.fieldRange (𝒴'.residueField η.1) : ℤ) *
          snapperIntersection κ d (fun i ↦ (InvertibleSheaf.pullback ιV).obj (ℒs' i)) := by
      rw [snapperIntersection_congr_iso κ
        (fun i ↦ (pullback_congr_iso g ιV ιW ψ hsq (ℒs' i)).symm),
        snapperIntersection_pullback_eq_degree_mul κ g hWdim hVdim, hdeg_g]
    have hmaxW : Maximal (fun z : 𝒴' ↦ (𝒴' ↘ Spec (.of R)) z =
        (𝒴' ↘ Spec (.of R)) (ιW (genericPoint W))) (ιW (genericPoint W)) := by
      rw [hgenW, hηs]; exact hηmax
    have hreal := haxY.2 W ιW hfacW hmaxW
    rw [hgenW, hsnap, Int.cast_mul, Int.cast_natCast, ← mul_assoc] at hreal
    rw [hreal, Nat.cast_mul]
  have hreal_eq : νY.real {q | ψ (reductionCenter h𝒴' q) = ξ} =
      (SchemeWeilDivisor.functionFieldDegree φ : ℝ) *
        νX.real {p | reductionCenter h𝒳' p = ξ} := by
    rw [hsum_real, Finset.sum_congr rfl (fun η _ ↦ hterm η), ← Finset.sum_mul,
      ← Nat.cast_sum, hdeg_formula, Nat.cast_mul, mul_assoc, ← hmassX]
  exact measure_eq_of_real_eq_nat_mul νY νX (SchemeWeilDivisor.functionFieldDegree φ) hreal_eq

/-! ### Part 5: Main Theorem for Algebraic Semipositive Model Metrics -/

/-- **Projection Formula for Algebraic Semipositive Model Metrics**: along any dominant
`K`-morphism `φ : Y ⟶ X` between integral proper `K`-varieties of equal dimension `d`, the
pushforward of the Chambert–Loir measure of pulled-back algebraic semipositive model metrics equals
`deg(φ) = [K(Y) : φ^* K(X)]` times the Chambert–Loir measure on `X^{\mathrm{an}}`. -/
theorem projection_formula_algebraicModel (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IsIntegral X] [IsIntegral Y]
    [IsProper (X ↘ Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    (φ : Y ⟶ X) [φ.IsOver (Spec (.of K))] [IsDominant φ]
    (hdim : Y.varietyDim K = X.varietyDim K)
    (μX : ChambertLoirFamily K X (X.varietyDim K))
    (μY : ChambertLoirFamily K Y (X.varietyDim K))
    (hμX : IsChambertLoirMeasureFamily K (X.varietyDim K) μX)
    (hμY : IsChambertLoirMeasureFamily K (X.varietyDim K) μY)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i)) :
    Measure.map (φ.berkovichMap K)
      (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
        (fun i ↦ (ms i).pullback φ) : Measure (Y.BerkovichAnalytification K)) =
      ((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) •
        (μX Ls ms : Measure (X.BerkovichAnalytification K)) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let d := X.varietyDim K
  let νX : Measure (X.BerkovichAnalytification K) := (μX Ls ms : Measure _)
  let νY : Measure (Y.BerkovichAnalytification K) :=
    (μY (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i))
      (fun i ↦ (ms i).pullback φ) : Measure _)
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  -- Step 1: Common integral proper flat model `(𝒳, jX)` of `X` for `(Ls, ms)`
  obtain ⟨𝒳, _, _, jX, h𝒳, ℒs, es, hnef, hind⟩ :=
    exists_common_model_of_algebraicSemipositiveModelMetrics Ls ms hms
  let SX : Set (X.BerkovichAnalytification K) :=
    {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒳 p) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒳
        (reductionCenter_over_eq_closedPoint h𝒳 p)).toAlgebra
       Algebra.trdeg κ (𝒳.residueField (reductionCenter h𝒳 p)) = (X.varietyDim K : Cardinal))}
  obtain ⟨hSX_fin, hSX_gen⟩ := finite_topDim_reduction_points h𝒳
  have hSX_null : νX SXᶜ = 0 :=
    measure_topDim_compl_eq_zero h𝒳 rfl μX hμX Ls ms ℒs es hnef hind
  -- Step 2: Initial dominating integral model `(𝒴₀, jY₀)` of `Y` over `𝒳`
  obtain ⟨𝒴₀, _, _, jY₀, h𝒴₀, Φ₀, _, hΦ₀_over, hΦ₀_comm⟩ :=
    exists_dominating_integral_model K φ h𝒳
  have hindY₀_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback jY₀).obj
      ((InvertibleSheaf.pullback Φ₀).obj (ℒs i)) ≅
      (InvertibleSheaf.pullback φ).obj (Ls i),
      IsInducedByModel h𝒴₀ ((InvertibleSheaf.pullback Φ₀).obj (ℒs i)) e
        ((ms i).pullback φ) := fun i ↦
    (hind i).pullback φ h𝒳 h𝒴₀ Φ₀ hΦ₀_over hΦ₀_comm
  choose esY₀ hindY₀ using hindY₀_ex
  let SY : Set (Y.BerkovichAnalytification K) :=
    {q : Y.BerkovichAnalytification K |
      Maximal (fun z : 𝒴₀ ↦ (𝒴₀ ↘ Spec (.of R)) z = IsLocalRing.closedPoint R)
        (reductionCenter h𝒴₀ q) ∧
      (let _ := (specialFiberResidueFieldHom K 𝒴₀
        (reductionCenter_over_eq_closedPoint h𝒴₀ q)).toAlgebra
       Algebra.trdeg κ (𝒴₀.residueField (reductionCenter h𝒴₀ q)) = (Y.varietyDim K : Cardinal))}
  obtain ⟨hSY_fin, hSY_gen⟩ := finite_topDim_reduction_points h𝒴₀
  have hSY_null : νY SYᶜ = 0 :=
    measure_topDim_compl_eq_zero h𝒴₀ hdim μY hμY
      (fun i ↦ (InvertibleSheaf.pullback φ).obj (Ls i)) (fun i ↦ (ms i).pullback φ)
      (fun i ↦ (InvertibleSheaf.pullback Φ₀).obj (ℒs i)) esY₀
      (fun i ↦ (hnef i).pullback Φ₀ hΦ₀_over) hindY₀
  -- Step 3: Finite support set `T := SX ∪ φ^an '' SY` of generic Berkovich points on `X`
  let T : Set (X.BerkovichAnalytification K) := SX ∪ (φ.berkovichMap K '' SY)
  have hT_fin : T.Finite := hSX_fin.union (hSY_fin.image _)
  have hT_gen : ∀ x ∈ T, x.point = genericPoint X := by
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact hSX_gen x hx
    · rw [Scheme.Hom.berkovichMap_point, hSY_gen q hq, φ.genericPoint_eq_of_isDominant]
  have hνX_T : νX Tᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hSX_null
  have hmap_T : (Measure.map (φ.berkovichMap K) νY) Tᶜ = 0 := by
    rw [Measure.map_apply (φ.berkovichMap K).continuous.measurable
      hT_fin.isClosed.measurableSet.compl]
    have hsubT : φ.berkovichMap K ⁻¹' Tᶜ ⊆ SYᶜ :=
      fun q hq hqS ↦ hq (Or.inr ⟨q, hqS, rfl⟩)
    exact measure_mono_null hsubT hSY_null
  have hrhs_T : (((SchemeWeilDivisor.functionFieldDegree φ : ℕ) : ℝ≥0∞) • νX) Tᶜ = 0 := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hνX_T, mul_zero]
  -- Step 4: Separate `T` on a dominating integral model `(𝒳', jX')`, then dominate by `(𝒴', jY')`
  obtain ⟨𝒳', _, _, jX', h𝒳', πX, _, hπX_over, hπX_comm, hInj⟩ :=
    exists_separating_integral_model K h𝒳 T hT_fin hT_gen
  let ℒs' : Fin d → InvertibleSheaf 𝒳' := fun i ↦ (InvertibleSheaf.pullback πX).obj (ℒs i)
  have hnefX' : ∀ i, IsVerticallyNefOver K 𝒳' (ℒs' i) := fun i ↦
    (hnef i).pullback πX hπX_over
  have hindX'_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback jX').obj (ℒs' i) ≅ Ls i,
      IsInducedByModel h𝒳' (ℒs' i) e (ms i) := fun i ↦
    (hind i).pullback_self h𝒳 h𝒳' πX hπX_over hπX_comm
  choose esX' hindX' using hindX'_ex
  obtain ⟨𝒴', _, _, jY', h𝒴', ψ, _, hψ_over, hψ_comm⟩ :=
    exists_dominating_integral_model K φ h𝒳'
  have hnefY' : ∀ i, IsVerticallyNefOver K 𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i)) :=
    fun i ↦ (hnefX' i).pullback ψ hψ_over
  have hindY'_ex : ∀ i, ∃ e : (InvertibleSheaf.pullback jY').obj
      ((InvertibleSheaf.pullback ψ).obj (ℒs' i)) ≅
      (InvertibleSheaf.pullback φ).obj (Ls i),
      IsInducedByModel h𝒴' ((InvertibleSheaf.pullback ψ).obj (ℒs' i)) e
        ((ms i).pullback φ) := fun i ↦
    (hindX' i).pullback φ h𝒳' h𝒴' ψ hψ_over hψ_comm
  choose esY' hindY' using hindY'_ex
  -- Step 5: Verify equality on every singleton `{x}` with `x ∈ T`
  refine measure_eq_of_finite_support hT_fin hmap_T hrhs_T fun x hxT ↦ ?_
  rw [Measure.map_apply (φ.berkovichMap K).continuous.measurable isClosed_singleton.measurableSet,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  let ξ : 𝒳' := reductionCenter h𝒳' x
  have hmassX_eq : νX {x} = νX {p | reductionCenter h𝒳' p = ξ} := by
    refine measure_eq_of_inter_eq νX hνX_T ?_
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, hpT⟩; exact ⟨rfl, hpT⟩
    · rintro ⟨hred, hpT⟩; exact ⟨hInj hpT hxT hred, hpT⟩
  have hmassY_eq : νY (φ.berkovichMap K ⁻¹' {x}) = νY {q | ψ (reductionCenter h𝒴' q) = ξ} := by
    refine measure_eq_of_inter_eq νY hSY_null ?_
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have hfun : ψ (reductionCenter h𝒴' q) = reductionCenter h𝒳' (φ.berkovichMap K q) :=
      reductionCenter_comp_of_modelHom φ h𝒳' h𝒴' ψ hψ_over hψ_comm q
    constructor
    · rintro ⟨hqx, hqS⟩; exact ⟨by rw [hfun, hqx], hqS⟩
    · rintro ⟨hψq, hqS⟩
      refine ⟨hInj (Or.inr ⟨q, hqS, rfl⟩) hxT ?_, hqS⟩
      rw [← hfun, hψq]
  rw [hmassX_eq, hmassY_eq]
  have hξ : (𝒳' ↘ Spec (.of R)) ξ = IsLocalRing.closedPoint R :=
    reductionCenter_over_eq_closedPoint h𝒳' x
  have hle := trdeg_residueField_le_varietyDim_of_model K h𝒳' hξ
  by_cases htr : (let _ := (specialFiberResidueFieldHom K 𝒳' hξ).toAlgebra
      Algebra.trdeg κ (𝒳'.residueField ξ) = (d : Cardinal))
  · exact mass_eq_degree_mul_of_trdeg_eq φ hdim h𝒳' h𝒴' ψ hψ_over hψ_comm
      μX μY hμX hμY Ls ms ℒs' esX' hnefX' hindX' esY' hnefY' hindY' hξ htr
  · have hlt : (let _ := (specialFiberResidueFieldHom K 𝒳' hξ).toAlgebra
        Algebra.trdeg κ (𝒳'.residueField ξ) < (d : Cardinal)) :=
      lt_of_le_of_ne hle htr
    obtain ⟨h0X, h0Y⟩ := mass_eq_zero_of_trdeg_lt φ hdim h𝒳' h𝒴' ψ hψ_over
      μX μY hμX hμY Ls ms ℒs' esX' hnefX' hindX' esY' hnefY' hindY' hξ hlt
    change νY {q | ψ (reductionCenter h𝒴' q) = ξ} = _
    rw [h0Y, h0X, mul_zero]

end AlgebraicGeometry.FiberDegree
