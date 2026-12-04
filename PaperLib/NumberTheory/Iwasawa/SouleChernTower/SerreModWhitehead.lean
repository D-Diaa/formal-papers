/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FibrationSerrePage
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreEdgePersistence
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
public import TauCeti.Algebra.Homology.SpectralObject.Comparison
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Homotopy.MappingPath.Basic
public import TauCeti.Topology.Homotopy.MappingPath.Fiber
public import TauCeti.Topology.Homotopy.SerreFibration.Exact

import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Serre's Mod-`ℓ` Whitehead Theorem and Homotopy-Fibre Acyclicity

Develops the homological Serre spectral sequence fibre-acyclicity theorem and Serre's mod-`ℓ`
Whitehead comparison on `ℓ`-primary homotopy groups:

1. **Homotopy-Fibre Acyclicity (`subsingleton_singularHomology_mappingPathFiber_of_isIso`)**:
   * For any morphism `f : X ⟶ Y` between simply connected spaces inducing an isomorphism on
     `H_n(-; k)` for every `n` (over any commutative ring `k`), the homotopy fibre
     `MappingPathFiber f (f x)` has vanishing positive-degree `k`-homology.
   * Proved by pulling back the mapping-path endpoint fibration `p : MappingPathSpace f ⟶ Y` along
     the CW approximation `g : ΓY ⟶ Y` and comparing `homologicalSerreSS p₁ k` with
     `homologicalSerreSS (𝟙 ΓY) k` via the strict filtered morphism `(p₁, 𝟙 ΓY)` and strong
     induction on the fibre degree.
2. **Exact-Sequence `ℓ`-Primary Extraction (`primarySubgroup_mulEquiv_of_exact`)**:
   * From an exact 5-term sequence `Y₁ → F₁ → X₁ → Y₀ → F₀` of groups (with `Y₁, F₁, X₁, Y₀`
     abelian, `Y₁` torsion, `a ↦ a ^ ℓ` bijective on `F₁`, and `a ^ ℓ = 1 → a = 1` on `F₀`),
     extracts a multiplicative isomorphism `primarySubgroup X₁ ℓ ≃* primarySubgroup Y₀ ℓ`.
3. **Mod-`ℓ` Whitehead Theorem (`homotopyGroup_primarySubgroup_mulEquiv_of_modPrime_homology`)**:
   * If `f : X ⟶ Y` is a morphism between simply connected spaces with `Subsingleton (π_2(Y, f x))`
     and torsion `π_{k+2}(Y, f x)` for all `k` that induces an isomorphism on `H_n(-; ZMod ℓ)` for
     all `n`, then `primarySubgroup (π_{k+2}(X, x)) ℓ ≃* primarySubgroup (π_{k+2}(Y, f x)) ℓ` for
     every `k`.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, Chapter III.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
open scoped Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreModWhitehead

/-! ### Section 1: Homotopy-Fibre Acyclicity via Strict Serre Spectral Sequence Comparison -/

section FiberAcyclicity

private def optionFin0EquivFin1 : Option (Fin 0) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := none
  left_inv o := by cases o with | none => rfl | some i => exact Fin.elim0 i
  right_inv _ := Subsingleton.elim _ _

/-- Every fibre of a Serre fibration `p : E ⟶ B` with path-connected `E` and simply connected `B`
is path-connected. -/
theorem pathConnectedSpace_fiber_of_simplyConnected {E B : TopCat.{0}} {p : E ⟶ B}
    [PathConnectedSpace E] [SimplyConnectedSpace B]
    (hp : TauCeti.TopCat.serreFibrations p) (b : B) :
    PathConnectedSpace (p.fiber b) := by
  obtain ⟨e₀⟩ : Nonempty E := inferInstance
  obtain ⟨γ⟩ : Joined (p e₀) b := PathConnectedSpace.joined (p e₀) b
  obtain ⟨L, _, hL⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations hp γ
  have he_mem : L 1 ∈ p ⁻¹' ({b} : Set B) := by
    change p (L 1) = b
    rw [← Function.comp_apply (f := p), hL]
    exact γ.target
  let e : p.fiber b := ⟨L 1, he_mem⟩
  refine ⟨⟨e⟩, fun y₁ y₂ ↦ ?_⟩
  have hJ : ∀ y : p.fiber b, Joined e y := fun y ↦ by
    have hE : Joined e.1 y.1 := PathConnectedSpace.joined e.1 y.1
    obtain ⟨c, hc⟩ := (TauCeti.TopCat.joined_iff_mem_range_fibrationBoundary hp y).1 hE
    have hSub1 : Subsingleton (HomotopyGroup (Option (Fin 0)) B b) := by
      have _ : Subsingleton (π_ 1 B b) :=
        HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
      exact (HomotopyGroup.congrEquiv optionFin0EquivFin1 (X := B) (x := b)).subsingleton
    rw [Subsingleton.elim c ⟦GenLoop.const⟧, TauCeti.TopCat.fibrationBoundary_const] at hc
    have hmk : (⟦(genLoopHomeoOfIsEmpty (Fin 0) e).symm y⟧ :
        HomotopyGroup (Fin 0) (p.fiber b) e) = ⟦GenLoop.const⟧ := hc.symm
    have hj := HomotopyGroup.mk_eq_mk_iff_joined.1 hmk
    simpa [genLoopHomeoOfIsEmpty_symm_apply] using hj.symm
  exact (hJ y₁).symm.trans (hJ y₂)

section EdgeBack

variable {C : Type*} [Category* C] [Abelian C]

private lemma isIso_homologyπ_bottom {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (m : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    IsIso ((E.page r hr).homologyπ ((m : ℤ), 0)) := by
  have hprev : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev ((m : ℤ), 0) =
      ((m : ℤ) + r, 1 - r) :=
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; omega)
  have hz : IsZero ((E.page r hr).X
      ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev ((m : ℤ), 0))) := by
    rw [hprev]
    exact isZero_page_X_of_isFirstQuadrant hE hr (Or.inr (by omega))
  exact ((E.page r hr).sc ((m : ℤ), 0)).isIso_homologyπ (hz.eq_of_src _ _)

private def bottomBackStep (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E)
    (m : ℕ) (r : ℤ) (hr : 2 ≤ r) :
    (E.page (r + 1) (by omega)).X ((m : ℤ), 0) ⟶ (E.page r hr).X ((m : ℤ), 0) :=
  have _ : IsIso ((E.page r hr).homologyπ ((m : ℤ), 0)) := isIso_homologyπ_bottom hE m r hr
  (E.iso r (r + 1) ((m : ℤ), 0) rfl hr).inv ≫
    inv ((E.page r hr).homologyπ ((m : ℤ), 0)) ≫
    (E.page r hr).iCycles ((m : ℤ), 0)

private lemma bottomBackStep_naturality {E E' : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (hE' : IsFirstQuadrant E') (φ : E ⟶ E') (m : ℕ)
    (r : ℤ) (hr : 2 ≤ r) :
    ((φ.hom (r + 1) (by omega)).f ((m : ℤ), 0)) ≫ bottomBackStep E' hE' m r hr =
      bottomBackStep E hE m r hr ≫ ((φ.hom r hr).f ((m : ℤ), 0)) := by
  have _ := isIso_homologyπ_bottom hE m r hr
  have _ := isIso_homologyπ_bottom hE' m r hr
  dsimp only [bottomBackStep]
  have h1 : ((φ.hom (r + 1) (by omega)).f ((m : ℤ), 0)) ≫
      (E'.iso r (r + 1) ((m : ℤ), 0) rfl hr).inv =
      (E.iso r (r + 1) ((m : ℤ), 0) rfl hr).inv ≫
        HomologicalComplex.homologyMap (φ.hom r hr) ((m : ℤ), 0) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (φ.comm r (r + 1) ((m : ℤ), 0) rfl hr).symm
  have h2 : HomologicalComplex.homologyMap (φ.hom r hr) ((m : ℤ), 0) ≫
      inv ((E'.page r hr).homologyπ ((m : ℤ), 0)) =
      inv ((E.page r hr).homologyπ ((m : ℤ), 0)) ≫
        HomologicalComplex.cyclesMap (φ.hom r hr) ((m : ℤ), 0) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact HomologicalComplex.homologyπ_naturality (φ.hom r hr) ((m : ℤ), 0)
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (HomologicalComplex.homologyMap _ _),
    h2, Category.assoc, HomologicalComplex.cyclesMap_i]
  simp only [Category.assoc]

private lemma isIso_bottomBackStep_of_isZero {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (m : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hz : IsZero ((E.page r hr).X ((m : ℤ) - r, r - 1))) :
    IsIso (bottomBackStep E hE m r hr) := by
  have _ := isIso_homologyπ_bottom hE m r hr
  have hnext : (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next ((m : ℤ), 0) =
      ((m : ℤ) - r, r - 1) :=
    (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next_eq' (by
      simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; omega)
  have _ : IsIso ((E.page r hr).iCycles ((m : ℤ), 0)) :=
    ((E.page r hr).sc ((m : ℤ), 0)).isIso_iCycles (by rw [← hnext] at hz; exact hz.eq_of_tgt _ _)
  dsimp only [bottomBackStep]
  infer_instance

private lemma d_eq_zero_of_epi_bottomBackStep {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (m : ℕ) (r : ℤ) (hr : 2 ≤ r)
    (hepi : Epi (bottomBackStep E hE m r hr)) :
    (E.page r hr).d ((m : ℤ), 0) ((m : ℤ) - r, r - 1) = 0 := by
  have _ := isIso_homologyπ_bottom hE m r hr
  have hcomp : bottomBackStep E hE m r hr ≫
      (E.page r hr).d ((m : ℤ), 0) ((m : ℤ) - r, r - 1) = 0 := by
    dsimp only [bottomBackStep]
    rw [Category.assoc, Category.assoc, HomologicalComplex.iCycles_d, comp_zero, comp_zero]
  exact (cancel_epi (bottomBackStep E hE m r hr)).1 (hcomp.trans (comp_zero).symm)

private def bottomBackIter (E : HomologicalSpectralSequence C 2) (hE : IsFirstQuadrant E)
    (m : ℕ) : ∀ t : ℕ,
    (E.page (2 + (t : ℤ)) (by omega)).X ((m : ℤ), 0) ⟶ (E.page 2 le_rfl).X ((m : ℤ), 0)
  | 0 => 𝟙 _
  | t + 1 =>
      eqToHom (by congr 1) ≫
      bottomBackStep E hE m (2 + (t : ℤ)) (by omega) ≫
      bottomBackIter E hE m t

private lemma bottomBackIter_naturality {E E' : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (hE' : IsFirstQuadrant E') (φ : E ⟶ E') (m t : ℕ) :
    ((φ.hom (2 + (t : ℤ)) (by omega)).f ((m : ℤ), 0)) ≫ bottomBackIter E' hE' m t =
      bottomBackIter E hE m t ≫ ((φ.hom 2 le_rfl).f ((m : ℤ), 0)) := by
  induction t with
  | zero => simp [bottomBackIter]
  | succ t ih =>
    dsimp only [bottomBackIter]
    have heq : ∀ (r₁ r₂ : ℤ) (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂) (h : r₁ = r₂),
        ((φ.hom r₁ hr₁).f ((m : ℤ), 0)) ≫ eqToHom (by subst h; rfl) =
          eqToHom (by subst h; rfl) ≫ ((φ.hom r₂ hr₂).f ((m : ℤ), 0)) := by
      rintro r₁ r₂ hr₁ hr₂ rfl; simp
    have h1 := heq (2 + ((t + 1 : ℕ) : ℤ)) (2 + (t : ℤ) + 1) (by omega) (by omega) (by omega)
    rw [← Category.assoc, h1, Category.assoc,
      ← Category.assoc ((φ.hom (2 + (t : ℤ) + 1) _).f _),
      bottomBackStep_naturality hE hE' φ m (2 + (t : ℤ)) (by omega),
      Category.assoc, ih]
    simp only [Category.assoc]

private lemma isIso_bottomBackIter_of_isZero {E : HomologicalSpectralSequence C 2}
    (hE : IsFirstQuadrant E) (m t : ℕ)
    (hz : ∀ j < t, IsZero ((E.page (2 + (j : ℤ)) (by omega)).X
      ((m : ℤ) - (2 + (j : ℤ)), (2 + (j : ℤ)) - 1))) :
    IsIso (bottomBackIter E hE m t) := by
  induction t with
  | zero => dsimp only [bottomBackIter]; infer_instance
  | succ t ih =>
    dsimp only [bottomBackIter]
    have _ := isIso_bottomBackStep_of_isZero hE m (2 + (t : ℤ)) (by omega)
      (hz t (Nat.lt_succ_self t))
    have _ := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    infer_instance

end EdgeBack

private lemma isZero_singularHomology_of_isZero_coeff {k : Type} [CommRing k]
    {M : ModuleCat.{0} k} (hM : IsZero M) (X : TopCat.{0}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj M).obj X) := by
  have _ : Subsingleton M := ModuleCat.isZero_iff_subsingleton.1 hM
  have hC : IsZero (((singularChainComplexFunctor (ModuleCat.{0} k)).obj M).obj X) := by
    rw [IsZero.iff_id_eq_zero]
    ext d
    have _ : Subsingleton ((((singularChainComplexFunctor (ModuleCat.{0} k)).obj M).obj X).X d) :=
      ((TopCat.toSSet.obj X).chainsLinearEquivFinsupp M d).toEquiv.subsingleton
    exact Subsingleton.elim _ _
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} k) _ n).map_isZero hC

private lemma isIso_spectralObjectMap_abutment_of_isIso_homology
    {Y₁ Y₂ : TopCat.{0}} {X₁ : ℤ → Set Y₁} {X₂ : ℤ → Set Y₂}
    (hX₁ : Monotone X₁) (hX₂ : Monotone X₂) (g : Y₁ ⟶ Y₂) (hg : ∀ q, Set.MapsTo g (X₁ q) (X₂ q))
    (k : Type) [Ring k] (n : ℕ)
    (hIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map g)) :
    IsIso (((CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap
        (𝟙 ((singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)))
        hX₁ hX₂ g hg)).hom (-(n : ℤ))).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  let Cfun := (singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)
  let α := TauCeti.chainFiltrationMap (𝟙 Cfun) hX₁ hX₂ g hg
  let Φ := CochainComplex.spectralObjectMap α
  let e₁a := CochainComplex.filtrationAbutmentIso _ (TauCeti.monotone_chainFiltration Cfun hX₁)
      (-(n : ℤ))
  let e₂a := CochainComplex.filtrationAbutmentIso _ (TauCeti.monotone_chainFiltration Cfun hX₂)
      (-(n : ℤ))
  let e₁b := HomologicalComplex.extendHomologyIso (Cfun.obj Y₁) ComplexShape.embeddingDownNat
      (j' := -(n : ℤ)) (hj' := (rfl : ComplexShape.embeddingDownNat.f n = -(n : ℤ)))
  let e₂b := HomologicalComplex.extendHomologyIso (Cfun.obj Y₂) ComplexShape.embeddingDownNat
      (j' := -(n : ℤ)) (hj' := (rfl : ComplexShape.embeddingDownNat.f n = -(n : ℤ)))
  have hcommA : ((Φ.hom (-(n : ℤ))).app
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫ e₂a.hom =
      e₁a.hom ≫ HomologicalComplex.homologyMap
        (HomologicalComplex.extendMap (Cfun.map g) ComplexShape.embeddingDownNat) (-(n : ℤ)) := by
    dsimp only [e₁a, e₂a]
    rw [CochainComplex.filtrationAbutmentIso_hom, CochainComplex.filtrationAbutmentIso_hom,
      ← Category.assoc, CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom,
      Category.assoc]
    have hdesc :
        cokernel.map _ _ (α.app ⊥) (α.app ⊤) (α.naturality (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
          cokernel.desc _ (CochainComplex.filtrationFunctorArrow _ _ ⊤)
            (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) =
        cokernel.desc _ (CochainComplex.filtrationFunctorArrow _ _ ⊤)
          (by rw [CochainComplex.filtrationFunctor_map_bot, zero_comp]) ≫
          HomologicalComplex.extendMap (Cfun.map g) ComplexShape.embeddingDownNat := by
      refine coequalizer.hom_ext ?_
      simp only [cokernel.π_desc_assoc]
      simp [α]
    rw [← HomologicalComplex.homologyMap_comp, hdesc, HomologicalComplex.homologyMap_comp,
      Category.assoc]
  have hcomm : ((Φ.hom (-(n : ℤ))).app
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫ (e₂a.hom ≫ e₂b.hom) =
      (e₁a.hom ≫ e₁b.hom) ≫ HomologicalComplex.homologyMap (Cfun.map g) n := by
    rw [← Category.assoc, hcommA, Category.assoc,
      HomologicalComplex.extendHomologyIso_hom_naturality (Cfun.map g)
        ComplexShape.embeddingDownNat (j' := -(n : ℤ))
        (hj' := (rfl : ComplexShape.embeddingDownNat.f n = -(n : ℤ))),
      Category.assoc]
  have : IsIso (HomologicalComplex.homologyMap (Cfun.map g) n) := hIso
  have : IsIso (e₁a.hom ≫ e₁b.hom) := inferInstance
  have : IsIso (e₂a.hom ≫ e₂b.hom) := inferInstance
  have : IsIso (((Φ.hom (-(n : ℤ))).app
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ≫ (e₂a.hom ≫ e₂b.hom)) := by
    rw [hcomm]; infer_instance
  exact IsIso.of_isIso_comp_right
    ((Φ.hom (-(n : ℤ))).app (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))
    (e₂a.hom ≫ e₂b.hom)

private lemma isZero_homologicalSerreSSPageOne_bot_of_neg
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (k : Type) [CommRing k]
    (m : ℤ) (hm : m < 0) :
    IsZero (((homologicalSerreSSPageOne p k).page 1 le_rfl).X (m, 0)) := by
  rw [homologicalReindex_page_X]
  exact isZero_serreSpectralSequence_page_two_of_neg hp k (Or.inl hm)

private lemma isZero_edgeInfty_of_isIso_homology
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (k : Type) [CommRing k]
    (hmaps : ∀ q : ℤ, Set.MapsTo p
      (TauCeti.preimageSkeleton (univ : Set B) p q)
      (TauCeti.preimageSkeleton (univ : Set B) (𝟙 B) q))
    (n : ℕ)
    (hpIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p))
    (hS₀_zero : IsZero ((TauCeti.TopCat.serreSpectralObject (univ : Set B) (𝟙 B)
      k).abutmentFiltration 0 (-(n : ℤ)))) :
    IsZero (((homologicalSerreSS p k).page (2 + (n : ℤ)) (by omega)).X (0, (n : ℤ))) := by
  let Cfun := (singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)
  let hX₁ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let hX₀ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)
  let Φ : TauCeti.TopCat.serreSpectralObject (univ : Set B) p k ⟶
      TauCeti.TopCat.serreSpectralObject (univ : Set B) (𝟙 B) k :=
    CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Cfun) hX₁ hX₀ p hmaps)
  let S₁ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p k
  let S₀ := TauCeti.TopCat.serreSpectralObject (univ : Set B) (𝟙 B) k
  have hFiltZero : IsZero (S₁.abutmentFiltration 0 (-(n : ℤ))) := by
    have hNat := Abelian.SpectralObject.opcyclesMapOfHom_fromOpcycles Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
      (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)) (-(n : ℤ))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _)
    rw [← Abelian.SpectralObject.abutmentFiltrationι_eq,
      ← Abelian.SpectralObject.abutmentFiltrationι_eq] at hNat
    have hZeroL : Abelian.SpectralObject.opcyclesMapOfHom Φ
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((0 : ℤ) : EInt)))
        (homOfLE (le_top : ((0 : ℤ) : EInt) ≤ ⊤)) (-(n : ℤ)) ≫
        S₀.abutmentFiltrationι 0 (-(n : ℤ)) = 0 := by
      rw [hS₀_zero.eq_of_src (S₀.abutmentFiltrationι 0 (-(n : ℤ))) 0, comp_zero]
    have _ : IsIso ((Φ.hom (-(n : ℤ))).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) :=
      isIso_spectralObjectMap_abutment_of_isIso_homology hX₁ hX₀ p hmaps k n hpIso
    have hι0 : S₁.abutmentFiltrationι 0 (-(n : ℤ)) = 0 := by
      rw [← cancel_mono ((Φ.hom (-(n : ℤ))).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))), zero_comp]
      exact hNat.symm.trans hZeroL
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (S₁.abutmentFiltrationι 0 (-(n : ℤ))),
      Category.id_comp, zero_comp, hι0]
  exact hFiltZero.of_iso (homologicalSerreEdgeInftyIso hp k n)

private lemma isZero_serreSpectralObject_H_bot_top
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (k : Type) [CommRing k]
    (m : ℕ) (a b : ℤ) (ha : a < 0) (hb : (m : ℤ) + 1 ≤ b) :
    IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p k).H (-(m : ℤ) + 1)).obj
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt))))) ∧
    IsZero (((TauCeti.TopCat.serreSpectralObject (univ : Set B) p k).H (-(m : ℤ) - 1)).obj
      (ComposableArrows.mk₁ (homOfLE (le_top : (b : EInt) ≤ ⊤)))) := by
  let hX := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let F := TauCeti.chainFiltration
    ((singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k))
    (TauCeti.preimageSkeleton (univ : Set B) p)
  let hF := TauCeti.monotone_chainFiltration
    ((singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)) hX
  refine ⟨?_, ?_⟩
  · exact CochainComplex.isZero_spectralObject_H_bot F hF a (-(m : ℤ) + 1)
      ((F a).isZero_homology_of_eq_bot
        (TauCeti.singularChainFiltration_eq_bot (ModuleCat.of k k)
          (TauCeti.preimageSkeleton_eq_empty p ha)) _)
  · exact CochainComplex.isZero_spectralObject_H_top F hF b (-(m : ℤ) - 1)
      (CochainComplex.isZero_homology_cokernel_arrow_of_exhaustive F hF
        (TauCeti.exists_mem_range_singularChainFiltration_arrow (ModuleCat.of k k) hX
          (fun _ hS ↦ TauCeti.exists_subset_preimageSkeleton_of_isCompact p.hom.continuous
            (subset_univ _) hS) (-(m : ℤ) - 1))
        (fun i hi ↦ TauCeti.isZero_homology_cokernel_singularChainFiltration
          (ModuleCat.of k k) (hX (Int.le_add_one le_rfl) :
            TauCeti.preimageSkeleton (univ : Set B) p i ⊆
              TauCeti.preimageSkeleton (univ : Set B) p (i + 1)) (-(m : ℤ) - 1) fun j hj ↦
            TauCeti.TopCat.isZero_singularHomology_preimageSkeleton_succ hp k i j (by omega)))

private lemma epi_EMap_of_isIso_opcycles {C : Type*} [Category* C] [Abelian C]
    {S₁ S₀ : Abelian.SpectralObject C EInt} (Φ : S₁ ⟶ S₀) (q n : ℤ)
    (hIso : IsIso (Abelian.SpectralObject.opcyclesMapOfHom Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt)))
      (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤)) n)) :
    Epi (Abelian.SpectralObject.EMap Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
      (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
      (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (n - 1) n (n + 1) (sub_add_cancel _ _) rfl) := by
  have hOpToE := Abelian.SpectralObject.opcyclesMapOfHom_opcyclesToE Φ
    (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
    (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
    (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
    (n - 1) n (n + 1) (sub_add_cancel _ _) rfl
  have hEpi₀ : Epi (S₀.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
      (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
      (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
      (n - 1) n (n + 1) (sub_add_cancel _ _) rfl) := by
    have hpi := S₀.opcyclesToE_EInftyIsoCokernel_hom q n
    have : Epi (cokernel.π (S₀.abutmentFiltrationMap q n)) := inferInstance
    have : Epi (S₀.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
        (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
        (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
        (n - 1) n (n + 1) (sub_add_cancel _ _) rfl ≫
        (S₀.EInftyIsoCokernel q n).hom) := by
      rw [hpi]; infer_instance
    have hfac : S₀.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
        (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
        (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
        (n - 1) n (n + 1) (sub_add_cancel _ _) rfl =
      (S₀.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
        (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
        (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
        (n - 1) n (n + 1) (sub_add_cancel _ _) rfl ≫
        (S₀.EInftyIsoCokernel q n).hom) ≫ (S₀.EInftyIsoCokernel q n).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; infer_instance
  let p₁ := S₁.opcyclesToE (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
    (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
    (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((q + 1 : ℤ) : EInt))) (Subsingleton.elim _ _)
    (n - 1) n (n + 1) (sub_add_cancel _ _) rfl
  have : Epi (p₁ ≫ Abelian.SpectralObject.EMap Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ (q : EInt)))
      (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one q))
      (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))
      (n - 1) n (n + 1) (sub_add_cancel _ _) rfl) := by
    rw [← hOpToE]; exact epi_comp _ _
  exact epi_of_epi p₁ _

private lemma epi_bottom_page_of_isIso_homology
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p) (k : Type) [CommRing k]
    (hmaps : ∀ q : ℤ, Set.MapsTo p
      (TauCeti.preimageSkeleton (univ : Set B) p q)
      (TauCeti.preimageSkeleton (univ : Set B) (𝟙 B) q))
    (n : ℕ)
    (hpIso : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) (n + 1)).obj
      (ModuleCat.of k k)).map p)) :
    Epi (Abelian.SpectralObject.spectralSequencePageXMap
      Abelian.SpectralObject.coreE₂Cohomological
      (CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap
        (𝟙 ((singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)))
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p)
        (TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) (𝟙 B)) p hmaps))
      (2 + (n : ℤ) + 1) (by omega)
      (CochainComplex.homologicalFiltrationBidegreeEquiv (((n + 1 : ℕ) : ℤ), 0))) := by
  let Cfun := (singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)
  let p₀ : B ⟶ B := 𝟙 B
  have hp₀ : TauCeti.TopCat.serreFibrations p₀ :=
    MorphismProperty.id_mem TauCeti.TopCat.serreFibrations B
  let hX₁ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let hX₀ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p₀
  let Φ : TauCeti.TopCat.serreSpectralObject (univ : Set B) p k ⟶
      TauCeti.TopCat.serreSpectralObject (univ : Set B) p₀ k :=
    CochainComplex.spectralObjectMap (TauCeti.chainFiltrationMap (𝟙 Cfun) hX₁ hX₀ p hmaps)
  let S₁ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p k
  let S₀ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p₀ k
  let m : ℕ := n + 1
  let pq : ℤ × ℤ := CochainComplex.homologicalFiltrationBidegreeEquiv ((m : ℤ), 0)
  have hpq1 : pq.1 = 1 - 2 * (m : ℤ) := by
    have := CochainComplex.homologicalFiltrationBidegreeEquiv_apply ((m : ℤ), 0)
    have h1 := congrArg Prod.fst this
    dsimp [pq] at h1 ⊢; omega
  have hpq2 : pq.2 = (m : ℤ) - 1 := by
    have := CochainComplex.homologicalFiltrationBidegreeEquiv_apply ((m : ℤ), 0)
    have h2 := congrArg Prod.snd this
    dsimp [pq] at h2 ⊢; omega
  have hpq_deg : -(m : ℤ) = pq.1 + pq.2 := by omega
  obtain ⟨hBot₁, hTop₁⟩ := isZero_serreSpectralObject_H_bot_top hp k m
    (pq.2 - (2 + (n : ℤ) + 1) + 2) (pq.2 + (2 + (n : ℤ) + 1) - 1) (by omega) (by omega)
  obtain ⟨hBot₀, hTop₀⟩ := isZero_serreSpectralObject_H_bot_top hp₀ k m
    (pq.2 - (2 + (n : ℤ) + 1) + 2) (pq.2 + (2 + (n : ℤ) + 1) - 1) (by omega) (by omega)
  have hStab := Abelian.SpectralObject.spectralSequencePageXMap_comp_pageXIsoEInfty_hom Φ
    (2 + (n : ℤ) + 1) (by omega) pq (-(m : ℤ)) hpq_deg hBot₁ hTop₁ hBot₀ hTop₀
  have hFromOp := Abelian.SpectralObject.opcyclesMapOfHom_fromOpcycles Φ
    (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
    (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (-(m : ℤ))
    (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _)
  rw [← Abelian.SpectralObject.abutmentFiltrationι_eq,
    ← Abelian.SpectralObject.abutmentFiltrationι_eq] at hFromOp
  have : IsIso (S₁.abutmentFiltrationι (pq.2 + 1) (-(m : ℤ))) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hp k univ (subset_univ _) m
      (by omega)
  have : IsIso (S₀.abutmentFiltrationι (pq.2 + 1) (-(m : ℤ))) :=
    TauCeti.TopCat.isIso_serreSpectralObject_abutmentFiltrationι hp₀ k univ (subset_univ _) m
      (by omega)
  have : IsIso ((Φ.hom (-(m : ℤ))).app
      (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) :=
    isIso_spectralObjectMap_abutment_of_isIso_homology hX₁ hX₀ p hmaps k m hpIso
  have hIsoOp : IsIso (Abelian.SpectralObject.opcyclesMapOfHom Φ
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (-(m : ℤ))) := by
    have : IsIso (Abelian.SpectralObject.opcyclesMapOfHom Φ
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (-(m : ℤ)) ≫
        S₀.abutmentFiltrationι (pq.2 + 1) (-(m : ℤ))) := by
      rw [hFromOp]; infer_instance
    exact IsIso.of_isIso_comp_right
      (Abelian.SpectralObject.opcyclesMapOfHom Φ
        (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (-(m : ℤ)))
      (S₀.abutmentFiltrationι (pq.2 + 1) (-(m : ℤ)))
  have hEpiEMap := epi_EMap_of_isIso_opcycles Φ pq.2 (-(m : ℤ)) hIsoOp
  have : Epi (Abelian.SpectralObject.spectralSequencePageXMap
      Abelian.SpectralObject.coreE₂Cohomological Φ (2 + (n : ℤ) + 1) (by omega) pq ≫
      (S₀.spectralSequencePageXIsoEInfty (2 + (n : ℤ) + 1) (by omega) pq (-(m : ℤ)) hpq_deg
        hBot₀ hTop₀).hom) := by
    rw [hStab]; exact epi_comp _ _
  have hFac : Abelian.SpectralObject.spectralSequencePageXMap
        Abelian.SpectralObject.coreE₂Cohomological Φ (2 + (n : ℤ) + 1) (by omega) pq =
      (Abelian.SpectralObject.spectralSequencePageXMap
        Abelian.SpectralObject.coreE₂Cohomological Φ (2 + (n : ℤ) + 1) (by omega) pq ≫
        (S₀.spectralSequencePageXIsoEInfty (2 + (n : ℤ) + 1) (by omega) pq (-(m : ℤ)) hpq_deg
          hBot₀ hTop₀).hom) ≫
        (S₀.spectralSequencePageXIsoEInfty (2 + (n : ℤ) + 1) (by omega) pq (-(m : ℤ)) hpq_deg
          hBot₀ hTop₀).inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hFac]; infer_instance

private lemma isZero_singularHomology_fiber_of_cw_base
    {E B : TopCat.{0}} [T2Space B] [CWComplex (univ : Set B)] [SimplyConnectedSpace B]
    {p : E ⟶ B} (hp : TauCeti.TopCat.serreFibrations p)
    (hconn : ∀ b : B, PathConnectedSpace (p.fiber b))
    (k : Type) [CommRing k]
    (hpIso : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map p))
    (b₀ : B) :
    ∀ (n : ℕ), 1 ≤ n →
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
        (p.fiber b₀)) := by
  let p₀ : B ⟶ B := 𝟙 B
  have hp₀ : TauCeti.TopCat.serreFibrations p₀ :=
    MorphismProperty.id_mem TauCeti.TopCat.serreFibrations B
  let hX₁ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p
  let hX₀ := TauCeti.monotone_preimageSkeleton (C := (univ : Set B)) p₀
  have hmaps : ∀ q : ℤ, Set.MapsTo p
      (TauCeti.preimageSkeleton (univ : Set B) p q)
      (TauCeti.preimageSkeleton (univ : Set B) p₀ q) := fun q e he ↦ by
    rw [TauCeti.preimageSkeleton_def, Set.mem_preimage] at he ⊢
    exact he
  let Cfun := (singularChainComplexFunctor (ModuleCat.{0} k)).obj (ModuleCat.of k k)
  let α := TauCeti.chainFiltrationMap (𝟙 Cfun) hX₁ hX₀ p hmaps
  let Φ : TauCeti.TopCat.serreSpectralObject (univ : Set B) p k ⟶
      TauCeti.TopCat.serreSpectralObject (univ : Set B) p₀ k :=
    CochainComplex.spectralObjectMap α
  let S₀ := TauCeti.TopCat.serreSpectralObject (univ : Set B) p₀ k
  let E₁ := homologicalSerreSS p k
  let E₀ := homologicalSerreSS p₀ k
  have hE₁ : IsFirstQuadrant E₁ := isFirstQuadrant_homologicalSerreSS hp k
  have hE₀ : IsFirstQuadrant E₀ := isFirstQuadrant_homologicalSerreSS hp₀ k
  let φRaw := Abelian.SpectralObject.spectralSequenceMap
    Abelian.SpectralObject.coreE₂Cohomological Φ
  let φ₁ : homologicalSerreSSPageOne p k ⟶ homologicalSerreSSPageOne p₀ k :=
    homologicalReindexMap 1 le_rfl φRaw
  let φ : E₁ ⟶ E₀ := homologicalReindexMap 2 (by omega) φRaw
  have hfib₀_sub (b : B) : Unique (p₀.fiber b) := ⟨⟨⟨b, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
  have hfib₀_zero (b : B) (q : ℕ) (hq : q ≠ 0) :
      IsZero (((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).obj
        (p₀.fiber b)) := by
    have _ := hfib₀_sub b
    exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) (p₀.fiber b) hq
  have hE₀_zero (r : ℤ) (hr : 2 ≤ r) (a q : ℤ) (hq : 1 ≤ q) :
      IsZero ((E₀.page r hr).X (a, q)) := by
    rcases lt_or_ge a 0 with ha | ha
    · exact isZero_page_X_of_isFirstQuadrant hE₀ hr (Or.inl ha)
    · obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
      obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
      have hz2 : IsZero ((E₀.page 2 le_rfl).X (a', q')) :=
        (isZero_singularHomology_of_isZero_coeff
          (hfib₀_zero b₀ q' (by omega)) B a').of_iso
          (homologicalSerreSSSecondPageIso hp₀ k b₀ a' q')
      exact E₀.prop_page_X_of_le IsZero le_rfl hz2 r hr
  have hS₀_filt (m : ℕ) : ∀ j : ℤ, j < (m : ℤ) →
      IsZero (S₀.abutmentFiltration j (-(m : ℤ))) := by
    intro j hj
    rcases lt_or_ge j 0 with hj0 | hj0
    · exact TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p₀ k univ hj0 _
    · obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj0
      suffices ∀ t : ℕ, (t : ℤ) ≤ (m : ℤ) →
          IsZero (S₀.abutmentFiltration ((t : ℤ) - 1) (-(m : ℤ))) by
        have h1 := this (j' + 1) (by omega)
        simpa [show ((j' + 1 : ℕ) : ℤ) - 1 = (j' : ℤ) by omega] using h1
      intro t
      induction t with
      | zero =>
        intro _
        exact TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration p₀ k univ (by omega) _
      | succ t ih =>
        intro ht
        have hprev : IsZero (S₀.abutmentFiltration ((t : ℤ) - 1) (-(m : ℤ))) := ih (by omega)
        have hzPage := hE₀_zero ((m : ℤ) + 2) (by omega) (t : ℤ) ((m : ℤ) - (t : ℤ)) (by omega)
        let eGr := homologicalSerreSSPageXIsoGraded hp₀ k ((m : ℤ) + 2) (by omega)
          (t : ℤ) ((m : ℤ) - (t : ℤ)) (by omega) (by omega)
        have hEq : -((t : ℤ) + ((m : ℤ) - (t : ℤ))) = -(m : ℤ) := by omega
        have hEinf : IsZero (S₀.EInfty ((t : ℤ) - 1) (-(m : ℤ))) :=
          (hzPage.of_iso eGr.symm).of_iso
            ((S₀.EInftyIsoCokernel ((t : ℤ) - 1) (-(m : ℤ))) ≪≫ eqToIso (by rw [hEq]))
        have hSE := S₀.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact
          (homOfLE (bot_le : (⊥ : EInt) ≤ (((t : ℤ) - 1 : ℤ) : EInt)))
          (homOfLE (Abelian.SpectralObject.coe_le_coe_add_one ((t : ℤ) - 1)))
          (homOfLE (le_top : ((((t : ℤ) - 1) + 1 : ℤ) : EInt) ≤ ⊤))
          (homOfLE (bot_le : (⊥ : EInt) ≤ ((((t : ℤ) - 1) + 1 : ℤ) : EInt)))
          (homOfLE (le_top : (((t : ℤ) - 1 : ℤ) : EInt) ≤ ⊤))
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          (-(m : ℤ) - 1) (-(m : ℤ)) (-(m : ℤ) + 1) (sub_add_cancel _ _) rfl
        have hmid : IsZero (S₀.abutmentFiltration (((t : ℤ) - 1) + 1) (-(m : ℤ))) :=
          hSE.exact.isZero_X₂ (hprev.eq_of_src _ _) (hEinf.eq_of_tgt _ _)
        simpa [show ((t + 1 : ℕ) : ℤ) - 1 = ((t : ℤ) - 1) + 1 by omega] using hmid
  have hφ₁_bot (m : ℤ) : IsIso ((φ₁.hom 1 le_rfl).f (m, 0)) := by
    rcases lt_or_ge m 0 with hm | hm
    · exact (isZero_homologicalSerreSSPageOne_bot_of_neg hp k m hm).isIso
        (isZero_homologicalSerreSSPageOne_bot_of_neg hp₀ k m hm) _
    · obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm
      let q : ℤ := (m' : ℤ) - 1
      let pq : ℤ × ℤ := CochainComplex.homologicalFiltrationBidegreeEquiv ((m' : ℤ), 0)
      have hpq1 : pq.1 = 1 - 2 * (m' : ℤ) := by
        have := congrArg Prod.fst
          (CochainComplex.homologicalFiltrationBidegreeEquiv_apply ((m' : ℤ), 0))
        dsimp [pq] at this ⊢; omega
      have hpq2 : pq.2 = q := by
        have := congrArg Prod.snd
          (CochainComplex.homologicalFiltrationBidegreeEquiv_apply ((m' : ℤ), 0))
        dsimp [pq, q] at this ⊢; omega
      have hnat := TauCeti.filteredSpaceSpectralSequenceFirstPageXIso_hom_naturality
        (ModuleCat.of k k) hX₁ hX₀ p hmaps pq
        q (q + 1) hpq2.symm (by rw [hpq2]) (-(m' : ℤ)) (by omega) (0 + m') (by omega)
      have hf : p ≫ p₀ = p := Category.comp_id p
      let sq : CommSq p p p₀ (𝟙 B) := ⟨rfl⟩
      have hfib0 (b : B) : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj
          (ModuleCat.of k k)).map (sq.fiberMap b)) := by
        have _ := hconn b
        have _ := hfib₀_sub b
        have _ : PathConnectedSpace (p₀.fiber ((𝟙 B) b)) := inferInstance
        exact IsIso.of_isIso_fac_right
          (singularHomologyMap_singularHomology₀ε (ModuleCat.of k k) (sq.fiberMap b))
      have hSigNat := TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality
        (C := (univ : Set B)) hp k hp₀ hf m' 0
        (fun j ↦ sq.fiberMap (map m' j 0)) (fun j x ↦ sq.fiberMap_apply_coe (map m' j 0) x)
      have _ : ∀ j : cell (univ : Set B) m', IsIso (((singularHomologyFunctor (ModuleCat.{0} k)
          0).obj (ModuleCat.of k k)).map (sq.fiberMap (map m' j 0))) := fun j ↦ hfib0 (map m' j 0)
      have hSig : IsIso (Limits.Sigma.map fun j : cell (univ : Set B) m' ↦
          ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).map
            (sq.fiberMap (map m' j 0))) := inferInstance
      have hisoPair : IsIso (TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap p hf
            (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) m'))
          (ModuleCat.of k k) (0 + m')) := by
        rw [← Iso.eq_comp_inv] at hSigNat
        rw [hSigNat]
        exact IsIso.comp_isIso' (IsIso.comp_isIso' inferInstance hSig) inferInstance
      have heq1 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
        (C := (univ : Set B)) (p := p) m' q rfl
      have heq0 := TauCeti.TopCat.ofInclusion_preimageSkeleton_eq_preimageSkeletonPair
        (C := (univ : Set B)) (p := p₀) m' q rfl
      let stepM := TauCeti.filteredSpaceStepMap hX₁ hX₀ p hmaps (Int.le_add_one le_rfl : q ≤ q + 1)
      have hstep : eqToHom heq1.symm ≫ stepM ≫ eqToHom heq0 =
          TopCat.Hom.preimagePairMap p hf
            (TauCeti.skeletonLT_subset_skeletonLT_succ (univ : Set B) m') := by
        have hcoe : ∀ {X : TopCat.{0}} {A₁ B₁ A₂ B₂ : Set X} {h₁ : B₁ ⊆ A₁} {h₂ : B₂ ⊆ A₂}
            (_ : A₁ = A₂) (_ : B₁ = B₂) (heq : TopPair.ofInclusion h₁ = TopPair.ofInclusion h₂)
            (x : (TopPair.ofInclusion h₁).fst), (TopPair.Hom.fst (eqToHom heq) x).1 = x.1 := by
          rintro X A₁ B₁ A₂ B₂ h₁ h₂ rfl rfl heq x; rfl
        refine TopPair.hom_ext_of_fst _ ?_
        ext x; apply Subtype.ext
        rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
        change (TopPair.Hom.fst (eqToHom heq0)
          (TopPair.Hom.fst stepM (TopPair.Hom.fst (eqToHom heq1.symm) x))).1 = _
        have hto0 : (q + 1).toNat = m' := by omega
        have hto1 : (q + 1 + 1).toNat = m' + 1 := by omega
        rw [hcoe (by rw [TauCeti.preimageSkeleton_def, hto1])
            (by rw [TauCeti.preimageSkeleton_def, hto0]) heq0,
          TauCeti.filteredSpaceStepMap_fst_apply,
          hcoe (by rw [TauCeti.preimageSkeleton_def, hto1])
            (by rw [TauCeti.preimageSkeleton_def, hto0]) heq1.symm,
          TopCat.Hom.preimagePairMap_fst]
        exact (TopCat.Hom.coe_preimageMap_apply p hf _ x).symm
      have hstepH := congrArg (fun u ↦ TopPair.singularHomologyMap u (ModuleCat.of k k) (0 + m'))
        hstep
      rw [TopPair.singularHomologyMap_comp, TopPair.singularHomologyMap_comp] at hstepH
      have hEqIso : ∀ {P Q : TopPair.{0}} (h : P = Q),
          IsIso (TopPair.singularHomologyMap (eqToHom h) (ModuleCat.of k k) (0 + m')) := by
        rintro P _ rfl; rw [eqToHom_refl, TopPair.singularHomologyMap_id]; infer_instance
      have _ := hEqIso heq1.symm
      have _ := hEqIso heq0
      have _ : IsIso (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of k k) (0 + m') ≫
          TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m') ≫
          TopPair.singularHomologyMap (eqToHom heq0) (ModuleCat.of k k) (0 + m')) := by
        rw [hstepH]; exact hisoPair
      have : IsIso (TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m') ≫
          TopPair.singularHomologyMap (eqToHom heq0) (ModuleCat.of k k) (0 + m')) :=
        IsIso.of_isIso_comp_left
          (TopPair.singularHomologyMap (eqToHom heq1.symm) (ModuleCat.of k k) (0 + m'))
          (TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m') ≫
            TopPair.singularHomologyMap (eqToHom heq0) (ModuleCat.of k k) (0 + m'))
      have : IsIso (TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m')) :=
        IsIso.of_isIso_comp_right
          (TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m'))
          (TopPair.singularHomologyMap (eqToHom heq0) (ModuleCat.of k k) (0 + m'))
      rw [homologicalReindexMap_hom_f]
      have hφRaw : φRaw =
          TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX₁ hX₀ p hmaps :=
        (TauCeti.filteredSpaceSpectralSequenceMap_def (ModuleCat.of k k) hX₁ hX₀ p hmaps).symm
      rw [hφRaw]
      have h1 : ((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of k k) hX₁ hX₀ p hmaps).hom
          2 le_rfl).f pq =
          (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of k k) hX₁
            pq q (q + 1) hpq2.symm (by rw [hpq2]) (-(m' : ℤ))
            (by omega) (0 + m') (by omega)).hom ≫
          TopPair.singularHomologyMap stepM (ModuleCat.of k k) (0 + m') ≫
          (TauCeti.filteredSpaceSpectralSequenceFirstPageXIso (ModuleCat.of k k) hX₀
            pq q (q + 1) hpq2.symm (by rw [hpq2]) (-(m' : ℤ))
            (by omega) (0 + m') (by omega)).inv := (Iso.eq_comp_inv _).2 hnat
      have hIso2 : IsIso (((TauCeti.filteredSpaceSpectralSequenceMap (ModuleCat.of k k)
          hX₁ hX₀ p hmaps).hom 2 le_rfl).f pq) := by
        rw [h1]; infer_instance
      exact hIso2
  have hφ₂_bot (m : ℤ) : IsIso ((φ.hom 2 le_rfl).f (m, 0)) := by
    have hprev : (ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).prev (m, 0) = (m + 1, 0) :=
      (ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).prev_eq' (by
        simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; omega)
    have hnext : (ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).next (m, 0) = (m - 1, 0) :=
      (ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).next_eq' (by
        simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]; omega)
    let scMap := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} k) _ (m, 0)).map
      (φ₁.hom 1 le_rfl)
    have _ : IsIso scMap.τ₁ := by
      change IsIso ((φ₁.hom 1 le_rfl).f ((ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).prev (m, 0)))
      rw [hprev]; exact hφ₁_bot (m + 1)
    have _ : IsIso scMap.τ₂ := hφ₁_bot m
    have _ : IsIso scMap.τ₃ := by
      change IsIso ((φ₁.hom 1 le_rfl).f ((ComplexShape.up' (⟨-1, 0⟩ : ℤ × ℤ)).next (m, 0)))
      rw [hnext]; exact hφ₁_bot (m - 1)
    let scIso := ShortComplex.isoMk (asIso scMap.τ₁) (asIso scMap.τ₂) (asIso scMap.τ₃)
      scMap.comm₁₂ scMap.comm₂₃
    have : IsIso (HomologicalComplex.homologyMap (φ₁.hom 1 le_rfl) (m, 0)) :=
      ((ShortComplex.homologyFunctor (ModuleCat.{0} k)).mapIso scIso).isIso_hom
    have h12 : (1 : ℤ) ≤ 2 := by omega
    have hcomm := φ₁.comm 1 2 (m, 0) rfl le_rfl
    have hEq : (φ.hom 2 le_rfl).f (m, 0) = (φ₁.hom 2 h12).f (m, 0) := rfl
    rw [hEq]
    have : IsIso (((homologicalSerreSSPageOne p k).iso 1 2 (m, 0) rfl le_rfl).hom ≫
        (φ₁.hom 2 h12).f (m, 0)) := by
      rw [← hcomm]; infer_instance
    exact IsIso.of_isIso_comp_left
      ((homologicalSerreSSPageOne p k).iso 1 2 (m, 0) rfl le_rfl).hom
      ((φ₁.hom 2 h12).f (m, 0))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have hLow (a q : ℤ) (hq1 : 1 ≤ q) (hqn : q < (n : ℤ)) (r : ℤ) (hr : 2 ≤ r) :
        IsZero ((E₁.page r hr).X (a, q)) := by
      rcases lt_or_ge a 0 with ha | ha
      · exact isZero_page_X_of_isFirstQuadrant hE₁ hr (Or.inl ha)
      · obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
        obtain ⟨q', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
        have hz2 : IsZero ((E₁.page 2 le_rfl).X (a', q')) :=
          (isZero_singularHomology_of_isZero_coeff
            (ih q' (by omega) (by omega)) B a').of_iso
            (homologicalSerreSSSecondPageIso hp k b₀ a' q')
        exact E₁.prop_page_X_of_le IsZero le_rfl hz2 r hr
    have hEdgeInftyZero : IsZero ((E₁.page (2 + (n : ℤ)) (by omega)).X (0, (n : ℤ))) :=
      isZero_edgeInfty_of_isIso_homology hp k hmaps n (hpIso n) (hS₀_filt n 0 (by omega))
    have hEpiTop : Epi ((φ.hom (2 + (n : ℤ)) (by omega)).f (((n + 1 : ℕ) : ℤ), 0)) := by
      rw [homologicalReindexMap_hom_f]
      dsimp only [φRaw]
      rw [Abelian.SpectralObject.spectralSequenceMap_hom,
        Abelian.SpectralObject.spectralSequencePageMap_f]
      exact epi_bottom_page_of_isIso_homology hp k hmaps n (hpIso (n + 1))
    have hBackNat := bottomBackIter_naturality hE₁ hE₀ φ (n + 1) n
    have _ : IsIso (bottomBackIter E₀ hE₀ (n + 1) n) :=
      isIso_bottomBackIter_of_isZero hE₀ (n + 1) n fun j _ ↦
        hE₀_zero (2 + (j : ℤ)) (by omega) _ _ (by omega)
    have _ : IsIso ((φ.hom 2 le_rfl).f (((n + 1 : ℕ) : ℤ), 0)) := hφ₂_bot (n + 1 : ℕ)
    have _ : Epi (bottomBackIter E₁ hE₁ (n + 1) n ≫
        ((φ.hom 2 le_rfl).f (((n + 1 : ℕ) : ℤ), 0))) := by
      rw [← hBackNat]; exact epi_comp _ _
    have hEpiIter : Epi (bottomBackIter E₁ hE₁ (n + 1) n) := by
      have hFac : bottomBackIter E₁ hE₁ (n + 1) n =
          (bottomBackIter E₁ hE₁ (n + 1) n ≫ ((φ.hom 2 le_rfl).f (((n + 1 : ℕ) : ℤ), 0))) ≫
            inv ((φ.hom 2 le_rfl).f (((n + 1 : ℕ) : ℤ), 0)) := by
        rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [hFac]; infer_instance
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hIterDef : bottomBackIter E₁ hE₁ (n' + 1 + 1) (n' + 1) =
        eqToHom (by congr 1) ≫
          bottomBackStep E₁ hE₁ (n' + 1 + 1) (2 + (n' : ℤ)) (by omega) ≫
          bottomBackIter E₁ hE₁ (n' + 1 + 1) n' := rfl
    have _ : IsIso (bottomBackIter E₁ hE₁ (n' + 1 + 1) n') :=
      isIso_bottomBackIter_of_isZero hE₁ (n' + 1 + 1) n' fun j hj ↦
        hLow _ _ (by omega) (by omega) (2 + (j : ℤ)) (by omega)
    have hEpiLast : Epi (bottomBackStep E₁ hE₁ (n' + 1 + 1) (2 + (n' : ℤ)) (by omega)) := by
      rw [hIterDef] at hEpiIter
      have hFac : bottomBackStep E₁ hE₁ (n' + 1 + 1) (2 + (n' : ℤ)) (by omega) =
          eqToHom (by congr 1) ≫
            (eqToHom (by congr 1) ≫
              bottomBackStep E₁ hE₁ (n' + 1 + 1) (2 + (n' : ℤ)) (by omega) ≫
              bottomBackIter E₁ hE₁ (n' + 1 + 1) n') ≫
            inv (bottomBackIter E₁ hE₁ (n' + 1 + 1) n') := by
        simp [Category.assoc]
      rw [hFac]; infer_instance
    have hdLast : (E₁.page (2 + (n' : ℤ)) (by omega)).d
        (((n' + 1 + 1 : ℕ) : ℤ), 0)
        ((((n' + 1 + 1 : ℕ) : ℤ) - (2 + (n' : ℤ))), (2 + (n' : ℤ)) - 1) = 0 :=
      d_eq_zero_of_epi_bottomBackStep hE₁ (n' + 1 + 1) (2 + (n' : ℤ)) (by omega) hEpiLast
    have hEdgeIso : IsIso (edgeToInfty E₁ hE₁ (n' + 1)) := by
      have hStepIso : ∀ j < n' + 1,
          IsIso (edgeStep E₁ hE₁ (n' + 1) (2 + (j : ℤ)) (by omega)) := by
        intro j hj
        have hd0 : (E₁.page (2 + (j : ℤ)) (by omega)).d
            (2 + (j : ℤ), ((n' + 1 : ℕ) : ℤ) - (2 + (j : ℤ)) + 1)
            (0, ((n' + 1 : ℕ) : ℤ)) = 0 := by
          by_cases hjn : j = n'
          · subst hjn
            have h1 : (2 + (j : ℤ), ((j + 1 : ℕ) : ℤ) - (2 + (j : ℤ)) + 1) =
                (((j + 1 + 1 : ℕ) : ℤ), 0) := Prod.ext (by omega) (by omega)
            have h2 : (0, ((j + 1 : ℕ) : ℤ)) =
                ((((j + 1 + 1 : ℕ) : ℤ) - (2 + (j : ℤ))), (2 + (j : ℤ)) - 1) :=
              Prod.ext (by omega) (by omega)
            rw [h1, h2]
            exact hdLast
          · exact (hLow (2 + (j : ℤ)) (((n' + 1 : ℕ) : ℤ) - (2 + (j : ℤ)) + 1)
              (by omega) (by omega) (2 + (j : ℤ)) (by omega)).eq_of_src _ _
        have hcol := isColimitEdgeStep E₁ hE₁ (n' + 1) (2 + (j : ℤ)) (by omega)
        let eCok := (colimit.isColimit _).coconePointUniqueUpToIso hcol
        have hfac : cokernel.π _ ≫ eCok.hom =
            edgeStep E₁ hE₁ (n' + 1) (2 + (j : ℤ)) (by omega) :=
          IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hcol
            WalkingParallelPair.one
        have _ : IsIso (cokernel.π ((E₁.page (2 + (j : ℤ)) (by omega)).d
            (2 + (j : ℤ), ((n' + 1 : ℕ) : ℤ) - (2 + (j : ℤ)) + 1)
            (0, ((n' + 1 : ℕ) : ℤ)))) := by
          let e0 := cokernelIsoOfEq hd0 ≪≫ cokernelZeroIsoTarget
          have _ : IsIso (cokernel.π _ ≫ e0.hom) := by
            rw [show cokernel.π _ ≫ e0.hom = 𝟙 _ by simp [e0]]; infer_instance
          exact IsIso.of_isIso_comp_right _ e0.hom
        rw [← hfac]; infer_instance
      suffices ∀ t ≤ n' + 1, IsIso (edgeIter E₁ hE₁ (n' + 1) t) from this (n' + 1) le_rfl
      intro t ht
      induction t with
      | zero => rw [edgeIter_zero]; infer_instance
      | succ t iht =>
        rw [edgeIter_succ]
        have := iht (by omega)
        have := hStepIso t (by omega)
        infer_instance
    have hE2Zero : IsZero ((E₁.page 2 le_rfl).X (0, ((n' + 1 : ℕ) : ℤ))) :=
      hEdgeInftyZero.of_iso (asIso (edgeToInfty E₁ hE₁ (n' + 1)))
    have hH0Zero : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj
        (((singularHomologyFunctor (ModuleCat.{0} k) (n' + 1)).obj (ModuleCat.of k k)).obj
          (p.fiber b₀))).obj B) :=
      hE2Zero.of_iso (homologicalSerreSSSecondPageIso hp k b₀ 0 (n' + 1)).symm
    exact hH0Zero.of_iso (asIso (B.singularHomology₀ε _)).symm

private lemma pathConnectedSpace_mappingPathSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] (f : C(X, Y)) :
    PathConnectedSpace (MappingPathSpace f) := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  refine ⟨⟨MappingPathSpace.incl f x₀⟩, fun p q ↦ ?_⟩
  have hjoin : ∀ r : MappingPathSpace f,
      Joined (MappingPathSpace.incl f (MappingPathSpace.proj f r)) r := fun r ↦
    ⟨⟨⟨fun t ↦ MappingPathSpace.shrinkHomotopy f (t, r), by fun_prop⟩,
      (MappingPathSpace.shrinkHomotopy f).map_zero_left r,
      (MappingPathSpace.shrinkHomotopy f).map_one_left r⟩⟩
  have hmid : Joined (MappingPathSpace.incl f (MappingPathSpace.proj f p))
      (MappingPathSpace.incl f (MappingPathSpace.proj f q)) :=
    (PathConnectedSpace.joined _ _).map (MappingPathSpace.incl f).continuous
  exact (hjoin p).symm.trans (hmid.trans (hjoin q))

private def mappingPathFiberHomeoFiber {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y) :
    MappingPathFiber f.hom y ≃ₜ (TopCat.ofHom (MappingPathSpace.endpoint f.hom)).fiber y :=
  (MappingPathFiber.endpointHomeomorph f.hom y).trans
    { toFun := fun z ↦ ⟨z.1, z.2⟩
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }

/-- **Homotopy-fibre acyclicity from a homology isomorphism**: if `f : X ⟶ Y` is a morphism
between simply connected spaces inducing an isomorphism on `H_n(-; k)` for every `n` (over a
commutative ring `k`), then `MappingPathFiber f (f x)` has trivial positive-degree `k`-homology. -/
theorem subsingleton_singularHomology_mappingPathFiber_of_isIso
    {X Y : TopCat.{0}} [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : X ⟶ Y) (x : X) (k : Type) [CommRing k]
    (hf : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map f)) (i : ℕ) :
    Subsingleton (((singularChains k).obj
      (TopCat.of (MappingPathFiber f.hom (f x)))).homology (i + 1)) := by
  let p : TopCat.of (MappingPathSpace f.hom) ⟶ Y :=
    TopCat.ofHom (MappingPathSpace.endpoint f.hom)
  have hp : TauCeti.TopCat.serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f.hom).mem_serreFibrations
  let hinclHE : ContinuousMap.HomotopyEquiv X (MappingPathSpace f.hom) :=
    MappingPathSpace.homotopyEquiv f.hom
  let incl : X ⟶ TopCat.of (MappingPathSpace f.hom) := TopCat.ofHom hinclHE.toFun
  have hcomp : incl ≫ p = f := by
    ext z
    exact (congrArg p (MappingPathSpace.homotopyEquiv_apply f.hom z)).trans
      (ContinuousMap.congr_fun (MappingPathSpace.endpoint_comp_incl f.hom) z)
  have hinclIso (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map incl) :=
    hinclHE.isWeakHomotopyEquivalence.isIso_singularHomologyMap (ModuleCat.of k k) n
  have hpIso (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map p) := by
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
        (ModuleCat.of k k)).map incl) := hinclIso n
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
        incl ≫ ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p) := by
      rw [← Functor.map_comp, hcomp]; exact hf n
    exact IsIso.of_isIso_comp_left
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map incl)
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p)
  have _ : PathConnectedSpace (MappingPathSpace f.hom) := pathConnectedSpace_mappingPathSpace f.hom
  have hconn_p (b : Y) : PathConnectedSpace (p.fiber b) :=
    pathConnectedSpace_fiber_of_simplyConnected hp b
  let g := TauCeti.sigmaCWApproximationMap Y
  have hg : g.hom.IsWeakHomotopyEquivalence :=
    TauCeti.isWeakHomotopyEquivalence_sigmaCWApproximationMap Y
  let p₁ := TopCat.pullbackFst g p
  have hp₁ : TauCeti.TopCat.serreFibrations p₁ :=
    TauCeti.TopCat.mem_serreFibrations_pullbackFst hp g
  have _ : SimplyConnectedSpace (TauCeti.sigmaCWApproximation Y) :=
    ((hg.isNConnected 2).simplyConnectedSpace_iff le_rfl).2 inferInstance
  have hconn₁ (b₁ : TauCeti.sigmaCWApproximation Y) : PathConnectedSpace (p₁.fiber b₁) := by
    have _ := hconn_p (g b₁)
    exact (TopCat.homeoOfIso (p.fiberPullbackFstIso g b₁)).symm.pathConnectedSpace
  have hp₁Iso (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map p₁) := by
    have hsq : p₁ ≫ g = TopCat.pullbackSnd g p ≫ p := by ext z; exact z.2
    have _ := hg.isIso_singularHomologyMap (ModuleCat.of k k) n
    have _ := (TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hg)
      |>.isIso_singularHomologyMap (ModuleCat.of k k) n
    have _ := hpIso n
    have : IsIso (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
        p₁ ≫ ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map g) := by
      rw [← Functor.map_comp, hsq, Functor.map_comp]; infer_instance
    exact IsIso.of_isIso_comp_right
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map p₁)
      (((singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map g)
  obtain ⟨b₁⟩ : Nonempty (TauCeti.sigmaCWApproximation Y) := inferInstance
  have hz₁ := isZero_singularHomology_fiber_of_cw_base hp₁ hconn₁ k hp₁Iso b₁ (i + 1) (by omega)
  have hz_gb₁ : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (i + 1)).obj
      (ModuleCat.of k k)).obj (p.fiber (g b₁))) :=
    hz₁.of_iso (((singularHomologyFunctor (ModuleCat.{0} k) (i + 1)).obj
      (ModuleCat.of k k)).mapIso (p.fiberPullbackFstIso g b₁)).symm
  have hz_fx : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (i + 1)).obj
      (ModuleCat.of k k)).obj (p.fiber (f x))) :=
    hz_gb₁.of_iso (serreFiberTransportIso hp k (g b₁) (f x) (i + 1)).symm
  have hz_mpf : IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (i + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingPathFiber f.hom (f x)))) :=
    hz_fx.of_iso (((singularHomologyFunctor (ModuleCat.{0} k) (i + 1)).obj
      (ModuleCat.of k k)).mapIso (TopCat.isoOfHomeo (mappingPathFiberHomeoFiber f (f x))))
  exact ModuleCat.isZero_iff_subsingleton.1 hz_mpf

end FiberAcyclicity

/-! ### Section 2: `ℓ`-Primary Exact-Sequence Extraction and Mod-`ℓ` Whitehead Theorem -/

section PrimaryComparison

private lemma bijective_pow_mul {G : Type*} [CommGroup G] {ℓ : ℕ}
    (hBij : Function.Bijective fun a : G ↦ a ^ ℓ) (e : ℕ) :
    Function.Bijective fun a : G ↦ a ^ (ℓ ^ e) := by
  induction e with
  | zero =>
    exact ⟨fun _ _ h ↦ by simpa using h, fun b ↦ ⟨b, by simp⟩⟩
  | succ e ih =>
    have hEq : (fun a : G ↦ a ^ (ℓ ^ (e + 1))) =
        (fun a : G ↦ a ^ ℓ) ∘ (fun a : G ↦ a ^ (ℓ ^ e)) := by
      ext a
      simp [pow_succ, pow_mul]
    rw [hEq]
    exact hBij.comp ih

private lemma eq_one_of_pow_prime_pow {G : Type*} [Group G] {ℓ : ℕ}
    (hInj : ∀ a : G, a ^ ℓ = 1 → a = 1) (e : ℕ) :
    ∀ a : G, a ^ (ℓ ^ e) = 1 → a = 1 := by
  induction e with
  | zero => intro a ha; simpa using ha
  | succ e ih =>
    intro a ha
    rw [pow_succ, pow_mul] at ha
    exact ih a (hInj _ ha)

/-- Pure algebraic extraction from a 5-term exact sequence `Y₁ → F₁ → X₁ → Y₀ → F₀` of groups
(with `Y₁, F₁, X₁, Y₀` commutative, `Y₁` torsion, `a ↦ a ^ ℓ` bijective on `F₁`, and
`a ^ ℓ = 1 → a = 1` on `F₀`): the middle morphism induces a multiplicative isomorphism
`primarySubgroup X₁ ℓ ≃* primarySubgroup Y₀ ℓ`. -/
theorem primarySubgroup_mulEquiv_of_exact
    {Y₁ F₁ X₁ Y₀ F₀ : Type*} [CommGroup Y₁] [CommGroup F₁] [CommGroup X₁]
    [CommGroup Y₀] [Group F₀]
    (g₁ : Y₁ →* F₁) (i₁ : F₁ →* X₁) (h : X₁ →* Y₀) (g₀ : Y₀ →* F₀)
    (hex₁ : ∀ a : F₁, i₁ a = 1 ↔ a ∈ Set.range g₁)
    (hex₂ : ∀ x : X₁, h x = 1 ↔ x ∈ Set.range i₁)
    (hex₃ : ∀ y : Y₀, g₀ y = 1 ↔ y ∈ Set.range h)
    (ℓ : ℕ) [Fact ℓ.Prime]
    (hTor₁ : IsAddTorsion (Additive Y₁))
    (hBij₁ : Function.Bijective fun a : F₁ ↦ a ^ ℓ)
    (hInj₀ : ∀ a : F₀, a ^ ℓ = 1 → a = 1) :
    Nonempty (primarySubgroup X₁ ℓ ≃* primarySubgroup Y₀ ℓ) := by
  let hP : primarySubgroup X₁ ℓ →* primarySubgroup Y₀ ℓ :=
    { toFun := fun x ↦ ⟨h x.1, mem_primarySubgroup_iff.2 <| by
        obtain ⟨e, he⟩ := mem_primarySubgroup_iff.1 x.2
        exact ⟨e, by rw [← map_pow, he, map_one]⟩⟩
      map_one' := Subtype.ext (map_one h)
      map_mul' := fun a b ↦ Subtype.ext (map_mul h a.1 b.1) }
  have hinj : Function.Injective hP := by
    refine (injective_iff_map_eq_one hP).2 fun x hx ↦ Subtype.ext ?_
    have hx1 : h x.1 = 1 := congrArg Subtype.val hx
    obtain ⟨e, he⟩ := mem_primarySubgroup_iff.1 x.2
    obtain ⟨a, ha⟩ := (hex₂ x.1).1 hx1
    have hia : i₁ (a ^ (ℓ ^ e)) = 1 := by rw [map_pow, ha, he]
    obtain ⟨y, hy⟩ := (hex₁ _).1 hia
    obtain ⟨d, hdpos, hdy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hTor₁ (Additive.ofMul y))
    have hdy' : y ^ d = 1 := hdy
    let r : ℕ := d.factorization ℓ
    let u : ℕ := d / (ℓ ^ r)
    have hpow_dvd : ℓ ^ r ∣ d := Nat.ordProj_dvd d ℓ
    have hd_eq : ℓ ^ r * u = d := Nat.mul_div_cancel' hpow_dvd
    have hnotdvd : ¬ ℓ ∣ u := Nat.not_dvd_ordCompl Fact.out (Nat.ne_of_gt hdpos)
    have hcop : Nat.Coprime (ℓ ^ e) u :=
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnotdvd).pow_left e
    have hkill : (a ^ u) ^ (ℓ ^ (r + e)) = 1 := by
      rw [← pow_mul, pow_add, show u * (ℓ ^ r * ℓ ^ e) = ℓ ^ e * (ℓ ^ r * u) by ring,
        hd_eq, pow_mul, ← hy, ← map_pow, hdy', map_one]
    have hua : a ^ u = 1 :=
      (bijective_pow_mul hBij₁ (r + e)).1 (hkill.trans (one_pow _).symm)
    have hux : x.1 ^ u = 1 := by rw [← ha, ← map_pow, hua, map_one]
    have hbez : (Nat.gcdA (ℓ ^ e) u : ℤ) * ((ℓ ^ e : ℕ) : ℤ) +
        (Nat.gcdB (ℓ ^ e) u : ℤ) * (u : ℤ) = 1 := by
      have hg := Nat.gcd_eq_gcd_ab (ℓ ^ e) u
      rw [hcop.gcd_eq_one] at hg
      push_cast at hg ⊢
      linarith
    calc x.1 = x.1 ^ (1 : ℤ) := (zpow_one x.1).symm
      _ = x.1 ^ ((Nat.gcdA (ℓ ^ e) u : ℤ) * ((ℓ ^ e : ℕ) : ℤ) +
            (Nat.gcdB (ℓ ^ e) u : ℤ) * (u : ℤ)) := by rw [hbez]
      _ = (x.1 ^ (ℓ ^ e)) ^ (Nat.gcdA (ℓ ^ e) u : ℤ) *
            (x.1 ^ u) ^ (Nat.gcdB (ℓ ^ e) u : ℤ) := by
        rw [zpow_add, mul_comm (Nat.gcdA _ _ : ℤ), mul_comm (Nat.gcdB _ _ : ℤ),
          zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      _ = 1 := by rw [he, hux, one_zpow, one_zpow, mul_one]
  have hsurj : Function.Surjective hP := by
    intro y
    obtain ⟨e, he⟩ := mem_primarySubgroup_iff.1 y.2
    have hg0 : (g₀ y.1) ^ (ℓ ^ e) = 1 := by rw [← map_pow, he, map_one]
    have hyker : g₀ y.1 = 1 := eq_one_of_pow_prime_pow hInj₀ e (g₀ y.1) hg0
    obtain ⟨x₀, hx₀⟩ := (hex₃ y.1).1 hyker
    have hx₀_ker : h (x₀ ^ (ℓ ^ e)) = 1 := by rw [map_pow, hx₀, he]
    obtain ⟨a, ha⟩ := (hex₂ _).1 hx₀_ker
    obtain ⟨b, hb⟩ := (bijective_pow_mul hBij₁ e).2 a
    dsimp only at hb
    refine ⟨⟨x₀ * (i₁ b)⁻¹, mem_primarySubgroup_iff.2 ⟨e, ?_⟩⟩, Subtype.ext ?_⟩
    · rw [mul_pow, inv_pow, ← map_pow, hb, ha, mul_inv_cancel]
    · change h (x₀ * (i₁ b)⁻¹) = y.1
      rw [map_mul, map_inv, hx₀, (hex₂ (i₁ b)).2 ⟨b, rfl⟩, inv_one, mul_one]
  exact ⟨MulEquiv.ofBijective hP ⟨hinj, hsurj⟩⟩

private def finSuccEquivOption (k : ℕ) : Option (Fin k) ≃ Fin (k + 1) :=
  (finSuccEquiv k).symm

/-- **Serre's Mod-`ℓ` Whitehead Theorem for `ℓ`-primary homotopy groups**: if `f : X ⟶ Y` is a
morphism between simply connected spaces such that `Subsingleton (π_ 2 Y (f x))`, every
`π_{k+2}(Y, f x)` is torsion, and `f` induces an isomorphism on `H_n(-; ZMod ℓ)` for all `n`, then
`f` induces an isomorphism on `ℓ`-primary torsion subgroups of `π_{k+2}` for all `k`. -/
theorem homotopyGroup_primarySubgroup_mulEquiv_of_modPrime_homology
    {X Y : TopCat.{0}} [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (f : X ⟶ Y) (x : X) (ℓ : ℕ) [Fact ℓ.Prime]
    (hpi2Y : Subsingleton (π_ 2 Y (f x)))
    (hTorY : ∀ k : ℕ, IsAddTorsion (Additive (π_ (k + 2) Y (f x))))
    (hf : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) n).obj
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ))).map f))
    (k : ℕ) :
    Nonempty (primarySubgroup (π_ (k + 2) X x) ℓ ≃* primarySubgroup (π_ (k + 2) Y (f x)) ℓ) := by
  let p : TopCat.of (MappingPathSpace f.hom) ⟶ Y :=
    TopCat.ofHom (MappingPathSpace.endpoint f.hom)
  have hp : TauCeti.TopCat.serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f.hom).mem_serreFibrations
  let hinclHE : ContinuousMap.HomotopyEquiv X (MappingPathSpace f.hom) :=
    MappingPathSpace.homotopyEquiv f.hom
  let e₀ : p.fiber (f x) :=
    ⟨hinclHE.toFun x, by
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      exact (congrArg p (MappingPathSpace.homotopyEquiv_apply f.hom x)).trans
        (ContinuousMap.congr_fun (MappingPathSpace.endpoint_comp_incl f.hom) x)⟩
  let φF : MappingPathFiber f.hom (f x) ≃ₜ p.fiber (f x) := mappingPathFiberHomeoFiber f (f x)
  have _ : PathConnectedSpace (MappingPathSpace f.hom) := pathConnectedSpace_mappingPathSpace f.hom
  have _ : PathConnectedSpace (p.fiber (f x)) :=
    pathConnectedSpace_fiber_of_simplyConnected hp (f x)
  have hSubF1 : Subsingleton (π_ 1 (p.fiber (f x)) e₀) := by
    have _ : Subsingleton (π_ 1 (MappingPathSpace f.hom) e₀.1) := by
      have _ : Subsingleton (π_ 1 X x) :=
        HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
      exact (HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin 1) hinclHE x).symm.toEquiv.subsingleton
    have _ : Subsingleton (HomotopyGroup (Option (Fin 1)) Y (f x)) :=
      (HomotopyGroup.congrEquiv (finSuccEquivOption 1)).subsingleton
    refine ⟨fun a b ↦ ?_⟩
    have htriv : ∀ c : π_ 1 (p.fiber (f x)) e₀, c = ⟦GenLoop.const⟧ := fun c ↦ by
      have h0 : HomotopyGroup.map (p.fiberι (f x)).hom (TopCat.Hom.fiberι_apply p (f x) e₀) c =
          ⟦GenLoop.const⟧ := Subsingleton.elim _ _
      obtain ⟨d, rfl⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp).2 h0
      rw [Subsingleton.elim d ⟦GenLoop.const⟧, TauCeti.TopCat.fibrationBoundary_const]
    rw [htriv a, htriv b]
  have _ : Subsingleton (FundamentalGroup (p.fiber (f x)) e₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 hSubF1
  have _ : SimplyConnectedSpace (p.fiber (f x)) :=
    simplyConnectedSpace_of_subsingleton_fundamentalGroup e₀
  have hFℓ (i : ℕ) : Subsingleton (((singularChains (ZMod ℓ)).obj (p.fiber (f x))).homology
      (i + 1)) := by
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) (i + 1)).obj
        (ModuleCat.of (ZMod ℓ) (ZMod ℓ))).obj
        (TopCat.of (MappingPathFiber f.hom (f x)))) :=
      subsingleton_singularHomology_mappingPathFiber_of_isIso f x (ZMod ℓ) hf i
    have hIso := ((singularHomologyFunctor (ModuleCat.{0} (ZMod ℓ)) (i + 1)).obj
      (ModuleCat.of (ZMod ℓ) (ZMod ℓ))).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (MappingPathFiber f.hom (f x))) (Y := p.fiber (f x)) φF)
    exact hIso.symm.toLinearEquiv.toEquiv.subsingleton
  have hBijF (n : ℕ) :
      Function.Bijective fun a : π_ (n + 2) (p.fiber (f x)) e₀ ↦ a ^ ℓ := by
    have hAdd := bijective_zsmul_homotopyGroup_of_subsingleton_singularHomology_zmod ℓ hFℓ e₀ n
    have hEq : (fun a : π_ (n + 2) (p.fiber (f x)) e₀ ↦ a ^ ℓ) =
        Additive.toMul ∘ (fun b : Additive (π_ (n + 2) (p.fiber (f x)) e₀) ↦ (ℓ : ℤ) • b) ∘
          Additive.ofMul := by
      ext a
      change a ^ ℓ = a ^ (ℓ : ℤ)
      rw [zpow_natCast]
    rw [hEq]
    exact Additive.toMul.bijective.comp (hAdd.comp Additive.ofMul.bijective)
  have hInjF0 : ∀ a : π_ (k + 1) (p.fiber (f x)) e₀, a ^ ℓ = 1 → a = 1 := by
    cases k with
    | zero => intro a _; exact Subsingleton.elim a 1
    | succ k' => intro a ha; exact (hBijF k').1 (ha.trans (one_pow ℓ).symm)
  let eOptY1 : HomotopyGroup (Option (Fin (k + 2))) Y (f x) ≃* π_ (k + 3) Y (f x) :=
    HomotopyGroup.congrMulEquiv (finSuccEquivOption (k + 2))
  let eOptY0 : HomotopyGroup (Option (Fin (k + 1))) Y (f x) ≃* π_ (k + 2) Y (f x) :=
    HomotopyGroup.congrMulEquiv (finSuccEquivOption (k + 1))
  let eOptE : HomotopyGroup (Option (Fin (k + 1))) (MappingPathSpace f.hom) e₀.1 ≃*
      π_ (k + 2) (MappingPathSpace f.hom) e₀.1 :=
    HomotopyGroup.congrMulEquiv (finSuccEquivOption (k + 1))
  let g₁ : π_ (k + 3) Y (f x) →* π_ (k + 2) (p.fiber (f x)) e₀ :=
    (TauCeti.TopCat.fibrationBoundaryHom (N := Fin (k + 2)) hp e₀).comp eOptY1.symm.toMonoidHom
  let i₁ : π_ (k + 2) (p.fiber (f x)) e₀ →* π_ (k + 2) (MappingPathSpace f.hom) e₀.1 :=
    HomotopyGroup.mapHom (N := Fin (k + 2)) (p.fiberι (f x)).hom
      (TopCat.Hom.fiberι_apply p (f x) e₀)
  let hMap : π_ (k + 2) (MappingPathSpace f.hom) e₀.1 →* π_ (k + 2) Y (f x) :=
    HomotopyGroup.mapHom (N := Fin (k + 2)) p.hom (Set.mem_singleton_iff.1 e₀.2)
  let g₀ : π_ (k + 2) Y (f x) →* π_ (k + 1) (p.fiber (f x)) e₀ :=
    (TauCeti.TopCat.fibrationBoundaryHom (N := Fin (k + 1)) hp e₀).comp eOptY0.symm.toMonoidHom
  have hex₁ : ∀ a, i₁ a = 1 ↔ a ∈ Set.range g₁ := fun a ↦ by
    constructor
    · intro ha
      obtain ⟨b, hb⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp).2 ha
      exact ⟨eOptY1 b, by
        dsimp only [g₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [MulEquiv.symm_apply_apply,
          congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom (N := Fin (k + 2)) hp e₀) b]
        exact hb⟩
    · rintro ⟨b, rfl⟩
      refine (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp).1 ⟨eOptY1.symm b, ?_⟩
      exact (congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom (N := Fin (k + 2)) hp e₀)
        (eOptY1.symm b)).symm
  have hex₂ : ∀ z, hMap z = 1 ↔ z ∈ Set.range i₁ := fun z ↦ by
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp).2 hz
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp).1 ⟨a, rfl⟩
  have hex₃ : ∀ y, g₀ y = 1 ↔ y ∈ Set.range hMap := fun y ↦ by
    have hnat : ∀ c : HomotopyGroup (Option (Fin (k + 1))) (MappingPathSpace f.hom) e₀.1,
        eOptY0 (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e₀.2) c) =
          HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e₀.2) (eOptE c) := fun c ↦ by
      simp [eOptY0, eOptE, HomotopyGroup.map_congrEquiv]
    constructor
    · intro hy
      have hy' : TauCeti.TopCat.fibrationBoundary hp e₀ (eOptY0.symm y) = ⟦GenLoop.const⟧ := by
        rw [← congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom (N := Fin (k + 1)) hp e₀)]
        exact hy
      obtain ⟨c, hc⟩ :=
        (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).2 hy'
      refine ⟨eOptE c, ?_⟩
      change HomotopyGroup.map p.hom _ (eOptE c) = y
      rw [← hnat c, hc, MulEquiv.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      have hmem : eOptY0.symm (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e₀.2) z) ∈
          Set.range (HomotopyGroup.map p.hom (Set.mem_singleton_iff.1 e₀.2)) := by
        refine ⟨eOptE.symm z, ?_⟩
        apply eOptY0.injective
        rw [MulEquiv.apply_symm_apply, hnat, MulEquiv.apply_symm_apply]
      have hbd := (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp).1 hmem
      change (TauCeti.TopCat.fibrationBoundaryHom (N := Fin (k + 1)) hp e₀)
        (eOptY0.symm (hMap z)) = 1
      rw [congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom (N := Fin (k + 1)) hp e₀)]
      exact hbd
  obtain ⟨eEP⟩ := primarySubgroup_mulEquiv_of_exact g₁ i₁ hMap g₀ hex₁ hex₂ hex₃ ℓ
    (hTorY (k + 1)) (hBijF k) hInjF0
  let eIncl : π_ (k + 2) X x ≃* π_ (k + 2) (MappingPathSpace f.hom) e₀.1 :=
    HomotopyGroup.mulEquivOfHomotopyEquiv (N := Fin (k + 2)) hinclHE x
  let eInclP : primarySubgroup (π_ (k + 2) X x) ℓ ≃*
      primarySubgroup (π_ (k + 2) (MappingPathSpace f.hom) e₀.1) ℓ :=
    { toFun := fun g ↦ ⟨eIncl g.1, mem_primarySubgroup_iff.2 <| by
        obtain ⟨e, he⟩ := mem_primarySubgroup_iff.1 g.2
        exact ⟨e, by rw [← map_pow, he, map_one]⟩⟩
      invFun := fun g ↦ ⟨eIncl.symm g.1, mem_primarySubgroup_iff.2 <| by
        obtain ⟨e, he⟩ := mem_primarySubgroup_iff.1 g.2
        exact ⟨e, by rw [← map_pow, he, map_one]⟩⟩
      left_inv := fun g ↦ Subtype.ext (eIncl.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (eIncl.apply_symm_apply g.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul eIncl a.1 b.1) }
  exact ⟨eInclP.trans eEP⟩

end PrimaryComparison

/-! ### Section 3: Ground Witnesses and Sharpness Counterexamples -/

section GroundAndSharpness

/-- **Ground Witness (Mod-`3` Whitehead on `PUnit`)**: the identity map on `PUnit` satisfies all
hypotheses of `homotopyGroup_primarySubgroup_mulEquiv_of_modPrime_homology` at `ℓ = 3`. -/
theorem punit_primarySubgroup_modThree (k : ℕ) :
    Nonempty (primarySubgroup (π_ (k + 2) (TopCat.of PUnit.{1}) PUnit.unit) 3 ≃*
      primarySubgroup (π_ (k + 2) (TopCat.of PUnit.{1}) PUnit.unit) 3) :=
  homotopyGroup_primarySubgroup_mulEquiv_of_modPrime_homology (𝟙 (TopCat.of PUnit.{1}))
    PUnit.unit 3 inferInstance (fun _ ↦ isAddTorsion_of_finite) (fun _ ↦ inferInstance) k

/-- **Sharpness Counterexample**: in `primarySubgroup_mulEquiv_of_exact`, dropping the `ℓ`-torsion
freeness hypothesis `∀ a : F₀, a ^ ℓ = 1 → a = 1` allows the exact sequence
`1 → 1 → 1 → Z/2 → Z/2`, whose middle map fails to induce an isomorphism on `2`-primary
subgroups. -/
theorem not_mulEquiv_primarySubgroup_without_fiber_injectivity :
    IsEmpty (primarySubgroup (Multiplicative PUnit) 2 ≃*
        primarySubgroup (Multiplicative (ZMod 2)) 2) ∧
      (∃ a : Multiplicative (ZMod 2), a ^ 2 = 1 ∧ a ≠ 1) := by
  refine ⟨⟨fun e ↦ ?_⟩, ⟨Multiplicative.ofAdd (1 : ZMod 2), by decide, by decide⟩⟩
  let x : primarySubgroup (Multiplicative (ZMod 2)) 2 :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), mem_primarySubgroup_iff.2 ⟨1, by decide⟩⟩
  have h1 : x = 1 := by
    have := congrArg e (Subsingleton.elim (e.symm x) 1)
    simpa using this
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1) (congrArg Subtype.val h1)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreModWhitehead
