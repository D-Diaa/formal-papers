module

public import PaperLib.AlgebraicTopology.Spectra.OmegaSpectrum

import PaperLib.AlgebraicTopology.Spectra.MappingFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Fibration
import TauCeti.AlgebraicTopology.SimplicialSet.RealizationPiZero

/-!
# Level-Fibrant Symmetric Spectra and Simplicial $\Omega$-Spectra

Point-set fibrancy predicates, simplicial and positive simplicial $\Omega$-spectrum variants,
bridging from canonical `IsOmegaSpectrum`, closure under terminal objects and binary products,
levelwise equivalence closure, and the level-zero sphere truncation separating positive simplicial
$\Omega$-spectra from simplicial and Kan-homotopy $\Omega$-spectra in `TauCeti.SymmetricSpectrum`.

## Main definitions

* `PaperLib.SymmetricSpectrum.IsSimplicialOmegaSpectrum`,
  `PaperLib.SymmetricSpectrum.IsPositiveSimplicialOmegaSpectrum`: simplicial and positive
  simplicial $\Omega$-spectrum predicates extending `IsLevelFibrant`.
* `PaperLib.SymmetricSpectrum.levelKanHomotopyEquivalences`: levelwise Kan-homotopy equivalences
  of symmetric spectra.
* `PaperLib.SymmetricSpectrum.levelZeroSphereSpectrum`,
  `PaperLib.SymmetricSpectrum.evaluationZeroLevelZeroSphereSpectrumIso`: level-zero sphere
  truncation spectrum and its level-`0` identification with $S^0$.

## Main results

* `PaperLib.SymmetricSpectrum.isSimplicialOmegaSpectrum_iff`,
  `PaperLib.SymmetricSpectrum.isPositiveSimplicialOmegaSpectrum_iff`,
  `PaperLib.SymmetricSpectrum.IsSimplicialOmegaSpectrum.toIsPositiveSimplicialOmegaSpectrum`,
  `PaperLib.SymmetricSpectrum.IsOmegaSpectrum.toIsSimplicialOmegaSpectrum`: characterizations and
  implications among $\Omega$-spectrum variants.
* `PaperLib.SymmetricSpectrum.isSimplicialOmegaSpectrum_iff_of_levelTrivialFibration`,
  `PaperLib.SymmetricSpectrum.isPositiveSimplicialOmegaSpectrum_iff_of_levelTrivialFibration`,
  `PaperLib.SymmetricSpectrum.isOmegaSpectrum_iff_of_levelTrivialFibration`,
  `PaperLib.SymmetricSpectrum.isSimplicialOmegaSpectrum_iff_of_iso`,
  `PaperLib.SymmetricSpectrum.isPositiveSimplicialOmegaSpectrum_iff_of_iso`: transfer across level
  trivial fibrations and isomorphisms (proved under standard Lean axioms).
* `PaperLib.SymmetricSpectrum.isSimplicialOmegaSpectrum_of_isTerminal`,
  `PaperLib.SymmetricSpectrum.isPositiveSimplicialOmegaSpectrum_of_isTerminal`,
  `PaperLib.SymmetricSpectrum.isOmegaSpectrum_of_isTerminal`,
  `PaperLib.SymmetricSpectrum.instIsSimplicialOmegaSpectrumTerminal`,
  `PaperLib.SymmetricSpectrum.instIsOmegaSpectrumTerminal`,
  `PaperLib.SymmetricSpectrum.kanComplex_loops_evaluation_obj`,
  `PaperLib.SymmetricSpectrum.instIsLevelFibrantProd`,
  `PaperLib.SymmetricSpectrum.instIsOmegaSpectrumProd`: closure under terminal objects, loop
  spaces, and binary products.
* `PaperLib.SymmetricSpectrum.levelKanHomotopyEquivalences_iff`,
  `PaperLib.SymmetricSpectrum.levelEquivalences_isomorphisms_le`,
  `PaperLib.SymmetricSpectrum.levelEquivalences_two_out_of_six`,
  `PaperLib.SymmetricSpectrum.instIsMultiplicativeLevelKanHomotopyEquivalences`,
  `PaperLib.SymmetricSpectrum.instHasTwoOutOfThreePropertyLevelKanHomotopyEquivalences`,
  `PaperLib.SymmetricSpectrum.instIsStableUnderRetractsLevelKanHomotopyEquivalences`,
  `PaperLib.SymmetricSpectrum.levelKanHomotopyEquivalences_isomorphisms_le`,
  `PaperLib.SymmetricSpectrum.levelKanHomotopyEquivalences_two_out_of_six`: closure and
  two-out-of-six properties.
* `PaperLib.SymmetricSpectrum.smashPowUnitIso_hom_comp_sphereToUnit_app_zero`,
  `PaperLib.SymmetricSpectrum.isIso_levelZeroSphereSpectrum_smashPowAdjointStructureMap_succ`,
  `PaperLib.SymmetricSpectrum.instIsPositiveSimplicialOmegaSpectrumLevelZeroSphereSpectrum`,
  `PaperLib.SymmetricSpectrum.not_isSimplicialOmegaSpectrum_levelZeroSphereSpectrum`,
  `PaperLib.SymmetricSpectrum.not_isOmegaSpectrum_levelZeroSphereSpectrum`,
  `PaperLib.SymmetricSpectrum.not_isPositiveSimplicialOmegaSpectrum_sphere`,
  `PaperLib.SymmetricSpectrum.not_levelEquivalences_terminalFrom_levelZeroSphereSpectrum`,
  `PaperLib.SymmetricSpectrum.not_levelKanHomotopyEquivalences_terminalFrom_levelZeroSphereSpectrum`
  : positive $\Omega$-spectrum and non-$\Omega$-spectrum separation witnesses.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Modern Birkhäuser Classics,
  Birkhäuser Verlag, Basel, 2009, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7.
* P. S. Hirschhorn, *Model Categories and Their Localizations*, Amer. Math. Soc., 2009,
  doi:10.1090/surv/099.
* M. A. Hovey, B. E. Shipley, and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. (1999),
  doi:10.1090/s0894-0347-99-00320-3.
* M. A. Mandell, J. P. May, S. Schwede, and B. Shipley, *Model categories of diagram spectra*,
  Proc. London Math. Soc. 82 (2001), 441–512, doi:10.1112/s0024611501012692.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace PaperLib.SymmetricSpectrum

open TauCeti TauCeti.SymmetricSpectrum

section SimplicialHelpers

private instance (n : ℕ) : PreservesLimitsOfSize.{0, 0} (TauCeti.SymmetricSpectrum.evaluation n) :=
  (TauCeti.SymmetricSpectrum.freeEvaluationAdjunction n).rightAdjoint_preservesLimits

private instance : PreservesLimitsOfSize.{0, 0} PointedSSet.forgetBasepoint.{0} :=
  PointedSSet.addBasepointForgetAdjunction.{0}.rightAdjoint_preservesLimits

private instance : PreservesLimitsOfSize.{0, 0} (CategoryTheory.ihom PointedSSet.circle) :=
  PointedSSet.suspensionLoopAdjunction.rightAdjoint_preservesLimits

private lemma kanComplex_prod {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y] :
    SSet.KanComplex (X ⨯ Y) := by
  have : (fibrations SSet.{0}).IsStableUnderBaseChange := by rw [fibrations_eq]; infer_instance
  have : Fibration (Limits.prod.fst : X ⨯ Y ⟶ X) := inferInstance
  exact HomotopicalAlgebra.isFibrant_of_fibration (Limits.prod.fst : X ⨯ Y ⟶ X)

private noncomputable def homotopyProdMap {X₁ Y₁ X₂ Y₂ : SSet.{0}} {f₁ g₁ : X₁ ⟶ Y₁}
    {f₂ g₂ : X₂ ⟶ Y₂} (H₁ : SSet.Homotopy f₁ g₁) (H₂ : SSet.Homotopy f₂ g₂) :
    SSet.Homotopy (Limits.prod.map f₁ f₂) (Limits.prod.map g₁ g₂) :=
  SSet.Homotopy.mk' (Limits.prod.lift (H₁.precomp Limits.prod.fst).h (H₂.precomp Limits.prod.snd).h)
    (Limits.prod.hom_ext
      (by rw [Category.assoc, Limits.prod.lift_fst, (H₁.precomp _).h₀, Limits.prod.map_fst])
      (by rw [Category.assoc, Limits.prod.lift_snd, (H₂.precomp _).h₀, Limits.prod.map_snd]))
    (Limits.prod.hom_ext
      (by rw [Category.assoc, Limits.prod.lift_fst, (H₁.precomp _).h₁, Limits.prod.map_fst])
      (by rw [Category.assoc, Limits.prod.lift_snd, (H₂.precomp _).h₁, Limits.prod.map_snd]))

private lemma rlp_monomorphisms_loops_map {E B : PointedSSet.{0}} {p : E ⟶ B}
    (hp : (monomorphisms SSet.{0}).rlp p.right) :
    (monomorphisms SSet.{0}).rlp (PointedSSet.loops.map p).right := by
  let i : Under.mk (𝟙 (Δ[0] : SSet.{0})) ⟶ PointedSSet.circle := Under.homMk PointedSSet.circle.hom
  have : Mono i.right := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let P := Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom i p Under.mkIdInitial
  let Q := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i.right p.right
  have hQ := SSet.rlp_monomorphisms_pullbackObjObjπ_of_rlp hp Q
  intro K L j hj; have : HasLiftingProperty j Q.π := hQ j hj
  exact PointedSSet.hasLiftingProperty_pullbackObjObjπ i p Q P j

private lemma weakEquivalence_two_out_of_six_first {X₁ X₂ X₃ X₄ : SSet.{0}}
    {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₄}
    [WeakEquivalence (u ≫ v)] [WeakEquivalence (v ≫ w)] : WeakEquivalence u := by
  have huv := (SSet.modelCategoryQuillen.weakEquivalence_iff (u ≫ v)).1 inferInstance
  have hvw := (SSet.modelCategoryQuillen.weakEquivalence_iff (v ≫ w)).1 inferInstance
  rw [SSet.toTop.map_comp, TopCat.hom_comp] at huv hvw
  refine (SSet.modelCategoryQuillen.weakEquivalence_iff u).2
    { exists_joined := fun y ↦ ?_, bijective := fun n x ↦ ?_ }
  · obtain ⟨x, hx⟩ := huv.exists_joined ((SSet.toTop.map v).hom y)
    exact ⟨x, hvw.joined_iff.1 (hx.map (SSet.toTop.map w).hom.continuous)⟩
  · have huv_bij := HomotopyGroup.map_comp_map (SSet.toTop.map v).hom rfl
      (SSet.toTop.map u).hom rfl ▸ huv.bijective n x
    have hvw_bij := HomotopyGroup.map_comp_map (SSet.toTop.map w).hom rfl
      (SSet.toTop.map v).hom rfl ▸ hvw.bijective n ((SSet.toTop.map u).hom x)
    have hv_bij : Function.Bijective (HomotopyGroup.map (N := Fin n) (SSet.toTop.map v).hom
        (rfl : (SSet.toTop.map v).hom ((SSet.toTop.map u).hom x) = _)) :=
      ⟨fun a b hab ↦ hvw_bij.1 (congrArg (HomotopyGroup.map (N := Fin n) (SSet.toTop.map w).hom
          (rfl : (SSet.toTop.map w).hom ((SSet.toTop.map v).hom ((SSet.toTop.map u).hom x)) = _))
          hab), fun c ↦ let ⟨_, ha⟩ := huv_bij.2 c; ⟨_, ha⟩⟩
    exact (Function.Bijective.of_comp_iff' hv_bij _).1 huv_bij

private def kanHomotopyEquivalencesSSet : MorphismProperty SSet.{0} :=
  fun _ _ f ↦ SSet.IsWeakHomotopyEquivalence f

private instance : kanHomotopyEquivalencesSSet.IsMultiplicative where
  id_mem X := inferInstanceAs (SSet.IsWeakHomotopyEquivalence (𝟙 X))
  comp_mem _ _ hf hg := @SSet.IsWeakHomotopyEquivalence.comp _ _ _ _ _ hf hg

private instance : kanHomotopyEquivalencesSSet.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := @SSet.IsWeakHomotopyEquivalence.of_postcomp _ _ _ f g hg hfg
  of_precomp f g hf hfg := @SSet.IsWeakHomotopyEquivalence.of_precomp _ _ _ f g hf hfg

private instance : kanHomotopyEquivalencesSSet.IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg := ⟨fun K _ ↦ by
    have hgK := hg.bijective_mapπ₀_pre_app K
    have hi_w : SSet.mapπ₀ ((MonoidalClosed.pre (h.i.left : X ⟶ Z)).app K) ∘
        SSet.mapπ₀ ((MonoidalClosed.pre g).app K) = SSet.mapπ₀ ((MonoidalClosed.pre f).app K) ∘
        SSet.mapπ₀ ((MonoidalClosed.pre (h.i.right : Y ⟶ W)).app K) := by
      rw [← SSet.mapπ₀_pre_app_comp, ← SSet.mapπ₀_pre_app_comp, h.i_w]
    have hr_w : SSet.mapπ₀ ((MonoidalClosed.pre (h.r.left : Z ⟶ X)).app K) ∘
        SSet.mapπ₀ ((MonoidalClosed.pre f).app K) = SSet.mapπ₀ ((MonoidalClosed.pre g).app K) ∘
        SSet.mapπ₀ ((MonoidalClosed.pre (h.r.right : W ⟶ Y)).app K) := by
      rw [← SSet.mapπ₀_pre_app_comp, ← SSet.mapπ₀_pre_app_comp, h.r_w]
    have hret {A B : SSet.{0}} (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A)
        (c : SSet.π₀ ((ihom A).obj K)) :
        SSet.mapπ₀ ((MonoidalClosed.pre i).app K)
          (SSet.mapπ₀ ((MonoidalClosed.pre r).app K) c) = c := by
      rw [← Function.comp_apply (f := SSet.mapπ₀ _), ← SSet.mapπ₀_pre_app_comp, hir,
        MonoidalClosed.pre_id A, NatTrans.id_app]
      exact SSet.mapπ₀_id_apply c
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · have h3 := congrFun hr_w a; have h4 := congrFun hr_w b
      simp only [Function.comp_apply, hab] at h3 h4
      have h5 := congrArg (SSet.mapπ₀ ((MonoidalClosed.pre (h.i.right : Y ⟶ W)).app K))
        (hgK.1 (h3.symm.trans h4))
      rwa [hret h.i.right h.r.right h.retract_right, hret h.i.right h.r.right h.retract_right] at h5
    · obtain ⟨x, hx⟩ := hgK.2 (SSet.mapπ₀ ((MonoidalClosed.pre (h.r.left : Z ⟶ X)).app K) y)
      refine ⟨SSet.mapπ₀ ((MonoidalClosed.pre (h.i.right : Y ⟶ W)).app K) x, ?_⟩
      have h1 := congrFun hi_w x; simp only [Function.comp_apply, hx] at h1
      exact h1.symm.trans (hret h.i.left h.r.left h.retract_left y)⟩

private lemma isWeakHomotopyEquivalence_two_out_of_six_first {X₁ X₂ X₃ X₄ : SSet.{0}}
    {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₄}
    [huv : SSet.IsWeakHomotopyEquivalence (u ≫ v)] [hvw : SSet.IsWeakHomotopyEquivalence (v ≫ w)] :
    SSet.IsWeakHomotopyEquivalence u where
  bijective_mapπ₀_pre_app Z _ := by
    have huv_bij := huv.bijective_mapπ₀_pre_app Z; have hvw_bij := hvw.bijective_mapπ₀_pre_app Z
    rw [SSet.mapπ₀_pre_app_comp] at huv_bij hvw_bij
    have hv_bij : Function.Bijective (SSet.mapπ₀ ((MonoidalClosed.pre v).app Z)) :=
      ⟨fun a b hab ↦ huv_bij.1 (congrArg (SSet.mapπ₀ ((MonoidalClosed.pre u).app Z)) hab),
        fun c ↦ let ⟨_, ha⟩ := hvw_bij.2 c; ⟨_, ha⟩⟩
    exact (Function.Bijective.of_comp_iff _ hv_bij).1 huv_bij

private lemma subsingleton_π₀_of_isTerminal {X : SSet.{0}} (hX : IsTerminal X) :
    Subsingleton (SSet.π₀ X) := ⟨fun a b ↦ by
  obtain ⟨xa, rfl⟩ := SSet.π₀.mk_surjective a; obtain ⟨xb, rfl⟩ := SSet.π₀.mk_surjective b
  let e : X ≅ Δ[0] := hX.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have : IsIso (e.hom.app (Opposite.op ⦋0⦌)) := inferInstance
  have h : xa = xb := ((ConcreteCategory.isIso_iff_bijective _).1 this).1
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  rw [h]⟩

private noncomputable def tensorUnitRightIsoBool :
    (Functor.const SimplexCategoryᵒᵖ).obj Bool ≅ (𝟙_ PointedSSet.{0}).right := by
  let v : Bool → (𝟙_ PointedSSet.{0}).right _⦋0⦌ :=
    fun b ↦ cond b (PointedSSet.tensorUnitSimplex _) ((𝟙_ PointedSSet.{0}).point _)
  have hv : Function.Bijective v := ⟨fun a b hab ↦ by
      cases a <;> cases b
      · rfl
      · exact absurd hab.symm (PointedSSet.tensorUnitSimplex_ne_point _)
      · exact absurd hab (PointedSSet.tensorUnitSimplex_ne_point _)
      · rfl,
    fun s ↦ (PointedSSet.eq_point_or_eq_tensorUnitSimplex s).elim
        (fun h ↦ ⟨false, h.symm⟩) (fun h ↦ ⟨true, h.symm⟩)⟩
  have hdeg : ∀ n : ℕ, Function.Surjective
      ((𝟙_ PointedSSet.{0}).right.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) := fun _ s ↦
    (PointedSSet.eq_point_or_eq_tensorUnitSimplex s).elim
      (fun h ↦ ⟨_, (PointedSSet.map_point _ _).trans h.symm⟩)
      (fun h ↦ ⟨_, (PointedSSet.map_tensorUnitSimplex _).trans h.symm⟩)
  have : IsIso ((SSet.constHomEquiv Bool).symm v) := SSet.isIso_constHomEquiv_symm hv hdeg
  exact asIso ((SSet.constHomEquiv Bool).symm v)

private lemma kanComplex_tensorUnit_right : SSet.KanComplex (𝟙_ PointedSSet.{0}).right :=
  HomotopicalAlgebra.isFibrant_of_fibration (p := tensorUnitRightIsoBool.inv)

private lemma nontrivial_zero_of_iso_tensorUnit {X : PointedSSet.{0}}
    (e : 𝟙_ PointedSSet.{0} ≅ X) : Nontrivial (X.right _⦋0⦌) :=
  have : IsIso (e.hom.right.app (Opposite.op ⦋0⦌)) :=
    inferInstanceAs (IsIso ((PointedSSet.forgetBasepoint.map e.hom).app (Opposite.op ⦋0⦌)))
  ⟨e.hom.right.app _ (PointedSSet.tensorUnitSimplex _),
    e.hom.right.app _ ((𝟙_ PointedSSet.{0}).point _),
    fun h ↦ PointedSSet.tensorUnitSimplex_ne_point _
      (((ConcreteCategory.isIso_iff_bijective _).1 this).1 h)⟩

private lemma bijective_mapπ₀_of_homotopy_inverse {X Y : SSet.{0}} {f : X ⟶ Y} {g : Y ⟶ X}
    (H₁ : SSet.Homotopy (f ≫ g) (𝟙 X)) (H₂ : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    Function.Bijective (SSet.mapπ₀ f) :=
  Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ g,
    fun c ↦ by rw [← SSet.mapπ₀_comp_apply, H₁.mapπ₀_eq, SSet.mapπ₀_id_apply],
    fun c ↦ by rw [← SSet.mapπ₀_comp_apply, H₂.mapπ₀_eq, SSet.mapπ₀_id_apply]⟩

end SimplicialHelpers

/-! ### 1. Level-Fibrant Symmetric Spectra and $\Omega$-Spectrum Classes -/

/-- A symmetric spectrum `E` is a **simplicial $\Omega$-spectrum** if `E` is level-fibrant and every
adjoint structure map $\tilde{\sigma}_n^E : E_n \to \Omega E_{1+n}$ is a Kan–Quillen weak
equivalence of underlying simplicial sets. -/
class IsSimplicialOmegaSpectrum (E : SymmetricSpectrum) : Prop extends IsLevelFibrant E where
  /-- Every adjoint structure map of `E` is a weak equivalence of simplicial sets. -/
  weakEquivalence_smashPowAdjointStructureMap (n : ℕ) :
    WeakEquivalence (E.smashPowAdjointStructureMap n).right

attribute [scoped instance] IsSimplicialOmegaSpectrum.weakEquivalence_smashPowAdjointStructureMap

/-- Characterization of `IsSimplicialOmegaSpectrum E` as level-fibrancy together with levelwise
Kan–Quillen weak equivalences on all adjoint structure maps. -/
@[grind =] theorem isSimplicialOmegaSpectrum_iff (E : SymmetricSpectrum) :
    IsSimplicialOmegaSpectrum E ↔
      IsLevelFibrant E ∧ ∀ n : ℕ, WeakEquivalence (E.smashPowAdjointStructureMap n).right :=
  ⟨fun h ↦ ⟨h.toIsLevelFibrant, h.weakEquivalence_smashPowAdjointStructureMap⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsLevelFibrant := h₁, weakEquivalence_smashPowAdjointStructureMap := h₂ }⟩

/-- A symmetric spectrum `E` is a **positive simplicial $\Omega$-spectrum** if `E` is level-fibrant
and every positive-level adjoint structure map $\tilde{\sigma}_{k+1}^E : E_{k+1} \to \Omega E_{k+2}$
is a Kan–Quillen weak equivalence of underlying simplicial sets. -/
class IsPositiveSimplicialOmegaSpectrum (E : SymmetricSpectrum) : Prop
    extends IsLevelFibrant E where
  /-- Every positive-level adjoint structure map of `E` is a weak equivalence of simplicial sets. -/
  weakEquivalence_smashPowAdjointStructureMap_succ (k : ℕ) :
    WeakEquivalence (E.smashPowAdjointStructureMap (k + 1)).right

attribute [scoped instance]
  IsPositiveSimplicialOmegaSpectrum.weakEquivalence_smashPowAdjointStructureMap_succ

/-- Characterization of `IsPositiveSimplicialOmegaSpectrum E` as level-fibrancy together with
Kan–Quillen weak equivalences on all positive-level adjoint structure maps. -/
@[grind =] theorem isPositiveSimplicialOmegaSpectrum_iff (E : SymmetricSpectrum) :
    IsPositiveSimplicialOmegaSpectrum E ↔ IsLevelFibrant E ∧
      ∀ k : ℕ, WeakEquivalence (E.smashPowAdjointStructureMap (k + 1)).right :=
  ⟨fun h ↦ ⟨h.toIsLevelFibrant, h.weakEquivalence_smashPowAdjointStructureMap_succ⟩,
    fun ⟨h₁, h₂⟩ ↦
      { toIsLevelFibrant := h₁, weakEquivalence_smashPowAdjointStructureMap_succ := h₂ }⟩

namespace IsSimplicialOmegaSpectrum

/-- Every simplicial $\Omega$-spectrum is a positive simplicial $\Omega$-spectrum. -/
instance toIsPositiveSimplicialOmegaSpectrum (E : SymmetricSpectrum)
    [IsSimplicialOmegaSpectrum E] : IsPositiveSimplicialOmegaSpectrum E where
  weakEquivalence_smashPowAdjointStructureMap_succ k :=
    IsSimplicialOmegaSpectrum.weakEquivalence_smashPowAdjointStructureMap (k + 1)

end IsSimplicialOmegaSpectrum

namespace IsOmegaSpectrum

/-- Every Kan-homotopy $\Omega$-spectrum is a simplicial $\Omega$-spectrum. -/
instance toIsSimplicialOmegaSpectrum (E : SymmetricSpectrum)
    [E.IsOmegaSpectrum] : IsSimplicialOmegaSpectrum E where
  weakEquivalence_smashPowAdjointStructureMap n :=
    weakEquivalence_adjointStructureMap_of_isOmegaSpectrum E n

end IsOmegaSpectrum

section Transfer

private lemma smashPowAdjointStructureMap_comm {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ) :
    (E.smashPowAdjointStructureMap n).right ≫
        ((CategoryTheory.ihom PointedSSet.circle).map ((evaluation (1 + n)).map f)).right =
      ((evaluation n).map f).right ≫ (F.smashPowAdjointStructureMap n).right :=
  congrArg Under.Hom.right (Mod.smashPowAdjointStructureMap_hom f n)

private lemma smashPowAdjointStructureMap_mem_iff (W : MorphismProperty SSet.{0})
    [W.HasTwoOutOfThreeProperty] {E F : SymmetricSpectrum} (f : E ⟶ F) (n : ℕ)
    (hf : W ((evaluation n).map f).right)
    (hloop : W (((CategoryTheory.ihom PointedSSet.circle).map
      ((evaluation (1 + n)).map f)).right)) :
    W (E.smashPowAdjointStructureMap n).right ↔ W (F.smashPowAdjointStructureMap n).right := by
  have hcomm := smashPowAdjointStructureMap_comm f n
  exact ⟨fun hE ↦ W.of_precomp _ _ hf (hcomm ▸ W.comp_mem _ _ hE hloop),
    fun hF ↦ W.of_postcomp _ _ hloop (hcomm.symm ▸ W.comp_mem _ _ hf hF)⟩

private lemma weakEquivalence_smashPowAdjointStructureMap_iff_of_levelTrivialFibration
    {E F : SymmetricSpectrum} {p : E ⟶ F} (hp : levelTrivialFibrations p) (n : ℕ) :
    WeakEquivalence (E.smashPowAdjointStructureMap n).right ↔
      WeakEquivalence (F.smashPowAdjointStructureMap n).right := by
  simp only [HomotopicalAlgebra.weakEquivalence_iff]
  exact smashPowAdjointStructureMap_mem_iff (weakEquivalences SSet.{0}) p n
    (by have := weakEquivalence_of_rlp_monomorphisms ((levelTrivialFibrations_iff p).1 hp n)
        exact mem_weakEquivalences _)
    (by have : WeakEquivalence (PointedSSet.loops.map ((evaluation (1 + n)).map p)).right :=
          weakEquivalence_of_rlp_monomorphisms
            (rlp_monomorphisms_loops_map ((levelTrivialFibrations_iff p).1 hp (1 + n)))
        exact (HomotopicalAlgebra.weakEquivalence_iff
          (PointedSSet.loops.map ((evaluation (1 + n)).map p)).right).1 this)

/-- Being a simplicial $\Omega$-spectrum transfers across level trivial fibrations. -/
theorem isSimplicialOmegaSpectrum_iff_of_levelTrivialFibration {E F : SymmetricSpectrum}
    [IsLevelFibrant E] [IsLevelFibrant F] {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    IsSimplicialOmegaSpectrum E ↔ IsSimplicialOmegaSpectrum F := by
  simp only [isSimplicialOmegaSpectrum_iff, ‹IsLevelFibrant E›, ‹IsLevelFibrant F›, true_and]
  exact forall_congr' (weakEquivalence_smashPowAdjointStructureMap_iff_of_levelTrivialFibration hp)

/-- Being a positive simplicial $\Omega$-spectrum transfers across level trivial fibrations. -/
theorem isPositiveSimplicialOmegaSpectrum_iff_of_levelTrivialFibration {E F : SymmetricSpectrum}
    [IsLevelFibrant E] [IsLevelFibrant F] {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    IsPositiveSimplicialOmegaSpectrum E ↔ IsPositiveSimplicialOmegaSpectrum F := by
  simp only [isPositiveSimplicialOmegaSpectrum_iff, ‹IsLevelFibrant E›, ‹IsLevelFibrant F›,
    true_and]
  exact forall_congr' fun k ↦
    weakEquivalence_smashPowAdjointStructureMap_iff_of_levelTrivialFibration hp (k + 1)

/-- Being an $\Omega$-spectrum transfers across level trivial fibrations. -/
theorem isOmegaSpectrum_iff_of_levelTrivialFibration {E F : SymmetricSpectrum}
    [IsLevelFibrant E] [IsLevelFibrant F] {p : E ⟶ F} (hp : levelTrivialFibrations p) :
    E.IsOmegaSpectrum ↔ F.IsOmegaSpectrum := by
  simp only [isOmegaSpectrum_iff, ‹IsLevelFibrant E›, ‹IsLevelFibrant F›, true_and]
  exact forall_congr' fun n ↦ smashPowAdjointStructureMap_mem_iff kanHomotopyEquivalencesSSet p n
    (SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms ((levelTrivialFibrations_iff p).1 hp n))
    (SSet.isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_loops_map ((levelTrivialFibrations_iff p).1 hp (1 + n))))

private lemma levelTrivialFibrations_of_isIso {E F : SymmetricSpectrum} (f : E ⟶ F) [IsIso f] :
    levelTrivialFibrations f := (levelTrivialFibrations_iff f).2 fun n ↦ by
  have : IsIso ((evaluation n).map f).right :=
    inferInstanceAs (IsIso ((evaluation n ⋙ PointedSSet.forgetBasepoint).map f))
  exact MorphismProperty.of_isIso _ _

private lemma congr_of_levelTrivialFibration {P : SymmetricSpectrum → Prop}
    (hfib : ∀ E, P E → IsLevelFibrant E)
    (htf : ∀ {E F} [IsLevelFibrant E] [IsLevelFibrant F] {p : E ⟶ F},
      levelTrivialFibrations p → (P E ↔ P F))
    {E F : SymmetricSpectrum} (e : E ≅ F) : P E ↔ P F :=
  ⟨fun hE ↦ have := hfib E hE; have := (isLevelFibrant_iff_of_iso e).1 ‹_›
    (htf (levelTrivialFibrations_of_isIso e.hom)).1 hE,
   fun hF ↦ have := hfib F hF; have := (isLevelFibrant_iff_of_iso e).2 ‹_›
    (htf (levelTrivialFibrations_of_isIso e.hom)).2 hF⟩

/-- Being a simplicial $\Omega$-spectrum is invariant under isomorphism. -/
theorem isSimplicialOmegaSpectrum_iff_of_iso {E F : SymmetricSpectrum} (e : E ≅ F) :
    IsSimplicialOmegaSpectrum E ↔ IsSimplicialOmegaSpectrum F :=
  congr_of_levelTrivialFibration (fun _ h ↦ h.toIsLevelFibrant)
    isSimplicialOmegaSpectrum_iff_of_levelTrivialFibration e

/-- Being a positive simplicial $\Omega$-spectrum is invariant under isomorphism. -/
theorem isPositiveSimplicialOmegaSpectrum_iff_of_iso {E F : SymmetricSpectrum} (e : E ≅ F) :
    IsPositiveSimplicialOmegaSpectrum E ↔ IsPositiveSimplicialOmegaSpectrum F :=
  congr_of_levelTrivialFibration (fun _ h ↦ h.toIsLevelFibrant)
    isPositiveSimplicialOmegaSpectrum_iff_of_levelTrivialFibration e

end Transfer

/-! ### 2. Characterization and Closure of Level-Fibrant Symmetric Spectra -/

section FibrancyClosure

private lemma isIso_smashPowAdjointStructureMap_of_isTerminal {T : SymmetricSpectrum}
    (hT : IsTerminal T) (n : ℕ) : IsIso (T.smashPowAdjointStructureMap n).right := by
  have : IsIso (T.smashPowAdjointStructureMap n) :=
    Limits.isIso_of_isTerminal (hT.isTerminalObj (evaluation n))
      ((hT.isTerminalObj (evaluation (1 + n))).isTerminalObj
        (CategoryTheory.ihom PointedSSet.circle)) _
  exact inferInstanceAs (IsIso (PointedSSet.forgetBasepoint.map (T.smashPowAdjointStructureMap n)))

/-- Every terminal symmetric spectrum is a simplicial $\Omega$-spectrum. -/
theorem isSimplicialOmegaSpectrum_of_isTerminal {T : SymmetricSpectrum} (hT : IsTerminal T) :
    IsSimplicialOmegaSpectrum T :=
  { toIsLevelFibrant := isLevelFibrant_of_isTerminal hT
    weakEquivalence_smashPowAdjointStructureMap := fun n ↦
      have := isIso_smashPowAdjointStructureMap_of_isTerminal hT n; inferInstance }

/-- Every terminal symmetric spectrum is a positive simplicial $\Omega$-spectrum. -/
theorem isPositiveSimplicialOmegaSpectrum_of_isTerminal {T : SymmetricSpectrum}
    (hT : IsTerminal T) : IsPositiveSimplicialOmegaSpectrum T :=
  have := isSimplicialOmegaSpectrum_of_isTerminal hT; inferInstance

/-- Every terminal symmetric spectrum is an $\Omega$-spectrum. -/
theorem isOmegaSpectrum_of_isTerminal {T : SymmetricSpectrum} (hT : IsTerminal T) :
    T.IsOmegaSpectrum :=
  { toIsLevelFibrant := isLevelFibrant_of_isTerminal hT
    isWeakHomotopyEquivalence_adjointStructureMap := fun n ↦
      have := isIso_smashPowAdjointStructureMap_of_isTerminal hT n; inferInstance }

/-- `⊤_ SymmetricSpectrum` is a simplicial $\Omega$-spectrum. -/
instance instIsSimplicialOmegaSpectrumTerminal : IsSimplicialOmegaSpectrum (⊤_ SymmetricSpectrum) :=
  isSimplicialOmegaSpectrum_of_isTerminal terminalIsTerminal

/-- `⊤_ SymmetricSpectrum` is an $\Omega$-spectrum. -/
instance instIsOmegaSpectrumTerminal : (⊤_ SymmetricSpectrum).IsOmegaSpectrum :=
  isOmegaSpectrum_of_isTerminal terminalIsTerminal

/-- When `E` is level-fibrant, the based loop space $\Omega E_{1+n}$ is a Kan complex. -/
scoped instance kanComplex_loops_evaluation_obj (E : SymmetricSpectrum) [IsLevelFibrant E] (n : ℕ) :
    SSet.KanComplex (PointedSSet.loops.obj ((evaluation (1 + n)).obj E)).right :=
  PointedSSet.kanComplex_ihom PointedSSet.circle ((evaluation (1 + n)).obj E)

/-- The binary product `E ⨯ F` of level-fibrant symmetric spectra is level-fibrant. -/
instance instIsLevelFibrantProd (E F : SymmetricSpectrum) [IsLevelFibrant E] [IsLevelFibrant F] :
    IsLevelFibrant (E ⨯ F) where
  kanComplex_level n :=
    let G := evaluation n ⋙ PointedSSet.forgetBasepoint.{0}
    have : SSet.KanComplex (G.obj E ⨯ G.obj F) :=
      @kanComplex_prod ((evaluation n).obj E).right ((evaluation n).obj F).right
        inferInstance inferInstance
    HomotopicalAlgebra.isFibrant_of_fibration (p := (PreservesLimitPair.iso G E F).hom)

end FibrancyClosure

/-! ### 3. Closure of Level Equivalences and Level Kan-Homotopy Equivalences -/

section LevelEquivalenceClosure

private lemma levelwise_isMultiplicative (P : MorphismProperty SymmetricSpectrum)
    (W : MorphismProperty SSet.{0}) [W.IsMultiplicative]
    (hiff : ∀ {E F : SymmetricSpectrum} (f : E ⟶ F), P f ↔ ∀ n, W ((evaluation n).map f).right) :
    P.IsMultiplicative where
  id_mem E := (hiff (𝟙 E)).2 fun n ↦ by rw [(evaluation n).map_id]; exact W.id_mem _
  comp_mem f g hf hg := (hiff (f ≫ g)).2 fun n ↦ by
    rw [(evaluation n).map_comp, Under.comp_right]
    exact W.comp_mem _ _ ((hiff f).1 hf n) ((hiff g).1 hg n)

private lemma levelwise_hasTwoOutOfThree (P : MorphismProperty SymmetricSpectrum)
    [P.IsStableUnderComposition] (W : MorphismProperty SSet.{0}) [W.HasTwoOutOfThreeProperty]
    (hiff : ∀ {E F : SymmetricSpectrum} (f : E ⟶ F), P f ↔ ∀ n, W ((evaluation n).map f).right) :
    P.HasTwoOutOfThreeProperty where
  comp_mem := P.comp_mem
  of_postcomp f g hg hfg := (hiff f).2 fun n ↦ W.of_postcomp _ _ ((hiff g).1 hg n)
    (by have h := (hiff (f ≫ g)).1 hfg n; rwa [(evaluation n).map_comp, Under.comp_right] at h)
  of_precomp f g hf hfg := (hiff g).2 fun n ↦ W.of_precomp _ _ ((hiff f).1 hf n)
    (by have h := (hiff (f ≫ g)).1 hfg n; rwa [(evaluation n).map_comp, Under.comp_right] at h)

private lemma levelwise_isStableUnderRetracts (P : MorphismProperty SymmetricSpectrum)
    (W : MorphismProperty SSet.{0}) [W.IsStableUnderRetracts]
    (hiff : ∀ {E F : SymmetricSpectrum} (f : E ⟶ F), P f ↔ ∀ n, W ((evaluation n).map f).right) :
    P.IsStableUnderRetracts where
  of_retract h hg := (hiff _).2 fun n ↦ MorphismProperty.of_retract (P := W)
    (h.map (evaluation n ⋙ PointedSSet.forgetBasepoint)) ((hiff _).1 hg n)

private lemma levelwise_two_out_of_six {P : MorphismProperty SymmetricSpectrum}
    [P.HasTwoOutOfThreeProperty] {W : MorphismProperty SSet.{0}}
    (hiff : ∀ {E F : SymmetricSpectrum} (f : E ⟶ F), P f ↔ ∀ n, W ((evaluation n).map f).right)
    (hfirst : ∀ {X₁ X₂ X₃ X₄ : SSet.{0}} {u : X₁ ⟶ X₂} {v : X₂ ⟶ X₃} {w : X₃ ⟶ X₄},
      W (u ≫ v) → W (v ≫ w) → W u)
    {E₁ E₂ E₃ E₄ : SymmetricSpectrum} {u : E₁ ⟶ E₂} {v : E₂ ⟶ E₃} {w : E₃ ⟶ E₄}
    (huv : P (u ≫ v)) (hvw : P (v ≫ w)) : P u ∧ P v ∧ P w ∧ P (u ≫ v ≫ w) := by
  have hu : P u := (hiff u).2 fun n ↦ by
    have h1 := (hiff (u ≫ v)).1 huv n; have h2 := (hiff (v ≫ w)).1 hvw n
    rw [(evaluation n).map_comp, Under.comp_right] at h1 h2; exact hfirst h1 h2
  have hv := P.of_precomp u v hu huv
  exact ⟨hu, hv, P.of_precomp v w hv hvw, P.comp_mem u (v ≫ w) hu hvw⟩

/-- Levelwise Kan-homotopy equivalences of symmetric spectra. -/
@[expose] def levelKanHomotopyEquivalences : MorphismProperty SymmetricSpectrum :=
  levelwise (fun _ _ f ↦ SSet.IsWeakHomotopyEquivalence f)

/-- Membership in `levelKanHomotopyEquivalences` means every level evaluation is a simplicial weak
homotopy equivalence. -/
@[grind =] theorem levelKanHomotopyEquivalences_iff {E F : SymmetricSpectrum} (f : E ⟶ F) :
    levelKanHomotopyEquivalences f ↔
      ∀ n : ℕ, SSet.IsWeakHomotopyEquivalence ((evaluation n).map f).right := levelwise_iff _ f

private lemma levelEquivalences_iff_mem {E F : SymmetricSpectrum} (f : E ⟶ F) :
    levelEquivalences f ↔ ∀ n, weakEquivalences SSet.{0} ((evaluation n).map f).right := by
  simp only [levelEquivalences_iff, HomotopicalAlgebra.weakEquivalence_iff]

/-- Every isomorphism of symmetric spectra is a level equivalence. -/
theorem levelEquivalences_isomorphisms_le : isomorphisms SymmetricSpectrum ≤ levelEquivalences :=
  isomorphisms_le_of_containsIdentities levelEquivalences

/-- **Two-out-of-six** for `levelEquivalences`. -/
theorem levelEquivalences_two_out_of_six {E₁ E₂ E₃ E₄ : SymmetricSpectrum}
    {u : E₁ ⟶ E₂} {v : E₂ ⟶ E₃} {w : E₃ ⟶ E₄}
    (huv : levelEquivalences (u ≫ v)) (hvw : levelEquivalences (v ≫ w)) :
    levelEquivalences u ∧ levelEquivalences v ∧
      levelEquivalences w ∧ levelEquivalences (u ≫ v ≫ w) :=
  levelwise_two_out_of_six levelEquivalences_iff_mem (fun {_ _ _ _ u v w} huv' hvw' ↦ by
    have := (HomotopicalAlgebra.weakEquivalence_iff (u ≫ v)).2 huv'
    have := (HomotopicalAlgebra.weakEquivalence_iff (v ≫ w)).2 hvw'
    exact (HomotopicalAlgebra.weakEquivalence_iff u).1
      (weakEquivalence_two_out_of_six_first (u := u) (v := v) (w := w))) huv hvw

/-- `levelKanHomotopyEquivalences` is closed under identities and composition. -/
instance instIsMultiplicativeLevelKanHomotopyEquivalences :
    levelKanHomotopyEquivalences.IsMultiplicative :=
  levelwise_isMultiplicative levelKanHomotopyEquivalences kanHomotopyEquivalencesSSet
    levelKanHomotopyEquivalences_iff

/-- `levelKanHomotopyEquivalences` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreePropertyLevelKanHomotopyEquivalences :
    levelKanHomotopyEquivalences.HasTwoOutOfThreeProperty :=
  levelwise_hasTwoOutOfThree levelKanHomotopyEquivalences kanHomotopyEquivalencesSSet
    levelKanHomotopyEquivalences_iff

/-- `levelKanHomotopyEquivalences` is stable under retracts in the arrow category. -/
instance instIsStableUnderRetractsLevelKanHomotopyEquivalences :
    levelKanHomotopyEquivalences.IsStableUnderRetracts :=
  levelwise_isStableUnderRetracts levelKanHomotopyEquivalences kanHomotopyEquivalencesSSet
    levelKanHomotopyEquivalences_iff

/-- Every isomorphism of symmetric spectra is a levelwise Kan-homotopy equivalence. -/
theorem levelKanHomotopyEquivalences_isomorphisms_le :
    isomorphisms SymmetricSpectrum ≤ levelKanHomotopyEquivalences :=
  isomorphisms_le_of_containsIdentities levelKanHomotopyEquivalences

/-- **Two-out-of-six** for `levelKanHomotopyEquivalences`. -/
theorem levelKanHomotopyEquivalences_two_out_of_six {E₁ E₂ E₃ E₄ : SymmetricSpectrum}
    {u : E₁ ⟶ E₂} {v : E₂ ⟶ E₃} {w : E₃ ⟶ E₄}
    (huv : levelKanHomotopyEquivalences (u ≫ v)) (hvw : levelKanHomotopyEquivalences (v ≫ w)) :
    levelKanHomotopyEquivalences u ∧ levelKanHomotopyEquivalences v ∧
      levelKanHomotopyEquivalences w ∧ levelKanHomotopyEquivalences (u ≫ v ≫ w) :=
  levelwise_two_out_of_six levelKanHomotopyEquivalences_iff
    (fun huv' hvw' ↦ @isWeakHomotopyEquivalence_two_out_of_six_first _ _ _ _ _ _ _ huv' hvw')
    huv hvw

end LevelEquivalenceClosure

/-! ### 4. Binary Products of $\Omega$-Spectra -/

section BinaryProductOmega

/-- The binary product `E ⨯ F` of $\Omega$-spectra is an $\Omega$-spectrum. -/
instance instIsOmegaSpectrumProd (E F : SymmetricSpectrum)
    [E.IsOmegaSpectrum] [F.IsOmegaSpectrum] :
    (E ⨯ F).IsOmegaSpectrum where
  isWeakHomotopyEquivalence_adjointStructureMap n := by
    let G : SymmetricSpectrum ⥤ SSet.{0} := evaluation n ⋙ PointedSSet.forgetBasepoint.{0}
    let L : SymmetricSpectrum ⥤ SSet.{0} :=
      evaluation (1 + n) ⋙ CategoryTheory.ihom PointedSSet.circle ⋙ PointedSSet.forgetBasepoint.{0}
    let eDom : G.obj (E ⨯ F) ≅ G.obj E ⨯ G.obj F := PreservesLimitPair.iso G E F
    let eCod : L.obj (E ⨯ F) ≅ L.obj E ⨯ L.obj F := PreservesLimitPair.iso L E F
    have hconj : eDom.inv ≫ ((E ⨯ F).smashPowAdjointStructureMap n).right ≫ eCod.hom =
        Limits.prod.map (E.smashPowAdjointStructureMap n).right
          (F.smashPowAdjointStructureMap n).right := Limits.prod.hom_ext
      (by rw [Category.assoc, Category.assoc, PreservesLimitPair.iso_hom, prodComparison_fst]
          exact ((congrArg (eDom.inv ≫ ·) (smashPowAdjointStructureMap_comm Limits.prod.fst n))
            |>.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
              (PreservesLimitPair.iso_inv_fst G E F)))).trans (Limits.prod.map_fst _ _).symm)
      (by rw [Category.assoc, Category.assoc, PreservesLimitPair.iso_hom, prodComparison_snd]
          exact ((congrArg (eDom.inv ≫ ·) (smashPowAdjointStructureMap_comm Limits.prod.snd n))
            |>.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
              (PreservesLimitPair.iso_inv_snd G E F)))).trans (Limits.prod.map_snd _ _).symm)
    obtain ⟨gE, ⟨HE₁⟩, ⟨HE₂⟩⟩ :=
      (isOmegaSpectrum_iff_exists_homotopy_inverse E).1 inferInstance n
    obtain ⟨gF, ⟨HF₁⟩, ⟨HF₂⟩⟩ :=
      (isOmegaSpectrum_iff_exists_homotopy_inverse F).1 inferInstance n
    have : SSet.IsWeakHomotopyEquivalence (Limits.prod.map (E.smashPowAdjointStructureMap n).right
        (F.smashPowAdjointStructureMap n).right) :=
      SSet.IsWeakHomotopyEquivalence.of_homotopy _ (g := Limits.prod.map gE gF)
        (by simpa only [Limits.prod.map_map, Limits.prod.map_id_id] using homotopyProdMap HE₁ HF₁)
        (by simpa only [Limits.prod.map_map, Limits.prod.map_id_id] using homotopyProdMap HE₂ HF₂)
    have : SSet.IsWeakHomotopyEquivalence
        (eDom.inv ≫ ((E ⨯ F).smashPowAdjointStructureMap n).right ≫ eCod.hom) := by rwa [hconj]
    have := SSet.IsWeakHomotopyEquivalence.of_precomp eDom.inv
      (((E ⨯ F).smashPowAdjointStructureMap n).right ≫ eCod.hom)
    exact SSet.IsWeakHomotopyEquivalence.of_postcomp _ eCod.hom

end BinaryProductOmega

/-! ### 5. Level-Zero Sphere Truncation Spectrum and Separation -/

section LevelZeroSphereSpectrum

/-- In level $0$, `sphereToUnit` sends $S^0 \cong \mathbb{S}_0$ to $S^0 \to \mathbb{1}_0$. -/
@[reassoc (attr := simp)] theorem smashPowUnitIso_hom_comp_sphereToUnit_app_zero :
    (PointedSSet.circle.smashPowUnitIso (Fin 0)).hom ≫
        sphereToUnit.natTrans.app (FiniteBijection.mk 0) =
      DayFunctor.ν FiniteBijection PointedSSet.{0} := by
  have h1 := congrArg (fun f : 𝟙_ SymmetricSequence.{0} ⟶ 𝟙_ SymmetricSequence.{0} ↦
    DayFunctor.ν FiniteBijection PointedSSet.{0} ≫ f.natTrans.app (FiniteBijection.mk 0))
    (IsMonHom.one_hom sphereToUnit)
  have h0 : DayFunctor.ν FiniteBijection PointedSSet.{0} ≫
      (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ SymmetricSequence.sphere).natTrans.app
        (FiniteBijection.mk 0) =
      (PointedSSet.circle.smashPowUnitIso (Fin 0)).hom := by
    rw [← PointedSSet.smashPowFunctor_ε]
    exact DayFunctor.ν_comp_one_natTrans_app SymmetricSequence.sphere
  have hone : (MonObj.one : 𝟙_ SymmetricSequence.{0} ⟶ 𝟙_ SymmetricSequence.{0}) = 𝟙 _ := rfl
  simp only [DayFunctor.comp_natTrans, NatTrans.comp_app, reassoc_of% h0,
    hone, DayFunctor.id_natTrans, NatTrans.id_app] at h1
  exact h1.trans (Category.comp_id _)

/-- The symmetric spectrum restricting scalars of the regular Day-unit module along
`sphereToUnit`: level $0$ is isomorphic to $S^0$ and positive levels are zero. -/
noncomputable abbrev levelZeroSphereSpectrum : SymmetricSpectrum :=
  Mod.comapRegular sphereToUnit

/-- Level $0$ of `levelZeroSphereSpectrum` is canonically isomorphic to $S^0$. -/
@[expose] noncomputable def evaluationZeroLevelZeroSphereSpectrumIso :
    (evaluation 0).obj levelZeroSphereSpectrum ≅ 𝟙_ PointedSSet.{0} :=
  (asIso (DayFunctor.ν FiniteBijection PointedSSet.{0})).symm

/-- The inverse of `evaluationZeroLevelZeroSphereSpectrumIso` is the Day-convolution unit map
`DayFunctor.ν FiniteBijection PointedSSet.{0}`. -/
@[simp] theorem evaluationZeroLevelZeroSphereSpectrumIso_inv :
    evaluationZeroLevelZeroSphereSpectrumIso.inv = DayFunctor.ν FiniteBijection PointedSSet.{0} :=
  rfl

/-- The vertex type of level $0$ of `levelZeroSphereSpectrum` is nontrivial. -/
instance instNontrivialEvaluationZeroLevelZeroSphereSpectrum :
    Nontrivial (((evaluation 0).obj levelZeroSphereSpectrum).right _⦋0⦌) :=
  nontrivial_zero_of_iso_tensorUnit evaluationZeroLevelZeroSphereSpectrumIso.symm

/-- Every positive level $n + 1$ of `levelZeroSphereSpectrum` is initial in `PointedSSet`. -/
noncomputable def isInitialEvaluationSuccLevelZeroSphereSpectrum (n : ℕ) :
    IsInitial ((evaluation (n + 1)).obj levelZeroSphereSpectrum) :=
  SymmetricSequence.isInitialUnitObj n

/-- Every positive level $n + 1$ of `levelZeroSphereSpectrum` is terminal in `PointedSSet`. -/
noncomputable def isTerminalEvaluationSuccLevelZeroSphereSpectrum (n : ℕ) :
    IsTerminal ((evaluation (n + 1)).obj levelZeroSphereSpectrum) :=
  SequentialPrespectrum.isTerminalBasepoint.ofIso
    (Under.mkIdInitial.uniqueUpToIso (isInitialEvaluationSuccLevelZeroSphereSpectrum n))

/-- `levelZeroSphereSpectrum` is level-fibrant. -/
instance instIsLevelFibrantLevelZeroSphereSpectrum : IsLevelFibrant levelZeroSphereSpectrum where
  kanComplex_level
    | 0 => @kanComplex_right_of_iso _ _ evaluationZeroLevelZeroSphereSpectrumIso.symm
        kanComplex_tensorUnit_right
    | n + 1 => SSet.kanComplex_of_isTerminal
        ((isTerminalEvaluationSuccLevelZeroSphereSpectrum n).isTerminalObj
          PointedSSet.forgetBasepoint.{0})

/-- Every positive-level adjoint structure map of `levelZeroSphereSpectrum` is an isomorphism of
underlying simplicial sets. -/
theorem isIso_levelZeroSphereSpectrum_smashPowAdjointStructureMap_succ (k : ℕ) :
    IsIso (levelZeroSphereSpectrum.smashPowAdjointStructureMap (k + 1)).right := by
  have hCod : IsTerminal ((CategoryTheory.ihom PointedSSet.circle).obj
      ((evaluation (1 + (k + 1))).obj levelZeroSphereSpectrum)) := by
    rw [Nat.add_comm 1 (k + 1)]
    exact (isTerminalEvaluationSuccLevelZeroSphereSpectrum (k + 1)).isTerminalObj
      (CategoryTheory.ihom PointedSSet.circle)
  have : IsIso (levelZeroSphereSpectrum.smashPowAdjointStructureMap (k + 1)) :=
    Limits.isIso_of_isTerminal (isTerminalEvaluationSuccLevelZeroSphereSpectrum k) hCod _
  exact inferInstanceAs (IsIso (PointedSSet.forgetBasepoint.map
    (levelZeroSphereSpectrum.smashPowAdjointStructureMap (k + 1))))

/-- `levelZeroSphereSpectrum` is a positive simplicial $\Omega$-spectrum. -/
instance instIsPositiveSimplicialOmegaSpectrumLevelZeroSphereSpectrum :
    IsPositiveSimplicialOmegaSpectrum levelZeroSphereSpectrum where
  weakEquivalence_smashPowAdjointStructureMap_succ k := by
    have := isIso_levelZeroSphereSpectrum_smashPowAdjointStructureMap_succ k
    infer_instance

private lemma not_bijective_mapπ₀_from_levelZeroSphereSpectrum_zero {Y : SSet.{0}}
    (hY : IsTerminal Y) (f : ((evaluation 0).obj levelZeroSphereSpectrum).right ⟶ Y) :
    ¬ Function.Bijective (SSet.mapπ₀ f) := fun hbij ↦ by
  let e : (Functor.const SimplexCategoryᵒᵖ).obj Bool ≅
      ((evaluation 0).obj levelZeroSphereSpectrum).right :=
    tensorUnitRightIsoBool ≪≫
      PointedSSet.forgetBasepoint.mapIso evaluationZeroLevelZeroSphereSpectrumIso.symm
  have he_eq : SSet.mapπ₀ e.hom (SSet.π₀.mk true) = SSet.mapπ₀ e.hom (SSet.π₀.mk false) :=
    hbij.1 ((subsingleton_π₀_of_isTerminal hY).elim _ _)
  have hc : SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) true =
      SSet.π₀.mk (X := (Functor.const SimplexCategoryᵒᵖ).obj Bool) false := by
    simpa only [← SSet.mapπ₀_comp_apply, Iso.hom_inv_id, SSet.mapπ₀_id_apply] using
      congrArg (SSet.mapπ₀ e.inv) he_eq
  exact Bool.noConfusion (show true = false by
    simpa only [SSet.homConstEquiv_apply_mk, NatTrans.id_app, ConcreteCategory.id_apply] using
      congrArg (SSet.homConstEquiv Bool _ (𝟙 _)) hc)

private lemma not_bijective_mapπ₀_adj_zero : ¬ Function.Bijective
    (SSet.mapπ₀ (levelZeroSphereSpectrum.smashPowAdjointStructureMap 0).right) :=
  not_bijective_mapπ₀_from_levelZeroSphereSpectrum_zero
    (((isTerminalEvaluationSuccLevelZeroSphereSpectrum 0).isTerminalObj
      (CategoryTheory.ihom PointedSSet.circle)).isTerminalObj PointedSSet.forgetBasepoint.{0}) _

/-- `levelZeroSphereSpectrum` is **not** a simplicial $\Omega$-spectrum. -/
theorem not_isSimplicialOmegaSpectrum_levelZeroSphereSpectrum :
    ¬ IsSimplicialOmegaSpectrum levelZeroSphereSpectrum := fun h ↦ by
  have := h.weakEquivalence_smashPowAdjointStructureMap 0
  exact not_bijective_mapπ₀_adj_zero
    (SSet.bijective_mapπ₀_of_weakEquivalence
      (levelZeroSphereSpectrum.smashPowAdjointStructureMap 0).right)

/-- `levelZeroSphereSpectrum` is **not** an $\Omega$-spectrum. -/
theorem not_isOmegaSpectrum_levelZeroSphereSpectrum :
    ¬ levelZeroSphereSpectrum.IsOmegaSpectrum := fun h ↦
  not_isSimplicialOmegaSpectrum_levelZeroSphereSpectrum
    (@IsOmegaSpectrum.toIsSimplicialOmegaSpectrum levelZeroSphereSpectrum h)

/-- The terminal morphism out of `levelZeroSphereSpectrum` is **not** a level equivalence. -/
theorem not_levelEquivalences_terminalFrom_levelZeroSphereSpectrum :
    ¬ levelEquivalences (terminal.from levelZeroSphereSpectrum) := fun h ↦ by
  have := (levelEquivalences_iff _).1 h 0
  exact not_bijective_mapπ₀_from_levelZeroSphereSpectrum_zero
    (terminalIsTerminal.isTerminalObj (evaluation 0 ⋙ PointedSSet.forgetBasepoint.{0})) _
    (SSet.bijective_mapπ₀_of_weakEquivalence
      ((evaluation 0).map (terminal.from levelZeroSphereSpectrum)).right)

/-- The terminal morphism out of `levelZeroSphereSpectrum` is **not** a levelwise
Kan-homotopy equivalence. -/
theorem not_levelKanHomotopyEquivalences_terminalFrom_levelZeroSphereSpectrum :
    ¬ levelKanHomotopyEquivalences (terminal.from levelZeroSphereSpectrum) := fun h ↦ by
  obtain ⟨_, ⟨H₁⟩, ⟨H₂⟩⟩ := (SSet.isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    ((evaluation 0).map (terminal.from levelZeroSphereSpectrum)).right).1
    ((levelKanHomotopyEquivalences_iff _).1 h 0)
  exact not_bijective_mapπ₀_from_levelZeroSphereSpectrum_zero
    (terminalIsTerminal.isTerminalObj (evaluation 0 ⋙ PointedSSet.forgetBasepoint.{0}))
    ((evaluation 0).map (terminal.from levelZeroSphereSpectrum)).right
    (bijective_mapπ₀_of_homotopy_inverse H₁ H₂)

/-- The vertex type of level $0$ of the sphere symmetric spectrum $\mathbb{S}$ is nontrivial. -/
scoped instance instNontrivialEvaluationZeroSphere :
    Nontrivial (((evaluation 0).obj (𝟙_ SymmetricSpectrum)).right _⦋0⦌) :=
  nontrivial_zero_of_iso_tensorUnit (PointedSSet.circle.smashPowUnitIso (Fin 0))

/-- The sphere symmetric spectrum $\mathbb{S}$ is **not** a positive simplicial
$\Omega$-spectrum. -/
theorem not_isPositiveSimplicialOmegaSpectrum_sphere :
    ¬ IsPositiveSimplicialOmegaSpectrum (𝟙_ SymmetricSpectrum) := fun h ↦
  not_isLevelFibrant_unit h.toIsLevelFibrant

end LevelZeroSphereSpectrum

end PaperLib.SymmetricSpectrum
