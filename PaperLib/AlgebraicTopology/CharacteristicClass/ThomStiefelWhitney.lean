module

public import PaperLib.AlgebraicTopology.CharacteristicClass.RelativeSteenrod
public import PaperLib.AlgebraicTopology.CharacteristicClass.WuAdemIdentity
public import PaperLib.AlgebraicTopology.Duality.ModTwoThom
public import PaperLib.Topology.VectorBundle.AssociatedBundle

import PaperLib.AlgebraicTopology.CharacteristicClass.RelativeSteenrodCup
import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.Topology.Covering.Homeomorph

/-!
# Stiefel–Whitney Characteristic Classes from the Thom Isomorphism and Steenrod Squares

Constructs the mod-$2$ Stiefel–Whitney characteristic classes `thomBundleSW` of finite-rank real
coordinate vector bundles (`TauCeti.FiniteRankBundleCore ℝ B`) via Thom's formula
$w_i(E) = \Phi_E^{-1}(\mathrm{Sq}^i(u_E))$ under any natural mod-$2$ Steenrod system
`TopCat.IsNaturalModTwoSteenrodSystem`, and proves all six axioms of a natural Stiefel–Whitney
assignment—rank bounds, isomorphism invariance, contravariant pullback naturality, the Whitney
product formula, nontriviality on $\gamma_1^1 \to \mathbb{R}\mathrm{P}^1$
via path-connectedness of $\gamma_1^1 \setminus 0$ and the mod-$2$ Gysin sequence, and Wu's
formula via the Adem–Wu recurrence—under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.thomBundleSW`: the $i$-th mod-$2$ Stiefel–Whitney class
  $\Phi_E^{-1}(\mathrm{Sq}^i(u_E)) \in H^i(B; \mathbb{Z}/2\mathbb{Z})$ of a finite-rank real
  bundle core `E`.

## Main results

- `PaperLib.AlgebraicTopology.pathConnectedSpace_zeroSectionCompl_tautologicalLineCore_one`:
  path-connectedness of the deleted total space of the tautological line bundle
  $\gamma_1^1 \to \mathbb{R}\mathrm{P}^1$.
- `PaperLib.AlgebraicTopology.thomBundleSW_isStiefelWhitneySeq`: $w_0(E) = 1$ and $w_i(E) = 0$
  for $i > \mathrm{rank}(E)$.
- `PaperLib.AlgebraicTopology.thomBundleSW_eq_of_iso`: bundle-isomorphism invariance of
  `thomBundleSW`.
- `PaperLib.AlgebraicTopology.thomBundleSW_pullback`: contravariant pullback naturality of
  `thomBundleSW`.
- `PaperLib.AlgebraicTopology.thomBundleSW_whitneySum`: the Whitney product theorem
  $w(E_1 \oplus E_2) = w(E_1) \smile w(E_2)$.
- `PaperLib.AlgebraicTopology.thomBundleSW_tautologicalLineCore_one_ne_zero`: nontriviality
  $w_1(\gamma_1^1) \ne 0$ over $\mathbb{R}\mathrm{P}^1$.
- `PaperLib.AlgebraicTopology.thomBundleSW_satisfiesAdemWuRecurrence` and
  `PaperLib.AlgebraicTopology.thomBundleSW_isWuStiefelWhitney`: verification of the Adem--Wu
  recurrence and Wu's unreduced Stiefel--Whitney formula for `thomBundleSW`.

## References

- R. Thom, *Espaces fibrés en sphères et carrés de Steenrod*, Ann. Sci. École Norm. Sup. (3) 69
  (1952), 109–182.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), Chapters 4 & 8.
- W.-T. Wu, *Classes caractéristiques et $i$-carrés d'une variété*, C. R. Acad. Sci. Paris 230
  (1950), 508–511.
- W.-T. Wu, *On Pontryagin classes. II*, Sci. Sinica 4 (1955), 455–490.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology CategoryTheory Limits MonoidalCategory TauCeti Bundle

private abbrev M₂ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

private abbrev R₀ : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2))

/-! ### 1. Connectedness of γ₁¹ ∖ 0 -/

/-- The deleted total space of the tautological real line bundle `tautologicalLineCore 1` over
$\mathbb{R}\mathrm{P}^1$ is path-connected. -/
theorem pathConnectedSpace_zeroSectionCompl_tautologicalLineCore_one :
    PathConnectedSpace (TauCeti.zeroSectionCompl (Fin 1 → ℝ)
      (TauCeti.RealProjectiveSpace.tautologicalLineCore 1).core.Fiber) := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let L := TauCeti.RealProjectiveSpace.tautologicalLineCore 1
  let _instMul : MulAction PUnit.{1} S1 :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let _instCont : ContinuousConstSMul PUnit.{1} S1 := ⟨fun _ ↦ continuous_id⟩
  let _instCanc : IsCancelSMul PUnit.{1} S1 := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  have hp1 : IsQuotientCoveringMap (id : S1 → S1) PUnit.{1} := by
    rw [isQuotientCoveringMap_iff_isCoveringMap_and]
    refine ⟨IsCoveringMap.id, Function.surjective_id, _instCont, _instCanc, fun {e₁ e₂} ↦ ?_⟩
    exact ⟨fun h ↦ ⟨PUnit.unit, h.symm⟩, fun ⟨_, hg⟩ ↦ hg.symm⟩
  let mkMap : C(S1, TauCeti.RealProjectiveSpace 1) :=
    ⟨TauCeti.RealProjectiveSpace.mk 1, TauCeti.RealProjectiveSpace.continuous_mk 1⟩
  let eChar : hp1.associatedFiniteRankBundle
        (1 : PUnit.{1} →* ((Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))ˣ) ≅
      hp1.associatedFiniteRankBundle
        ((Bundle.characterRep Bundle.intUnitsSignChar).comp (1 : PUnit.{1} →* ℤˣ)) :=
    hp1.associatedFiniteRankBundleIso (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ)) fun g ↦ by
      simp
  let eIso : TauCeti.FiniteRankBundleCore.trivial ℝ S1 1 ≅ L.pullback mkMap :=
    (hp1.associatedFiniteRankBundleOneIso 1).symm.trans
      (eChar.trans
        (hp1.associatedFiniteRankBundlePullbackIso
          (TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk 1)
          (ContinuousMap.id S1) mkMap (1 : PUnit.{1} →* ℤˣ) (fun _ ↦ rfl)
          (fun _ _ ↦ (one_smul (ℤˣ) _).symm)
          (Bundle.characterRep Bundle.intUnitsSignChar)).symm)
  let mkTriv : S1 × { v : Fin 1 → ℝ // 0 < v 0 } →
      (TauCeti.FiniteRankBundleCore.trivial ℝ S1 1).core.TotalSpace := fun p ↦
    Bundle.TotalSpace.mk' (Fin 1 → ℝ) p.1 p.2.1
  let φ : S1 × { v : Fin 1 → ℝ // 0 < v 0 } →
      TauCeti.zeroSectionCompl (Fin 1 → ℝ) L.core.Fiber := fun p ↦
    ⟨L.pullbackLift mkMap (eIso.hom.totalSpaceMap (mkTriv p)), by
      rw [TauCeti.mem_zeroSectionCompl, L.pullbackLift_snd]
      have hmk : eIso.hom.totalSpaceMap (mkTriv p) =
          ⟨p.1, eIso.hom.fiberMap p.1 p.2.1⟩ :=
        VectorBundleCore.CoordinateHom.totalSpaceMap_mk eIso.hom p.1
          (p.2.1 : (TauCeti.FiniteRankBundleCore.trivial ℝ S1 1).core.Fiber p.1)
      rw [hmk]
      dsimp only
      intro h0
      have h1 : eIso.inv.fiberMap p.1 (eIso.hom.fiberMap p.1 p.2.1) =
          eIso.inv.fiberMap p.1 0 := congrArg (eIso.inv.fiberMap p.1) h0
      have h2 : (eIso.inv.fiberMap p.1).comp (eIso.hom.fiberMap p.1) =
          ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
        (TauCeti.FiniteRankBundleCore.fiberMap_comp eIso.hom eIso.inv p.1).symm.trans
          (by rw [eIso.hom_inv_id, TauCeti.FiniteRankBundleCore.fiberMap_id]; rfl)
      have h3 : eIso.inv.fiberMap p.1 (eIso.hom.fiberMap p.1 p.2.1) = p.2.1 :=
        (ContinuousLinearMap.comp_apply (eIso.inv.fiberMap p.1) (eIso.hom.fiberMap p.1)
          (p.2.1 : Fin 1 → ℝ)).symm.trans
          ((DFunLike.congr_fun h2 (p.2.1 : Fin 1 → ℝ)).trans
            (ContinuousLinearMap.id_apply (p.2.1 : Fin 1 → ℝ)))
      have h4 : (p.2.1 : Fin 1 → ℝ) = 0 := h3.symm.trans (h1.trans (map_zero _))
      have hpos := p.2.2
      change (0 : ℝ) < (p.2.1 : Fin 1 → ℝ) 0 at hpos
      rw [h4] at hpos
      exact lt_irrefl 0 hpos⟩
  have hcont_triv : Continuous mkTriv :=
    TauCeti.FiniteRankBundleCore.continuous_trivial_iff.2
      ⟨continuous_fst, (continuous_subtype_val (p := fun v : Fin 1 → ℝ ↦ 0 < v 0)).comp
        continuous_snd⟩
  have hcont_φ : Continuous φ :=
    ((L.continuous_pullbackLift mkMap).comp
      (eIso.hom.continuous_totalSpaceMap.comp hcont_triv)).subtype_mk _
  have hsurj : Function.Surjective φ := by
    let hp2 := TauCeti.RealProjectiveSpace.isQuotientCoveringMap_mk 1
    let pb := hp1.associatedFiniteRankBundlePullbackIso hp2 (ContinuousMap.id S1) mkMap
      (1 : PUnit.{1} →* ℤˣ) (fun _ ↦ rfl) (fun _ _ ↦ (one_smul (ℤˣ) _).symm)
      (Bundle.characterRep Bundle.intUnitsSignChar)
    have hfiber (y : S1) (v : Fin 1 → ℝ) :
        eIso.hom.fiberMap y v = (Bundle.characterRep Bundle.intUnitsSignChar
          (hp1.pullbackDeckTransfer hp2 (ContinuousMap.id S1) mkMap (fun _ ↦ rfl)
            (Function.surjInv hp1.surjective y)
            (Function.surjInv hp2.surjective (mkMap y)) y)).val v := by
      dsimp only [eIso]
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
        TauCeti.FiniteRankBundleCore.fiberMap_comp,
        TauCeti.FiniteRankBundleCore.fiberMap_comp]
      change pb.inv.fiberMap y (eChar.hom.fiberMap y
        ((hp1.associatedFiniteRankBundleOneIso 1).inv.fiberMap y v)) = _
      have h1 : (hp1.associatedFiniteRankBundleOneIso 1).inv.fiberMap y v = v := by
        rw [VectorBundleCore.CoordinateHom.fiberMap_def]; rfl
      have h2 : eChar.hom.fiberMap y v = v := by
        dsimp only [eChar]
        rw [hp1.fiberMap_associatedFiniteRankBundleIso_hom]
        rfl
      rw [h1, h2, VectorBundleCore.CoordinateHom.fiberMap_def]
      rfl
    have hmem1 (y : S1) : y ∈ (hp1.isLocalHomeomorph.localInverseAt
        (Function.surjInv hp1.surjective y)).source := by
      have hsrc := hp1.isLocalHomeomorph.apply_self_mem_localInverseAt_source
        (x := Function.surjInv hp1.surjective y)
      rwa [show id (Function.surjInv hp1.surjective y) = y from
        Function.surjInv_eq hp1.surjective y] at hsrc
    have hlocal1 (y : S1) :
        hp1.isLocalHomeomorph.localInverseAt (Function.surjInv hp1.surjective y) y = y :=
      hp1.isLocalHomeomorph.apply_localInverseAt_of_mem (hmem1 y)
    rintro ⟨⟨x, w⟩, hw⟩
    rw [TauCeti.mem_zeroSectionCompl] at hw
    let w' : Fin 1 → ℝ := w
    let y₀ : S1 := Function.surjInv hp2.surjective x
    have hy₀ : TauCeti.RealProjectiveSpace.mk 1 y₀ = x := Function.surjInv_eq hp2.surjective x
    have hy₀_mem : x ∈ (hp2.isLocalHomeomorph.localInverseAt y₀).source := by
      rw [← hy₀]
      exact hp2.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y₀)
    have hx_mem : mkMap y₀ ∈ (hp2.isLocalHomeomorph.localInverseAt
        (Function.surjInv hp2.surjective (mkMap y₀))).source := by
      have hsrc := hp2.isLocalHomeomorph.apply_self_mem_localInverseAt_source
        (x := Function.surjInv hp2.surjective (mkMap y₀))
      rwa [Function.surjInv_eq hp2.surjective (mkMap y₀)] at hsrc
    have hpull1 : eIso.hom.fiberMap y₀ w' = w' := by
      rw [hfiber]
      have hdeck : hp1.pullbackDeckTransfer hp2 (ContinuousMap.id S1) mkMap (fun _ ↦ rfl)
          (Function.surjInv hp1.surjective y₀)
          (Function.surjInv hp2.surjective (mkMap y₀)) y₀ = 1 := by
        refine (hp1.pullbackDeckTransfer_eq_iff hp2 (fun _ ↦ rfl)
          ⟨hmem1 y₀, hx_mem⟩).2 ?_
        rw [one_smul, ContinuousMap.id_apply, hlocal1 y₀]
        symm
        change (hp2.isLocalHomeomorph.localInverseAt
          (Function.surjInv hp2.surjective (TauCeti.RealProjectiveSpace.mk 1 y₀)))
          (TauCeti.RealProjectiveSpace.mk 1 y₀) = y₀
        rw [hy₀]
        change (hp2.isLocalHomeomorph.localInverseAt y₀) x = y₀
        rw [← hy₀, hp2.isLocalHomeomorph.localInverseAt_apply_self]
      rw [hdeck, map_one, Units.val_one]
      rfl
    have hpullNeg : eIso.hom.fiberMap (-y₀) (-w') = w' := by
      rw [hfiber]
      have hmkNeg : mkMap (-y₀) = x := by
        change TauCeti.RealProjectiveSpace.mk 1 (-y₀) = x
        rw [TauCeti.RealProjectiveSpace.mk_neg, hy₀]
      have hx_mem' : mkMap (-y₀) ∈ (hp2.isLocalHomeomorph.localInverseAt
          (Function.surjInv hp2.surjective (mkMap (-y₀)))).source := by
        rw [hmkNeg]; exact hy₀_mem
      have hdeck : hp1.pullbackDeckTransfer hp2 (ContinuousMap.id S1) mkMap (fun _ ↦ rfl)
          (Function.surjInv hp1.surjective (-y₀))
          (Function.surjInv hp2.surjective (mkMap (-y₀))) (-y₀) = (-1 : ℤˣ) := by
        refine (hp1.pullbackDeckTransfer_eq_iff hp2 (fun _ ↦ rfl)
          ⟨hmem1 (-y₀), hx_mem'⟩).2 ?_
        rw [ContinuousMap.id_apply, hlocal1 (-y₀), hmkNeg]
        change (-1 : ℤˣ) • (-y₀) = (hp2.isLocalHomeomorph.localInverseAt y₀) x
        rw [← hy₀, hp2.isLocalHomeomorph.localInverseAt_apply_self,
          TauCeti.Sphere.neg_one_smul, neg_neg]
      rw [hdeck, Bundle.val_characterRep]
      simp [Bundle.val_intUnitsSignChar]
    have hw0 : w' 0 ≠ 0 := fun h0 ↦ hw (funext fun i ↦ by fin_cases i; exact h0)
    rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · refine ⟨(-y₀, ⟨-w', neg_pos.2 hneg⟩), Subtype.ext ?_⟩
      dsimp only [φ, mkTriv]
      have hmk : eIso.hom.totalSpaceMap (Bundle.TotalSpace.mk' (Fin 1 → ℝ) (-y₀) (-w')) =
          ⟨-y₀, eIso.hom.fiberMap (-y₀) (-w')⟩ :=
        VectorBundleCore.CoordinateHom.totalSpaceMap_mk eIso.hom (-y₀)
          (-w' : (TauCeti.FiniteRankBundleCore.trivial ℝ S1 1).core.Fiber (-y₀))
      rw [hmk]
      exact L.pullbackLift_eq_mk mkMap _ (by
        change TauCeti.RealProjectiveSpace.mk 1 (-y₀) = x
        rw [TauCeti.RealProjectiveSpace.mk_neg, hy₀]) hpullNeg
    · refine ⟨(y₀, ⟨w', hpos⟩), Subtype.ext ?_⟩
      dsimp only [φ, mkTriv]
      have hmk : eIso.hom.totalSpaceMap (Bundle.TotalSpace.mk' (Fin 1 → ℝ) y₀ w') =
          ⟨y₀, eIso.hom.fiberMap y₀ w'⟩ :=
        VectorBundleCore.CoordinateHom.totalSpaceMap_mk eIso.hom y₀
          (w' : (TauCeti.FiniteRankBundleCore.trivial ℝ S1 1).core.Fiber y₀)
      rw [hmk]
      exact L.pullbackLift_eq_mk mkMap _ hy₀ hpull1
  have hS1_pc : PathConnectedSpace S1 := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by decide : 1 < 2)
  have hPos_pc : PathConnectedSpace { v : Fin 1 → ℝ // 0 < v 0 } := by
    have hIoi : PathConnectedSpace (Set.Ioi (0 : ℝ)) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Ioi (0 : ℝ)).isPathConnected ⟨1, zero_lt_one⟩)
    let ePos : Set.Ioi (0 : ℝ) ≃ₜ { v : Fin 1 → ℝ // 0 < v 0 } :=
      { toFun := fun r ↦ ⟨fun _ ↦ r.1, r.2⟩
        invFun := fun v ↦ ⟨v.1 0, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
        continuous_toFun :=
          (continuous_pi fun _ ↦ continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _ }
    refine pathConnectedSpace_iff_univ.2 ?_
    rw [← ePos.surjective.range_eq, ← Set.image_univ]
    exact isPathConnected_univ.image' ePos.continuous.continuousOn
  refine pathConnectedSpace_iff_univ.2 ?_
  rw [← hsurj.range_eq, ← Set.image_univ]
  exact isPathConnected_univ.image' hcont_φ.continuousOn

/-! ### 2. Thom-Steenrod Stiefel–Whitney Classes -/

/-- The $i$-th mod-$2$ Stiefel–Whitney class of a finite-rank real coordinate vector bundle `E`,
defined via Thom's formula $w_i(E) = \Phi_E^{-1}(\mathrm{Sq}^i(u_E))$. -/
@[expose] noncomputable def thomBundleSW
    (sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) (i : ℕ) :
    (TopCat.of B).modTwoCohomology i :=
  (finiteRankThomEquiv E i).symm
    ((Nat.add_comm E.rank i) ▸
      relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) i E.rank
        (finiteRankThomClass E))

/-- Applying `finiteRankThomEquiv E i` to `thomBundleSW sqInst E i` recovers
$\mathrm{Sq}^i(u_E)$. -/
theorem finiteRankThomEquiv_thomBundleSW
    (sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) (i : ℕ) :
    finiteRankThomEquiv E i (thomBundleSW sqInst E i) =
      (Nat.add_comm E.rank i) ▸
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) i E.rank
          (finiteRankThomClass E) :=
  (finiteRankThomEquiv E i).apply_symm_apply _

private lemma eqRec_thomMap {B : Type} [TopologicalSpace B] {F : Type} [TopologicalSpace F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {n p m₁ m₂ : ℕ} (h₁ : p + n = m₁) (h₂ : p + n = m₂) (hm : m₁ = m₂)
    (u : (TauCeti.thomPair F E).singularCohomology M₂ (ZMod 2) M₂ n)
    (a : (TopCat.of B).modTwoCohomology p) :
    TauCeti.thomMap F E M₂ n p m₂ h₂ u a = hm ▸ TauCeti.thomMap F E M₂ n p m₁ h₁ u a := by
  subst hm; rfl

private lemma eqRec_pairSingularCup_right {P : TopPair.{0}} {p q₁ q₂ n₁ n₂ : ℕ}
    (hq : q₁ = q₂) (hpq₁ : p + q₁ = n₁) (hpq₂ : p + q₂ = n₂) (hn : n₁ = n₂)
    (a : P.fst.modTwoCohomology p) (b : relModTwoCohomology P q₁) :
    P.singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p q₂ n₂ hpq₂ a (hq ▸ b) =
      hn ▸ P.singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p q₁ n₁ hpq₁ a b := by
  subst hq hn; rfl

private lemma eqRec_singularRelativeCupPullback {X Y₁ Y₂ : TopCat.{0}}
    (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂) {A₁ : Set Y₁} {A₂ : Set Y₂} (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂)
    {Z : Set X} (hZ : Z ⊆ f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) {p p' q q' n n' : ℕ} (hp : p = p')
    (hq : q = q') (hpq : p + q = n) (hpq' : p' + q' = n') (hn : n = n')
    (a : relModTwoCohomology (TopPair.ofSubset A₁) p)
    (b : relModTwoCohomology (TopPair.ofSubset A₂) q) :
    TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom f₁ f₂ hA₁ hA₂ hZ
        p' q' n' hpq' (hp ▸ a) (hq ▸ b) =
      hn ▸ TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom f₁ f₂
        hA₁ hA₂ hZ p q n hpq a b := by
  subst hp hq hn; rfl

private lemma eqRec_subset_eq_map_id {X : TopCat.{0}} {S T : Set X} (h : T = S)
    (hST : Set.MapsTo (𝟙 X) S T) (n : ℕ) (x : relModTwoCohomology (TopPair.ofSubset T) n) :
    h ▸ x = TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) hST) n x := by
  subst h; rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id]; rfl

private lemma modTwo_rightUnitor_eq_leftUnitor :
    (ρ_ M₂).hom = (λ_ R₀).hom :=
  (show (λ_ R₀).hom = (ρ_ M₂).hom from unitors_equal).symm

private lemma modTwo_leftUnitor_eq :
    (λ_ M₂).hom = (λ_ R₀).hom :=
  rfl

private lemma eqRec_zero_rel {P : TopPair.{0}} {n₁ n₂ : ℕ} (h : n₁ = n₂) :
    h ▸ (0 : relModTwoCohomology P n₁) = 0 := by
  subst h; rfl

private lemma eqRec_pair_nat {P : TopPair.{0}} {n₁ n₂ n₃ : ℕ}
    (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (h₃ : n₁ = n₃)
    (x : relModTwoCohomology P n₁) :
    h₂ ▸ (h₁ ▸ x) = h₃ ▸ x := by
  subst h₁ h₂; rfl

private lemma eqRec_three_to_one {P : TopPair.{0}} {n₁ n₂ n₃ n₄ : ℕ}
    (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (h₃ : n₃ = n₄) (h₄ : n₁ = n₄)
    (x : relModTwoCohomology P n₁) :
    h₃ ▸ (h₂ ▸ (h₁ ▸ x)) = h₄ ▸ x := by
  subst h₁ h₂ h₃; rfl

private lemma eqRec_four_to_one {P : TopPair.{0}} {n₁ n₂ n₃ n₄ n₅ : ℕ}
    (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (h₃ : n₃ = n₄) (h₄ : n₄ = n₅) (h₅ : n₁ = n₅)
    (x : relModTwoCohomology P n₁) :
    h₄ ▸ (h₃ ▸ (h₂ ▸ (h₁ ▸ x))) = h₅ ▸ x := by
  subst h₁ h₂ h₃ h₄; rfl

private lemma eqRec_pairMap {P Q : TopPair.{0}} (f : P ⟶ Q) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (x : relModTwoCohomology Q n₁) :
    TopPair.singularCohomologyMap f n₂ (h ▸ x) = h ▸ TopPair.singularCohomologyMap f n₁ x := by
  subst h; rfl

private lemma eqRec_sum_rel {P : TopPair.{0}} {ι : Type*} (s : Finset ι) {n₁ n₂ : ℕ}
    (h : n₁ = n₂) (f : ι → relModTwoCohomology P n₁) :
    h ▸ (∑ i ∈ s, f i) = ∑ i ∈ s, h ▸ f i := by
  subst h; rfl

private lemma eqRec_rel_injective {P : TopPair.{0}} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {x y : relModTwoCohomology P n₁} (hxy : h ▸ x = h ▸ y) : x = y := by
  cases h; exact hxy

private lemma eqRec_relSq
    (sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology)
    {X : Type} [TopologicalSpace X] (U : Set X) (k : ℕ) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) U) n₁) :
    relSq sqInst U k n₂ (h ▸ x) = (congrArg (· + k) h) ▸ relSq sqInst U k n₁ x := by
  subst h; rfl

private lemma eqRec_finiteRankThomEquiv {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) {p₁ p₂ : ℕ} (hp : p₁ = p₂)
    (a : (TopCat.of B).modTwoCohomology p₁) :
    finiteRankThomEquiv E p₂ (hp ▸ a) =
      (congrArg (· + E.rank) hp) ▸ finiteRankThomEquiv E p₁ a := by
  subst hp; rfl

private lemma ofSubset_hom_mapsTo {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B) :
    Set.MapsTo (TopPair.Hom.fst φ) A B := fun v hv ↦ by
  have hw : (TopPair.ofSubset A).map ⟨v, hv⟩ = v := rfl
  rw [← hw, ← TopPair.Hom.w_apply φ ⟨v, hv⟩]
  exact (TopPair.Hom.snd φ ⟨v, hv⟩).2

private lemma ofSubset_hom_eq_ofSubsetMap {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (φ : TopPair.ofSubset A ⟶ TopPair.ofSubset B) (g : C(X, Y))
    (hg : ∀ x, TopPair.Hom.fst φ x = g x) :
    ∃ hmaps : Set.MapsTo g A B, φ = TopPair.ofSubsetMap (TopCat.ofHom g) hmaps := by
  have hfst : TopPair.Hom.fst φ = TopCat.ofHom g := TopCat.ext hg
  refine ⟨fun v hv ↦ ?_, TopPair.hom_ext_of_fst _ (hfst.trans (TopPair.ofSubsetMap_fst _ _).symm)⟩
  rw [← hg v]
  exact ofSubset_hom_mapsTo φ hv

/-- **Rank bounds and normalization**: `thomBundleSW sqInst E` satisfies `w₀(E) = 1` and
`wᵢ(E) = 0` for all `i > E.rank`. -/
theorem thomBundleSW_isStiefelWhitneySeq
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    (B : Type) [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    _root_.AlgebraicTopology.IsStiefelWhitneySeq E.rank (thomBundleSW sqInst E) where
  w_zero := by
    apply (finiteRankThomEquiv E 0).injective
    rw [finiteRankThomEquiv_thomBundleSW, relSq_zero hSys]
    change (Nat.add_comm E.rank 0) ▸ finiteRankThomClass E =
      finiteRankThomEquiv E 0 ((TopCat.of B).singularCohomologyOne (ZMod 2))
    rw [finiteRankThomEquiv_zero_one]
  w_eq_zero_of_gt {i} hi := by
    apply (finiteRankThomEquiv E i).injective
    rw [finiteRankThomEquiv_thomBundleSW, relSq_of_gt hSys _ hi, map_zero]
    exact eqRec_zero_rel _

/-- **Isomorphism invariance**: isomorphic finite-rank bundles over the same base have identical
`thomBundleSW` classes. -/
theorem thomBundleSW_eq_of_iso
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {B : Type} [TopologicalSpace B] {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B}
    (hiso : Nonempty (E₁ ≅ E₂)) :
    thomBundleSW sqInst E₁ = thomBundleSW sqInst E₂ := by
  funext i
  by_cases hn : Nonempty B
  · obtain ⟨e⟩ := hiso
    have hr : E₁.rank = E₂.rank := finiteRankRank_eq_of_iso hn e
    let Φ := finiteRankIsoThomPairIso hn e
    apply (finiteRankThomEquiv E₁ i).injective
    rw [finiteRankThomEquiv_thomBundleSW, finiteRankThomEquiv_iso hn e i,
      finiteRankThomEquiv_thomBundleSW]
    have hrec :
        (congrArg (i + ·) hr).symm ▸
          ((Nat.add_comm E₂.rank i) ▸
            relSq sqInst (TauCeti.zeroSectionCompl (Fin E₂.rank → ℝ) E₂.core.Fiber) i E₂.rank
              (finiteRankThomClass E₂)) =
        (Nat.add_comm E₁.rank i) ▸
          ((congrArg (· + i) hr).symm ▸
            relSq sqInst (TauCeti.zeroSectionCompl (Fin E₂.rank → ℝ) E₂.core.Fiber) i E₂.rank
              (finiteRankThomClass E₂)) := by
      refine (eqRec_pair_nat (Nat.add_comm E₂.rank i) (congrArg (i + ·) hr).symm
        (by omega : E₂.rank + i = i + E₁.rank) _).trans ?_
      exact (eqRec_pair_nat (congrArg (· + i) hr).symm (Nat.add_comm E₁.rank i)
        (by omega : E₂.rank + i = i + E₁.rank) _).symm
    rw [hrec, eqRec_pairMap Φ.hom (Nat.add_comm E₁.rank i)]
    congr 1
    rw [← eqRec_relSq sqInst _ i hr.symm (finiteRankThomClass E₂)]
    obtain ⟨hmaps, hf⟩ := ofSubset_hom_eq_ofSubsetMap Φ.hom
      ⟨e.hom.totalSpaceMap, e.hom.continuous_totalSpaceMap⟩
      (finiteRankIsoThomPairIso_hom_fst_apply hn e)
    rw [hf, relSq_naturality hSys ⟨e.hom.totalSpaceMap, e.hom.continuous_totalSpaceMap⟩
      hmaps i E₁.rank, ← hf, finiteRankThomClass_iso hn e]
  · have : IsEmpty B := not_nonempty_iff.1 hn
    have hzero := TauCeti.isZero_singularCohomology_of_isEmpty M₂ (ZMod 2) M₂ (TopCat.of B) i
    exact (ModuleCat.subsingleton_of_isZero hzero).elim _ _

/-- **Contravariant pullback naturality**: `wᵢ(f^* E) = f^*(wᵢ(E))` for every continuous map
`f : C(X, Y)`. -/
theorem thomBundleSW_pullback
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (E : TauCeti.FiniteRankBundleCore ℝ Y) (i : ℕ) :
    thomBundleSW sqInst (E.pullback f) i =
      TopCat.modTwoCohomologyMap (TopCat.ofHom f) i (thomBundleSW sqInst E i) := by
  apply (finiteRankThomEquiv (E.pullback f) i).injective
  change finiteRankThomEquiv (E.pullback f) i (thomBundleSW sqInst (E.pullback f) i) =
    finiteRankThomEquiv (E.pullback f) i
      (TopCat.singularCohomologyMap (TopCat.ofHom f) i (thomBundleSW sqInst E i))
  rw [finiteRankThomEquiv_thomBundleSW, finiteRankThomEquiv_pullback E f i,
    finiteRankThomEquiv_thomBundleSW]
  rw [eqRec_pairMap (finiteRankPullbackThomPairMap E f) (Nat.add_comm E.rank i)]
  congr 1
  let pbMap := finiteRankPullbackThomPairMap E f
  obtain ⟨hmaps, hf⟩ := ofSubset_hom_eq_ofSubsetMap pbMap
    ⟨E.pullbackLift f, E.continuous_pullbackLift f⟩
    (finiteRankPullbackThomPairMap_fst_apply E f)
  rw [show finiteRankPullbackThomPairMap E f = pbMap from rfl, hf,
    relSq_naturality hSys ⟨E.pullbackLift f, E.continuous_pullbackLift f⟩ hmaps i E.rank,
    ← hf, finiteRankThomClass_pullback E f]
  rfl

private lemma whitneySum_rank_eq {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    (E₁.whitneySum E₂).rank = E₁.rank + E₂.rank :=
  rfl

/-- **Whitney product formula**: `w(E₁ ⊕ E₂) = w(E₁) ⌣ w(E₂)` via `swWhitneySum`. -/
theorem thomBundleSW_whitneySum
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {B : Type} [TopologicalSpace B] (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    thomBundleSW sqInst (TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂) =
      _root_.AlgebraicTopology.swWhitneySum (thomBundleSW sqInst E₁)
        (thomBundleSW sqInst E₂) := by
  funext m
  let E := TauCeti.FiniteRankBundleCore.whitneySum E₁ E₂
  let Φ := whitneySumThomPairIso E₁ E₂
  let p₁ := TauCeti.totalSpaceProdFst (Fin E₁.rank → ℝ) E₁.core.Fiber
    (Fin E₂.rank → ℝ) E₂.core.Fiber
  let p₂ := TauCeti.totalSpaceProdSnd (Fin E₁.rank → ℝ) E₁.core.Fiber
    (Fin E₂.rank → ℝ) E₂.core.Fiber
  let U₁ := TauCeti.zeroSectionCompl (Fin E₁.rank → ℝ) E₁.core.Fiber
  let U₂ := TauCeti.zeroSectionCompl (Fin E₂.rank → ℝ) E₂.core.Fiber
  let Z := TauCeti.zeroSectionCompl ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
    (E₁.core.Fiber ×ᵇ E₂.core.Fiber)
  have hU₁ : IsOpen U₁ := TauCeti.isOpen_zeroSectionCompl (Fin E₁.rank → ℝ) E₁.core.Fiber
  have hU₂ : IsOpen U₂ := TauCeti.isOpen_zeroSectionCompl (Fin E₂.rank → ℝ) E₂.core.Fiber
  have hZ : Z ⊆ p₁ ⁻¹' U₁ ∪ p₂ ⁻¹' U₂ :=
    TauCeti.zeroSectionCompl_prod_subset (Fin E₁.rank → ℝ) E₁.core.Fiber
      (Fin E₂.rank → ℝ) E₂.core.Fiber
  apply (finiteRankThomEquiv E m).injective
  let uProd := TauCeti.thomPairCup (ZMod 2) (Fin E₁.rank → ℝ) E₁.core.Fiber
    (Fin E₂.rank → ℝ) E₂.core.Fiber (λ_ R₀).inv (λ_ R₀).hom E₁.rank E₂.rank
    (E₁.rank + E₂.rank) rfl (finiteRankThomClass E₁) (finiteRankThomClass E₂)
  obtain ⟨hmaps, hf⟩ := ofSubset_hom_eq_ofSubsetMap Φ.hom
    ⟨E₁.whitneySumTotalSpaceHomeomorph E₂, (E₁.whitneySumTotalSpaceHomeomorph E₂).continuous⟩
    (whitneySumThomPairIso_hom_fst_apply E₁ E₂)
  have hrank : E.rank = E₁.rank + E₂.rank := whitneySum_rank_eq E₁ E₂
  have hL :
      (Nat.add_comm E.rank m) ▸
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) m E.rank
          (finiteRankThomClass E) =
      ∑ i : Fin (m + 1), TopPair.singularCohomologyMap Φ.hom (m + E.rank)
        ((by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) = m + E.rank) ▸
          TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p₁ p₂
            hU₁ hU₂ hZ (E₁.rank + i.1) (E₂.rank + (m - i.1))
            ((E₁.rank + i.1) + (E₂.rank + (m - i.1))) rfl
            (relSq sqInst U₁ i.1 E₁.rank (finiteRankThomClass E₁))
            (relSq sqInst U₂ (m - i.1) E₂.rank (finiteRankThomClass E₂))) := by
    have hcls :
        (finiteRankThomClass E :
          relModTwoCohomology (finiteRankThomPair E) (E₁.rank + E₂.rank)) =
        TopPair.singularCohomologyMap Φ.hom (E₁.rank + E₂.rank) uProd :=
      finiteRankThomClass_whitneySum E₁ E₂
    change (Nat.add_comm (E₁.rank + E₂.rank) m) ▸
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) m
          (E₁.rank + E₂.rank) (finiteRankThomClass E) =
      ∑ i : Fin (m + 1), TopPair.singularCohomologyMap Φ.hom (m + (E₁.rank + E₂.rank))
        ((by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) = m + (E₁.rank + E₂.rank)) ▸
          TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p₁ p₂
            hU₁ hU₂ hZ (E₁.rank + i.1) (E₂.rank + (m - i.1))
            ((E₁.rank + i.1) + (E₂.rank + (m - i.1))) rfl
            (relSq sqInst U₁ i.1 E₁.rank (finiteRankThomClass E₁))
            (relSq sqInst U₂ (m - i.1) E₂.rank (finiteRankThomClass E₂)))
    have hstep :
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) m
            (E₁.rank + E₂.rank) (finiteRankThomClass E) =
          TopPair.singularCohomologyMap Φ.hom ((E₁.rank + E₂.rank) + m)
            (∑ i : Fin (m + 1),
              (by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) = (E₁.rank + E₂.rank) + m) ▸
                TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p₁ p₂
                  hU₁ hU₂ hZ (E₁.rank + i.1) (E₂.rank + (m - i.1))
                  ((E₁.rank + i.1) + (E₂.rank + (m - i.1))) rfl
                  (relSq sqInst U₁ i.1 E₁.rank (finiteRankThomClass E₁))
                  (relSq sqInst U₂ (m - i.1) E₂.rank (finiteRankThomClass E₂))) := by
      dsimp only [E]
      have hnat := (relSq_naturality hSys
        ⟨E₁.whitneySumTotalSpaceHomeomorph E₂, (E₁.whitneySumTotalSpaceHomeomorph E₂).continuous⟩
        hmaps m (E₁.rank + E₂.rank) uProd).symm
      rw [hcls, hf]
      refine hnat.trans ?_
      rw [← hf]
      congr 1
      dsimp only [uProd]
      rw [TauCeti.thomPairCup_def]
      exact relSq_open_cupPullback_cartan hSys p₁ p₂ hU₁ hU₂ hZ E₁.rank E₂.rank m
        (finiteRankThomClass E₁) (finiteRankThomClass E₂)
    rw [hstep, ← eqRec_pairMap Φ.hom (Nat.add_comm (E₁.rank + E₂.rank) m),
      eqRec_sum_rel Finset.univ (Nat.add_comm (E₁.rank + E₂.rank) m), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eqRec_pair_nat _ (Nat.add_comm (E₁.rank + E₂.rank) m) _]
  refine (finiteRankThomEquiv_thomBundleSW sqInst E m).trans (hL.trans ?_)
  symm
  rw [swWhitneySum_apply, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ Eq.symm ?_
  have him : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
  rw [swWhitneyTerm_of_le _ _ m i.1 him, eqRec_finiteRankThomEquiv E
    (by omega : i.1 + (m - i.1) = m)]
  have hproj₁ : p₁ ≫ TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber =
      TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber) := by
    refine TopCat.ext fun v ↦ ?_
    change (TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber) (p₁ v) =
      (TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber)) v
    rw [TauCeti.thomPairProj_apply, TauCeti.thomPairProj_apply, TauCeti.totalSpaceProdFst_apply]
  have hproj₂ : p₂ ≫ TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber =
      TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber) := by
    refine TopCat.ext fun v ↦ ?_
    change (TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber) (p₂ v) =
      (TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber)) v
    rw [TauCeti.thomPairProj_apply, TauCeti.thomPairProj_apply, TauCeti.totalSpaceProdSnd_apply]
  have hprojΦ : TopPair.Hom.fst Φ.hom ≫
      TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber) =
      TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber := by
    refine TopCat.ext fun v ↦ ?_
    let v₀ : (E₁.whitneySum E₂).core.TotalSpace := v
    change (TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
      (E₁.core.Fiber ×ᵇ E₂.core.Fiber)) ((TopPair.Hom.fst Φ.hom) v₀) =
      (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) v₀
    rw [whitneySumThomPairIso_hom_fst_apply E₁ E₂ v₀, TauCeti.thomPairProj_apply,
      E₁.whitneySumTotalSpaceHomeomorph_apply]
    exact (TauCeti.thomPairProj_apply (Fin E.rank → ℝ) E.core.Fiber v₀).symm
  let w₁ := thomBundleSW sqInst E₁ i.1
  let w₂ := thomBundleSW sqInst E₂ (m - i.1)
  have hcup_pb :
      finiteRankThomEquiv E (i.1 + (m - i.1)) (GradedMonoid.GMul.mul w₁ w₂) =
        TopPair.singularCohomologyMap Φ.hom ((i.1 + (m - i.1)) + E.rank)
          ((by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) =
              (i.1 + (m - i.1)) + E.rank) ▸
            TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p₁ p₂
              hU₁ hU₂ hZ (i.1 + E₁.rank) ((m - i.1) + E₂.rank)
              ((i.1 + E₁.rank) + ((m - i.1) + E₂.rank)) rfl
              (finiteRankThomEquiv E₁ i.1 w₁) (finiteRankThomEquiv E₂ (m - i.1) w₂)) := by
    rw [finiteRankThomEquiv_apply, TauCeti.thomMap_apply, modTwo_rightUnitor_eq_leftUnitor]
    change (TopPair.singularCup (ZMod 2) (finiteRankThomPair E) (λ_ R₀).inv (λ_ R₀).hom
          (i.1 + (m - i.1)) (E₁.rank + E₂.rank) ((i.1 + (m - i.1)) + (E₁.rank + E₂.rank)) rfl
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber)
            (i.1 + (m - i.1)) (GradedMonoid.GMul.mul w₁ w₂))
          (finiteRankThomClass (E₁.whitneySum E₂))) =
      TopPair.singularCohomologyMap Φ.hom ((i.1 + (m - i.1)) + (E₁.rank + E₂.rank))
        ((by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) =
            (i.1 + (m - i.1)) + (E₁.rank + E₂.rank)) ▸
          TopCat.singularRelativeCupPullback (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p₁ p₂
            hU₁ hU₂ hZ (i.1 + E₁.rank) ((m - i.1) + E₂.rank)
            ((i.1 + E₁.rank) + ((m - i.1) + E₂.rank)) rfl
            (finiteRankThomEquiv E₁ i.1 w₁) (finiteRankThomEquiv E₂ (m - i.1) w₂))
    rw [finiteRankThomClass_whitneySum E₁ E₂, TauCeti.thomPairCup_def, ← hprojΦ,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    dsimp only [E, Φ]
    rw [TopPair.singularCup_naturality (ZMod 2) (whitneySumThomPairIso E₁ E₂).hom
        (λ_ R₀).inv (λ_ R₀).hom]
    congr 1
    have hpb := (modTwo_singularRelativeCupPullback_cup p₁ p₂
      (TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
        (E₁.core.Fiber ×ᵇ E₂.core.Fiber))
      (TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber)
      (TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber)
      hproj₁ hproj₂ hU₁ hU₂ hZ (by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) =
        (i.1 + (m - i.1)) + (E₁.rank + E₂.rank)) rfl
      w₁ (finiteRankThomClass E₁) w₂ (finiteRankThomClass E₂)).symm
    have hw1 : (TopPair.ofSubset U₁).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        i.1 E₁.rank (i.1 + E₁.rank) rfl (TopCat.singularCohomologyMap
          (TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber) i.1 w₁)
        (finiteRankThomClass E₁) = finiteRankThomEquiv E₁ i.1 w₁ := by
      rw [finiteRankThomEquiv_apply, TauCeti.thomMap_apply, modTwo_rightUnitor_eq_leftUnitor]
      dsimp only [U₁]; rfl
    have hw2 : (TopPair.ofSubset U₂).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        (m - i.1) E₂.rank ((m - i.1) + E₂.rank) rfl (TopCat.singularCohomologyMap
          (TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber) (m - i.1) w₂)
        (finiteRankThomClass E₂) = finiteRankThomEquiv E₂ (m - i.1) w₂ := by
      rw [finiteRankThomEquiv_apply, TauCeti.thomMap_apply, modTwo_rightUnitor_eq_leftUnitor]
      dsimp only [U₂]; rfl
    have hpb' := hpb.trans (congrArg₂ (fun x y ↦ (TopCat.singularRelativeCupPullback (ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
      p₁ p₂ hU₁ hU₂ hZ (i.1 + E₁.rank) (m - i.1 + E₂.rank)
      ((i.1 + (m - i.1)) + (E₁.rank + E₂.rank))
      (by omega : (i.1 + E₁.rank) + (m - i.1 + E₂.rank) =
        (i.1 + (m - i.1)) + (E₁.rank + E₂.rank))) x y) hw1 hw2)
    dsimp only [Z, p₁, p₂] at hpb'
    change ((TauCeti.thomPair ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
          (E₁.core.Fiber ×ᵇ E₂.core.Fiber)).singularCup (ZMod 2)
        (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
        (i.1 + (m - i.1)) (E₁.rank + E₂.rank) ((i.1 + (m - i.1)) + (E₁.rank + E₂.rank)) rfl
        (TopCat.singularCohomologyMap (TauCeti.thomPairProj ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
          (E₁.core.Fiber ×ᵇ E₂.core.Fiber)) (i.1 + (m - i.1))
          ((TopCat.of B).singularCup (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
            (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom i.1 (m - i.1) (i.1 + (m - i.1)) rfl w₁ w₂))
        (TopCat.singularRelativeCupPullback (ZMod 2) (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
          (TauCeti.totalSpaceProdFst (Fin E₁.rank → ℝ) E₁.core.Fiber
            (Fin E₂.rank → ℝ) E₂.core.Fiber)
          (TauCeti.totalSpaceProdSnd (Fin E₁.rank → ℝ) E₁.core.Fiber
            (Fin E₂.rank → ℝ) E₂.core.Fiber)
          hU₁ hU₂ hZ E₁.rank E₂.rank (E₁.rank + E₂.rank) rfl
          (finiteRankThomClass E₁) (finiteRankThomClass E₂))) = _
    refine hpb'.trans ?_
    exact eqRec_singularRelativeCupPullback
      (TauCeti.totalSpaceProdFst (Fin E₁.rank → ℝ) E₁.core.Fiber (Fin E₂.rank → ℝ) E₂.core.Fiber)
      (TauCeti.totalSpaceProdSnd (Fin E₁.rank → ℝ) E₁.core.Fiber (Fin E₂.rank → ℝ) E₂.core.Fiber)
      hU₁ hU₂ hZ rfl rfl rfl
      (by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) =
        (i.1 + (m - i.1)) + (E₁.rank + E₂.rank))
      (by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) =
        (i.1 + (m - i.1)) + (E₁.rank + E₂.rank)) _ _
  rw [hcup_pb, ← eqRec_pairMap Φ.hom]
  congr 1
  rw [finiteRankThomEquiv_thomBundleSW, finiteRankThomEquiv_thomBundleSW,
    eqRec_singularRelativeCupPullback p₁ p₂ hU₁ hU₂ hZ (Nat.add_comm E₁.rank i.1)
      (Nat.add_comm E₂.rank (m - i.1)) rfl rfl
      (by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) =
        (i.1 + E₁.rank) + ((m - i.1) + E₂.rank))]
  dsimp only [U₁, U₂]
  exact (eqRec_three_to_one
    (by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) =
      (i.1 + E₁.rank) + ((m - i.1) + E₂.rank))
    (by omega : (i.1 + E₁.rank) + ((m - i.1) + E₂.rank) = (i.1 + (m - i.1)) + E.rank)
    (congrArg (· + E.rank) (by omega : i.1 + (m - i.1) = m))
    (by omega : (E₁.rank + i.1) + (E₂.rank + (m - i.1)) = m + E.rank) _).symm

private lemma thomMap_rank_one_cast {B : Type} [TopologicalSpace B]
    {F : Type} [TopologicalSpace F] (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {r : ℕ} (hr : r = 1)
    (u : (TauCeti.thomPair F E).singularCohomology M₂ (ZMod 2) M₂ r)
    (a : (TopCat.of B).modTwoCohomology 1) :
    TauCeti.thomMap F E M₂ r 1 (1 + r) rfl u a =
      (by omega : 1 + 1 = 1 + r) ▸
        (TauCeti.thomPair F E).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom 1 1 (1 + 1) rfl
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj F E) 1 a) (hr ▸ u) := by
  subst hr
  rw [TauCeti.thomMap_apply, modTwo_rightUnitor_eq_leftUnitor]
  rfl

private lemma relSq_open_one_eq_cup_pi
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (u : relModTwoCohomology (TopPair.ofSubset (X := TopCat.of X) U) 1) :
    relSq sqInst U 1 1 u =
      (TopPair.ofSubset (X := TopCat.of X) U).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom 1 1
        (1 + 1) rfl ((TopPair.ofSubset (X := TopCat.of X) U).singularCohomologyπ M₂ (ZMod 2) M₂ 1
          u) u := by
  let u₀ : (TopPair.ofSubset (X := TopCat.of X) U).singularCohomology R₀ (ZMod 2) R₀ 1 := u
  have h1 := relSq_open_self hSys hU 1 u
  have h2 := eqRec_subset_eq_map_id (Set.union_self U) Set.subset_union_right (1 + 1)
    (TopCat.singularRelativeCup (X := TopCat.of X) (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom U U
      (hU.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val) 1 1 (1 + 1) rfl
      u₀ u₀)
  have h3 := singularCup_singularCohomologyπ_eq_singularRelativeCup_right
    (C := ModuleCat.{0} (ZMod 2)) (k := ZMod 2) (R := R₀) (S := R₀) (T := R₀) (M := R₀) (N := R₀)
    (L := R₀) (hU.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
    (λ_ R₀).inv (λ_ R₀).hom rfl u₀ u₀
  exact h1.trans (h2.trans h3)

private lemma thomBundleSW_rank_one_eq_eulerClass
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) (hr : E.rank = 1) :
    thomBundleSW sqInst E 1 =
      TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin E.rank → ℝ) E.core.Fiber 1
        (hr ▸ finiteRankThomClass E) := by
  have hU : IsOpen (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) :=
    TauCeti.isOpen_zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber
  let u : (TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCohomology M₂ (ZMod 2) M₂ 1 :=
    hr ▸ finiteRankThomClass E
  have heul :
      TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) 1
          (TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin E.rank → ℝ) E.core.Fiber 1 u) =
        (TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCohomologyπ M₂ (ZMod 2) M₂ 1
          u := by
    have hcomp := ConcreteCategory.congr_hom
      (TauCeti.singularCohomologyMap_zeroSectionHom_comp_thomPairProj (Fin E.rank → ℝ) E.core.Fiber
        M₂ (ZMod 2) M₂ 1)
      ((TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCohomologyπ M₂ (ZMod 2) M₂ 1 u)
    rw [TauCeti.eulerClass_def]
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using hcomp
  have hrel :
      (TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCup (ZMod 2)
          (λ_ R₀).inv (λ_ R₀).hom 1 1 (1 + 1) rfl
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) 1
            (TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin E.rank → ℝ) E.core.Fiber 1 u))
          (hr ▸ finiteRankThomClass E) =
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 1 u := by
    change (TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCup (ZMod 2)
        (λ_ R₀).inv (λ_ R₀).hom 1 1 (1 + 1) rfl
        (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) 1
          (TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin E.rank → ℝ) E.core.Fiber 1 u)) u =
      relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 1 u
    exact (congrArg (fun a ↦ (TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber).singularCup
      (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom 1 1 (1 + 1) rfl a u) heul).trans
      (relSq_open_one_eq_cup_pi hSys hU u).symm
  apply (finiteRankThomEquiv E 1).injective
  refine (finiteRankThomEquiv_thomBundleSW sqInst E 1).trans ?_
  have htm : finiteRankThomEquiv E 1
        (TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin E.rank → ℝ) E.core.Fiber 1
          (hr ▸ finiteRankThomClass E)) =
      (by omega : 1 + 1 = 1 + E.rank) ▸
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 1 u := by
    rw [finiteRankThomEquiv_apply,
      thomMap_rank_one_cast (F := Fin E.rank → ℝ) E.core.Fiber hr (finiteRankThomClass E)]
    exact congrArg ((by omega : 1 + 1 = 1 + E.rank) ▸ ·) hrel
  refine (Eq.trans ?_ htm.symm)
  have hr1 : relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 1 u =
      (congrArg (· + 1) hr) ▸
        relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 E.rank
          (finiteRankThomClass E) :=
    eqRec_relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) 1 hr
      (finiteRankThomClass E)
  rw [hr1]
  exact (eqRec_pair_nat (congrArg (· + 1) hr) (by omega : 1 + 1 = 1 + E.rank)
    (Nat.add_comm E.rank 1) _).symm

/-- **Nontriviality on the tautological line bundle**: $w_1(\gamma_1^1) \ne 0$ in
$H^1(\mathbb{R}\mathrm{P}^1; \mathbb{Z}/2\mathbb{Z})$. -/
theorem thomBundleSW_tautologicalLineCore_one_ne_zero
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst) :
    thomBundleSW sqInst (TauCeti.RealProjectiveSpace.tautologicalLineCore 1) 1 ≠ 0 := by
  let L := TauCeti.RealProjectiveSpace.tautologicalLineCore 1
  have hr : L.rank = 1 := rfl
  rw [thomBundleSW_rank_one_eq_eulerClass hSys L hr]
  let u := finiteRankThomClass L
  change TauCeti.eulerClass M₂ (ZMod 2) M₂ (Fin 1 → ℝ) L.core.Fiber 1 u ≠ 0
  have hu : TauCeti.IsThomIsoClass (Fin 1 → ℝ) L.core.Fiber M₂ u :=
    isThomIsoClass_finiteRankThomClass L M₂
  have _instPC : PathConnectedSpace (TauCeti.thomPair (Fin 1 → ℝ) L.core.Fiber).snd :=
    pathConnectedSpace_zeroSectionCompl_tautologicalLineCore_one
  have hsurj : Function.Surjective (TauCeti.gysinSlitPullback (Fin 1 → ℝ) L.core.Fiber M₂ 0) := by
    intro x
    obtain ⟨v₀⟩ := _instPC.nonempty
    let c := TauCeti.singularCohomologyZeroEval (X := (TauCeti.thomPair (Fin 1 → ℝ)
      L.core.Fiber).snd) (k := ZMod 2) v₀ x •
      (TopCat.of (TauCeti.RealProjectiveSpace 1)).singularCohomologyZeroOne (k := ZMod 2)
    refine ⟨c, ?_⟩
    change TopCat.singularCohomologyMap ((TauCeti.thomPair (Fin 1 → ℝ) L.core.Fiber).map ≫
      TauCeti.thomPairProj (Fin 1 → ℝ) L.core.Fiber) 0 c = x
    rw [map_smul, TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
    exact (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne v₀ x).symm
  have hconn0 : TauCeti.gysinConnecting (Fin 1 → ℝ) L.core.Fiber M₂ 0 0 (zero_add 1) hu = 0 := by
    ext x
    obtain ⟨c, rfl⟩ := hsurj x
    have hcomp := ConcreteCategory.congr_hom
      (TauCeti.gysinSlitPullback_comp_gysinConnecting (Fin 1 → ℝ) L.core.Fiber M₂
        (zero_add 1) hu) c
    simpa only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using hcomp
  have hinj : Function.Injective
      (TauCeti.gysinCupEuler (Fin 1 → ℝ) L.core.Fiber M₂ 0 1 (zero_add 1) u) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (TauCeti.gysin_exact_connecting (Fin 1 → ℝ) L.core.Fiber M₂ (zero_add 1)
        (zero_add 1) hu) a ha
    change TauCeti.gysinConnecting (Fin 1 → ℝ) L.core.Fiber M₂ 0 0 (zero_add 1) hu x = a at hx
    rw [← hx, hconn0]
    rfl
  intro heul0
  have hcup1 : TauCeti.gysinCupEuler (Fin 1 → ℝ) L.core.Fiber M₂ 0 1 (zero_add 1) u
      ((TopCat.of (TauCeti.RealProjectiveSpace 1)).singularCohomologyZeroOne (k := ZMod 2)) =
      0 := by
    rw [TauCeti.gysinCupEuler_apply, TopCat.singularCup_rightUnitor_eq_leftUnitor,
      TopCat.singularCup_singularCohomologyZeroOne_left]
    exact heul0
  have hone0 := hinj (hcup1.trans (map_zero _).symm)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (TauCeti.RealProjectiveSpace 1))
  have heval := congrArg (TauCeti.singularCohomologyZeroEval (X := TopCat.of
    (TauCeti.RealProjectiveSpace 1)) (k := ZMod 2) x₀) hone0
  rw [TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne, map_zero] at heval
  exact one_ne_zero heval

private lemma finiteRankThomEquiv_gMul {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) {p q : ℕ}
    (a : (TopCat.of B).modTwoCohomology p) (b : (TopCat.of B).modTwoCohomology q) :
    finiteRankThomEquiv E (p + q) (GradedMonoid.GMul.mul a b) =
      (by omega : p + (E.rank + q) = p + q + E.rank) ▸
        (finiteRankThomPair E).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p (E.rank + q)
          (p + (E.rank + q)) rfl
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) p a)
          ((Nat.add_comm q E.rank) ▸ finiteRankThomEquiv E q b) := by
  have hcup := TauCeti.thomMap_singularCup (Fin E.rank → ℝ) E.core.Fiber (M := M₂)
    (n := E.rank) (p := q) (q := p) (r := p + q) (m := q + E.rank) (s := p + (q + E.rank))
    rfl rfl (Nat.add_assoc p q E.rank) rfl (finiteRankThomClass E) a b
  have hL : finiteRankThomEquiv E (p + q) (GradedMonoid.GMul.mul a b) =
      (Nat.add_assoc p q E.rank).symm ▸
        TauCeti.thomMap (Fin E.rank → ℝ) E.core.Fiber M₂ E.rank (p + q) (p + (q + E.rank))
          (Nat.add_assoc p q E.rank) (finiteRankThomClass E) (GradedMonoid.GMul.mul a b) := by
    rw [finiteRankThomEquiv_apply]
    exact eqRec_thomMap (F := Fin E.rank → ℝ) E.core.Fiber (Nat.add_assoc p q E.rank) rfl
      (Nat.add_assoc p q E.rank).symm _ _
  have hcup' :
      TauCeti.thomMap (Fin E.rank → ℝ) E.core.Fiber M₂ E.rank (p + q) (p + (q + E.rank))
          (Nat.add_assoc p q E.rank) (finiteRankThomClass E) (GradedMonoid.GMul.mul a b) =
        (finiteRankThomPair E).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p (q + E.rank)
          (p + (q + E.rank)) rfl
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) p a)
          (finiteRankThomEquiv E q b) := by
    change TauCeti.thomMap (Fin E.rank → ℝ) E.core.Fiber M₂ E.rank (p + q) (p + (q + E.rank))
        (Nat.add_assoc p q E.rank) (finiteRankThomClass E)
        ((TopCat.of B).singularCup (ZMod 2) (λ_ R₀).inv (λ_ R₀).hom p q (p + q) rfl a b) = _
    rw [← modTwo_leftUnitor_eq, hcup, ← finiteRankThomEquiv_apply]
  rw [hL, hcup', eqRec_pairSingularCup_right (Nat.add_comm q E.rank) rfl rfl
    (by omega : p + (q + E.rank) = p + (E.rank + q))]
  exact (eqRec_pair_nat (by omega : p + (q + E.rank) = p + (E.rank + q))
    (by omega : p + (E.rank + q) = p + q + E.rank) (Nat.add_assoc p q E.rank).symm _).symm

private lemma relSq_finiteRankThomEquiv
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) (p q : ℕ)
    (a : (TopCat.of B).modTwoCohomology p) :
    relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) q (p + E.rank)
        (finiteRankThomEquiv E p a) =
      (by omega : p + q + E.rank = p + E.rank + q) ▸
        finiteRankThomEquiv E (p + q) (∑ i : Fin (q + 1),
          (by omega : (p + i.1) + (q - i.1) = p + q) ▸
            GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq i.1 p a)
              (thomBundleSW sqInst E (q - i.1))) := by
  let U := TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber
  change relSq sqInst U q (p + E.rank) (finiteRankThomEquiv E p a) = _
  have hfe : finiteRankThomEquiv E p a = (TopPair.ofSubset (X := TopCat.of (Bundle.TotalSpace
      (Fin E.rank → ℝ) E.core.Fiber)) U).singularCup (ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom p E.rank
      (p + E.rank) rfl
      (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) p a)
      (finiteRankThomClass E) := by
    rw [finiteRankThomEquiv_apply, TauCeti.thomMap_apply, modTwo_rightUnitor_eq_leftUnitor]; rfl
  have hmc := relSq_module_cartan hSys U p E.rank q
    (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) p a)
    (finiteRankThomClass E)
  refine (congrArg (relSq sqInst U q (p + E.rank)) hfe).trans (hmc.trans ?_)
  rw [map_sum, eqRec_sum_rel Finset.univ (by omega : p + q + E.rank = p + E.rank + q)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eqRec_finiteRankThomEquiv E (by omega : (p + i.1) + (q - i.1) = p + q),
    finiteRankThomEquiv_gMul E ((sqInst (TopCat.of B)).sq i.1 p a)
      (thomBundleSW sqInst E (q - i.1))]
  have hnat' :
      ((sqInst (TopCat.of (Bundle.TotalSpace (Fin E.rank → ℝ) E.core.Fiber))).sq i.1 p
          (TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) p
            a) :
        (TopCat.of (Bundle.TotalSpace (Fin E.rank → ℝ) E.core.Fiber)).modTwoCohomology
          (p + i.1)) =
        TopCat.singularCohomologyMap (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber)
          (p + i.1) ((sqInst (TopCat.of B)).sq i.1 p a) :=
    (hSys.cohomology_naturality
      (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber) i.1 p a).symm
  have hsw : (Nat.add_comm (q - i.1) E.rank) ▸
      finiteRankThomEquiv E (q - i.1) (thomBundleSW sqInst E (q - i.1)) =
      relSq sqInst U (q - i.1) E.rank (finiteRankThomClass E) := by
    rw [finiteRankThomEquiv_thomBundleSW]
    exact eqRec_pair_nat (Nat.add_comm E.rank (q - i.1)) (Nat.add_comm (q - i.1) E.rank) rfl _
  rw [hsw, hnat']
  exact (eqRec_three_to_one _ _ _
    (by omega : (p + i.1) + (E.rank + (q - i.1)) = p + E.rank + q) _).symm

private lemma thomBundleSW_adem_rhs_term
    {sqInst : ∀ X : TopCat.{0}, SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0}, DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B)
    {j k t : ℕ} (htk : 2 * t ≤ k) :
    ((by omega : E.rank + t + (k + j - t) = E.rank + j + k) ▸
      relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) (k + j - t)
        (E.rank + t) (relSq sqInst (TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber) t
          E.rank (finiteRankThomClass E))) =
    (by omega : j + k + E.rank = E.rank + j + k) ▸
      finiteRankThomEquiv E (j + k) (∑ s : Fin (t + 1),
        (by omega : (t + s.1) + (k + j - t - s.1) = j + k) ▸
          GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s.1 t (thomBundleSW sqInst E t))
            (thomBundleSW sqInst E (k + j - t - s.1))) := by
  let w := thomBundleSW sqInst E
  let U := TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber
  change ((by omega : E.rank + t + (k + j - t) = E.rank + j + k) ▸
      relSq sqInst U (k + j - t) (E.rank + t) (relSq sqInst U t E.rank (finiteRankThomClass E))) =
    _
  have ht_eq : relSq sqInst U t E.rank (finiteRankThomClass E) =
      (Nat.add_comm t E.rank) ▸ finiteRankThomEquiv E t (w t) := by
    rw [finiteRankThomEquiv_thomBundleSW]
    exact (eqRec_pair_nat (Nat.add_comm E.rank t) (Nat.add_comm t E.rank) rfl _).symm
  rw [ht_eq, eqRec_relSq sqInst U (k + j - t) (Nat.add_comm t E.rank),
    relSq_finiteRankThomEquiv hSys E t (k + j - t) (w t)]
  have htrunc :
      (∑ s : Fin (k + j - t + 1),
        (by omega : (t + s.1) + (k + j - t - s.1) = t + (k + j - t)) ▸
          GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s.1 t (w t)) (w (k + j - t - s.1))) =
      (by omega : j + k = t + (k + j - t)) ▸
        ∑ s : Fin (t + 1),
          (by omega : (t + s.1) + (k + j - t - s.1) = j + k) ▸
            GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s.1 t (w t))
              (w (k + j - t - s.1)) := by
    have hsplit : k + j - t + 1 = (t + 1) + ((k + j - t) - t) := by omega
    apply DirectSum.of_injective (β := (TopCat.of B).modTwoCohomology) (t + (k + j - t))
    have hof_cast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (x : (TopCat.of B).modTwoCohomology n₁),
        DirectSum.of (TopCat.of B).modTwoCohomology n₂ (hn ▸ x) =
          DirectSum.of (TopCat.of B).modTwoCohomology n₁ x := by
      rintro n₁ _ rfl x; rfl
    rw [hof_cast (j + k) (t + (k + j - t)), map_sum, map_sum]
    simp_rw [hof_cast _ (t + (k + j - t)), hof_cast _ (j + k)]
    let F : ℕ → DirectSum ℕ (TopCat.of B).modTwoCohomology := fun s ↦
      DirectSum.of (TopCat.of B).modTwoCohomology (t + s + (k + j - t - s))
        (GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s t (w t)) (w (k + j - t - s)))
    rw [Fin.sum_univ_eq_sum_range F (k + j - t + 1), Fin.sum_univ_eq_sum_range F (t + 1),
      hsplit, Finset.sum_range_add, add_comm, Finset.sum_eq_zero fun s _ ↦ by
        have hgt : t < t + 1 + s := by omega
        dsimp only [F]
        rw [(hSys.isSteenrodAlgebra (TopCat.of B)).sq_of_gt (w t) hgt,
          DirectSum.GNonUnitalNonAssocSemiring.zero_mul, map_zero],
      zero_add]
  rw [htrunc, eqRec_finiteRankThomEquiv E (by omega : j + k = t + (k + j - t))]
  exact eqRec_four_to_one _ _ _ _ (by omega : j + k + E.rank = E.rank + j + k) _

/-- **Adem–Wu recurrence**: `thomBundleSW sqInst E` satisfies `SatisfiesAdemWuRecurrence` in the
mod-$2$ cohomology Steenrod algebra of `B`. -/
theorem thomBundleSW_satisfiesAdemWuRecurrence
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    (B : Type) [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    @SatisfiesAdemWuRecurrence (TopCat.of B).modTwoCohomology _ _ _ (sqInst (TopCat.of B))
      (thomBundleSW sqInst E) := by
  let _instSq : SteenrodSquares (TopCat.of B).modTwoCohomology := sqInst (TopCat.of B)
  rw [satisfiesAdemWuRecurrence_iff]
  refine ⟨(thomBundleSW_isStiefelWhitneySeq hSys B E).w_zero, fun j k hj hk hkj ↦ ?_⟩
  let w := thomBundleSW sqInst E
  let U := TauCeti.zeroSectionCompl (Fin E.rank → ℝ) E.core.Fiber
  have hadem := relSq_adem hSys U (by omega : k < 2 * j) E.rank (finiteRankThomClass E)
  have hj_eq : relSq sqInst U j E.rank (finiteRankThomClass E) =
      (Nat.add_comm j E.rank) ▸ finiteRankThomEquiv E j (w j) := by
    rw [finiteRankThomEquiv_thomBundleSW]
    exact (eqRec_pair_nat (Nat.add_comm E.rank j) (Nat.add_comm j E.rank) rfl _).symm
  have hL : relSq sqInst U k (E.rank + j) (relSq sqInst U j E.rank (finiteRankThomClass E)) =
      (by omega : j + k + E.rank = E.rank + j + k) ▸
        finiteRankThomEquiv E (j + k) (∑ i : Fin (k + 1),
          (by omega : (j + i.1) + (k - i.1) = j + k) ▸
            GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq i.1 j (w j)) (w (k - i.1))) := by
    rw [hj_eq, eqRec_relSq sqInst U k (Nat.add_comm j E.rank),
      relSq_finiteRankThomEquiv hSys E j k (w j)]
    exact eqRec_pair_nat _ _ _ _
  have hdeg1 (t : ℕ) (ht : 2 * t ≤ k) : E.rank + t + (k + j - t) = E.rank + j + k := by omega
  have hdeg2 (t s : ℕ) (ht : 2 * t ≤ k) (hs : s ≤ t) : (t + s) + (k + j - t - s) = j + k := by
    omega
  have hR_term (t : Fin (k / 2 + 1)) :
      ((hdeg1 t.1 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.2))
          (Nat.mul_div_le k 2))) ▸
        relSq sqInst U (k + j - t.1) (E.rank + t.1)
          (relSq sqInst U t.1 E.rank (finiteRankThomClass E))) =
      (by omega : j + k + E.rank = E.rank + j + k) ▸
        finiteRankThomEquiv E (j + k) (∑ s : Fin (t.1 + 1),
          (hdeg2 t.1 s.1 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.2))
              (Nat.mul_div_le k 2)) (Nat.lt_succ_iff.mp s.2)) ▸
            GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s.1 t.1 (w t.1))
              (w (k + j - t.1 - s.1))) :=
    thomBundleSW_adem_rhs_term hSys E
      (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.2)) (Nat.mul_div_le k 2))
  have hR : (∑ t : Fin (k / 2 + 1), ademCoeff k j t.1 •
      ((hdeg1 t.1 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.2))
          (Nat.mul_div_le k 2))) ▸
        relSq sqInst U (k + j - t.1) (E.rank + t.1)
          (relSq sqInst U t.1 E.rank (finiteRankThomClass E)))) =
      (by omega : j + k + E.rank = E.rank + j + k) ▸
        finiteRankThomEquiv E (j + k) (∑ t : Fin (k / 2 + 1), ademCoeff k j t.1 •
          ∑ s : Fin (t.1 + 1),
            (hdeg2 t.1 s.1 (Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp t.2))
                (Nat.mul_div_le k 2)) (Nat.lt_succ_iff.mp s.2)) ▸
              GradedMonoid.GMul.mul ((sqInst (TopCat.of B)).sq s.1 t.1 (w t.1))
                (w (k + j - t.1 - s.1))) := by
    simp_rw [hR_term]
    rw [map_sum]
    have hsmul_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (c : ZMod 2)
        (x : relModTwoCohomology (finiteRankThomPair E) n₁),
        c • (h ▸ x) = h ▸ (c • x) := by rintro _ _ rfl _ _; rfl
    simp_rw [map_smul, hsmul_cast]
    exact (eqRec_sum_rel Finset.univ (by omega : j + k + E.rank = E.rank + j + k) _).symm
  rw [hL, hR] at hadem
  apply (finiteRankThomEquiv E (j + k)).injective
  exact eqRec_rel_injective _ hadem

/-- **Wu's formula**: `thomBundleSW sqInst E` satisfies `IsWuStiefelWhitney` in the mod-$2$
cohomology Steenrod algebra of `B`. -/
theorem thomBundleSW_isWuStiefelWhitney
    {sqInst : ∀ X : TopCat.{0}, _root_.AlgebraicTopology.SteenrodSquares X.modTwoCohomology}
    {dualInst : ∀ X : TopCat.{0},
      _root_.AlgebraicTopology.DualSteenrodOps (ZMod 2) X.ModTwoHomology}
    (hSys : TopCat.IsNaturalModTwoSteenrodSystem sqInst dualInst)
    (B : Type) [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    @_root_.AlgebraicTopology.IsWuStiefelWhitney (TopCat.of B).modTwoCohomology _ _ _
      (sqInst (TopCat.of B)) (thomBundleSW sqInst E) := by
  let _instSq : SteenrodSquares (TopCat.of B).modTwoCohomology := sqInst (TopCat.of B)
  let _instAlg : IsSteenrodAlgebra (TopCat.of B).modTwoCohomology :=
    hSys.isSteenrodAlgebra (TopCat.of B)
  exact isWuStiefelWhitney_of_satisfiesAdemWuRecurrence
    (thomBundleSW_satisfiesAdemWuRecurrence hSys B E)

end PaperLib.AlgebraicTopology

end
