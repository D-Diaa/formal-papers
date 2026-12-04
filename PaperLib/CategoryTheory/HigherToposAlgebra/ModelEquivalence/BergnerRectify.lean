module

public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.BergnerLeftMod

/-!
# Rectification of Two-Object Locally Kan Simplicial Categories

This module establishes the homotopy invariance of precomposition on `SimplicialLeftMod.modHom`,
constructs the pullback comparison simplicial categories `morphismEndCat` and `actionEndCat`, and
proves both main rectification theorems for locally Kan two-object simplicial categories:

* `exists_fixedObjW_to_dup`
* `exists_fixedObjHom_from_cofibrantI`
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
open PaperLib.CategoryTheory.MorphismProperty
  (isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument)

universe u

namespace CategoryTheory.EnrichedCat.FixedObjCat

namespace SimplicialLeftMod

variable {M : FixedObjCat.{u} PUnit.{u + 1}}


/-- If `p : R ⟶ Q` is in `(leftModI M).rlp` between projectively cofibrant modules `R, Q`, then
`modHomPrecomp p E : modHom Q E ⟶ modHom R E` is a Kan–Quillen weak equivalence for any `E`. -/
lemma weakEquivalence_modHomPrecomp_of_rlpI {R Q E : SimplicialLeftMod M}
    (hR : IsProjectiveCofibrant R) (hQ : IsProjectiveCofibrant Q)
    {p : R ⟶ Q} (hp : (leftModI M).rlp p) :
    WeakEquivalence (modHomPrecomp p E) := by
  have : HasLiftingProperty (emptyModTo Q) p := hQ p hp
  let sqSec : CommSq (emptyModTo R) (emptyModTo Q) p (𝟙 Q) := ⟨emptyModTo_eq _⟩
  let s : Q ⟶ R := sqSec.lift
  have hsp : s ≫ p = 𝟙 Q := sqSec.fac_right
  have : HasLiftingProperty (tensorSSetMap (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (𝟙 R)) p :=
    hasLiftingProperty_tensorSSet_of_mono_rlpI ∂Δ[1].ι hR hp
  let topH : tensorSSet (∂Δ[1] : SSet.{u}) R ⟶ R :=
    { hom :=
        { app d := ↾fun ⟨⟨θ, _⟩, r⟩ ↦
            if ∀ i : Fin (d.unop.len + 1), (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 then
              (p ≫ s).hom.app d r
            else r
          naturality d₁ d₂ φ := type_ext fun ⟨⟨θ, hθ⟩, r⟩ ↦ by
            rcases d₁ with ⟨⟨m₁⟩⟩; rcases d₂ with ⟨⟨m₂⟩⟩
            have hmem : ∃ j : Fin 2, j ∉ Set.range (θ : Fin (m₁ + 1) → Fin 2) :=
              (SSet.mem_boundary_iff_notMem_range θ).1 hθ
            have hall : (∀ i : Fin (m₁ + 1), (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0) ∨
                (∀ i : Fin (m₁ + 1), (SSet.stdSimplex.objEquiv θ).toOrderHom i = 1) := by
              rcases hmem with ⟨j, hj⟩
              fin_cases j
              · right; intro i
                have hne : (SSet.stdSimplex.objEquiv θ).toOrderHom i ≠ 0 := fun h ↦ hj ⟨i, h⟩
                match h : (SSet.stdSimplex.objEquiv θ).toOrderHom i with
                | ⟨0, _⟩ => exact absurd h hne
                | ⟨1, _⟩ => rfl
              · left; intro i
                have hne : (SSet.stdSimplex.objEquiv θ).toOrderHom i ≠ 1 := fun h ↦ hj ⟨i, h⟩
                match h : (SSet.stdSimplex.objEquiv θ).toOrderHom i with
                | ⟨0, _⟩ => rfl
                | ⟨1, _⟩ => exact absurd h hne
            change (if ∀ i : Fin (m₂ + 1),
                (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ θ)).toOrderHom i = 0 then
                (p ≫ s).hom.app (op ⦋m₂⦌) (R.obj.map φ r)
              else R.obj.map φ r) =
              R.obj.map φ (if ∀ i : Fin (m₁ + 1),
                (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 then
                (p ≫ s).hom.app (op ⦋m₁⦌) r else r)
            rcases hall with h0 | h1
            · have h0' : ∀ i : Fin (m₂ + 1),
                  (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ θ)).toOrderHom i = 0 :=
                fun i ↦ h0 (φ.unop.toOrderHom i)
              split_ifs
              exact sset_nat_eq (p ≫ s).hom φ r
            · have hne0 : ¬ ∀ i : Fin (m₁ + 1), (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 :=
                fun h ↦ absurd (h 0 ▸ h1 0) (by decide)
              have hne0' : ¬ ∀ i : Fin (m₂ + 1),
                  (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map φ θ)).toOrderHom i = 0 :=
                fun h ↦ absurd (h 0 ▸ h1 (φ.unop.toOrderHom 0)) (by decide)
              split_ifs
              rfl }
      act_hom := sset_ext fun d ⟨m, ⟨θ, hθ⟩, r⟩ ↦ by
        change (if ∀ i : Fin (d.unop.len + 1), (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 then
            (p ≫ s).hom.app d (R.act.app d (m, r))
          else R.act.app d (m, r)) =
          R.act.app d (m, if ∀ i : Fin (d.unop.len + 1),
            (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 then
            (p ≫ s).hom.app d r else r)
        split_ifs
        · exact hom_act_apply (p ≫ s) d m r
        · rfl }
  let botH : tensorSSet Δ[1] R ⟶ Q :=
    { hom := snd Δ[1] R.obj ≫ p.hom
      act_hom := sset_ext fun d ⟨m, θ, r⟩ ↦ by
        change p.hom.app d (R.act.app d (m, r)) = Q.act.app d (m, p.hom.app d r)
        exact hom_act_apply p d m r }
  have hsqH : CommSq topH (tensorSSetMap ∂Δ[1].ι (𝟙 R)) p botH :=
    ⟨Hom.ext (sset_ext fun d ⟨⟨θ, hθ⟩, r⟩ ↦ by
      change p.hom.app d (if ∀ i : Fin (d.unop.len + 1),
          (SSet.stdSimplex.objEquiv θ).toOrderHom i = 0 then
          (p ≫ s).hom.app d r else r) = p.hom.app d r
      split_ifs
      · change (p ≫ s ≫ p).hom.app d r = p.hom.app d r
        rw [hsp, Category.comp_id]
      · rfl)⟩
  let H : tensorSSet Δ[1] R ⟶ R := hsqH.lift
  let c0 (d : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj d :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 0)
  let c1 (d : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj d :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)
  have hH0 : ∀ d (r : R.obj.obj d), H.hom.app d (c0 d, r) = (p ≫ s).hom.app d r := by
    intro d r; rcases d with ⟨⟨m⟩⟩
    have hmem : c0 (op ⦋m⦌) ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨1, ?_⟩
      rintro ⟨i, hi⟩
      have h0 : ((c0 (op ⦋m⦌) : Fin (m + 1) → Fin 2) i) = 0 := rfl
      rw [h0] at hi
      exact absurd hi (by decide)
    have hf := sset_app_eq (congrArg Hom.hom hsqH.fac_left) (op ⦋m⦌) (⟨c0 (op ⦋m⦌), hmem⟩, r)
    have hall0 : ∀ i : Fin (m + 1), (SSet.stdSimplex.objEquiv (c0 (op ⦋m⦌))).toOrderHom i = 0 :=
      fun _ ↦ rfl
    change H.hom.app (op ⦋m⦌) (c0 (op ⦋m⦌), r) = (if ∀ i : Fin (m + 1),
        (SSet.stdSimplex.objEquiv (c0 (op ⦋m⦌))).toOrderHom i = 0 then
        (p ≫ s).hom.app (op ⦋m⦌) r else r) at hf
    split_ifs at hf
    exact hf
  have hH1 : ∀ d (r : R.obj.obj d), H.hom.app d (c1 d, r) = r := by
    intro d r; rcases d with ⟨⟨m⟩⟩
    have hmem : c1 (op ⦋m⦌) ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨0, ?_⟩
      rintro ⟨i, hi⟩
      have h1 : ((c1 (op ⦋m⦌) : Fin (m + 1) → Fin 2) i) = 1 := rfl
      rw [h1] at hi
      exact absurd hi (by decide)
    have hf := sset_app_eq (congrArg Hom.hom hsqH.fac_left) (op ⦋m⦌) (⟨c1 (op ⦋m⦌), hmem⟩, r)
    have hne : ¬ ∀ i : Fin (m + 1), (SSet.stdSimplex.objEquiv (c1 (op ⦋m⦌))).toOrderHom i = 0 := by
      intro h
      have h0 := h 0
      change (1 : Fin 2) = 0 at h0
      exact absurd h0 (by decide)
    change H.hom.app (op ⦋m⦌) (c1 (op ⦋m⦌), r) = (if ∀ i : Fin (m + 1),
        (SSet.stdSimplex.objEquiv (c1 (op ⦋m⦌))).toOrderHom i = 0 then
        (p ≫ s).hom.app (op ⦋m⦌) r else r) at hf
    split_ifs at hf
    exact hf
  let f : modHom Q E ⟶ modHom R E := modHomPrecomp p E
  let g : modHom R E ⟶ modHom Q E := modHomPrecomp s E
  have hfg : f ≫ g = 𝟙 (modHom Q E) := sset_ext fun d α ↦ Hom.ext <| sset_ext fun n ⟨θ, q⟩ ↦ by
    change α.hom.app n (θ, (s ≫ p).hom.app n q) = α.hom.app n (θ, q)
    rw [hsp]; rfl
  let compStd {d n : SimplexCategoryᵒᵖ} (θ : (Δ[d.unop.len] : SSet.{u}).obj n)
      (σ : (Δ[1] : SSet.{u}).obj d) : (Δ[1] : SSet.{u}).obj n :=
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv θ ≫ SSet.stdSimplex.objEquiv σ)
  let hMap : modHom R E ⊗ Δ[1] ⟶ modHom R E :=
    { app d := ↾fun ⟨α, σ⟩ ↦
        { hom :=
            { app n := ↾fun ⟨θ, r⟩ ↦ α.hom.app n (θ, H.hom.app n (compStd θ σ, r))
              naturality n₁ n₂ φ := type_ext fun ⟨θ, r⟩ ↦ by
                let fH : Δ[1] ⊗ R.obj ⟶ R.obj := H.hom
                let fα : Δ[d.unop.len] ⊗ R.obj ⟶ E.obj := α.hom
                have h1 := sset_nat_eq fH φ (compStd θ σ, r)
                have htm1 := sset_tensor_map_apply (X := (Δ[1] : SSet.{u})) (Y := R.obj)
                  φ (compStd θ σ) r
                rw [htm1] at h1
                have h2 := sset_nat_eq fα φ (θ, fH.app n₁ (compStd θ σ, r))
                have htm2 := sset_tensor_map_apply (X := Δ[d.unop.len]) (Y := R.obj)
                  φ θ (fH.app n₁ (compStd θ σ, r))
                rw [htm2] at h2
                have hcomp : compStd ((Δ[d.unop.len] : SSet.{u}).map φ θ) σ =
                    (Δ[1] : SSet.{u}).map φ (compStd θ σ) := by
                  apply SSet.stdSimplex.objEquiv.injective
                  change (φ.unop ≫ SSet.stdSimplex.objEquiv θ) ≫ SSet.stdSimplex.objEquiv σ =
                    φ.unop ≫ (SSet.stdSimplex.objEquiv θ ≫ SSet.stdSimplex.objEquiv σ)
                  exact Category.assoc _ _ _
                change fα.app n₂ ((Δ[d.unop.len] : SSet.{u}).map φ θ,
                    fH.app n₂ (compStd ((Δ[d.unop.len] : SSet.{u}).map φ θ) σ, R.obj.map φ r)) =
                  E.obj.map φ (fα.app n₁ (θ, fH.app n₁ (compStd θ σ, r)))
                rw [hcomp]
                exact (congrArg (fun z ↦ fα.app n₂ (_, z)) h1).trans h2 }
          act_hom := sset_ext fun n ⟨m, θ, r⟩ ↦ by
            change α.hom.app n (θ, H.hom.app n (compStd θ σ, R.act.app n (m, r))) =
              E.act.app n (m, α.hom.app n (θ, H.hom.app n (compStd θ σ, r)))
            have h1 := hom_act_apply H n m (compStd θ σ, r)
            have h2 := hom_act_apply α n m (θ, H.hom.app n (compStd θ σ, r))
            exact (congrArg (fun z ↦ α.hom.app n (θ, z)) h1).trans h2 }
      naturality d₁ d₂ φ := type_ext fun ⟨α, σ⟩ ↦ Hom.ext <| sset_ext fun n ⟨θ, r⟩ ↦ by
        have hcomp : compStd θ ((Δ[1] : SSet.{u}).map φ σ) =
            compStd ((SSet.stdSimplex.map φ.unop).app n θ) σ := by
          apply SSet.stdSimplex.objEquiv.injective
          change SSet.stdSimplex.objEquiv θ ≫ (φ.unop ≫ SSet.stdSimplex.objEquiv σ) =
            (SSet.stdSimplex.objEquiv θ ≫ φ.unop) ≫ SSet.stdSimplex.objEquiv σ
          exact (Category.assoc _ _ _).symm
        change α.hom.app n ((SSet.stdSimplex.map φ.unop).app n θ,
            H.hom.app n (compStd θ ((Δ[1] : SSet.{u}).map φ σ), r)) =
          α.hom.app n ((SSet.stdSimplex.map φ.unop).app n θ,
            H.hom.app n (compStd ((SSet.stdSimplex.map φ.unop).app n θ) σ, r))
        rw [hcomp] }
  have hGF : SSet.Homotopy (g ≫ f) (𝟙 (modHom R E)) :=
    SSet.Homotopy.mk' hMap
      (sset_ext fun d α ↦ Hom.ext <| sset_ext fun n ⟨θ, r⟩ ↦ by
        have hconst : compStd θ (c0 d) = c0 n := by
          apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
        change α.hom.app n (θ, H.hom.app n (compStd θ (c0 d), r)) =
          α.hom.app n (θ, (p ≫ s).hom.app n r)
        rw [hconst, hH0 n r])
      (sset_ext fun d α ↦ Hom.ext <| sset_ext fun n ⟨θ, r⟩ ↦ by
        have hconst : compStd θ (c1 d) = c1 n := by
          apply SSet.stdSimplex.objEquiv.injective; ext i; rfl
        change α.hom.app n (θ, H.hom.app n (compStd θ (c1 d), r)) = α.hom.app n (θ, r)
        rw [hconst, hH1 n r])
  have hFG : SSet.Homotopy (f ≫ g) (𝟙 (modHom Q E)) :=
    SSet.RelativeMorphism.Homotopy.ofEq (congrArg _ hfg)
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv f g hFG hGF

/-- Shared helper for lifting `cotensorSSetMap g (𝟙 R)` against `i` when `g □ i` is anodyne and
`R.obj` is a Kan complex. -/
lemma hasLiftingProperty_of_anodyne_pushoutProduct_cotensor
    {K₁ K₂ A B : SSet.{u}} (g : K₁ ⟶ K₂) (i : A ⟶ B)
    (hanod : SSet.anodyneExtensions
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) g i).ι)
    {R : SimplicialLeftMod M} [SSet.KanComplex R.obj] :
    HasLiftingProperty i (cotensorSSetMap g (𝟙 R)).hom := by
  refine ⟨fun {u v} sqh ↦ ?_⟩
  let u' : A ⟶ (ihom K₂).obj R.obj := u
  let v' : B ⟶ (ihom K₁).obj R.obj := v
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) g i
  have hpo_inl : po.inl ≫ po.ι = K₂ ◁ i := po.inl_ι
  have hpo_inr : po.inr ≫ po.ι = g ▷ B := po.inr_ι
  have hpre : (K₁ ◁ (MonoidalClosed.pre g).app R.obj) ≫ (ihom.ev K₁).app R.obj =
      (g ▷ (ihom K₂).obj R.obj) ≫ (ihom.ev K₂).app R.obj := by
    simp [MonoidalClosed.pre]
  have hcond : (g ▷ A) ≫ MonoidalClosed.uncurry u' = (K₁ ◁ i) ≫ MonoidalClosed.uncurry v' := by
    have hw : u' ≫ (MonoidalClosed.pre g).app R.obj = i ≫ v' := by
      have h : u' ≫ (MonoidalClosed.pre g).app R.obj ≫ (ihom K₁).map (𝟙 R.obj) = i ≫ v' := sqh.w
      simpa only [Functor.map_id, Category.comp_id] using h
    have h2 := congrArg MonoidalClosed.uncurry hw
    rw [MonoidalClosed.uncurry_eq (u' ≫ _), whiskerLeft_comp, Category.assoc, hpre,
      ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq (i ≫ v'), whiskerLeft_comp,
      Category.assoc, ← MonoidalClosed.uncurry_eq] at h2
    exact h2
  let topM : po.pt ⟶ R.obj := po.isPushout.desc (MonoidalClosed.uncurry u')
    (MonoidalClosed.uncurry v') hcond
  have hterm_kan : SSet.modelCategoryQuillen.J.rlp (terminal.from R.obj) := by
    intro _ _ _ hj'
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj'
    rcases hj' with ⟨m, ⟨r⟩⟩
    refine ⟨fun {a _} _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling a
    exact ⟨⟨{ l := l, fac_left := hl.symm, fac_right := terminal.hom_ext _ _ }⟩⟩
  have : HasLiftingProperty po.ι (terminal.from R.obj) :=
    (SSet.anodyneExtensions_eq_llp_rlp ▸ hanod) (terminal.from R.obj) hterm_kan
  let sqT : CommSq topM po.ι (terminal.from R.obj) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let l0 : B ⟶ (ihom K₂).obj R.obj := MonoidalClosed.curry sqT.lift
  refine ⟨⟨{
    l := l0
    fac_left := by
      apply eq_of_uncurry_eq (K := K₂)
      change MonoidalClosed.uncurry (i ≫ l0) = MonoidalClosed.uncurry u'
      rw [MonoidalClosed.uncurry_eq, whiskerLeft_comp, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← hpo_inl, Category.assoc, sqT.fac_left, po.isPushout.inl_desc]
    fac_right := by
      apply eq_of_uncurry_eq (K := K₁)
      change MonoidalClosed.uncurry (l0 ≫
          (MonoidalClosed.pre g).app R.obj ≫ (ihom K₁).map (𝟙 R.obj)) =
        MonoidalClosed.uncurry v'
      rw [Functor.map_id, Category.comp_id, MonoidalClosed.uncurry_eq, whiskerLeft_comp,
        Category.assoc, hpre, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
        ← hpo_inr, Category.assoc, sqT.fac_left, po.isPushout.inr_desc] }⟩⟩

/-- If `j ∈ (leftModJ M).rlp.llp` and `R.obj` is a Kan complex, then
`modHomPrecomp j R : modHom B R ⟶ modHom A R` is a Kan trivial fibration (`I_Kan.rlp`). -/
lemma rlp_I_modHomPrecomp_of_llpJ {A B R : SimplicialLeftMod M} {j : A ⟶ B}
    (hj : (leftModJ M).rlp.llp j) [SSet.KanComplex R.obj] :
    SSet.modelCategoryQuillen.I.rlp (modHomPrecomp j R) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  have hcot_rlp : (leftModJ M).rlp (cotensorSSetMap (∂Δ[n].ι) (𝟙 R)) := by
    rw [mem_rlp_leftModJ_iff]
    intro _ _ _ h
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
    rcases h with ⟨k, ⟨i⟩⟩
    exact hasLiftingProperty_of_anodyne_pushoutProduct_cotensor ∂Δ[n].ι Λ[k + 1, i].ι
      (SSet.anodyneExtensions_pushoutObjObjι
        (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) ∂Δ[n].ι Λ[k + 1, i].ι)
        (SSet.anodyneExtensions.horn_ι i))
  have : HasLiftingProperty j (cotensorSSetMap ∂Δ[n].ι (𝟙 R)) := hj _ hcot_rlp
  let f' : B ⟶ cotensorSSet (∂Δ[n] : SSet.{u}) R :=
    tensorCotensorEquiv _ B R (modHomEquiv _ B R f)
  let g' : A ⟶ cotensorSSet Δ[n] R := tensorCotensorEquiv _ A R (modHomEquiv _ A R g)
  have hsq : CommSq g' j (cotensorSSetMap ∂Δ[n].ι (𝟙 R)) f' :=
    ⟨by
      have h1 := tensorCotensorEquiv_naturality ∂Δ[n].ι (𝟙 A) (𝟙 R) (modHomEquiv _ A R g)
      have h2 := tensorCotensorEquiv_naturality (𝟙 (∂Δ[n] : SSet.{u})) j (𝟙 R)
        (modHomEquiv _ B R f)
      simp only [cotensorSSetMap_id, Category.id_comp, Category.comp_id] at h1 h2
      dsimp only [f', g']
      rw [← h1, ← h2]
      congr 1
      have h3 := modHomEquiv_naturality (𝟙 (∂Δ[n] : SSet.{u})) j (𝟙 R) f
      have h4 := modHomEquiv_naturality ∂Δ[n].ι (𝟙 A) (𝟙 R) g
      simp only [modHomPostcomp_id, modHomPrecomp_id, Category.comp_id, Category.id_comp] at h3 h4
      rw [← h3, ← h4, sq.w]⟩
  refine ⟨⟨{
    l := (modHomEquiv Δ[n] B R).symm ((tensorCotensorEquiv Δ[n] B R).symm hsq.lift)
    fac_left := by
      apply (modHomEquiv (∂Δ[n] : SSet.{u}) B R).injective
      apply (tensorCotensorEquiv (∂Δ[n] : SSet.{u}) B R).injective
      have h1 := modHomEquiv_naturality ∂Δ[n].ι (𝟙 B) (𝟙 R)
        ((modHomEquiv Δ[n] B R).symm ((tensorCotensorEquiv Δ[n] B R).symm hsq.lift))
      simp only [modHomPostcomp_id, modHomPrecomp_id, Category.comp_id,
        Equiv.apply_symm_apply] at h1
      rw [h1]
      have h2 := tensorCotensorEquiv_naturality ∂Δ[n].ι (𝟙 B) (𝟙 R)
        ((tensorCotensorEquiv Δ[n] B R).symm hsq.lift)
      simp only [Category.id_comp, Category.comp_id, Equiv.apply_symm_apply] at h2
      exact h2.trans hsq.fac_right
    fac_right := by
      apply (modHomEquiv Δ[n] A R).injective
      apply (tensorCotensorEquiv Δ[n] A R).injective
      have h1 := modHomEquiv_naturality (𝟙 Δ[n]) j (𝟙 R)
        ((modHomEquiv Δ[n] B R).symm ((tensorCotensorEquiv Δ[n] B R).symm hsq.lift))
      simp only [modHomPostcomp_id, Category.comp_id, Category.id_comp,
        Equiv.apply_symm_apply] at h1
      rw [h1]
      have h2 := tensorCotensorEquiv_naturality (𝟙 Δ[n]) j (𝟙 R)
        ((tensorCotensorEquiv Δ[n] B R).symm hsq.lift)
      simp only [cotensorSSetMap_id, Category.comp_id, Equiv.apply_symm_apply] at h2
      exact h2.trans hsq.fac_left }⟩⟩

end SimplicialLeftMod

/-- Helper: Kan complex status transfers backwards along a Kan fibration. -/
lemma kanComplex_of_rlpJ {A B : SSet.{u}} (p : A ⟶ B)
    (hp : SSet.modelCategoryQuillen.J.rlp p) [SSet.KanComplex B] : SSet.KanComplex A := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff,
    SSet.modelCategoryQuillen.fibrations_eq]
  have hB : SSet.modelCategoryQuillen.J.rlp (terminal.from B) := by
    rw [← SSet.modelCategoryQuillen.fibrations_eq, ← HomotopicalAlgebra.fibration_iff]
    exact (HomotopicalAlgebra.isFibrant_iff B).1 inferInstance
  have heq : terminal.from A = p ≫ terminal.from B := terminal.hom_ext _ _
  rw [heq]
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _ hp hB

/-- Helper: `modHom A E` is a Kan complex whenever `A` is projectively cofibrant and `E.obj` is a
Kan complex. -/
lemma kanComplex_modHom {M : FixedObjCat.{u} PUnit.{u + 1}}
    {A E : SimplicialLeftMod M} (hA : SimplicialLeftMod.IsProjectiveCofibrant A)
    [SSet.KanComplex E.obj] : SSet.KanComplex (SimplicialLeftMod.modHom A E) := by
  rw [SSet.KanComplex, HomotopicalAlgebra.isFibrant_iff, HomotopicalAlgebra.fibration_iff,
    SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  rcases h with ⟨n, ⟨i⟩⟩
  refine ⟨fun {σ₀ _} _ ↦ ?_⟩
  have hcot : (SimplicialLeftMod.leftModI M).rlp
      (SimplicialLeftMod.cotensorSSetMap Λ[n + 1, i].ι (𝟙 E)) := by
    rw [SimplicialLeftMod.mem_rlp_leftModI_iff]
    rintro _ _ _ ⟨k⟩
    exact SimplicialLeftMod.hasLiftingProperty_of_anodyne_pushoutProduct_cotensor
      Λ[n + 1, i].ι ∂Δ[k].ι
      (SSet.anodyneExtensions_pushoutObjObjι'
        (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) Λ[n + 1, i].ι ∂Δ[k].ι)
        (SSet.anodyneExtensions.horn_ι i))
  have : HasLiftingProperty (SimplicialLeftMod.emptyModTo A)
      (SimplicialLeftMod.cotensorSSetMap Λ[n + 1, i].ι (𝟙 E)) := hA _ hcot
  let σ' : A ⟶ SimplicialLeftMod.cotensorSSet (Λ[n + 1, i] : SSet.{u}) E :=
    SimplicialLeftMod.tensorCotensorEquiv _ A E (SimplicialLeftMod.modHomEquiv _ A E σ₀)
  let sqA : CommSq (SimplicialLeftMod.emptyModTo _) (SimplicialLeftMod.emptyModTo A)
      (SimplicialLeftMod.cotensorSSetMap Λ[n + 1, i].ι (𝟙 E)) σ' :=
    ⟨(SimplicialLeftMod.emptyModTo_eq _).trans (SimplicialLeftMod.emptyModTo_eq _).symm⟩
  let τ : Δ[n + 1] ⟶ SimplicialLeftMod.modHom A E :=
    (SimplicialLeftMod.modHomEquiv Δ[n + 1] A E).symm
      ((SimplicialLeftMod.tensorCotensorEquiv Δ[n + 1] A E).symm sqA.lift)
  refine ⟨⟨{
    l := τ
    fac_left := by
      apply (SimplicialLeftMod.modHomEquiv (Λ[n + 1, i] : SSet.{u}) A E).injective
      apply (SimplicialLeftMod.tensorCotensorEquiv (Λ[n + 1, i] : SSet.{u}) A E).injective
      have h1 := SimplicialLeftMod.modHomEquiv_naturality Λ[n + 1, i].ι (𝟙 A) (𝟙 E) τ
      simp only [SimplicialLeftMod.modHomPostcomp_id, SimplicialLeftMod.modHomPrecomp_id,
        Category.comp_id] at h1
      rw [h1]
      dsimp only [τ]
      rw [Equiv.apply_symm_apply]
      have h2 := SimplicialLeftMod.tensorCotensorEquiv_naturality Λ[n + 1, i].ι (𝟙 A) (𝟙 E)
        ((SimplicialLeftMod.tensorCotensorEquiv Δ[n + 1] A E).symm sqA.lift)
      simp only [Category.id_comp, Category.comp_id, Equiv.apply_symm_apply] at h2
      exact h2.trans sqA.fac_right
    fac_right := terminal.hom_ext _ _ }⟩⟩

private lemma rlp_J_of_rlp_I {A B : SSet.{u}} {p : A ⟶ B}
    (hp : SSet.modelCategoryQuillen.I.rlp p) : SSet.modelCategoryQuillen.J.rlp p :=
  MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms p
    (SSet.rlp_monomorphisms ▸ hp)

/-! ### 4. Pullback Comparison Categories (`morphismEndCat` and `actionEndCat`) -/

section PullbackComparison

variable {M : FixedObjCat.{u} PUnit.{u + 1}}

/-- Choose morphism `φ₀ : L₀ ⟶ R₀` or `φ₁ : L₁ ⟶ R₁` according to `a : TwoObj`. -/
def twoObjChooseHom {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) (a : TwoObj.{u}) :
    twoObjChoose L₀ L₁ a ⟶ twoObjChoose R₀ R₁ a :=
  match a with
  | .src => φ₀
  | .tgt => φ₁
@[simp] lemma twoObjChooseHom_src {L₀ L₁ R₀ R₁ : SimplicialLeftMod M} (φ₀ : L₀ ⟶ R₀)
    (φ₁ : L₁ ⟶ R₁) : twoObjChooseHom φ₀ φ₁ .src = φ₀ := rfl
@[simp] lemma twoObjChooseHom_tgt {L₀ L₁ R₀ R₁ : SimplicialLeftMod M} (φ₀ : L₀ ⟶ R₀)
    (φ₁ : L₁ ⟶ R₁) : twoObjChooseHom φ₀ φ₁ .tgt = φ₁ := rfl

/-- Degree-`d` hom-type of `morphismEndCat φ₀ φ₁`. -/
abbrev MorphismEndHom {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) (d : SimplexCategoryᵒᵖ) (a b : TwoObj.{u}) : Type u :=
  let La := twoObjChoose L₀ L₁ a
  let Lb := twoObjChoose L₀ L₁ b
  let Ra := twoObjChoose R₀ R₁ a
  let Rb := twoObjChoose R₀ R₁ b
  { p : (SimplicialLeftMod.modHom La Lb).obj d × (SimplicialLeftMod.modHom Ra Rb).obj d //
    p.1 ≫ twoObjChooseHom φ₀ φ₁ b =
      SimplicialLeftMod.tensorSSetMap (𝟙 (Δ[d.unop.len] : SSet.{u})) (twoObjChooseHom φ₀ φ₁ a) ≫
        p.2 }

/-- Pullback simplicial category `morphismEndCat φ₀ φ₁` comparing `endCat L₀ L₁` and
`endCat R₀ R₁` along left `M`-module morphisms `φ₀ : L₀ ⟶ R₀`, `φ₁ : L₁ ⟶ R₁`. -/
def morphismEndCat {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) : FixedObjCat.{u} TwoObj.{u} :=
  ofDegCat
    (fun d a b ↦ MorphismEndHom φ₀ φ₁ d a b)
    (fun d _ ↦
      ⟨⟨(SimplicialLeftMod.modId _).app d PUnit.unit,
        (SimplicialLeftMod.modId _).app d PUnit.unit⟩,
        SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl⟩)
    (fun d _ _ _ p₁ p₂ ↦
      ⟨⟨(SimplicialLeftMod.modComp _ _ _).app d (p₁.1.1, p₂.1.1),
        (SimplicialLeftMod.modComp _ _ _).app d (p₁.1.2, p₂.1.2)⟩,
        SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun n ⟨θ, x⟩ ↦
          (SimplicialLeftMod.sset_app_eq (congrArg SimplicialLeftMod.Hom.hom p₂.2) n
            (θ, p₁.1.1.hom.app n (θ, x))).trans
          (congrArg (fun z ↦ p₂.1.2.hom.app n (θ, z))
            (SimplicialLeftMod.sset_app_eq (congrArg SimplicialLeftMod.Hom.hom p₁.2) n (θ, x)))⟩)
    (fun _ _ _ _ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun _ _ _ _ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun _ _ _ _ _ _ _ _ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun {d₁ d₂} θ a b p ↦
      let La := twoObjChoose L₀ L₁ a
      let Lb := twoObjChoose L₀ L₁ b
      let Ra := twoObjChoose R₀ R₁ a
      let Rb := twoObjChoose R₀ R₁ b
      ⟨⟨(SimplicialLeftMod.modHom La Lb).map θ p.1.1,
        (SimplicialLeftMod.modHom Ra Rb).map θ p.1.2⟩, by
        let α' : SimplicialLeftMod.tensorSSet Δ[d₁.unop.len] La ⟶ Lb := p.1.1
        let β' : SimplicialLeftMod.tensorSSet Δ[d₁.unop.len] Ra ⟶ Rb := p.1.2
        have h' : α' ≫ twoObjChooseHom φ₀ φ₁ b =
            SimplicialLeftMod.tensorSSetMap (𝟙 _) (twoObjChooseHom φ₀ φ₁ a) ≫ β' := p.2
        change (SimplicialLeftMod.tensorSSetMap (SSet.stdSimplex.map θ.unop) (𝟙 La) ≫ α') ≫
            twoObjChooseHom φ₀ φ₁ b =
          SimplicialLeftMod.tensorSSetMap (𝟙 _) (twoObjChooseHom φ₀ φ₁ a) ≫
            SimplicialLeftMod.tensorSSetMap (SSet.stdSimplex.map θ.unop) (𝟙 Ra) ≫ β'
        rw [Category.assoc, h', ← Category.assoc, ← Category.assoc,
          ← SimplicialLeftMod.tensorSSetMap_comp, ← SimplicialLeftMod.tensorSSetMap_comp,
          Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]⟩)
    (fun d a b p ↦ Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_id d) p.1.1)
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_id d) p.1.2))
    (fun θ₁ θ₂ a b p ↦ Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_comp θ₁ θ₂) p.1.1)
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_comp θ₁ θ₂) p.1.2))
    (fun _ _ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun _ _ _ _ _ _ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))

/-- First projection `morphismEndCat φ₀ φ₁ ⟶ endCat L₀ L₁`. -/
def morphismEndCatFst {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) :
    morphismEndCat φ₀ φ₁ ⟶ SimplicialLeftMod.endCat L₀ L₁ where
  map _ _ := { app _ := ↾fun p ↦ p.1.1, naturality _ _ _ := SimplicialLeftMod.type_ext fun _ ↦ rfl }
  map_id _ := SimplicialLeftMod.sset_ext fun _ _ ↦ rfl
  map_comp _ _ _ := SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Second projection `morphismEndCat φ₀ φ₁ ⟶ endCat R₀ R₁`. -/
def morphismEndCatSnd {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) :
    morphismEndCat φ₀ φ₁ ⟶ SimplicialLeftMod.endCat R₀ R₁ where
  map _ _ := { app _ := ↾fun p ↦ p.1.2, naturality _ _ _ := SimplicialLeftMod.type_ext fun _ ↦ rfl }
  map_id _ := SimplicialLeftMod.sset_ext fun _ _ ↦ rfl
  map_comp _ _ _ := SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Each hom-space of `morphismEndCat φ₀ φ₁` is the pullback of `modHomPostcomp` and
`modHomPrecomp`. -/
lemma isPullback_morphismEndCat {L₀ L₁ R₀ R₁ : SimplicialLeftMod M}
    (φ₀ : L₀ ⟶ R₀) (φ₁ : L₁ ⟶ R₁) (a b : TwoObj.{u}) :
    IsPullback ((morphismEndCatFst φ₀ φ₁).map a b) ((morphismEndCatSnd φ₀ φ₁).map a b)
      (SimplicialLeftMod.modHomPostcomp (twoObjChoose L₀ L₁ a) (twoObjChooseHom φ₀ φ₁ b))
      (SimplicialLeftMod.modHomPrecomp (twoObjChooseHom φ₀ φ₁ a) (twoObjChoose R₀ R₁ b)) := by
  have hw : (morphismEndCatFst φ₀ φ₁).map a b ≫
      SimplicialLeftMod.modHomPostcomp (twoObjChoose L₀ L₁ a) (twoObjChooseHom φ₀ φ₁ b) =
      (morphismEndCatSnd φ₀ φ₁).map a b ≫
      SimplicialLeftMod.modHomPrecomp (twoObjChooseHom φ₀ φ₁ a) (twoObjChoose R₀ R₁ b) :=
    SimplicialLeftMod.sset_ext fun _ ⟨⟨_, _⟩, h⟩ ↦ h
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw
      (fun s ↦
        { app d := ↾fun x ↦ ⟨⟨s.fst.app d x, s.snd.app d x⟩,
            SimplicialLeftMod.sset_app_eq s.condition d x⟩
          naturality d₁ d₂ θ := SimplicialLeftMod.type_ext fun x ↦ Subtype.ext <| Prod.ext
            (SimplicialLeftMod.sset_nat_eq s.fst θ x)
            (SimplicialLeftMod.sset_nat_eq s.snd θ x) })
      (fun _ ↦ SimplicialLeftMod.sset_ext fun _ _ ↦ rfl)
      (fun _ ↦ SimplicialLeftMod.sset_ext fun _ _ ↦ rfl)
      (fun s m h1 h2 ↦ SimplicialLeftMod.sset_ext fun d x ↦ Subtype.ext <| Prod.ext
        (SimplicialLeftMod.sset_app_eq h1 d x)
        (SimplicialLeftMod.sset_app_eq h2 d x)))

/-- Left `restrictSrc X`-module `X.Hom .src .tgt` for `X : FixedObjCat TwoObj`. -/
def leftModSrcTgt (X : FixedObjCat.{u} TwoObj.{u}) :
    SimplicialLeftMod (restrictSrc X) where
  obj := X.Hom .src .tgt
  act := X.compHom .src .src .tgt
  id_act := idHom_whiskerRight_comp X .src .tgt
  mul_act := compHom_whiskerRight_comp X .src .src .src .tgt

/-- Evaluate `qa : L a ⟶ X.Hom .src a` at degree `n`. -/
def actionQaVal (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X)
    (a : TwoObj.{u}) (n : SimplexCategoryᵒᵖ) :
    (twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a).obj.obj n →
      (X.Hom .src a).obj n :=
  match a with
  | .src => id
  | .tgt => fun x ↦ q.hom.app n x

/-- Action map `X.Hom a b ⟶ modHom (L a) (P b)` induced by composition in `X`. -/
def actionModHom (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X) (a b : TwoObj.{u}) :
    X.Hom a b ⟶
      SimplicialLeftMod.modHom
        (twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a)
        (twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) (leftModSrcTgt X) b) where
  app d := ↾fun f ↦
    { hom :=
        { app n := ↾fun ⟨θ, x⟩ ↦
            match b with
            | .src => (X.compHom .src a .src).app n
                (actionQaVal X q a n x, (X.Hom a .src).map (SSet.stdSimplex.objEquiv θ).op f)
            | .tgt => (X.compHom .src a .tgt).app n
                (actionQaVal X q a n x, (X.Hom a .tgt).map (SSet.stdSimplex.objEquiv θ).op f)
          naturality n₁ n₂ φ := SimplicialLeftMod.type_ext fun ⟨θ, x⟩ ↦ by
            let θ' := (SSet.stdSimplex.objEquiv θ).op
            cases b <;> cases a <;>
            · have hmc := SimplicialLeftMod.sset_nat_eq (X.compHom .src _ _) φ
                (actionQaVal X q _ n₁ x, (X.Hom _ _).map θ' f)
              have htm := SimplicialLeftMod.sset_tensor_map_apply (X := X.Hom .src _)
                (Y := X.Hom _ _) φ (actionQaVal X q _ n₁ x) ((X.Hom _ _).map θ' f)
              rw [htm] at hmc
              have hq : actionQaVal X q _ n₂
                  ((twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ _).obj.map φ x) =
                  (X.Hom .src _).map φ (actionQaVal X q _ n₁ x) := by
                first | rfl | exact SimplicialLeftMod.sset_nat_eq q.hom φ x
              have hθ : (X.Hom _ _).map
                  (SSet.stdSimplex.objEquiv ((Δ[d.unop.len] : SSet.{u}).map φ θ)).op f =
                  (X.Hom _ _).map φ ((X.Hom _ _).map θ' f) := by
                change (X.Hom _ _).map (φ.unop ≫ SSet.stdSimplex.objEquiv θ).op f = _
                rw [op_comp, (X.Hom _ _).map_comp]; rfl
              change (X.compHom .src _ _).app n₂ (actionQaVal X q _ n₂ _,
                  (X.Hom _ _).map (SSet.stdSimplex.objEquiv
                    ((Δ[d.unop.len] : SSet.{u}).map φ θ)).op f) =
                (X.Hom .src _).map φ ((X.compHom .src _ _).app n₁
                  (actionQaVal X q _ n₁ x, (X.Hom _ _).map θ' f))
              exact (congrArg ((X.compHom .src _ _).app n₂) (Prod.ext hq hθ)).trans hmc }
      act_hom := SimplicialLeftMod.sset_ext fun n ⟨m, θ, x⟩ ↦ by
        cases b <;> cases a <;>
        · have hassoc : (X.compHom .src _ _).app n
              ((X.compHom .src .src _).app n (m, actionQaVal X q _ n x),
                (X.Hom _ _).map (SSet.stdSimplex.objEquiv θ).op f) =
              (X.compHom .src .src _).app n (m, (X.compHom .src _ _).app n
                (actionQaVal X q _ n x, (X.Hom _ _).map (SSet.stdSimplex.objEquiv θ).op f)) := by
            let m12 : (X.Hom .src .src ⊗ X.Hom .src _).obj n := (m, actionQaVal X q _ n x)
            let mmx : ((X.Hom .src .src ⊗ X.Hom .src _) ⊗ X.Hom _ _).obj n :=
              (m12, (X.Hom _ _).map (SSet.stdSimplex.objEquiv θ).op f)
            have h := SimplicialLeftMod.sset_app_eq (compHom_whiskerRight_comp X .src .src _ _)
              n mmx
            simp only [NatTrans.comp_app, types_comp_apply] at h
            exact h
          first
          | exact hassoc
          | (have hq := SimplicialLeftMod.hom_act_apply q n m x
             change (X.compHom .src .tgt _).app n
                 (q.hom.app n (Q₁.act.app n (m, x)),
                   (X.Hom .tgt _).map (SSet.stdSimplex.objEquiv θ).op f) =
               (X.compHom .src .src _).app n (m, (X.compHom .src .tgt _).app n
                 (q.hom.app n x, (X.Hom .tgt _).map (SSet.stdSimplex.objEquiv θ).op f))
             exact (congrArg (fun z ↦ (X.compHom .src .tgt _).app n
               (z, (X.Hom .tgt _).map (SSet.stdSimplex.objEquiv θ).op f)) hq).trans hassoc) }
  naturality d₁ d₂ φ := SimplicialLeftMod.type_ext fun f ↦ SimplicialLeftMod.Hom.ext <|
      SimplicialLeftMod.sset_ext fun n ⟨θ, x⟩ ↦ by
    cases b <;>
    · have hmap : (X.Hom a _).map (SSet.stdSimplex.objEquiv θ ≫ φ.unop).op f =
          (X.Hom a _).map (SSet.stdSimplex.objEquiv θ).op ((X.Hom a _).map φ f) := by
        rw [op_comp, (X.Hom a _).map_comp]; rfl
      change (X.compHom .src a _).app n
          (actionQaVal X q a n x,
            (X.Hom a _).map (SSet.stdSimplex.objEquiv θ).op ((X.Hom a _).map φ f)) =
        (X.compHom .src a _).app n
          (actionQaVal X q a n x, (X.Hom a _).map (SSet.stdSimplex.objEquiv θ ≫ φ.unop).op f)
      exact congrArg (fun z ↦ (X.compHom .src a _).app n (actionQaVal X q a n x, z)) hmap.symm

/-- Degree-`d` hom-type of `actionEndCat X q`. -/
abbrev ActionEndHom (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X)
    (d : SimplexCategoryᵒᵖ) (a b : TwoObj.{u}) : Type u :=
  let La := twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a
  let Lb := twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ b
  { p : (X.Hom a b).obj d × (SimplicialLeftMod.modHom La Lb).obj d //
    (actionModHom X q a b).app d p.1 = p.2 ≫ twoObjChooseHom (𝟙 _) q b }

/-- Pullback simplicial category `actionEndCat X q` comparing `X` and `endCat P₀ Q₁`. -/
def actionEndCat (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X) :
    FixedObjCat.{u} TwoObj.{u} :=
  ofDegCat
    (fun d a b ↦ ActionEndHom X q d a b)
    (fun d a ↦
      ⟨⟨(X.idHom a).app d PUnit.unit, (SimplicialLeftMod.modId _).app d PUnit.unit⟩, by
        apply SimplicialLeftMod.Hom.ext; refine SimplicialLeftMod.sset_ext fun n ⟨θ, x⟩ ↦ ?_
        let θ' := (SSet.stdSimplex.objEquiv θ).op
        have hid := SimplicialLeftMod.sset_nat_eq (X.idHom a) θ' PUnit.unit
        cases a <;>
        · have hrid : (X.compHom .src _ _).app n
              (actionQaVal X q _ n x, (X.idHom _).app n PUnit.unit) = actionQaVal X q _ n x :=
            SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp X .src _) n
              (actionQaVal X q _ n x, PUnit.unit)
          change (X.compHom .src _ _).app n
              (actionQaVal X q _ n x, (X.Hom _ _).map θ' ((X.idHom _).app d ⟨⟩)) =
            actionQaVal X q _ n x
          exact (congrArg (fun z ↦ (X.compHom .src _ _).app n
            (actionQaVal X q _ n x, z)) hid.symm).trans hrid⟩)
    (fun d a b c p₁ p₂ ↦
      ⟨⟨(X.compHom a b c).app d (p₁.1.1, p₂.1.1),
        (SimplicialLeftMod.modComp _ _ _).app d (p₁.1.2, p₂.1.2)⟩, by
        apply SimplicialLeftMod.Hom.ext; refine SimplicialLeftMod.sset_ext fun n ⟨θ, x⟩ ↦ ?_
        let θ' := (SSet.stdSimplex.objEquiv θ).op
        have h1 := SimplicialLeftMod.sset_app_eq
          (congrArg SimplicialLeftMod.Hom.hom p₁.2) n (θ, x)
        have h2 := SimplicialLeftMod.sset_app_eq
          (congrArg SimplicialLeftMod.Hom.hom p₂.2) n (θ, p₁.1.2.hom.app n (θ, x))
        have hmc := SimplicialLeftMod.sset_nat_eq (X.compHom a b c) θ' (p₁.1.1, p₂.1.1)
        have htm := SimplicialLeftMod.sset_tensor_map_apply (X := X.Hom a b) (Y := X.Hom b c)
          θ' p₁.1.1 p₂.1.1
        rw [htm] at hmc
        have hassoc : (X.compHom .src b c).app n
            ((X.compHom .src a b).app n (actionQaVal X q a n x, (X.Hom a b).map θ' p₁.1.1),
              (X.Hom b c).map θ' p₂.1.1) =
            (X.compHom .src a c).app n (actionQaVal X q a n x,
              (X.compHom a b c).app n ((X.Hom a b).map θ' p₁.1.1, (X.Hom b c).map θ' p₂.1.1)) :=
          SimplicialLeftMod.sset_app_eq (compHom_whiskerRight_comp X .src a b c) n
            ((actionQaVal X q a n x, (X.Hom a b).map θ' p₁.1.1), (X.Hom b c).map θ' p₂.1.1)
        cases c <;>
        · change (X.compHom .src a _).app n (actionQaVal X q a n x,
              (X.Hom a _).map θ' ((X.compHom a b _).app d (p₁.1.1, p₂.1.1))) = _
          rw [← hmc, ← hassoc]
          cases b
          · exact (congrArg (fun z ↦ (X.compHom .src .src _).app n
              (z, (X.Hom .src _).map θ' p₂.1.1)) h1).trans h2
          · exact (congrArg (fun z ↦ (X.compHom .src .tgt _).app n
              (z, (X.Hom .tgt _).map θ' p₂.1.1)) h1).trans h2⟩)
    (fun d a b p ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X a b) d (PUnit.unit, p.1.1))
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun d a b p ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.sset_app_eq (whiskerLeft_idHom_comp X a b) d (p.1.1, PUnit.unit))
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun d a b c e p₁ p₂ p₃ ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.sset_app_eq (compHom_whiskerRight_comp X a b c e) d
        ((p₁.1.1, p₂.1.1), p₃.1.1))
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun {d₁ d₂} θ a b p ↦
      let La := twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a
      let Lb := twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ b
      ⟨⟨(X.Hom a b).map θ p.1.1, (SimplicialLeftMod.modHom La Lb).map θ p.1.2⟩, by
        have hnat := SimplicialLeftMod.sset_nat_eq (actionModHom X q a b) θ p.1.1
        let α' : SimplicialLeftMod.tensorSSet Δ[d₁.unop.len] La ⟶ Lb := p.1.2
        have h' : (actionModHom X q a b).app d₁ p.1.1 = α' ≫ twoObjChooseHom (𝟙 _) q b := p.2
        exact hnat.trans (by
          change SimplicialLeftMod.tensorSSetMap (SSet.stdSimplex.map θ.unop) (𝟙 La) ≫
              (actionModHom X q a b).app d₁ p.1.1 =
            (SimplicialLeftMod.tensorSSetMap (SSet.stdSimplex.map θ.unop) (𝟙 La) ≫ α') ≫
              twoObjChooseHom (𝟙 _) q b
          rw [h', Category.assoc])⟩)
    (fun d a b p ↦ Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom ((X.Hom a b).map_id d) p.1.1)
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_id d) p.1.2))
    (fun θ₁ θ₂ a b p ↦ Subtype.ext <| Prod.ext
      (ConcreteCategory.congr_hom ((X.Hom a b).map_comp θ₁ θ₂) p.1.1)
      (ConcreteCategory.congr_hom ((SimplicialLeftMod.modHom _ _).map_comp θ₁ θ₂) p.1.2))
    (fun φ a ↦ Subtype.ext <| Prod.ext
      (SimplicialLeftMod.sset_nat_eq (X.idHom a) φ PUnit.unit).symm
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))
    (fun φ a b c p₁ p₂ ↦ Subtype.ext <| Prod.ext
      (by
        have hmc := SimplicialLeftMod.sset_nat_eq (X.compHom a b c) φ (p₁.1.1, p₂.1.1)
        have htm := SimplicialLeftMod.sset_tensor_map_apply (X := X.Hom a b) (Y := X.Hom b c)
          φ p₁.1.1 p₂.1.1
        rw [htm] at hmc
        exact hmc.symm)
      (SimplicialLeftMod.Hom.ext <| SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl))

/-- First projection `actionEndCat X q ⟶ X`. -/
def actionEndCatFst (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X) :
    actionEndCat X q ⟶ X where
  map _ _ := { app _ := ↾fun p ↦ p.1.1, naturality _ _ _ := SimplicialLeftMod.type_ext fun _ ↦ rfl }
  map_id _ := SimplicialLeftMod.sset_ext fun _ _ ↦ rfl
  map_comp _ _ _ := SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl

/-- Second projection `actionEndCat X q ⟶ endCat (freeUnit (restrictSrc X)) Q₁`. -/
def actionEndCatSnd (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X) :
    actionEndCat X q ⟶
      SimplicialLeftMod.endCat (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ where
  map _ _ := { app _ := ↾fun p ↦ p.1.2, naturality _ _ _ := SimplicialLeftMod.type_ext fun _ ↦ rfl }
  map_id _ := SimplicialLeftMod.sset_ext fun _ _ ↦ rfl
  map_comp _ _ _ := SimplicialLeftMod.sset_ext fun _ ⟨_, _⟩ ↦ rfl

lemma isPullback_actionEndCat (X : FixedObjCat.{u} TwoObj.{u})
    {Q₁ : SimplicialLeftMod (restrictSrc X)} (q : Q₁ ⟶ leftModSrcTgt X) (a b : TwoObj.{u}) :
    IsPullback ((actionEndCatFst X q).map a b) ((actionEndCatSnd X q).map a b)
      (actionModHom X q a b)
      (SimplicialLeftMod.modHomPostcomp
        (twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a)
        (twoObjChooseHom (𝟙 _) q b)) := by
  have hw : (actionEndCatFst X q).map a b ≫ actionModHom X q a b =
      (actionEndCatSnd X q).map a b ≫
        SimplicialLeftMod.modHomPostcomp
          (twoObjChoose (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁ a)
          (twoObjChooseHom (𝟙 _) q b) :=
    SimplicialLeftMod.sset_ext fun _ ⟨⟨_, _⟩, h⟩ ↦ h
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
    (PullbackCone.IsLimit.mk hw
      (fun s ↦
        { app d := ↾fun x ↦ ⟨⟨s.fst.app d x, s.snd.app d x⟩,
            SimplicialLeftMod.sset_app_eq s.condition d x⟩
          naturality d₁ d₂ θ := SimplicialLeftMod.type_ext fun x ↦ Subtype.ext <| Prod.ext
            (SimplicialLeftMod.sset_nat_eq s.fst θ x)
            (SimplicialLeftMod.sset_nat_eq s.snd θ x) })
      (fun _ ↦ SimplicialLeftMod.sset_ext fun _ _ ↦ rfl)
      (fun _ ↦ SimplicialLeftMod.sset_ext fun _ _ ↦ rfl)
      (fun s m h1 h2 ↦ SimplicialLeftMod.sset_ext fun d x ↦ Subtype.ext <| Prod.ext
        (SimplicialLeftMod.sset_app_eq h1 d x)
        (SimplicialLeftMod.sset_app_eq h2 d x)))

/-- Pullback of a Kan trivial fibration is a Kan trivial fibration. -/
private lemma rlp_I_of_isPullback {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (hpb : IsPullback f g h k)
    (hk : SSet.modelCategoryQuillen.I.rlp k) :
    SSet.modelCategoryQuillen.I.rlp f :=
  SSet.modelCategoryQuillen.I.rlp.of_isPullback hpb.flip hk

/-- If the right vertical arrow in a pullback square in `SSet` is in `I_Kan.rlp` and the bottom
arrow is a Kan weak equivalence, then the top arrow is a Kan weak equivalence. -/
private lemma weakEquivalence_snd_of_isPullback_rlpI {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D} {k : C ⟶ D} (hpb : IsPullback f g h k)
    (hk : SSet.modelCategoryQuillen.I.rlp k) (hh : WeakEquivalence h) :
    WeakEquivalence g := by
  have hf_rlp : SSet.modelCategoryQuillen.I.rlp f := rlp_I_of_isPullback hpb hk
  have : WeakEquivalence f := SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (SSet.rlp_monomorphisms ▸ hf_rlp)
  have : WeakEquivalence k := SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (SSet.rlp_monomorphisms ▸ hk)
  have hcomp : WeakEquivalence (g ≫ k) := by rw [← hpb.w]; infer_instance
  exact weakEquivalence_of_postcomp g k

end PullbackComparison

/-! ### 5. Homotopy Lifting Across Fixed-Object Weak Equivalences and Main Rectification Theorems -/

section MainRectification

/-- Canonical morphism from the discrete `FixedObjCat O` to any `C : FixedObjCat O`. -/
def discreteTo (O : Type u) (C : FixedObjCat.{u} O) : discrete O ⟶ C :=
  (isInitialDiscrete O).to C

lemma discreteTo_unique (O : Type u) (C : FixedObjCat.{u} O) (f : discrete O ⟶ C) :
    f = discreteTo O C :=
  (isInitialDiscrete O).hom_ext f (discreteTo O C)

/-- Any simplicial map preserves the `EqvGen` edge-connectedness relation on 0-simplices. -/
private lemma eqvGen_edge_map {K L : SSet.{u}} (f : K ⟶ L) {a b : K _⦋0⦌}
    (h : Relation.EqvGen (fun x y : K _⦋0⦌ ↦ Nonempty (SSet.Edge x y)) a b) :
    Relation.EqvGen (fun x y : L _⦋0⦌ ↦ Nonempty (SSet.Edge x y))
      (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b) := by
  induction h with
  | rel _ _ he =>
    obtain ⟨e⟩ := he
    exact Relation.EqvGen.rel _ _ ⟨e.map f⟩
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- In `FixedObjCat O`, any morphism `g : C ⟶ B` from a fixed-object cofibrant `C` lifts along a
fixed-object weak equivalence `f : A ⟶ B` from a locally Kan `A` up to equality on
`SimplicialHomotopyCategory` (preserving fixed-object weak equivalences). -/
theorem exists_lift_of_fixedObjW_fibrant {O : Type u} {A B C : FixedObjCat.{u} O}
    (hC : (fixedObjI O).rlp.llp (discreteTo O C))
    [SimplicialCategory.IsLocallyKan ((toEnrichedCat O).obj A)]
    (f : A ⟶ B) (hf : fixedObjW O f) (g : C ⟶ B) :
    ∃ h : C ⟶ A,
      (∀ (x y : O) (v : (C.Hom x y) _⦋0⦌),
        TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
          (((h ≫ f).map x y).app (op ⦋0⦌) v) =
        TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
          ((g.map x y).app (op ⦋0⦌) v)) ∧
      (fixedObjW O g → fixedObjW O h) := by
  let _ : ModelCategory (FixedObjCat O) := fixedObjModelCategory O
  have hfac := MorphismProperty.factorizationData (fixedObjJ O).rlp.llp (fixedObjJ O).rlp f
  have hiW : fixedObjW O hfac.i := llp_rlp_fixedObjJ_le_fixedObjW O hfac.i hfac.hi
  have hpW : fixedObjW O hfac.p := (fixedObjW O).of_precomp hfac.i hfac.p hiW
    (by rw [hfac.fac]; exact hf)
  have hpI : (fixedObjI O).rlp hfac.p := rlp_fixedObjJ_inf_fixedObjW_le_rlp_fixedObjI O _
    ⟨hfac.hp, hpW⟩
  let termFixed : FixedObjCat.{u} O :=
    { str :=
        { Hom _ _ := 𝟙_ SSet.{u}
          id _ := 𝟙 _
          comp _ _ _ := toUnit _
          id_comp _ _ := toUnit_unique _ _
          comp_id _ _ := toUnit_unique _ _
          assoc _ _ _ _ := toUnit_unique _ _ } }
  let termA : A ⟶ termFixed :=
    { map _ _ := toUnit _, map_id _ := toUnit_unique _ _, map_comp _ _ _ := toUnit_unique _ _ }
  let termZ : hfac.Z ⟶ termFixed :=
    { map _ _ := toUnit _, map_id _ := toUnit_unique _ _, map_comp _ _ _ := toUnit_unique _ _ }
  have hA_fib : (fixedObjJ O).rlp termA := by
    rw [mem_rlp_fixedObjJ_iff]
    intro x y _ _ _ hj
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
    rcases hj with ⟨n, ⟨k⟩⟩
    refine ⟨fun {a _} _ ↦ ?_⟩
    have : SSet.KanComplex (A.Hom x y) :=
      SimplicialCategory.IsLocallyKan.kanComplex_sHom (C := (toEnrichedCat O).obj A) x y
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling a
    exact ⟨⟨{ l := l, fac_left := hl.symm, fac_right := toUnit_unique _ _ }⟩⟩
  have : HasLiftingProperty hfac.i termA := hfac.hi termA hA_fib
  let sqRet : CommSq (𝟙 A) hfac.i termA termZ :=
    ⟨hom_ext fun _ _ ↦ toUnit_unique _ _⟩
  let r : hfac.Z ⟶ A := sqRet.lift
  have hir : hfac.i ≫ r = 𝟙 A := sqRet.fac_left
  have hrW : fixedObjW O r := (fixedObjW O).of_precomp hfac.i r hiW
    (by
      rw [hir]; intro x y
      change WeakEquivalence (𝟙 (A.Hom x y))
      exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _)
  have : HasLiftingProperty (discreteTo O C) hfac.p := hC hfac.p hpI
  let sqG : CommSq (discreteTo O hfac.Z) (discreteTo O C) hfac.p g :=
    ⟨(discreteTo_unique O _ _).trans (discreteTo_unique O _ _).symm⟩
  let gHat : C ⟶ hfac.Z := sqG.lift
  have hgHat : gHat ≫ hfac.p = g := sqG.fac_right
  refine ⟨gHat ≫ r, ?_, fun hgW ↦ ?_⟩
  · intro x y v
    let iE : EnrichedFunctor SSet.{u} ((toEnrichedCat O).obj A) ((toEnrichedCat O).obj hfac.Z) :=
      (toEnrichedCat O).map hfac.i
    have hi_dk : iE.IsDwyerKanEquivalence :=
      { weakEquivalence_map := fun a b ↦ hiW a b
        essSurj := ⟨fun ⟨b⟩ ↦ ⟨TauCeti.SimplicialHomotopyCategory.of b, ⟨Iso.refl _⟩⟩⟩ }
    have : iE.mapHomotopyCategory.Full := EnrichedFunctor.IsDwyerKanEquivalence.full iE
    obtain ⟨uZ, huZ⟩ := iE.mapHomotopyCategory.map_surjective
      (TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj hfac.Z)
        ((gHat.map x y).app (op ⦋0⦌) v))
    obtain ⟨u₀, rfl⟩ := TauCeti.SimplicialHomotopyCategory.homMk_surjective uZ
    have hu_eq : TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj hfac.Z)
        ((hfac.i.map x y).app (op ⦋0⦌) u₀) =
        TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj hfac.Z)
        ((gHat.map x y).app (op ⦋0⦌) v) :=
      (iE.mapHomotopyCategory_map_homMk u₀).symm.trans huZ
    have hcomp_eq : hfac.i ≫ (r ≫ f) = hfac.i ≫ hfac.p := by
      rw [← Category.assoc, hir, Category.id_comp, hfac.fac]
    have h1 : TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
        (((r ≫ f).map x y).app (op ⦋0⦌) ((hfac.i.map x y).app (op ⦋0⦌) u₀)) =
        TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
        (((r ≫ f).map x y).app (op ⦋0⦌) ((gHat.map x y).app (op ⦋0⦌) v)) :=
      (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff (C := (toEnrichedCat O).obj B)
        _ _).2
        (eqvGen_edge_map ((r ≫ f).map x y)
          ((TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
            (C := (toEnrichedCat O).obj hfac.Z) _ _).1 hu_eq))
    have h2 : TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
        ((hfac.p.map x y).app (op ⦋0⦌) ((hfac.i.map x y).app (op ⦋0⦌) u₀)) =
        TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
        ((hfac.p.map x y).app (op ⦋0⦌) ((gHat.map x y).app (op ⦋0⦌) v)) :=
      (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff (C := (toEnrichedCat O).obj B)
        _ _).2
        (eqvGen_edge_map (hfac.p.map x y)
          ((TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
            (C := (toEnrichedCat O).obj hfac.Z) _ _).1 hu_eq))
    have h3 : ((r ≫ f).map x y).app (op ⦋0⦌) ((hfac.i.map x y).app (op ⦋0⦌) u₀) =
        (hfac.p.map x y).app (op ⦋0⦌) ((hfac.i.map x y).app (op ⦋0⦌) u₀) :=
      SimplicialLeftMod.sset_app_eq (congrArg (fun φ : A ⟶ B ↦ φ.map x y) hcomp_eq) (op ⦋0⦌) u₀
    have h4 : (hfac.p.map x y).app (op ⦋0⦌) ((gHat.map x y).app (op ⦋0⦌) v) =
        (g.map x y).app (op ⦋0⦌) v :=
      SimplicialLeftMod.sset_app_eq (congrArg (fun φ : C ⟶ B ↦ φ.map x y) hgHat) (op ⦋0⦌) v
    change TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat O).obj B)
        (((r ≫ f).map x y).app (op ⦋0⦌) ((gHat.map x y).app (op ⦋0⦌) v)) = _
    rw [← h1, h3, h2, h4]
  · have hgHatW : fixedObjW O gHat := (fixedObjW O).of_postcomp gHat hfac.p hpW
      (by rw [hgHat]; exact hgW)
    exact (fixedObjW O).comp_mem gHat r hgHatW hrW

private lemma unitHomEquiv_symm_app {K : SSet.{u}} (u : K _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    ((SSet.unitHomEquiv K).symm u).app d PUnit.unit =
      K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op u := by
  have h0 : ((SSet.unitHomEquiv K).symm u).app (op ⦋0⦌) PUnit.unit = u :=
    Equiv.apply_symm_apply (SSet.unitHomEquiv K) u
  have hnat := SimplicialLeftMod.sset_nat_eq ((SSet.unitHomEquiv K).symm u)
    (SimplexCategory.const d.unop ⦋0⦌ 0).op PUnit.unit
  exact hnat.trans (congrArg (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op) h0)

/-- Bundled 6-arrow rectification zigzag for a locally Kan `X : FixedObjCat TwoObj` with a homotopy
equivalence `u : (X.Hom .src .tgt) _⦋0⦌`. -/
private structure RectifyZigzag (X : FixedObjCat.{u} TwoObj.{u}) where
  Q₁ : SimplicialLeftMod (restrictSrc X)
  q : Q₁ ⟶ leftModSrcTgt X
  hq_rlp : (SimplicialLeftMod.leftModI (restrictSrc X)).rlp q
  hQ₁_cof : SimplicialLeftMod.IsProjectiveCofibrant Q₁
  hQ₁_kan : SSet.KanComplex Q₁.obj
  uLift : SimplicialLeftMod.freeUnit (restrictSrc X) ⟶ Q₁
  R₁ : SimplicialLeftMod (restrictSrc X)
  j₁ : SimplicialLeftMod.freeUnit (restrictSrc X) ⟶ R₁
  p₁ : R₁ ⟶ Q₁
  hjp : j₁ ≫ p₁ = uLift
  hj₁_llpJ : (SimplicialLeftMod.leftModJ (restrictSrc X)).rlp.llp j₁
  hp₁_rlpI : (SimplicialLeftMod.leftModI (restrictSrc X)).rlp p₁
  hR₁_cof : SimplicialLeftMod.IsProjectiveCofibrant R₁
  hR₁_kan : SSet.KanComplex R₁.obj
  hZ1_fst_rlp : (fixedObjI TwoObj.{u}).rlp (actionEndCatFst X q)
  hZ1_snd_weq : fixedObjW TwoObj.{u} (actionEndCatSnd X q)
  hZ2_snd_rlp : (fixedObjI TwoObj.{u}).rlp
    (morphismEndCatSnd (𝟙 (SimplicialLeftMod.freeUnit (restrictSrc X))) p₁)
  hZ2_fst_weq : fixedObjW TwoObj.{u}
    (morphismEndCatFst (𝟙 (SimplicialLeftMod.freeUnit (restrictSrc X))) p₁)
  hZ3_fst_rlp : (fixedObjI TwoObj.{u}).rlp
    (morphismEndCatFst (𝟙 (SimplicialLeftMod.freeUnit (restrictSrc X))) j₁)
  hZ3_snd_weq : fixedObjW TwoObj.{u}
    (morphismEndCatSnd (𝟙 (SimplicialLeftMod.freeUnit (restrictSrc X))) j₁)
  hEndQ_kan : SimplicialCategory.IsLocallyKan
    ((toEnrichedCat TwoObj.{u}).obj
      (SimplicialLeftMod.endCat (SimplicialLeftMod.freeUnit (restrictSrc X)) Q₁))
  hEndR_kan : SimplicialCategory.IsLocallyKan
    ((toEnrichedCat TwoObj.{u}).obj
      (SimplicialLeftMod.endCat (SimplicialLeftMod.freeUnit (restrictSrc X)) R₁))
/-- Construct the rectification zigzag for any locally Kan `X : FixedObjCat TwoObj` and any
homotopy equivalence `u : (X.Hom .src .tgt) _⦋0⦌`. -/
private noncomputable def buildRectifyZigzag (X : FixedObjCat.{u} TwoObj.{u})
    [SimplicialCategory.IsLocallyKan ((toEnrichedCat TwoObj.{u}).obj X)]
    (u : (X.Hom .src .tgt) _⦋0⦌)
    (hu : IsIso
      (TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat TwoObj.{u}).obj X) u)) :
    { z : RectifyZigzag X //
      (z.uLift ≫ z.q).hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit) = u } := by
  let M := restrictSrc X
  let P₀ := SimplicialLeftMod.freeUnit M
  let P₁ := leftModSrcTgt X
  have hP₀_cof : SimplicialLeftMod.IsProjectiveCofibrant P₀ :=
    SimplicialLeftMod.isProjectiveCofibrant_freeUnit M
  have hP₀_kan : SSet.KanComplex P₀.obj :=
    SimplicialCategory.IsLocallyKan.kanComplex_sHom
      (C := (toEnrichedCat TwoObj.{u}).obj X) .src .src
  have hP₁_kan : SSet.KanComplex P₁.obj :=
    SimplicialCategory.IsLocallyKan.kanComplex_sHom
      (C := (toEnrichedCat TwoObj.{u}).obj X) .src .tgt
  have : (SimplicialLeftMod.leftModI M).rlp.llp.IsWeakFactorizationSystem
      (SimplicialLeftMod.leftModI M).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} _
  have : (SimplicialLeftMod.leftModJ M).rlp.llp.IsWeakFactorizationSystem
      (SimplicialLeftMod.leftModJ M).rlp :=
    isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument.{u} _
  let facQ := MorphismProperty.factorizationData (SimplicialLeftMod.leftModI M).rlp.llp
    (SimplicialLeftMod.leftModI M).rlp (SimplicialLeftMod.emptyModTo P₁)
  let Q₁ : SimplicialLeftMod M := facQ.Z
  let q : Q₁ ⟶ P₁ := facQ.p
  have hQ₁_cof : SimplicialLeftMod.IsProjectiveCofibrant Q₁ := by
    change (SimplicialLeftMod.leftModI M).rlp.llp (SimplicialLeftMod.emptyModTo Q₁)
    rw [← SimplicialLeftMod.emptyModTo_eq facQ.i]; exact facQ.hi
  have hq_rlpI : (SimplicialLeftMod.leftModI M).rlp q := facQ.hp
  have hq_rlpJ : SSet.modelCategoryQuillen.J.rlp q.hom :=
    rlp_J_of_rlp_I ((SimplicialLeftMod.mem_rlp_leftModI_iff q).1 hq_rlpI)
  have hQ₁_kan : SSet.KanComplex Q₁.obj := kanComplex_of_rlpJ q.hom hq_rlpJ
  let uMap : P₀ ⟶ P₁ :=
    { hom :=
        { app d := ↾fun m ↦ (X.compHom .src .src .tgt).app d
            (m, (X.Hom .src .tgt).map (SimplexCategory.const d.unop ⦋0⦌ 0).op u)
          naturality d₁ d₂ φ := SimplicialLeftMod.type_ext fun m ↦ by
            have hmc := SimplicialLeftMod.sset_nat_eq (X.compHom .src .src .tgt) φ
              (m, (X.Hom .src .tgt).map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op u)
            have htm := SimplicialLeftMod.sset_tensor_map_apply (X := X.Hom .src .src)
              (Y := X.Hom .src .tgt) φ m
              ((X.Hom .src .tgt).map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op u)
            rw [htm] at hmc
            have hθ : (SimplexCategory.const d₁.unop ⦋0⦌ 0).op ≫ φ =
                (SimplexCategory.const d₂.unop ⦋0⦌ 0).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            have hu_nat : (X.Hom .src .tgt).map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op u =
                (X.Hom .src .tgt).map φ
                  ((X.Hom .src .tgt).map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op u) := by
              rw [← hθ, (X.Hom .src .tgt).map_comp]; rfl
            change (X.compHom .src .src .tgt).app d₂
                ((X.Hom .src .src).map φ m,
                  (X.Hom .src .tgt).map (SimplexCategory.const d₂.unop ⦋0⦌ 0).op u) =
              (X.Hom .src .tgt).map φ ((X.compHom .src .src .tgt).app d₁
                (m, (X.Hom .src .tgt).map (SimplexCategory.const d₁.unop ⦋0⦌ 0).op u))
            exact (congrArg (fun z ↦ (X.compHom .src .src .tgt).app d₂
              ((X.Hom .src .src).map φ m, z)) hu_nat).trans hmc }
      act_hom := by
        ext d ⟨m₁, m₂⟩
        exact SimplicialLeftMod.sset_app_eq (compHom_whiskerRight_comp X .src .src .src .tgt) d
          ((m₁, m₂), (X.Hom .src .tgt).map (SimplexCategory.const d.unop ⦋0⦌ 0).op u) }
  have huMap_zero : uMap.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit) = u := by
    have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      congrArg Opposite.op (Subsingleton.elim _ _)
    change (X.compHom .src .src .tgt).app (op ⦋0⦌)
      ((X.idHom .src).app (op ⦋0⦌) PUnit.unit, (X.Hom .src .tgt).map _ u) = u
    rw [h0, (X.Hom .src .tgt).map_id]
    exact SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X .src .tgt) (op ⦋0⦌)
      (PUnit.unit, u)
  have : HasLiftingProperty (SimplicialLeftMod.emptyModTo P₀) q := hP₀_cof q hq_rlpI
  let sqU : CommSq (SimplicialLeftMod.emptyModTo Q₁) (SimplicialLeftMod.emptyModTo P₀) q uMap :=
    ⟨(SimplicialLeftMod.emptyModTo_eq _).trans (SimplicialLeftMod.emptyModTo_eq _).symm⟩
  let uLift : P₀ ⟶ Q₁ := sqU.lift
  have huLift_comp : uLift ≫ q = uMap := sqU.fac_right
  have huMap_eq : uMap.hom = vertexPostcomp (C := (toEnrichedCat TwoObj.{u}).obj X) .src u :=
    (SimplicialLeftMod.sset_ext fun d m ↦ by
      simp only [NatTrans.comp_app]
      let uH := (SSet.unitHomEquiv (X.Hom .src .tgt)).symm u
      have hwl : (X.Hom .src .src ◁ uH).app d (m, PUnit.unit) = (m, uH.app d PUnit.unit) :=
        Prod.ext (SimplicialLeftMod.sset_app_eq (whiskerLeft_fst (X.Hom .src .src) uH) d _)
          (SimplicialLeftMod.sset_app_eq (whiskerLeft_snd (X.Hom .src .src) uH) d _)
      change (X.compHom .src .src .tgt).app d
          (m, (X.Hom .src .tgt).map (SimplexCategory.const d.unop ⦋0⦌ 0).op u) =
        (X.compHom .src .src .tgt).app d ((X.Hom .src .src ◁ uH).app d (m, PUnit.unit))
      rw [hwl, unitHomEquiv_symm_app (K := X.Hom .src .tgt) u d]; rfl).trans
      (vertexPostcomp_def (C := (toEnrichedCat TwoObj.{u}).obj X) .src u).symm
  have huMap_weq : WeakEquivalence uMap.hom := by
    rw [huMap_eq]
    exact weakEquivalence_vertexPostcomp_of_isIso_homMk
      (C := (toEnrichedCat TwoObj.{u}).obj X) .src hu
  have : WeakEquivalence q.hom := SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
    (SSet.rlp_monomorphisms ▸ (SimplicialLeftMod.mem_rlp_leftModI_iff q).1 hq_rlpI)
  have huLift_weq : WeakEquivalence uLift.hom := by
    have : WeakEquivalence (uLift.hom ≫ q.hom) := by
      change WeakEquivalence (uLift ≫ q).hom; rw [huLift_comp]; exact huMap_weq
    exact weakEquivalence_of_postcomp uLift.hom q.hom
  let facR := MorphismProperty.factorizationData (SimplicialLeftMod.leftModJ M).rlp.llp
    (SimplicialLeftMod.leftModJ M).rlp uLift
  let R₁ : SimplicialLeftMod M := facR.Z
  let j₁ : P₀ ⟶ R₁ := facR.i
  let p₁ : R₁ ⟶ Q₁ := facR.p
  have hj₁_llpJ : (SimplicialLeftMod.leftModJ M).rlp.llp j₁ := facR.hi
  have hj₁_anod : SSet.anodyneExtensions j₁.hom :=
    SimplicialLeftMod.anodyne_of_mem_llp_rlp_leftModJ hj₁_llpJ
  have hj₁_weq : WeakEquivalence j₁.hom :=
    (weakEquivalence_iff j₁.hom).2 (SSet.weakEquivalence_of_anodyneExtensions _ hj₁_anod)
  have hp₁_weq : WeakEquivalence p₁.hom := by
    have : WeakEquivalence (j₁.hom ≫ p₁.hom) := by
      change WeakEquivalence (j₁ ≫ p₁).hom; rw [facR.fac]; exact huLift_weq
    exact weakEquivalence_of_precomp j₁.hom p₁.hom
  have hp₁_rlpI : (SimplicialLeftMod.leftModI M).rlp p₁ := by
    rw [SimplicialLeftMod.mem_rlp_leftModI_iff]
    have hp₁_fib : SSet.modelCategoryQuillen.J.rlp p₁.hom :=
      (SimplicialLeftMod.mem_rlp_leftModJ_iff p₁).1 facR.hp
    have : Fibration p₁.hom := (fibration_iff _).2 (by
      rw [SSet.modelCategoryQuillen.fibrations_eq]; exact hp₁_fib)
    rw [← SSet.rlp_monomorphisms]
    exact SSet.modelCategoryQuillen.rlp_monomorphisms_of_fibration_weakEquivalence p₁.hom
  have hR₁_cof : SimplicialLeftMod.IsProjectiveCofibrant R₁ := by
    have hj₁_llpI : (SimplicialLeftMod.leftModI M).rlp.llp j₁ := fun _ _ r hr ↦
      hj₁_llpJ r ((SimplicialLeftMod.mem_rlp_leftModJ_iff r).2
        (rlp_J_of_rlp_I ((SimplicialLeftMod.mem_rlp_leftModI_iff r).1 hr)))
    have hcomp : SimplicialLeftMod.emptyModTo R₁ = SimplicialLeftMod.emptyModTo P₀ ≫ j₁ :=
      (SimplicialLeftMod.emptyModTo_eq (SimplicialLeftMod.emptyModTo P₀ ≫ j₁)).symm
    change (SimplicialLeftMod.leftModI M).rlp.llp (SimplicialLeftMod.emptyModTo R₁)
    rw [hcomp]
    exact (SimplicialLeftMod.leftModI M).rlp.llp.comp_mem _ _ hP₀_cof hj₁_llpI
  have hR₁_kan : SSet.KanComplex R₁.obj :=
    kanComplex_of_rlpJ p₁.hom ((SimplicialLeftMod.mem_rlp_leftModJ_iff p₁).1 facR.hp)
  have hpost_q (a b : TwoObj.{u}) : SSet.modelCategoryQuillen.I.rlp
      (SimplicialLeftMod.modHomPostcomp (twoObjChoose P₀ Q₁ a) (twoObjChooseHom (𝟙 P₀) q b)) := by
    cases a <;> cases b
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hP₀_cof (by
        rw [SimplicialLeftMod.mem_rlp_leftModI_iff]; exact SSet.modelCategoryQuillen.I.rlp.id_mem _)
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hP₀_cof hq_rlpI
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hQ₁_cof (by
        rw [SimplicialLeftMod.mem_rlp_leftModI_iff]; exact SSet.modelCategoryQuillen.I.rlp.id_mem _)
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hQ₁_cof hq_rlpI
  have hZ1_fst_rlp : (fixedObjI TwoObj.{u}).rlp (actionEndCatFst X q) := by
    rw [mem_rlp_fixedObjI_iff]
    intro a b
    exact rlp_I_of_isPullback (isPullback_actionEndCat X q a b) (hpost_q a b)
  have hZ1_snd_weq : fixedObjW TwoObj.{u} (actionEndCatSnd X q) := by
    intro a b
    have hact_weq : WeakEquivalence (actionModHom X q a b) := by
      cases a
      · have hiso : actionModHom X q .src b =
            eqToHom (by cases b <;> rfl) ≫
              (SimplicialLeftMod.modHomFreeUnitIso (twoObjChoose P₀ P₁ b)).inv := by
          cases b <;> (ext d f; apply SimplicialLeftMod.Hom.ext; ext n ⟨θ, m⟩; rfl)
        rw [hiso]
        exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
      · let Pb := twoObjChoose P₀ P₁ b
        have : SSet.KanComplex Pb.obj := by cases b <;> assumption
        have hpre_uLift : WeakEquivalence (SimplicialLeftMod.modHomPrecomp uLift Pb) := by
          have heq : SimplicialLeftMod.modHomPrecomp uLift Pb =
              SimplicialLeftMod.modHomPrecomp p₁ Pb ≫ SimplicialLeftMod.modHomPrecomp j₁ Pb := by
            ext d α; apply SimplicialLeftMod.Hom.ext; ext n ⟨θ, m⟩
            change α.hom.app n (θ, uLift.hom.app n m) = α.hom.app n (θ, (j₁ ≫ p₁).hom.app n m)
            rw [facR.fac]
          rw [heq]
          have : WeakEquivalence (SimplicialLeftMod.modHomPrecomp p₁ Pb) :=
            SimplicialLeftMod.weakEquivalence_modHomPrecomp_of_rlpI hR₁_cof hQ₁_cof hp₁_rlpI
          have hj_rlp : SSet.modelCategoryQuillen.I.rlp (SimplicialLeftMod.modHomPrecomp j₁ Pb) :=
            SimplicialLeftMod.rlp_I_modHomPrecomp_of_llpJ hj₁_llpJ
          have : WeakEquivalence (SimplicialLeftMod.modHomPrecomp j₁ Pb) :=
            SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
              (SSet.rlp_monomorphisms ▸ hj_rlp)
          infer_instance
        have hcomp_weq : WeakEquivalence (actionModHom X q .tgt b ≫
            SimplicialLeftMod.modHomPrecomp uLift Pb ≫
              (SimplicialLeftMod.modHomFreeUnitIso Pb).hom) := by
          have h1 : WeakEquivalence (vertexPrecomp (C := (toEnrichedCat TwoObj.{u}).obj X) u b) :=
            weakEquivalence_vertexPrecomp_of_isIso_homMk
              (C := (toEnrichedCat TwoObj.{u}).obj X) hu b
          have hu_d : ∀ d, q.hom.app d (uLift.hom.app d ((X.idHom .src).app d PUnit.unit)) =
              (X.Hom .src .tgt).map (SimplexCategory.const d.unop ⦋0⦌ 0).op u := fun d ↦
            (SimplicialLeftMod.sset_app_eq (congrArg SimplicialLeftMod.Hom.hom huLift_comp)
              d ((X.idHom .src).app d PUnit.unit)).trans
              (SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X .src .tgt) d
                (PUnit.unit, (X.Hom .src .tgt).map (SimplexCategory.const d.unop ⦋0⦌ 0).op u))
          have hcomp_eq_at : ∀ (c : TwoObj.{u}) (Pc : SimplicialLeftMod M)
              (hP : Pc = twoObjChoose P₀ P₁ c) (hobj : Pc.obj = X.Hom .src c),
              actionModHom X q .tgt c ≫ SimplicialLeftMod.modHomPrecomp uLift
                  (twoObjChoose P₀ P₁ c) ≫ (SimplicialLeftMod.modHomFreeUnitIso _).hom ≫
                eqToHom (hP ▸ hobj) =
              vertexPrecomp (C := (toEnrichedCat TwoObj.{u}).obj X) u c := by
            intro c Pc hP hobj; subst hP; cases c <;>
            · refine (SimplicialLeftMod.sset_ext fun d f ↦ ?_).trans
                (vertexPrecomp_def (C := (toEnrichedCat TwoObj.{u}).obj X) u _).symm
              simp only [NatTrans.comp_app, types_comp_apply]
              let uH := (SSet.unitHomEquiv (X.Hom .src .tgt)).symm u
              have hwr : (uH ▷ X.Hom .tgt _).app d (PUnit.unit, f) = (uH.app d PUnit.unit, f) :=
                Prod.ext (SimplicialLeftMod.sset_app_eq (whiskerRight_fst uH _) d _)
                  (SimplicialLeftMod.sset_app_eq (whiskerRight_snd uH _) d _)
              change (X.compHom .src .tgt _).app d
                  (q.hom.app d (uLift.hom.app d ((X.idHom .src).app d PUnit.unit)),
                    (X.Hom .tgt _).map (𝟙 d) f) =
                (X.compHom .src .tgt _).app d ((uH ▷ X.Hom .tgt _).app d (PUnit.unit, f))
              rw [hu_d d, (X.Hom .tgt _).map_id, hwr,
                unitHomEquiv_symm_app (K := X.Hom .src .tgt) u d]; rfl
          have hobj_b : Pb.obj = X.Hom .src b := by cases b <;> rfl
          have hEq := hcomp_eq_at b Pb rfl hobj_b
          have hWeqFull : WeakEquivalence (actionModHom X q .tgt b ≫
              SimplicialLeftMod.modHomPrecomp uLift Pb ≫
                (SimplicialLeftMod.modHomFreeUnitIso Pb).hom ≫ eqToHom hobj_b) :=
            hEq.symm ▸ h1
          have : WeakEquivalence (eqToHom hobj_b) :=
            SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
          have : WeakEquivalence ((actionModHom X q .tgt b ≫
              SimplicialLeftMod.modHomPrecomp uLift Pb ≫
                (SimplicialLeftMod.modHomFreeUnitIso Pb).hom) ≫ eqToHom hobj_b) := by
            simpa only [Category.assoc] using hWeqFull
          exact weakEquivalence_of_postcomp
            (actionModHom X q .tgt b ≫ SimplicialLeftMod.modHomPrecomp uLift Pb ≫
              (SimplicialLeftMod.modHomFreeUnitIso Pb).hom)
            (eqToHom hobj_b)
        have : WeakEquivalence (SimplicialLeftMod.modHomPrecomp uLift Pb ≫
            (SimplicialLeftMod.modHomFreeUnitIso Pb).hom) := by
          have : WeakEquivalence (SimplicialLeftMod.modHomFreeUnitIso Pb).hom :=
            SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
          infer_instance
        exact weakEquivalence_of_postcomp (actionModHom X q .tgt b)
          (SimplicialLeftMod.modHomPrecomp uLift Pb ≫ (SimplicialLeftMod.modHomFreeUnitIso Pb).hom)
    exact weakEquivalence_snd_of_isPullback_rlpI (isPullback_actionEndCat X q a b)
      (hpost_q a b) hact_weq
  have hpost_p1 (a b : TwoObj.{u}) : SSet.modelCategoryQuillen.I.rlp
      (SimplicialLeftMod.modHomPostcomp (twoObjChoose P₀ R₁ a) (twoObjChooseHom (𝟙 P₀) p₁ b)) := by
    cases a <;> cases b
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hP₀_cof (by
        rw [SimplicialLeftMod.mem_rlp_leftModI_iff]; exact SSet.modelCategoryQuillen.I.rlp.id_mem _)
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hP₀_cof hp₁_rlpI
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hR₁_cof (by
        rw [SimplicialLeftMod.mem_rlp_leftModI_iff]; exact SSet.modelCategoryQuillen.I.rlp.id_mem _)
    · exact SimplicialLeftMod.rlp_I_modHomPostcomp hR₁_cof hp₁_rlpI
  have hZ2_snd_rlp : (fixedObjI TwoObj.{u}).rlp (morphismEndCatSnd (𝟙 P₀) p₁) := by
    rw [mem_rlp_fixedObjI_iff]
    intro a b
    exact rlp_I_of_isPullback (isPullback_morphismEndCat (𝟙 P₀) p₁ a b).flip (hpost_p1 a b)
  have hZ2_fst_weq : fixedObjW TwoObj.{u} (morphismEndCatFst (𝟙 P₀) p₁) := by
    intro a b
    have hpre : WeakEquivalence
        (SimplicialLeftMod.modHomPrecomp (twoObjChooseHom (𝟙 P₀) p₁ a) (twoObjChoose P₀ Q₁ b)) := by
      cases a
      · exact SimplicialLeftMod.weakEquivalence_modHomPrecomp_of_rlpI hP₀_cof hP₀_cof (by
          rw [SimplicialLeftMod.mem_rlp_leftModI_iff]
          exact SSet.modelCategoryQuillen.I.rlp.id_mem _)
      · exact SimplicialLeftMod.weakEquivalence_modHomPrecomp_of_rlpI hR₁_cof hQ₁_cof hp₁_rlpI
    exact weakEquivalence_snd_of_isPullback_rlpI (isPullback_morphismEndCat (𝟙 P₀) p₁ a b).flip
      (hpost_p1 a b) hpre
  have hpre_j1 (a b : TwoObj.{u}) : SSet.modelCategoryQuillen.I.rlp
      (SimplicialLeftMod.modHomPrecomp (twoObjChooseHom (𝟙 P₀) j₁ a) (twoObjChoose P₀ R₁ b)) := by
    have : SSet.KanComplex (twoObjChoose P₀ R₁ b).obj := by cases b <;> assumption
    cases a
    · change SSet.modelCategoryQuillen.I.rlp
        (SimplicialLeftMod.modHomPrecomp (𝟙 P₀) (twoObjChoose P₀ R₁ b))
      rw [SimplicialLeftMod.modHomPrecomp_id]
      exact SSet.modelCategoryQuillen.I.rlp.id_mem _
    · exact SimplicialLeftMod.rlp_I_modHomPrecomp_of_llpJ hj₁_llpJ
  have hZ3_fst_rlp : (fixedObjI TwoObj.{u}).rlp (morphismEndCatFst (𝟙 P₀) j₁) := by
    rw [mem_rlp_fixedObjI_iff]
    intro a b
    exact rlp_I_of_isPullback (isPullback_morphismEndCat (𝟙 P₀) j₁ a b) (hpre_j1 a b)
  have hZ3_snd_weq : fixedObjW TwoObj.{u} (morphismEndCatSnd (𝟙 P₀) j₁) := by
    intro a b
    have hpost : WeakEquivalence (SimplicialLeftMod.modHomPostcomp (twoObjChoose P₀ P₀ a)
        (twoObjChooseHom (𝟙 P₀) j₁ b)) := by
      have hpost_j1 : WeakEquivalence (SimplicialLeftMod.modHomPostcomp P₀ j₁) := by
        have : WeakEquivalence (SimplicialLeftMod.modHomPostcomp P₀ j₁ ≫
            (SimplicialLeftMod.modHomFreeUnitIso R₁).hom) := by
          rw [SimplicialLeftMod.modHomFreeUnitIso_naturality j₁]
          have : WeakEquivalence (SimplicialLeftMod.modHomFreeUnitIso P₀).hom :=
            SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
          infer_instance
        have : WeakEquivalence (SimplicialLeftMod.modHomFreeUnitIso R₁).hom :=
          SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
        exact weakEquivalence_of_postcomp (SimplicialLeftMod.modHomPostcomp P₀ j₁)
          (SimplicialLeftMod.modHomFreeUnitIso R₁).hom
      have hpost_id : WeakEquivalence (SimplicialLeftMod.modHomPostcomp P₀ (𝟙 P₀)) := by
        rw [SimplicialLeftMod.modHomPostcomp_id]
        exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
      cases a <;> cases b
      · exact hpost_id
      · exact hpost_j1
      · exact hpost_id
      · exact hpost_j1
    exact weakEquivalence_snd_of_isPullback_rlpI (isPullback_morphismEndCat (𝟙 P₀) j₁ a b)
      (hpre_j1 a b) hpost
  have hEndQ_kan : SimplicialCategory.IsLocallyKan
      ((toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ Q₁)) :=
    ⟨fun a b ↦ by
      have : SSet.KanComplex (twoObjChoose P₀ Q₁ b).obj := by cases b <;> assumption
      cases a
      · exact kanComplex_modHom hP₀_cof
      · exact kanComplex_modHom hQ₁_cof⟩
  have hEndR_kan : SimplicialCategory.IsLocallyKan
      ((toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ R₁)) :=
    ⟨fun a b ↦ by
      have : SSet.KanComplex (twoObjChoose P₀ R₁ b).obj := by cases b <;> assumption
      cases a
      · exact kanComplex_modHom hP₀_cof
      · exact kanComplex_modHom hR₁_cof⟩
  exact ⟨⟨Q₁, q, hq_rlpI, hQ₁_cof, hQ₁_kan, uLift, R₁, j₁, p₁, facR.fac,
    hj₁_llpJ, hp₁_rlpI, hR₁_cof, hR₁_kan, hZ1_fst_rlp, hZ1_snd_weq, hZ2_snd_rlp, hZ2_fst_weq,
    hZ3_fst_rlp, hZ3_snd_weq, hEndQ_kan, hEndR_kan⟩, by
      rw [huLift_comp]; exact huMap_zero⟩

/-- **Rectification Theorem 1**: For any locally Kan `X : FixedObjCat TwoObj` with a homotopy
equivalence `u : (X.Hom .src .tgt) _⦋0⦌`, and any fixed-object cofibrant `H : FixedObjCat TwoObj`
with a fixed-object weak equivalence `w : H ⟶ X`, there exists a fixed-object weak equivalence
`ψ : H ⟶ dupCat (restrictSrc X)`. -/
theorem exists_fixedObjW_to_dup {X H : FixedObjCat.{u} TwoObj.{u}}
    [SimplicialCategory.IsLocallyKan ((toEnrichedCat TwoObj.{u}).obj X)]
    (u : (X.Hom .src .tgt) _⦋0⦌)
    (hu : IsIso
      (TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat TwoObj.{u}).obj X) u))
    (hH : (fixedObjI TwoObj.{u}).rlp.llp (discreteTo TwoObj.{u} H))
    (w : H ⟶ X) (hw : fixedObjW TwoObj.{u} w) :
    ∃ ψ : H ⟶ dupCat (restrictSrc X), fixedObjW TwoObj.{u} ψ := by
  obtain ⟨z, _⟩ := buildRectifyZigzag X u hu
  let P₀ := SimplicialLeftMod.freeUnit (restrictSrc X)
  have : HasLiftingProperty (discreteTo TwoObj.{u} H) (actionEndCatFst X z.q) :=
    hH _ z.hZ1_fst_rlp
  let sq1 : CommSq (discreteTo TwoObj.{u} _) (discreteTo TwoObj.{u} H) (actionEndCatFst X z.q) w :=
    ⟨(discreteTo_unique _ _ _).trans (discreteTo_unique _ _ _).symm⟩
  let w1 : H ⟶ actionEndCat X z.q := sq1.lift
  have hw1 : fixedObjW TwoObj.{u} w1 :=
    (fixedObjW TwoObj.{u}).of_postcomp w1 (actionEndCatFst X z.q)
      (rlp_fixedObjI_le_fixedObjW TwoObj.{u} _ z.hZ1_fst_rlp) (by rw [sq1.fac_right]; exact hw)
  let wQ : H ⟶ SimplicialLeftMod.endCat P₀ z.Q₁ := w1 ≫ actionEndCatSnd X z.q
  have hwQ : fixedObjW TwoObj.{u} wQ := (fixedObjW TwoObj.{u}).comp_mem _ _ hw1 z.hZ1_snd_weq
  have : HasLiftingProperty (discreteTo TwoObj.{u} H) (morphismEndCatSnd (𝟙 P₀) z.p₁) :=
    hH _ z.hZ2_snd_rlp
  let sq2 : CommSq (discreteTo TwoObj.{u} _) (discreteTo TwoObj.{u} H)
      (morphismEndCatSnd (𝟙 P₀) z.p₁) wQ :=
    ⟨(discreteTo_unique _ _ _).trans (discreteTo_unique _ _ _).symm⟩
  let w2 : H ⟶ morphismEndCat (𝟙 P₀) z.p₁ := sq2.lift
  have hw2 : fixedObjW TwoObj.{u} w2 :=
    (fixedObjW TwoObj.{u}).of_postcomp w2 (morphismEndCatSnd (𝟙 P₀) z.p₁)
      (rlp_fixedObjI_le_fixedObjW TwoObj.{u} _ z.hZ2_snd_rlp) (by rw [sq2.fac_right]; exact hwQ)
  let wR : H ⟶ SimplicialLeftMod.endCat P₀ z.R₁ := w2 ≫ morphismEndCatFst (𝟙 P₀) z.p₁
  have hwR : fixedObjW TwoObj.{u} wR := (fixedObjW TwoObj.{u}).comp_mem _ _ hw2 z.hZ2_fst_weq
  have : SimplicialCategory.IsLocallyKan
      ((toEnrichedCat TwoObj.{u}).obj (morphismEndCat (𝟙 P₀) z.j₁)) := by
    have : SimplicialCategory.IsLocallyKan ((toEnrichedCat PUnit.{u + 1}).obj (restrictSrc X)) :=
      ⟨fun _ _ ↦ SimplicialCategory.IsLocallyKan.kanComplex_sHom
        (C := (toEnrichedCat TwoObj.{u}).obj X) .src .src⟩
    have hP₀_kan : SimplicialCategory.IsLocallyKan
        ((toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ P₀)) :=
      ⟨fun a b ↦ by
        have : SSet.KanComplex ((dupCat (restrictSrc X)).Hom a b) :=
          (isLocallyKan_dupCat (restrictSrc X)).kanComplex_sHom a b
        let iso := SimplicialLeftMod.endCatFreeUnitIsoDup (restrictSrc X)
        let e : (SimplicialLeftMod.endCat P₀ P₀).Hom a b ⟶ (dupCat (restrictSrc X)).Hom a b :=
          iso.hom.map a b
        have : IsIso e := ⟨⟨iso.inv.map a b,
          congrArg (fun φ ↦ φ.map a b) iso.hom_inv_id,
          congrArg (fun φ ↦ φ.map a b) iso.inv_hom_id⟩⟩
        exact kanComplex_of_rlpJ e (SSet.modelCategoryQuillen.J.rlp.of_isIso e)⟩
    refine ⟨fun a b ↦ ?_⟩
    have : SSet.KanComplex ((SimplicialLeftMod.endCat P₀ P₀).Hom a b) :=
      hP₀_kan.kanComplex_sHom a b
    exact kanComplex_of_rlpJ ((morphismEndCatFst (𝟙 P₀) z.j₁).map a b)
      (rlp_J_of_rlp_I ((mem_rlp_fixedObjI_iff _ _).1 z.hZ3_fst_rlp a b))
  obtain ⟨w3, _, hw3⟩ := exists_lift_of_fixedObjW_fibrant hH
    (morphismEndCatSnd (𝟙 P₀) z.j₁) z.hZ3_snd_weq wR
  refine ⟨w3 ≫ morphismEndCatFst (𝟙 P₀) z.j₁ ≫
      (SimplicialLeftMod.endCatFreeUnitIsoDup (restrictSrc X)).hom, ?_⟩
  have hA := hw3 hwR
  have hB : fixedObjW TwoObj.{u} (morphismEndCatFst (𝟙 P₀) z.j₁) :=
    rlp_fixedObjI_le_fixedObjW TwoObj.{u} _ z.hZ3_fst_rlp
  have hC : fixedObjW TwoObj.{u} (SimplicialLeftMod.endCatFreeUnitIsoDup (restrictSrc X)).hom :=
    fun a b ↦ by
      let iso := SimplicialLeftMod.endCatFreeUnitIsoDup (restrictSrc X)
      have : IsIso (iso.hom.map a b) := ⟨⟨iso.inv.map a b,
        congrArg (fun φ ↦ φ.map a b) iso.hom_inv_id,
        congrArg (fun φ ↦ φ.map a b) iso.inv_hom_id⟩⟩
      exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  exact (fixedObjW TwoObj.{u}).comp_mem _ _ hA ((fixedObjW TwoObj.{u}).comp_mem _ _ hB hC)

/-- **Rectification Theorem 2**: Any fixed-object cofibrant `H : FixedObjCat TwoObj` with a
morphism `qH : H ⟶ codiscreteTwoObj` and a chosen vertex `w₀ : (H.Hom .src .tgt) _⦋0⦌` maps into
any locally Kan `X : FixedObjCat TwoObj` with a homotopy equivalence `u : (X.Hom .src .tgt) _⦋0⦌`
sending `homMk w₀` to `homMk u` in `SimplicialHomotopyCategory`. -/
theorem exists_fixedObjHom_from_cofibrantI {X H : FixedObjCat.{u} TwoObj.{u}}
    [SimplicialCategory.IsLocallyKan ((toEnrichedCat TwoObj.{u}).obj X)]
    (u : (X.Hom .src .tgt) _⦋0⦌)
    (hu : IsIso
      (TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat TwoObj.{u}).obj X) u))
    (hH : (fixedObjI TwoObj.{u}).rlp.llp (discreteTo TwoObj.{u} H))
    (qH : H ⟶ codiscreteTwoObj) (w₀ : (H.Hom .src .tgt) _⦋0⦌) :
    ∃ F : H ⟶ X,
      TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat TwoObj.{u}).obj X)
        ((F.map .src .tgt).app (op ⦋0⦌) w₀) =
      TauCeti.SimplicialHomotopyCategory.homMk (C := (toEnrichedCat TwoObj.{u}).obj X) u := by
  obtain ⟨z, hu_eq⟩ := buildRectifyZigzag X u hu
  let P₀ := SimplicialLeftMod.freeUnit (restrictSrc X)
  let base : H ⟶ SimplicialLeftMod.endCat P₀ P₀ :=
    qH ≫ codiscreteTwoObjToDup (restrictSrc X) ≫
      (SimplicialLeftMod.endCatFreeUnitIsoDup (restrictSrc X)).inv
  have : HasLiftingProperty (discreteTo TwoObj.{u} H) (morphismEndCatFst (𝟙 P₀) z.j₁) :=
    hH _ z.hZ3_fst_rlp
  let sq1 : CommSq (discreteTo TwoObj.{u} _) (discreteTo TwoObj.{u} H)
      (morphismEndCatFst (𝟙 P₀) z.j₁) base :=
    ⟨(discreteTo_unique _ _ _).trans (discreteTo_unique _ _ _).symm⟩
  let g3 : H ⟶ morphismEndCat (𝟙 P₀) z.j₁ := sq1.lift
  let gR : H ⟶ SimplicialLeftMod.endCat P₀ z.R₁ := g3 ≫ morphismEndCatSnd (𝟙 P₀) z.j₁
  have hgR_val : (gR.map .src .tgt).app (op ⦋0⦌) w₀ =
      (SimplicialLeftMod.modHomFreeUnitIso z.R₁).inv.app (op ⦋0⦌)
        (z.j₁.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)) := by
    let p := (g3.map .src .tgt).app (op ⦋0⦌) w₀
    have hp1 : p.1.1 = (base.map .src .tgt).app (op ⦋0⦌) w₀ :=
      SimplicialLeftMod.sset_app_eq
        (congrArg (fun φ : H ⟶ SimplicialLeftMod.endCat P₀ P₀ ↦ φ.map .src .tgt) sq1.fac_right)
        (op ⦋0⦌) w₀
    have hp2 : p.1.1 ≫ z.j₁ = p.1.2 := by
      have h : p.1.1 ≫ z.j₁ = SimplicialLeftMod.tensorSSetMap (𝟙 _) (𝟙 P₀) ≫ p.1.2 := p.2
      rw [SimplicialLeftMod.tensorSSetMap_id] at h
      exact h.trans (Category.id_comp _)
    change p.1.2 = _
    rw [← hp2, hp1]
    apply SimplicialLeftMod.Hom.ext; refine SimplicialLeftMod.sset_ext fun n ⟨θ, m⟩ ↦ ?_
    let θ' := (SSet.stdSimplex.objEquiv θ).op
    have hact := SimplicialLeftMod.hom_act_apply z.j₁ n m
      ((X.Hom .src .src).map θ' ((X.idHom .src).app (op ⦋0⦌) PUnit.unit))
    have hnat := SimplicialLeftMod.sset_nat_eq z.j₁.hom θ'
      ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)
    exact hact.trans (congrArg (fun w ↦ z.R₁.act.app n (m, w)) hnat)
  have : SimplicialCategory.IsLocallyKan
      ((toEnrichedCat TwoObj.{u}).obj (morphismEndCat (𝟙 P₀) z.p₁)) :=
    ⟨fun a b ↦ by
      have : SSet.KanComplex ((SimplicialLeftMod.endCat P₀ z.Q₁).Hom a b) :=
        z.hEndQ_kan.kanComplex_sHom a b
      exact kanComplex_of_rlpJ ((morphismEndCatSnd (𝟙 P₀) z.p₁).map a b)
        (rlp_J_of_rlp_I ((mem_rlp_fixedObjI_iff _ _).1 z.hZ2_snd_rlp a b))⟩
  obtain ⟨g2, hg2_ho, _⟩ := exists_lift_of_fixedObjW_fibrant hH
    (morphismEndCatFst (𝟙 P₀) z.p₁) z.hZ2_fst_weq gR
  let gQ : H ⟶ SimplicialLeftMod.endCat P₀ z.Q₁ := g2 ≫ morphismEndCatSnd (𝟙 P₀) z.p₁
  have hgQ_ho : TauCeti.SimplicialHomotopyCategory.homMk
      (C := (toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ z.Q₁))
      ((gQ.map .src .tgt).app (op ⦋0⦌) w₀) =
      TauCeti.SimplicialHomotopyCategory.homMk
        (C := (toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ z.Q₁))
        ((SimplicialLeftMod.modHomFreeUnitIso z.Q₁).inv.app (op ⦋0⦌)
          (z.uLift.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit))) := by
    have h1 := (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
      (C := (toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ z.R₁)) _ _).1
      (hg2_ho .src .tgt w₀)
    have h2 := eqvGen_edge_map (SimplicialLeftMod.modHomPostcomp P₀ z.p₁) h1
    have h_lhs : (((g2 ≫ morphismEndCatFst (𝟙 P₀) z.p₁).map .src .tgt).app (op ⦋0⦌) w₀) ≫ z.p₁ =
        (gQ.map .src .tgt).app (op ⦋0⦌) w₀ := by
      have h : (((g2 ≫ morphismEndCatFst (𝟙 P₀) z.p₁).map .src .tgt).app (op ⦋0⦌) w₀) ≫ z.p₁ =
          SimplicialLeftMod.tensorSSetMap (𝟙 _) (𝟙 P₀) ≫ (gQ.map .src .tgt).app (op ⦋0⦌) w₀ :=
        ((g2.map .src .tgt).app (op ⦋0⦌) w₀).2
      rw [SimplicialLeftMod.tensorSSetMap_id] at h
      exact h.trans (Category.id_comp _)
    have h_rhs : ((gR.map .src .tgt).app (op ⦋0⦌) w₀) ≫ z.p₁ =
        (SimplicialLeftMod.modHomFreeUnitIso z.Q₁).inv.app (op ⦋0⦌)
          (z.uLift.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)) := by
      rw [hgR_val]
      apply SimplicialLeftMod.Hom.ext; refine SimplicialLeftMod.sset_ext fun n ⟨θ, m⟩ ↦ ?_
      let θ' := (SSet.stdSimplex.objEquiv θ).op
      have hact := SimplicialLeftMod.hom_act_apply z.p₁ n m
        (z.R₁.obj.map θ' (z.j₁.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)))
      have hnat := SimplicialLeftMod.sset_nat_eq z.p₁.hom θ'
        (z.j₁.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit))
      have hcomp := congrArg (fun φ : P₀ ⟶ z.Q₁ ↦
        z.Q₁.act.app n (m, z.Q₁.obj.map θ' (φ.hom.app (op ⦋0⦌)
          ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)))) z.hjp
      change z.p₁.hom.app n (z.R₁.act.app n (m, z.R₁.obj.map θ'
          (z.j₁.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)))) = _
      rw [hact, hnat]
      exact hcomp
    refine (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
      (C := (toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ z.Q₁)) _ _).2 ?_
    rw [← h_lhs, ← h_rhs]
    exact h2
  have : SimplicialCategory.IsLocallyKan
      ((toEnrichedCat TwoObj.{u}).obj (actionEndCat X z.q)) :=
    ⟨fun a b ↦ by
      have : SSet.KanComplex (X.Hom a b) := SimplicialCategory.IsLocallyKan.kanComplex_sHom
        (C := (toEnrichedCat TwoObj.{u}).obj X) a b
      exact kanComplex_of_rlpJ ((actionEndCatFst X z.q).map a b)
        (rlp_J_of_rlp_I ((mem_rlp_fixedObjI_iff _ _).1 z.hZ1_fst_rlp a b))⟩
  obtain ⟨g1, hg1_ho, _⟩ := exists_lift_of_fixedObjW_fibrant hH
    (actionEndCatSnd X z.q) z.hZ1_snd_weq gQ
  refine ⟨g1 ≫ actionEndCatFst X z.q, ?_⟩
  have h1 := (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
    (C := (toEnrichedCat TwoObj.{u}).obj (SimplicialLeftMod.endCat P₀ z.Q₁)) _ _).1
    ((hg1_ho .src .tgt w₀).trans hgQ_ho)
  let evalF : SimplicialLeftMod.modHom P₀ z.Q₁ ⟶ X.Hom .src .tgt :=
    SimplicialLeftMod.modHomPostcomp P₀ z.q ≫
      (SimplicialLeftMod.modHomFreeUnitIso (leftModSrcTgt X)).hom
  have h2 := eqvGen_edge_map evalF h1
  have h_lhs : evalF.app (op ⦋0⦌) (((g1 ≫ actionEndCatSnd X z.q).map .src .tgt).app (op ⦋0⦌) w₀) =
      ((g1 ≫ actionEndCatFst X z.q).map .src .tgt).app (op ⦋0⦌) w₀ := by
    let p := (g1.map .src .tgt).app (op ⦋0⦌) w₀
    have hp : (actionModHom X z.q .src .tgt).app (op ⦋0⦌) p.1.1 = p.1.2 ≫ z.q := p.2
    have hp0 := SimplicialLeftMod.sset_app_eq (congrArg SimplicialLeftMod.Hom.hom hp) (op ⦋0⦌)
      (SimplicialLeftMod.stdId (op ⦋0⦌), (X.idHom .src).app (op ⦋0⦌) PUnit.unit)
    refine hp0.symm.trans ?_
    change (X.compHom .src .src .tgt).app (op ⦋0⦌)
        ((X.idHom .src).app (op ⦋0⦌) PUnit.unit, (X.Hom .src .tgt).map (𝟙 (op ⦋0⦌)) p.1.1) = p.1.1
    rw [(X.Hom .src .tgt).map_id]
    exact SimplicialLeftMod.sset_app_eq (idHom_whiskerRight_comp X .src .tgt) (op ⦋0⦌)
      (PUnit.unit, p.1.1)
  have h_rhs : evalF.app (op ⦋0⦌)
      ((SimplicialLeftMod.modHomFreeUnitIso z.Q₁).inv.app (op ⦋0⦌)
        (z.uLift.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit))) = u := by
    have hnat := SimplicialLeftMod.sset_app_eq (SimplicialLeftMod.modHomFreeUnitIso_naturality z.q)
      (op ⦋0⦌) ((SimplicialLeftMod.modHomFreeUnitIso z.Q₁).inv.app (op ⦋0⦌)
        (z.uLift.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit)))
    have hinv := SimplicialLeftMod.sset_app_eq (SimplicialLeftMod.modHomFreeUnitIso z.Q₁).inv_hom_id
      (op ⦋0⦌) (z.uLift.hom.app (op ⦋0⦌) ((X.idHom .src).app (op ⦋0⦌) PUnit.unit))
    exact hnat.trans ((congrArg (z.q.hom.app (op ⦋0⦌)) hinv).trans hu_eq)
  refine (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff
    (C := (toEnrichedCat TwoObj.{u}).obj X) _ _).2 (by rw [← h_lhs, ← h_rhs]; exact h2)
end MainRectification
end CategoryTheory.EnrichedCat.FixedObjCat
