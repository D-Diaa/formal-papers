module

public import PaperLib.Topology.CategoryTheory.EssentialEquiv

/-!
# Comma Weak Pullbacks and Morita Equivalence of Topological Groupoids

Establishes base change of topological full faithfulness, topological essential surjectivity, and
topological essential equivalences along comma weak fiber products `Comma L R`, and develops Morita
equivalence `CategoryTheory.IsMoritaEquivalent` for topological groupoids:

1. **Comma weak-pullback base change**: for topologically continuous functors `L : A ⥤ T` and
   `R : B ⥤ T` between topological groupoids, `Comma.fst L R` and `Comma.snd L R` are topologically
   continuous and satisfy full two-sided base change for `IsTopologicallyFullyFaithful`,
   `IsTopologicallyEssentiallySurjective`, and `IsTopologicalEssentialEquiv`.
2. **Morita equivalence relation**: `CategoryTheory.IsMoritaEquivalent` is reflexive, symmetric,
   and transitive (by pasting roofs via `Comma G₁ F₂` in the same universe).
3. **Coarse-space invariance and witnesses**: Morita equivalent topological groupoids have
   homeomorphic coarse spaces, showing `Discrete (WithTopology ℝ ⊥)` and `Discrete ℝ` are not
   Morita equivalent despite isomorphic underlying abstract groupoids, whereas
   `CechCoverGroupoid U` is Morita equivalent to `Discrete B` for every open cover `U`.

## Main declarations

* `CategoryTheory.Comma.isTopologicallyContinuous_fst`,
  `CategoryTheory.Comma.isTopologicallyContinuous_snd`,
  `CategoryTheory.Comma.isTopologicallyFullyFaithful_fst`,
  `CategoryTheory.Comma.isTopologicallyFullyFaithful_snd`,
  `CategoryTheory.Comma.isTopologicallyEssentiallySurjective_fst`,
  `CategoryTheory.Comma.isTopologicallyEssentiallySurjective_snd`,
  `CategoryTheory.Comma.isTopologicalEssentialEquiv_fst`,
  `CategoryTheory.Comma.isTopologicalEssentialEquiv_snd`.
* `CategoryTheory.IsMoritaEquivalent`, `CategoryTheory.isMoritaEquivalent_iff`,
  `CategoryTheory.IsMoritaEquivalent.refl`, `CategoryTheory.IsMoritaEquivalent.symm`,
  `CategoryTheory.IsMoritaEquivalent.trans`,
  `CategoryTheory.IsMoritaEquivalent.of_isTopologicalEssentialEquiv`,
  `CategoryTheory.IsMoritaEquivalent.nonempty_isomorphismClassesHomeomorph`,
  `CategoryTheory.not_isMoritaEquivalent_discrete_real_bot`,
  `CategoryTheory.CechCoverGroupoid.isMoritaEquivalent_discrete`.
-/

@[expose] public section

open CategoryTheory Function Topology

namespace CategoryTheory

private lemma total_eq_of_eqToHom_both {C : Type*} [Category C] {x x' y y' : C}
    (f : x ⟶ y) (hx : x' = x) (hy : y = y') :
    (⟨x', y', eqToHom hx ≫ f ≫ eqToHom hy⟩ : Quiver.Total C) = ⟨x, y, f⟩ := by
  subst hx hy; simp

private lemma total_eq_of_eqToHom_left {C : Type*} [Category C] {x x' y : C}
    (f : x ⟶ y) (hx : x' = x) :
    (⟨x', y, eqToHom hx ≫ f⟩ : Quiver.Total C) = ⟨x, y, f⟩ := by
  subst hx; simp

private lemma total_eq_of_eqToHom_right' {C : Type*} [Category C] {x y y' : C}
    (f : x ⟶ y) (hy : y = y') :
    (⟨x, y', f ≫ eqToHom hy⟩ : Quiver.Total C) = ⟨x, y, f⟩ := by
  subst hy; simp

private lemma map_eqToHom_total {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {b : Quiver.Total C} {x y : C} (hl : b.left = x) (hr : b.right = y)
    {t : F.obj x ⟶ F.obj y} (htot : F.toPrefunctor.mapTotal b = ⟨F.obj x, F.obj y, t⟩) :
    F.map (eqToHom hl.symm ≫ b.hom ≫ eqToHom hr) = t := by
  rcases b with ⟨u, v, f⟩
  dsimp only at hl hr htot
  subst hl hr
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eq_of_heq ((Quiver.Total.mk.injEq _ _ _ _ _ _).mp htot).2.2

namespace Comma

section Projections

variable {A B T : Type*} [Category A] [Category B] [Category T]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace (Quiver.Total T)]
  [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]

/-- The first projection `Comma.fst L R : Comma L R ⥤ A` is topologically continuous. -/
theorem isTopologicallyContinuous_fst (L : A ⥤ T) (R : B ⥤ T) :
    (Comma.fst L R).IsTopologicallyContinuous :=
  ⟨Comma.continuous_left, Comma.continuous_homLeft⟩

/-- The second projection `Comma.snd L R : Comma L R ⥤ B` is topologically continuous. -/
theorem isTopologicallyContinuous_snd (L : A ⥤ T) (R : B ⥤ T) :
    (Comma.snd L R).IsTopologicallyContinuous :=
  ⟨Comma.continuous_right, Comma.continuous_homRight⟩

end Projections

section BaseChange

variable {A B T : Type*} [Category A] [Category B] [Category T]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
  [TopologicalSpace (Quiver.Total A)] [TopologicalSpace (Quiver.Total B)]
  [TopologicalSpace (Quiver.Total T)]

/-- Base change of topological full faithfulness along `Comma.fst L R`: if `R` is topologically
fully faithful and `L` is topologically continuous into a topological groupoid `T`, then
`Comma.fst L R` is topologically fully faithful. -/
theorem isTopologicallyFullyFaithful_fst [IsGroupoid T] [TauCeti.IsTopologicalGroupoid T]
    {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicallyContinuous) (hR : R.IsTopologicallyFullyFaithful) :
    (Comma.fst L R).IsTopologicallyFullyFaithful := by
  refine ⟨isTopologicallyContinuous_fst L R, ?_⟩
  let P := Function.Pullback
    (Prod.map (Comma.fst L R).obj (Comma.fst L R).obj)
    (fun a : Quiver.Total A ↦ (a.left, a.right))
  let eR := hR.arrowPullbackHomeomorph
  have hX : Continuous (fun p : P ↦ p.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hX' : Continuous (fun p : P ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have ha : Continuous (fun p : P ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
  let tTot : P → Quiver.Total T := fun p ↦
    have hl : p.1.1.1.left = p.1.2.left := congrArg (_root_.Prod.fst : A × A → A) p.2
    have hr : p.1.1.2.left = p.1.2.right := congrArg (_root_.Prod.snd : A × A → A) p.2
    ⟨R.obj p.1.1.1.right, R.obj p.1.1.2.right,
      inv p.1.1.1.hom ≫ eqToHom (congrArg L.obj hl) ≫ L.map p.1.2.hom ≫
        eqToHom (congrArg L.obj hr.symm) ≫ p.1.1.2.hom⟩
  have htTot_cont : Continuous tTot := by
    have hinvX : Continuous fun p : P ↦
        (⟨R.obj p.1.1.1.right, L.obj p.1.1.1.left, inv p.1.1.1.hom⟩ : Quiver.Total T) :=
      ((TauCeti.IsTopologicalGroupoid.inverseHomeomorph T).continuous.comp
        (Comma.continuous_totalHom.comp hX)).congr fun p ↦ by
        simp only [Function.comp_apply, TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply]
    have hstep1 : Continuous fun p : P ↦
        (⟨R.obj p.1.1.1.right, L.obj p.1.2.right,
          inv p.1.1.1.hom ≫ eqToHom (congrArg L.obj (congrArg (_root_.Prod.fst : A × A → A) p.2)) ≫
            L.map p.1.2.hom⟩ : Quiver.Total T) :=
      (IsTopologicalCategory.continuous_comp.comp
        ((hinvX.prodMk (hL.continuous_mapTotal.comp ha)).subtype_mk
          fun p ↦ congrArg L.obj (congrArg (_root_.Prod.fst : A × A → A) p.2))).congr fun p ↦ by
        simp only [Function.comp_apply, Quiver.Total.comp_def]; rfl
    refine (IsTopologicalCategory.continuous_comp.comp
      ((hstep1.prodMk (Comma.continuous_totalHom.comp hX')).subtype_mk
        fun p ↦ congrArg L.obj (congrArg (_root_.Prod.snd : A × A → A) p.2).symm)).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, Quiver.Total.comp_def, tTot, Category.assoc]
  let qR : P → Function.Pullback (Prod.map R.obj R.obj)
      (fun t : Quiver.Total T ↦ (t.left, t.right)) := fun p ↦
    ⟨((p.1.1.1.right, p.1.1.2.right), tTot p), rfl⟩
  have hqR_cont : Continuous qR :=
    (((Comma.continuous_right.comp hX).prodMk (Comma.continuous_right.comp hX')).prodMk
      htTot_cont).subtype_mk _
  let bTot : P → Quiver.Total B := fun p ↦ eR.symm (qR p)
  have hbTot_cont : Continuous bTot := eR.symm.continuous.comp hqR_cont
  have hb_app : ∀ p : P, R.arrowPullbackMap (bTot p) = qR p := fun p ↦ eR.apply_symm_apply (qR p)
  have hb_l : ∀ p : P, (bTot p).left = p.1.1.1.right :=
    fun p ↦ congrArg (fun q ↦ q.1.1.1) (hb_app p)
  have hb_r : ∀ p : P, (bTot p).right = p.1.1.2.right :=
    fun p ↦ congrArg (fun q ↦ q.1.1.2) (hb_app p)
  have hb_R : ∀ p : P,
      R.map (eqToHom (hb_l p).symm ≫ (bTot p).hom ≫ eqToHom (hb_r p)) = (tTot p).hom :=
    fun p ↦ map_eqToHom_total R (hb_l p) (hb_r p) (congrArg (fun q ↦ q.1.2) (hb_app p))
  let invFn : P → Quiver.Total (Comma L R) := fun p ↦
    have hl : p.1.1.1.left = p.1.2.left := congrArg (_root_.Prod.fst : A × A → A) p.2
    have hr : p.1.1.2.left = p.1.2.right := congrArg (_root_.Prod.snd : A × A → A) p.2
    { left := p.1.1.1
      right := p.1.1.2
      hom :=
        { left := eqToHom hl ≫ p.1.2.hom ≫ eqToHom hr.symm
          right := eqToHom (hb_l p).symm ≫ (bTot p).hom ≫ eqToHom (hb_r p)
          w := by
            rw [hb_R p]
            dsimp only [tTot]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, IsIso.hom_inv_id_assoc] } }
  have hinv_cont : Continuous invFn := by
    refine Comma.continuous_total_iff.mpr ⟨hX, hX', ?_, ?_⟩
    · exact ha.congr fun p ↦ (total_eq_of_eqToHom_both p.1.2.hom
        (congrArg (_root_.Prod.fst : A × A → A) p.2)
        (congrArg (_root_.Prod.snd : A × A → A) p.2).symm).symm
    · exact hbTot_cont.congr fun p ↦
        (total_eq_of_eqToHom_both (bTot p).hom (hb_l p).symm (hb_r p)).symm
  let e : Quiver.Total (Comma L R) ≃ₜ P :=
    { toFun := (Comma.fst L R).arrowPullbackMap
      invFun := invFn
      left_inv f := by
        rcases f with ⟨X, X', m⟩
        refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
        apply CommaMorphism.ext
        · change eqToHom rfl ≫ m.left ≫ eqToHom rfl = m.left
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        · have : R.Faithful := hR.faithful
          apply R.map_injective
          dsimp only [invFn]
          rw [hb_R ((Comma.fst L R).arrowPullbackMap ⟨X, X', m⟩)]
          change inv X.hom ≫ eqToHom rfl ≫ L.map m.left ≫ eqToHom rfl ≫ X'.hom = R.map m.right
          simp only [eqToHom_refl, Category.id_comp]
          rw [m.w, IsIso.inv_hom_id_assoc]
      right_inv p := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        exact total_eq_of_eqToHom_both p.1.2.hom
          (congrArg (_root_.Prod.fst : A × A → A) p.2)
          (congrArg (_root_.Prod.snd : A × A → A) p.2).symm
      continuous_toFun :=
        (((Comma.continuous_source.prodMk Comma.continuous_target).prodMk
          Comma.continuous_homLeft).subtype_mk _)
      continuous_invFun := hinv_cont }
  exact e.isHomeomorph

/-- Symmetric base change of topological full faithfulness along `Comma.snd L R`: if `L` is
topologically fully faithful and `R` is topologically continuous into a topological groupoid `T`,
then `Comma.snd L R` is topologically fully faithful. -/
theorem isTopologicallyFullyFaithful_snd [IsGroupoid T] [TauCeti.IsTopologicalGroupoid T]
    {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicallyFullyFaithful) (hR : R.IsTopologicallyContinuous) :
    (Comma.snd L R).IsTopologicallyFullyFaithful := by
  refine ⟨isTopologicallyContinuous_snd L R, ?_⟩
  let P := Function.Pullback
    (Prod.map (Comma.snd L R).obj (Comma.snd L R).obj)
    (fun b : Quiver.Total B ↦ (b.left, b.right))
  let eL := hL.arrowPullbackHomeomorph
  have hX : Continuous (fun p : P ↦ p.1.1.1) :=
    continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
  have hX' : Continuous (fun p : P ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have hb : Continuous (fun p : P ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
  let tTot : P → Quiver.Total T := fun p ↦
    have hl : p.1.1.1.right = p.1.2.left := congrArg (_root_.Prod.fst : B × B → B) p.2
    have hr : p.1.1.2.right = p.1.2.right := congrArg (_root_.Prod.snd : B × B → B) p.2
    ⟨L.obj p.1.1.1.left, L.obj p.1.1.2.left,
      p.1.1.1.hom ≫ eqToHom (congrArg R.obj hl) ≫ R.map p.1.2.hom ≫
        eqToHom (congrArg R.obj hr.symm) ≫ inv p.1.1.2.hom⟩
  have htTot_cont : Continuous tTot := by
    have hinvX' : Continuous fun p : P ↦
        (⟨R.obj p.1.1.2.right, L.obj p.1.1.2.left, inv p.1.1.2.hom⟩ : Quiver.Total T) :=
      ((TauCeti.IsTopologicalGroupoid.inverseHomeomorph T).continuous.comp
        (Comma.continuous_totalHom.comp hX')).congr fun p ↦ by
        simp only [Function.comp_apply, TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply]
    have hstep1 : Continuous fun p : P ↦
        (⟨L.obj p.1.1.1.left, R.obj p.1.2.right,
          p.1.1.1.hom ≫ eqToHom (congrArg R.obj (congrArg (_root_.Prod.fst : B × B → B) p.2)) ≫
            R.map p.1.2.hom⟩ : Quiver.Total T) :=
      (IsTopologicalCategory.continuous_comp.comp
        (((Comma.continuous_totalHom.comp hX).prodMk (hR.continuous_mapTotal.comp hb)).subtype_mk
          fun p ↦ congrArg R.obj (congrArg (_root_.Prod.fst : B × B → B) p.2))).congr fun p ↦ by
        simp only [Function.comp_apply, Quiver.Total.comp_def]; rfl
    refine (IsTopologicalCategory.continuous_comp.comp
      ((hstep1.prodMk hinvX').subtype_mk
        fun p ↦ congrArg R.obj (congrArg (_root_.Prod.snd : B × B → B) p.2).symm)).congr
      fun p ↦ ?_
    simp only [Function.comp_apply, Quiver.Total.comp_def, tTot, Category.assoc]
  let qL : P → Function.Pullback (Prod.map L.obj L.obj)
      (fun t : Quiver.Total T ↦ (t.left, t.right)) := fun p ↦
    ⟨((p.1.1.1.left, p.1.1.2.left), tTot p), rfl⟩
  have hqL_cont : Continuous qL :=
    (((Comma.continuous_left.comp hX).prodMk (Comma.continuous_left.comp hX')).prodMk
      htTot_cont).subtype_mk _
  let aTot : P → Quiver.Total A := fun p ↦ eL.symm (qL p)
  have haTot_cont : Continuous aTot := eL.symm.continuous.comp hqL_cont
  have ha_app : ∀ p : P, L.arrowPullbackMap (aTot p) = qL p := fun p ↦ eL.apply_symm_apply (qL p)
  have ha_l : ∀ p : P, (aTot p).left = p.1.1.1.left :=
    fun p ↦ congrArg (fun q ↦ q.1.1.1) (ha_app p)
  have ha_r : ∀ p : P, (aTot p).right = p.1.1.2.left :=
    fun p ↦ congrArg (fun q ↦ q.1.1.2) (ha_app p)
  have ha_L : ∀ p : P,
      L.map (eqToHom (ha_l p).symm ≫ (aTot p).hom ≫ eqToHom (ha_r p)) = (tTot p).hom :=
    fun p ↦ map_eqToHom_total L (ha_l p) (ha_r p) (congrArg (fun q ↦ q.1.2) (ha_app p))
  let invFn : P → Quiver.Total (Comma L R) := fun p ↦
    have hl : p.1.1.1.right = p.1.2.left := congrArg (_root_.Prod.fst : B × B → B) p.2
    have hr : p.1.1.2.right = p.1.2.right := congrArg (_root_.Prod.snd : B × B → B) p.2
    { left := p.1.1.1
      right := p.1.1.2
      hom :=
        { left := eqToHom (ha_l p).symm ≫ (aTot p).hom ≫ eqToHom (ha_r p)
          right := eqToHom hl ≫ p.1.2.hom ≫ eqToHom hr.symm
          w := by
            rw [ha_L p]
            dsimp only [tTot]
            simp only [Functor.map_comp, eqToHom_map, Category.assoc, IsIso.inv_hom_id,
              Category.comp_id] } }
  have hinv_cont : Continuous invFn := by
    refine Comma.continuous_total_iff.mpr ⟨hX, hX', ?_, ?_⟩
    · exact haTot_cont.congr fun p ↦
        (total_eq_of_eqToHom_both (aTot p).hom (ha_l p).symm (ha_r p)).symm
    · exact hb.congr fun p ↦ (total_eq_of_eqToHom_both p.1.2.hom
        (congrArg (_root_.Prod.fst : B × B → B) p.2)
        (congrArg (_root_.Prod.snd : B × B → B) p.2).symm).symm
  let e : Quiver.Total (Comma L R) ≃ₜ P :=
    { toFun := (Comma.snd L R).arrowPullbackMap
      invFun := invFn
      left_inv f := by
        rcases f with ⟨X, X', m⟩
        refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
        apply CommaMorphism.ext
        · have : L.Faithful := hL.faithful
          apply L.map_injective
          dsimp only [invFn]
          rw [ha_L ((Comma.snd L R).arrowPullbackMap ⟨X, X', m⟩)]
          change X.hom ≫ eqToHom rfl ≫ R.map m.right ≫ eqToHom rfl ≫ inv X'.hom = L.map m.left
          simp only [eqToHom_refl, Category.id_comp]
          rw [← Category.assoc, ← m.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        · change eqToHom rfl ≫ m.right ≫ eqToHom rfl = m.right
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      right_inv p := by
        apply Subtype.ext
        refine Prod.ext rfl ?_
        exact total_eq_of_eqToHom_both p.1.2.hom
          (congrArg (_root_.Prod.fst : B × B → B) p.2)
          (congrArg (_root_.Prod.snd : B × B → B) p.2).symm
      continuous_toFun :=
        (((Comma.continuous_source.prodMk Comma.continuous_target).prodMk
          Comma.continuous_homRight).subtype_mk _)
      continuous_invFun := hinv_cont }
  exact e.isHomeomorph

/-- Base change of topological essential surjectivity along `Comma.fst L R`: if `R` is
topologically essentially surjective and `L` is topologically continuous into a topological
groupoid `T`, then `Comma.fst L R` is topologically essentially surjective. -/
theorem isTopologicallyEssentiallySurjective_fst [IsTopologicalCategory A]
    [IsGroupoid T] [TauCeti.IsTopologicalGroupoid T] {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicallyContinuous) (hR : R.IsTopologicallyEssentiallySurjective) :
    (Comma.fst L R).IsTopologicallyEssentiallySurjective := by
  refine ⟨isTopologicallyContinuous_fst L R, Comma.continuous_right, fun a₀ ↦ ?_⟩
  obtain ⟨V, hVo, hLa₀, σ, hσc, hσs⟩ := hR.2.2 (L.obj a₀)
  let U : Set A := L.obj ⁻¹' V
  have hUo : IsOpen U := hVo.preimage hL.continuous_obj
  let t : U → V := fun a ↦ ⟨L.obj a.1, a.2⟩
  have htc : Continuous t := (hL.continuous_obj.comp continuous_subtype_val).subtype_mk fun a ↦ a.2
  let X : U → Comma L R := fun a ↦
    { left := a.1
      right := (σ (t a)).left
      hom := eqToHom (hσs (t a)).symm ≫ inv (σ (t a)).hom }
  have hXc : Continuous X := by
    refine Comma.continuous_iff.mpr ⟨continuous_subtype_val, ?_,
      (Comma.continuous_left (L := R) (R := 𝟭 T)).comp (hσc.comp htc)⟩
    have hinv_cont : Continuous fun a : U ↦
        (⟨(σ (t a)).right, R.obj (σ (t a)).left, inv (σ (t a)).hom⟩ : Quiver.Total T) :=
      ((TauCeti.IsTopologicalGroupoid.inverseHomeomorph T).continuous.comp
        ((Comma.continuous_totalHom (L := R) (R := 𝟭 T)).comp (hσc.comp htc))).congr fun a ↦ by
        simp only [Function.comp_apply, TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply]; rfl
    exact hinv_cont.congr fun a ↦
      (total_eq_of_eqToHom_left (inv (σ (t a)).hom) (hσs (t a)).symm).symm
  refine ⟨U, hUo, hLa₀, fun a : U ↦ ⟨X a, a.1, 𝟙 a.1⟩, ?_, fun _ ↦ rfl⟩
  exact Comma.continuous_iff.mpr ⟨hXc, IsTopologicalCategory.continuous_unit.comp
    continuous_subtype_val, continuous_subtype_val⟩

/-- Symmetric base change of topological essential surjectivity along `Comma.snd L R`: if `L` is
topologically essentially surjective and `R` is topologically continuous, then `Comma.snd L R` is
topologically essentially surjective. -/
theorem isTopologicallyEssentiallySurjective_snd [IsTopologicalCategory B]
    {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicallyEssentiallySurjective) (hR : R.IsTopologicallyContinuous) :
    (Comma.snd L R).IsTopologicallyEssentiallySurjective := by
  refine ⟨isTopologicallyContinuous_snd L R, Comma.continuous_right, fun b₀ ↦ ?_⟩
  obtain ⟨V, hVo, hRb₀, σ, hσc, hσs⟩ := hL.2.2 (R.obj b₀)
  let U : Set B := R.obj ⁻¹' V
  have hUo : IsOpen U := hVo.preimage hR.continuous_obj
  let t : U → V := fun b ↦ ⟨R.obj b.1, b.2⟩
  have htc : Continuous t := (hR.continuous_obj.comp continuous_subtype_val).subtype_mk fun b ↦ b.2
  let X : U → Comma L R := fun b ↦
    { left := (σ (t b)).left
      right := b.1
      hom := (σ (t b)).hom ≫ eqToHom (hσs (t b)) }
  have hXc : Continuous X := by
    refine Comma.continuous_iff.mpr
      ⟨(Comma.continuous_left (L := L) (R := 𝟭 T)).comp (hσc.comp htc), ?_,
        continuous_subtype_val⟩
    exact ((Comma.continuous_totalHom (L := L) (R := 𝟭 T)).comp (hσc.comp htc)).congr fun b ↦
      (total_eq_of_eqToHom_right' (σ (t b)).hom (hσs (t b))).symm
  refine ⟨U, hUo, hRb₀, fun b : U ↦ ⟨X b, b.1, 𝟙 b.1⟩, ?_, fun _ ↦ rfl⟩
  exact Comma.continuous_iff.mpr ⟨hXc, IsTopologicalCategory.continuous_unit.comp
    continuous_subtype_val, continuous_subtype_val⟩

/-- Weak-pullback stability of topological essential equivalences on the left leg `Comma.fst L R`.
-/
theorem isTopologicalEssentialEquiv_fst [IsTopologicalCategory A]
    [IsGroupoid T] [TauCeti.IsTopologicalGroupoid T] {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicallyContinuous) (hR : R.IsTopologicalEssentialEquiv) :
    (Comma.fst L R).IsTopologicalEssentialEquiv :=
  ⟨isTopologicallyFullyFaithful_fst hL hR.1, isTopologicallyEssentiallySurjective_fst hL hR.2⟩

/-- Weak-pullback stability of topological essential equivalences on the right leg `Comma.snd L R`.
-/
theorem isTopologicalEssentialEquiv_snd [IsTopologicalCategory B]
    [IsGroupoid T] [TauCeti.IsTopologicalGroupoid T] {L : A ⥤ T} {R : B ⥤ T}
    (hL : L.IsTopologicalEssentialEquiv) (hR : R.IsTopologicallyContinuous) :
    (Comma.snd L R).IsTopologicalEssentialEquiv :=
  ⟨isTopologicallyFullyFaithful_snd hL.1 hR, isTopologicallyEssentiallySurjective_snd hL.2 hR⟩

end BaseChange

end Comma

section MoritaEquivalence

universe u

/-- Two small categories `C` and `D` in the same universe `u` (in particular, topological
groupoids) are Morita equivalent if there exists a small topological groupoid `E : Type u` together
with topological essential equivalences `C ← E → D`. -/
def IsMoritaEquivalent (C D : Type u) [SmallCategory C] [SmallCategory D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] : Prop :=
  ∃ (E : Type u) (_ : SmallCategory E) (_ : IsGroupoid E)
    (_ : TopologicalSpace E) (_ : TopologicalSpace (Quiver.Total E))
    (_ : TauCeti.IsTopologicalGroupoid E)
    (F : E ⥤ C) (G : E ⥤ D),
    F.IsTopologicalEssentialEquiv ∧ G.IsTopologicalEssentialEquiv

theorem isMoritaEquivalent_iff (C D : Type u) [SmallCategory C] [SmallCategory D]
    [TopologicalSpace C] [TopologicalSpace D]
    [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)] :
    IsMoritaEquivalent C D ↔
      ∃ (E : Type u) (_ : SmallCategory E) (_ : IsGroupoid E)
        (_ : TopologicalSpace E) (_ : TopologicalSpace (Quiver.Total E))
        (_ : TauCeti.IsTopologicalGroupoid E)
        (F : E ⥤ C) (G : E ⥤ D),
        F.IsTopologicalEssentialEquiv ∧ G.IsTopologicalEssentialEquiv :=
  Iff.rfl

namespace IsMoritaEquivalent

/-- Every topological groupoid is Morita equivalent to itself. -/
theorem refl (C : Type u) [SmallCategory C] [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [TauCeti.IsTopologicalGroupoid C] :
    IsMoritaEquivalent C C :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 𝟭 C, 𝟭 C,
    Functor.isTopologicalEssentialEquiv_id, Functor.isTopologicalEssentialEquiv_id⟩

variable {C D K : Type u} [SmallCategory C] [SmallCategory D] [SmallCategory K]
  [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace K]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
  [TopologicalSpace (Quiver.Total K)]

/-- Morita equivalence is symmetric. -/
theorem symm (h : IsMoritaEquivalent C D) : IsMoritaEquivalent D C := by
  rcases h with ⟨E, hcat, hgrp, htO, htA, htop, F, G, hF, hG⟩
  exact ⟨E, hcat, hgrp, htO, htA, htop, G, F, hG, hF⟩

/-- Any topological essential equivalence `F : C ⥤ D` out of a topological groupoid witnesses
`IsMoritaEquivalent C D`. -/
theorem of_isTopologicalEssentialEquiv [IsGroupoid C] [TauCeti.IsTopologicalGroupoid C]
    {F : C ⥤ D} (hF : F.IsTopologicalEssentialEquiv) : IsMoritaEquivalent C D :=
  ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 𝟭 C, F,
    Functor.isTopologicalEssentialEquiv_id, hF⟩

/-- Morita equivalence is transitive on topological groupoids, via the comma weak fiber product
`Comma G₁ F₂`. -/
theorem trans [IsTopologicalCategory C] [IsGroupoid D] [TauCeti.IsTopologicalGroupoid D]
    [IsTopologicalCategory K]
    (h₁ : IsMoritaEquivalent C D) (h₂ : IsMoritaEquivalent D K) :
    IsMoritaEquivalent C K := by
  rcases h₁ with ⟨E₁, _, _, _, _, _, F₁, G₁, hF₁, hG₁⟩
  rcases h₂ with ⟨E₂, _, _, _, _, _, F₂, G₂, hF₂, hG₂⟩
  have hfst : (Comma.fst G₁ F₂).IsTopologicalEssentialEquiv :=
    Comma.isTopologicalEssentialEquiv_fst hG₁.isTopologicallyContinuous hF₂
  have hsnd : (Comma.snd G₁ F₂).IsTopologicalEssentialEquiv :=
    Comma.isTopologicalEssentialEquiv_snd hG₁ hF₂.isTopologicallyContinuous
  exact ⟨Comma G₁ F₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Comma.fst G₁ F₂ ⋙ F₁, Comma.snd G₁ F₂ ⋙ G₂, hfst.comp hF₁, hsnd.comp hG₂⟩

/-- Morita equivalent topological groupoids have homeomorphic coarse spaces. -/
theorem nonempty_isomorphismClassesHomeomorph [IsGroupoid C] [IsGroupoid D]
    (h : IsMoritaEquivalent C D) :
    Nonempty (_root_.Quotient (isIsomorphicSetoid C) ≃ₜ
      _root_.Quotient (isIsomorphicSetoid D)) := by
  rcases h with ⟨E, _, _, _, _, _, F, G, hF, hG⟩
  exact ⟨hF.isomorphismClassesHomeomorph.symm.trans hG.isomorphismClassesHomeomorph⟩

end IsMoritaEquivalent

/-- `Discrete (WithTopology ℝ ⊥)` and `Discrete ℝ` are not Morita equivalent, even though their
underlying abstract groupoids are isomorphic. -/
theorem not_isMoritaEquivalent_discrete_real_bot :
    ¬ IsMoritaEquivalent (Discrete (WithTopology ℝ ⊥)) (Discrete ℝ) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_isomorphismClassesHomeomorph
  let eReal : WithTopology ℝ ⊥ ≃ₜ ℝ :=
    ((TauCeti.UnitGroupoid.isomorphismClassesHomeomorph (WithTopology ℝ ⊥)).symm.trans e).trans
      (TauCeti.UnitGroupoid.isomorphismClassesHomeomorph ℝ)
  have : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have hopen : IsOpen (eReal '' ({WithTopology.toTopology ⊥ (0 : ℝ)} : Set (WithTopology ℝ ⊥))) :=
    eReal.isOpenMap _ (isOpen_discrete _)
  have hsing : eReal '' ({WithTopology.toTopology ⊥ (0 : ℝ)} : Set (WithTopology ℝ ⊥)) =
      {eReal (WithTopology.toTopology ⊥ (0 : ℝ))} := Set.image_singleton
  rw [hsing] at hopen
  have hne : eReal (WithTopology.toTopology ⊥ (0 : ℝ)) ∉
      interior ({eReal (WithTopology.toTopology ⊥ (0 : ℝ))} : Set ℝ) := by
    rw [interior_singleton]
    exact Set.notMem_empty _
  exact hne (hopen.interior_eq.symm ▸ Set.mem_singleton _)

/-- For any open cover `U : ι → Opens B` indexed in the same universe as `B`, the Čech cover
groupoid `CechCoverGroupoid U` is Morita equivalent to the unit groupoid `Discrete B`. -/
theorem CechCoverGroupoid.isMoritaEquivalent_discrete {B : Type u} [TopologicalSpace B]
    {ι : Type u} {U : ι → TopologicalSpace.Opens B} (hU : TopologicalSpace.IsOpenCover U) :
    IsMoritaEquivalent (CechCoverGroupoid U) (Discrete B) :=
  IsMoritaEquivalent.of_isTopologicalEssentialEquiv
    (CechCoverGroupoid.isTopologicalEssentialEquiv_inducedFunctor hU)

end MoritaEquivalence

end CategoryTheory
