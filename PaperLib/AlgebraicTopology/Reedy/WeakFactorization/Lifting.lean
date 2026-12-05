module

public import PaperLib.AlgebraicTopology.Reedy.WeakFactorization.Basic
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Order.Zorn

/-!
# Reedy Inductive Lifting, Levelwise Containment, and Separation Witnesses

This module proves Zorn-inductive lifting for `(reedyLeft W₂ L, reedyRight W₁ R)` over lower sets
of object degrees, deduces latching/matching and levelwise containment for weak factorization
systems, and exhibits a domain-authentic `[Nontrivial]` separation witness on `Fin 2 ⥤ Type 0`.

## Main declarations
- `HomotopicalAlgebra.ReedyStructure.hasLiftingProperty_of_reedyLeft_of_reedyRight`: Zorn-inductive
  lifting of `reedyLeft W₂ L` against `reedyRight W₁ R`.
- `HomotopicalAlgebra.ReedyStructure.latchingObjMap_mem_of_reedyLeft`,
  `HomotopicalAlgebra.ReedyStructure.app_mem_of_reedyLeft`,
  `HomotopicalAlgebra.ReedyStructure.reedyLeft_le_functorCategory`,
  `HomotopicalAlgebra.ReedyStructure.matchingObjMap_mem_of_reedyRight`,
  `HomotopicalAlgebra.ReedyStructure.app_mem_of_reedyRight`,
  `HomotopicalAlgebra.ReedyStructure.reedyRight_le_functorCategory`: levelwise containment for Reedy
  weak factorization systems.
- `HomotopicalAlgebra.exists_fin_two_reedyLeft_and_not_reedyLeft`: concrete `[Nontrivial]` witness
  on `Fin 2 ⥤ Type 0` separating `reedyLeft` from levelwise monomorphisms.
-/

open CategoryTheory Limits

private lemma dite_pos_aux {α : Sort*} {p : Prop} [Decidable p] (hp : p) {a : p → α}
    {b : ¬ p → α} : dite p a b = a hp := dite_eq_left_of_eq_true (eq_true hp)

private lemma dite_neg_aux {α : Sort*} {p : Prop} [Decidable p] (hp : ¬ p) {a : p → α}
    {b : ¬ p → α} : dite p a b = b hp := dite_eq_right_of_eq_false (eq_false hp)

private lemma isLowerSet_insert_of_lt {α : Type*} [PartialOrder α] {S : Set α}
    (hS : IsLowerSet S) {d : α} (hd : ∀ b < d, b ∈ S) : IsLowerSet (insert d S) := fun _ b hab ha ↦
  (Set.mem_insert_iff.mp ha).elim
    (fun h ↦ (h ▸ hab).eq_or_lt.elim (fun e ↦ e ▸ Set.mem_insert _ S)
      fun l ↦ Set.mem_insert_of_mem _ (hd b l))
    fun haS ↦ Set.mem_insert_of_mem d (hS hab haS)

@[expose] public section

namespace HomotopicalAlgebra

universe v₁ u₁ v₂ u₂

/-! ### Reedy inductive lifting -/

namespace ReedyStructure
private structure PartialReedyLift
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {W₁ W₂ : MorphismProperty C}
    [W₁.IsMultiplicative] [W₂.IsMultiplicative] {α : Type*} [LinearOrder α] [OrderBot α]
    [SuccOrder α] [WellFoundedLT α]
    (r : ReedyStructure W₁ W₂ α)
    {A B X Y : C ⥤ D} (i : A ⟶ B) (p : X ⟶ Y) (f : A ⟶ X) (g : B ⟶ Y) where
  S : Set α
  lower : IsLowerSet S
  app {y : C} (hy : r.deg y ∈ S) : B.obj y ⟶ X.obj y
  fac_left {y : C} (hy : r.deg y ∈ S) : i.app y ≫ app hy = f.app y
  fac_right {y : C} (hy : r.deg y ∈ S) : app hy ≫ p.app y = g.app y
  nat {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hy₁ : r.deg y₁ ∈ S) (hy₂ : r.deg y₂ ∈ S) :
    B.map φ ≫ app hy₂ = app hy₁ ≫ X.map φ
section InductiveLifting
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
private local instance instPreorderPartialReedyLift (r : ReedyStructure W₁ W₂ α)
    {A B X Y : C ⥤ D} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y} :
    Preorder (PartialReedyLift r i p f g) where
  le P Q := ∃ h : P.S ⊆ Q.S, ∀ {y : C} (hy : r.deg y ∈ P.S), Q.app (h hy) = P.app hy
  le_refl _ := ⟨Set.Subset.rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ ↦ ⟨h₁.trans h₂, fun hy ↦ (e₂ (h₁ hy)).trans (e₁ hy)⟩

private noncomputable def chainBoundLift (r : ReedyStructure W₁ W₂ α)
    {A B X Y : C ⥤ D} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (c : Set (PartialReedyLift r i p f g)) (hc : IsChain (· ≤ ·) c) :
    PartialReedyLift r i p f g where
  S := ⋃ P ∈ c, P.S; lower := isLowerSet_iUnion₂ fun P _ ↦ P.lower
  app hy := (Set.mem_iUnion₂.mp hy).choose.app (Set.mem_iUnion₂.mp hy).choose_spec.choose_spec
  fac_left hy := (Set.mem_iUnion₂.mp hy).choose.fac_left _
  fac_right hy := (Set.mem_iUnion₂.mp hy).choose.fac_right _
  nat φ hy₁ hy₂ := by
    let hP₁ := (Set.mem_iUnion₂.mp hy₁).choose_spec
    let hP₂ := (Set.mem_iUnion₂.mp hy₂).choose_spec
    change B.map φ ≫ _ = _ ≫ X.map φ
    rcases hc.total hP₁.choose hP₂.choose with ⟨h12, e12⟩ | ⟨h21, e21⟩
    · rw [← e12 hP₁.choose_spec]; exact (Set.mem_iUnion₂.mp hy₂).choose.nat φ _ _
    · rw [← e21 hP₂.choose_spec]; exact (Set.mem_iUnion₂.mp hy₁).choose.nat φ _ _

private lemma le_chainBoundLift (r : ReedyStructure W₁ W₂ α)
    {A B X Y : C ⥤ D} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    {c : Set (PartialReedyLift r i p f g)} (hc : IsChain (· ≤ ·) c)
    {P : PartialReedyLift r i p f g} (hPc : P ∈ c) : P ≤ chainBoundLift r c hc := by
  refine ⟨Set.subset_biUnion_of_mem hPc, fun {y} hy ↦ ?_⟩
  let hmem : r.deg y ∈ ⋃ Q ∈ c, Q.S := Set.subset_biUnion_of_mem hPc hy
  let hQ := (Set.mem_iUnion₂.mp hmem).choose_spec
  change (Set.mem_iUnion₂.mp hmem).choose.app hQ.choose_spec = P.app hy
  exact (hc.total hPc hQ.choose).elim (fun ⟨_, ePQ⟩ ↦ ePQ hy) fun ⟨_, eQP⟩ ↦ (eQP _).symm

@[reducible] private noncomputable def extendLift (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {L R : MorphismProperty D} (hLR : ∀ {A₀ B₀ X₀ Y₀ : D} (i₀ : A₀ ⟶ B₀) (p₀ : X₀ ⟶ Y₀),
      L i₀ → R p₀ → HasLiftingProperty i₀ p₀)
    {A B X Y : C ⥤ D} {i : A ⟶ B} {p : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (hsq : f ≫ p = i ≫ g) (hi : reedyLeft W₂ L i) (hp : reedyRight W₁ R p)
    (P : PartialReedyLift r i p f g) {d : α} (hd_min : ∀ b < d, b ∈ P.S) :
    PartialReedyLift r i p f g := by
  classical
  have hS' : IsLowerSet (insert d P.S) := isLowerSet_insert_of_lt P.lower hd_min
  let topMap (x : C) (hx : r.deg x = d) : relativeLatchingObj W₂ i x ⟶ X.obj x :=
    pushout.desc (f.app x) (colimit.desc (latchingDiagram W₂ B x) ⟨X.obj x,
      { app := fun u ↦ P.app (hd_min _ (hx ▸ r.latching_deg_lt u)) ≫ X.map u.obj.hom
        naturality := fun _ _ k ↦ by
          dsimp; rw [Category.comp_id, ← Category.assoc, P.nat k.hom.left, Category.assoc,
            ← X.map_comp, Over.w k.hom] }⟩)
      (latchingObj_hom_ext _ _ _ fun u ↦ by
        simp only [ι_latchingMap_assoc, NatTrans.naturality, ι_latchingObjMap_assoc, colimit.ι_desc]
        dsimp; rw [← Category.assoc, P.fac_left])
  let botMap (x : C) (hx : r.deg x = d) : B.obj x ⟶ relativeMatchingObj W₁ p x :=
    pullback.lift (limit.lift (matchingDiagram W₁ X x) ⟨B.obj x,
      { app := fun v ↦ B.map v.obj.hom ≫ P.app (hd_min _ (hx ▸ r.matching_deg_lt v))
        naturality := fun _ _ k ↦ by
          dsimp; rw [Category.id_comp, Category.assoc, ← P.nat k.hom.right, ← B.map_comp_assoc,
            Under.w k.hom] }⟩) (g.app x)
      (matchingObj_hom_ext _ _ _ fun v ↦ by
        simp only [Category.assoc, matchingObjMap_π, limit.lift_π_assoc, matchingMap_π]
        dsimp; rw [P.fac_right, g.naturality])
  have hcommAt (x : C) (hx : r.deg x = d) :
      CommSq (topMap x hx) (relativeLatchingMap W₂ i x) (relativeMatchingMap W₁ p x)
        (botMap x hx) := ⟨by
    apply relativeLatchingObj_hom_ext <;> apply relativeMatchingObj_hom_ext
    · refine matchingObj_hom_ext _ _ _ fun v ↦ ?_; dsimp only [topMap, botMap]
      simp only [Category.assoc]; rw [pushout.inl_desc_assoc, relativeMatchingMap_fst_assoc,
        matchingMap_π, inl_relativeLatchingMap_assoc, pullback.lift_fst_assoc, limit.lift_π]
      dsimp; rw [← i.naturality_assoc, P.fac_left, f.naturality]
    · dsimp only [topMap, botMap]; simp only [Category.assoc]
      rw [pushout.inl_desc_assoc, relativeMatchingMap_snd, inl_relativeLatchingMap_assoc,
        pullback.lift_snd]; exact congr_app hsq x
    · refine latchingObj_hom_ext _ _ _ fun u ↦ matchingObj_hom_ext _ _ _ fun v ↦ ?_
      dsimp only [topMap, botMap]; simp only [Category.assoc]
      rw [pushout.inr_desc_assoc, colimit.ι_desc_assoc, relativeMatchingMap_fst_assoc,
        matchingMap_π, inr_relativeLatchingMap_assoc, ι_latchingMap_assoc,
        pullback.lift_fst_assoc, limit.lift_π]
      dsimp; rw [Category.assoc, ← X.map_comp, ← B.map_comp_assoc, P.nat (u.obj.hom ≫ v.obj.hom)]
    · refine latchingObj_hom_ext _ _ _ fun u ↦ ?_; dsimp only [topMap, botMap]
      simp only [Category.assoc]; rw [pushout.inr_desc_assoc, colimit.ι_desc_assoc,
        relativeMatchingMap_snd, inr_relativeLatchingMap_assoc, ι_latchingMap_assoc,
        pullback.lift_snd]
      dsimp; rw [Category.assoc, p.naturality, ← Category.assoc, P.fac_right, g.naturality]⟩
  let liftAt (x : C) (hx : r.deg x = d) : B.obj x ⟶ X.obj x :=
    have := hLR _ _ (hi x) (hp x); (hcommAt x hx).lift
  let app' {y : C} (hy : r.deg y ∈ insert d P.S) : B.obj y ⟶ X.obj y :=
    if hyS : r.deg y ∈ P.S then P.app hyS
    else liftAt y ((Set.mem_insert_iff.mp hy).resolve_right hyS)
  have hnat₁ {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hφ : W₁ φ)
      (hy₁ : r.deg y₁ ∈ insert d P.S) (hy₂ : r.deg y₂ ∈ insert d P.S) :
      B.map φ ≫ app' hy₂ = app' hy₁ ≫ X.map φ := by
    by_cases hid : MorphismProperty.identities C φ
    · obtain ⟨_⟩ := hid; simp
    · have hlt : r.deg y₂ < r.deg y₁ := r.lt₁ φ hφ hid
      by_cases hy₁S : r.deg y₁ ∈ P.S
      · dsimp only [app']; rw [dite_pos_aux hy₁S, dite_pos_aux (P.lower hlt.le hy₁S)]
        exact P.nat φ hy₁S _
      · have hyd : r.deg y₁ = d := (Set.mem_insert_iff.mp hy₁).resolve_right hy₁S
        dsimp only [app']; rw [dite_neg_aux hy₁S, dite_pos_aux (hd_min _ (hyd ▸ hlt))]
        have := hLR _ _ (hi y₁) (hp y₁)
        let v : MatchingCategory W₁ y₁ := ⟨Under.mk φ, hφ, hid⟩
        have h := congrArg (fun k ↦ k ≫ pullback.fst _ _ ≫ limit.π _ v) (hcommAt y₁ hyd).fac_right
        dsimp only [botMap] at h
        rw [Category.assoc, relativeMatchingMap_fst_assoc, matchingMap_π, pullback.lift_fst_assoc,
          limit.lift_π] at h; exact h.symm
  have hnat₂ {y₁ y₂ : C} (φ : y₁ ⟶ y₂) (hφ : W₂ φ)
      (hy₁ : r.deg y₁ ∈ insert d P.S) (hy₂ : r.deg y₂ ∈ insert d P.S) :
      B.map φ ≫ app' hy₂ = app' hy₁ ≫ X.map φ := by
    by_cases hid : MorphismProperty.identities C φ
    · obtain ⟨_⟩ := hid; simp
    · have hlt : r.deg y₁ < r.deg y₂ := r.lt₂ φ hφ hid
      by_cases hy₂S : r.deg y₂ ∈ P.S
      · dsimp only [app']; rw [dite_pos_aux (P.lower hlt.le hy₂S), dite_pos_aux hy₂S]
        exact P.nat φ _ hy₂S
      · have hyd : r.deg y₂ = d := (Set.mem_insert_iff.mp hy₂).resolve_right hy₂S
        have hlt_d : r.deg y₁ < d := hyd ▸ hlt
        dsimp only [app']; rw [dite_pos_aux (hd_min _ hlt_d), dite_neg_aux hy₂S]
        have := hLR _ _ (hi y₂) (hp y₂)
        let u : LatchingCategory W₂ y₂ := ⟨Over.mk φ, hφ, hid⟩
        have h := congrArg (fun k ↦ colimit.ι _ u ≫ pushout.inr _ _ ≫ k) (hcommAt y₂ hyd).fac_left
        dsimp only [topMap] at h
        rwa [inr_relativeLatchingMap_assoc, ι_latchingMap_assoc, pushout.inr_desc,
          colimit.ι_desc] at h
  refine { S := insert d P.S, lower := hS', app := app', fac_left := ?_, fac_right := ?_,
           nat := fun φ hy₁ hy₂ ↦ ?_ }
  · intro y hy; dsimp only [app']; split_ifs with hyS
    · exact P.fac_left hyS
    · have := hLR _ _ (hi y) (hp y)
      have h := congrArg (pushout.inl _ _ ≫ ·)
        (hcommAt y ((Set.mem_insert_iff.mp hy).resolve_right hyS)).fac_left
      dsimp only [topMap] at h; rwa [inl_relativeLatchingMap_assoc, pushout.inl_desc] at h
  · intro y hy; dsimp only [app']; split_ifs with hyS
    · exact P.fac_right hyS
    · have := hLR _ _ (hi y) (hp y)
      have h := congrArg (· ≫ pullback.snd _ _)
        (hcommAt y ((Set.mem_insert_iff.mp hy).resolve_right hyS)).fac_right
      dsimp only [botMap] at h
      rwa [Category.assoc, relativeMatchingMap_snd, pullback.lift_snd] at h
  · let fac := r.mapFactorizationData φ
    have hw : r.deg fac.Z ∈ insert d P.S := hS' (r.le₁ fac.i fac.hi) hy₁
    rw [← fac.fac, B.map_comp, X.map_comp, Category.assoc, hnat₂ fac.p fac.hp hw hy₂,
      ← Category.assoc, hnat₁ fac.i fac.hi hy₁ hw, Category.assoc]

/-- Reedy inductive lifting: if every morphism in `L` has the left lifting property against every
morphism in `R` in `D`, then on `C ⥤ D` every morphism in `reedyLeft W₂ L` has the left lifting
property against every morphism in `reedyRight W₁ R`. -/
theorem hasLiftingProperty_of_reedyLeft_of_reedyRight (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPullbacks D]
    {L R : MorphismProperty D} (hLR : ∀ {A₀ B₀ X₀ Y₀ : D} (i₀ : A₀ ⟶ B₀) (p₀ : X₀ ⟶ Y₀),
      L i₀ → R p₀ → HasLiftingProperty i₀ p₀)
    {A B X Y : C ⥤ D} {i : A ⟶ B} {p : X ⟶ Y} (hi : reedyLeft W₂ L i) (hp : reedyRight W₁ R p) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    classical
    obtain ⟨M, hM⟩ := zorn_le (α := PartialReedyLift r i p f g) fun c hc ↦
      ⟨chainBoundLift r c hc, fun P hPc ↦ le_chainBoundLift r hc hPc⟩
    have hM_univ : M.S = Set.univ := by
      by_contra hne
      obtain ⟨d, hd_not, hd_not_lt⟩ := wellFounded_lt.has_min M.Sᶜ (Set.nonempty_compl.mpr hne)
      let M' := extendLift r hLR sq.w hi hp M fun b hb ↦ by_contra fun hb_n ↦ hd_not_lt b hb_n hb
      have hMM' : M ≤ M' := ⟨Set.subset_insert d M.S, fun hy ↦ by
        dsimp only [M', extendLift]; exact dite_pos_aux hy⟩
      exact hd_not ((hM hMM').1 (Set.mem_insert d M.S))
    have hmem (x : C) : r.deg x ∈ M.S := hM_univ ▸ Set.mem_univ _
    exact ⟨⟨⟨{ app := fun x ↦ M.app (hmem x), naturality := fun _ _ φ ↦ M.nat φ _ _ },
      by ext x; exact M.fac_left (hmem x), by ext x; exact M.fac_right (hmem x)⟩⟩⟩
end InductiveLifting

/-! ### Levelwise containment for Reedy weak factorization systems -/
section LevelwiseContainment
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {W₁ W₂ : MorphismProperty C} [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]

/-- For a weak factorization system `(L, R)` on `D` with terminal object, pushouts, pullbacks, and
latching colimits, `reedyLeft W₂ L i` implies `L (latchingObjMap W₂ i x)`. -/
theorem latchingObjMap_mem_of_reedyLeft (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [HasPullbacks D] [HasTerminal D] {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {A B : C ⥤ D} {i : A ⟶ B} (hi : reedyLeft W₂ L i) (x : C) : L (latchingObjMap W₂ i x) := by
  let J := LatchingCategory W₂ x
  have : ∀ u : J, HasColimitsOfShape (LatchingCategory (⊤ : MorphismProperty J) u) D :=
    fun u ↦ r.hasColimitsOfShape_iteratedLatching u
  have : ∀ u : J, HasLimitsOfShape (MatchingCategory (MorphismProperty.identities J) u) D :=
    hasLimitsOfShape_matchingCategory_identities
  have : L.RespectsIso := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  have : R.RespectsIso := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  let iJ := Functor.whiskerLeft (latchingProj W₂ x) i
  have hiJ : reedyLeft (⊤ : MorphismProperty J) L iJ := fun u ↦
    (L.arrow_mk_iso_iff (r.relativeLatchingArrowIsoIterated i u)).mpr (hi u.obj.left)
  rw [← MorphismProperty.llp_eq_of_wfs L R]; intro U V q hq
  let qJ := (Functor.const J).map q
  have hqJ : reedyRight (MorphismProperty.identities J) R qJ := by
    rw [reedyRight_identities_eq]; exact fun _ ↦ hq
  have :=
    (r.latchingDirectStructure x).toReedyStructure.hasLiftingProperty_of_reedyLeft_of_reedyRight
      (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hiJ hqJ
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fJ : latchingDiagram W₂ A x ⟶ (Functor.const J).obj U :=
    { app := fun u ↦ colimit.ι (latchingDiagram W₂ A x) u ≫ f
      naturality := fun _ _ k ↦ (colimit.w_assoc _ k f).trans (Category.comp_id _).symm }
  let gJ : latchingDiagram W₂ B x ⟶ (Functor.const J).obj V :=
    { app := fun u ↦ colimit.ι (latchingDiagram W₂ B x) u ≫ g
      naturality := fun _ _ k ↦ (colimit.w_assoc _ k g).trans (Category.comp_id _).symm }
  have hsqJ : CommSq fJ iJ qJ gJ := ⟨by
    ext u; dsimp [fJ, gJ, iJ, qJ]; rw [Category.assoc, sq.w, ← ι_latchingObjMap_assoc]⟩
  exact ⟨⟨⟨colimit.desc (latchingDiagram W₂ B x) ⟨U, hsqJ.lift⟩,
    latchingObj_hom_ext _ _ _ fun u ↦ by
      rw [ι_latchingObjMap_assoc, colimit.ι_desc]; exact congr_app hsqJ.fac_left u,
    latchingObj_hom_ext _ _ _ fun u ↦ by
      rw [colimit.ι_desc_assoc]; exact congr_app hsqJ.fac_right u⟩⟩⟩

/-- When `(L, R)` is a weak factorization system on `D` and `D` has a terminal object, pushouts,
pullbacks, and latching colimits, every `i` in `reedyLeft W₂ L` has `i.app x ∈ L`. -/
theorem app_mem_of_reedyLeft (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [HasPullbacks D] [HasTerminal D] {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {A B : C ⥤ D} {i : A ⟶ B} (hi : reedyLeft W₂ L i) (x : C) : L (i.app x) := by
  have : L.IsMultiplicative := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  have : L.IsStableUnderCobaseChange := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  rw [← inl_relativeLatchingMap W₂ i x]; exact L.comp_mem _ _
    (L.pushout_inl _ _ (r.latchingObjMap_mem_of_reedyLeft (R := R) hi x)) (hi x)

/-- Under the hypotheses of `app_mem_of_reedyLeft`, `reedyLeft W₂ L ≤ L.functorCategory C`. -/
theorem reedyLeft_le_functorCategory (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasColimitsOfShape (LatchingCategory W₂ x) D] [HasPushouts D]
    [HasPullbacks D] [HasTerminal D] (L R : MorphismProperty D) [L.IsWeakFactorizationSystem R] :
    reedyLeft W₂ L ≤ L.functorCategory C := fun _ _ _ hi x ↦ r.app_mem_of_reedyLeft (R := R) hi x

/-- For a weak factorization system `(L, R)` on `D` with initial object, pushouts, pullbacks, and
matching limits, `reedyRight W₁ R p` implies `R (matchingObjMap W₁ p x)`. -/
theorem matchingObjMap_mem_of_reedyRight (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPushouts D]
    [HasPullbacks D] [HasInitial D] {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {X Y : C ⥤ D} {p : X ⟶ Y} (hp : reedyRight W₁ R p) (x : C) : R (matchingObjMap W₁ p x) := by
  let J := MatchingCategory W₁ x
  have : ∀ v : J, HasLimitsOfShape (MatchingCategory (⊤ : MorphismProperty J) v) D :=
    fun v ↦ r.hasLimitsOfShape_iteratedMatching v
  have : ∀ v : J, HasColimitsOfShape (LatchingCategory (MorphismProperty.identities J) v) D :=
    hasColimitsOfShape_latchingCategory_identities
  have : L.RespectsIso := MorphismProperty.llp_eq_of_wfs L R ▸ inferInstance
  have : R.RespectsIso := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  let pJ := Functor.whiskerLeft (matchingProj W₁ x) p
  have hpJ : reedyRight (⊤ : MorphismProperty J) R pJ := fun v ↦
    (R.arrow_mk_iso_iff (r.relativeMatchingArrowIsoIterated p v)).mpr (hp v.obj.right)
  rw [← MorphismProperty.rlp_eq_of_wfs L R]; intro U V j hj
  let jJ := (Functor.const J).map j
  have hjJ : reedyLeft (MorphismProperty.identities J) L jJ := by
    rw [reedyLeft_identities_eq]; exact fun _ ↦ hj
  have :=
    (r.matchingInverseStructure x).toReedyStructure.hasLiftingProperty_of_reedyLeft_of_reedyRight
      (fun i₀ p₀ ↦ MorphismProperty.hasLiftingProperty_of_wfs i₀ p₀) hjJ hpJ
  refine ⟨fun {f g} sq ↦ ?_⟩
  let fJ : (Functor.const J).obj U ⟶ matchingDiagram W₁ X x :=
    { app := fun v ↦ f ≫ limit.π (matchingDiagram W₁ X x) v
      naturality := fun _ _ k ↦ (Category.id_comp _).trans (by rw [Category.assoc, limit.w]) }
  let gJ : (Functor.const J).obj V ⟶ matchingDiagram W₁ Y x :=
    { app := fun v ↦ g ≫ limit.π (matchingDiagram W₁ Y x) v
      naturality := fun _ _ k ↦ (Category.id_comp _).trans (by rw [Category.assoc, limit.w]) }
  have hsqJ : CommSq fJ jJ pJ gJ := ⟨by
    ext v; dsimp [fJ, gJ, jJ, pJ]
    rw [Category.assoc, ← matchingObjMap_π, ← Category.assoc, sq.w, Category.assoc]⟩
  exact ⟨⟨⟨limit.lift (matchingDiagram W₁ X x) ⟨V, hsqJ.lift⟩,
    matchingObj_hom_ext _ _ _ fun v ↦ by
      rw [Category.assoc, limit.lift_π]; exact congr_app hsqJ.fac_left v,
    matchingObj_hom_ext _ _ _ fun v ↦ by
      rw [Category.assoc, matchingObjMap_π, ← Category.assoc, limit.lift_π]
      exact congr_app hsqJ.fac_right v⟩⟩⟩

/-- When `(L, R)` is a weak factorization system on `D` and `D` has an initial object, pushouts,
pullbacks, and matching limits, every `p` in `reedyRight W₁ R` has `p.app x ∈ R`. -/
theorem app_mem_of_reedyRight (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPushouts D]
    [HasPullbacks D] [HasInitial D] {L R : MorphismProperty D} [L.IsWeakFactorizationSystem R]
    {X Y : C ⥤ D} {p : X ⟶ Y} (hp : reedyRight W₁ R p) (x : C) : R (p.app x) := by
  have : R.IsMultiplicative := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  have : R.IsStableUnderBaseChange := MorphismProperty.rlp_eq_of_wfs L R ▸ inferInstance
  rw [← relativeMatchingMap_snd W₁ p x]; exact R.comp_mem _ _ (hp x)
    (R.pullback_snd _ _ (r.matchingObjMap_mem_of_reedyRight (L := L) hp x))

/-- Under the hypotheses of `app_mem_of_reedyRight`, `reedyRight W₁ R ≤ R.functorCategory C`. -/
theorem reedyRight_le_functorCategory (r : ReedyStructure W₁ W₂ α)
    [∀ x : C, HasLimitsOfShape (MatchingCategory W₁ x) D] [HasPushouts D]
    [HasPullbacks D] [HasInitial D] (L R : MorphismProperty D) [L.IsWeakFactorizationSystem R] :
    reedyRight W₁ R ≤ R.functorCategory C := fun _ _ _ hp x ↦ r.app_mem_of_reedyRight (L := L) hp x
end LevelwiseContainment
end ReedyStructure

/-! ### `[Nontrivial]` separation witness on `Fin 2 ⥤ Type 0` -/

/-- Domain-authentic `[Nontrivial]` witness on `Fin 2 ⥤ Type 0` for `(identities (Fin 2), ⊤)` and
`L = MorphismProperty.monomorphisms (Type 0)` separating `reedyLeft` from levelwise `L`. -/
theorem exists_fin_two_reedyLeft_and_not_reedyLeft :
    Nontrivial (Fin 2 ⥤ Type 0) ∧
      (∃ (A B : Fin 2 ⥤ Type 0) (i : A ⟶ B),
        reedyLeft (⊤ : MorphismProperty (Fin 2)) (MorphismProperty.monomorphisms (Type 0)) i) ∧
      (∃ (A B : Fin 2 ⥤ Type 0) (i : A ⟶ B),
        (MorphismProperty.monomorphisms (Type 0)).functorCategory (Fin 2) i ∧
        ¬ reedyLeft (⊤ : MorphismProperty (Fin 2))
          (MorphismProperty.monomorphisms (Type 0)) i) := by
  let A : Fin 2 ⥤ Type 0 := coyoneda.obj (Opposite.op (1 : Fin 2))
  let B : Fin 2 ⥤ Type 0 := (Functor.const (Fin 2)).obj Bool
  let i : A ⟶ B := { app := fun _ ↦ ↾fun _ ↦ true }
  refine ⟨⟨(Functor.const (Fin 2)).obj PEmpty, B, fun h ↦ PEmpty.elim
      (cast (congrArg (fun F : Fin 2 ⥤ Type 0 ↦ F.obj 0) h).symm true)⟩,
    ⟨B, B, 𝟙 B, MorphismProperty.id_mem _ _⟩, ⟨A, B, i, fun j ↦ by
      rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
      exact fun f₁ f₂ _ ↦ Subsingleton.elim (α := (1 : Fin 2) ⟶ j) f₁ f₂, fun hreedy ↦ ?_⟩⟩
  have hmono : Mono (relativeLatchingMap (⊤ : MorphismProperty (Fin 2)) i 1) := hreedy 1
  let u₀ : LatchingCategory (⊤ : MorphismProperty (Fin 2)) (1 : Fin 2) :=
    ⟨Over.mk (homOfLE (by decide : (0 : Fin 2) ≤ 1)), trivial, fun hid ↦ by obtain ⟨_⟩ := hid⟩
  let g₁ := (↾fun _ : PUnit ↦ (𝟙 (1 : Fin 2) : A.obj 1)) ≫
    pushout.inl (latchingMap ⊤ A 1) (latchingObjMap ⊤ i 1)
  let g₂ := (↾fun _ : PUnit ↦ (true : (latchingDiagram ⊤ B 1).obj u₀)) ≫
    colimit.ι (latchingDiagram ⊤ B 1) u₀ ≫ pushout.inr (latchingMap ⊤ A 1) (latchingObjMap ⊤ i 1)
  have hcomp : g₁ ≫ relativeLatchingMap ⊤ i 1 = g₂ ≫ relativeLatchingMap ⊤ i 1 := by
    dsimp only [g₁, g₂]; rw [Category.assoc, inl_relativeLatchingMap, Category.assoc,
      Category.assoc, inr_relativeLatchingMap, ι_latchingMap]; rfl
  have hg : g₁ = g₂ := (cancel_mono (relativeLatchingMap ⊤ i 1)).mp hcomp
  let sep : relativeLatchingObj ⊤ i 1 ⟶ Bool :=
    pushout.desc (↾fun _ : A.obj 1 ↦ true)
      (colimit.desc _ ⟨Bool, { app := fun _ ↦ ↾fun _ ↦ false }⟩)
      (latchingObj_hom_ext _ _ _ fun u ↦ by
        ext f
        have hlt : u.obj.left.val < 1 := by simpa using (ReedyStructure.fin 2).latching_deg_lt u
        have hle : 1 ≤ u.obj.left.val := Fin.le_def.mp (leOfHom f); omega)
  have hs₁ : g₁ ≫ sep = ↾fun _ ↦ true := by
    dsimp only [g₁, sep]; rw [Category.assoc, pushout.inl_desc]; rfl
  have hs₂ : g₂ ≫ sep = ↾fun _ ↦ false := by
    dsimp only [g₂, sep]; rw [Category.assoc, Category.assoc, pushout.inr_desc, colimit.ι_desc]; rfl
  exact Bool.noConfusion
    (ConcreteCategory.congr_hom (hs₁.symm.trans ((congrArg (· ≫ sep) hg).trans hs₂)) PUnit.unit)
end HomotopicalAlgebra
