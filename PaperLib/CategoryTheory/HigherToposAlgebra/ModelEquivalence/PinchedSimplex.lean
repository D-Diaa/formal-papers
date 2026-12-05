module

public import PaperLib.AlgebraicTopology.SimplicialCategory.SimplicialNerve
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RigidificationBoundary
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# The Pinched Simplex and Right Mapping Space Functor

This file constructs the cosimplicial pinched simplex
`pinchedSimplex : SimplexCategory ⥤ SSet.{u}`, the natural projection
`pinchedSimplexProj : pinchedSimplex ⟶ SSet.stdSimplex` (showing each component is a
Kan–Quillen weak equivalence in `weakEquivalence_pinchedSimplexProj`), the functor
`pinchedRight : SSet.{u} ⥤ SSet.{u}` sending `K` to `Hom^R_{N_Δ(twoObjCat K)}(src, tgt)`,
and the natural isomorphism `pinchedRightIsoRestrictedULiftYoneda` identifying
`Presheaf.restrictedULiftYoneda pinchedSimplex` with `pinchedRight`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  MorphismProperty Opposite Simplicial HomotopicalAlgebra

universe u

namespace CategoryTheory.EnrichedCat

section PinchedAdjunction

private abbrev PinchedPath (n : ℕ) :=
  SimplicialThickening.Path (⊥ : ULift.{u} (Fin (n + 2))) ⊤

private noncomputable def pinchedMaxSet {n : ℕ} (p : PinchedPath.{u} n) :
    Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun k : Fin (n + 1) ↦ ULift.up.{u} k.castSucc ∈ p.I

private lemma mem_pinchedMaxSet {n : ℕ} (p : PinchedPath.{u} n) (k : Fin (n + 1)) :
    k ∈ pinchedMaxSet p ↔ ULift.up.{u} k.castSucc ∈ p.I := by
  unfold pinchedMaxSet; simp

private noncomputable def pinchedMax {n : ℕ} (p : PinchedPath.{u} n) : Fin (n + 1) :=
  (pinchedMaxSet p).max' ⟨0, (mem_pinchedMaxSet p 0).2 p.left⟩

private lemma pinchedMax_mem {n : ℕ} (p : PinchedPath.{u} n) :
    ULift.up.{u} (pinchedMax p).castSucc ∈ p.I :=
  (mem_pinchedMaxSet p _).1 (Finset.max'_mem (pinchedMaxSet p) _)

private lemma le_pinchedMax {n : ℕ} {p : PinchedPath.{u} n} {k : Fin (n + 1)}
    (hk : ULift.up.{u} k.castSucc ∈ p.I) : k ≤ pinchedMax p :=
  Finset.le_max' (pinchedMaxSet p) k ((mem_pinchedMaxSet p k).2 hk)

private lemma pinchedMax_le_iff {n : ℕ} {p : PinchedPath.{u} n} {k : Fin (n + 1)} :
    pinchedMax p ≤ k ↔ ∀ j : Fin (n + 1), ULift.up.{u} j.castSucc ∈ p.I → j ≤ k :=
  ⟨fun h _ hj ↦ (le_pinchedMax hj).trans h, fun h ↦
    (Finset.max'_le_iff (pinchedMaxSet p) _).2 fun j hj ↦ h j ((mem_pinchedMaxSet p j).1 hj)⟩

private lemma pinchedMax_mono {n : ℕ} {p q : PinchedPath.{u} n} (h : p.I ⊆ q.I) :
    pinchedMax p ≤ pinchedMax q :=
  le_pinchedMax (h (pinchedMax_mem p))

private noncomputable def pinchedNF {n d : ℕ}
    (x : ComposableArrows (PinchedPath.{u} n) d) : ComposableArrows (PinchedPath.{u} n) d :=
  SimplicialThickening.chainMk
    (fun t ↦
      { I := {z | z = ⊥ ∨
          (ULift.up.{u} (pinchedMax (x.obj 0)).castSucc ≤ z ∧ z ∈ (x.obj t).I)}
        left := Or.inl rfl
        right := Or.inr ⟨le_top, (x.obj t).right⟩
        left_le _ _ := bot_le
        le_right _ _ := le_top })
    (fun _ _ h _ hz ↦ hz.elim (fun h0 ↦ Or.inl h0)
      fun ⟨hm, hmem⟩ ↦ Or.inr ⟨hm, SimplicialThickening.monotone_chain x h hmem⟩)

private lemma pinchedNF_obj_I {n d : ℕ} (x : ComposableArrows (PinchedPath.{u} n) d)
    (t : Fin (d + 1)) :
    ((pinchedNF x).obj t).I =
      {z | z = ⊥ ∨
        (ULift.up.{u} (pinchedMax (x.obj 0)).castSucc ≤ z ∧ z ∈ (x.obj t).I)} :=
  congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)

private lemma pinchedMax_pinchedNF {n d : ℕ} (x : ComposableArrows (PinchedPath.{u} n) d)
    (t : Fin (d + 1)) :
    pinchedMax ((pinchedNF x).obj t) = pinchedMax (x.obj t) := by
  apply le_antisymm
  · rw [pinchedMax_le_iff]; intro j hj; rw [pinchedNF_obj_I] at hj
    rcases hj with hbot | ⟨_, hmem⟩
    · have : j = 0 := Fin.castSucc_injective _ (congrArg ULift.down hbot)
      rw [this]; exact Fin.zero_le _
    · exact le_pinchedMax hmem
  · apply le_pinchedMax; rw [pinchedNF_obj_I]
    exact Or.inr ⟨Fin.castSucc_le_castSucc_iff.2
      (pinchedMax_mono (SimplicialThickening.monotone_chain x (Fin.zero_le t))),
      pinchedMax_mem (x.obj t)⟩

private lemma pinchedNF_eq_iff {n d : ℕ} {x y : ComposableArrows (PinchedPath.{u} n) d} :
    pinchedNF x = pinchedNF y ↔
      pinchedMax (x.obj 0) = pinchedMax (y.obj 0) ∧
        ∀ (t : Fin (d + 1)) (z : ULift.{u} (Fin (n + 2))),
          ULift.up.{u} (pinchedMax (x.obj 0)).castSucc ≤ z →
            (z ∈ (x.obj t).I ↔ z ∈ (y.obj t).I) := by
  constructor
  · intro h
    have hm : pinchedMax (x.obj 0) = pinchedMax (y.obj 0) := by
      rw [← pinchedMax_pinchedNF x 0, ← pinchedMax_pinchedNF y 0, h]
    refine ⟨hm, fun t z hz ↦ ?_⟩
    by_cases hbot : z = ⊥
    · subst hbot
      exact ⟨fun _ ↦ (y.obj t).left, fun _ ↦ (x.obj t).left⟩
    · have hI : ((pinchedNF x).obj t).I = ((pinchedNF y).obj t).I := by rw [h]
      have hz' := Set.ext_iff.1 hI z
      simp only [pinchedNF_obj_I, Set.mem_ofPred_eq, hbot, false_or, ← hm, hz, true_and] at hz'
      exact hz'
  · rintro ⟨hm, hmem⟩
    refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
      (fun _ _ ↦ Subsingleton.elim _ _)
    rw [pinchedNF_obj_I, pinchedNF_obj_I]
    simp only [Set.mem_ofPred_eq, ← hm]
    by_cases hbot : z = ⊥
    · simp [hbot]
    · simp only [hbot, false_or]
      exact and_congr_right fun hz ↦ hmem t z hz

private lemma pinchedNF_map_congr {n : ℕ} {d₁ d₂ : SimplexCategoryᵒᵖ} (f : d₁ ⟶ d₂)
    {x y : (nerve (PinchedPath.{u} n)).obj d₁} (h : pinchedNF x = pinchedNF y) :
    pinchedNF (n := n) (d := d₂.unop.len) ((nerve (PinchedPath.{u} n)).map f x) =
      pinchedNF (n := n) (d := d₂.unop.len) ((nerve (PinchedPath.{u} n)).map f y) := by
  obtain ⟨hm₀, hmem⟩ := pinchedNF_eq_iff.1 h
  let t₀ : Fin (d₁.unop.len + 1) := f.unop.toOrderHom 0
  have hle : pinchedMax (x.obj 0) ≤ pinchedMax (x.obj t₀) :=
    pinchedMax_mono (SimplicialThickening.monotone_chain x (Fin.zero_le t₀))
  have hle_y : pinchedMax (y.obj 0) ≤ pinchedMax (y.obj t₀) :=
    pinchedMax_mono (SimplicialThickening.monotone_chain y (Fin.zero_le t₀))
  have hm₁ : pinchedMax (x.obj t₀) = pinchedMax (y.obj t₀) := by
    apply le_antisymm
    · apply le_pinchedMax
      exact (hmem t₀ _ (Fin.castSucc_le_castSucc_iff.2 hle)).1 (pinchedMax_mem (x.obj t₀))
    · apply le_pinchedMax
      have hle' : pinchedMax (x.obj 0) ≤ pinchedMax (y.obj t₀) := hm₀ ▸ hle_y
      exact (hmem t₀ _ (Fin.castSucc_le_castSucc_iff.2 hle')).2 (pinchedMax_mem (y.obj t₀))
  let fx : ComposableArrows (PinchedPath.{u} n) d₂.unop.len := (nerve (PinchedPath.{u} n)).map f x
  let fy : ComposableArrows (PinchedPath.{u} n) d₂.unop.len := (nerve (PinchedPath.{u} n)).map f y
  change pinchedNF fx = pinchedNF fy
  rw [pinchedNF_eq_iff]
  refine ⟨hm₁, fun t z hz ↦ ?_⟩
  exact hmem (f.unop.toOrderHom t) z ((Fin.castSucc_le_castSucc_iff.2 hle).trans hz)

private noncomputable def pinchedSetoid (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    Setoid ((nerve (PinchedPath.{u} n)).obj d) :=
  Setoid.ker (pinchedNF (n := n) (d := d.unop.len))

/-- The `n`-th pinched simplex `M_n`: the quotient of `N(Path (⊥ : ULift (Fin (n+2))) ⊤)` by
normal-form equivalence `pinchedNF`. -/
noncomputable def pinchedSimplexObj (n : ℕ) : SSet.{u} where
  obj d := _root_.Quotient (pinchedSetoid.{u} n d)
  map f := ↾_root_.Quotient.map ((nerve (PinchedPath.{u} n)).map f)
    fun _ _ h ↦ pinchedNF_map_congr f h
  map_id d := by
    ext x
    induction x using _root_.Quotient.inductionOn with | h x =>
    exact congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n d))
      (ConcreteCategory.congr_hom ((nerve (PinchedPath.{u} n)).map_id d) x)
  map_comp f g := by
    ext x
    induction x using _root_.Quotient.inductionOn with | h x =>
    exact congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n _))
      (ConcreteCategory.congr_hom ((nerve (PinchedPath.{u} n)).map_comp f g) x)

private def pinchedPushPath {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (p : PinchedPath.{u} m) :
    PinchedPath.{u} n where
  I := insert ⊥ ((SimplexCategory.joinVertex.map α).toOrderHom.uliftMap '' p.I)
  left := Set.mem_insert _ _
  right := Set.mem_insert_of_mem _ ⟨⊤, p.right, by
    apply ULift.ext
    exact SimplexCategory.joinVertex_map_last α⟩
  left_le _ _ := bot_le
  le_right _ _ := le_top

private lemma pinchedMax_pinchedPushPath {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (p : PinchedPath.{u} m) :
    pinchedMax (pinchedPushPath α p) = α.toOrderHom (pinchedMax p) := by
  apply le_antisymm
  · rw [pinchedMax_le_iff]
    intro j hj
    rcases Set.mem_insert_iff.1 hj with hbot | ⟨w, hw, heq⟩
    · have : j = 0 := Fin.castSucc_injective _ (congrArg ULift.down hbot)
      rw [this]; exact Fin.zero_le _
    · rcases w with ⟨w⟩
      cases w using Fin.lastCases with
      | last =>
        have hlast : (SimplexCategory.joinVertex.map α).toOrderHom (Fin.last (m + 1)) =
            Fin.last (n + 1) := SimplexCategory.joinVertex_map_last α
        have hbad : Fin.last (n + 1) = j.castSucc :=
          hlast.symm.trans (congrArg ULift.down heq)
        exact False.elim (Fin.castSucc_ne_last j hbad.symm)
      | cast k =>
        have hk : (SimplexCategory.joinVertex.map α).toOrderHom k.castSucc =
            (α.toOrderHom k).castSucc := SimplexCategory.joinVertex_map_castSucc α k
        have hjk : α.toOrderHom k = j :=
          Fin.castSucc_injective _ (hk.symm.trans (congrArg ULift.down heq))
        rw [← hjk]
        exact α.toOrderHom.monotone (le_pinchedMax hw)
  · apply le_pinchedMax
    refine Set.mem_insert_of_mem _ ⟨ULift.up (pinchedMax p).castSucc, pinchedMax_mem p, ?_⟩
    exact congrArg ULift.up (SimplexCategory.joinVertex_map_castSucc α (pinchedMax p))

private def pinchedPushChain {m n d : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (x : ComposableArrows (PinchedPath.{u} m) d) : ComposableArrows (PinchedPath.{u} n) d :=
  SimplicialThickening.chainMk (fun t ↦ pinchedPushPath α (x.obj t))
    (fun t₁ t₂ h z hz ↦ by
      rcases Set.mem_insert_iff.1 hz with rfl | ⟨w, hw, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨w, SimplicialThickening.monotone_chain x h hw, rfl⟩)

private lemma pinchedPushChain_obj {m n d : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    (x : ComposableArrows (PinchedPath.{u} m) d) (t : Fin (d + 1)) :
    (pinchedPushChain α x).obj t = pinchedPushPath α (x.obj t) :=
  SimplicialThickening.chainMk_obj _ _ t

private lemma pinchedNF_pinchedPushChain_congr {m n d : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌)
    {x y : ComposableArrows (PinchedPath.{u} m) d} (h : pinchedNF x = pinchedNF y) :
    pinchedNF (pinchedPushChain α x) = pinchedNF (pinchedPushChain α y) := by
  obtain ⟨hm₀, hmem⟩ := pinchedNF_eq_iff.1 h
  rw [pinchedNF_eq_iff]
  have hm_push : pinchedMax ((pinchedPushChain α x).obj 0) =
      pinchedMax ((pinchedPushChain α y).obj 0) := by
    rw [pinchedPushChain_obj, pinchedPushChain_obj, pinchedMax_pinchedPushPath,
      pinchedMax_pinchedPushPath, hm₀]
  refine ⟨hm_push, fun t z hz ↦ ?_⟩
  rw [pinchedPushChain_obj, pinchedMax_pinchedPushPath] at hz
  have hdir : ∀ {a b : ComposableArrows (PinchedPath.{u} m) d},
      pinchedMax (a.obj 0) = pinchedMax (b.obj 0) →
      (∀ (t : Fin (d + 1)) (w : ULift.{u} (Fin (m + 2))),
        ULift.up.{u} (pinchedMax (a.obj 0)).castSucc ≤ w →
          (w ∈ (a.obj t).I ↔ w ∈ (b.obj t).I)) →
      ULift.up.{u} (α.toOrderHom (pinchedMax (a.obj 0))).castSucc ≤ z →
      z ∈ (pinchedPushPath α (a.obj t)).I → z ∈ (pinchedPushPath α (b.obj t)).I := by
    intro a b hab hmem' hza hz_a
    rcases z with ⟨z⟩
    cases z using Fin.lastCases with
    | last => exact (pinchedPushPath α (b.obj t)).right
    | cast j =>
      have hα_le : α.toOrderHom (pinchedMax (a.obj 0)) ≤ j :=
        Fin.castSucc_le_castSucc_iff.1 hza
      rcases Set.mem_insert_iff.1 hz_a with hbot | ⟨⟨w⟩, hw, heq⟩
      · have hj0 : j = 0 := Fin.castSucc_injective _ (congrArg ULift.down hbot)
        have hα0 : α.toOrderHom (pinchedMax (a.obj 0)) = 0 :=
          le_antisymm (hj0 ▸ hα_le) (Fin.zero_le _)
        refine Set.mem_insert_of_mem _ ⟨ULift.up (pinchedMax (b.obj 0)).castSucc,
          SimplicialThickening.monotone_chain b (Fin.zero_le t) (pinchedMax_mem (b.obj 0)), ?_⟩
        apply ULift.ext
        change (SimplexCategory.joinVertex.map α).toOrderHom (pinchedMax (b.obj 0)).castSucc =
          j.castSucc
        rw [SimplexCategory.joinVertex_map_castSucc, ← hab, hα0, hj0]
      · cases w using Fin.lastCases with
        | last =>
          have hbad : Fin.last (n + 1) = j.castSucc :=
            (SimplexCategory.joinVertex_map_last α).symm.trans (congrArg ULift.down heq)
          exact False.elim (Fin.castSucc_ne_last j hbad.symm)
        | cast k =>
          have hkj : α.toOrderHom k = j :=
            Fin.castSucc_injective _
              ((SimplexCategory.joinVertex_map_castSucc α k).symm.trans (congrArg ULift.down heq))
          rcases le_or_gt (pinchedMax (a.obj 0)) k with hmk | hkm
          · refine Set.mem_insert_of_mem _ ⟨ULift.up k.castSucc,
              (hmem' t _ (Fin.castSucc_le_castSucc_iff.2 hmk)).1 hw, heq⟩
          · have hαeq : α.toOrderHom (pinchedMax (a.obj 0)) = j :=
              le_antisymm hα_le (hkj ▸ α.toOrderHom.monotone hkm.le)
            refine Set.mem_insert_of_mem _ ⟨ULift.up (pinchedMax (b.obj 0)).castSucc,
              SimplicialThickening.monotone_chain b (Fin.zero_le t)
                (pinchedMax_mem (b.obj 0)), ?_⟩
            apply ULift.ext
            change (SimplexCategory.joinVertex.map α).toOrderHom (pinchedMax (b.obj 0)).castSucc =
              j.castSucc
            rw [SimplexCategory.joinVertex_map_castSucc, ← hab, hαeq]
  rw [pinchedPushChain_obj, pinchedPushChain_obj]
  exact ⟨hdir hm₀ hmem hz,
    hdir hm₀.symm (fun t' w hw ↦ (hmem t' w (hm₀ ▸ hw)).symm) (hm₀ ▸ hz)⟩

/-- The cosimplicial pinched-simplex functor `⦋n⦌ ↦ M_n`. -/
noncomputable def pinchedSimplex : SimplexCategory ⥤ SSet.{u} where
  obj n := pinchedSimplexObj.{u} n.len
  map {m n} α :=
    { app d := ↾_root_.Quotient.map (sa := pinchedSetoid.{u} m.len d)
        (sb := pinchedSetoid.{u} n.len d) (pinchedPushChain α)
        fun _ _ h ↦ pinchedNF_pinchedPushChain_congr α h
      naturality d₁ d₂ f := by
        ext x
        induction x using _root_.Quotient.inductionOn with | h x =>
        apply congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n.len d₂))
        refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        let y : ComposableArrows (PinchedPath.{u} m.len) d₂.unop.len :=
          (nerve (PinchedPath.{u} m.len)).map f x
        let x' : ComposableArrows (PinchedPath.{u} m.len) d₁.unop.len := x
        change (pinchedPushChain α y).obj t =
          (pinchedPushChain α x').obj (f.unop.toOrderHom t)
        rw [pinchedPushChain_obj, pinchedPushChain_obj]
        rfl }
  map_id n := by
    ext d x
    induction x using _root_.Quotient.inductionOn with | h x =>
    apply _root_.Quotient.sound
    let x' : ComposableArrows (PinchedPath.{u} n.len) d.unop.len := x
    change pinchedNF (pinchedPushChain (𝟙 n) x') = pinchedNF x'
    rw [pinchedNF_eq_iff]
    have hpush (t : Fin (d.unop.len + 1)) :
        pinchedPushPath (𝟙 n) (x'.obj t) = x'.obj t := by
      apply SimplicialThickening.Path.ext
      ext z
      simp only [pinchedPushPath, SimplexCategory.joinVertex.map_id, Set.mem_insert_iff]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact (x'.obj t).left
        · exact hw
      · intro hz
        exact Or.inr ⟨z, hz, rfl⟩
    refine ⟨by rw [pinchedPushChain_obj, hpush], fun t z _ ↦ ?_⟩
    rw [pinchedPushChain_obj, hpush]
  map_comp {m n k} α β := by
    rcases m with ⟨m⟩; rcases n with ⟨n⟩; rcases k with ⟨k⟩
    ext d x
    induction x using _root_.Quotient.inductionOn with | h x =>
    apply _root_.Quotient.sound
    let x' : ComposableArrows (PinchedPath.{u} m) d.unop.len := x
    change pinchedNF (pinchedPushChain (α ≫ β) x') =
      pinchedNF (pinchedPushChain β (pinchedPushChain α x'))
    rw [pinchedNF_eq_iff]
    have hm : pinchedMax ((pinchedPushChain (α ≫ β) x').obj 0) =
        pinchedMax ((pinchedPushChain β (pinchedPushChain α x')).obj 0) := by
      rw [pinchedPushChain_obj, pinchedPushChain_obj, pinchedPushChain_obj,
        pinchedMax_pinchedPushPath, pinchedMax_pinchedPushPath, pinchedMax_pinchedPushPath]
      rfl
    refine ⟨hm, fun t z hz ↦ ?_⟩
    rw [pinchedPushChain_obj, pinchedPushChain_obj, pinchedPushChain_obj]
    rw [pinchedPushChain_obj, pinchedMax_pinchedPushPath] at hz
    have hcomp_pt (w : ULift.{u} (Fin (m + 2))) :
        (SimplexCategory.joinVertex.map (α ≫ β)).toOrderHom.uliftMap w =
        (SimplexCategory.joinVertex.map β).toOrderHom.uliftMap
          ((SimplexCategory.joinVertex.map α).toOrderHom.uliftMap w :
            ULift.{u} (Fin (n + 2))) := by
      apply ULift.ext
      exact congrArg (fun g : ⦋m + 1⦌ ⟶ ⦋k + 1⦌ ↦ g.toOrderHom w.down)
        (SimplexCategory.joinVertex.map_comp α β)
    simp only [pinchedPushPath, Set.mem_insert_iff]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨(SimplexCategory.joinVertex.map α).toOrderHom.uliftMap w,
          Or.inr ⟨w, hw, rfl⟩, (hcomp_pt w).symm⟩
    · rintro (rfl | ⟨u, rfl | ⟨w, hw, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · right
        have hbot : (SimplexCategory.joinVertex.map β).toOrderHom.uliftMap
            (⊥ : ULift.{u} (Fin (n + 2))) = ULift.up.{u} (β.toOrderHom 0).castSucc :=
          congrArg ULift.up (SimplexCategory.joinVertex_map_castSucc β 0)
        have hle : (α ≫ β).toOrderHom (pinchedMax (x'.obj 0)) ≤ β.toOrderHom 0 :=
          Fin.castSucc_le_castSucc_iff.1 (hz.trans_eq hbot)
        have heq : (α ≫ β).toOrderHom (pinchedMax (x'.obj 0)) = β.toOrderHom 0 :=
          le_antisymm hle (β.toOrderHom.monotone (Fin.zero_le _))
        refine ⟨ULift.up.{u} (pinchedMax (x'.obj 0)).castSucc,
          SimplicialThickening.monotone_chain x' (Fin.zero_le t) (pinchedMax_mem (x'.obj 0)), ?_⟩
        refine Eq.trans ?_ hbot.symm
        apply ULift.ext
        change (SimplexCategory.joinVertex.map (α ≫ β)).toOrderHom
            (pinchedMax (x'.obj 0)).castSucc = (β.toOrderHom 0).castSucc
        rw [SimplexCategory.joinVertex_map_castSucc, heq]
      · exact Or.inr ⟨w, hw, hcomp_pt w⟩

/-- The canonical natural projection `pinchedSimplex ⟶ SSet.stdSimplex` sending `[R]` to
`t ↦ max (R_t \ {n + 1})`. -/
noncomputable def pinchedSimplexProj : pinchedSimplex.{u} ⟶ SSet.stdSimplex.{u} where
  app n :=
    { app d := ↾_root_.Quotient.lift (s := pinchedSetoid.{u} n.len d)
        (fun x : (nerve (PinchedPath.{u} n.len)).obj d ↦
          SSet.stdSimplex.objMk
            ⟨fun t ↦ pinchedMax (x.obj t),
              fun _ _ h ↦ pinchedMax_mono (SimplicialThickening.monotone_chain x h)⟩)
        (fun x y h ↦ by
          apply SSet.stdSimplex.objEquiv.injective
          ext t
          change (pinchedMax (x.obj t)).val = (pinchedMax (y.obj t)).val
          rw [← pinchedMax_pinchedNF x t, ← pinchedMax_pinchedNF y t, h])
      naturality d₁ d₂ f := by
        ext x
        induction x using _root_.Quotient.inductionOn with | h x =>
        apply SSet.stdSimplex.objEquiv.injective
        ext t
        rfl }
  naturality m n α := by
    ext d x
    induction x using _root_.Quotient.inductionOn with | h x =>
    let x' : ComposableArrows (PinchedPath.{u} m.len) d.unop.len := x
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    change (pinchedMax ((pinchedPushChain α x').obj t)).val =
      (α.toOrderHom (pinchedMax (x'.obj t))).val
    rw [pinchedPushChain_obj, pinchedMax_pinchedPushPath]

private noncomputable def pinchedTopVertex (n : ℕ) : (pinchedSimplexObj.{u} n) _⦋0⦌ :=
  _root_.Quotient.mk (pinchedSetoid.{u} n (op ⦋0⦌))
    (SimplicialThickening.chainMk (fun _ ↦ SimplicialThickening.Path.Icc bot_le)
      (fun _ _ _ ↦ subset_rfl))

private lemma weakEquivalence_stdSimplex_to_pt (n : SimplexCategory) :
    @weakEquivalences SSet.{u} _ SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences _ _
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[n.len] : SSet.{u})) := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  let q : (Δ[n.len] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[n.len] :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ n 0)
  let hMap : (Δ[n.len] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n.len] :=
    { app d := ↾fun ⟨α, ε⟩ ↦ SSet.stdSimplex.objMk
        ⟨fun t ↦ if (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then 0
            else (SSet.stdSimplex.objEquiv α).toOrderHom t,
          fun t₁ t₂ h ↦ by
            dsimp only
            split_ifs with h1 h2 h2
            · exact le_rfl
            · exact Fin.zero_le _
            · exact False.elim (h1 (le_antisymm
                (h2 ▸ (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone h) (Fin.zero_le _)))
            · exact (SSet.stdSimplex.objEquiv α).toOrderHom.monotone h⟩
      naturality d₁ d₂ f := by
        ext ⟨α, ε⟩
        apply SSet.stdSimplex.objEquiv.injective
        ext t
        rfl }
  have hH₀ : SSet.ι₀ ≫ hMap = q ≫ s := by
    ext d α
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.ι₀.app d α).2)).toOrderHom t = 0 := rfl
    change (if (SSet.stdSimplex.objEquiv ((SSet.ι₀.app d α).2)).toOrderHom t = 0
      then (0 : Fin (n.len + 1)) else (SSet.stdSimplex.objEquiv α).toOrderHom t).val = 0
    rw [h0]; rfl
  have hH₁ : SSet.ι₁ ≫ hMap = 𝟙 (Δ[n.len] : SSet.{u}) := by
    ext d α
    apply SSet.stdSimplex.objEquiv.injective
    ext t
    have h1 : (SSet.stdSimplex.objEquiv ((SSet.ι₁.app d α).2)).toOrderHom t = (1 : Fin 2) := rfl
    change (if (SSet.stdSimplex.objEquiv ((SSet.ι₁.app d α).2)).toOrderHom t = 0
      then (0 : Fin (n.len + 1)) else (SSet.stdSimplex.objEquiv α).toOrderHom t).val =
      ((SSet.stdSimplex.objEquiv α).toOrderHom t).val
    rw [h1]; rfl
  have hwe : WeakEquivalence q :=
    SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv q s (.mk' hMap hH₀ hH₁)
      (SSet.RelativeMorphism.Homotopy.ofEq
        (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
  exact (HomotopicalAlgebra.weakEquivalence_iff q).1 hwe

private noncomputable def pinchedContractChain {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (PinchedPath.{u} n)).obj d) (ε : (Δ[1] : SSet.{u}).obj d) :
    ComposableArrows (PinchedPath.{u} n) d.unop.len :=
  SimplicialThickening.chainMk
    (fun t ↦ if (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then x.obj t
      else SimplicialThickening.Path.Icc bot_le)
    (fun t₁ t₂ h z hz ↦ by
      dsimp only at hz ⊢
      by_cases h1 : (SSet.stdSimplex.objEquiv ε).toOrderHom t₁ = 0 <;>
        by_cases h2 : (SSet.stdSimplex.objEquiv ε).toOrderHom t₂ = 0 <;>
        simp only [h1, h2, ↓reduceIte] at hz ⊢
      · exact SimplicialThickening.monotone_chain x h hz
      · rw [SimplicialThickening.Path.Icc_I]
        exact ⟨bot_le, le_top⟩
      · exact False.elim (h1 (le_antisymm
          (h2 ▸ (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone h) (Fin.zero_le _)))
      · exact hz)

private lemma pinchedContractChain_obj {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (PinchedPath.{u} n)).obj d) (ε : (Δ[1] : SSet.{u}).obj d)
    (t : Fin (d.unop.len + 1)) :
    (pinchedContractChain x ε).obj t =
      if (SSet.stdSimplex.objEquiv ε).toOrderHom t = 0 then x.obj t
      else SimplicialThickening.Path.Icc bot_le :=
  SimplicialThickening.chainMk_obj _ _ t

/-- Each component `pinchedSimplexProj.app n : M_n ⟶ Δ[n]` is a Kan–Quillen weak
equivalence. -/
theorem weakEquivalence_pinchedSimplexProj (n : SimplexCategory) :
    @weakEquivalences SSet.{u} _ SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences _ _
      (pinchedSimplexProj.{u}.app n) := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  let p : pinchedSimplexObj.{u} n.len ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let q : (Δ[n.len] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have hpq : pinchedSimplexProj.{u}.app n ≫ q = p :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hq : weakEquivalences SSet.{u} q := weakEquivalence_stdSimplex_to_pt.{u} n
  suffices hp : weakEquivalences SSet.{u} p by
    rw [← hpq] at hp
    exact (weakEquivalences SSet.{u}).of_postcomp (pinchedSimplexProj.{u}.app n) q hq hp
  let s : (Δ[0] : SSet.{u}) ⟶ pinchedSimplexObj.{u} n.len :=
    SSet.yonedaEquiv.symm (pinchedTopVertex.{u} n.len)
  have hsp : s ≫ p = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let hMap : pinchedSimplexObj.{u} n.len ⊗ Δ[1] ⟶ pinchedSimplexObj.{u} n.len :=
    { app d := ↾fun ⟨qx, ε⟩ ↦
        _root_.Quotient.liftOn (s := pinchedSetoid.{u} n.len d) qx
          (fun x ↦ _root_.Quotient.mk (pinchedSetoid.{u} n.len d) (pinchedContractChain x ε))
          (fun x y hxy ↦ by
            apply _root_.Quotient.sound
            change pinchedNF (pinchedContractChain x ε) = pinchedNF (pinchedContractChain y ε)
            obtain ⟨hm₀, hmem⟩ := pinchedNF_eq_iff.1 hxy
            by_cases hε0 : (SSet.stdSimplex.objEquiv ε).toOrderHom 0 = 0
            · rw [pinchedNF_eq_iff]
              refine ⟨by
                rw [pinchedContractChain_obj, pinchedContractChain_obj]
                simp only [hε0, ↓reduceIte, hm₀], fun t z hz ↦ ?_⟩
              rw [pinchedContractChain_obj, pinchedContractChain_obj]
              rw [pinchedContractChain_obj] at hz
              simp only [hε0, ↓reduceIte] at hz
              split_ifs
              · exact hmem t z hz
              · exact Iff.rfl
            · rw [pinchedNF_eq_iff]
              have hε_all (t : Fin (d.unop.len + 1)) :
                  (SSet.stdSimplex.objEquiv ε).toOrderHom t ≠ 0 := fun ht ↦
                hε0 (le_antisymm
                  (ht ▸ (SSet.stdSimplex.objEquiv ε).toOrderHom.monotone (Fin.zero_le t))
                  (Fin.zero_le _))
              refine ⟨by
                rw [pinchedContractChain_obj, pinchedContractChain_obj]
                simp only [hε0, ↓reduceIte], fun t z _ ↦ ?_⟩
              rw [pinchedContractChain_obj, pinchedContractChain_obj]
              simp only [hε_all t, ↓reduceIte])
      naturality d₁ d₂ f := by
        ext ⟨qx, ε⟩
        induction qx using _root_.Quotient.inductionOn with | h x =>
        apply _root_.Quotient.sound
        let x' : (nerve (PinchedPath.{u} n.len)).obj d₂ :=
          (nerve (PinchedPath.{u} n.len)).map f x
        let ε' : (Δ[1] : SSet.{u}).obj d₂ := (Δ[1] : SSet.{u}).map f ε
        let y' : ComposableArrows (PinchedPath.{u} n.len) d₂.unop.len :=
          (nerve (PinchedPath.{u} n.len)).map f (pinchedContractChain x ε)
        change pinchedNF (pinchedContractChain x' ε') = pinchedNF y'
        rw [pinchedNF_eq_iff]
        have hobj (t : Fin (d₂.unop.len + 1)) :
            (pinchedContractChain x' ε').obj t = y'.obj t := by
          change (pinchedContractChain x' ε').obj t =
            (pinchedContractChain x ε).obj (f.unop.toOrderHom t)
          rw [pinchedContractChain_obj, pinchedContractChain_obj]
          rfl
        refine ⟨congrArg pinchedMax (hobj 0), fun t z _ ↦ ?_⟩
        exact (congrArg (fun p : PinchedPath.{u} n.len ↦ z ∈ p.I) (hobj t)).to_iff }
  have hH₀ : SSet.ι₀ ≫ hMap = 𝟙 (pinchedSimplexObj.{u} n.len) := by
    ext d qx
    induction qx using _root_.Quotient.inductionOn with | h x =>
    apply _root_.Quotient.sound
    let x' : ComposableArrows (PinchedPath.{u} n.len) d.unop.len := x
    let qx' : (pinchedSimplexObj.{u} n.len).obj d :=
      _root_.Quotient.mk (pinchedSetoid.{u} n.len d) x
    let ε₀ : (Δ[1] : SSet.{u}).obj d := (SSet.ι₀.app d qx').2
    change pinchedNF (pinchedContractChain x ε₀) = pinchedNF x'
    rw [pinchedNF_eq_iff]
    have h0 (t : Fin (d.unop.len + 1)) :
        (SSet.stdSimplex.objEquiv ε₀).toOrderHom t = 0 := rfl
    refine ⟨by rw [pinchedContractChain_obj]; simp only [h0 0, ↓reduceIte]; rfl,
      fun t z _ ↦ ?_⟩
    rw [pinchedContractChain_obj]; simp only [h0 t, ↓reduceIte]; exact Iff.rfl
  have hH₁ : SSet.ι₁ ≫ hMap = p ≫ s := by
    ext d qx
    induction qx using _root_.Quotient.inductionOn with | h x =>
    apply _root_.Quotient.sound
    let qx' : (pinchedSimplexObj.{u} n.len).obj d :=
      _root_.Quotient.mk (pinchedSetoid.{u} n.len d) x
    let ε₁ : (Δ[1] : SSet.{u}).obj d := (SSet.ι₁.app d qx').2
    have h1 (t : Fin (d.unop.len + 1)) :
        (SSet.stdSimplex.objEquiv ε₁).toOrderHom t ≠ 0 := by
      change (1 : Fin 2) ≠ 0; decide
    let topC : ComposableArrows (PinchedPath.{u} n.len) d.unop.len :=
      SimplicialThickening.chainMk (fun _ ↦ SimplicialThickening.Path.Icc bot_le)
        (fun _ _ _ ↦ subset_rfl)
    have htopC (t : Fin (d.unop.len + 1)) :
        topC.obj t = SimplicialThickening.Path.Icc bot_le :=
      SimplicialThickening.chainMk_obj _ _ t
    have hps : (p ≫ s).app d qx' =
        _root_.Quotient.mk (pinchedSetoid.{u} n.len d) topC := by
      change (pinchedSimplexObj.{u} n.len).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (pinchedTopVertex.{u} n.len) = _
      apply congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n.len d))
      refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      rw [htopC t]
      exact SimplicialThickening.chainMk_obj _ _ _
    have hps_eq : pinchedNF (pinchedContractChain x ε₁) = pinchedNF topC := by
      rw [pinchedNF_eq_iff]
      refine ⟨by rw [pinchedContractChain_obj, htopC 0]; simp only [h1 0, ↓reduceIte],
        fun t z _ ↦ ?_⟩
      rw [pinchedContractChain_obj, htopC t]
      simp only [h1 t, ↓reduceIte]
    have hps' : (SSet.ι₁ ≫ hMap).app d qx' = (p ≫ s).app d qx' := by
      rw [hps]
      exact _root_.Quotient.sound hps_eq
    exact _root_.Quotient.exact hps'
  let hhe : ContinuousMap.HomotopyEquiv |pinchedSimplexObj.{u} n.len| |(Δ[0] : SSet.{u})| :=
    { toFun := (SSet.toTop.map p).hom
      invFun := (SSet.toTop.map s).hom
      left_inv := ⟨(SSet.Homotopy.mk' hMap hH₀ hH₁).toTop.symm.cast
        (by rw [SSet.toTop.map_comp, TopCat.hom_comp])
        (by rw [SSet.toTop.map_id]; rfl)⟩
      right_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast
        (by rw [← TopCat.hom_comp, ← SSet.toTop.map_comp, hsp, SSet.toTop.map_id]; rfl) rfl⟩ }
  exact (HomotopicalAlgebra.weakEquivalence_iff p).1
    ((SSet.modelCategoryQuillen.weakEquivalence_iff p).2 hhe.isWeakHomotopyEquivalence)

/-- The right mapping space subcomplex `Hom^R_{N_Δ(twoObjCat K)}(src, tgt)`. -/
noncomputable abbrev pinchedRightSubcomplex (K : SSet.{u}) :
    SSet.Subcomplex (SimplexCategory.joinVertex.op ⋙
      CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)) :=
  (CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)).rightMappingSpace
    ((SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src))
    ((SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt))

private lemma simplicialNerve_twoObjCat_app_vertex {K L : SSet.{u}} (f : K ⟶ L)
    (v : TwoObj.{u}) :
    (CategoryTheory.simplicialNerveFunctor.{u, u}.map (twoObjCatFunctor.{u}.map f)).app (op ⦋0⦌)
      ((SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
        (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) v)) =
    (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} L))).symm
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} L) v) := by
  let F : EnrichedFunctor SSet.{u}
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} L)) :=
    twoObjCatFunctor.{u}.map f
  exact SimplicialNerve.simplicialNerveMap_app_zero_vertexEquiv_symm F
    (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) v)

/-- The pinched right mapping space functor `pinchedRight : SSet.{u} ⥤ SSet.{u}`, sending `K` to
`Hom^R_{N_Δ(twoObjCat K)}(src, tgt)`. -/
@[expose] noncomputable def pinchedRight : SSet.{u} ⥤ SSet.{u} where
  obj K := (pinchedRightSubcomplex.{u} K : SSet.{u})
  map {K L} f :=
    let φ := CategoryTheory.simplicialNerveFunctor.{u, u}.map (twoObjCatFunctor.{u}.map f)
    { app d := ↾fun σ ↦
        ⟨φ.app (op (SimplexCategory.joinVertex.obj d.unop)) σ.1, by
          rcases d with ⟨⟨d⟩⟩
          have hmem := ((SSet.rightMappingSpace.map _ _ φ).app (op ⦋d⦌) σ).2
          rw [SSet.rightMappingSpace.map_app_coe φ σ,
            simplicialNerve_twoObjCat_app_vertex,
            simplicialNerve_twoObjCat_app_vertex] at hmem
          exact hmem⟩
      naturality d₁ d₂ α := by
        ext σ
        apply Subtype.ext
        exact ConcreteCategory.congr_hom
          (φ.naturality (SimplexCategory.joinVertex.map α.unop).op) σ.1 }
  map_id K := by
    ext d σ
    apply Subtype.ext
    change ((CategoryTheory.simplicialNerveFunctor.{u, u}.map
        (twoObjCatFunctor.{u}.map (𝟙 K))).app _ σ.1) = σ.1
    rw [Functor.map_id, Functor.map_id]
    rfl
  map_comp f g := by
    ext d σ
    apply Subtype.ext
    change ((CategoryTheory.simplicialNerveFunctor.{u, u}.map
        (twoObjCatFunctor.{u}.map (f ≫ g))).app _ σ.1) = _
    rw [Functor.map_comp, Functor.map_comp]
    rfl

@[simp] lemma pinchedRight_obj (K : SSet.{u}) :
    pinchedRight.{u}.obj K = (pinchedRightSubcomplex.{u} K : SSet.{u}) := by
  rfl

private def prependBotPath {n : ℕ} {i : ULift.{u} (Fin (n + 2))}
    (p : SimplicialThickening.Path i ⊤) : PinchedPath.{u} n where
  I := insert ⊥ p.I
  left := Set.mem_insert _ _
  right := Set.mem_insert_of_mem _ p.right
  left_le _ _ := bot_le
  le_right _ _ := le_top

private def prependBotChain {n d : ℕ} {i : ULift.{u} (Fin (n + 2))}
    (x : ComposableArrows (SimplicialThickening.Path i ⊤) d) :
    ComposableArrows (PinchedPath.{u} n) d :=
  SimplicialThickening.chainMk (fun t ↦ prependBotPath (x.obj t))
    (fun t₁ t₂ h z hz ↦ by
      rcases Set.mem_insert_iff.1 hz with rfl | hz
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (SimplicialThickening.monotone_chain x h hz))

private lemma prependBotChain_obj {n d : ℕ} {i : ULift.{u} (Fin (n + 2))}
    (x : ComposableArrows (SimplicialThickening.Path i ⊤) d) (t : Fin (d + 1)) :
    (prependBotChain x).obj t = prependBotPath (x.obj t) :=
  SimplicialThickening.chainMk_obj _ _ t

private lemma pinchedNF_prependBot_union {n d : ℕ} {i j : ULift.{u} (Fin (n + 2))}
    (hj : j ≠ ⊤)
    (p : ComposableArrows (SimplicialThickening.Path i j) d)
    (q : ComposableArrows (SimplicialThickening.Path j ⊤) d)
    (u : ComposableArrows (SimplicialThickening.Path i ⊤) d)
    (hu : ∀ t, (u.obj t).I = (p.obj t).I ∪ (q.obj t).I) :
    pinchedNF (prependBotChain u) = pinchedNF (prependBotChain q) := by
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (n + 1), ULift.up.{u} j'.castSucc = j := by
    rcases j with ⟨j⟩
    cases j using Fin.lastCases with
    | last => exact False.elim (hj rfl)
    | cast j' => exact ⟨j', rfl⟩
  have hj_le : j' ≤ pinchedMax (prependBotPath (q.obj 0)) :=
    le_pinchedMax (Set.mem_insert_of_mem _ (q.obj 0).left)
  have hm : pinchedMax (prependBotPath (u.obj 0)) = pinchedMax (prependBotPath (q.obj 0)) := by
    apply le_antisymm
    · rw [pinchedMax_le_iff]; intro k hk
      rcases Set.mem_insert_iff.1 hk with hbot | hu0
      · have hk0 : k = 0 := Fin.castSucc_injective _ (congrArg ULift.down hbot)
        rw [hk0]; exact Fin.zero_le _
      · rw [hu 0] at hu0
        rcases hu0 with hp | hq
        · exact (Fin.castSucc_le_castSucc_iff.1 ((p.obj 0).le_right _ hp)).trans hj_le
        · exact le_pinchedMax (Set.mem_insert_of_mem _ hq)
    · refine pinchedMax_mono fun z hz ↦ ?_
      rcases Set.mem_insert_iff.1 hz with rfl | hq
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (by rw [hu 0]; exact Or.inr hq)
  rw [pinchedNF_eq_iff]
  have hm' : pinchedMax ((prependBotChain u).obj 0) = pinchedMax ((prependBotChain q).obj 0) := by
    rw [prependBotChain_obj, prependBotChain_obj]; exact hm
  refine ⟨hm', fun t z hz ↦ ?_⟩
  rw [hm', prependBotChain_obj] at hz
  rw [prependBotChain_obj, prependBotChain_obj]
  simp only [prependBotPath, Set.mem_insert_iff, hu t, Set.mem_union]
  constructor
  · rintro (rfl | hp | hq)
    · exact Or.inl rfl
    · right
      have hzj : z ≤ ULift.up.{u} j'.castSucc := (p.obj t).le_right z hp
      have hjz : ULift.up.{u} j'.castSucc ≤ z :=
        (Fin.castSucc_le_castSucc_iff.2 hj_le).trans hz
      rw [le_antisymm hzj hjz]; exact (q.obj t).left
    · exact Or.inr hq
  · rintro (rfl | hq)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hq)

private def twoObjOfTop {n : ℕ} (a : ULift.{u} (Fin (n + 2))) : TwoObj.{u} :=
  if a = ⊤ then TwoObj.tgt else TwoObj.src

private lemma twoObjOfTop_eq_tgt {n : ℕ} {a : ULift.{u} (Fin (n + 2))} (h : a = ⊤) :
    twoObjOfTop a = TwoObj.tgt := by
  dsimp only [twoObjOfTop]; simp only [h, ↓reduceIte]

private lemma twoObjOfTop_eq_src {n : ℕ} {a : ULift.{u} (Fin (n + 2))} (h : a ≠ ⊤) :
    twoObjOfTop a = TwoObj.src := by
  dsimp only [twoObjOfTop]; simp only [h, ↓reduceIte]

private lemma twoObj_hom_eq_of {K : SSet.{u}}
    {x y : ForgetEnrichment SSet.{u} (twoObjCat.{u} K)} (a b : TwoObj.{u})
    (hx : x = ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) a)
    (hy : y = ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) b) :
    (x ⟶[SSet.{u}] y) =
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) a ⟶[SSet.{u}]
        ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) b) := by
  subst hx hy; rfl

private lemma twoObj_hom_ofTop_eq (K : SSet.{u}) {n : ℕ}
    {i j : ULift.{u} (Fin (n + 2))} (a b : TwoObj.{u})
    (hi : twoObjOfTop i = a) (hj : twoObjOfTop j = b) :
    (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop i) ⟶[SSet.{u}]
      ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop j)) =
    (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) a ⟶[SSet.{u}]
      ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) b) :=
  twoObj_hom_eq_of a b (congrArg _ hi) (congrArg _ hj)

private lemma subsingleton_of_eq_unit {X : SSet.{u}} (h : X = 𝟙_ SSet.{u})
    (d : SimplexCategoryᵒᵖ) : Subsingleton (X.obj d) :=
  (congrArg (fun Y : SSet.{u} ↦ Subsingleton (Y.obj d)) h).mpr
    (inferInstanceAs (Subsingleton PUnit.{u + 1}))

private lemma comp_eqToHom_cancel {A B C : SSet.{u}} (f : A ⟶ B) (h1 : B = C) (h2 : C = B) :
    (f ≫ eqToHom h1) ≫ eqToHom h2 = f := by subst h1; simp

private noncomputable def pinchedSimplexToRightMap {n : SimplexCategory} {K : SSet.{u}}
    (g : pinchedSimplex.{u}.obj n ⟶ K)
    (i : SimplicialThickening (ULift.{u} (Fin (n.len + 2)))) :
    (i ⟶[SSet.{u}] (⟨⊤⟩ : SimplicialThickening (ULift.{u} (Fin (n.len + 2))))) ⟶ K where
  app d := ↾fun x ↦ g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.len d) (prependBotChain x))
  naturality d₁ d₂ f := by
    ext x
    change g.app d₂ (_root_.Quotient.mk (pinchedSetoid.{u} n.len d₂) (prependBotChain _)) =
      (g.app d₁ ≫ K.map f)
        (_root_.Quotient.mk (pinchedSetoid.{u} n.len d₁) (prependBotChain x))
    have hnat := ConcreteCategory.congr_hom (g.naturality f)
      (_root_.Quotient.mk (pinchedSetoid.{u} n.len d₁) (prependBotChain x))
    refine Eq.trans ?_ hnat
    apply congrArg (g.app d₂); apply congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n.len d₂))
    refine ComposableArrows.ext (fun t ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    let y : ComposableArrows (SimplicialThickening.Path i.as ⊤) d₂.unop.len :=
      (i ⟶[SSet.{u}] ⟨⊤⟩).map f x
    let x' : ComposableArrows (SimplicialThickening.Path i.as ⊤) d₁.unop.len := x
    change (prependBotChain y).obj t = (prependBotChain x').obj (f.unop.toOrderHom t)
    rw [prependBotChain_obj, prependBotChain_obj]
    rfl

private noncomputable def pinchedSimplexToRightFun (n : SimplexCategory) (K : SSet.{u})
    (g : pinchedSimplex.{u}.obj n ⟶ K) :
    EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (n.len + 2))))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K)) where
  obj i := ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop i.as)
  map i j :=
    if hi : i.as = ⊤ then
      if hj : j.as = ⊤ then
        toUnit _ ≫ eqToHom (twoObj_hom_ofTop_eq K TwoObj.tgt TwoObj.tgt
          (twoObjOfTop_eq_tgt hi) (twoObjOfTop_eq_tgt hj)).symm
      else
        { app _ := ↾fun x ↦ False.elim <| hj (top_unique <|
            hi ▸ (x.obj 0).left_le j.as (x.obj 0).right)
          naturality _ _ _ := by
            ext x
            exact False.elim (hj (top_unique <| hi ▸ (x.obj 0).left_le j.as (x.obj 0).right)) }
    else if hj : j.as = ⊤ then
      (eqToHom (congrArg (fun a ↦ (i ⟶[SSet.{u}] SimplicialThickening.mk a)) hj) ≫
        pinchedSimplexToRightMap g i) ≫
        eqToHom (twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
          (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_tgt hj)).symm
    else
      toUnit _ ≫ eqToHom (twoObj_hom_ofTop_eq K TwoObj.src TwoObj.src
        (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_src hj)).symm
  map_id i := by
    ext d _
    by_cases hi : i.as = ⊤
    · exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.tgt TwoObj.tgt
        (twoObjOfTop_eq_tgt hi) (twoObjOfTop_eq_tgt hi)) d).elim _ _
    · exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.src TwoObj.src
        (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_src hi)) d).elim _ _
  map_comp i j k := by
    by_cases hi : i.as = ⊤
    · by_cases hk : k.as = ⊤
      · ext d _
        exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.tgt TwoObj.tgt
          (twoObjOfTop_eq_tgt hi) (twoObjOfTop_eq_tgt hk)) d).elim _ _
      · by_cases hj : j.as = ⊤
        · ext d ⟨_, y⟩
          exact False.elim (hk (top_unique <| hj ▸ (y.obj 0).left_le k.as (y.obj 0).right))
        · ext d ⟨x, _⟩
          exact False.elim (hj (top_unique <| hi ▸ (x.obj 0).left_le j.as (x.obj 0).right))
    · by_cases hk : k.as = ⊤
      · have hk_eq : k = ⟨⊤⟩ := by
          cases k; simp only [SimplicialThickening.mk.injEq]; exact hk
        subst hk_eq
        have he_ik :
            (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop i.as) ⟶[SSet.{u}]
              ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
                (twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2))))) = K :=
          twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
            (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_tgt rfl)
        rw [← cancel_mono (eqToHom he_ik)]
        by_cases hj : j.as = ⊤
        · have hj_eq : j = ⟨⊤⟩ := by
            cases j; simp only [SimplicialThickening.mk.injEq]; exact hj
          subst hj_eq
          let T : SSet.{u} :=
            SimplicialThickening.mk (⊤ : ULift.{u} (Fin (n.len + 2))) ⟶[SSet.{u}]
              SimplicialThickening.mk (⊤ : ULift.{u} (Fin (n.len + 2)))
          have he_tt :
              (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
                  (twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2)))) ⟶[SSet.{u}]
                ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
                  (twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2))))) = 𝟙_ SSet.{u} :=
            twoObj_hom_ofTop_eq K TwoObj.tgt TwoObj.tgt
              (twoObjOfTop_eq_tgt rfl) (twoObjOfTop_eq_tgt rfl)
          have h_rhs :
              (((pinchedSimplexToRightMap g i ≫ eqToHom he_ik.symm) ⊗ₘ
                (toUnit T ≫ eqToHom he_tt.symm)) ≫
                eComp SSet.{u} _ _ _) ≫ eqToHom he_ik =
              (pinchedSimplexToRightMap g i ⊗ₘ toUnit T) ≫ (ρ_ K).hom := by
            have h1 := twoObjOfTop_eq_src hi
            have h2 := twoObjOfTop_eq_tgt (n := n.len) (a := ⊤) rfl
            generalize twoObjOfTop i.as = a at h1 he_ik ⊢
            generalize twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2))) = b at h2 he_ik he_tt ⊢
            subst h1 h2
            ext d ⟨x, y⟩
            rfl
          dsimp only
          simp only [hi, ↓reduceDIte, eqToHom_refl, Category.id_comp]
          rw [Category.assoc]
          refine (congrArg (_ ≫ ·) (comp_eqToHom_cancel _ _ he_ik)).trans
            (Eq.trans ?_ h_rhs.symm)
          ext d ⟨x, y⟩
          change g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.len d) (prependBotChain _)) =
            g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.len d) (prependBotChain x))
          apply congrArg (g.app d)
          apply congrArg (_root_.Quotient.mk (pinchedSetoid.{u} n.len d))
          refine ComposableArrows.ext
            (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
            (fun _ _ ↦ Subsingleton.elim _ _)
          have hy : (y.obj t).I = {⊤} := by
            ext w; simp only [Set.mem_singleton_iff]
            exact ⟨fun hw ↦ top_unique ((y.obj t).left_le w hw),
              fun hw ↦ hw ▸ (y.obj t).right⟩
          let xy : ComposableArrows (SimplicialThickening.Path i.as ⊤) d.unop.len :=
            (eComp SSet.{u} i ⟨⊤⟩ ⟨⊤⟩).app d (x, y)
          let x' : ComposableArrows (SimplicialThickening.Path i.as ⊤) d.unop.len := x
          change z ∈ ((prependBotChain xy).obj t).I ↔ z ∈ ((prependBotChain x').obj t).I
          rw [prependBotChain_obj, prependBotChain_obj]
          simp only [prependBotPath, Set.mem_insert_iff]
          change z = ⊥ ∨ z ∈ (x'.obj t).I ∪ (y.obj t).I ↔ z = ⊥ ∨ z ∈ (x'.obj t).I
          rw [hy]
          exact ⟨fun h ↦ h.elim Or.inl fun h' ↦
              h'.elim Or.inr fun hw ↦ Or.inr (hw ▸ (x.obj t).right),
            fun h ↦ h.elim Or.inl fun hx ↦ Or.inr (Or.inl hx)⟩
        · let S : SSet.{u} := i ⟶[SSet.{u}] j
          have he_ij :
              (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop i.as) ⟶[SSet.{u}]
                ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop j.as)) =
                𝟙_ SSet.{u} :=
            twoObj_hom_ofTop_eq K TwoObj.src TwoObj.src
              (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_src hj)
          have he_jk :
              (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop j.as) ⟶[SSet.{u}]
                ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
                  (twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2))))) = K :=
            twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
              (twoObjOfTop_eq_src hj) (twoObjOfTop_eq_tgt rfl)
          have h_rhs :
              (((toUnit S ≫ eqToHom he_ij.symm) ⊗ₘ
                (pinchedSimplexToRightMap g j ≫ eqToHom he_jk.symm)) ≫
                eComp SSet.{u} _ _ _) ≫ eqToHom he_ik =
              (toUnit S ⊗ₘ pinchedSimplexToRightMap g j) ≫ (λ_ K).hom := by
            have h1 := twoObjOfTop_eq_src hi
            have h2 := twoObjOfTop_eq_src hj
            have h3 := twoObjOfTop_eq_tgt (n := n.len) (a := ⊤) rfl
            generalize twoObjOfTop i.as = a at h1 he_ik he_ij ⊢
            generalize twoObjOfTop j.as = b at h2 he_ij he_jk ⊢
            generalize twoObjOfTop (⊤ : ULift.{u} (Fin (n.len + 2))) = c at h3 he_ik he_jk ⊢
            subst h1 h2 h3
            ext d ⟨x, y⟩
            rfl
          dsimp only
          simp only [hi, hj, ↓reduceDIte, eqToHom_refl, Category.id_comp]
          rw [Category.assoc]
          refine (congrArg (_ ≫ ·) (comp_eqToHom_cancel _ _ he_ik)).trans
            (Eq.trans ?_ h_rhs.symm)
          ext d ⟨x, y⟩
          change g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.len d) (prependBotChain _)) =
            g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.len d) (prependBotChain y))
          apply congrArg (g.app d)
          exact _root_.Quotient.sound
            (pinchedNF_prependBot_union hj x y ((eComp SSet.{u} i j ⟨⊤⟩).app d (x, y))
              (fun _ ↦ rfl))
      · ext d _
        exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.src TwoObj.src
          (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_src hk)) d).elim _ _

private lemma pinchedSimplexToRightFun_map_top {n : SimplexCategory} {K : SSet.{u}}
    (g : pinchedSimplex.{u}.obj n ⟶ K)
    {i : SimplicialThickening (ULift.{u} (Fin (n.len + 2)))} (hi : i.as ≠ ⊤)
    (e : ((pinchedSimplexToRightFun n K g).obj i ⟶[SSet.{u}]
      (pinchedSimplexToRightFun n K g).obj ⟨⊤⟩) = K) :
    (pinchedSimplexToRightFun n K g).map i ⟨⊤⟩ ≫ eqToHom e =
      pinchedSimplexToRightMap g i := by
  dsimp only [pinchedSimplexToRightFun]
  simp only [hi, ↓reduceDIte, eqToHom_refl, Category.id_comp]
  exact comp_eqToHom_cancel (pinchedSimplexToRightMap g i) _ e

private noncomputable def pinchedSimplexToRightApp (n : SimplexCategory) (K : SSet.{u})
    (g : pinchedSimplex.{u}.obj n ⟶ K) :
    (pinchedRightSubcomplex.{u} K).obj (op n) := by
  refine ⟨pinchedSimplexToRightFun n K g, ?_⟩
  rcases n with ⟨n⟩
  let F : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)) _⦋n + 1⦌ :=
    pinchedSimplexToRightFun ⦋n⦌ K g
  refine (SSet.mem_rightMappingSpace_iff
    (X := CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K))
    (n := n) F).2 ⟨?_, ?_⟩
  · have hsrc (i : SimplicialThickening (ULift.{u} (Fin (n + 1)))) :
        ((CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)).map
          (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
          ((SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
            (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src))).obj i =
          ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src :=
      (SimplicialNerve.vertexEquiv_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) fun i j ↦ ?_
    · have hi : (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap i.as ≠ ⊤ := by
        rcases i with ⟨⟨i⟩⟩
        intro h
        exact Fin.succAbove_ne (Fin.last (n + 1)) i (congrArg ULift.down h)
      change ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
          (twoObjOfTop ((SimplexCategory.δ (Fin.last (n + 1))).toOrderHom.uliftMap i.as)) = _
      exact (congrArg _ (twoObjOfTop_eq_src hi)).trans (hsrc i).symm
    · ext d _
      exact (subsingleton_of_eq_unit
        (twoObj_hom_eq_of TwoObj.src TwoObj.src (hsrc i) (hsrc j)) d).elim _ _
  · have htgt (i : SimplicialThickening (ULift.{u} (Fin 1))) :
        ((SimplicialNerve.vertexEquiv
          (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
            (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt)).obj i =
          ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt := by
      rcases i with ⟨⟨i⟩⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      exact (SimplicialNerve.vertexEquiv_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)
    refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) fun i j ↦ ?_
    · rcases i with ⟨⟨i⟩⟩
      obtain rfl : i = 0 := Fin.eq_zero i
      change ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K)
          (twoObjOfTop (⊤ : ULift.{u} (Fin (n + 2)))) = _
      exact (congrArg _ (twoObjOfTop_eq_tgt rfl)).trans (htgt ⟨⟨0⟩⟩).symm
    · ext d _
      exact (subsingleton_of_eq_unit
        (twoObj_hom_eq_of TwoObj.tgt TwoObj.tgt (htgt i) (htgt j)) d).elim _ _

private lemma pinchedRight_obj_eq_top {n : SimplexCategory} {K : SSet.{u}}
    (σ : (pinchedRightSubcomplex.{u} K).obj (op n)) :
    σ.1.obj ⟨⊤⟩ = ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt := by
  rcases n with ⟨n⟩
  let F : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)) _⦋n + 1⦌ := σ.1
  have hσ : F ∈ ((CategoryTheory.simplicialNerveFunctor.{u, u}.obj
      (twoObjCat.{u} K)).rightMappingSpace _ _).obj (op ⦋n⦌) := σ.2
  have hmem := (SSet.mem_rightMappingSpace_iff
    (X := CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K))
    (n := n) F).1 hσ
  have h1 := congrArg
    (fun φ : (SimplicialNerve (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))) _⦋0⦌ ↦
      φ.obj ⟨ULift.up (0 : Fin 1)⟩) hmem.2
  exact h1.trans ((SimplicialNerve.vertexEquiv_apply _ _).symm.trans (Equiv.apply_symm_apply _ _))

private lemma pinchedRight_obj_eq_of_ne_top {n : SimplexCategory} {K : SSet.{u}}
    (σ : (pinchedRightSubcomplex.{u} K).obj (op n))
    {i : ULift.{u} (Fin (n.len + 2))} (hi : i ≠ ⊤) :
    σ.1.obj ⟨i⟩ = ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src := by
  rcases n with ⟨n⟩
  let F : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K)) _⦋n + 1⦌ := σ.1
  have hσ : F ∈ ((CategoryTheory.simplicialNerveFunctor.{u, u}.obj
      (twoObjCat.{u} K)).rightMappingSpace _ _).obj (op ⦋n⦌) := σ.2
  have hmem := (SSet.mem_rightMappingSpace_iff
    (X := CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} K))
    (n := n) F).1 hσ
  rcases i with ⟨i⟩
  cases i using Fin.lastCases with
  | last => exact False.elim (hi rfl)
  | cast k =>
    have h1 := congrArg
      (fun φ : (SimplicialNerve (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))) _⦋n⦌ ↦
        φ.obj ⟨ULift.up k⟩) hmem.1
    have h0 : F.obj ⟨ULift.up k.castSucc⟩ =
        F.obj ⟨ULift.up ((Fin.last (n + 1)).succAbove k)⟩ :=
      congrArg (fun a ↦ F.obj ⟨ULift.up a⟩) (congrFun Fin.succAbove_last k).symm
    exact h0.trans (h1.trans
      ((SimplicialNerve.vertexEquiv_apply _ _).symm.trans (Equiv.apply_symm_apply _ _)))

private lemma joinVertex_uliftMap_ne_top {m n : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌)
    {a : ULift.{u} (Fin (n + 2))} (ha : a ≠ ⊤) :
    (SimplexCategory.joinVertex.map α).toOrderHom.uliftMap a ≠ ⊤ := by
  rcases a with ⟨a⟩
  cases a using Fin.lastCases with
  | last => exact False.elim (ha rfl)
  | cast k =>
    intro h
    exact Fin.castSucc_ne_last _ (congrArg ULift.down
      ((congrArg ULift.up (SimplexCategory.joinVertex_map_castSucc α k)).symm.trans h))

private lemma rightToPinchedSimplex_wellDef {n : SimplexCategory} {K : SSet.{u}}
    (σ : (pinchedRightSubcomplex.{u} K).obj (op n))
    (e : (σ.1.obj ⟨⊥⟩ ⟶[SSet.{u}] σ.1.obj ⟨⊤⟩) = K)
    (d : SimplexCategoryᵒᵖ) (x : (nerve (PinchedPath.{u} n.len)).obj d) :
    (σ.1.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom e).app d (pinchedNF x) =
      (σ.1.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom e).app d x := by
  let F := σ.1
  let m₀ : ULift.{u} (Fin (n.len + 2)) := ULift.up.{u} (pinchedMax (x.obj 0)).castSucc
  have hm₀_ne : m₀ ≠ ⊤ := fun h ↦ Fin.castSucc_ne_last _ (congrArg ULift.down h)
  let xL : ComposableArrows (SimplicialThickening.Path (⊥ : ULift.{u} (Fin (n.len + 2))) m₀)
      d.unop.len :=
    SimplicialThickening.chainMk
      (fun t ↦ ⟨{z | z ∈ (x.obj t).I ∧ z ≤ m₀}, ⟨(x.obj t).left, bot_le⟩,
        ⟨SimplicialThickening.monotone_chain x (Fin.zero_le t)
          (pinchedMax_mem (x.obj 0)), le_rfl⟩, fun _ _ ↦ bot_le, fun _ hz ↦ hz.2⟩)
      (fun _ _ h _ hz ↦ ⟨SimplicialThickening.monotone_chain x h hz.1, hz.2⟩)
  let xL0 : ComposableArrows (SimplicialThickening.Path (⊥ : ULift.{u} (Fin (n.len + 2))) m₀)
      d.unop.len :=
    SimplicialThickening.chainMk
      (fun _ ↦ ⟨{⊥, m₀}, Or.inl rfl, Or.inr rfl, fun _ _ ↦ bot_le,
        fun _ hz ↦ hz.elim (fun h ↦ h ▸ bot_le) (fun h ↦ h ▸ le_rfl)⟩)
      (fun _ _ _ ↦ subset_rfl)
  let xR : ComposableArrows (SimplicialThickening.Path m₀ (⊤ : ULift.{u} (Fin (n.len + 2))))
      d.unop.len :=
    SimplicialThickening.chainMk
      (fun t ↦ ⟨{z | z ∈ (x.obj t).I ∧ m₀ ≤ z},
        ⟨SimplicialThickening.monotone_chain x (Fin.zero_le t)
          (pinchedMax_mem (x.obj 0)), le_rfl⟩,
        ⟨(x.obj t).right, le_top⟩, fun _ hz ↦ hz.2, fun _ _ ↦ le_top⟩)
      (fun _ _ h _ hz ↦ ⟨SimplicialThickening.monotone_chain x h hz.1, hz.2⟩)
  have hxL (t : Fin (d.unop.len + 1)) : (xL.obj t).I = {z | z ∈ (x.obj t).I ∧ z ≤ m₀} :=
    congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)
  have hxL0 (t : Fin (d.unop.len + 1)) : (xL0.obj t).I = {⊥, m₀} :=
    congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)
  have hxR (t : Fin (d.unop.len + 1)) : (xR.obj t).I = {z | z ∈ (x.obj t).I ∧ m₀ ≤ z} :=
    congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)
  let p1 : ((SimplicialThickening.mk (⊥ : _) ⟶[SSet.{u}] SimplicialThickening.mk m₀) ⊗
      (SimplicialThickening.mk m₀ ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : _))).obj d :=
    (xL0, xR)
  let p2 : ((SimplicialThickening.mk (⊥ : _) ⟶[SSet.{u}] SimplicialThickening.mk m₀) ⊗
      (SimplicialThickening.mk m₀ ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : _))).obj d :=
    (xL, xR)
  have hcomp_x : (eComp SSet.{u} (SimplicialThickening.mk (⊥ : _))
      (SimplicialThickening.mk m₀) (SimplicialThickening.mk ⊤)).app d p2 = x := by
    refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
      (fun _ _ ↦ rfl)
    change z ∈ (xL.obj t).I ∪ (xR.obj t).I ↔ z ∈ (x.obj t).I
    rw [hxL t, hxR t]; simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ hz.elim And.left And.left, fun hz ↦
      (le_total z m₀).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩)⟩
  have hcomp_nf : (eComp SSet.{u} (SimplicialThickening.mk (⊥ : _))
      (SimplicialThickening.mk m₀) (SimplicialThickening.mk ⊤)).app d p1 = pinchedNF x := by
    refine ComposableArrows.ext (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
      (fun _ _ ↦ rfl)
    let x' : ComposableArrows (PinchedPath.{u} n.len) d.unop.len := x
    change z ∈ (xL0.obj t).I ∪ (xR.obj t).I ↔ z ∈ ((pinchedNF x').obj t).I
    rw [pinchedNF_obj_I, hxL0 t, hxR t]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have h0 := SimplicialThickening.monotone_chain x' (Fin.zero_le t) (pinchedMax_mem (x'.obj 0))
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim Or.inl fun hm ↦
        Or.inr ⟨hm.symm.le, hm ▸ h0⟩) (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩),
      fun h ↦ h.elim (fun hb ↦ Or.inl (Or.inl hb)) (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩)⟩
  have hEq : (F.map ⟨⊥⟩ ⟨m₀⟩).app d xL0 = (F.map ⟨⊥⟩ ⟨m₀⟩).app d xL :=
    (subsingleton_of_eq_unit (twoObj_hom_eq_of TwoObj.src TwoObj.src
      (pinchedRight_obj_eq_of_ne_top σ bot_ne_top)
      (pinchedRight_obj_eq_of_ne_top σ hm₀_ne)) d).elim _ _
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.map_comp ⟨⊥⟩ ⟨m₀⟩ ⟨⊤⟩) d) p1
  have h2 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.map_comp ⟨⊥⟩ ⟨m₀⟩ ⟨⊤⟩) d) p2
  have hpair : ((F.map ⟨⊥⟩ ⟨m₀⟩ ⊗ₘ F.map ⟨m₀⟩ ⟨⊤⟩).app d p1) =
      ((F.map ⟨⊥⟩ ⟨m₀⟩ ⊗ₘ F.map ⟨m₀⟩ ⟨⊤⟩).app d p2) := Prod.ext hEq rfl
  change (eqToHom e).app d ((F.map ⟨⊥⟩ ⟨⊤⟩).app d (pinchedNF x)) =
    (eqToHom e).app d ((F.map ⟨⊥⟩ ⟨⊤⟩).app d x)
  apply congrArg ((eqToHom e).app d)
  rw [← hcomp_nf, ← hcomp_x]
  exact h1.trans <| Eq.trans (congrArg
    ((eComp SSet.{u} (F.obj ⟨⊥⟩) (F.obj ⟨m₀⟩) (F.obj ⟨⊤⟩)).app d) hpair) h2.symm

private noncomputable def rightToPinchedSimplexApp (n : SimplexCategory) (K : SSet.{u})
    (σ : (pinchedRightSubcomplex.{u} K).obj (op n)) : pinchedSimplex.{u}.obj n ⟶ K :=
  let e : (σ.1.obj ⟨⊥⟩ ⟶[SSet.{u}] σ.1.obj ⟨⊤⟩) = K :=
    twoObj_hom_eq_of TwoObj.src TwoObj.tgt
      (pinchedRight_obj_eq_of_ne_top σ bot_ne_top) (pinchedRight_obj_eq_top σ)
  let φ : (nerve (PinchedPath.{u} n.len)) ⟶ K := σ.1.map ⟨⊥⟩ ⟨⊤⟩ ≫ eqToHom e
  { app d := ↾_root_.Quotient.lift (s := pinchedSetoid.{u} n.len d) (φ.app d) fun x y hxy ↦ by
      have hx : φ.app d (pinchedNF x) = φ.app d x := rightToPinchedSimplex_wellDef σ e d x
      have hy : φ.app d (pinchedNF y) = φ.app d y := rightToPinchedSimplex_wellDef σ e d y
      rw [← hx, ← hy, hxy]
    naturality d₁ d₂ f := by
      ext qx; induction qx using _root_.Quotient.inductionOn with | h x =>
      exact ConcreteCategory.congr_hom (φ.naturality f) x }

private lemma pinchedNF_prependBot_push {m n d : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (k : Fin (n + 1))
    (x : ComposableArrows (SimplicialThickening.Path (ULift.up.{u} k.castSucc) ⊤) d)
    (y : ComposableArrows (SimplicialThickening.Path
      ((SimplexCategory.joinVertex.map α).toOrderHom.uliftMap (ULift.up.{u} k.castSucc)) ⊤) d)
    (hyI : ∀ t, (y.obj t).I =
      (SimplexCategory.joinVertex.map α).toOrderHom.uliftMap '' (x.obj t).I) :
    pinchedNF (prependBotChain y) =
    pinchedNF (pinchedPushChain α (prependBotChain x)) := by
  have hfj : (SimplexCategory.joinVertex.map α).toOrderHom.uliftMap
      (⊤ : ULift.{u} (Fin (n + 2))) = ⊤ :=
    congrArg ULift.up (SimplexCategory.joinVertex_map_last α)
  let mkP (t : Fin (d + 1)) : SimplicialThickening.Path
      ((SimplexCategory.joinVertex.map α).toOrderHom.uliftMap (ULift.up.{u} k.castSucc)) ⊤ :=
    { I := (SimplexCategory.joinVertex.map α).toOrderHom.uliftMap '' (x.obj t).I
      left := ⟨_, (x.obj t).left, rfl⟩
      right := ⟨⊤, (x.obj t).right, hfj⟩
      left_le _ hw := by
        rcases hw with ⟨w, hw, rfl⟩; exact OrderHom.monotone _ ((x.obj t).left_le w hw)
      le_right _ _ := le_top }
  have hy (t : Fin (d + 1)) : y.obj t = mkP t := SimplicialThickening.Path.ext (hyI t)
  have hpy (t : Fin (d + 1)) : (prependBotChain y).obj t = prependBotPath (mkP t) :=
    (prependBotChain_obj y t).trans (congrArg prependBotPath (hy t))
  rw [pinchedNF_eq_iff]
  have hmax : pinchedMax (prependBotPath (mkP 0)) =
      α.toOrderHom (pinchedMax (prependBotPath (x.obj 0))) := by
    rw [← pinchedMax_pinchedPushPath α (prependBotPath (x.obj 0))]
    apply le_antisymm
    · refine pinchedMax_mono fun z hz ↦ ?_
      rcases Set.mem_insert_iff.1 hz with rfl | ⟨w, hw, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨w, Set.mem_insert_of_mem _ hw, rfl⟩
    · rw [pinchedMax_le_iff]; intro r hr
      rcases Set.mem_insert_iff.1 hr with hbot | ⟨w, hw, heq⟩
      · have hr0 : r = 0 := Fin.castSucc_injective _ (congrArg ULift.down hbot)
        rw [hr0]; exact Fin.zero_le _
      · rcases Set.mem_insert_iff.1 hw with rfl | hw'
        · have h0 : α.toOrderHom 0 = r := Fin.castSucc_injective _
            ((SimplexCategory.joinVertex_map_castSucc α 0).symm.trans (congrArg ULift.down heq))
          rw [← h0]
          exact (α.toOrderHom.monotone (Fin.zero_le k)).trans (le_pinchedMax
            (Set.mem_insert_of_mem _ ⟨ULift.up k.castSucc, (x.obj 0).left,
              congrArg ULift.up (SimplexCategory.joinVertex_map_castSucc α k)⟩))
        · exact le_pinchedMax (Set.mem_insert_of_mem _ ⟨w, hw', heq⟩)
  refine ⟨?_, fun t z hz ↦ ?_⟩
  · exact (congrArg pinchedMax (hpy 0)).trans (hmax.trans
      ((pinchedMax_pinchedPushPath α (prependBotPath (x.obj 0))).symm.trans
        (congrArg pinchedMax ((congrArg (pinchedPushPath α) (prependBotChain_obj x 0)).symm.trans
          (pinchedPushChain_obj α (prependBotChain x) 0).symm))))
  · rw [hpy 0, hmax] at hz
    rw [hpy t, pinchedPushChain_obj, prependBotChain_obj]
    simp only [mkP, prependBotPath, pinchedPushPath, Set.mem_insert_iff]
    refine ⟨fun h ↦ h.elim Or.inl
      (fun ⟨w, hw, hweq⟩ ↦ Or.inr ⟨w, Or.inr hw, hweq⟩), ?_⟩
    rintro (rfl | ⟨w, rfl | hw, rfl⟩)
    · exact Or.inl rfl
    · right
      have hbot : (SimplexCategory.joinVertex.map α).toOrderHom.uliftMap
          (⊥ : ULift.{u} (Fin (n + 2))) = ULift.up (α.toOrderHom 0).castSucc :=
        congrArg ULift.up (SimplexCategory.joinVertex_map_castSucc α 0)
      have hle : α.toOrderHom (pinchedMax (prependBotPath (x.obj 0))) ≤ α.toOrderHom 0 :=
        Fin.castSucc_le_castSucc_iff.1 (hz.trans_eq hbot)
      have hk_le : k ≤ pinchedMax (prependBotPath (x.obj 0)) :=
        le_pinchedMax (Set.mem_insert_of_mem _ (x.obj 0).left)
      have hfk : α.toOrderHom k = α.toOrderHom 0 :=
        le_antisymm ((α.toOrderHom.monotone hk_le).trans hle)
          (α.toOrderHom.monotone (Fin.zero_le k))
      refine ⟨ULift.up k.castSucc, (x.obj t).left, Eq.trans ?_ hbot.symm⟩
      apply ULift.ext
      change (SimplexCategory.joinVertex.map α).toOrderHom k.castSucc = (α.toOrderHom 0).castSucc
      rw [SimplexCategory.joinVertex_map_castSucc, hfk]
    · exact Or.inr ⟨w, hw, rfl⟩

private lemma pinchedRight_right_inv (n : ℕ) (K : SSet.{u})
    (σ : (pinchedRightSubcomplex.{u} K).obj (op ⦋n⦌)) :
    pinchedSimplexToRightApp ⦋n⦌ K (rightToPinchedSimplexApp ⦋n⦌ K σ) = σ := by
  apply Subtype.ext
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2))))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K)) := σ.1
  change pinchedSimplexToRightFun ⦋n⦌ K (rightToPinchedSimplexApp ⦋n⦌ K σ) = F
  have hobj (i : SimplicialThickening (ULift.{u} (Fin (n + 2)))) :
      (pinchedSimplexToRightFun ⦋n⦌ K (rightToPinchedSimplexApp ⦋n⦌ K σ)).obj i =
        F.obj i := by
    change ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) (twoObjOfTop i.as) = F.obj i
    by_cases hi : i.as = ⊤
    · rcases i with ⟨a⟩; dsimp only at hi; subst hi
      exact (congrArg _ (twoObjOfTop_eq_tgt rfl)).trans (pinchedRight_obj_eq_top σ).symm
    · exact (congrArg _ (twoObjOfTop_eq_src hi)).trans (pinchedRight_obj_eq_of_ne_top σ hi).symm
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ hobj i) fun i j ↦ ?_
  by_cases htop_i : i.as = ⊤
  · by_cases htop_j : j.as = ⊤
    · rcases i with ⟨a⟩; rcases j with ⟨b⟩; dsimp only at htop_i htop_j
      subst htop_i htop_j; ext d _
      exact (subsingleton_of_eq_unit (twoObj_hom_eq_of TwoObj.tgt TwoObj.tgt
        (pinchedRight_obj_eq_top σ) (pinchedRight_obj_eq_top σ)) d).elim _ _
    · ext d x; exact False.elim
        (htop_j (top_unique <| htop_i ▸ (x.obj 0).left_le j.as (x.obj 0).right))
  · by_cases htop_j : j.as = ⊤
    · rcases j with ⟨b⟩; dsimp only at htop_j; subst htop_j
      have hbot := pinchedRight_obj_eq_of_ne_top σ bot_ne_top
      have htop := pinchedRight_obj_eq_top σ
      have hi_src := pinchedRight_obj_eq_of_ne_top σ htop_i
      have he_src_tgt : (F.obj ⟨⊥⟩ ⟶[SSet.{u}] F.obj ⟨⊤⟩) = K :=
        twoObj_hom_eq_of TwoObj.src TwoObj.tgt hbot htop
      have he_i_tgt : (F.obj i ⟶[SSet.{u}] F.obj ⟨⊤⟩) = K :=
        twoObj_hom_eq_of TwoObj.src TwoObj.tgt hi_src htop
      refine (cancel_mono (eqToHom he_i_tgt)).1 ?_
      rw [Category.assoc, eqToHom_trans]
      refine (pinchedSimplexToRightFun_map_top (n := ⦋n⦌) (K := K) _ htop_i _).trans ?_
      ext d x
      let p0 : (SimplicialThickening.mk (⊥ : _) ⟶[SSet.{u}] i).obj d :=
        SimplicialThickening.chainMk
          (fun _ ↦ ⟨{⊥, i.as}, Or.inl rfl, Or.inr rfl, fun _ _ ↦ bot_le,
            fun _ hz ↦ hz.elim (fun h ↦ h ▸ bot_le) (fun h ↦ h ▸ le_rfl)⟩)
          (fun _ _ _ ↦ subset_rfl)
      have hp0 (t : Fin (d.unop.len + 1)) : (p0.obj t).I = {⊥, i.as} :=
        congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj _ _ t)
      let px : ((SimplicialThickening.mk (⊥ : _) ⟶[SSet.{u}] i) ⊗
          (i ⟶[SSet.{u}] (⟨⊤⟩ : _))).obj d := (p0, x)
      have hcomp_eq : (eComp SSet.{u} ⟨⊥⟩ i ⟨⊤⟩).app d px = prependBotChain x := by
        refine ComposableArrows.ext
          (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_)) (fun _ _ ↦ rfl)
        let c : ComposableArrows (PinchedPath.{u} n) d.unop.len :=
          (eComp SSet.{u} ⟨⊥⟩ i ⟨⊤⟩).app d px
        let x' : ComposableArrows (SimplicialThickening.Path i.as ⊤) d.unop.len := x
        change z ∈ (c.obj t).I ↔ z ∈ ((prependBotChain x').obj t).I
        rw [prependBotChain_obj]
        change z ∈ (p0.obj t).I ∪ (x'.obj t).I ↔ z ∈ (prependBotPath (x'.obj t)).I
        rw [hp0 t]
        simp only [prependBotPath, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim Or.inl fun h'' ↦
            Or.inr (h'' ▸ (x'.obj t).left)) Or.inr,
          fun h ↦ h.elim (fun h' ↦ Or.inl (Or.inl h')) Or.inr⟩
      have hmc := ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.map_comp ⟨⊥⟩ i ⟨⊤⟩) d) px
      have hlid : ∀ (a : (F.obj i ⟶[SSet.{u}] F.obj ⟨⊤⟩).obj d)
          (b : (F.obj ⟨⊥⟩ ⟶[SSet.{u}] F.obj i).obj d),
          (eqToHom he_src_tgt).app d
            ((eComp SSet.{u} (F.obj ⟨⊥⟩) (F.obj i) (F.obj ⟨⊤⟩)).app d (b, a)) =
          (eqToHom he_i_tgt).app d a := by
        intro a b
        have h1 : F.obj ⟨⊥⟩ =
            ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src := hbot
        have h2 : F.obj i =
            ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src := hi_src
        have h3 : F.obj ⟨⊤⟩ =
            ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt := htop
        generalize F.obj ⟨⊥⟩ = A at h1 b he_src_tgt ⊢
        generalize F.obj i = B at h2 a b he_i_tgt ⊢
        generalize F.obj ⟨⊤⟩ = C at h3 a he_src_tgt he_i_tgt ⊢
        subst h1 h2 h3; rfl
      change (eqToHom he_src_tgt).app d ((F.map ⟨⊥⟩ ⟨⊤⟩).app d (prependBotChain x)) =
        (eqToHom he_i_tgt).app d ((F.map i ⟨⊤⟩).app d x)
      rw [← hcomp_eq]
      exact (congrArg ((eqToHom he_src_tgt).app d) hmc).trans
        (hlid ((F.map i ⟨⊤⟩).app d x) ((F.map ⟨⊥⟩ i).app d p0))
    · ext d _
      exact (subsingleton_of_eq_unit (twoObj_hom_eq_of TwoObj.src TwoObj.src
        (pinchedRight_obj_eq_of_ne_top σ htop_i)
        (pinchedRight_obj_eq_of_ne_top σ htop_j)) d).elim _ _

private lemma path_I_eqToHom_top {m d : ℕ} {a b : ULift.{u} (Fin (m + 2))} (hb : b = ⊤)
    (x : ComposableArrows (SimplicialThickening.Path a b) d) (t : Fin (d + 1)) :
    (((eqToHom (congrArg (fun c ↦
      (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk c)) hb)).app (op ⦋d⦌)
        x).obj t).I = (x.obj t).I := by
  subst hb; rfl

private lemma twoObjCatFunctor_map_eqToHom {K L : SSet.{u}} (h : K ⟶ L) {a b : TwoObj}
    (ha : a = TwoObj.src) (hb : b = TwoObj.tgt)
    (heK : ((ForgetEnrichment.of SSet.{u} a : ForgetEnrichment SSet.{u} (twoObjCat K)) ⟶[SSet.{u}]
      ForgetEnrichment.of SSet.{u} b) = K)
    (heL : ((ForgetEnrichment.of SSet.{u} a : ForgetEnrichment SSet.{u} (twoObjCat L)) ⟶[SSet.{u}]
      ForgetEnrichment.of SSet.{u} b) = L) :
    (twoObjCatFunctor.{u}.map h).map (ForgetEnrichment.of SSet.{u} a)
      (ForgetEnrichment.of SSet.{u} b) ≫ eqToHom heL = eqToHom heK ≫ h := by
  subst ha hb; change h ≫ eqToHom rfl = eqToHom rfl ≫ h; simp

private lemma pinchedRight_nat_app {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (K : SSet.{u})
    (g : pinchedSimplex.{u}.obj ⦋m⦌ ⟶ K) :
    pinchedSimplexToRightApp ⦋n⦌ K (pinchedSimplex.{u}.map f ≫ g) =
      (pinchedRight.{u}.obj K).map f.op (pinchedSimplexToRightApp ⦋m⦌ K g) := by
  apply Subtype.ext
  let L : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2))))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K)) :=
    pinchedSimplexToRightFun ⦋n⦌ K (pinchedSimplex.{u}.map f ≫ g)
  let R : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 2))))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K)) :=
    (SimplicialThickening.functor (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap).comp
      SSet.{u} (pinchedSimplexToRightFun ⦋m⦌ K g)
  change L = R
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) fun i j ↦ ?_
  · rcases i with ⟨⟨i⟩⟩
    cases i using Fin.lastCases with
    | last =>
      have hlast : (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap
          (⊤ : ULift.{u} (Fin (n + 2))) = ⊤ :=
        congrArg ULift.up (SimplexCategory.joinVertex_map_last f)
      exact congrArg (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K))
        ((twoObjOfTop_eq_tgt rfl).trans (twoObjOfTop_eq_tgt hlast).symm)
    | cast k =>
      have h1 : ULift.up.{u} k.castSucc ≠ ⊤ := fun h ↦
        Fin.castSucc_ne_last k (congrArg ULift.down h)
      exact congrArg (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K))
        ((twoObjOfTop_eq_src h1).trans (twoObjOfTop_eq_src (joinVertex_uliftMap_ne_top f h1)).symm)
  · by_cases hi : i.as = ⊤
    · by_cases hj : j.as = ⊤
      · have hfi : (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap i.as = ⊤ :=
          (congrArg _ hi).trans (congrArg ULift.up (SimplexCategory.joinVertex_map_last _))
        have hfj : (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap j.as = ⊤ :=
          (congrArg _ hj).trans (congrArg ULift.up (SimplexCategory.joinVertex_map_last _))
        ext d _
        exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.tgt TwoObj.tgt
          (twoObjOfTop_eq_tgt hfi) (twoObjOfTop_eq_tgt hfj)) d).elim _ _
      · ext d x
        exact False.elim (hj (top_unique <| hi ▸ (x.obj 0).left_le j.as (x.obj 0).right))
    · by_cases hj : j.as = ⊤
      · rcases j with ⟨b⟩; dsimp only at hj; subst hj
        rcases i with ⟨⟨i⟩⟩
        cases i using Fin.lastCases with
        | last => exact False.elim (hi rfl)
        | cast k =>
          let a : ULift.{u} (Fin (m + 2)) :=
            (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap (ULift.up k.castSucc)
          let b : ULift.{u} (Fin (m + 2)) :=
            (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap (⊤ : ULift.{u} (Fin (n + 2)))
          have hfj : b = ⊤ := congrArg ULift.up (SimplexCategory.joinVertex_map_last f)
          have hfk_ne : a ≠ ⊤ := joinVertex_uliftMap_ne_top f hi
          have he_rhs :
              ((pinchedSimplexToRightFun ⦋m⦌ K g).obj ⟨a⟩ ⟶[SSet.{u}]
                (pinchedSimplexToRightFun ⦋m⦌ K g).obj ⟨b⟩) = K :=
            twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
              (twoObjOfTop_eq_src hfk_ne) (twoObjOfTop_eq_tgt hfj)
          refine (cancel_mono (eqToHom he_rhs)).1 ?_
          refine ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (eqToHom_trans _ _))).trans ?_
          refine (pinchedSimplexToRightFun_map_top (n := ⦋n⦌) (K := K) _ hi _).trans ?_
          have h_rhs_map :
              (pinchedSimplexToRightFun ⦋m⦌ K g).map ⟨a⟩ ⟨b⟩ ≫ eqToHom he_rhs =
              eqToHom (congrArg (fun c ↦
                  (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk c)) hfj) ≫
                pinchedSimplexToRightMap g ⟨a⟩ := by
            dsimp only [pinchedSimplexToRightFun]; simp only [hfk_ne, hfj, ↓reduceDIte]
            exact comp_eqToHom_cancel _ _ he_rhs
          refine Eq.trans ?_
            ((congrArg (_ ≫ ·) h_rhs_map.symm).trans (Category.assoc _ _ _).symm)
          ext d x
          let y : ComposableArrows (SimplicialThickening.Path a ⊤) d.unop.len :=
            (eqToHom (congrArg (fun c ↦
              (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk c)) hfj)).app d
              (((SimplicialThickening.functor
                (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap).map
                  ⟨ULift.up k.castSucc⟩ ⟨⊤⟩).app d x)
          have hy : ∀ t, (y.obj t).I =
              (SimplexCategory.joinVertex.map f).toOrderHom.uliftMap '' (x.obj t).I :=
            fun t ↦ path_I_eqToHom_top hfj _ t
          change g.app d (_root_.Quotient.mk (pinchedSetoid.{u} m d)
              (pinchedPushChain f (prependBotChain x))) =
            g.app d (_root_.Quotient.mk (pinchedSetoid.{u} m d) (prependBotChain y))
          exact congrArg (g.app d)
            (_root_.Quotient.sound (pinchedNF_prependBot_push f k x y hy).symm)
      · ext d _
        exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq K TwoObj.src TwoObj.src
          (twoObjOfTop_eq_src (joinVertex_uliftMap_ne_top f hi))
          (twoObjOfTop_eq_src (joinVertex_uliftMap_ne_top f hj))) d).elim _ _

/-- Natural isomorphism `restrictedULiftYoneda pinchedSimplex ≅ pinchedRight`. -/
noncomputable def pinchedRightIsoRestrictedULiftYoneda :
    Presheaf.restrictedULiftYoneda.{u} pinchedSimplex.{u} ≅ pinchedRight.{u} :=
  NatIso.ofComponents
    (fun K ↦ NatIso.ofComponents
      (fun n ↦ Equiv.toIso
        { toFun g := pinchedSimplexToRightApp n.unop K g.down
          invFun σ := ⟨rightToPinchedSimplexApp n.unop K σ⟩
          left_inv := fun ⟨g⟩ ↦ by
            apply ULift.ext
            change rightToPinchedSimplexApp n.unop K (pinchedSimplexToRightApp n.unop K g) = g
            ext d qx
            induction qx using _root_.Quotient.inductionOn with | h x =>
            have he : ((pinchedSimplexToRightFun n.unop K g).obj ⟨⊥⟩ ⟶[SSet.{u}]
                (pinchedSimplexToRightFun n.unop K g).obj ⟨⊤⟩) = K :=
              twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
                (twoObjOfTop_eq_src bot_ne_top) (twoObjOfTop_eq_tgt rfl)
            refine (ConcreteCategory.congr_hom (NatTrans.congr_app
              (pinchedSimplexToRightFun_map_top (n := n.unop) (K := K) g
                (i := ⟨⊥⟩) bot_ne_top he) d) x).trans ?_
            let x' : ComposableArrows (PinchedPath.{u} n.unop.len) d.unop.len := x
            change g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.unop.len d)
                (prependBotChain x')) =
              g.app d (_root_.Quotient.mk (pinchedSetoid.{u} n.unop.len d) x')
            apply congrArg (g.app d); apply congrArg (_root_.Quotient.mk _)
            refine ComposableArrows.ext
              (fun t ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
              (fun _ _ ↦ Subsingleton.elim _ _)
            rw [prependBotChain_obj]; simp only [prependBotPath, Set.mem_insert_iff]
            exact ⟨fun h ↦ h.elim (fun hb ↦ hb ▸ (x'.obj t).left) id, Or.inr⟩
          right_inv := fun σ ↦ by
            rcases n with ⟨⟨n⟩⟩; exact pinchedRight_right_inv n K σ })
      (fun {m n} f ↦ by
        rcases m with ⟨⟨m⟩⟩; rcases n with ⟨⟨n⟩⟩
        ext ⟨g⟩; exact pinchedRight_nat_app f.unop K g))
    (fun {K L} h ↦ by
      ext n ⟨g⟩; rcases n with ⟨⟨n⟩⟩; apply Subtype.ext
      have h_app : ((CategoryTheory.simplicialNerveFunctor.{u, u}.map
          (twoObjCatFunctor.{u}.map h)).app (op (SimplexCategory.joinVertex.obj ⦋n⦌)))
          (pinchedSimplexToRightFun ⦋n⦌ K g) =
          (pinchedSimplexToRightFun ⦋n⦌ K g).comp SSet.{u}
            (functorOfHom (twoObjCatFunctor.{u}.map h)) :=
        simplicialNerveMap_app (C := ForgetEnrichment SSet.{u} (twoObjCat K))
          (D := ForgetEnrichment SSet.{u} (twoObjCat L))
          (functorOfHom (twoObjCatFunctor.{u}.map h))
          (op (SimplexCategory.joinVertex.obj ⦋n⦌)) (pinchedSimplexToRightFun ⦋n⦌ K g)
      refine Eq.trans ?_ h_app.symm
      refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
      by_cases hi : i.as = ⊤
      · by_cases hj : j.as = ⊤
        · ext d _
          exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq L TwoObj.tgt TwoObj.tgt
            (twoObjOfTop_eq_tgt hi) (twoObjOfTop_eq_tgt hj)) d).elim _ _
        · ext d x
          exact False.elim (hj (top_unique <| hi ▸ (x.obj 0).left_le j.as (x.obj 0).right))
      · by_cases hj : j.as = ⊤
        · rcases j with ⟨b⟩; dsimp only at hj; subst hj
          have heL : ((pinchedSimplexToRightFun ⦋n⦌ L (g ≫ h)).obj i ⟶[SSet.{u}]
              (pinchedSimplexToRightFun ⦋n⦌ L (g ≫ h)).obj ⟨⊤⟩) = L :=
            twoObj_hom_ofTop_eq L TwoObj.src TwoObj.tgt
              (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_tgt rfl)
          have heK : ((pinchedSimplexToRightFun ⦋n⦌ K g).obj i ⟶[SSet.{u}]
              (pinchedSimplexToRightFun ⦋n⦌ K g).obj ⟨⊤⟩) = K :=
            twoObj_hom_ofTop_eq K TwoObj.src TwoObj.tgt
              (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_tgt rfl)
          change (pinchedSimplexToRightFun ⦋n⦌ L (g ≫ h)).map i ⟨⊤⟩ ≫ eqToHom rfl =
            (pinchedSimplexToRightFun ⦋n⦌ K g).map i ⟨⊤⟩ ≫
              (twoObjCatFunctor.{u}.map h).map _ _
          rw [eqToHom_refl, Category.comp_id]
          refine (cancel_mono (eqToHom heL)).1 ?_
          refine (pinchedSimplexToRightFun_map_top (n := ⦋n⦌) (K := L)
            (g ≫ h) hi heL).trans ?_
          have hcomm := twoObjCatFunctor_map_eqToHom h
            (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_tgt (n := n) (a := ⊤) rfl) heK heL
          refine Eq.trans ?_
            ((congrArg (_ ≫ ·) hcomm.symm).trans (Category.assoc _ _ _).symm)
          refine Eq.trans ?_ (Category.assoc _ _ _)
          refine Eq.trans ?_ (congrArg (· ≫ h)
            (pinchedSimplexToRightFun_map_top (n := ⦋n⦌) (K := K) g hi heK).symm)
          ext d x; rfl
        · ext d _
          exact (subsingleton_of_eq_unit (twoObj_hom_ofTop_eq L TwoObj.src TwoObj.src
            (twoObjOfTop_eq_src hi) (twoObjOfTop_eq_src hj)) d).elim _ _)

end PinchedAdjunction
end CategoryTheory.EnrichedCat
