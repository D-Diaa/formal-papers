module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.ChainBoundary

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.CompactOpen
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Finite-Poset Homotopy Limits

For a finite poset `Q` and contravariant diagram `F : Qᵒᵖ ⥤ TopCat.{u}`, this module constructs
the finite-poset homotopy limit `PosetHolim F S` over subchain-closed sets `S : Finset (Chain Q)`
and establishes:
1. `isHurewiczFibration_posetHolimRestrict`: for subchain-closed `S ⊆ T`, restriction
   `PosetHolim F T → PosetHolim F S` is a Hurewicz fibration for every test universe `w`.
2. `posetHolimMap`, `posetHolimMap_id`, `posetHolimMap_comp`: strict contravariant functoriality
   in monotone maps `π : Q₁ →o Q₂` and natural transformations `α : π.op ⋙ F₂ ⟶ F₁`.
3. `posetHolimTopHomotopyEquiv`: when `Q` has a top element `⊤`, `F(⊤) ≃ₕ PosetHolim F univ`.
4. `isHurewiczFibration_posetHolim_pairEmb`: pairing two order embeddings onto disjoint
   downward-closed ideals of `Q` yields a Hurewicz fibration
   `PosetHolim F univ → PosetHolim F₁ univ × PosetHolim F₂ univ`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Convexity Topology unitInterval

universe u w

namespace CategoryTheory.SimplicialObject.BoorsReedy

section PosetHolimCore

variable {Q : Type} [PartialOrder Q]

/-- A set `S : Finset (Chain Q)` is subchain-closed if every nonempty subchain of a chain in `S`
also belongs to `S`. -/
@[expose] def IsSubchainClosed (S : Finset (Chain Q)) : Prop :=
  ∀ c ∈ S, ∀ d : Chain Q, d.1 ⊆ c.1 → d ∈ S

/-- Compatibility predicate for a family of simplex maps over `S`. -/
@[expose] def IsPosetHolimCompat [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u}) (S : Finset (Chain Q))
    (φ : ∀ c : S, C(StdSimplex ℝ (Fin (c.1.dim + 1)), F.obj (op c.1.minElem))) : Prop :=
  ∀ (c : S) (d : S) (h : d.1.1 ⊆ c.1.1) (w : StdSimplex ℝ (Fin (d.1.dim + 1))),
    φ c (w.map (Chain.inclIdx h)) =
      F.map (homOfLE (Chain.minElem_le_of_subset h)).op (φ d w)

/-- The finite-poset homotopy limit `PosetHolim F S` over a set `S` of chains, equipped with the
subspace topology from the product of mapping spaces. -/
@[expose] def PosetHolim [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u}) (S : Finset (Chain Q)) : Type u :=
  { φ : ∀ c : S, C(StdSimplex ℝ (Fin (c.1.dim + 1)), F.obj (op c.1.minElem)) //
    IsPosetHolimCompat F S φ }

instance instTopologicalSpacePosetHolim [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    (S : Finset (Chain Q)) : TopologicalSpace (PosetHolim F S) :=
  inferInstanceAs (TopologicalSpace { φ // IsPosetHolimCompat F S φ })

@[ext] lemma PosetHolim.ext [DecidableLE Q] {F : Qᵒᵖ ⥤ TopCat.{u}} {S : Finset (Chain Q)}
    {φ ψ : PosetHolim F S} (h : ∀ c : S, φ.1 c = ψ.1 c) : φ = ψ :=
  Subtype.ext (funext h)

/-- Restriction map `PosetHolim F T → PosetHolim F S` for `S ⊆ T`. -/
@[expose] noncomputable def posetHolimRestrict [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    {S T : Finset (Chain Q)} (hST : S ⊆ T) : C(PosetHolim F T, PosetHolim F S) where
  toFun φ := ⟨fun c ↦ φ.1 ⟨c.1, hST c.2⟩,
    fun c d h w ↦ φ.2 ⟨c.1, hST c.2⟩ ⟨d.1, hST d.2⟩ h w⟩
  continuous_toFun :=
    (continuous_pi fun c ↦
      (continuous_apply (⟨c.1, hST c.2⟩ : T)).comp continuous_subtype_val).subtype_mk _

private lemma stdSimplex_map_cast {m n : ℕ} (h : m = n) (w : StdSimplex ℝ (Fin m)) :
    (w.map (Fin.cast h)).map (Fin.cast h.symm) = w := by
  rw [← StdSimplex.map_comp]
  have hid : Fin.cast h.symm ∘ Fin.cast h = id := by funext i; simp
  rw [hid, StdSimplex.map_id]

private def castChainMap [DecidableLE Q] {F : Qᵒᵖ ⥤ TopCat.{u}} {c₁ c₂ : Chain Q}
    (h : c₁ = c₂) (g : C(StdSimplex ℝ (Fin (c₁.dim + 1)), F.obj (op c₁.minElem))) :
    C(StdSimplex ℝ (Fin (c₂.dim + 1)), F.obj (op c₂.minElem)) :=
  h ▸ g

private lemma castChainMap_rfl [DecidableLE Q] {F : Qᵒᵖ ⥤ TopCat.{u}} {c : Chain Q}
    (g : C(StdSimplex ℝ (Fin (c.dim + 1)), F.obj (op c.minElem))) :
    castChainMap rfl g = g := rfl

private lemma continuous_castChainMap [DecidableLE Q] {F : Qᵒᵖ ⥤ TopCat.{u}} {c₁ c₂ : Chain Q}
    (h : c₁ = c₂) : Continuous (castChainMap (F := F) h) := by
  subst h; exact continuous_id

private noncomputable def facetHomeo (k : ℕ) (j : Fin (k + 2)) :
    StdSimplex ℝ (Fin (k + 1)) ≃ₜ { x : simplexBoundary (k + 1) // x.1.weights j = 0 } := by
  let eFun : StdSimplex ℝ (Fin (k + 1)) →
      { x : simplexBoundary (k + 1) // x.1.weights j = 0 } :=
    fun w ↦ ⟨⟨w.map j.succAbove, j, StdSimplex.weights_map_succAbove_self j w⟩,
      StdSimplex.weights_map_succAbove_self j w⟩
  have hcont : Continuous eFun :=
    (((StdSimplex.continuous_map ℝ j.succAbove).subtype_mk _).subtype_mk _)
  have hbij : Function.Bijective eFun := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨⟨x, hx⟩, hxj⟩ ↦ ?_⟩
    · exact StdSimplex.map_injective Fin.succAbove_right_injective
        (congrArg (fun z ↦ z.1.1) hab)
    · obtain ⟨w, hw⟩ := (StdSimplex.mem_range_map_succAbove_iff j x).2 hxj
      exact ⟨w, Subtype.ext (Subtype.ext hw)⟩
  exact hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eFun hbij)

private lemma facetHomeo_symm_map (k : ℕ) (j : Fin (k + 2))
    (x : { x : simplexBoundary (k + 1) // x.1.weights j = 0 }) :
    ((facetHomeo k j).symm x).map j.succAbove = x.1.1 :=
  congrArg (fun z ↦ z.1.1) ((facetHomeo k j).apply_symm_apply x)

private lemma continuousOn_finset_biUnion_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : Type*} {s : Finset ι} {A : ι → Set X}
    {f : X → Y} (hclosed : ∀ i ∈ s, IsClosed (A i)) (hcont : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hs_cl : IsClosed (⋃ i ∈ s, A i) :=
      isClosed_biUnion_finset fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi)
    exact (continuousOn_union_iff_of_isClosed (hclosed a (Finset.mem_insert_self _ _)) hs_cl).2
      ⟨hcont a (Finset.mem_insert_self _ _),
        ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi))⟩

private lemma posetHolim_face_agree [DecidableEq Q] [DecidableLE Q]
    {F : Qᵒᵖ ⥤ TopCat.{u}} {S : Finset (Chain Q)}
    {c : Chain Q} {k : ℕ} (hdim : c.dim = k + 1)
    (hproper : ∀ d : Chain Q, d.1 ⊂ c.1 → d ∈ S)
    (φ : PosetHolim F S) {j₁ j₂ : Fin (k + 2)}
    {w₁ w₂ : StdSimplex ℝ (Fin (k + 1))} (heq : w₁.map j₁.succAbove = w₂.map j₂.succAbove) :
    F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j₁))).op
        (φ.1 ⟨c.face hdim j₁, hproper _ (c.face_ssubset hdim j₁)⟩
          (w₁.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j₁).symm)))) =
      F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j₂))).op
        (φ.1 ⟨c.face hdim j₂, hproper _ (c.face_ssubset hdim j₂)⟩
          (w₂.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j₂).symm)))) := by
  let x : StdSimplex ℝ (Fin (k + 2)) := w₁.map j₁.succAbove
  have hsupp_ne : x.weights.support.Nonempty := SSet.support_nonempty x
  let eSet : Finset Q := x.weights.support.image fun i ↦ (c.vert (Fin.cast (by omega) i)).val
  have he_sub : ∀ j : Fin (k + 2), x.weights j = 0 → eSet ⊆ (c.face hdim j).1 := by
    intro j hxj q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    refine Finset.mem_erase.2 ⟨?_, (c.vert _).mem⟩
    intro heqv
    have hij : i = j :=
      Fin.ext (by simpa using congrArg Fin.val (c.vert.injective (ChainElem.ext heqv)))
    exact (Finsupp.mem_support_iff.1 hi) (hij ▸ hxj)
  have he_chain : eSet.Nonempty ∧ ∀ a ∈ eSet, ∀ b ∈ eSet, a ≤ b ∨ b ≤ a := by
    refine ⟨hsupp_ne.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨ia, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨ib, _, rfl⟩ := Finset.mem_image.1 hb
    exact c.2.2 _ (c.vert _).mem _ (c.vert _).mem
  let e : Chain Q := ⟨eSet, he_chain⟩
  have he_j1 : e.1 ⊆ (c.face hdim j₁).1 :=
    he_sub j₁ (StdSimplex.weights_map_succAbove_self j₁ w₁)
  have he_j2 : e.1 ⊆ (c.face hdim j₂).1 :=
    he_sub j₂ (by dsimp only [x]; rw [heq]; exact StdSimplex.weights_map_succAbove_self j₂ w₂)
  have he_c : e.1 ⊆ c.1 := he_j1.trans (c.face_subset hdim j₁)
  have he_ssub : e.1 ⊂ c.1 := lt_of_le_of_lt he_j1 (c.face_ssubset hdim j₁)
  have he_mem : e ∈ S := hproper e he_ssub
  let fInc : Fin (e.dim + 1) → Fin (k + 2) :=
    fun i ↦ Fin.cast (by omega) (Chain.inclIdx he_c i)
  have hfInc_inj : fInc.Injective := by
    intro a b hab
    exact (Chain.inclIdx_strictMono he_c).injective
      (Fin.ext (by simpa [fInc] using congrArg Fin.val hab))
  have hsupp_range : (x.weights.support : Set (Fin (k + 2))) ⊆ Set.range fInc := by
    intro i hi
    have hmem : (c.vert (Fin.cast (by omega) i)).val ∈ e.1 := Finset.mem_image_of_mem _ hi
    refine ⟨e.indexOf _ hmem, ?_⟩
    have hidx : Chain.inclIdx he_c (e.indexOf _ hmem) = Fin.cast (by omega) i := by
      apply c.vert.injective; apply ChainElem.ext
      rw [Chain.vert_inclIdx, Chain.vert_indexOf]
    exact Fin.ext (by simpa [fInc] using congrArg Fin.val hidx)
  let u : StdSimplex ℝ (Fin (e.dim + 1)) := StdSimplex.comap hfInc_inj x hsupp_range
  have hu_map : u.map fInc = x := StdSimplex.map_comap hfInc_inj x hsupp_range
  have hreduce : ∀ (j : Fin (k + 2)) (w : StdSimplex ℝ (Fin (k + 1))) (hw : w.map j.succAbove = x)
      (hej : e.1 ⊆ (c.face hdim j).1),
      F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op
          (φ.1 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩
            (w.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)))) =
        F.map (homOfLE (Chain.minElem_le_of_subset he_c)).op (φ.1 ⟨e, he_mem⟩ u) := by
    intro j w hw hej
    have hw_eq : w.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)) =
        u.map (Chain.inclIdx hej) := by
      apply StdSimplex.map_injective (Fin.cast_injective (congrArg (· + 1) (c.face_dim hdim j)))
      apply StdSimplex.map_injective Fin.succAbove_right_injective
      rw [stdSimplex_map_cast, hw, ← StdSimplex.map_comp, ← StdSimplex.map_comp, ← hu_map]
      congr 1
      funext a
      have hsucc := congrFun (c.inclIdx_face_eq_succAbove hdim j)
        (Fin.cast (congrArg (· + 1) (c.face_dim hdim j)) (Chain.inclIdx hej a))
      dsimp only [Function.comp_apply, fInc]
      rw [← hsucc]
      apply Fin.ext
      have hcast : Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)
          (Fin.cast (congrArg (· + 1) (c.face_dim hdim j)) (Chain.inclIdx hej a)) =
          Chain.inclIdx hej a := by ext; rfl
      rw [hcast]
      have htr := congrArg Fin.val (congrFun (Chain.inclIdx_trans hej (c.face_subset hdim j)) a)
      simpa using htr.symm
    rw [hw_eq, φ.2 ⟨c.face hdim j, _⟩ ⟨e, he_mem⟩ hej u]
    change (F.map (homOfLE (Chain.minElem_le_of_subset hej)).op ≫
      F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op)
        (φ.1 ⟨e, he_mem⟩ u) = _
    rw [← F.map_comp]
    rfl
  exact (hreduce j₁ w₁ rfl he_j1).trans (hreduce j₂ w₂ heq.symm he_j2).symm

/-- Adding a single chain `c ∉ S` whose proper subchains all lie in a subchain-closed `S` makes
`PosetHolim F (insert c S) → PosetHolim F S` a Hurewicz fibration. -/
private theorem isHurewiczFibration_posetHolimRestrict_insert [DecidableEq Q] [DecidableLE Q]
    (F : Qᵒᵖ ⥤ TopCat.{u}) (S : Finset (Chain Q)) (hS : IsSubchainClosed S) (c : Chain Q)
    (hcS : c ∉ S) (hproper : ∀ d : Chain Q, d.1 ⊂ c.1 → d ∈ S) :
    TauCeti.IsHurewiczFibration.{w} (posetHolimRestrict F (Finset.subset_insert c S)) := by
  cases hdim : c.dim with
  | zero =>
    let e : PosetHolim F (insert c S) ≃ₜ
        PosetHolim F S × C(StdSimplex ℝ (Fin (c.dim + 1)), F.obj (op c.minElem)) :=
      { toFun := fun φ ↦ (posetHolimRestrict F (Finset.subset_insert c S) φ,
          φ.1 ⟨c, Finset.mem_insert_self _ _⟩)
        invFun := fun p ↦ ⟨fun d ↦
            if h : d.1 = c then castChainMap h.symm p.2
            else p.1.1 ⟨d.1, by
              rcases Finset.mem_insert.1 d.2 with hd | hd
              · exact absurd hd h
              · exact hd⟩, by
          intro d₁ d₂ hsub w
          by_cases h1 : d₁.1 = c
          · have h2 : d₂.1 = c := by
              apply Subtype.ext
              have hcard1 : d₁.1.1.card = 1 := by
                rw [d₁.1.card_eq_dim_add_one, h1, hdim]
              have hcard2 : 1 ≤ d₂.1.1.card := Finset.card_pos.2 d₂.1.2.1
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).trans
                (congrArg Subtype.val h1)
            rcases d₁ with ⟨d₁, hd₁⟩; rcases d₂ with ⟨d₂, hd₂⟩
            dsimp only at h1 h2 hsub
            subst d₁; subst d₂
            simp only [↓reduceDIte, castChainMap_rfl, Chain.inclIdx_refl, StdSimplex.map_id]
            have hid : (homOfLE (Chain.minElem_le_of_subset hsub)).op = 𝟙 _ :=
              Subsingleton.elim _ _
            rw [hid, F.map_id]; rfl
          · have h1S : d₁.1 ∈ S := by
              rcases Finset.mem_insert.1 d₁.2 with h | h
              · exact absurd h h1
              · exact h
            have h2 : d₂.1 ≠ c := fun h2c ↦ hcS (h2c ▸ hS d₁.1 h1S d₂.1 hsub)
            simp only [h1, h2, ↓reduceDIte]
            exact p.1.2 ⟨d₁.1, h1S⟩ ⟨d₂.1, hS d₁.1 h1S d₂.1 hsub⟩ hsub w⟩
        left_inv := fun φ ↦ by
          apply PosetHolim.ext; rintro ⟨d, hd⟩
          by_cases h : d = c
          · subst d; simp [castChainMap_rfl]
          · exact dite_eq_right h
        right_inv := fun p ↦ by
          apply Prod.ext
          · apply PosetHolim.ext; rintro ⟨d, hd⟩
            have hne : d ≠ c := fun h ↦ hcS (h ▸ hd)
            exact dite_eq_right hne
          · simp [castChainMap_rfl]
        continuous_toFun :=
          (posetHolimRestrict F (Finset.subset_insert c S)).continuous.prodMk
            ((continuous_apply (⟨c, Finset.mem_insert_self _ _⟩ : ↥(insert c S))).comp
              continuous_subtype_val)
        continuous_invFun := by
          refine (continuous_pi fun d ↦ ?_).subtype_mk _
          by_cases h : d.1 = c
          · simp only [h, ↓reduceDIte]
            exact (continuous_castChainMap h.symm).comp continuous_snd
          · simp only [h, ↓reduceDIte]
            exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst) }
    let fst : PosetHolim F S ×
        C(StdSimplex ℝ (Fin (c.dim + 1)), F.obj (op c.minElem)) → PosetHolim F S := _root_.Prod.fst
    have hcomp : (posetHolimRestrict F (Finset.subset_insert c S) :
        PosetHolim F (insert c S) → PosetHolim F S) = fst ∘ e :=
      funext fun _ ↦ rfl
    rw [hcomp]
    exact (TauCeti.isHurewiczFibration_fst _).comp_homeomorph e
  | succ k =>
    let bdryVal : PosetHolim F S × simplexBoundary (k + 1) → F.obj (op c.minElem) := fun p ↦
      let j := p.2.2.choose
      let w := (facetHomeo k j).symm ⟨p.2, p.2.2.choose_spec⟩
      F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op
        (p.1.1 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩
          (w.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm))))
    have hbdryVal_eq : ∀ (φ : PosetHolim F S) (j : Fin (k + 2)) (x : simplexBoundary (k + 1))
        (hxj : x.1.weights j = 0),
        bdryVal (φ, x) =
          F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op
            (φ.1 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩
              (((facetHomeo k j).symm ⟨x, hxj⟩).map
                (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)))) := by
      intro φ j x hxj
      exact posetHolim_face_agree hdim hproper φ
        ((facetHomeo_symm_map k x.2.choose ⟨x, x.2.choose_spec⟩).trans
          (facetHomeo_symm_map k j ⟨x, hxj⟩).symm)
    have hbdryVal_cont : Continuous bdryVal := by
      let A : Fin (k + 2) → Set (PosetHolim F S × simplexBoundary (k + 1)) :=
        fun j ↦ { p | p.2.1.weights j = 0 }
      have hcov : (⋃ j ∈ (Finset.univ : Finset (Fin (k + 2))), A j) = Set.univ := by
        ext ⟨φ, ⟨x, j, hxj⟩⟩
        simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨j, hxj⟩
      rw [← continuousOn_univ, ← hcov]
      refine continuousOn_finset_biUnion_of_isClosed (fun j _ ↦ ?_) (fun j _ ↦ ?_)
      · exact isClosed_singleton.preimage
          ((StdSimplex.continuous_weights_apply ℝ j).comp
            (continuous_subtype_val.comp continuous_snd))
      · rw [continuousOn_iff_continuous_domRestrict]
        have hEq : Set.domRestrict (A j) bdryVal = fun q : A j ↦
            F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op
              (q.1.1.1 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩
                (((facetHomeo k j).symm ⟨q.1.2, q.2⟩).map
                  (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)))) := by
          funext q; exact hbdryVal_eq q.1.1 j q.1.2 q.2
        rw [hEq]
        have hF : Continuous
            (F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op) :=
          (F.map _).hom.continuous
        have hmap : Continuous (fun q : A j ↦
            q.1.1.1 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩) :=
          (continuous_apply _).comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        have harg : Continuous (fun q : A j ↦
            ((facetHomeo k j).symm ⟨q.1.2, q.2⟩).map
              (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm))) :=
          (StdSimplex.continuous_map ℝ _).comp
            ((facetHomeo k j).symm.continuous.comp
              (((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
        exact hF.comp (continuous_eval.comp (hmap.prodMk harg))
    let bdry : C(PosetHolim F S, C(simplexBoundary (k + 1), F.obj (op c.minElem))) :=
      ContinuousMap.curry ⟨bdryVal, hbdryVal_cont⟩
    let castTo : C(StdSimplex ℝ (Fin (k + 2)), StdSimplex ℝ (Fin (c.dim + 1))) :=
      ⟨StdSimplex.map (Fin.cast (by omega)), StdSimplex.continuous_map ℝ _⟩
    let castFrom : C(StdSimplex ℝ (Fin (c.dim + 1)), StdSimplex ℝ (Fin (k + 2))) :=
      ⟨StdSimplex.map (Fin.cast (by omega)), StdSimplex.continuous_map ℝ _⟩
    have hcast_lr : ∀ w, castFrom (castTo w) = w := fun w ↦ stdSimplex_map_cast _ w
    have hcast_rl : ∀ w, castTo (castFrom w) = w := fun w ↦ stdSimplex_map_cast _ w
    let PB := { p : PosetHolim F S × C(StdSimplex ℝ (Fin (k + 2)), F.obj (op c.minElem)) //
      bdry p.1 = restrictBoundary (k + 1) (F.obj (op c.minElem)) p.2 }
    let e : PosetHolim F (insert c S) ≃ₜ PB :=
      { toFun := fun φ ↦ ⟨(posetHolimRestrict F (Finset.subset_insert c S) φ,
            (φ.1 ⟨c, Finset.mem_insert_self _ _⟩).comp castTo), by
          ext x
          obtain ⟨j, hxj⟩ := x.2
          change bdryVal (posetHolimRestrict F (Finset.subset_insert c S) φ, x) =
            φ.1 ⟨c, Finset.mem_insert_self _ _⟩ (castTo x.1)
          rw [hbdryVal_eq _ j x hxj]
          let w := (facetHomeo k j).symm ⟨x, hxj⟩
          have hcomp := φ.2 ⟨c, Finset.mem_insert_self _ _⟩
            ⟨c.face hdim j, Finset.mem_insert_of_mem (hproper _ (c.face_ssubset hdim j))⟩
            (c.face_subset hdim j)
            (w.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)))
          refine hcomp.symm.trans ?_
          congr 1
          change (w.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm))).map
              (Chain.inclIdx (c.face_subset hdim j)) =
            x.1.map (Fin.cast (by omega))
          rw [← facetHomeo_symm_map k j ⟨x, hxj⟩, ← StdSimplex.map_comp, ← StdSimplex.map_comp]
          congr 1
          funext i
          have hsucc := congrFun (c.inclIdx_face_eq_succAbove hdim j) i
          apply Fin.ext
          simpa [Fin.val_cast] using congrArg Fin.val hsucc⟩
        invFun := fun p ↦ ⟨fun d ↦
            if h : d.1 = c then castChainMap h.symm (p.1.2.comp castFrom)
            else p.1.1.1 ⟨d.1, by
              rcases Finset.mem_insert.1 d.2 with hd | hd
              · exact absurd hd h
              · exact hd⟩, by
          intro d₁ d₂ hsub w
          by_cases h1 : d₁.1 = c
          · by_cases h2 : d₂.1 = c
            · rcases d₁ with ⟨d₁, hd₁⟩; rcases d₂ with ⟨d₂, hd₂⟩
              dsimp only at h1 h2 hsub
              subst d₁; subst d₂
              simp only [↓reduceDIte, castChainMap_rfl, Chain.inclIdx_refl, StdSimplex.map_id]
              have hid : (homOfLE (Chain.minElem_le_of_subset hsub)).op = 𝟙 _ :=
                Subsingleton.elim _ _
              rw [hid, F.map_id]; rfl
            · rcases d₁ with ⟨d₁, hd₁⟩
              dsimp only at h1 hsub
              subst d₁
              have hssub : d₂.1.1 ⊂ c.1 := lt_of_le_of_ne hsub fun heq ↦ h2 (Subtype.ext heq)
              obtain ⟨v, hvc, hvd⟩ := Finset.exists_of_ssubset hssub
              let j : Fin (k + 2) := Fin.cast (by omega) (c.indexOf v hvc)
              have hd_face : d₂.1.1 ⊆ (c.face hdim j).1 := by
                intro a ha
                refine Finset.mem_erase.2 ⟨?_, hsub ha⟩
                intro hav
                have hveq : (c.vert (Fin.cast (by omega) j)).val = v := by simp [j]
                rw [hveq] at hav
                exact hvd (hav ▸ ha)
              have hfac : castFrom (w.map (Chain.inclIdx hsub)) =
                  ((w.map (Chain.inclIdx hd_face)).map
                    (Fin.cast (congrArg (· + 1) (c.face_dim hdim j)))).map j.succAbove := by
                change (w.map (Chain.inclIdx hsub)).map (Fin.cast (by omega)) = _
                rw [← StdSimplex.map_comp, ← StdSimplex.map_comp, ← StdSimplex.map_comp]
                congr 1
                funext i
                have hsucc := congrFun (c.inclIdx_face_eq_succAbove hdim j)
                  (Fin.cast (congrArg (· + 1) (c.face_dim hdim j)) (Chain.inclIdx hd_face i))
                dsimp only [Function.comp_apply]
                rw [← hsucc]
                apply Fin.ext
                have hcast : Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)
                    (Fin.cast (congrArg (· + 1) (c.face_dim hdim j))
                      (Chain.inclIdx hd_face i)) = Chain.inclIdx hd_face i := by ext; rfl
                rw [hcast]
                exact (congrArg Fin.val
                  (congrFun (Chain.inclIdx_trans hd_face (c.face_subset hdim j)) i)).symm
              let w' : StdSimplex ℝ (Fin (k + 1)) :=
                (w.map (Chain.inclIdx hd_face)).map
                  (Fin.cast (congrArg (· + 1) (c.face_dim hdim j)))
              have hx_wt : (w'.map j.succAbove).weights j = 0 :=
                StdSimplex.weights_map_succAbove_self j w'
              let x : simplexBoundary (k + 1) := ⟨w'.map j.succAbove, j, hx_wt⟩
              simp only [↓reduceDIte, h2, castChainMap_rfl, ContinuousMap.comp_apply]
              rw [hfac]
              have hp2 : p.1.2 x.1 = bdryVal (p.1.1, x) :=
                (DFunLike.congr_fun p.2 x).symm
              change p.1.2 x.1 = _
              rw [hp2, hbdryVal_eq p.1.1 j x hx_wt]
              have hsymm : (facetHomeo k j).symm ⟨x, hx_wt⟩ = w' := by
                apply (facetHomeo k j).injective
                rw [(facetHomeo k j).apply_symm_apply]
                exact Subtype.ext (Subtype.ext rfl)
              rw [hsymm]
              have hw'cast :
                  w'.map (Fin.cast (congrArg (· + 1) (c.face_dim hdim j).symm)) =
                  w.map (Chain.inclIdx hd_face) := stdSimplex_map_cast _ _
              rw [hw'cast, p.1.1.2 ⟨c.face hdim j, hproper _ (c.face_ssubset hdim j)⟩
                ⟨d₂.1, hproper _ hssub⟩ hd_face w]
              change (F.map (homOfLE (Chain.minElem_le_of_subset hd_face)).op ≫
                F.map (homOfLE (Chain.minElem_le_of_subset (c.face_subset hdim j))).op) _ = _
              rw [← F.map_comp]; rfl
          · have h1S : d₁.1 ∈ S := by
              rcases Finset.mem_insert.1 d₁.2 with h | h
              · exact absurd h h1
              · exact h
            have h2 : d₂.1 ≠ c := fun h2c ↦ hcS (h2c ▸ hS d₁.1 h1S d₂.1 hsub)
            simp only [h1, h2, ↓reduceDIte]
            exact p.1.1.2 ⟨d₁.1, h1S⟩ ⟨d₂.1, hS d₁.1 h1S d₂.1 hsub⟩ hsub w⟩
        left_inv := fun φ ↦ by
          apply PosetHolim.ext; rintro ⟨d, hd⟩
          by_cases h : d = c
          · subst d
            simp only [↓reduceDIte, castChainMap_rfl]
            ext w; exact congrArg (φ.1 ⟨c, hd⟩) (hcast_rl w)
          · exact dite_eq_right h
        right_inv := fun p ↦ by
          apply Subtype.ext; apply Prod.ext
          · apply PosetHolim.ext; rintro ⟨d, hd⟩
            have hne : d ≠ c := fun h ↦ hcS (h ▸ hd)
            exact dite_eq_right hne
          · simp only [↓reduceDIte, castChainMap_rfl]
            ext w; exact congrArg p.1.2 (hcast_lr w)
        continuous_toFun := continuous_induced_rng.2 <|
          (posetHolimRestrict F (Finset.subset_insert c S)).continuous.prodMk
            ((ContinuousMap.continuous_precomp castTo).comp
              ((continuous_apply (⟨c, Finset.mem_insert_self _ _⟩ : ↥(insert c S))).comp
                continuous_subtype_val))
        continuous_invFun := by
          refine (continuous_pi fun d ↦ ?_).subtype_mk _
          by_cases h : d.1 = c
          · simp only [h, ↓reduceDIte]
            exact (continuous_castChainMap h.symm).comp
              ((ContinuousMap.continuous_precomp castFrom).comp
                (continuous_snd.comp continuous_subtype_val))
          · simp only [h, ↓reduceDIte]
            exact (continuous_apply _).comp
              (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) }
    have hcomp : (posetHolimRestrict F (Finset.subset_insert c S) :
        PosetHolim F (insert c S) → PosetHolim F S) = (fun x : PB ↦ x.1.1) ∘ e := rfl
    rw [hcomp]
    exact ((isHurewiczFibration_restrictBoundary.{u, w} (k + 1) (F.obj (op c.minElem))).pullback
      bdry).comp_homeomorph e

/-- For any inclusion `S ⊆ T` of subchain-closed finite sets of chains in `Q`, the restriction map
`PosetHolim F T → PosetHolim F S` is a Hurewicz fibration for every test universe `w`. -/
theorem isHurewiczFibration_posetHolimRestrict [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    {S T : Finset (Chain Q)} (hS : IsSubchainClosed S) (hT : IsSubchainClosed T) (hST : S ⊆ T) :
    TauCeti.IsHurewiczFibration.{w} (posetHolimRestrict F hST) := by
  classical
  have hmain : ∀ (n : ℕ) (S : Finset (Chain Q)), IsSubchainClosed S → ∀ hsub : S ⊆ T,
      (T \ S).card = n → TauCeti.IsHurewiczFibration.{w} (posetHolimRestrict F hsub) := by
    intro n
    induction n with
    | zero =>
      intro S _ hsub hcard
      have heq : S = T := Finset.Subset.antisymm hsub
        (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hcard))
      subst heq
      have hid : (posetHolimRestrict F hsub : PosetHolim F S → PosetHolim F S) =
          Homeomorph.refl _ := by funext φ; ext c; rfl
      rw [hid]
      exact (Homeomorph.refl _).isHurewiczFibration
    | succ n ih =>
      intro S hS hsub hcard
      have hne : (T \ S).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨c, hcTS, hmin⟩ :=
        Finset.exists_min_image (T \ S) (fun d : Chain Q ↦ d.1.card) hne
      have hcT : c ∈ T := (Finset.mem_sdiff.1 hcTS).1
      have hcS : c ∉ S := (Finset.mem_sdiff.1 hcTS).2
      have hproper : ∀ d : Chain Q, d.1 ⊂ c.1 → d ∈ S := by
        intro d hd
        have hdT : d ∈ T := hT c hcT d hd.le
        by_contra hdS
        have hle := hmin d (Finset.mem_sdiff.2 ⟨hdT, hdS⟩)
        have hlt := Finset.card_lt_card hd
        omega
      have hS' : IsSubchainClosed (insert c S) := by
        intro a ha d hda
        rcases Finset.mem_insert.1 ha with hac | haS
        · subst hac
          by_cases hdc : d.1 = a.1
          · exact (Subtype.ext hdc) ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hproper d (lt_of_le_of_ne hda hdc))
        · exact Finset.mem_insert_of_mem (hS a haS d hda)
      have hsub' : insert c S ⊆ T := Finset.insert_subset hcT hsub
      have hcard' : (T \ insert c S).card = n := by
        have hsdiff : T \ insert c S = (T \ S).erase c := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsdiff, Finset.card_erase_of_mem hcTS, hcard]; omega
      have hfac : (posetHolimRestrict F hsub : PosetHolim F T → PosetHolim F S) =
          posetHolimRestrict F (Finset.subset_insert c S) ∘ posetHolimRestrict F hsub' := by
        funext φ; ext x; rfl
      rw [hfac]
      exact (isHurewiczFibration_posetHolimRestrict_insert F S hS c hcS hproper).comp
        (ih (insert c S) hS' hsub' hcard')
  exact hmain (T \ S).card S hS hST rfl

/-- Functoriality of `PosetHolim` along a monotone map `π : Q₁ →o Q₂` and natural transformation
`α : π.functor.op ⋙ F₂ ⟶ F₁`. -/
@[expose] noncomputable def posetHolimMap {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}}
    (π : Q₁ →o Q₂) (α : π.monotone.functor.op ⋙ F₂ ⟶ F₁)
    {S₁ : Finset (Chain Q₁)} {S₂ : Finset (Chain Q₂)} (hS : ∀ c ∈ S₁, c.map π ∈ S₂) :
    C(PosetHolim F₂ S₂, PosetHolim F₁ S₁) where
  toFun φ :=
    ⟨fun c ↦
      ⟨fun w ↦
          α.app (op c.1.minElem)
            (F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op
              (φ.1 ⟨c.1.map π, hS c.1 c.2⟩ (w.map (c.1.mapIdx π)))),
        (α.app (op c.1.minElem)).hom.continuous.comp
          ((F₂.map _).hom.continuous.comp
            ((φ.1 ⟨c.1.map π, hS c.1 c.2⟩).continuous.comp
              (StdSimplex.continuous_map ℝ (c.1.mapIdx π))))⟩, by
      intro c d h w
      change α.app (op c.1.minElem)
          (F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op
            (φ.1 ⟨c.1.map π, hS c.1 c.2⟩ ((w.map (Chain.inclIdx h)).map (c.1.mapIdx π)))) =
        F₁.map (homOfLE (Chain.minElem_le_of_subset h)).op
          (α.app (op d.1.minElem)
            (F₂.map (homOfLE (le_of_eq (d.1.map_minElem π).symm)).op
              (φ.1 ⟨d.1.map π, hS d.1 d.2⟩ (w.map (d.1.mapIdx π)))))
      rw [← StdSimplex.map_comp, Chain.mapIdx_subset π h, StdSimplex.map_comp,
        φ.2 ⟨c.1.map π, hS c.1 c.2⟩ ⟨d.1.map π, hS d.1 d.2⟩ (Finset.image_subset_image h)
          (w.map (d.1.mapIdx π))]
      have hmor :
          F₂.map (homOfLE (Chain.minElem_le_of_subset (Finset.image_subset_image h))).op ≫
            F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op ≫ α.app (op c.1.minElem) =
          F₂.map (homOfLE (le_of_eq (d.1.map_minElem π).symm)).op ≫
            α.app (op d.1.minElem) ≫ F₁.map (homOfLE (Chain.minElem_le_of_subset h)).op := by
        rw [← α.naturality (homOfLE (Chain.minElem_le_of_subset h)).op,
          ← Category.assoc, ← Category.assoc, ← F₂.map_comp]
        congr 1
        change F₂.map _ = F₂.map _ ≫ F₂.map _
        rw [← F₂.map_comp]; congr 1
      exact ConcreteCategory.congr_hom hmor _⟩
  continuous_toFun := by
    refine (continuous_pi fun c ↦ ?_).subtype_mk _
    have hf : Continuous (fun φ : PosetHolim F₂ S₂ ↦ φ.1 ⟨c.1.map π, hS c.1 c.2⟩) :=
      (continuous_apply (⟨c.1.map π, hS c.1 c.2⟩ : ↥S₂)).comp continuous_subtype_val
    have hpre : Continuous (fun g : C(StdSimplex ℝ (Fin ((c.1.map π).dim + 1)),
        F₂.obj (op (c.1.map π).minElem)) ↦
        g.comp ⟨StdSimplex.map (c.1.mapIdx π), StdSimplex.continuous_map ℝ _⟩) :=
      ContinuousMap.continuous_precomp _
    have hpost : Continuous (fun g : C(StdSimplex ℝ (Fin (c.1.dim + 1)),
        F₂.obj (op (c.1.map π).minElem)) ↦
        (F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op ≫
          α.app (op c.1.minElem)).hom.comp g) :=
      ContinuousMap.continuous_postcomp _
    exact hpost.comp (hpre.comp hf)

private lemma posetHolim_eval_eq [DecidableLE Q] {F : Qᵒᵖ ⥤ TopCat.{u}} {S : Finset (Chain Q)}
    (φ : PosetHolim F S) {c₁ c₂ : S} (h : c₁.1 = c₂.1) (w : StdSimplex ℝ (Fin (c₂.1.dim + 1))) :
    F.map (homOfLE (le_of_eq (congrArg Chain.minElem h.symm))).op
        (φ.1 c₁ (w.map (Fin.cast (congrArg (fun d : Chain Q ↦ d.dim + 1) h.symm)))) =
      φ.1 c₂ w := by
  rcases c₁ with ⟨c₁, hc₁⟩; rcases c₂ with ⟨c₂, hc₂⟩
  dsimp only at h w ⊢
  subst h
  have hid : (homOfLE (le_of_eq rfl : c₁.minElem ≤ c₁.minElem)).op = 𝟙 (op c₁.minElem) :=
    Subsingleton.elim _ _
  rw [hid, F.map_id]
  change φ.1 ⟨c₁, hc₁⟩ (w.map id) = φ.1 ⟨c₁, hc₂⟩ w
  rw [StdSimplex.map_id]

lemma posetHolimMap_id [DecidableEq Q] [DecidableLE Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    (S : Finset (Chain Q)) (hS : ∀ c ∈ S, c.map OrderHom.id ∈ S) :
    posetHolimMap (F₁ := F) (F₂ := F) OrderHom.id (𝟙 _) hS = ContinuousMap.id _ := by
  ext φ c w
  dsimp only [posetHolimMap, ContinuousMap.coe_mk, ContinuousMap.id_apply]
  change F.map (homOfLE (le_of_eq (c.1.map_minElem OrderHom.id).symm)).op
      (φ.1 ⟨c.1.map OrderHom.id, hS c.1 c.2⟩ (w.map (c.1.mapIdx OrderHom.id))) = φ.1 c w
  have hcast : w.map (c.1.mapIdx OrderHom.id) =
      w.map (Fin.cast (congrArg (fun d : Chain Q ↦ d.dim + 1) c.1.map_id.symm)) := by
    apply StdSimplex.map_injective
      (Fin.cast_injective (congrArg (fun d : Chain Q ↦ d.dim + 1) c.1.map_id))
    rw [← StdSimplex.map_comp, stdSimplex_map_cast]
    change w.map (fun i ↦ Fin.cast (congrArg (fun d : Chain Q ↦ d.dim + 1) c.1.map_id)
      (c.1.mapIdx OrderHom.id i)) = w
    rw [c.1.mapIdx_id, StdSimplex.map_id]
  rw [hcast]
  exact posetHolim_eval_eq φ (c₁ := ⟨c.1.map OrderHom.id, hS c.1 c.2⟩) (c₂ := c) c.1.map_id w

lemma posetHolimMap_comp {Q₁ Q₂ Q₃ : Type} [PartialOrder Q₁] [PartialOrder Q₂] [PartialOrder Q₃]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂] [DecidableEq Q₃] [DecidableLE Q₃]
    {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}} {F₃ : Q₃ᵒᵖ ⥤ TopCat.{u}}
    (π₁ : Q₁ →o Q₂) (π₂ : Q₂ →o Q₃)
    (α₁ : π₁.monotone.functor.op ⋙ F₂ ⟶ F₁) (α₂ : π₂.monotone.functor.op ⋙ F₃ ⟶ F₂)
    {S₁ : Finset (Chain Q₁)} {S₂ : Finset (Chain Q₂)} {S₃ : Finset (Chain Q₃)}
    (hS₁ : ∀ c ∈ S₁, c.map π₁ ∈ S₂) (hS₂ : ∀ c ∈ S₂, c.map π₂ ∈ S₃)
    (hS₁₂ : ∀ c ∈ S₁, c.map (π₂.comp π₁) ∈ S₃) :
    (posetHolimMap π₁ α₁ hS₁).comp (posetHolimMap π₂ α₂ hS₂) =
      posetHolimMap (π₂.comp π₁)
        (Functor.whiskerLeft π₁.monotone.functor.op α₂ ≫ α₁) hS₁₂ := by
  ext φ c w
  dsimp only [posetHolimMap, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  change α₁.app (op c.1.minElem)
      (F₂.map (homOfLE (le_of_eq (c.1.map_minElem π₁).symm)).op
        (α₂.app (op (c.1.map π₁).minElem)
          (F₃.map (homOfLE (le_of_eq ((c.1.map π₁).map_minElem π₂).symm)).op
            (φ.1 ⟨(c.1.map π₁).map π₂, hS₂ _ (hS₁ c.1 c.2)⟩
              ((w.map (c.1.mapIdx π₁)).map ((c.1.map π₁).mapIdx π₂)))))) =
    α₁.app (op c.1.minElem)
      (α₂.app (op (π₁ c.1.minElem))
        (F₃.map (homOfLE (le_of_eq (c.1.map_minElem (π₂.comp π₁)).symm)).op
          (φ.1 ⟨c.1.map (π₂.comp π₁), hS₁₂ c.1 c.2⟩ (w.map (c.1.mapIdx (π₂.comp π₁))))))
  congr 1
  have hmor :
      F₃.map (homOfLE (le_of_eq ((c.1.map π₁).map_minElem π₂).symm)).op ≫
        α₂.app (op (c.1.map π₁).minElem) ≫
          F₂.map (homOfLE (le_of_eq (c.1.map_minElem π₁).symm)).op =
      (F₃.map (homOfLE (le_of_eq (congrArg Chain.minElem (c.1.map_comp π₁ π₂).symm))).op ≫
        F₃.map (homOfLE (le_of_eq (c.1.map_minElem (π₂.comp π₁)).symm)).op) ≫
          α₂.app (op (π₁ c.1.minElem)) := by
    rw [← α₂.naturality (homOfLE (le_of_eq (c.1.map_minElem π₁).symm)).op, ← Category.assoc]
    congr 1
    have hL : (π₂.monotone.functor.op ⋙ F₃).map
        (homOfLE (le_of_eq (c.1.map_minElem π₁).symm)).op =
        F₃.map (homOfLE (π₂.monotone (le_of_eq (c.1.map_minElem π₁).symm))).op := rfl
    rw [hL, ← F₃.map_comp, ← F₃.map_comp]
    congr 1
  change (F₃.map (homOfLE (le_of_eq ((c.1.map π₁).map_minElem π₂).symm)).op ≫
    α₂.app (op (c.1.map π₁).minElem) ≫
      F₂.map (homOfLE (le_of_eq (c.1.map_minElem π₁).symm)).op) _ = _
  rw [hmor]
  change α₂.app (op (π₁ c.1.minElem))
      (F₃.map (homOfLE (le_of_eq (c.1.map_minElem (π₂.comp π₁)).symm)).op
        (F₃.map (homOfLE (le_of_eq (congrArg Chain.minElem (c.1.map_comp π₁ π₂).symm))).op
          (φ.1 ⟨(c.1.map π₁).map π₂, hS₂ _ (hS₁ c.1 c.2)⟩
            ((w.map (c.1.mapIdx π₁)).map ((c.1.map π₁).mapIdx π₂))))) = _
  congr 2
  rw [← StdSimplex.map_comp]
  have hcast : w.map ((c.1.map π₁).mapIdx π₂ ∘ c.1.mapIdx π₁) =
      (w.map (c.1.mapIdx (π₂.comp π₁))).map
        (Fin.cast (congrArg (fun d : Chain Q₃ ↦ d.dim + 1) (c.1.map_comp π₁ π₂).symm)) := by
    apply StdSimplex.map_injective
      (Fin.cast_injective (congrArg (fun d : Chain Q₃ ↦ d.dim + 1) (c.1.map_comp π₁ π₂)))
    rw [← StdSimplex.map_comp, stdSimplex_map_cast]
    congr 1
    exact c.1.mapIdx_comp π₁ π₂
  rw [hcast]
  exact posetHolim_eval_eq φ
    (c₁ := ⟨(c.1.map π₁).map π₂, hS₂ _ (hS₁ c.1 c.2)⟩)
    (c₂ := ⟨c.1.map (π₂.comp π₁), hS₁₂ c.1 c.2⟩)
    (c.1.map_comp π₁ π₂) (w.map (c.1.mapIdx (π₂.comp π₁)))

lemma posetHolimMap_congr {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}}
    {π π' : Q₁ →o Q₂} (hπ : π = π')
    {α : π.monotone.functor.op ⋙ F₂ ⟶ F₁}
    {α' : π'.monotone.functor.op ⋙ F₂ ⟶ F₁}
    (hα : ∀ x, α.app x = eqToHom (by subst hπ; rfl) ≫ α'.app x)
    {S₁ : Finset (Chain Q₁)} {S₂ : Finset (Chain Q₂)}
    (hS : ∀ c ∈ S₁, c.map π ∈ S₂) (hS' : ∀ c ∈ S₁, c.map π' ∈ S₂) :
    posetHolimMap π α hS = posetHolimMap π' α' hS' := by
  subst hπ
  have hα' : α = α' := NatTrans.ext (funext fun x ↦ by simpa using hα x)
  subst hα'
  rfl

/-- The canonical finset of all nonempty chains in a finite poset `Q`, independent of
`DecidableEq`/`DecidableLE` instances. -/
noncomputable def allChains (R : Type) [PartialOrder R] [Fintype R] : Finset (Chain R) := by
  classical exact Finset.univ

@[simp] lemma mem_allChains [Fintype Q] (c : Chain Q) : c ∈ allChains Q := by
  classical simp [allChains]

lemma isSubchainClosed_allChains [Fintype Q] : IsSubchainClosed (allChains Q) :=
  fun _ _ d _ ↦ mem_allChains d

lemma subset_allChains [Fintype Q] (S : Finset (Chain Q)) : S ⊆ allChains Q :=
  fun c _ ↦ mem_allChains c

/-- The `i`-th standard vertex of `Δ^m`. -/
@[expose] noncomputable def stdVertex {m : ℕ} (i : Fin (m + 1)) : StdSimplex ℝ (Fin (m + 1)) :=
  ⟨Finsupp.single i 1, fun j ↦ by rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩

/-- Canonical inclusion `F(⊤) → PosetHolim F (allChains Q)` when `Q` has a top element `⊤`. -/
@[expose] noncomputable def posetHolimTopIncl [DecidableLE Q] [Fintype Q] [OrderTop Q]
    (F : Qᵒᵖ ⥤ TopCat.{u}) : C(F.obj (op ⊤), PosetHolim F (allChains Q)) :=
  { toFun := fun z ↦
      ⟨fun c ↦ ContinuousMap.const (StdSimplex ℝ (Fin (c.1.dim + 1)))
          (F.map (homOfLE (le_top : c.1.minElem ≤ ⊤)).op z),
        by
          intro c d h w
          change F.map (homOfLE (le_top : c.1.minElem ≤ ⊤)).op z =
            (F.map (homOfLE (le_top : d.1.minElem ≤ ⊤)).op ≫
              F.map (homOfLE (Chain.minElem_le_of_subset h)).op) z
          rw [← F.map_comp]; rfl⟩
    continuous_toFun := by
      refine (continuous_pi fun c : ↥(allChains Q) ↦ ?_).subtype_mk _
      exact ContinuousMap.continuous_const'.comp
        (F.map (homOfLE (le_top : c.1.minElem ≤ ⊤)).op).hom.continuous }

lemma posetHolimTopIncl_apply [DecidableLE Q] [Fintype Q] [OrderTop Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    (z : F.obj (op ⊤)) (c : allChains Q) (w : StdSimplex ℝ (Fin (c.1.dim + 1))) :
    (posetHolimTopIncl F z).1 c w = F.map (homOfLE le_top).op z := rfl

/-- Naturality of `posetHolimTopIncl` with respect to `posetHolimMap`. -/
lemma posetHolimMap_comp_topIncl {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂] [Fintype Q₁] [Fintype Q₂]
    [OrderTop Q₁] [OrderTop Q₂] {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}}
    (π : Q₁ →o Q₂) (α : π.monotone.functor.op ⋙ F₂ ⟶ F₁) :
    (posetHolimMap (S₁ := allChains Q₁) (S₂ := allChains Q₂) π α
      (fun _ _ ↦ mem_allChains _)).comp (posetHolimTopIncl F₂) =
    (posetHolimTopIncl F₁).comp (F₂.map (homOfLE (le_top : π ⊤ ≤ ⊤)).op ≫ α.app (op ⊤)).hom := by
  ext z c w
  change α.app (op c.1.minElem)
      (F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op
        (F₂.map (homOfLE le_top).op z)) =
    F₁.map (homOfLE le_top).op (α.app (op ⊤) (F₂.map (homOfLE le_top).op z))
  have hmor :
      F₂.map (homOfLE le_top).op ≫
        F₂.map (homOfLE (le_of_eq (c.1.map_minElem π).symm)).op ≫ α.app (op c.1.minElem) =
      F₂.map (homOfLE le_top).op ≫ α.app (op ⊤) ≫ F₁.map (homOfLE le_top).op := by
    rw [← α.naturality (homOfLE (le_top : c.1.minElem ≤ ⊤)).op,
      ← Category.assoc, ← Category.assoc, ← F₂.map_comp]
    congr 1
    have hR : (π.monotone.functor.op ⋙ F₂).map (homOfLE (le_top : c.1.minElem ≤ ⊤)).op =
        F₂.map (homOfLE (π.monotone (le_top : c.1.minElem ≤ ⊤))).op := rfl
    rw [hR, ← F₂.map_comp]; congr 1
  exact ConcreteCategory.congr_hom hmor z

/-- Evaluation at `{⊤}`: `PosetHolim F (allChains Q) → F(⊤)`. -/
@[expose] noncomputable def posetHolimTopEval [DecidableLE Q] [Fintype Q] [OrderTop Q]
    (F : Qᵒᵖ ⥤ TopCat.{u}) : C(PosetHolim F (allChains Q), F.obj (op ⊤)) :=
  { toFun := fun φ ↦
      F.map (homOfLE (le_of_eq (Chain.singleton_minElem (⊤ : Q)).symm)).op
        (φ.1 ⟨Chain.singleton ⊤, mem_allChains _⟩ (stdVertex 0))
    continuous_toFun := by
      have hf : Continuous (fun φ : PosetHolim F (allChains Q) ↦
          φ.1 ⟨Chain.singleton ⊤, mem_allChains _⟩) :=
        (continuous_apply (⟨Chain.singleton ⊤, mem_allChains _⟩ : ↥(allChains Q))).comp
          continuous_subtype_val
      exact (F.map _).hom.continuous.comp ((continuous_eval_const (stdVertex 0)).comp hf) }

/-- Affine interpolation on `Δ^m` from `w` toward vertex `Fin.last m`. -/
private noncomputable def affineToLast (m : ℕ) (t : I) (w : StdSimplex ℝ (Fin (m + 1))) :
    StdSimplex ℝ (Fin (m + 1)) :=
  ⟨Finsupp.equivFunOnFinite.symm
    (fun i ↦ (1 - (t : ℝ)) * w.weights i + if i = Fin.last m then (t : ℝ) else 0), by
    intro i
    change 0 ≤ (1 - (t : ℝ)) * w.weights i + if i = Fin.last m then (t : ℝ) else 0
    have h1 : 0 ≤ (1 - (t : ℝ)) * w.weights i :=
      mul_nonneg (sub_nonneg.2 t.2.2) (w.weights_nonneg i)
    split_ifs
    · linarith [t.2.1]
    · linarith, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, w.total_of_fintype,
      Finset.sum_ite_eq' Finset.univ (Fin.last m)]
    simp⟩

private lemma continuous_affineToLast (m : ℕ) :
    Continuous (fun p : I × StdSimplex ℝ (Fin (m + 1)) ↦ affineToLast m p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun p : I × StdSimplex ℝ (Fin (m + 1)) ↦
    (1 - (p.1 : ℝ)) * p.2.weights i + if i = Fin.last m then (p.1 : ℝ) else 0)
  have h1 : Continuous (fun p : I × StdSimplex ℝ (Fin (m + 1)) ↦
      (1 - (p.1 : ℝ)) * p.2.weights i) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)
  split_ifs
  · exact h1.add (continuous_subtype_val.comp continuous_fst)
  · exact h1.add continuous_const

private lemma affineToLast_zero (m : ℕ) (w : StdSimplex ℝ (Fin (m + 1))) :
    affineToLast m 0 w = w := by
  ext i
  change (1 - ((0 : I) : ℝ)) * w.weights i + (if i = Fin.last m then ((0 : I) : ℝ) else 0) = _
  simp

private lemma affineToLast_one (m : ℕ) (w : StdSimplex ℝ (Fin (m + 1))) :
    affineToLast m 1 w = stdVertex (Fin.last m) := by
  ext i
  change (1 - ((1 : I) : ℝ)) * w.weights i + (if i = Fin.last m then ((1 : I) : ℝ) else 0) = _
  simp [stdVertex, Finsupp.single_apply, eq_comm]

private lemma map_affineToLast {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : f (Fin.last m) = Fin.last n) (t : I) (w : StdSimplex ℝ (Fin (m + 1))) :
    (affineToLast m t w).map f = affineToLast n t (w.map f) := by
  ext y
  rw [StdSimplex.weights_map_apply]
  change ∑ i ∈ Finset.univ.filter (fun i ↦ f i = y),
      ((1 - (t : ℝ)) * w.weights i + if i = Fin.last m then (t : ℝ) else 0) =
    (1 - (t : ℝ)) * (w.map f).weights y + if y = Fin.last n then (t : ℝ) else 0
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← StdSimplex.weights_map_apply]
  congr 1
  by_cases hy : y = Fin.last n
  · subst hy
    rw [Finset.sum_ite_eq']
    simp [hf]
  · simp only [hy, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hfi : f i = y := (Finset.mem_filter.1 hi).2
    have hne : i ≠ Fin.last m := fun h ↦ hy (hfi.symm.trans (h ▸ hf))
    simp [hne]

/-- For every finite poset `Q` with a top element `⊤`, `posetHolimTopIncl F` is a homotopy
equivalence `F(⊤) ≃ₕ PosetHolim F (allChains Q)`. -/
noncomputable def posetHolimTopHomotopyEquiv [DecidableEq Q] [DecidableLE Q] [Fintype Q]
    [OrderTop Q] (F : Qᵒᵖ ⥤ TopCat.{u}) :
    ContinuousMap.HomotopyEquiv (F.obj (op ⊤)) (PosetHolim F (allChains Q)) :=
  { toFun := posetHolimTopIncl F
    invFun := posetHolimTopEval F
    left_inv := by
      have heq : (posetHolimTopEval F).comp (posetHolimTopIncl F) = ContinuousMap.id _ := by
        ext z
        change (F.map (homOfLE le_top).op ≫
          F.map (homOfLE (le_of_eq (Chain.singleton_minElem (⊤ : Q)).symm)).op) z = z
        rw [← F.map_comp]
        have hid : (homOfLE (le_of_eq (Chain.singleton_minElem (⊤ : Q)).symm) ≫
            homOfLE (le_top : (Chain.singleton (⊤ : Q)).minElem ≤ ⊤)).op = 𝟙 (op ⊤) :=
          Subsingleton.elim _ _
        rw [← op_comp, hid, F.map_id]; rfl
      rw [heq]
    right_inv := by
      refine ⟨{
        toFun := fun p ↦ ⟨fun c ↦
          ⟨fun w ↦
              F.map (homOfLE (le_of_eq c.1.insertTop_minElem.symm)).op
                (p.2.1 ⟨c.1.insertTop, mem_allChains _⟩
                  (affineToLast c.1.insertTop.dim (σ p.1)
                    (w.map (Chain.inclIdx c.1.subset_insertTop)))),
            (F.map _).hom.continuous.comp
              ((p.2.1 ⟨c.1.insertTop, mem_allChains _⟩).continuous.comp
                ((continuous_affineToLast _).comp
                  (continuous_const.prodMk (StdSimplex.continuous_map ℝ _))))⟩, by
          intro c d h w
          change F.map (homOfLE (le_of_eq c.1.insertTop_minElem.symm)).op
              (p.2.1 ⟨c.1.insertTop, mem_allChains _⟩
                (affineToLast c.1.insertTop.dim (σ p.1)
                  ((w.map (Chain.inclIdx h)).map (Chain.inclIdx c.1.subset_insertTop)))) =
            F.map (homOfLE (Chain.minElem_le_of_subset h)).op
              (F.map (homOfLE (le_of_eq d.1.insertTop_minElem.symm)).op
                (p.2.1 ⟨d.1.insertTop, mem_allChains _⟩
                  (affineToLast d.1.insertTop.dim (σ p.1)
                    (w.map (Chain.inclIdx d.1.subset_insertTop)))))
          have hlast : Chain.inclIdx (Chain.insertTop_subset_insertTop h)
              (Fin.last d.1.insertTop.dim) = Fin.last c.1.insertTop.dim := by
            rw [← d.1.indexOf_top_eq_last, ← c.1.indexOf_top_eq_last]
            apply c.1.insertTop.vert.injective; apply ChainElem.ext
            rw [Chain.vert_inclIdx, Chain.vert_indexOf, Chain.vert_indexOf]
          have harg : affineToLast c.1.insertTop.dim (σ p.1)
                ((w.map (Chain.inclIdx h)).map (Chain.inclIdx c.1.subset_insertTop)) =
              (affineToLast d.1.insertTop.dim (σ p.1)
                (w.map (Chain.inclIdx d.1.subset_insertTop))).map
                (Chain.inclIdx (Chain.insertTop_subset_insertTop h)) := by
            rw [map_affineToLast hlast, ← StdSimplex.map_comp, ← StdSimplex.map_comp,
              Chain.inclIdx_trans, Chain.inclIdx_trans]
          rw [harg, p.2.2 ⟨c.1.insertTop, mem_allChains _⟩ ⟨d.1.insertTop, mem_allChains _⟩
            (Chain.insertTop_subset_insertTop h)]
          change (F.map _ ≫ F.map _) _ = (F.map _ ≫ F.map _) _
          rw [← F.map_comp, ← F.map_comp]; rfl⟩
        continuous_toFun := by
          refine (continuous_pi fun c ↦ ?_).subtype_mk _
          apply ContinuousMap.continuous_of_continuous_uncurry
          have harg : Continuous (fun q : (I × PosetHolim F (allChains Q)) ×
              StdSimplex ℝ (Fin (c.1.dim + 1)) ↦
              affineToLast c.1.insertTop.dim (σ q.1.1)
                (q.2.map (Chain.inclIdx c.1.subset_insertTop))) :=
            (continuous_affineToLast _).comp
              ((continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
                ((StdSimplex.continuous_map ℝ _).comp continuous_snd))
          have hmap : Continuous (fun q : (I × PosetHolim F (allChains Q)) ×
              StdSimplex ℝ (Fin (c.1.dim + 1)) ↦
              q.1.2.1 ⟨c.1.insertTop, mem_allChains _⟩) :=
            (continuous_apply (⟨c.1.insertTop, mem_allChains _⟩ :
              ↥(allChains Q))).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
          exact (F.map _).hom.continuous.comp
            (continuous_eval.comp (hmap.prodMk harg))
        map_zero_left := fun φ ↦ by
          ext c w
          change F.map (homOfLE (le_of_eq c.1.insertTop_minElem.symm)).op
              (φ.1 ⟨c.1.insertTop, mem_allChains _⟩
                (affineToLast c.1.insertTop.dim (σ 0)
                  (w.map (Chain.inclIdx c.1.subset_insertTop)))) =
            F.map (homOfLE le_top).op
              (F.map (homOfLE (le_of_eq (Chain.singleton_minElem (⊤ : Q)).symm)).op
                (φ.1 ⟨Chain.singleton ⊤, mem_allChains _⟩ (stdVertex 0)))
          rw [symm_zero, affineToLast_one]
          have hv : stdVertex (Fin.last c.1.insertTop.dim) =
              (stdVertex (0 : Fin ((Chain.singleton (⊤ : Q)).dim + 1))).map
                (Chain.inclIdx c.1.singleton_top_subset_insertTop) := by
            ext i
            rw [StdSimplex.weights_map_apply]
            have h0 : Chain.inclIdx c.1.singleton_top_subset_insertTop 0 =
                Fin.last c.1.insertTop.dim := by
              rw [← c.1.indexOf_top_eq_last]
              apply c.1.insertTop.vert.injective; apply ChainElem.ext
              rw [Chain.vert_inclIdx, Chain.vert_zero, Chain.vert_indexOf]
              exact Chain.singleton_minElem ⊤
            simp only [stdVertex, Finsupp.single_apply]
            by_cases hi : Fin.last c.1.insertTop.dim = i
            · subst hi
              simp only [↓reduceIte]
              have hfilt : Finset.univ.filter
                  (fun a : Fin ((Chain.singleton (⊤ : Q)).dim + 1) ↦
                    Chain.inclIdx c.1.singleton_top_subset_insertTop a =
                      Fin.last c.1.insertTop.dim) = {0} := by
                ext a
                have ha0 : a = 0 := by
                  apply Fin.ext
                  have hlt : a.val < 1 :=
                    Nat.lt_of_lt_of_eq a.isLt (by rw [Chain.singleton_dim])
                  exact Nat.lt_one_iff.1 hlt
                subst ha0; simp [h0]
              rw [hfilt]; simp
            · simp only [hi, ↓reduceIte]
              refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
              have ha0 : a = 0 := by
                apply Fin.ext
                have hlt : a.val < 1 :=
                  Nat.lt_of_lt_of_eq a.isLt (by rw [Chain.singleton_dim])
                exact Nat.lt_one_iff.1 hlt
              subst ha0
              have hfe := (Finset.mem_filter.1 ha).2
              exact absurd (h0.symm.trans hfe) hi
          rw [hv, φ.2 ⟨c.1.insertTop, mem_allChains _⟩ ⟨Chain.singleton ⊤, mem_allChains _⟩
            c.1.singleton_top_subset_insertTop]
          change (F.map _ ≫ F.map _) _ = (F.map _ ≫ F.map _) _
          rw [← F.map_comp, ← F.map_comp]; rfl
        map_one_left := fun φ ↦ by
          ext c w
          change F.map (homOfLE (le_of_eq c.1.insertTop_minElem.symm)).op
              (φ.1 ⟨c.1.insertTop, mem_allChains _⟩
                (affineToLast c.1.insertTop.dim (σ 1)
                  (w.map (Chain.inclIdx c.1.subset_insertTop)))) = φ.1 c w
          rw [symm_one, affineToLast_zero,
            φ.2 ⟨c.1.insertTop, mem_allChains _⟩ c c.1.subset_insertTop w]
          change (F.map _ ≫ F.map _) (φ.1 c w) = φ.1 c w
          rw [← F.map_comp]
          have hid : (homOfLE (le_of_eq c.1.insertTop_minElem.symm) ≫
              homOfLE (Chain.minElem_le_of_subset c.1.subset_insertTop)).op =
              𝟙 (op c.1.minElem) := Subsingleton.elim _ _
          rw [← op_comp, hid, F.map_id]; rfl }⟩ }

/-- For every finite poset `Q` with a top element `⊤`, `posetHolimTopIncl F` is a topological weak
homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_posetHolimTopIncl [DecidableLE Q] [Fintype Q]
    [OrderTop Q] (F : Qᵒᵖ ⥤ TopCat.{u}) :
    (posetHolimTopIncl F).IsWeakHomotopyEquivalence := by
  classical exact (posetHolimTopHomotopyEquiv F).isWeakHomotopyEquivalence

/-- Chains whose elements all lie in a subset `J : Set Q`. -/
noncomputable def chainsIn [Fintype Q] (J : Set Q) : Finset (Chain Q) := by
  classical
  exact (allChains Q).filter fun c : Chain Q ↦ ∀ q ∈ c.1, q ∈ J

lemma mem_chainsIn [Fintype Q] {J : Set Q} {c : Chain Q} :
    c ∈ chainsIn J ↔ ∀ q ∈ c.1, q ∈ J := by
  classical simp [chainsIn, mem_allChains]

lemma isSubchainClosed_chainsIn [Fintype Q] (J : Set Q) : IsSubchainClosed (chainsIn J) := by
  intro c hc d hdc
  rw [mem_chainsIn] at hc ⊢
  exact fun q hq ↦ hc q (hdc hq)

/-- If `π : Q₁ ↪o Q₂` is an order embedding onto `J = Set.range π` and `α` is a natural
isomorphism `π.op ⋙ F₂ ≅ F₁`, then `posetHolimMap` restricts to a homeomorphism
`PosetHolim F₂ (chainsIn (Set.range π)) ≃ₜ PosetHolim F₁ (allChains Q₁)`. -/
noncomputable def posetHolimEmbHomeo {Q₁ Q₂ : Type} [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableLE Q₁] [DecidableEq Q₂] [DecidableLE Q₂]
    [Fintype Q₁] [Fintype Q₂] {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}}
    (π : Q₁ ↪o Q₂) (α : π.toOrderHom.monotone.functor.op ⋙ F₂ ≅ F₁) :
    PosetHolim F₂ (chainsIn (Set.range π)) ≃ₜ PosetHolim F₁ (allChains Q₁) := by
  have hS : ∀ c ∈ allChains Q₁, c.map π.toOrderHom ∈ chainsIn (Set.range π) := by
    intro c _
    rw [mem_chainsIn]
    intro q hq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨a, rfl⟩
  let toF : C(PosetHolim F₂ (chainsIn (Set.range π)), PosetHolim F₁ (allChains Q₁)) :=
    posetHolimMap π.toOrderHom α.hom hS
  have hpre : ∀ c : chainsIn (Set.range π), ∃ d : Chain Q₁, d.map π.toOrderHom = c.1 := by
    intro ⟨c, hc⟩
    rw [mem_chainsIn] at hc
    let s : Finset Q₁ := Finset.univ.filter fun a ↦ π a ∈ c.1
    have hs_img : s.image π = c.1 := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hq
        obtain ⟨a, rfl⟩ := hc q hq
        exact ⟨a, hq, rfl⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨q, hq⟩ := c.2.1
      obtain ⟨a, rfl⟩ := hc q hq
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hq⟩⟩
    have hs_tot : ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a := by
      intro a ha b hb
      rcases c.2.2 (π a) (Finset.mem_filter.1 ha).2 (π b) (Finset.mem_filter.1 hb).2 with h | h
      · exact Or.inl (π.le_iff_le.1 h)
      · exact Or.inr (π.le_iff_le.1 h)
    exact ⟨⟨s, hs_ne, hs_tot⟩, Subtype.ext hs_img⟩
  have hmap_inj : Function.Injective (fun d : Chain Q₁ ↦ d.map π.toOrderHom) := by
    intro d₁ d₂ h
    dsimp only at h
    apply Subtype.ext; ext a
    have hval : d₁.1.image π = d₂.1.image π := congrArg Subtype.val h
    have hmem : π a ∈ d₁.1.image π ↔ π a ∈ d₂.1.image π := by rw [hval]
    simpa [Finset.mem_image, π.injective.eq_iff] using hmem
  have hdim_eq : ∀ d : Chain Q₁, (d.map π.toOrderHom).dim = d.dim := fun d ↦ by
    change (d.1.image π).card - 1 = d.1.card - 1
    rw [Finset.card_image_of_injective d.1 π.injective]
  have hidx_eq : ∀ d : Chain Q₁,
      (fun i : Fin (d.dim + 1) ↦
        Fin.cast (congrArg (· + 1) (hdim_eq d)) (d.mapIdx π.toOrderHom i)) = id := by
    intro d
    apply Chain.strictMono_fin_unique
    · intro a b hab
      have hlt : π (d.vert a).val < π (d.vert b).val := π.strictMono (d.vert.strictMono hab)
      have hlt' : ((d.map π.toOrderHom).vert (d.mapIdx π.toOrderHom a)).val <
          ((d.map π.toOrderHom).vert (d.mapIdx π.toOrderHom b)).val := by
        simpa [Chain.vert_mapIdx] using hlt
      exact (d.map π.toOrderHom).vert.strictMono.lt_iff_lt.1 hlt'
    · exact strictMono_id
    · ext x
      simp only [Set.mem_range, id_eq, exists_eq, iff_true]
      obtain ⟨q, hq, hπq⟩ := Finset.mem_image.1
        ((d.map π.toOrderHom).vert (Fin.cast (congrArg (· + 1) (hdim_eq d)).symm x)).mem
      refine ⟨d.indexOf q hq, ?_⟩
      apply Fin.ext
      have hidx : d.mapIdx π.toOrderHom (d.indexOf q hq) =
          Fin.cast (congrArg (· + 1) (hdim_eq d)).symm x := by
        apply (d.map π.toOrderHom).vert.injective; apply ChainElem.ext
        simpa [Chain.vert_mapIdx] using hπq
      simp [hidx]
  have hvert_cast : ∀ (d : Chain Q₁) (c : Chain Q₂) (hd : d.map π.toOrderHom = c)
      (i : Fin (c.dim + 1)),
      π (d.vert (Fin.cast (by rw [← hd, hdim_eq d]) i)).val = (c.vert i).val := by
    intro d c hd i
    have he := congrFun (hidx_eq d) (Fin.cast (by rw [← hd, hdim_eq d]) i)
    have h2 : ((d.map π.toOrderHom).vert
        (d.mapIdx π.toOrderHom (Fin.cast (by rw [← hd, hdim_eq d]) i))).val =
        π (d.vert (Fin.cast (by rw [← hd, hdim_eq d]) i)).val :=
      Chain.vert_mapIdx π.toOrderHom d _
    rw [← h2]
    have h4 : d.mapIdx π.toOrderHom (Fin.cast (by rw [← hd, hdim_eq d]) i) =
        Fin.cast (congrArg (fun x : Chain Q₂ ↦ x.dim + 1) hd.symm) i :=
      Fin.ext (by simpa using congrArg Fin.val he)
    rw [h4]
    exact Chain.vert_cast_eq hd.symm i
  let invF : C(PosetHolim F₁ (allChains Q₁), PosetHolim F₂ (chainsIn (Set.range π))) :=
    { toFun := fun ψ ↦ ⟨fun c ↦
        let d := (hpre c).choose
        let hd : d.map π.toOrderHom = c.1 := (hpre c).choose_spec
        let castD : Fin (c.1.dim + 1) → Fin (d.dim + 1) :=
          Fin.cast (by rw [← hd, hdim_eq d])
        ⟨fun w ↦
            F₂.map (homOfLE (le_of_eq (hd ▸ d.map_minElem π.toOrderHom))).op
              (α.inv.app (op d.minElem) (ψ.1 ⟨d, mem_allChains _⟩ (w.map castD))),
          (F₂.map _).hom.continuous.comp
            ((α.inv.app (op d.minElem)).hom.continuous.comp
              ((ψ.1 ⟨d, mem_allChains _⟩).continuous.comp (StdSimplex.continuous_map ℝ _)))⟩, by
        intro c₁ c₂ hsub w
        let d₁ := (hpre c₁).choose
        have hd₁ : d₁.map π.toOrderHom = c₁.1 := (hpre c₁).choose_spec
        let d₂ := (hpre c₂).choose
        have hd₂ : d₂.map π.toOrderHom = c₂.1 := (hpre c₂).choose_spec
        have hdsub : d₂.1 ⊆ d₁.1 := by
          intro a ha
          have h1 : d₁.1.image π = c₁.1.1 := congrArg Subtype.val hd₁
          have h2 : d₂.1.image π = c₂.1.1 := congrArg Subtype.val hd₂
          have hmem : π a ∈ d₁.1.image π := by
            rw [h1]; exact hsub (h2 ▸ Finset.mem_image_of_mem π ha)
          obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hmem
          exact (π.injective hba) ▸ hb
        have harg : (w.map (Chain.inclIdx hsub)).map (Fin.cast (by rw [← hd₁, hdim_eq d₁])) =
            (w.map (Fin.cast (by rw [← hd₂, hdim_eq d₂]))).map (Chain.inclIdx hdsub) := by
          rw [← StdSimplex.map_comp, ← StdSimplex.map_comp]
          congr 1; funext i
          apply d₁.vert.injective; apply ChainElem.ext
          apply π.injective
          have h1 := hvert_cast d₁ c₁.1 hd₁ (Chain.inclIdx hsub i)
          have h2 := hvert_cast d₂ c₂.1 hd₂ i
          dsimp only [Function.comp_apply]
          rw [h1, Chain.vert_inclIdx, Chain.vert_inclIdx, h2]
        change F₂.map (homOfLE (le_of_eq (hd₁ ▸ d₁.map_minElem π.toOrderHom))).op
            (α.inv.app (op d₁.minElem)
              (ψ.1 ⟨d₁, mem_allChains _⟩
                ((w.map (Chain.inclIdx hsub)).map (Fin.cast (by rw [← hd₁, hdim_eq d₁]))))) =
          F₂.map (homOfLE (Chain.minElem_le_of_subset hsub)).op
            (F₂.map (homOfLE (le_of_eq (hd₂ ▸ d₂.map_minElem π.toOrderHom))).op
              (α.inv.app (op d₂.minElem)
                (ψ.1 ⟨d₂, mem_allChains _⟩ (w.map (Fin.cast (by rw [← hd₂, hdim_eq d₂]))))))
        rw [harg, ψ.2 ⟨d₁, mem_allChains _⟩ ⟨d₂, mem_allChains _⟩ hdsub]
        have hmor :
            F₁.map (homOfLE (Chain.minElem_le_of_subset hdsub)).op ≫
              α.inv.app (op d₁.minElem) ≫
                F₂.map (homOfLE (le_of_eq (hd₁ ▸ d₁.map_minElem π.toOrderHom))).op =
            α.inv.app (op d₂.minElem) ≫
              F₂.map (homOfLE (le_of_eq (hd₂ ▸ d₂.map_minElem π.toOrderHom))).op ≫
                F₂.map (homOfLE (Chain.minElem_le_of_subset hsub)).op := by
          rw [← Category.assoc, α.inv.naturality (homOfLE (Chain.minElem_le_of_subset hdsub)).op,
            Category.assoc]
          congr 1
          change F₂.map _ ≫ F₂.map _ = F₂.map _ ≫ F₂.map _
          rw [← F₂.map_comp, ← F₂.map_comp]; congr 1
        exact ConcreteCategory.congr_hom hmor _⟩
      continuous_toFun := by
        refine (continuous_pi fun c ↦ ?_).subtype_mk _
        let d := (hpre c).choose
        let hd : d.map π.toOrderHom = c.1 := (hpre c).choose_spec
        let castD : Fin (c.1.dim + 1) → Fin (d.dim + 1) := Fin.cast (by rw [← hd, hdim_eq d])
        have hf : Continuous (fun ψ : PosetHolim F₁ (allChains Q₁) ↦
            ψ.1 ⟨d, mem_allChains _⟩) :=
          (continuous_apply (⟨d, mem_allChains _⟩ : ↥(allChains Q₁))).comp continuous_subtype_val
        have hpreC : Continuous (fun g : C(StdSimplex ℝ (Fin (d.dim + 1)),
            F₁.obj (op d.minElem)) ↦
            g.comp ⟨StdSimplex.map castD, StdSimplex.continuous_map ℝ _⟩) :=
          ContinuousMap.continuous_precomp _
        have hpostC : Continuous (fun g : C(StdSimplex ℝ (Fin (c.1.dim + 1)),
            F₁.obj (op d.minElem)) ↦
            (α.inv.app (op d.minElem) ≫
              F₂.map (homOfLE (le_of_eq (hd ▸ d.map_minElem π.toOrderHom))).op).hom.comp g) :=
          ContinuousMap.continuous_postcomp _
        exact hpostC.comp (hpreC.comp hf) }
  exact
    { toFun := toF
      invFun := invF
      left_inv := fun φ ↦ by
        ext c w
        let d := (hpre c).choose
        have hd : d.map π.toOrderHom = c.1 := (hpre c).choose_spec
        have hmor :
            F₂.map (homOfLE (le_of_eq (d.map_minElem π.toOrderHom).symm)).op ≫
              (α.hom.app (op d.minElem) ≫ α.inv.app (op d.minElem)) ≫
              F₂.map (homOfLE (le_of_eq (hd ▸ d.map_minElem π.toOrderHom))).op =
            F₂.map (homOfLE (le_of_eq (congrArg Chain.minElem hd.symm))).op := by
          have hinv : α.hom.app (op d.minElem) ≫ α.inv.app (op d.minElem) = 𝟙 _ :=
            congrArg (fun t ↦ t.app (op d.minElem)) α.hom_inv_id
          rw [hinv]
          change F₂.map _ ≫ 𝟙 _ ≫ F₂.map _ = F₂.map _
          rw [Category.id_comp, ← F₂.map_comp]; congr 1
        change (F₂.map (homOfLE (le_of_eq (d.map_minElem π.toOrderHom).symm)).op ≫
            (α.hom.app (op d.minElem) ≫ α.inv.app (op d.minElem)) ≫
            F₂.map (homOfLE (le_of_eq (hd ▸ d.map_minElem π.toOrderHom))).op)
            (φ.1 ⟨d.map π.toOrderHom, hS d (mem_allChains _)⟩
              ((w.map (Fin.cast (by rw [← hd, hdim_eq d]))).map (d.mapIdx π.toOrderHom))) =
          φ.1 c w
        rw [hmor, ← StdSimplex.map_comp]
        have harg : w.map (d.mapIdx π.toOrderHom ∘ Fin.cast (by rw [← hd, hdim_eq d])) =
            w.map (Fin.cast (congrArg (fun x : Chain Q₂ ↦ x.dim + 1) hd.symm)) := by
          congr 1; funext i
          have hi := congrArg Fin.val
            (congrFun (hidx_eq d) (Fin.cast (by rw [← hd, hdim_eq d]) i))
          simp only [Fin.val_cast, id_eq] at hi
          exact Fin.ext (by simpa [Fin.val_cast] using hi)
        rw [harg]
        exact posetHolim_eval_eq φ (c₁ := ⟨d.map π.toOrderHom, hS d (mem_allChains _)⟩)
          (c₂ := c) hd w
      right_inv := fun ψ ↦ by
        ext d w
        let c : chainsIn (Set.range π) := ⟨d.1.map π.toOrderHom, hS d.1 (mem_allChains _)⟩
        let d' : Chain Q₁ := (hpre c).choose
        have hd' : d'.map π.toOrderHom = c.1 := (hpre c).choose_spec
        have hdeq : d' = d.1 := hmap_inj hd'
        have hmin' : c.1.minElem = π d'.minElem := hd' ▸ d'.map_minElem π.toOrderHom
        have hdim' : (d.1.map π.toOrderHom).dim + 1 = d'.dim + 1 := by
          rw [hdim_eq d.1, hdeq]
        change (α.inv.app (op d'.minElem) ≫
            (F₂.map (homOfLE (le_of_eq hmin')).op ≫
              F₂.map (homOfLE (le_of_eq (d.1.map_minElem π.toOrderHom).symm)).op) ≫
            α.hom.app (op d.1.minElem))
            (ψ.1 ⟨d', mem_allChains _⟩
              ((w.map (d.1.mapIdx π.toOrderHom)).map (Fin.cast hdim'))) =
          ψ.1 d w
        have harg : (w.map (d.1.mapIdx π.toOrderHom)).map (Fin.cast hdim') =
            w.map (Fin.cast (congrArg (fun x : Chain Q₁ ↦ x.dim + 1) hdeq.symm)) := by
          rw [← StdSimplex.map_comp]
          congr 1; funext i
          have hi := congrArg Fin.val (congrFun (hidx_eq d.1) i)
          simp only [Fin.val_cast, id_eq] at hi
          exact Fin.ext (by simpa [Fin.val_cast] using hi)
        rw [harg]
        have hmor :
            α.inv.app (op d'.minElem) ≫
              (F₂.map (homOfLE (le_of_eq hmin')).op ≫
                F₂.map (homOfLE (le_of_eq (d.1.map_minElem π.toOrderHom).symm)).op) ≫
              α.hom.app (op d.1.minElem) =
            F₁.map (homOfLE (le_of_eq (congrArg Chain.minElem hdeq.symm))).op := by
          have hcomp0 :
              F₂.map (homOfLE (le_of_eq hmin')).op ≫
                F₂.map (homOfLE (le_of_eq (d.1.map_minElem π.toOrderHom).symm)).op =
              F₂.map (homOfLE (le_of_eq
                (congrArg (fun x : Chain Q₁ ↦ π x.minElem) hdeq.symm))).op := by
            rw [← F₂.map_comp]; congr 1
          have hcomp :
              (F₂.map (homOfLE (le_of_eq hmin')).op ≫
                F₂.map (homOfLE (le_of_eq (d.1.map_minElem π.toOrderHom).symm)).op :
                (π.toOrderHom.monotone.functor.op ⋙ F₂).obj (op d'.minElem) ⟶
                (π.toOrderHom.monotone.functor.op ⋙ F₂).obj (op d.1.minElem)) =
              (π.toOrderHom.monotone.functor.op ⋙ F₂).map
                (homOfLE (le_of_eq (congrArg Chain.minElem hdeq.symm))).op := hcomp0
          change α.inv.app (op d'.minElem) ≫
            (_ : (π.toOrderHom.monotone.functor.op ⋙ F₂).obj (op d'.minElem) ⟶
              (π.toOrderHom.monotone.functor.op ⋙ F₂).obj (op d.1.minElem)) ≫
            α.hom.app (op d.1.minElem) = _
          rw [hcomp, ← Category.assoc,
            ← α.inv.naturality (homOfLE (le_of_eq (congrArg Chain.minElem hdeq.symm))).op,
            Category.assoc]
          have hinv : α.inv.app (op d.1.minElem) ≫ α.hom.app (op d.1.minElem) = 𝟙 _ :=
            congrArg (fun t ↦ t.app (op d.1.minElem)) α.inv_hom_id
          rw [hinv, Category.comp_id]
        rw [hmor]
        exact posetHolim_eval_eq ψ (c₁ := ⟨d', mem_allChains _⟩) (c₂ := d) hdeq w
      continuous_toFun := toF.continuous
      continuous_invFun := invF.continuous }

/-- For two disjoint downward-closed subsets `J₁, J₂ ⊆ Q`, `PosetHolim F (chainsIn (J₁ ∪ J₂))`
splits homeomorphically as `PosetHolim F (chainsIn J₁) × PosetHolim F (chainsIn J₂)`. -/
noncomputable def posetHolimDisjointProdHomeo [DecidableLE Q] [Fintype Q] (F : Qᵒᵖ ⥤ TopCat.{u})
    {J₁ J₂ : Set Q} (hJ₁ : ∀ a b : Q, a ≤ b → b ∈ J₁ → a ∈ J₁)
    (hJ₂ : ∀ a b : Q, a ≤ b → b ∈ J₂ → a ∈ J₂) (hdisj : Disjoint J₁ J₂) :
    PosetHolim F (chainsIn (J₁ ∪ J₂)) ≃ₜ
      PosetHolim F (chainsIn J₁) × PosetHolim F (chainsIn J₂) := by
  classical
  have hsub₁ : chainsIn J₁ ⊆ chainsIn (J₁ ∪ J₂) := fun c hc ↦
    mem_chainsIn.2 fun q hq ↦ Or.inl (mem_chainsIn.1 hc q hq)
  have hsub₂ : chainsIn J₂ ⊆ chainsIn (J₁ ∪ J₂) := fun c hc ↦
    mem_chainsIn.2 fun q hq ↦ Or.inr (mem_chainsIn.1 hc q hq)
  have hsplit : ∀ c ∈ chainsIn (J₁ ∪ J₂), c ∈ chainsIn J₁ ∨ c ∈ chainsIn J₂ := by
    intro c hc
    have hc' := mem_chainsIn.1 hc
    let topEl : Q := (c.vert (Fin.last c.dim)).val
    have htop_ge : ∀ q ∈ c.1, q ≤ topEl := fun q hq ↦ by
      have := (c.vert_le_vert_iff).2 (Fin.le_last (c.indexOf q hq))
      rwa [c.vert_indexOf q hq] at this
    rcases hc' topEl (c.vert (Fin.last c.dim)).mem with h1 | h2
    · exact Or.inl (mem_chainsIn.2 fun q hq ↦ hJ₁ q topEl (htop_ge q hq) h1)
    · exact Or.inr (mem_chainsIn.2 fun q hq ↦ hJ₂ q topEl (htop_ge q hq) h2)
  have hdisjC : ∀ c : Chain Q, c ∈ chainsIn J₁ → c ∈ chainsIn J₂ → False := by
    intro c h1 h2
    obtain ⟨q, hq⟩ := c.2.1
    exact Set.disjoint_left.1 hdisj (mem_chainsIn.1 h1 q hq) (mem_chainsIn.1 h2 q hq)
  exact
    { toFun := fun φ ↦ (posetHolimRestrict F hsub₁ φ, posetHolimRestrict F hsub₂ φ)
      invFun := fun p ↦ ⟨fun c ↦
          if h1 : c.1 ∈ chainsIn J₁ then p.1.1 ⟨c.1, h1⟩
          else p.2.1 ⟨c.1, (hsplit c.1 c.2).resolve_left h1⟩, by
        intro c d h w
        by_cases hc1 : c.1 ∈ chainsIn J₁
        · have hd1 : d.1 ∈ chainsIn J₁ := isSubchainClosed_chainsIn J₁ c.1 hc1 d.1 h
          simp only [hc1, hd1, ↓reduceDIte]
          exact p.1.2 ⟨c.1, hc1⟩ ⟨d.1, hd1⟩ h w
        · have hc2 : c.1 ∈ chainsIn J₂ := (hsplit c.1 c.2).resolve_left hc1
          have hd2 : d.1 ∈ chainsIn J₂ := isSubchainClosed_chainsIn J₂ c.1 hc2 d.1 h
          have hd1 : d.1 ∉ chainsIn J₁ := fun h1 ↦ hdisjC d.1 h1 hd2
          simp only [hc1, hd1, ↓reduceDIte]
          exact p.2.2 ⟨c.1, hc2⟩ ⟨d.1, hd2⟩ h w⟩
      left_inv := fun φ ↦ by
        ext ⟨c, hc⟩ w
        change (if h1 : c ∈ chainsIn J₁ then φ.1 ⟨c, hsub₁ h1⟩ else φ.1 ⟨c, _⟩) w = φ.1 ⟨c, hc⟩ w
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply PosetHolim.ext; rintro ⟨c, hc⟩
          exact dite_eq_left hc
        · apply PosetHolim.ext; rintro ⟨c, hc⟩
          have h1 : c ∉ chainsIn J₁ := fun h ↦ hdisjC c h hc
          exact dite_eq_right h1
      continuous_toFun :=
        (posetHolimRestrict F hsub₁).continuous.prodMk (posetHolimRestrict F hsub₂).continuous
      continuous_invFun := by
        refine (continuous_pi fun c ↦ ?_).subtype_mk _
        by_cases h1 : c.1 ∈ chainsIn J₁
        · simp only [h1, ↓reduceDIte]
          exact (continuous_apply (⟨c.1, h1⟩ : ↥(chainsIn J₁))).comp
            (continuous_subtype_val.comp continuous_fst)
        · simp only [h1, ↓reduceDIte]
          exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd) }

end PosetHolimCore

/-- Master joint-restriction Hurewicz fibration theorem: given two order embeddings `π₁ : Q₁ ↪o Q`
and `π₂ : Q₂ ↪o Q` onto disjoint downward-closed ideals of `Q` and natural isomorphisms `α₁, α₂`,
the paired functorial restriction map
`PosetHolim F (allChains Q) → PosetHolim F₁ (allChains Q₁) × PosetHolim F₂ (allChains Q₂)`
is a Hurewicz fibration. -/
theorem isHurewiczFibration_posetHolim_pairEmb {Q Q₁ Q₂ : Type}
    [PartialOrder Q] [PartialOrder Q₁] [PartialOrder Q₂]
    [DecidableEq Q] [DecidableLE Q] [DecidableLE Q₁] [DecidableLE Q₂]
    [Fintype Q] [Fintype Q₁] [Fintype Q₂]
    {F : Qᵒᵖ ⥤ TopCat.{u}} {F₁ : Q₁ᵒᵖ ⥤ TopCat.{u}} {F₂ : Q₂ᵒᵖ ⥤ TopCat.{u}}
    (π₁ : Q₁ ↪o Q) (π₂ : Q₂ ↪o Q)
    (α₁ : π₁.toOrderHom.monotone.functor.op ⋙ F ≅ F₁)
    (α₂ : π₂.toOrderHom.monotone.functor.op ⋙ F ≅ F₂)
    (hJ₁ : ∀ a b : Q, a ≤ b → b ∈ Set.range π₁ → a ∈ Set.range π₁)
    (hJ₂ : ∀ a b : Q, a ≤ b → b ∈ Set.range π₂ → a ∈ Set.range π₂)
    (hdisj : Disjoint (Set.range π₁) (Set.range π₂)) :
    TauCeti.IsHurewiczFibration.{w} (fun φ : PosetHolim F (allChains Q) ↦
      (posetHolimMap (S₁ := allChains Q₁) (S₂ := allChains Q)
          π₁.toOrderHom α₁.hom (fun _ _ ↦ mem_allChains _) φ,
       posetHolimMap (S₁ := allChains Q₂) (S₂ := allChains Q)
          π₂.toOrderHom α₂.hom (fun _ _ ↦ mem_allChains _) φ)) := by
  let hres := isHurewiczFibration_posetHolimRestrict.{u, w} F
    (isSubchainClosed_chainsIn (Set.range π₁ ∪ Set.range π₂))
    isSubchainClosed_allChains
    (subset_allChains _)
  let eProd := (posetHolimDisjointProdHomeo F hJ₁ hJ₂ hdisj).trans
    ((posetHolimEmbHomeo π₁ α₁).prodCongr (posetHolimEmbHomeo π₂ α₂))
  have hcomp : (fun φ : PosetHolim F (allChains Q) ↦
      (posetHolimMap (S₁ := allChains Q₁) (S₂ := allChains Q)
          π₁.toOrderHom α₁.hom (fun _ _ ↦ mem_allChains _) φ,
       posetHolimMap (S₁ := allChains Q₂) (S₂ := allChains Q)
          π₂.toOrderHom α₂.hom (fun _ _ ↦ mem_allChains _) φ)) =
      eProd ∘ posetHolimRestrict F
        (subset_allChains (chainsIn (Set.range π₁ ∪ Set.range π₂))) := by
    funext φ
    apply Prod.ext <;> (ext c w; rfl)
  rw [hcomp]
  exact eProd.isHurewiczFibration.comp hres

end CategoryTheory.SimplicialObject.BoorsReedy
