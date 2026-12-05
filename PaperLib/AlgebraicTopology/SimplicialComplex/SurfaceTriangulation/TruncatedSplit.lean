module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.EdgeShrink
public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.SplitCore

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Models
/-!
# Truncated Corner Splitting on Surface Triangulations

Combinatorial boundary vertex splitting (`truncatedCornerSplit`) along `IsTruncatedLinkSplit`:
boundary-edge creation, preservation of surface / once-punctured / Möbius / disk triangulations,
Euler characteristic, orientability, right-inverse equivalence ($\mathrm{sh} \circ \mathrm{sp}
\simeq \mathrm{id}$), and `Fin 3` witnesses.

## Main declarations
- `isBoundaryEdge_truncatedCornerSplit`, `edgeShrinkTruncatedCornerSplitEquiv`,
  `IsSurfaceTriangulation.isSurfaceTriangulation_truncatedCornerSplit`,
  `IsOncePuncturedSurfaceTriangulation.truncatedCornerSplit`,
  `IsSurfaceTriangulation.eulerChar_truncatedCornerSplit`,
  `isCombinatoriallyOrientable_truncatedCornerSplit_iff`,
  `IsOncePuncturedSurfaceTriangulation.isMobiusBand_truncatedCornerSplit_iff`,
  `IsMobiusBandTriangulation.isMobiusBandTriangulation_truncatedCornerSplit`,
  `IsDiskTriangulation.isDiskTriangulation_truncatedCornerSplit`,
  `exists_isTruncatedLinkSplit_fin_three`, `exists_isTruncatedCorner_and_not_fin_three`.
-/

public section
namespace AbstractSimplicialComplex
variable {ι : Type*} {K : AbstractSimplicialComplex ι}
private abbrev lEnds (L : PreAbstractSimplicialComplex ι) : Set ι :=
  {x ∈ L.vertices | ({y : ι | L.oneSkeleton.Adj x y}).ncard = 1}

private abbrev lkAdj (L : PreAbstractSimplicialComplex ι) (x y : ι) : Prop := L.oneSkeleton.Adj x y

private lemma someInj {a b : ι} (h : some a = some b) : a = b := Option.some_injective ι h

private lemma eqSing {α : Type*} {a b : α} (h : a ∈ ({b} : Set α)) : a = b := h

private lemma memV_adj {L : PreAbstractSimplicialComplex ι} {x y : ι} (h : L.oneSkeleton.Adj x y) :
    y ∈ L.vertices := PreAbstractSimplicialComplex.mem_vertices_of_oneSkeleton_adj h

private lemma lkAdj_iff [DecidableEq ι] {x a b : ι} :
    lkAdj (K.vertexLink x) a b ↔ a ≠ b ∧ x ≠ a ∧ x ≠ b ∧ ({x, a, b} : Finset ι) ∈ K :=
  oneSkeleton_vertexLink_adj_iff

private lemma card_triple [DecidableEq ι] {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma perm132 [DecidableEq ι] (a b c : ι) : ({a, c, b} : Finset ι) = {a, b, c} := by
  ext; simp [or_comm]

private lemma perm213 [DecidableEq ι] (a b c : ι) : ({b, a, c} : Finset ι) = {a, b, c} := by
  ext; simp [or_left_comm]

private lemma perm312 [DecidableEq ι] (a b c : ι) : ({c, a, b} : Finset ι) = {a, b, c} := by
  ext; simp; tauto

private lemma img_elim_mem [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)}
    (hvu : K.oneSkeleton.Adj v u) {ω : Finset (Option ι)} (hω : ω ∈ splitComplex K v E₁ {u}) :
    ω.image (Option.elim' v id) ∈ K := by
  obtain ⟨hωne, hc⟩ := mem_splitComplex_iff.mp hω; have hne := hωne.image (Option.elim' v id)
  rcases hc with hc1 | ⟨t, ht, hs⟩ | ⟨τ, hτK, _, _, hs⟩ | ⟨e, _, hl, _, hs⟩ | ⟨e, _, hl, _, hs⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.image_singleton]; exact K.singleton_mem _
  · cases eqSing ht
    refine (K.isRelLowerSet_faces (oneSkeleton_adj.mp hvu).2).2 (fun x hx ↦ ?_) hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; rcases hs ha with rfl | rfl | rfl <;> simp
  · refine (K.isRelLowerSet_faces hτK).2 (fun x hx ↦ ?_) hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨b, hbτ, rfl⟩ := hs ha; exact hbτ
  all_goals
    refine (K.isRelLowerSet_faces (mem_vertexLink_iff.mp hl).2.2).2 (fun x hx ↦ ?_) hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rcases hs ha with rfl | ⟨b, hb, rfl⟩ <;> [simp; exact Finset.mem_insert_of_mem hb]

private lemma splitComplex_nc (v : ι) (E₁ : Set (Finset ι)) (S : Set ι) :
    (splitComplex K v E₁ S).IsNonCollidingShrink (some v) none := by
  classical
  rw [isNonCollidingShrink_iff_finset]
  rintro (_ | x) (_ | y) hcd hcv hdv hcn hdn h1 h2; any_goals exact hcn rfl
  · exact hdn rfl
  · have hxy : x ≠ y := fun h ↦ hcd (congrArg some h)
    have hxv : v ≠ x := fun h ↦ hcv (congrArg some h.symm)
    have hyv : v ≠ y := fun h ↦ hdv (congrArg some h.symm)
    exact ((mem_splitComplex_v_xy hxy hxv hyv).mp h1).1
      ((mem_splitComplex_none_xy hxy hxv hyv).mp h2).1

private lemma symm_rel_iff (P Q : Option ι → Option ι → Prop) (hPs : ∀ a b, P a b → P b a) (hQs : ∀
    a b, Q a b → Q b a) (hPi : ∀ a, ¬ P a a) (hQi : ∀ a, ¬ Q a a) (hnone : ∀ y, P none (some y) ↔ Q
    none (some y)) (hsome : ∀ x y, x ≠ y → (P (some x) (some y) ↔ Q (some x) (some y))) (a b :
    Option ι) : P a b ↔ Q a b := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    [exact iff_of_false (hPi none) (hQi none); exact hnone y;
     exact ⟨fun h ↦ hQs _ _ ((hnone x).mp (hPs _ _ h)),
       fun h ↦ hPs _ _ ((hnone x).mpr (hQs _ _ h))⟩;
     by_cases hxy : x = y <;> [exact hxy ▸ iff_of_false (hPi _) (hQi _); exact hsome x y hxy]]

private lemma symm_some_iff (v : ι) (P Q : Option ι → Option ι → Prop) (hPs : ∀ a b, P a b → P b a)
    (hQs : ∀ a b, Q a b → Q b a) (hv : ∀ y, y ≠ v → (P (some v) (some y) ↔ Q (some v) (some y)))
    (hne : ∀ x y, x ≠ y → x ≠ v → y ≠ v → (P (some x) (some y) ↔ Q (some x) (some y))) {x y : ι}
    (hxy : x ≠ y) : P (some x) (some y) ↔ Q (some x) (some y) := by
  by_cases hxv : x = v; · subst x; exact hv y hxy.symm
  by_cases hyv : y = v <;> [skip; exact hne x y hxy hxv hyv]
  subst y; exact ⟨fun h ↦ hQs _ _ ((hv x hxv).mp (hPs _ _ h)),
    fun h ↦ hPs _ _ ((hv x hxv).mpr (hQs _ _ h))⟩

private lemma nv_link_adj [DecidableEq ι] (isN : Bool) {v : ι} {E₁ : Set (Finset ι)} {S : Set ι}
    (hSv : ∀ t ∈ S, t ≠ v) (p q : Option ι) :
    let z0 := if isN then none else some v; let z1 := if isN then some v else none
    lkAdj ((splitComplex K v E₁ S).vertexLink z0) p q ↔
      (∃ a b, some a = p ∧ some b = q ∧ ((({a, b} : Finset ι) ∈ E₁) ↔ isN = true) ∧
        lkAdj (K.vertexLink v) a b) ∨
      (p = z1 ∧ ∃ t ∈ S, q = some t) ∨ (q = z1 ∧ ∃ t ∈ S, p = some t) := by
  let z0 := if isN then none else some v; let z1 := if isN then some v else none
  let P := lkAdj ((splitComplex K v E₁ S).vertexLink z0)
  let Q := fun a b : Option ι ↦ (∃ c d, some c = a ∧ some d = b ∧ ((({c, d} : Finset ι) ∈ E₁) ↔ isN
    = true) ∧ lkAdj (K.vertexLink v) c d) ∨ (a = z1 ∧ ∃ t ∈ S, b = some t) ∨ (b = z1 ∧ ∃ t ∈ S, a =
    some t)
  have hQs : ∀ a b, Q a b → Q b a := fun _ _ h ↦ h.imp
    (fun ⟨c, d, hc, hd, he, hlk⟩ ↦ ⟨d, c, hd, hc, Finset.pair_comm c d ▸ he, hlk.symm⟩) Or.symm
  refine symm_rel_iff P Q (fun _ _ h ↦ h.symm) hQs (fun _ h ↦ h.ne rfl) (fun a h ↦ ?_) (fun y ↦ ?_)
    (fun x y hxy ↦ symm_some_iff v P Q (fun _ _ h ↦ h.symm) hQs (fun z hzv ↦ ?_)
      (fun a b hab hav hbv ↦ ?_) hxy) p q
  · rcases h with ⟨c, d, hc, hd, _, hlk⟩ | ⟨rfl, t, ht, h2⟩ | ⟨rfl, t, ht, h2⟩
    · exact hlk.ne (someInj (hc.trans hd.symm))
    all_goals cases isN <;> [simp [z1] at h2; exact hSv t ht (someInj h2).symm]
  · dsimp only [P, Q, z0, z1]; rw [lkAdj_iff]; cases isN <;> [skip; simp]
    simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; by_cases hyv : y = v
    · subst y; refine iff_of_false (fun ⟨_, _, h, _⟩ ↦ h rfl) fun h ↦ ?_
      rcases h with ⟨_, _, hc, _⟩ | ⟨_, t, ht, h2⟩ | ⟨h1, _⟩ <;>
        [simp at hc; exact hSv t ht (someInj h2).symm; simp at h1]
    · rw [perm213 none (some v) (some y), mem_splitComplex_none_v_t hyv]
      exact ⟨fun ⟨_, _, _, hy⟩ ↦ Or.inr (Or.inl ⟨trivial, y, hy, rfl⟩), fun h ↦ by
        rcases h with ⟨_, _, hc, _⟩ | ⟨_, t, ht, hyt⟩ | ⟨h1, _⟩ <;> [simp at hc; skip; simp at h1]
        exact ⟨by simp, by simp, by simp [Ne.symm hyv], someInj hyt ▸ ht⟩⟩
  · dsimp only [P, Q, z0, z1]; rw [lkAdj_iff]; cases isN <;> [simp; skip]
    simp only [↓reduceIte, iff_true, mem_splitComplex_none_v_t hzv]
    exact ⟨fun ⟨_, _, _, hz⟩ ↦ Or.inr (Or.inl ⟨trivial, z, hz, rfl⟩), fun h ↦ by
      rcases h with ⟨_, _, hc, _, _, hlk⟩ | ⟨_, t, ht, hzt⟩ | ⟨hzv', _⟩ <;>
        [exact ((lkAdj_iff.mp hlk).2.1 (someInj hc).symm).elim;
         exact ⟨by simp [hzv.symm], by simp, by simp, someInj hzt ▸ ht⟩;
         exact (hzv (someInj hzv')).elim]⟩
  · dsimp only [P, Q, z0, z1]; rw [lkAdj_iff]
    have hfin : ∀ {R : Finset ι → Prop} {p1 p2 p3 : Prop}, p1 → p2 → p3 → (p1 ∧ p2 ∧ p3 ∧ R {a, b} ∧
      ({v, a, b} : Finset ι) ∈ K ↔ ∃ c d, c = a ∧ d = b ∧ R {c, d} ∧ lkAdj (K.vertexLink v) c d) :=
      fun h1 h2 h3 ↦ ⟨fun ⟨_, _, _, he, hm⟩ ↦ ⟨a, b, rfl, rfl, he, lkAdj_iff.mpr ⟨hab, Ne.symm hav,
      Ne.symm hbv, hm⟩⟩, fun ⟨_, _, hc, hd, he, hlk⟩ ↦ hc ▸ hd ▸ ⟨h1, h2, h3, he, (lkAdj_iff.mp
      hlk).2.2.2⟩⟩
    cases isN
    · simp only [↓reduceIte, Bool.false_eq_true, iff_false, mem_splitComplex_v_xy hab (Ne.symm hav)
        (Ne.symm hbv), Option.some.injEq, reduceCtorEq, false_and, or_false]
      exact hfin (R := (· ∉ E₁)) (Option.some_injective ι |>.ne hab)
        (Option.some_injective ι |>.ne hav.symm) (Option.some_injective ι |>.ne hbv.symm)
    · simp only [↓reduceIte, iff_true, mem_splitComplex_none_xy hab (Ne.symm hav) (Ne.symm hbv),
        Option.some.injEq, hav, hbv, false_and, or_false]
      exact hfin (R := (· ∈ E₁)) (Option.some_injective ι |>.ne hab)
        (Option.some_ne_none a).symm (Option.some_ne_none b).symm

private noncomputable def liftVx [DecidableEq ι] (x v : ι) (E₁ : Set (Finset ι)) (c d : ι) :
    Option ι :=
  if c = v then @ite _ (({x, d} : Finset ι) ∈ E₁) (Classical.propDecidable _) none (some v)
  else some c

private lemma liftVx_ne [DecidableEq ι] {x v : ι} {E₁ : Set (Finset ι)} {c d : ι} (hc : c ≠ v) :
    liftVx x v E₁ c d = some c := ite_eq_right hc

private lemma liftVx_mem [DecidableEq ι] {x v : ι} {E₁ : Set (Finset ι)} {d : ι}
    (he : ({x, d} : Finset ι) ∈ E₁) : liftVx x v E₁ v d = none := by classical simp [liftVx, he]

private lemma liftVx_notMem [DecidableEq ι] {x v : ι} {E₁ : Set (Finset ι)} {d : ι}
    (he : ({x, d} : Finset ι) ∉ E₁) : liftVx x v E₁ v d = some v := by classical simp [liftVx, he]

private lemma elim_liftVx [DecidableEq ι] (x v : ι) (E₁ : Set (Finset ι)) (c d : ι) :
    Option.elim' v id (liftVx x v E₁ c d) = c := by
  by_cases hc : c = v <;> [skip; (rw [liftVx_ne hc]; rfl)]
  subst c; by_cases he : ({x, d} : Finset ι) ∈ E₁ <;>
    [rw [liftVx_mem he]; rw [liftVx_notMem he]] <;> rfl

private lemma other_link_adj [DecidableEq ι] {v x : ι} {E₁ : Set (Finset ι)} {S : Set ι} (hvx : x ≠
    v) (p q : Option ι) : lkAdj ((splitComplex K v E₁ S).vertexLink (some x)) p q ↔ (∃ c d : ι,
    liftVx x v E₁ c d = p ∧ liftVx x v E₁ d c = q ∧ lkAdj (K.vertexLink x) c d) ∨ (x ∈ S ∧ ((p =
    none ∧ q = some v) ∨ (p = some v ∧ q = none))) := by
  let P := lkAdj ((splitComplex K v E₁ S).vertexLink (some x))
  let Q := fun a b : Option ι ↦ (∃ c d : ι, liftVx x v E₁ c d = a ∧ liftVx x v E₁ d c = b ∧ lkAdj
    (K.vertexLink x) c d) ∨ (x ∈ S ∧ ((a = none ∧ b = some v) ∨ (a = some v ∧ b = none)))
  have hQs : ∀ a b, Q a b → Q b a := fun _ _ h ↦ h.imp
    (fun ⟨c, d, hc, hd, hcd⟩ ↦ ⟨d, c, hd, hc, hcd.symm⟩)
    (And.imp_right fun h' ↦ h'.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)
  have hel : ∀ {c d a}, liftVx x v E₁ c d = a → c = Option.elim' v id a :=
    fun h ↦ (elim_liftVx x v E₁ _ _).symm.trans (congrArg _ h)
  have hnot_x : ∀ {a}, a ≠ none ∨ (some x : Option ι) ≠ some v →
      a ≠ some v ∨ (some x : Option ι) ≠ none → ¬ (P a (some x) ↔ Q a (some x)) → False := by
    intro a h1 h2 h; apply h; refine iff_of_false (fun hm ↦ (lkAdj_iff.mp hm).2.2.1 rfl) ?_
    rintro (⟨_, _, _, hd, hcd⟩ | ⟨_, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩)
    · exact (lkAdj_iff.mp hcd).2.2.1 (hel hd).symm
    · exact h1.elim (· h3) (· h4)
    · exact h2.elim (· h3) (· h4)
  have hnoS : ∀ {a b}, b ≠ none → b ≠ some v → ¬ (x ∈ S ∧ ((a = none ∧ b = some v) ∨ (a = some v ∧ b
    = none))) := fun h1 h2 ⟨_, h⟩ ↦ h.elim (fun h ↦ h2 h.2) fun h ↦ h1 h.2
  refine symm_rel_iff P Q (fun _ _ h ↦ h.symm) hQs (fun _ h ↦ h.ne rfl) (fun a h ↦ ?_) (fun y ↦ ?_)
    (fun a b hab ↦ symm_some_iff v P Q (fun _ _ h ↦ h.symm) hQs (fun y hyv ↦ ?_)
      (fun c d hcd hcv hdv ↦ ?_) hab) p q
  · rcases h with ⟨c, d, hc, hd, hcd⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      [exact hcd.ne ((hel hc).trans (hel hd).symm); exact absurd (h1.symm.trans h2) (by simp);
       exact absurd (h2.symm.trans h1) (by simp)]
  · by_cases hyv : y = v
    · subst y; dsimp only [P, Q]; rw [lkAdj_iff, perm312 none (some v) (some x),
        mem_splitComplex_none_v_t hvx]
      exact ⟨fun ⟨_, _, _, hx⟩ ↦ Or.inr ⟨hx, Or.inl ⟨rfl, rfl⟩⟩, fun h ↦ h.elim
        (fun ⟨_, _, hc, hd, hcd⟩ ↦ (hcd.ne ((hel hc).trans (hel hd).symm)).elim)
        fun ⟨hx, _⟩ ↦ ⟨by simp, by simp, by simp [hvx], hx⟩⟩
    · by_cases hyx : y = x
      · subst y
        exact Classical.byContradiction (hnot_x (Or.inr (by simp [hvx])) (Or.inr (by simp)))
      · dsimp only [P, Q]; rw [lkAdj_iff, perm213 none (some x) (some y),
          mem_splitComplex_none_xy (Ne.symm hyx) hvx.symm (Ne.symm hyv)]
        exact ⟨fun ⟨_, _, _, he, hm⟩ ↦ Or.inl ⟨v, y, liftVx_mem he, liftVx_ne hyv,
          lkAdj_iff.mpr ⟨Ne.symm hyv, hvx, Ne.symm hyx, perm213 v x y ▸ hm⟩⟩,
          fun h ↦ h.elim (fun ⟨c, d, hc, hd, hcd⟩ ↦ by
              have : c = v := hel hc; have : d = y := hel hd; subst c d
              exact ⟨by simp, by simp, by simp [Ne.symm hyx], Classical.byContradiction fun hn ↦ by
                rw [liftVx_notMem hn] at hc; simp at hc, perm213 x v y ▸ (lkAdj_iff.mp hcd).2.2.2⟩)
            fun h' ↦ (hnoS (by simp) (by simp [hyv]) h').elim⟩
  · by_cases hyx : y = x
    · subst y; exact Classical.byContradiction (hnot_x (Or.inl (by simp)) (Or.inr (by simp)))
    · dsimp only [P, Q]; rw [lkAdj_iff, perm213 (some v) (some x) (some y),
        mem_splitComplex_v_xy (Ne.symm hyx) hvx.symm (Ne.symm hyv)]
      exact ⟨fun ⟨_, _, _, he, hm⟩ ↦ Or.inl ⟨v, y, liftVx_notMem he, liftVx_ne hyv,
        lkAdj_iff.mpr ⟨hyv.symm, hvx, Ne.symm hyx, perm213 v x y ▸ hm⟩⟩,
        fun h ↦ h.elim (fun ⟨c, d, hc, hd, hcd⟩ ↦ by
          have : c = v := hel hc; have : d = y := hel hd; subst c d
          exact ⟨by simp [hyv.symm], by simp [hvx], by simp [Ne.symm hyx],
            fun he ↦ by rw [liftVx_mem he] at hc; simp at hc,
            perm213 x v y ▸ (lkAdj_iff.mp hcd).2.2.2⟩)
          fun h' ↦ (hnoS (by simp) (by simp [hyv]) h').elim⟩
  · by_cases hcx : c = x
    · subst c; exact iff_of_false (fun h ↦ (lkAdj_iff.mp h).2.1 rfl) fun h ↦ h.elim
        (fun ⟨_, _, ha, _, hab⟩ ↦ (lkAdj_iff.mp hab).2.1 (hel ha).symm)
        (hnoS (by simp) (by simp [hdv]))
    · by_cases hdx : d = x
      · subst d; exact Classical.byContradiction (hnot_x (Or.inl (by simp)) (Or.inr (by simp)))
      · dsimp only [P, Q]; rw [lkAdj_iff, mem_splitComplex_xyz (Ne.symm hcx) (Ne.symm hdx) hcd
          hvx.symm (Ne.symm hcv) (Ne.symm hdv)]
        exact ⟨fun ⟨_, _, _, hm⟩ ↦ Or.inl ⟨c, d, liftVx_ne hcv, liftVx_ne hdv,
          lkAdj_iff.mpr ⟨hcd, Ne.symm hcx, Ne.symm hdx, hm⟩⟩,
          fun h ↦ h.elim (fun ⟨a, b, ha, hb, hab⟩ ↦ by
            have : a = c := hel ha; have : b = d := hel hb; subst a b
            exact ⟨by simp [hcd], by simp [Ne.symm hcx], by simp [Ne.symm hdx],
              (lkAdj_iff.mp hab).2.2.2⟩)
            fun h' ↦ (hnoS (by simp) (by simp [hdv]) h').elim⟩

private lemma other_link_same [DecidableEq ι] {v x : ι} {E₁ : Set (Finset ι)} {S : Set ι} (hvx : x ≠
    v) (hxnot : x ∉ S) (hsame : ∀ y₁ y₂, lkAdj (K.vertexLink x) v y₁ → lkAdj (K.vertexLink x) v y₂ →
    (({x, y₁} : Finset ι) ∈ E₁ ↔ ({x, y₂} : Finset ι) ∈ E₁)) : ∃ φ : ι ↪ Option ι, ∀ a b : Option ι,
    ((splitComplex K v E₁ S).vertexLink (some x)).oneSkeleton.Adj a b ↔ ∃ c d, φ c = a ∧ φ d = b ∧
    lkAdj (K.vertexLink x) c d := by
  classical
  let z₀ := if ∃ y, lkAdj (K.vertexLink x) v y ∧ ({x, y} : Finset ι) ∈ E₁ then none else some v
  let f : ι → Option ι := fun c ↦ if c = v then z₀ else some c
  have hel : ∀ a, Option.elim' v id (f a) = a := fun a ↦ by
    dsimp only [f, z₀]; split_ifs with ha <;> simp [ha]
  have hfeq : ∀ {c d}, lkAdj (K.vertexLink x) c d → liftVx x v E₁ c d = f c := fun {c d} hcd ↦ by
    by_cases hcv : c = v <;> [skip; (rw [liftVx_ne hcv]; exact (ite_eq_right hcv).symm)]
    subst c; dsimp only [f, z₀]; rw [ite_eq_left rfl]
    by_cases hxd : ({x, d} : Finset ι) ∈ E₁ <;>
      [rw [liftVx_mem hxd, ite_eq_left ⟨d, hcd, hxd⟩];
       rw [liftVx_notMem hxd, ite_eq_right fun ⟨y, hvy, hy⟩ ↦ hxd ((hsame d y hcd hvy).mpr hy)]]
  refine ⟨⟨f, fun c d h ↦ by rw [← hel c, ← hel d, h]⟩, fun a b ↦ ?_⟩
  change lkAdj _ a b ↔ _; rw [other_link_adj hvx]
  exact ⟨fun h ↦ h.elim (fun ⟨c, d, hc, hd, hcd⟩ ↦ ⟨c, d, (hfeq hcd).symm.trans hc, (hfeq
    hcd.symm).symm.trans hd, hcd⟩) fun ⟨hxS, _⟩ ↦ (hxnot hxS).elim, fun ⟨c, d, hc, hd, hcd⟩ ↦ Or.inl
    ⟨c, d, (hfeq hcd).trans hc, (hfeq hcd.symm).trans hd, hcd⟩⟩

private lemma split_embL {L : PreAbstractSimplicialComplex ι}
    {L' : PreAbstractSimplicialComplex (Option ι)} {v y₁ y₂ : ι} (hv : v ∈ L.vertices)
    (hyne : y₁ ≠ y₂) (hnb : {w | L.oneSkeleton.Adj v w} = {y₁, y₂}) (hpure' : L'.IsPure 1)
    (hadj : ∀ p q, L'.oneSkeleton.Adj p q ↔
      ((embL L).oneSkeleton.Adj p q ∧ ¬ ((p = some v ∧ q = some y₁) ∨ (p = some y₁ ∧ q = some v))) ∨
      (p = none ∧ (q = some v ∨ q = some y₁)) ∨ (q = none ∧ (p = some v ∨ p = some y₁))) :
    (L.IsLinkCycle → L'.IsLinkCycle) ∧ (L.IsLinkPath → L'.IsLinkPath) := by
  have setup : ∀ hL : L.IsPure 1, some v ∈ (embL L).vertices ∧ none ∉ (embL L).vertices ∧
      {w | (embL L).oneSkeleton.Adj (some v) w} = {some y₁, some y₂} := fun hL ↦ by
    have hc := emb_core Function.Embedding.some hL (embL_pure hL) (embL_adj L)
    exact ⟨hc.1 ▸ ⟨v, hv, rfl⟩, fun h ↦ by rw [hc.1] at h; rcases h with ⟨_, _, h⟩; simp at h,
      by simpa [hnb, Set.image_pair] using hc.2.1 v⟩
  exact ⟨fun hc ↦ let hp := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hc).2.1
      let ⟨h1, h2, h3⟩ := setup hp
      isLinkCycle_splitVertex (isLinkCycle_of_emb Function.Embedding.some (embL_pure hp)
        (embL_adj L) hc) h1 h2 (by simp [hyne]) h3 hpure' hadj,
    fun hpath ↦ let hp := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hpath).2.1
      let ⟨h1, h2, h3⟩ := setup hp
      isLinkPath_splitVertex (isLinkPath_of_emb Function.Embedding.some (embL_pure hp)
        (embL_adj L) hpath) h1 h2 (by simp [hyne]) h3 hpure' hadj⟩

private lemma other_link_split [DecidableEq ι] {u v yA yB : ι} {E₁ : Set (Finset ι)} (huv : u ≠ v)
    (hnbAB : {w | lkAdj (K.vertexLink u) v w} = {yA, yB}) (heA : ({u, yA} : Finset ι) ∈ E₁)
    (heB : ({u, yB} : Finset ι) ∉ E₁) (p q : Option ι) :
    ((splitComplex K v E₁ {u}).vertexLink (some u)).oneSkeleton.Adj p q ↔
      ((embL (K.vertexLink u)).oneSkeleton.Adj p q ∧
        ¬ ((p = some v ∧ q = some yA) ∨ (p = some yA ∧ q = some v))) ∨
      (p = none ∧ (q = some v ∨ q = some yA)) ∨ (q = none ∧ (p = some v ∨ p = some yA)) := by
  have hvyA : lkAdj (K.vertexLink u) v yA := by
    have : yA ∈ ({yA, yB} : Set ι) := Set.mem_insert yA {yB}; rwa [← hnbAB] at this
  have hlift : ∀ {c d}, lkAdj (K.vertexLink u) c d →
      liftVx u v E₁ c d = if c = v ∧ d = yA then none else some c := fun {c d} hcd ↦ by
    by_cases hcv : c = v <;> [skip; rw [liftVx_ne hcv, ite_eq_right fun h ↦ hcv h.1]]
    subst c; by_cases hd : d = yA
    · subst d; rw [liftVx_mem heA, ite_eq_left ⟨rfl, rfl⟩]
    · rw [liftVx_notMem fun he ↦ hd (((hnbAB ▸ hcd : d ∈ ({yA, yB} : Set ι))).resolve_right
        fun h ↦ heB (eqSing h ▸ he)), ite_eq_right fun h ↦ hd h.2]
  change lkAdj _ p q ↔ _; rw [other_link_adj huv, embL_adj]
  simp only [Set.mem_singleton_iff, true_and]; refine ⟨?_, ?_⟩
  · rintro (⟨c, d, rfl, rfl, hcd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [hlift hcd, hlift hcd.symm]
      by_cases h1 : c = v ∧ d = yA; · rcases h1 with ⟨rfl, rfl⟩; simp [hcd.ne.symm]
      by_cases h2 : d = v ∧ c = yA; · rcases h2 with ⟨rfl, rfl⟩; simp [hcd.ne]
      simp only [h1, h2, ↓reduceIte]; refine Or.inl ⟨⟨c, d, rfl, rfl, hcd⟩, ?_⟩
      rintro (⟨hc, hd⟩ | ⟨hc, hd⟩) <;>
        [exact h1 ⟨someInj hc, someInj hd⟩; exact h2 ⟨someInj hd, someInj hc⟩]
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · rintro (⟨⟨c, d, rfl, rfl, hcd⟩, hnot⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact Or.inl ⟨c, d, (hlift hcd).trans (ite_eq_right fun ⟨hc, hd⟩ ↦ hnot (Or.inl ⟨congrArg
        some hc, congrArg some hd⟩)), (hlift hcd.symm).trans (ite_eq_right fun ⟨hd, hc⟩ ↦ hnot
        (Or.inr ⟨congrArg some hc, congrArg some hd⟩)), hcd⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨v, yA, liftVx_mem heA, liftVx_ne hvyA.ne.symm, hvyA⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl ⟨yA, v, liftVx_ne hvyA.ne.symm, liftVx_mem heA, hvyA.symm⟩

private lemma exists_end {L : PreAbstractSimplicialComplex ι} (hP : L.IsLinkPath) {u : ι}
    (huV : u ∈ L.vertices) (hu1 : ({y : ι | L.oneSkeleton.Adj u y}).ncard = 1) :
    ∃ b, b ≠ u ∧ lEnds L = {u, b} := by
  obtain ⟨p, q, hpq, heq⟩ := Set.ncard_eq_two.mp
    (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP).2.2.2.2.2
  rcases (heq ▸ ⟨huV, hu1⟩ : u ∈ ({p, q} : Set ι)) with rfl | hu'
  · exact ⟨q, hpq.symm, heq⟩
  · cases eqSing hu'; exact ⟨p, hpq, heq.trans (Set.pair_comm _ _)⟩

private lemma ends_pair {L : PreAbstractSimplicialComplex ι} (hP : L.IsLinkPath) {a b : ι}
    (hab : a ≠ b) (ha : a ∈ lEnds L) (hb : b ∈ lEnds L) : lEnds L = {a, b} := by
  obtain ⟨hfin, _, _, _, _, hend2⟩ := PreAbstractSimplicialComplex.isLinkPath_iff.mp hP
  rw [PreAbstractSimplicialComplex.isFinite_def] at hfin
  exact (Set.eq_of_subset_of_ncard_le (fun x (hx : x ∈ ({a, b} : Set ι)) ↦ hx.elim (· ▸ ha) fun h ↦
    eqSing h ▸ hb) (by rw [Set.ncard_pair hab, hend2]) (hfin.subset (Set.sep_subset _ _))).symm

private lemma embL_attach {P : PreAbstractSimplicialComplex ι} {Q : PreAbstractSimplicialComplex
    (Option ι)} {a b : ι} {z : Option ι} (hP : P.IsLinkPath) (hab : a ≠ b) (hendP : lEnds P = {a,
    b}) (hz : ∀ c ∈ P.vertices, some c ≠ z) (hpure : Q.IsPure 1) (hadj : ∀ x y, Q.oneSkeleton.Adj x
    y ↔ (embL P).oneSkeleton.Adj x y ∨ (x = some a ∧ y = z) ∨ (x = z ∧ y = some a)) : Q.IsLinkPath ∧
    lEnds Q = {z, some b} ∧ Q.vertices = insert z (Option.some '' P.vertices) := by
  have hPp := (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP).2.1
  have hVE : (embL P).vertices = Option.some '' P.vertices :=
    (emb_core Function.Embedding.some hPp (embL_pure hPp) (embL_adj P)).1
  have hendE : lEnds (embL P) = {some a, some b} := by rw [lEnds, embL_endpoints hP hendP]; simp
  have ha : some a ∈ lEnds (embL P) := hendE ▸ Set.mem_insert _ _
  have hb : some b ∈ lEnds (embL P) := hendE ▸ Set.mem_insert_of_mem _ rfl
  have hzE : z ∉ (embL P).vertices := by rw [hVE]; rintro ⟨c, hc, hcz⟩; exact hz c hc hcz
  have hQ := isLinkPath_attachEdge (isLinkPath_of_emb Function.Embedding.some (embL_pure hPp)
    (embL_adj P) hP) ha.1 ha.2 hzE hpure hadj
  have haz : some a ≠ z := fun h ↦ hzE (h ▸ ha.1); have hzb : z ≠ some b := fun h ↦ hzE (h ▸ hb.1)
  have hVQ : Q.vertices = insert z (Option.some '' P.vertices) := Set.ext fun x ↦ by
    rw [mem_vertices_iff_exists_adj hpure, Set.mem_insert_iff, ← hVE,
      mem_vertices_iff_exists_adj (embL_pure hPp)]
    exact ⟨fun ⟨y, h⟩ ↦ ((hadj x y).mp h).elim (fun h1 ↦ Or.inr ⟨y, h1⟩) fun h2 ↦ h2.elim (fun ⟨hx,
      _⟩ ↦ Or.inr (hx ▸ (mem_vertices_iff_exists_adj (embL_pure hPp) _).mp ha.1)) (Or.inl ∘
      And.left), fun h ↦ h.elim (fun hx ↦ ⟨some a, (hadj x (some a)).mpr (Or.inr (Or.inr ⟨hx,
      rfl⟩))⟩) fun ⟨y, hy⟩ ↦ ⟨y, (hadj x y).mpr (Or.inl hy)⟩⟩
  refine ⟨hQ, ends_pair hQ hzb ⟨hVQ ▸ Set.mem_insert _ _, ?_⟩ ?_, hVQ⟩
  · rw [show {y | Q.oneSkeleton.Adj z y} = {some a} from Set.ext fun y ↦
      ⟨fun h ↦ ((hadj z y).mp h).elim (fun h1 ↦ (hzE (memV_adj h1.symm)).elim)
        fun h2 ↦ h2.elim (fun ⟨h3, _⟩ ↦ (haz h3.symm).elim) And.right,
       fun (hy : y = some a) ↦ (hadj z y).mpr (Or.inr (Or.inr ⟨rfl, hy⟩))⟩, Set.ncard_singleton]
  · obtain ⟨w, hbw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hb.2]; decide)
    exact ⟨memV_adj ((hadj (some b) w).mpr (Or.inl hbw)).symm, by
      rw [show {y | Q.oneSkeleton.Adj (some b) y} = {y | (embL P).oneSkeleton.Adj (some b) y} from
        Set.ext fun y ↦ ⟨fun h ↦ ((hadj (some b) y).mp h).elim id fun h2 ↦ h2.elim
          (fun ⟨h3, _⟩ ↦ (hab (someInj h3).symm).elim) fun ⟨h3, _⟩ ↦ (hzb h3.symm).elim,
          fun h ↦ (hadj (some b) y).mpr (Or.inl h)⟩, hb.2]⟩

private def swapNoneSome (v : ι) [DecidableEq ι] : Option ι ≃ Option ι :=
  let f : Option ι → Option ι := fun a ↦ if a = none then some v else if a = some v then none else a
  have hinv : Function.LeftInverse f f := fun a ↦ by
    cases a with | none => simp [f] | some x => by_cases hx : x = v <;> simp [f, hx]
  ⟨f, f, hinv, hinv⟩

private def swapAllToEmptyEquiv [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)}
    (hE : E₁ = {e ∈ (K.vertexLink v).faces | e.card = 2}) :
    (K.truncatedCornerSplit u v E₁).toPreAbstractSimplicialComplex.SimplicialEquiv
      (K.truncatedCornerSplit u v ∅).toPreAbstractSimplicialComplex where
  toEquiv := swapNoneSome v
  map_mem_iff' {σ} := by
    have hsw_s : ∀ {x : ι}, x ≠ v → swapNoneSome v (some x) = some x := fun h ↦ by
      simp [swapNoneSome, h]
    have hsub : ∀ A B : Set (Option ι), (∀ a ∈ A, swapNoneSome v a ∈ B) →
        (∀ b ∈ B, swapNoneSome v b ∈ A) →
        (((σ.map (swapNoneSome v).toEmbedding : Finset (Option ι)) : Set (Option ι)) ⊆ B ↔
          (σ : Set (Option ι)) ⊆ A) := fun A B hAB hBA ↦
      ⟨fun h x hx ↦ (swapNoneSome v).left_inv x ▸
        hBA _ (h (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩))),
       fun h y hy ↦ let ⟨x, hx, hxy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        hxy ▸ hAB x (h hx)⟩
    have hu_st : ∀ a ∈ ({none, some v, some u} : Set (Option ι)),
        swapNoneSome v a ∈ ({none, some v, some u} : Set (Option ι)) := fun a ha ↦ by
      rcases ha with rfl | rfl | rfl <;> [simp [swapNoneSome]; simp [swapNoneSome];
        (by_cases huv : u = v <;> simp [swapNoneSome, huv])]
    have h_e : ∀ e ∈ K.vertexLink v, (((σ.map (swapNoneSome v).toEmbedding : Finset (Option ι)) :
        Set (Option ι)) ⊆ insert (some v) (Option.some '' (e : Set ι)) ↔
        (σ : Set (Option ι)) ⊆ insert none (Option.some '' (e : Set ι))) := fun e he ↦
      have hve : v ∉ e := (mem_vertexLink_iff.mp he).2.1
      have hgo : ∀ z₀ z₁, swapNoneSome v z₀ = z₁ → ∀ a ∈ insert z₀ (Option.some '' (e : Set ι)),
          swapNoneSome v a ∈ insert z₁ (Option.some '' (e : Set ι)) := fun z₀ z₁ hz _ ha ↦
        ha.elim (fun h ↦ h ▸ hz ▸ Set.mem_insert _ _) fun ⟨x, hx, hxa⟩ ↦
          Set.mem_insert_of_mem _ ⟨x, hx, by rw [← hxa, hsw_s fun h ↦ hve (h ▸ hx)]⟩
      hsub _ _ (hgo none (some v) (by simp [swapNoneSome]))
        (hgo (some v) none (by simp [swapNoneSome]))
    simp only [mem_toPreAbstractSimplicialComplex, mem_truncatedCornerSplit_iff, hE,
      Set.mem_empty_iff_false, not_false_eq_true, false_and, exists_false, false_or, true_and,
      Finset.map_nonempty, Finset.card_map, hsub _ _ hu_st hu_st]
    refine and_congr_right fun _ ↦ or_congr_right (or_congr_right (or_congr
      (exists_congr fun τ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun hvτ ↦
          have hst : ∀ a ∈ Option.some '' (τ : Set ι),
              swapNoneSome v a ∈ Option.some '' (τ : Set ι) :=
            fun _ ⟨x, hx, hxa⟩ ↦ ⟨x, hx, by rw [← hxa, hsw_s fun h ↦ hvτ (h ▸ hx)]⟩
          hsub _ _ hst hst)
      ⟨fun ⟨e, helk, hc, hs⟩ ↦ Or.inl ⟨e, ⟨helk, hc⟩, helk, hc, (h_e e helk).mp hs⟩,
       fun h ↦ h.elim (fun ⟨e, _, helk, hc, hs⟩ ↦ ⟨e, helk, hc, (h_e e helk).mpr hs⟩)
         fun ⟨_, hnot, helk, hc, _⟩ ↦ (hnot ⟨helk, hc⟩).elim⟩))

/-- The newly created edge `{none, some v}` in `truncatedCornerSplit` is a boundary edge
whenever `v ≠ u`. -/
theorem isBoundaryEdge_truncatedCornerSplit {u v : ι} {E₁ : Set (Finset ι)} (hvu : v ≠ u) :
    (K.truncatedCornerSplit u v E₁).IsBoundaryEdge none (some v) := by
  classical
  rw [truncatedCornerSplit_eq_splitComplex, isBoundaryEdge_iff]
  have hmem : ({none, some v, some u} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} :=
    (mem_splitComplex_none_v_t hvu.symm).mpr rfl
  refine ⟨oneSkeleton_adj.mpr ⟨by simp, ((splitComplex K v E₁ {u}).isRelLowerSet_faces hmem).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩,
    some u, ⟨by simp, by simp [hvu.symm], {none, some v, some u}, hmem,
      card_triple (by simp) (by simp) (by simp [hvu]), by simp, by simp, by simp⟩, ?_⟩
  rintro (_ | t) ⟨hwn, hwv, σ, hσ, hcard, hnσ, hvσ, hwσ⟩; · exact (hwn rfl).elim
  have htv : t ≠ v := fun h ↦ hwv (by simp [h])
  have heq : ({none, some v, some t} : Finset (Option ι)) = σ := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hnσ, hvσ, hwσ])
    (by rw [hcard, card_triple (by simp) (by simp) (by simp [htv.symm])])
  rw [eqSing ((mem_splitComplex_none_v_t htv).mp (heq ▸ hσ))]

private lemma nv_links_empty {u v : ι} (hP : (K.vertexLink v).IsLinkPath)
    (huV : u ∈ (K.vertexLink v).vertices)
    (hu1 : ({y : ι | lkAdj (K.vertexLink v) u y}).ncard = 1) :
    ∃ b₂ : ι, b₂ ≠ u ∧ lEnds (K.vertexLink v) = {u, b₂} ∧
      ((splitComplex K v ∅ {u}).vertexLink none).IsLinkPath ∧
      lEnds ((splitComplex K v ∅ {u}).vertexLink none) = {some v, some u} ∧
      ((splitComplex K v ∅ {u}).vertexLink (some v)).IsLinkPath ∧
      lEnds ((splitComplex K v ∅ {u}).vertexLink (some v)) = {none, some b₂} := by
  classical
  have huv : u ≠ v := (oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp huV)).1.symm
  have hSv : ∀ t ∈ ({u} : Set ι), t ≠ v := fun t ht ↦ eqSing ht ▸ huv
  let K' := splitComplex K v ∅ {u}
  have hpure_lk := splitComplex_vertexLink_isPure_one (K := K) (E₁ := ∅) hSv
  obtain ⟨b₂, hb₂u, hendL⟩ := exists_end hP huV hu1
  have hnone_adj : ∀ x y : Option ι, (K'.vertexLink none).oneSkeleton.Adj x y ↔
      (x = some v ∧ y = some u) ∨ (x = some u ∧ y = some v) := fun x y ↦ by
    have h0 := nv_link_adj (K := K) (E₁ := ∅) true hSv x y
    simp only [↓reduceIte, iff_true, Set.mem_empty_iff_false, false_and, Set.mem_singleton_iff,
      exists_eq_left] at h0
    exact h0.trans ⟨fun h ↦ h.elim (fun ⟨_, _, _, _, hf⟩ ↦ hf.elim) fun h' ↦ h'.imp id And.symm,
      fun h ↦ Or.inr (h.imp id And.symm)⟩
  have hnone_P := isLinkPath_singleEdge (L := K'.vertexLink none) (by simp [huv.symm])
    (hpure_lk none) hnone_adj
  have hdeg1 : ∀ p q : Option ι, (∀ y, (K'.vertexLink none).oneSkeleton.Adj p y ↔ y = q) →
      p ∈ lEnds (K'.vertexLink none) := fun p q hiff ↦
    ⟨memV_adj ((hiff q).mpr rfl).symm, by
      rw [show {y | (K'.vertexLink none).oneSkeleton.Adj p y} = {q} from Set.ext hiff,
        Set.ncard_singleton]⟩
  have hv_pair := embL_attach hP hb₂u.symm hendL (fun _ _ ↦ Option.some_ne_none _)
    (hpure_lk (some v)) fun x y ↦ by
      have h0 := nv_link_adj (K := K) (E₁ := ∅) false hSv x y
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_empty_iff_false, iff_self, true_and,
        Set.mem_singleton_iff, exists_eq_left] at h0
      change lkAdj _ x y ↔ _; rw [h0, embL_adj]
      exact or_congr_right ⟨fun h ↦ h.elim Or.inr fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) Or.inl⟩
  exact ⟨b₂, hb₂u, hendL, hnone_P, ends_pair hnone_P (by simp [huv.symm])
    (hdeg1 (some v) (some u) fun y ↦ by rw [hnone_adj]; simp [huv.symm])
    (hdeg1 (some u) (some v) fun y ↦ by rw [hnone_adj]; simp [huv]), hv_pair.1, hv_pair.2.1⟩

private lemma split_cases [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)}
    (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) (P : Set (Finset ι) → Prop)
    (hinv : ∀ E : Set (Finset ι),
      (K.truncatedCornerSplit u v E).toPreAbstractSimplicialComplex.SimplicialEquiv
        (K.truncatedCornerSplit u v ∅).toPreAbstractSimplicialComplex → P ∅ → P E)
    (hempty : (K.vertexLink v).IsLinkPath → u ∈ (K.vertexLink v).vertices →
      ({y : ι | lkAdj (K.vertexLink v) u y}).ncard = 1 → P ∅)
    (hint : (K.vertexLink v).IsLinkPath →
      ∀ (L₁ L₂ : PreAbstractSimplicialComplex ι) (b₁ b₂ : ι),
        ({y : ι | lkAdj L₁ u y}).ncard = 1 → ({y : ι | lkAdj L₂ u y}).ncard = 1 →
        L₁.vertices ∩ L₂.vertices = {u} → b₁ ≠ b₂ → lEnds (K.vertexLink v) = {b₁, b₂} →
        (∀ x y, lkAdj (K.vertexLink v) x y ↔ lkAdj L₁ x y ∨ lkAdj L₂ x y) →
        (∀ x y, ({x, y} : Finset ι) ∈ E₁ ∧ lkAdj (K.vertexLink v) x y ↔ lkAdj L₁ x y) →
        (∀ x y, ({x, y} : Finset ι) ∉ E₁ ∧ lkAdj (K.vertexLink v) x y ↔ lkAdj L₂ x y) →
        ((splitComplex K v E₁ {u}).vertexLink none).IsLinkPath →
        lEnds ((splitComplex K v E₁ {u}).vertexLink none) = {some v, some b₁} →
        ((splitComplex K v E₁ {u}).vertexLink none).vertices =
          insert (some v) (Option.some '' L₁.vertices) →
        ((splitComplex K v E₁ {u}).vertexLink (some v)).IsLinkPath →
        lEnds ((splitComplex K v E₁ {u}).vertexLink (some v)) = {none, some b₂} →
        ((splitComplex K v E₁ {u}).vertexLink (some v)).vertices =
          insert none (Option.some '' L₂.vertices) → P E₁) : P E₁ := by
  obtain ⟨hP, huV, ⟨hu1, rfl | hEall⟩ | ⟨L₁, L₂, hP₁, hP₂, hu₁, hd₁, hu₂, hd₂, hinter, hE₁, hun,
    hdisj⟩⟩ := isTruncatedLinkSplit_iff.mp hsplit
  · exact hempty hP huV hu1
  · exact hinv E₁ (swapAllToEmptyEquiv hEall) (hempty hP huV hu1)
  · have huv : u ≠ v := (oneSkeleton_adj.mp (mem_vertices_vertexLink_iff.mp huV)).1.symm
    let L := K.vertexLink v
    have hadj : ∀ x y, lkAdj L x y ↔ lkAdj L₁ x y ∨ lkAdj L₂ x y := fun x y ↦ by
      simp only [lkAdj, PreAbstractSimplicialComplex.oneSkeleton_adj]
      exact ⟨fun ⟨hne, hm⟩ ↦ (hun ▸ ⟨hm, Finset.card_pair hne⟩ : ({x, y} : Finset ι) ∈ {e ∈ L₁.faces
        | e.card = 2} ∪ {e ∈ L₂.faces | e.card = 2}).imp (fun h ↦ ⟨hne, h.1⟩) fun h ↦ ⟨hne, h.1⟩,
        fun h ↦ h.elim (fun ⟨hne, hm⟩ ↦ ⟨hne, (hun.symm ▸ Or.inl ⟨hm, Finset.card_pair hne⟩ : ({x,
        y} : Finset ι) ∈ {e ∈ L.faces | e.card = 2}).1⟩) fun ⟨hne, hm⟩ ↦ ⟨hne, (hun.symm ▸ Or.inr
        ⟨hm, Finset.card_pair hne⟩ : ({x, y} : Finset ι) ∈ {e ∈ L.faces | e.card = 2}).1⟩⟩
    have h1 : ∀ x y, ({x, y} : Finset ι) ∈ E₁ ∧ lkAdj L x y ↔ lkAdj L₁ x y := fun x y ↦
      ⟨fun ⟨he, ha⟩ ↦ PreAbstractSimplicialComplex.oneSkeleton_adj.mpr
          ⟨ha.ne, (by rwa [hE₁] at he : _ ∈ {e ∈ L₁.faces | _}).1⟩,
        fun ha ↦ let ⟨hne, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp ha
          ⟨by rw [hE₁]; exact ⟨hm, Finset.card_pair hne⟩, (hadj x y).mpr (Or.inl ha)⟩⟩
    have h2 : ∀ x y, ({x, y} : Finset ι) ∉ E₁ ∧ lkAdj L x y ↔ lkAdj L₂ x y := fun x y ↦
      ⟨fun ⟨he, ha⟩ ↦ ((hadj x y).mp ha).resolve_left fun ha1 ↦ he ((h1 x y).mpr ha1).1,
        fun ha ↦ let ⟨hne, hm⟩ := PreAbstractSimplicialComplex.oneSkeleton_adj.mp ha
          ⟨fun he1 ↦ (Set.disjoint_left.mp hdisj (by rwa [← hE₁])) ⟨hm, Finset.card_pair hne⟩,
            (hadj x y).mpr (Or.inr ha)⟩⟩
    have hV : ∀ x, x ∈ L.vertices ↔ x ∈ L₁.vertices ∨ x ∈ L₂.vertices := fun x ↦ by
      rw [mem_vertices_iff_exists_adj (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP).2.1,
        mem_vertices_iff_exists_adj (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₁).2.1,
        mem_vertices_iff_exists_adj (PreAbstractSimplicialComplex.isLinkPath_iff.mp hP₂).2.1]
      exact ⟨fun ⟨y, h⟩ ↦ ((hadj x y).mp h).imp (⟨y, ·⟩) (⟨y, ·⟩), fun h ↦ h.elim (fun ⟨y, h⟩ ↦ ⟨y,
        (hadj x y).mpr (Or.inl h)⟩) fun ⟨y, h⟩ ↦ ⟨y, (hadj x y).mpr (Or.inr h)⟩⟩
    obtain ⟨b₁, hb₁u, hend₁⟩ := exists_end hP₁ hu₁ hd₁
    obtain ⟨b₂, hb₂u, hend₂⟩ := exists_end hP₂ hu₂ hd₂
    have hb₁_m : b₁ ∈ lEnds L₁ := hend₁ ▸ Set.mem_insert_of_mem _ rfl
    have hb₂_m : b₂ ∈ lEnds L₂ := hend₂ ▸ Set.mem_insert_of_mem _ rfl
    have hb₁_n₂ : b₁ ∉ L₂.vertices := fun h ↦ hb₁u (eqSing (hinter ▸ ⟨hb₁_m.1, h⟩))
    have hb₂_n₁ : b₂ ∉ L₁.vertices := fun h ↦ hb₂u (eqSing (hinter ▸ ⟨h, hb₂_m.1⟩))
    have hb₁₂ : b₁ ≠ b₂ := fun h ↦ hb₁_n₂ (h ▸ hb₂_m.1)
    have hendL : lEnds L = {b₁, b₂} := ends_pair hP hb₁₂
      ⟨(hV b₁).mpr (Or.inl hb₁_m.1), by
        rw [show {y | L.oneSkeleton.Adj b₁ y} = {y | L₁.oneSkeleton.Adj b₁ y} from Set.ext fun y ↦
          ⟨fun h ↦ ((hadj b₁ y).mp h).resolve_right fun h' ↦ hb₁_n₂ (memV_adj h'.symm),
            fun h ↦ (hadj b₁ y).mpr (Or.inl h)⟩]; exact hb₁_m.2⟩
      ⟨(hV b₂).mpr (Or.inr hb₂_m.1), by
        rw [show {y | L.oneSkeleton.Adj b₂ y} = {y | L₂.oneSkeleton.Adj b₂ y} from Set.ext fun y ↦
          ⟨fun h ↦ ((hadj b₂ y).mp h).resolve_left fun h' ↦ hb₂_n₁ (memV_adj h'.symm),
            fun h ↦ (hadj b₂ y).mpr (Or.inr h)⟩]; exact hb₂_m.2⟩
    have hSv : ∀ t ∈ ({u} : Set ι), t ≠ v := fun t ht ↦ eqSing ht ▸ huv
    have hpure_lk := splitComplex_vertexLink_isPure_one (K := K) (E₁ := E₁) hSv
    have hgo : ∀ (isN : Bool) {M : PreAbstractSimplicialComplex ι} {b : ι}, M.IsLinkPath → b ≠ u →
        lEnds M = {u, b} → (∀ c ∈ M.vertices, some c ≠ if isN then some v else none) →
        (∀ x y, ((({x, y} : Finset ι) ∈ E₁) ↔ isN = true) ∧ lkAdj L x y ↔ lkAdj M x y) →
        let z0 := if isN then none else some v; let z1 := if isN then some v else none
        ((splitComplex K v E₁ {u}).vertexLink z0).IsLinkPath ∧
          lEnds ((splitComplex K v E₁ {u}).vertexLink z0) = {z1, some b} ∧
          ((splitComplex K v E₁ {u}).vertexLink z0).vertices =
            insert z1 (Option.some '' M.vertices) := fun isN {_ _} hPL hbu hendL' hne hiff ↦
      embL_attach hPL hbu.symm hendL' hne (hpure_lk _) fun x y ↦ by
        have h0 := nv_link_adj (K := K) (E₁ := E₁) isN hSv x y
        simp only [Set.mem_singleton_iff, exists_eq_left] at h0
        change lkAdj _ x y ↔ _; rw [h0, embL_adj]
        exact or_congr (exists_congr fun a ↦ exists_congr fun b ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ hiff a b) (by tauto)
    have hn := hgo true hP₁ hb₁u hend₁ (fun c hc hcv ↦ K.oneSkeleton.loopless.irrefl _
      (mem_vertices_vertexLink_iff.mp ((hV _).mpr (Or.inl (someInj hcv ▸ hc))))) (by simpa using h1)
    have hv := hgo false hP₂ hb₂u hend₂ (fun _ _ ↦ Option.some_ne_none _) (by simpa using h2)
    exact hint hP L₁ L₂ b₁ b₂ hd₁ hd₂ hinter hb₁₂ hendL hadj h1 h2
      hn.1 hn.2.1 hn.2.2 hv.1 hv.2.1 hv.2.2

/-- Truncated corner splitting preserves `IsSurfaceTriangulation`. -/
theorem IsSurfaceTriangulation.isSurfaceTriangulation_truncatedCornerSplit (hK :
    K.IsSurfaceTriangulation) {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit
    (K.vertexLink v) u E₁) : (K.truncatedCornerSplit u v E₁).IsSurfaceTriangulation := by
  classical
  have _ : Finite ι := hK.finite; have hvu : K.oneSkeleton.Adj v u :=
    mem_vertices_vertexLink_iff.mp (isTruncatedLinkSplit_iff.mp hsplit).2.1
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  have hSv : ∀ t ∈ ({u} : Set ι), t ≠ v := fun t ht ↦ eqSing ht ▸ huv
  have hbuild : ∀ {E : Set (Finset ι)},
      ((splitComplex K v E {u}).vertexLink none).IsLinkPath →
      ((splitComplex K v E {u}).vertexLink (some v)).IsLinkPath →
      (((splitComplex K v E {u}).vertexLink (some u)).IsLinkCycle ∨
        ((splitComplex K v E {u}).vertexLink (some u)).IsLinkPath) →
      (∀ x, x ≠ v → x ≠ u → ∀ a b, lkAdj (K.vertexLink x) v a → lkAdj (K.vertexLink x) v b →
        (({x, a} : Finset ι) ∈ E ↔ ({x, b} : Finset ι) ∈ E)) →
      (K.truncatedCornerSplit u v E).IsSurfaceTriangulation := fun {E} hnP hvP huL hsame ↦ by
    rw [truncatedCornerSplit_eq_splitComplex]; refine isSurfaceTriangulation_iff.mpr
      ⟨inferInstance, splitComplex_connected hK ⟨u, rfl⟩, fun a ↦ ?_⟩
    rcases a with _ | x; · exact Or.inr hnP
    by_cases hx : x = v; · subst x; exact Or.inr hvP
    by_cases hxu : x = u; · subst x; exact huL
    have hp := splitComplex_vertexLink_isPure_one (K := K) (E₁ := E) hSv (some x)
    obtain ⟨φ, hφ⟩ := other_link_same hx (Set.notMem_singleton_iff.mpr hxu) (hsame x hx hxu)
    exact (hK.vertexLink_isLinkCycle_or_isLinkPath x).imp (isLinkCycle_of_emb φ hp hφ)
      (isLinkPath_of_emb φ hp hφ)
  refine split_cases hsplit (fun E ↦ (K.truncatedCornerSplit u v E).IsSurfaceTriangulation) (fun _
    eqv h ↦ (isSurfaceTriangulation_iff_of_simplicialEquiv eqv).mp h) (fun hP huV hu1 ↦ ?_) fun _ L₁
    L₂ _ _ hd₁ hd₂ hinter _ _ hadj h1 h2 hnone_P _ _ hv_P _ _ ↦ ?_
  · obtain ⟨_, _, _, hnone_P, _, hv_P, _⟩ := nv_links_empty hP huV hu1
    have huv_be : K.IsBoundaryEdge u v :=
      isBoundaryEdge_comm.mp ((hK.isBoundaryEdge_iff_link_deg_one hvu).mpr hu1)
    have hPu : (K.vertexLink u).IsLinkPath :=
      (hK.vertexLink_isLinkCycle_or_isLinkPath u).resolve_left fun hc ↦
        hK.not_isBoundaryEdge_of_isInteriorVertex (isInteriorVertex_iff.mpr hc) huv_be
    obtain ⟨bu, hbu, hendu⟩ := exists_end hPu (mem_vertices_vertexLink_iff.mpr hvu.symm)
      ((hK.isBoundaryEdge_iff_link_deg_one hvu.symm).mp huv_be)
    refine hbuild hnone_P hv_P (Or.inr (embL_attach hPu hbu.symm hendu
      (fun _ _ ↦ Option.some_ne_none _) (splitComplex_vertexLink_isPure_one hSv (some u))
      fun p q ↦ ?_).1) (by simp)
    change lkAdj _ p q ↔ _; rw [other_link_adj huv, embL_adj]
    have hlift0 : ∀ c d, liftVx u v (∅ : Set (Finset ι)) c d = some c := fun c d ↦
      if hcv : c = v then hcv ▸ liftVx_notMem (Set.notMem_empty _) else liftVx_ne hcv
    simp only [hlift0, Set.mem_singleton_iff, true_and, lkAdj]; exact or_congr_right or_comm
  · have hy_vk : ∀ x y, lkAdj (K.vertexLink x) v y ↔ lkAdj (K.vertexLink v) x y := fun x y ↦ by
      simp only [lkAdj_iff]
      exact ⟨fun ⟨h1', h2', h3', hm⟩ ↦ ⟨h3', h2'.symm, h1', perm213 x v y ▸ hm⟩,
        fun ⟨h1', h2', h3', hm⟩ ↦ ⟨h3', h2'.symm, h1', perm213 v x y ▸ hm⟩⟩
    obtain ⟨y₁, hy₁_eq⟩ := Set.ncard_eq_one.mp hd₁; obtain ⟨y₂, hy₂_eq⟩ := Set.ncard_eq_one.mp hd₂
    have huy₁ : lkAdj L₁ u y₁ := by have : y₁ ∈ ({y₁} : Set ι) := rfl; rwa [← hy₁_eq] at this
    have huy₂ : lkAdj L₂ u y₂ := by have : y₂ ∈ ({y₂} : Set ι) := rfl; rwa [← hy₂_eq] at this
    have hyne : y₁ ≠ y₂ := fun h ↦ huy₁.ne
      (eqSing (hinter ▸ ⟨memV_adj huy₁, h ▸ memV_adj huy₂⟩)).symm
    have hnb_u : {w | (K.vertexLink u).oneSkeleton.Adj v w} = {y₁, y₂} := Set.ext fun w ↦ by
      simp only [Set.mem_ofPred_eq, show (K.vertexLink u).oneSkeleton.Adj v w ↔
        lkAdj L₁ u w ∨ lkAdj L₂ u w from (hy_vk u w).trans (hadj u w)]
      change w ∈ {y | lkAdj L₁ u y} ∨ w ∈ {y | lkAdj L₂ u y} ↔ w ∈ ({y₁, y₂} : Set ι)
      rw [hy₁_eq, hy₂_eq]; simp
    have hsp := split_embL (mem_vertices_vertexLink_iff.mpr hvu.symm) hyne hnb_u
      (splitComplex_vertexLink_isPure_one hSv (some u))
      (other_link_split huv hnb_u ((h1 u y₁).mpr huy₁).1 ((h2 u y₂).mpr huy₂).1)
    refine hbuild hnone_P hv_P ((hK.vertexLink_isLinkCycle_or_isLinkPath u).imp hsp.1 hsp.2)
      fun x _ hxu a b ha hb ↦ ?_
    have haL := (hy_vk x a).mp ha; have hbL := (hy_vk x b).mp hb; by_cases hx₁ : x ∈ L₁.vertices
    · have hx₂ : x ∉ L₂.vertices := fun h ↦ hxu (eqSing (hinter ▸ ⟨hx₁, h⟩))
      have hm₁ : ∀ c, lkAdj (K.vertexLink v) x c → ({x, c} : Finset ι) ∈ E₁ := fun c hcL ↦
        Classical.byContradiction fun hn ↦ hx₂ (memV_adj ((h2 x c).mp ⟨hn, hcL⟩).symm)
      exact iff_of_true (hm₁ a haL) (hm₁ b hbL)
    · exact iff_of_false (fun he ↦ hx₁ (memV_adj ((h1 x a).mp ⟨he, haL⟩).symm))
        (fun he ↦ hx₁ (memV_adj ((h1 x b).mp ⟨he, hbL⟩).symm))

private lemma bd_pure_one (M : AbstractSimplicialComplex ι) :
    (M.pseudomanifoldBoundary 2).IsPure 1 := by
  rw [← pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_
  obtain ⟨_, ρ, hρ, hsub⟩ := PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mp hσ
  have hr := PreAbstractSimplicialComplex.isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ).1
  exact ⟨ρ, PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff.mpr
    ⟨(M.isRelLowerSet_faces hr.1).1, ρ, hρ, Finset.Subset.refl ρ⟩, hsub, hr.2⟩

private lemma be_iff_deg_one {M : AbstractSimplicialComplex ι} (hM : M.IsSurfaceTriangulation)
    (a b : ι) :
    M.IsBoundaryEdge a b ↔ a ≠ b ∧ ({w : ι | lkAdj (M.vertexLink a) b w}).ncard = 1 := by
  classical
  refine ⟨fun h ↦ ⟨(isBoundaryEdge_iff.mp h).1.ne,
    (hM.isBoundaryEdge_iff_link_deg_one (isBoundaryEdge_iff.mp h).1).mp h⟩, fun ⟨hab, h1⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h1]; decide)
  exact (hM.isBoundaryEdge_iff_link_deg_one (oneSkeleton_adj.mpr ⟨hab,
    (M.isRelLowerSet_faces (lkAdj_iff.mp hw).2.2.2).2
      (by simp [Finset.insert_subset_iff]) (Finset.insert_nonempty _ _)⟩)).mpr h1

private lemma be_iff_ends {M : AbstractSimplicialComplex ι} (hM : M.IsSurfaceTriangulation) {a p q :
    ι} (hend : lEnds (M.vertexLink a) = {p, q}) (z : ι) : M.IsBoundaryEdge a z ↔ z = p ∨ z = q := by
  rw [be_iff_deg_one hM]; refine ⟨fun ⟨_, h1⟩ ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [h1]; decide)
    simpa using (hend ▸ ⟨memV_adj hw.symm, h1⟩ : z ∈ ({p, q} : Set ι))
  · have hz_in : z ∈ lEnds (M.vertexLink a) := by rw [hend]; simpa using hz
    exact ⟨(mem_vertices_vertexLink_iff.mp hz_in.1).ne, hz_in.2⟩

private lemma splitComplex_be_some (hK : K.IsSurfaceTriangulation) {v : ι} {E₁ : Set (Finset ι)} {S
    : Set ι} (hK' : (splitComplex K v E₁ S).IsSurfaceTriangulation) {x y : ι} (hxv : x ≠ v) (hyv : y
    ≠ v) : (splitComplex K v E₁ S).IsBoundaryEdge (some x) (some y) ↔ K.IsBoundaryEdge x y := by
  classical
  rw [be_iff_deg_one hK', be_iff_deg_one hK, (Option.some_injective ι).ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have hψ : Function.Injective (fun d ↦ liftVx x v E₁ d y) := fun a b hab ↦ (elim_liftVx x v E₁ a
    y).symm.trans ((congrArg (Option.elim' v id) hab).trans (elim_liftVx x v E₁ b y))
  rw [show {w : Option ι | lkAdj ((splitComplex K v E₁ S).vertexLink (some x)) (some y) w} =
      (fun d ↦ liftVx x v E₁ d y) '' {d : ι | lkAdj (K.vertexLink x) y d} from Set.ext fun w ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_image, other_link_adj hxv, reduceCtorEq,
      Option.some.injEq, hyv, false_and, or_self, and_false, or_false]
    exact ⟨fun ⟨c, d, hc, hd, hcd⟩ ↦
        ((elim_liftVx x v E₁ c d).symm.trans (by simp [hc]) : c = y) ▸ ⟨d, hcd, hd⟩,
      fun ⟨d, hyd, hdw⟩ ↦ ⟨y, d, liftVx_ne hyv, hdw, hyd⟩⟩, Set.ncard_image_of_injective _ hψ]

private lemma splitComplex_bd_cycle (hK : K.IsOncePuncturedSurfaceTriangulation) {u v y₁ y₂ : ι} {E₁
    : Set (Finset ι)} (hP : (K.vertexLink v).IsLinkPath) (hK' : (splitComplex K v E₁
    {u}).IsSurfaceTriangulation) (hyne : y₁ ≠ y₂) (hendL : lEnds (K.vertexLink v) = {y₁, y₂})
    (hn_end : lEnds ((splitComplex K v E₁ {u}).vertexLink none) = {some v, some y₁}) (hv_end : lEnds
    ((splitComplex K v E₁ {u}).vertexLink (some v)) = {none, some y₂}) : ((splitComplex K v E₁
    {u}).pseudomanifoldBoundary 2).IsLinkCycle := by
  have hsurf := hK.isSurfaceTriangulation; have hv_be := be_iff_ends hsurf hendL
  have hvy₁ : v ≠ y₁ := (isBoundaryEdge_iff.mp ((hv_be y₁).mpr (Or.inl rfl))).1.ne
  have hbe_n := be_iff_ends hK' hn_end; have hbe_v := be_iff_ends hK' hv_end
  refine (split_embL (hsurf.mem_vertices_boundary_iff.mpr (isBoundaryVertex_iff.mpr hP)) hyne
    (Set.ext fun z ↦ by simp only [Set.mem_ofPred_eq, hsurf.boundary_oneSkeleton_adj_iff, hv_be,
      Set.mem_insert_iff, Set.mem_singleton_iff]) (bd_pure_one _) fun p q ↦ ?_).1
      hK.pseudomanifoldBoundary_isLinkCycle
  rw [hK'.boundary_oneSkeleton_adj_iff, embL_adj]
  rcases p with _ | x <;> rcases q with _ | z <;>
    [simp; (rw [hbe_n]; simp); (rw [isBoundaryEdge_comm, hbe_n]; simp); skip]
  simp only [Option.some.injEq, reduceCtorEq, false_and, or_false]
  rw [show (∃ a b, a = x ∧ b = z ∧ (K.pseudomanifoldBoundary 2).oneSkeleton.Adj a b) ↔
      K.IsBoundaryEdge x z from
    ⟨fun ⟨_, _, hx, hz, h⟩ ↦ hx ▸ hz ▸ hsurf.boundary_oneSkeleton_adj_iff.mp h,
      fun h ↦ ⟨x, z, rfl, rfl, hsurf.boundary_oneSkeleton_adj_iff.mpr h⟩⟩]
  have hres : ∀ z : ι, z = y₂ ↔ (z = y₁ ∨ z = y₂) ∧ ¬ z = y₁ := fun _ ↦
    ⟨fun h ↦ ⟨Or.inr h, fun h1 ↦ hyne (h1.symm.trans h)⟩, fun ⟨h, hn⟩ ↦ h.resolve_left hn⟩
  by_cases hxv : x = v
  · subst x; rw [hbe_v, hv_be]
    simp only [reduceCtorEq, Option.some.injEq, false_or, true_and, hvy₁, false_and, or_false]
    exact hres z
  · by_cases hzv : z = v <;> [skip; (rw [splitComplex_be_some hsurf hK' hxv hzv]; simp [hxv, hzv])]
    subst z; rw [isBoundaryEdge_comm, hbe_v, isBoundaryEdge_comm (u := x), hv_be]
    simp only [reduceCtorEq, Option.some.injEq, false_or, hxv, false_and, and_true]; exact hres x

/-- Truncated corner splitting preserves `IsOncePuncturedSurfaceTriangulation`. -/
theorem IsOncePuncturedSurfaceTriangulation.truncatedCornerSplit
    (hK : K.IsOncePuncturedSurfaceTriangulation) {u v : ι} {E₁ : Set (Finset ι)}
    (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) :
    (K.truncatedCornerSplit u v E₁).IsOncePuncturedSurfaceTriangulation := by
  classical
  refine split_cases hsplit
    (fun E ↦ (K.truncatedCornerSplit u v E).IsOncePuncturedSurfaceTriangulation)
    (fun _ eqv h ↦ (isOncePuncturedSurfaceTriangulation_iff_of_simplicialEquiv eqv).mp h)
    (fun hP huV hu1 ↦ ?_) fun hP _ _ _ _ _ _ _ hb₁₂ hendL _ _ _ _ hn_end _ _ hv_end _ ↦ ?_
  · have hK's := hK.isSurfaceTriangulation.isSurfaceTriangulation_truncatedCornerSplit
      (isTruncatedLinkSplit_iff.mpr ⟨hP, huV, Or.inl ⟨hu1, Or.inl rfl⟩⟩)
    rw [truncatedCornerSplit_eq_splitComplex] at hK's ⊢
    obtain ⟨b₂, hb₂u, hendL, _, hn_end, _, hv_end⟩ := nv_links_empty hP huV hu1
    exact isOncePuncturedSurfaceTriangulation_iff.mpr
      ⟨hK's, splitComplex_bd_cycle hK hP hK's hb₂u.symm hendL hn_end hv_end⟩
  · have hK's := hK.isSurfaceTriangulation.isSurfaceTriangulation_truncatedCornerSplit hsplit
    rw [truncatedCornerSplit_eq_splitComplex] at hK's ⊢
    exact isOncePuncturedSurfaceTriangulation_iff.mpr
      ⟨hK's, splitComplex_bd_cycle hK hP hK's hb₁₂ hendL hn_end hv_end⟩

private def optionNeNoneEquiv (ι : Type*) : {x : Option ι // x ≠ none} ≃ ι :=
  ⟨fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2),
   fun x ↦ ⟨some x, Option.some_ne_none x⟩,
   fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl, fun _ ↦ rfl⟩

/-- Shrinking the newly created boundary edge `{some v, none}` in `K.truncatedCornerSplit u v E₁`
recovers `K` up to canonical simplicial equivalence ($\mathrm{sh} \circ \mathrm{sp} \simeq
\mathrm{id}$). -/
def edgeShrinkTruncatedCornerSplitEquiv (hK : K.IsSurfaceTriangulation) {u v : ι} {E₁ : Set (Finset
    ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) : ((K.truncatedCornerSplit u v
    E₁).edgeShrink (some v) none (Option.some_ne_none
    v)).toPreAbstractSimplicialComplex.SimplicialEquiv K.toPreAbstractSimplicialComplex where
  toEquiv := optionNeNoneEquiv ι
  map_mem_iff' {σ} := by
    classical
    change σ.map (optionNeNoneEquiv ι).toEmbedding ∈ K ↔
      σ ∈ (K.truncatedCornerSplit u v E₁).edgeShrink (some v) none (Option.some_ne_none v)
    let hvn := Option.some_ne_none v; let q := edgeShrinkMap (some v) none hvn
    have hvu : K.oneSkeleton.Adj v u :=
      mem_vertices_vertexLink_iff.mp (isTruncatedLinkSplit_iff.mp hsplit).2.1
    have hq_val : ∀ a : Option ι, optionNeNoneEquiv ι (q a) = Option.elim' v id a := fun a ↦ by
      cases a with
      | none => exact congrArg (optionNeNoneEquiv ι) (edgeShrinkMap_right _ _ hvn)
      | some x =>
        exact congrArg (optionNeNoneEquiv ι) (edgeShrinkMap_of_ne hvn (Option.some_ne_none x))
    rw [mem_edgeShrink_iff]; refine ⟨fun hρK ↦ ?_, fun ⟨_, ω, hω, himg⟩ ↦ ?_⟩
    · let ρ := σ.map (optionNeNoneEquiv ι).toEmbedding
      have hρne : ρ.Nonempty := (K.isRelLowerSet_faces hρK).1
      obtain ⟨τ, hτK, hρτ, hτc⟩ := hK.isPure_two.exists_coface hρK
      let f : ι → Option ι := fun x ↦ if x = v ∧ τ.erase v ∈ E₁ then none else some x
      have hf_id : ∀ b, Option.elim' v id (f b) = b := fun b ↦ by
        dsimp only [f]; split_ifs with h <;> [exact h.1.symm; rfl]
      let φ : ι ↪ Option ι := ⟨f, fun a b hab ↦ by rw [← hf_id a, ← hf_id b, hab]⟩
      refine ⟨Finset.map_nonempty.mp hρne, ρ.map φ, mem_truncatedCornerSplit_iff.mpr
        ⟨Finset.map_nonempty.mpr hρne, ?_⟩, Finset.map_injective (optionNeNoneEquiv ι).toEmbedding
        (Finset.ext fun x ↦ by
          simp only [Finset.mem_map, Finset.mem_image, Equiv.coe_toEmbedding, ρ]
          exact ⟨fun ⟨_, ⟨_, ⟨b, ⟨z, hzσ, hzb⟩, rfl⟩, rfl⟩, hyx⟩ ↦
              ⟨z, hzσ, by rw [hq_val] at hyx; exact hzb.trans ((hf_id b).symm.trans hyx)⟩,
            fun ⟨z, hzσ, hzx⟩ ↦
              ⟨q (φ x), ⟨φ x, ⟨x, ⟨z, hzσ, hzx⟩, rfl⟩, rfl⟩, (hq_val _).trans (hf_id x)⟩⟩)⟩
      by_cases hvτ : v ∈ τ
      · have herc : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvτ, hτc]
        have her : τ.erase v ∈ K.vertexLink v := mem_vertexLink_iff.mpr
          ⟨Finset.card_pos.mp (by omega), Finset.notMem_erase v τ, by rwa [Finset.insert_erase hvτ]⟩
        have hsub_e : ∀ z₀, f v = z₀ → (∀ x ≠ v, f x = some x) →
            ((ρ.map φ : Finset (Option ι)) : Set (Option ι)) ⊆
              insert z₀ (Option.some '' (τ.erase v : Set ι)) := fun z₀ hv0 hne z hz ↦ by
          obtain ⟨x, hxρ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
          exact if hxv : x = v then (hxv ▸ hv0 : f x = z₀) ▸ Set.mem_insert _ _
            else Set.mem_insert_of_mem _ ⟨x, Finset.mem_erase.mpr ⟨hxv, hρτ hxρ⟩, (hne x hxv).symm⟩
        by_cases he1 : τ.erase v ∈ E₁
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨τ.erase v, he1, her, herc, hsub_e none
            (ite_eq_left ⟨rfl, he1⟩) fun x hx ↦ ite_eq_right fun h ↦ hx h.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ.erase v, he1, her, herc, hsub_e (some v)
            (ite_eq_right fun h ↦ he1 h.2) fun _ _ ↦ ite_eq_right fun h ↦ he1 h.2⟩)))
      · refine Or.inr (Or.inr (Or.inl ⟨τ, hτK, hτc, hvτ, fun z hz ↦ ?_⟩))
        obtain ⟨x, hxρ, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
        exact ⟨x, hρτ hxρ, (ite_eq_right fun (h : x = v ∧ _) ↦ hvτ (h.1 ▸ hρτ hxρ)).symm⟩
    · rw [show σ.map (optionNeNoneEquiv ι).toEmbedding = ω.image (Option.elim' v id) from
        Finset.ext fun x ↦ by
          simp only [Finset.mem_map, Equiv.coe_toEmbedding, ← himg, Finset.mem_image]
          exact ⟨fun ⟨_, ⟨a, haω, rfl⟩, hx⟩ ↦ ⟨a, haω, (hq_val a).symm.trans hx⟩,
            fun ⟨a, haω, hx⟩ ↦ ⟨q a, ⟨a, haω, rfl⟩, (hq_val a).trans hx⟩⟩]
      rw [truncatedCornerSplit_eq_splitComplex] at hω; exact img_elim_mem hvu hω

@[simp] theorem edgeShrinkTruncatedCornerSplitEquiv_apply_some (hK : K.IsSurfaceTriangulation)
    {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) (w : ι)
    (hw : (some w : Option ι) ≠ none) :
    edgeShrinkTruncatedCornerSplitEquiv hK hsplit ⟨some w, hw⟩ = w := by rfl

@[simp] theorem edgeShrinkTruncatedCornerSplitEquiv_symm_apply (hK : K.IsSurfaceTriangulation)
    {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) (w : ι) :
    (edgeShrinkTruncatedCornerSplitEquiv hK hsplit).symm w = ⟨some w, Option.some_ne_none w⟩ := by
  rfl

/-- Evaluating `edgeShrinkTruncatedCornerSplitEquiv` recovers the underlying vertex under `some`. -/
theorem some_edgeShrinkTruncatedCornerSplitEquiv_apply (hK : K.IsSurfaceTriangulation) {u v : ι}
    {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁)
    (x : {y : Option ι // y ≠ none}) :
    some (edgeShrinkTruncatedCornerSplitEquiv hK hsplit x) = x.1 := by
  rcases x with ⟨_ | _, hx⟩ <;> [exact (hx rfl).elim; rfl]

/-- Truncated corner splitting preserves the Euler characteristic of a surface triangulation. -/
theorem IsSurfaceTriangulation.eulerChar_truncatedCornerSplit (hK : K.IsSurfaceTriangulation)
    {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) :
    (K.truncatedCornerSplit u v E₁).eulerChar = K.eulerChar := by
  classical
  have huv : u ≠ v := (oneSkeleton_adj.mp
    (mem_vertices_vertexLink_iff.mp (isTruncatedLinkSplit_iff.mp hsplit).2.1)).1.symm
  have hSv : ∀ t ∈ ({u} : Set ι), t ≠ v := fun t ht ↦ eqSing ht ▸ huv
  have hmain : ∀ {E : Set (Finset ι)} (hs : IsTruncatedLinkSplit (K.vertexLink v) u E),
      (∀ x : ι, x ≠ v → x ≠ u → ¬ ((splitComplex K v E {u}).oneSkeleton.Adj none (some x) ∧
        (splitComplex K v E {u}).oneSkeleton.Adj (some v) (some x))) →
      (K.truncatedCornerSplit u v E).eulerChar = K.eulerChar := fun {E} hs hno_common ↦ by
    have hK' := hK.isSurfaceTriangulation_truncatedCornerSplit hs
    have hvn : (some v : Option ι) ≠ none := Option.some_ne_none v
    have hadj : (K.truncatedCornerSplit u v E).oneSkeleton.Adj (some v) none :=
      (isBoundaryEdge_iff.mp (isBoundaryEdge_truncatedCornerSplit huv.symm)).1.symm
    have hnc : (K.truncatedCornerSplit u v E).IsNonCollidingShrink (some v) none := by
      rw [truncatedCornerSplit_eq_splitComplex]; exact splitComplex_nc v E {u}
    have hnnf : ¬ (K.truncatedCornerSplit u v E).InNonfacialTriangle (some v) none := by
      rw [inNonfacialTriangle_iff]; rintro ⟨_ | x, hz⟩
      · exact (isNonfacialTriangle_iff_not_mem.mp hz).2.1 rfl
      · obtain ⟨_, _, hzv, _, hnz_adj, hvz_adj, hnm⟩ := isNonfacialTriangle_iff_not_mem.mp hz
        by_cases hxu : x = u
        · subst x; exact hnm (by
            change ({some v, none, some u} : Finset (Option ι)) ∈ K.truncatedCornerSplit u v E
            rw [truncatedCornerSplit_eq_splitComplex, perm213 none (some v) (some u)]
            exact (mem_splitComplex_none_v_t huv).mpr rfl)
        · rw [truncatedCornerSplit_eq_splitComplex] at hnz_adj hvz_adj
          exact hno_common x (fun h ↦ hzv (congrArg some h.symm)) hxu ⟨hnz_adj, hvz_adj⟩
    let eqv := edgeShrinkTruncatedCornerSplitEquiv hK hs
    rw [← (edgeShrink_eulerChar_eq_iff hK' hvn hadj hnc
        ((isSurfaceTriangulation_iff_of_simplicialEquiv eqv).mp hK)).mpr hnnf]
    exact (eulerChar_eq_of_simplicialEquiv eqv).symm
  refine split_cases hsplit (fun E ↦ (K.truncatedCornerSplit u v E).eulerChar = K.eulerChar)
    (fun _ eqv h ↦ (eulerChar_eq_of_simplicialEquiv eqv).symm.trans h)
    (fun hP huV hu1 ↦ hmain (isTruncatedLinkSplit_iff.mpr ⟨hP, huV, Or.inl ⟨hu1, Or.inl rfl⟩⟩)
      fun x hxv hxu ⟨hnx, _⟩ ↦ by
        obtain ⟨w, hw⟩ := (mem_vertices_iff_exists_adj (splitComplex_vertexLink_isPure_one hSv none)
          (some x)).mp (mem_vertices_vertexLink_iff.mpr hnx)
        rcases (nv_link_adj true hSv _ _).mp hw with
          ⟨_, _, _, _, he, _⟩ | ⟨h1, _⟩ | ⟨_, t, ht, h2⟩ <;>
          [exact he.mpr rfl; exact hxv (someInj h1); exact hxu ((someInj h2).trans (eqSing ht))])
    fun _ L₁ L₂ _ _ _ _ hinter _ _ _ _ _ _ _ hVn _ _ hVv ↦ ?_
  refine hmain hsplit fun x hxv hxu ⟨hnx, hvx⟩ ↦ hxu (eqSing ?_)
  obtain ⟨a₁, ha₁, heq₁⟩ := (hVn ▸ mem_vertices_vertexLink_iff.mpr hnx :
    some x ∈ insert (some v) (Option.some '' L₁.vertices)).resolve_left (by simp [hxv])
  obtain ⟨a₂, ha₂, heq₂⟩ := (hVv ▸ mem_vertices_vertexLink_iff.mpr hvx :
    some x ∈ insert none (Option.some '' L₂.vertices)).resolve_left (by simp)
  rw [← hinter]; exact ⟨someInj heq₁ ▸ ha₁, someInj heq₂ ▸ ha₂⟩

private def cycNV [DecidableEq ι] (v : ι) (a b c : Option ι) : Bool :=
  decide ((a = none ∧ b = some v) ∨ (b = none ∧ c = some v) ∨ (c = none ∧ a = some v))

private lemma cycNV_swap [DecidableEq ι] {v : ι} {a b c : Option ι} (hab : a ≠ b) (hbc : b ≠ c) (hac
    : a ≠ c) (hn : a = none ∨ b = none ∨ c = none) (hv : a = some v ∨ b = some v ∨ c = some v) :
    cycNV v b a c = !cycNV v a b c ∧ cycNV v a c b = !cycNV v a b c := by
  have hab' := hab.symm; have hbc' := hbc.symm; have hac' := hac.symm
  rcases hn with rfl | rfl | rfl <;> rcases hv with h | h | h <;>
    first | simp at h | (cases h; simp_all [cycNV])

private abbrev bothNV [DecidableEq ι] (v : ι) (a b c : Option ι) : Prop :=
  none ∈ ({a, b, c} : Finset (Option ι)) ∧ some v ∈ ({a, b, c} : Finset (Option ι))

private lemma triple_dichotomy [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)} (huv : u ≠ v)
    {a b c : Option ι} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hm : ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ {u}) :
    ({a, b, c} : Finset (Option ι)) = {none, some v, some u} ∨ ¬ bothNV v a b c := by
  by_cases hboth : bothNV v a b c <;> [left; exact Or.inr hboth]
  have hc3 := card_triple hab hac hbc
  rcases (mem_splitComplex_iff.mp hm).2 with hc1 | ⟨t, ht, hsub⟩ | ⟨_, _, _, _, hsub⟩ |
    ⟨_, _, helk, _, hsub⟩ | ⟨_, _, _, _, hsub⟩
  · omega
  · cases eqSing ht
    exact Finset.eq_of_subset_of_card_le (fun z hz ↦ by simpa using hsub (Finset.mem_coe.mpr hz))
      (by rw [hc3, card_triple (by simp) (by simp) (by simp [huv.symm])])
  · obtain ⟨_, _, h0⟩ := hsub hboth.1; simp at h0
  · rcases hsub hboth.2 with h0 | ⟨x, hx, hxv⟩ <;>
      [simp at h0; exact ((mem_vertexLink_iff.mp helk).2.1 (someInj hxv ▸ hx)).elim]
  · rcases hsub hboth.1 with h0 | ⟨_, _, h0⟩ <;> simp at h0

private lemma mem_nv_u [DecidableEq ι] {v u : ι} (x : Option ι) {p q r : Option ι}
    (hx : x ∈ ({p, q, r} : Finset (Option ι)))
    (heq : ({p, q, r} : Finset (Option ι)) = {none, some v, some u}) :
    x = none ∨ x = some v ∨ x = some u := by rw [heq] at hx; simpa using hx

private lemma orient_mixed_u [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)} (huv : u ≠ v) {o : ι →
    ι → ι → Bool} (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ K → o b a c
    = !o a b c ∧ o a c b = !o a b c) (b₀ : Bool) (hval1 : ∀ x, x ≠ v → x ≠ u → ({v, u, x} : Finset
    ι) ∈ K → ({u, x} : Finset ι) ∈ E₁ → b₀ = o v u x) (hval2 : ∀ x, x ≠ v → x ≠ u → ({v, u, x} :
    Finset ι) ∈ K → ({u, x} : Finset ι) ∉ E₁ → b₀ = !o v u x) {q r s : Option ι} (huq : some u ≠ q)
    (hur : some u ≠ r) (hqr : q ≠ r) (hus : some u ≠ s) (hqs : q ≠ s) (heqp : ({some u, q, r} :
    Finset (Option ι)) = {none, some v, some u}) (hms : ({some u, q, s} : Finset (Option ι)) ∈
    splitComplex K v E₁ {u}) (hnbs : ¬ bothNV v (some u) q s) : xor b₀ (!cycNV v (some u) q r) ≠ o u
    (Option.elim' v id q) (Option.elim' v id s) := by
  have hqr_c : (q = none ∧ r = some v) ∨ (q = some v ∧ r = none) := by
    rcases mem_nv_u q (by simp) heqp with rfl | rfl | rfl <;>
      rcases mem_nv_u r (by simp) heqp with rfl | rfl | rfl <;>
      first | exact (huq rfl).elim | exact (hur rfl).elim | exact (hqr rfl).elim |
        exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
  rcases s with _ | x
  · rcases hqr_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      [exact (hqs rfl).elim; exact (hnbs ⟨by simp, by simp⟩).elim]
  · have hxu : x ≠ u := fun h ↦ hus (congrArg some h.symm)
    have hxv : x ≠ v := fun h ↦ by
      subst x; rcases hqr_c with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        [exact hnbs ⟨by simp, by simp⟩; exact hqs rfl]
    rcases hqr_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨he1, hmem⟩ := (mem_splitComplex_none_xy hxu.symm huv.symm hxv.symm).mp
        (perm213 none (some u) (some x) ▸ hms)
      simp only [cycNV, Option.elim'_none, Option.elim'_some, id_eq, and_self, true_or, or_true,
        decide_true, Bool.not_true]
      rw [(halt v u x huv.symm hxu.symm hxv.symm hmem).1, hval1 x hxv hxu hmem he1]
      cases o v u x <;> decide
    · obtain ⟨he2, hmem⟩ := (mem_splitComplex_v_xy hxu.symm huv.symm hxv.symm).mp
        (perm213 (some v) (some u) (some x) ▸ hms)
      simp only [cycNV, Option.elim'_some, id_eq, Option.some.injEq, huv, reduceCtorEq,
        and_false, false_and, or_self, decide_false, Bool.not_false]
      rw [(halt v u x huv.symm hxu.symm hxv.symm hmem).1, hval2 x hxv hxu hmem he2]
      cases o v u x <;> decide

private lemma splitComplex_orientable_of_orientation [DecidableEq ι] {u v : ι} {E₁ : Set (Finset ι)}
    (hvu : K.oneSkeleton.Adj v u) {o : ι → ι → ι → Bool} (halt : ∀ a b c : ι, a ≠ b → b ≠ c → a ≠ c
    → ({a, b, c} : Finset ι) ∈ K → o b a c = !o a b c ∧ o a c b = !o a b c) (hcompat : ∀ a b c d :
    ι, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d → ({a, b, c} : Finset ι) ∈ K → ({a, b, d} :
    Finset ι) ∈ K → o a b c ≠ o a b d) (b₀ : Bool) (hval1 : ∀ x, x ≠ v → x ≠ u → ({v, u, x} : Finset
    ι) ∈ K → ({u, x} : Finset ι) ∈ E₁ → b₀ = o v u x) (hval2 : ∀ x, x ≠ v → x ≠ u → ({v, u, x} :
    Finset ι) ∈ K → ({u, x} : Finset ι) ∉ E₁ → b₀ = !o v u x) : (splitComplex K v E₁
    {u}).IsCombinatoriallyOrientable := by
  classical
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm; let π : Option ι → ι := Option.elim' v id
  let o' : Option ι → Option ι → Option ι → Bool := fun a b c ↦
    if bothNV v a b c then xor b₀ (!cycNV v a b c) else o (π a) (π b) (π c)
  have hnot_both : ∀ {a b c : Option ι}, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} → ¬ bothNV v a b c →
      π a ≠ π b ∧ π b ≠ π c ∧ π a ≠ π c ∧ ({π a, π b, π c} : Finset ι) ∈ K := fun
        {a b c} hab hbc hac hm hnb ↦ by
    have hπ : ∀ x y : Option ι, x ∈ ({a, b, c} : Finset (Option ι)) →
        y ∈ ({a, b, c} : Finset (Option ι)) → π x = π y → x = y := fun x y hx hy heq ↦ by
      rcases x with _ | x <;> rcases y with _ | y <;>
        [rfl; (rcases heq with rfl; exact (hnb ⟨hx, hy⟩).elim);
         (rcases heq.symm with rfl; exact (hnb ⟨hy, hx⟩).elim); exact congrArg some heq]
    exact ⟨fun h ↦ hab (hπ a b (by simp) (by simp) h), fun h ↦ hbc (hπ b c (by simp) (by simp) h),
      fun h ↦ hac (hπ a c (by simp) (by simp) h),
      by simpa [π, Finset.image_insert] using img_elim_mem hvu hm⟩
  have halt' : ∀ a b c : Option ι, a ≠ b → b ≠ c → a ≠ c →
      ({a, b, c} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} →
      o' b a c = !o' a b c ∧ o' a c b = !o' a b c := fun a b c hab hbc hac hm ↦ by
    have hb12 : bothNV v b a c ↔ bothNV v a b c := by simp only [bothNV, perm213]
    have hb23 : bothNV v a c b ↔ bothNV v a b c := by simp only [bothNV, perm132]
    by_cases hb : bothNV v a b c
    · obtain ⟨sw1, sw2⟩ := cycNV_swap (v := v) hab hbc hac
        (by simpa [eq_comm] using hb.1) (by simpa [eq_comm] using hb.2)
      simp only [o', ite_eq_left hb, ite_eq_left (hb12.mpr hb), ite_eq_left (hb23.mpr hb), sw1, sw2]
      cases b₀ <;> cases cycNV v a b c <;> exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2, h3, hmK⟩ := hnot_both hab hbc hac hm hb
      simp only [o', ite_eq_right hb, ite_eq_right (mt hb12.mp hb), ite_eq_right (mt hb23.mp hb)]
      exact halt (π a) (π b) (π c) h1 h2 h3 hmK
  refine isCombinatoriallyOrientable_iff_finset.mpr
    ⟨o', halt', fun a b c d hab hac hbc had hbd hcd h1 h2 ↦ ?_⟩
  have hmixed : ∀ {p q r s : Option ι}, p ≠ q → p ≠ r → q ≠ r → p ≠ s → q ≠ s →
      ({p, q, r} : Finset (Option ι)) = {none, some v, some u} →
      ({p, q, s} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} → ¬ bothNV v p q s →
      o' p q r ≠ o' p q s := fun {p q r s} hpq hpr hqr hps hqs heqp hms hnbs ↦ by
    have hq := mem_nv_u q (by simp) heqp
    have hpu_or_qu : p = some u ∨ q = some u := by
      rcases mem_nv_u p (by simp) heqp with rfl | rfl | rfl
      · exact Or.inr
          ((hq.resolve_left hpq.symm).resolve_left fun hqv ↦ hnbs ⟨by simp, by simp [hqv]⟩)
      · exact Or.inr
          ((hq.resolve_left fun hqn ↦ hnbs ⟨by simp [hqn], by simp⟩).resolve_left hpq.symm)
      · exact Or.inl rfl
    rcases hpu_or_qu with rfl | rfl
    · simp only [o', ite_eq_left (show bothNV v (some u) q r by simp [bothNV, heqp]),
        ite_eq_right hnbs]
      exact orient_mixed_u huv halt b₀ hval1 hval2 hpq hpr hqr hps hqs heqp hms hnbs
    · have hm1 : ({p, some u, r} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} :=
        heqp.symm ▸ (mem_splitComplex_none_v_t huv).mpr rfl
      have hnbs' : ¬ bothNV v (some u) p s := by simpa only [bothNV, perm213] using hnbs
      have hne : o' (some u) p r ≠ o' (some u) p s := by
        simp only [o', ite_eq_left (show bothNV v (some u) p r by simp [bothNV, perm213, heqp]),
          ite_eq_right hnbs']
        exact orient_mixed_u huv halt b₀ hval1 hval2 hpq.symm hqr hpr hqs hps
          ((perm213 p (some u) r).trans heqp) (perm213 p (some u) s ▸ hms) hnbs'
      rw [(halt' p (some u) r hpq hqr hpr hm1).1, (halt' p (some u) s hpq hqs hps hms).1] at hne
      exact fun h ↦ hne (congrArg (!·) h)
  rcases triple_dichotomy huv hab hbc hac h1 with heq1 | hnb1 <;>
    rcases triple_dichotomy huv hab hbd had h2 with heq2 | hnb2
  · have hle := Finset.card_le_card
      (show ({a, b, c, d} : Finset (Option ι)) ⊆ {none, some v, some u} from fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;>
          [rw [← heq1]; rw [← heq1]; rw [← heq1]; rw [← heq2]] <;> simp)
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_triple hbc hbd hcd,
      card_triple (by simp) (by simp) (by simp [huv.symm])] at hle; omega
  · exact hmixed hab hac hbc had hbd heq1 h2 hnb2
  · exact (hmixed hab had hbd hac hbc heq2 h1 hnb1).symm
  · obtain ⟨ha1, hb1, hc1, hm1⟩ := hnot_both hab hbc hac h1 hnb1
    obtain ⟨_, hb2, hc2, hm2⟩ := hnot_both hab hbd had h2 hnb2
    have hnc := isNonCollidingShrink_iff_finset.mp (splitComplex_nc (K := K) v E₁ {u})
    have hcd_π : π c ≠ π d := fun heq ↦ by
      have hboth_f : ∀ (_ : a ≠ some v) (_ : b ≠ some v) (_ : a ≠ none) (_ : b ≠ none), ({a, b,
        some v} : Finset (Option ι)) ∈ splitComplex K v E₁ {u} → ({a, b, none} : Finset (Option ι))
        ∈ splitComplex K v E₁ {u} → False := fun h1' h2' h3' h4' m1 m2 ↦ hnc a b hab h1' h2' h3' h4'
        (perm312 a b (some v) ▸ m1) (perm312 a b none ▸ m2)
      rcases c with _ | c <;> rcases d with _ | d
      · exact hcd rfl
      · cases (show d = v from heq.symm); exact hboth_f had hbd hac hbc h2 h1
      · cases (show c = v from heq); exact hboth_f hac hbc had hbd h1 h2
      · exact hcd (congrArg some heq)
    simp only [o', ite_eq_right hnb1, ite_eq_right hnb2]
    exact hcompat (π a) (π b) (π c) (π d) ha1 hc1 hb1 hc2 hb2 hcd_π hm1 hm2

/-- Truncated corner splitting preserves and reflects combinatorial orientability under
`IsTruncatedLinkSplit`. -/
theorem isCombinatoriallyOrientable_truncatedCornerSplit_iff {u v : ι} {E₁ : Set (Finset ι)} (hsplit
    : IsTruncatedLinkSplit (K.vertexLink v) u E₁) : (K.truncatedCornerSplit u v
    E₁).IsCombinatoriallyOrientable ↔ K.IsCombinatoriallyOrientable := by
  classical
  have hvu : K.oneSkeleton.Adj v u :=
    mem_vertices_vertexLink_iff.mp (isTruncatedLinkSplit_iff.mp hsplit).2.1
  have huv : u ≠ v := (oneSkeleton_adj.mp hvu).1.symm
  refine split_cases hsplit (fun E ↦ (K.truncatedCornerSplit u v E).IsCombinatoriallyOrientable ↔
    K.IsCombinatoriallyOrientable) (fun _ eqv h ↦
    (isCombinatoriallyOrientable_iff_of_simplicialEquiv eqv).symm.trans h) (fun _ _ hu1 ↦ ?_) fun _
    L₁ _ _ _ hd₁ _ hinter _ _ _ h1 h2 _ _ _ _ _ _ ↦ ?_
  · obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hu1; rw [truncatedCornerSplit_eq_splitComplex]
    refine ⟨splitComplex_orientable_mp fun _ _ _ _ _ _ _ _ _ _ _ he1 _ ↦
        (Set.notMem_empty _ he1).elim, fun hK ↦ ?_⟩
    obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp hK
    refine splitComplex_orientable_of_orientation hvu halt hcompat (!o v u x₀)
      (fun _ _ _ _ he1 ↦ (Set.notMem_empty _ he1).elim) fun x hxv hxu hm _ ↦ ?_
    rw [eqSing (hx₀ ▸ lkAdj_iff.mpr ⟨hxu.symm, huv.symm, hxv.symm, hm⟩ : x ∈ ({x₀} : Set ι))]
  · rw [truncatedCornerSplit_eq_splitComplex]
    refine ⟨splitComplex_orientable_mp fun b c d hvb hvc hvd hbc hbd _ hv1 hv2 he1 he2 ↦ by
        have hb₁ := memV_adj ((h1 b c).mp ⟨he1, lkAdj_iff.mpr ⟨hbc, hvb, hvc, hv1⟩⟩).symm
        have hb₂ := memV_adj ((h2 b d).mp ⟨he2, lkAdj_iff.mpr ⟨hbd, hvb, hvd, hv2⟩⟩).symm
        exact eqSing (hinter ▸ ⟨hb₁, hb₂⟩ : b ∈ ({u} : Set ι)) ▸ Set.mem_singleton u, fun hK ↦ ?_⟩
    obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp hK
    obtain ⟨y₁, hy₁⟩ := Set.ncard_eq_one.mp hd₁
    have huy₁ : lkAdj L₁ u y₁ := by have : y₁ ∈ ({y₁} : Set ι) := rfl; rwa [← hy₁] at this
    obtain ⟨hy₁ne, _, hvy₁, hm₁⟩ := lkAdj_iff.mp ((h1 u y₁).mpr huy₁).2
    refine splitComplex_orientable_of_orientation hvu halt hcompat (o v u y₁)
      (fun x hxv hxu hm he1 ↦ by
        rw [eqSing (hy₁ ▸ (h1 u x).mp ⟨he1, lkAdj_iff.mpr ⟨hxu.symm, huv.symm, hxv.symm, hm⟩⟩ :
          x ∈ ({y₁} : Set ι))])
      fun x hxv hxu hm he2 ↦ ?_
    have hne := hcompat v u y₁ x huv.symm hvy₁ hy₁ne hxv.symm hxu.symm
      (fun h ↦ he2 (h.symm ▸ ((h1 u y₁).mpr huy₁).1)) hm₁ hm
    cases ha : o v u y₁ <;> cases hb : o v u x <;>
      [exact (hne (ha.trans hb.symm)).elim; rfl; rfl; exact (hne (ha.trans hb.symm)).elim]

/-- On any once-punctured surface triangulation, `truncatedCornerSplit` is a Möbius band
triangulation if and only if the original triangulation is. -/
theorem IsOncePuncturedSurfaceTriangulation.isMobiusBand_truncatedCornerSplit_iff
    (hK : K.IsOncePuncturedSurfaceTriangulation) {u v : ι} {E₁ : Set (Finset ι)}
    (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) :
    (K.truncatedCornerSplit u v E₁).IsMobiusBandTriangulation ↔ K.IsMobiusBandTriangulation := by
  rw [isMobiusBandTriangulation_iff, isMobiusBandTriangulation_iff,
    isCombinatoriallyOrientable_truncatedCornerSplit_iff hsplit,
    hK.isSurfaceTriangulation.eulerChar_truncatedCornerSplit hsplit]
  exact ⟨fun ⟨_, hno, hχ⟩ ↦ ⟨hK, hno, hχ⟩, fun ⟨_, hno, hχ⟩ ↦
    ⟨hK.truncatedCornerSplit hsplit, hno, hχ⟩⟩

/-- Truncated corner splitting preserves `IsMobiusBandTriangulation`. -/
theorem IsMobiusBandTriangulation.isMobiusBandTriangulation_truncatedCornerSplit (hK :
    K.IsMobiusBandTriangulation) {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit
    (K.vertexLink v) u E₁) : (K.truncatedCornerSplit u v E₁).IsMobiusBandTriangulation :=
  ((isMobiusBandTriangulation_iff.mp hK).1.isMobiusBand_truncatedCornerSplit_iff
    hsplit).mpr hK

/-- Truncated corner splitting preserves `IsDiskTriangulation`. -/
theorem IsDiskTriangulation.isDiskTriangulation_truncatedCornerSplit (hK : K.IsDiskTriangulation)
    {u v : ι} {E₁ : Set (Finset ι)} (hsplit : IsTruncatedLinkSplit (K.vertexLink v) u E₁) :
    (K.truncatedCornerSplit u v E₁).IsDiskTriangulation := by
  obtain ⟨hop, ho, hχ⟩ := isDiskTriangulation_iff.mp hK
  exact isDiskTriangulation_iff.mpr ⟨hop.truncatedCornerSplit
    hsplit, (isCombinatoriallyOrientable_truncatedCornerSplit_iff hsplit).mpr ho,
    (hop.isSurfaceTriangulation.eulerChar_truncatedCornerSplit hsplit).trans hχ⟩
section Witnesses
private lemma isTruncatedLinkSplit_diskSingleTriangle :
    IsTruncatedLinkSplit (diskSingleTriangle.vertexLink 1) 0 ∅ := by
  have hsurf :=
    (isDiskTriangulation_iff.mp isDiskTriangulation_diskSingleTriangle).1.isSurfaceTriangulation
  have hmem : ∀ τ : Finset (Fin 3), τ ∈ diskSingleTriangle ↔ τ.Nonempty := fun τ ↦ by
    change τ ∈ diskSingleTriangle.faces ↔ _; rw [diskSingleTriangle_def, Set.mem_ofPred_eq]
    exact ⟨And.left, fun h ↦ ⟨h, fun x _ ↦ by fin_cases x <;> simp⟩⟩
  have hadj01 : diskSingleTriangle.oneSkeleton.Adj 0 1 :=
    oneSkeleton_adj.mpr ⟨by decide, (hmem {0, 1}).mpr (by decide)⟩
  have hdeg1 : ({y : Fin 3 | (diskSingleTriangle.vertexLink 1).oneSkeleton.Adj 0 y}).ncard = 1 := by
    rw [show {y : Fin 3 | (diskSingleTriangle.vertexLink 1).oneSkeleton.Adj 0 y} = {2} from
      Set.ext fun y ↦ by
        rw [Set.mem_ofPred_eq, oneSkeleton_vertexLink_adj_iff, Set.mem_singleton_iff]
        fin_cases y <;> simp [hmem], Set.ncard_singleton]
  exact isTruncatedLinkSplit_iff.mpr ⟨(hsurf.vertexLink_isLinkCycle_or_isLinkPath 1).resolve_left
    fun hc ↦ hsurf.not_isBoundaryEdge_of_isInteriorVertex (isInteriorVertex_iff.mpr hc)
      ((hsurf.isBoundaryEdge_iff_link_deg_one hadj01.symm).mpr hdeg1),
    mem_vertices_vertexLink_iff.mpr hadj01.symm, Or.inl ⟨hdeg1, Or.inl rfl⟩⟩

/-- Active witness certifying non-vacuity of `IsTruncatedLinkSplit` on `Fin 3`. -/
theorem exists_isTruncatedLinkSplit_fin_three :
    ∃ (K : AbstractSimplicialComplex (Fin 3)) (u v : Fin 3) (E₁ : Set (Finset (Fin 3))),
      K.IsOncePuncturedSurfaceTriangulation ∧ IsTruncatedLinkSplit (K.vertexLink v) u E₁ :=
  ⟨diskSingleTriangle, 0, 1, ∅,
    (isDiskTriangulation_iff.mp isDiskTriangulation_diskSingleTriangle).1,
    isTruncatedLinkSplit_diskSingleTriangle⟩

/-- Positive and negative witnesses for `IsTruncatedCorner` on `Fin 3`. -/
theorem exists_isTruncatedCorner_and_not_fin_three :
    (∃ K : AbstractSimplicialComplex (Fin 3), K.IsTruncatedCorner 0 1) ∧
      (∃ K : AbstractSimplicialComplex (Fin 3), ¬ K.IsTruncatedCorner 0 1) := by
  refine ⟨⟨diskSingleTriangle, isTruncatedLinkSplit_diskSingleTriangle.isTruncatedCorner⟩,
    ofTriangles ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) (fun v ↦ by fin_cases v <;> simp),
    fun h ↦ ?_⟩
  have hm := (mem_ofTriangles_iff (F := ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))))).mp
    (oneSkeleton_adj.mp (isTruncatedCorner_iff.mp h).1).2
  revert hm; decide
end Witnesses
end AbstractSimplicialComplex
