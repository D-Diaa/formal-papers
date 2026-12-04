module

public import PaperLib.Combinatorics.GraphMinor.ThomassenBoxExt
public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatness

/-!
# Box Crossings, Jumps, and Non-Planarity Localization on a Brick Wall

This module proves the local dichotomy theorem on concentric boxes of a `BrickWall G` in a
locally finite, quasi-transitive, quasi-4-connected, non-Wagner-planar graph `G`:

1. `exists_finite_induce_of_isMinor` and `exists_finite_not_isWagnerPlanar`: extract a finite
   non-Wagner-planar induced subgraph from `¬ G.IsWagnerPlanar`.
2. `exists_uniform_nonplanar_ball`: uniform ball radius `R₀` and cardinality bound `M₀` such
   that every `R₀`-ball contains a finite non-Wagner-planar induced subgraph.
3. `BrickWall.HasBoxCross`, `BrickWall.HasBoxJump`, `BrickWall.HasBoxToUsed`, and
   `BrickWall.exists_boxCross_or_boxJump`: for any concentric box center `(xc, yc)` with enough
   room for `M₀ + 7` rings and any finite `Used` disjoint from `W.octVerts`, some ring
   `3 ≤ t ≤ M₀ + 7` admits either a clean cross across `boxCycle`, a clean exterior jump from
   `boxInt` to `boxExt`, or a clean walk from `boxInt` to a neighbor of `Used`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

universe u

section NonPlanarLocalization

variable {V : Type u}

/-- Any minor model of a finite graph `H` in `G` restricts to a finite induced subgraph of `G`. -/
theorem exists_finite_induce_of_isMinor {W : Type*} [Finite W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) :
    ∃ S : Set V, S.Finite ∧ IsMinor H (G.induce S) := by
  classical
  obtain ⟨B, hne, hconn, hdisj, hadj⟩ := h
  let x₀ : W → V := fun u ↦ (hne u).some
  have hx₀ : ∀ u, x₀ u ∈ B u := fun u ↦ (hne u).some_mem
  let wit : ∀ u v : W, H.Adj u v →
      {p : V × V // p.1 ∈ B u ∧ p.2 ∈ B v ∧ G.Adj p.1 p.2} :=
    fun u v huv ↦ by
      have hex := hadj huv
      exact ⟨(hex.choose, hex.choose_spec.2.choose),
        hex.choose_spec.1, hex.choose_spec.2.choose_spec.1, hex.choose_spec.2.choose_spec.2⟩
  let wL : ∀ (u v : W) (huv : H.Adj u v),
      (G.induce (B u)).Walk ⟨x₀ u, hx₀ u⟩ ⟨(wit u v huv).1.1, (wit u v huv).2.1⟩ :=
    fun u v huv ↦ (hconn u ⟨x₀ u, hx₀ u⟩ ⟨(wit u v huv).1.1, (wit u v huv).2.1⟩).some
  let wR : ∀ (u v : W) (huv : H.Adj u v),
      (G.induce (B v)).Walk ⟨x₀ v, hx₀ v⟩ ⟨(wit u v huv).1.2, (wit u v huv).2.2.1⟩ :=
    fun u v huv ↦
      (hconn v ⟨x₀ v, hx₀ v⟩ ⟨(wit u v huv).1.2, (wit u v huv).2.2.1⟩).some
  let B' : W → Set V := fun u ↦
    {x₀ u} ∪
      (⋃ v : W, ⋃ (huv : H.Adj u v), Subtype.val '' {a | a ∈ (wL u v huv).support}) ∪
      (⋃ v : W, ⋃ (hvu : H.Adj v u), Subtype.val '' {a | a ∈ (wR v u hvu).support})
  have hB'_sub : ∀ u, B' u ⊆ B u := by
    intro u z hz
    rcases hz with (rfl | h1) | h2
    · exact hx₀ u
    · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at h1
      obtain ⟨_, _, a, _, rfl⟩ := h1; exact a.2
    · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at h2
      obtain ⟨_, _, a, _, rfl⟩ := h2; exact a.2
  have hB'_fin : ∀ u, (B' u).Finite := by
    intro u
    refine (Set.finite_singleton _ |>.union ?_).union ?_
    · refine Set.finite_iUnion fun v ↦ ?_
      by_cases huv : H.Adj u v
      · have heq : (⋃ (_ : H.Adj u v), Subtype.val '' {a | a ∈ (wL u v huv).support}) =
            Subtype.val '' {a | a ∈ (wL u v huv).support} := by
          ext z; simp [huv]
        refine Set.Finite.subset ((wL u v huv).support.finite_toSet.image Subtype.val) ?_
        intro z hz; simp only [Set.mem_iUnion] at hz
        obtain ⟨_, hmem⟩ := hz; exact hmem
      · refine Set.finite_empty.subset ?_
        intro z hz; simp only [Set.mem_iUnion] at hz
        obtain ⟨h, _⟩ := hz; exact (huv h).elim
    · refine Set.finite_iUnion fun v ↦ ?_
      by_cases hvu : H.Adj v u
      · refine Set.Finite.subset ((wR v u hvu).support.finite_toSet.image Subtype.val) ?_
        intro z hz; simp only [Set.mem_iUnion] at hz
        obtain ⟨_, hmem⟩ := hz; exact hmem
      · refine Set.finite_empty.subset ?_
        intro z hz; simp only [Set.mem_iUnion] at hz
        obtain ⟨h, _⟩ := hz; exact (hvu h).elim
  have hB'_conn : ∀ u, (G.induce (B' u)).Connected := by
    intro u
    have hreach_walk : ∀ {y : B u} (p : (G.induce (B u)).Walk ⟨x₀ u, hx₀ u⟩ y),
        (∀ a ∈ p.support, a.1 ∈ B' u) →
        ∀ a ∈ p.support, ∀ (ha : a.1 ∈ B' u),
          (G.induce (B' u)).Reachable ⟨x₀ u, Or.inl (Or.inl rfl)⟩ ⟨a.1, ha⟩ := by
      intro y p hp a ha ha'
      let q := p.takeUntil a ha
      have hq : ∀ b ∈ q.support, b.1 ∈ B' u := fun b hb ↦
        hp b (Walk.support_takeUntil_subset_support p ha hb)
      let f : ∀ (b c : B u) (r : (G.induce (B u)).Walk b c),
          (∀ z ∈ r.support, z.1 ∈ B' u) →
          (hb : b.1 ∈ B' u) → (hc : c.1 ∈ B' u) →
          (G.induce (B' u)).Walk ⟨b.1, hb⟩ ⟨c.1, hc⟩ := by
        intro b c r
        induction r with
        | nil => intro _ _ _; exact .nil
        | @cons b₁ b₂ c₁ hadj rest ih =>
          intro hsup hb₁ hc₁
          have hb₂ : b₂.1 ∈ B' u := hsup b₂ (List.mem_cons_of_mem _ rest.start_mem_support)
          have hadj' : (G.induce (B' u)).Adj ⟨b₁.1, hb₁⟩ ⟨b₂.1, hb₂⟩ := hadj
          exact .cons hadj' (ih (fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz)) hb₂ hc₁)
      exact ⟨f ⟨x₀ u, hx₀ u⟩ a q hq (Or.inl (Or.inl rfl)) ha'⟩
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x₀ u, Or.inl (Or.inl rfl)⟩⟩⟩
    have hto : ∀ a : B' u, (G.induce (B' u)).Reachable ⟨x₀ u, Or.inl (Or.inl rfl)⟩ a := by
      rintro ⟨z, (rfl | h1) | h2⟩
      · exact .refl _
      · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at h1
        obtain ⟨v, huv, a, ha, rfl⟩ := h1
        exact hreach_walk (wL u v huv) (fun c hc ↦ Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨huv, c, hc, rfl⟩⟩))) a ha _
      · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at h2
        obtain ⟨v, hvu, a, ha, rfl⟩ := h2
        exact hreach_walk (wR v u hvu) (fun c hc ↦ Or.inr
          (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hvu, c, hc, rfl⟩⟩)) a ha _
    exact (hto a).symm.trans (hto b)
  let S : Set V := ⋃ u : W, B' u
  refine ⟨S, Set.finite_iUnion hB'_fin, ?_⟩
  let M : W → Set S := fun u ↦ {x : S | x.1 ∈ B' u}
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨⟨x₀ u, Set.mem_iUnion.mpr ⟨u, Or.inl (Or.inl rfl)⟩⟩, Or.inl (Or.inl rfl)⟩
  · intro u
    let e : G.induce (B' u) ≃g (G.induce S).induce (M u) :=
      { toFun := fun x ↦ ⟨⟨x.1, Set.mem_iUnion.mpr ⟨u, x.2⟩⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mp (hB'_conn u)
  · intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.mp (hdisj huv) (hB'_sub u hxu) (hB'_sub v hxv)
  · intro u v huv
    have hLmem : (wit u v huv).1.1 ∈ B' u := Or.inl (Or.inr (Set.mem_iUnion.mpr
      ⟨v, Set.mem_iUnion.mpr
        ⟨huv, ⟨_, (wit u v huv).2.1⟩, (wL u v huv).end_mem_support, rfl⟩⟩))
    have hRmem : (wit u v huv).1.2 ∈ B' v := Or.inr (Set.mem_iUnion.mpr
      ⟨u, Set.mem_iUnion.mpr
        ⟨huv, ⟨_, (wit u v huv).2.2.1⟩, (wR u v huv).end_mem_support, rfl⟩⟩)
    exact ⟨⟨_, Set.mem_iUnion.mpr ⟨u, hLmem⟩⟩, hLmem,
      ⟨_, Set.mem_iUnion.mpr ⟨v, hRmem⟩⟩, hRmem, (wit u v huv).2.2.2⟩

/-- Any non-Wagner-planar graph contains a finite nonempty non-Wagner-planar induced subgraph. -/
theorem exists_finite_not_isWagnerPlanar {G : SimpleGraph V} (hnp : ¬ G.IsWagnerPlanar) :
    ∃ S : Set V, S.Finite ∧ S.Nonempty ∧ ¬ (G.induce S).IsWagnerPlanar := by
  classical
  rw [isWagnerPlanar_iff, not_and_or, not_not, not_not] at hnp
  rcases hnp with h5 | h33
  · obtain ⟨S, hSfin, hS5⟩ := exists_finite_induce_of_isMinor h5
    have hS5' := hS5
    obtain ⟨B, hne, -, -, -⟩ := hS5'
    obtain ⟨x, _⟩ := hne 0
    exact ⟨S, hSfin, ⟨x.1, x.2⟩, fun hp ↦ hp.1 hS5⟩
  · obtain ⟨S, hSfin, hS33⟩ := exists_finite_induce_of_isMinor h33
    have hS33' := hS33
    obtain ⟨B, hne, -, -, -⟩ := hS33'
    obtain ⟨x, _⟩ := hne (Sum.inl 0)
    exact ⟨S, hSfin, ⟨x.1, x.2⟩, fun hp ↦ hp.2 hS33⟩

/-- The `R`-ball around `v` in `G` (vertices reachable by a walk of length `≤ R`). -/
def walkBall (G : SimpleGraph V) (v : V) (R : ℕ) : Set V :=
  {u | ∃ w : G.Walk v u, w.length ≤ R}

@[simp]
lemma mem_walkBall_self (G : SimpleGraph V) (v : V) (R : ℕ) : v ∈ walkBall G v R :=
  ⟨.nil, Nat.zero_le R⟩

lemma walkBall_finite (G : SimpleGraph V) [G.LocallyFinite] (v : V) (R : ℕ) :
    (walkBall G v R).Finite := by
  have h := finite_walk_ball_of_locallyFinite G (Set.finite_singleton v) R
  refine h.subset fun u ⟨w, hw⟩ ↦ ⟨v, Set.mem_singleton v, w, hw⟩

/-- Uniform non-planar ball localization in a locally finite, connected, quasi-transitive,
non-Wagner-planar graph. -/
theorem exists_uniform_nonplanar_ball {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (hnp : ¬ G.IsWagnerPlanar) :
    ∃ R₀ M₀ : ℕ, ∀ v : V,
      (walkBall G v R₀).Finite ∧
      (walkBall G v R₀).encard ≤ M₀ ∧
      ∃ S ⊆ walkBall G v R₀, S.Finite ∧ ¬ (G.induce S).IsWagnerPlanar := by
  classical
  obtain ⟨S₀, hS₀fin, ⟨v₀, hv₀⟩, hS₀np⟩ := exists_finite_not_isWagnerPlanar hnp
  let wS : ∀ x : S₀, G.Walk v₀ x.1 := fun x ↦ (hconn v₀ x.1).some
  let fLen : V → ℕ := fun x ↦ if h : x ∈ S₀ then (wS ⟨x, h⟩).length else 0
  let r₀ : ℕ := hS₀fin.toFinset.sup fLen
  have hS₀_ball : S₀ ⊆ walkBall G v₀ r₀ := by
    intro x hx
    refine ⟨wS ⟨x, hx⟩, ?_⟩
    have hmem : x ∈ hS₀fin.toFinset := hS₀fin.mem_toFinset.mpr hx
    have hle := Finset.le_sup (f := fLen) hmem
    simpa [fLen, hx] using hle
  obtain ⟨D, hD⟩ := exists_walk_aut_le_of_isQuasiTransitive G hconn hqt v₀
  let R₀ : ℕ := D + r₀
  let B₀ : Set V := walkBall G v₀ (D + R₀)
  have hB₀fin : B₀.Finite := walkBall_finite G v₀ (D + R₀)
  let M₀ : ℕ := hB₀fin.toFinset.card
  refine ⟨R₀, M₀, fun v ↦ ?_⟩
  obtain ⟨γ, wv, hwv⟩ := hD v
  have hball_sub : walkBall G v R₀ ⊆ γ '' B₀ := by
    intro u ⟨wu, hwu⟩
    refine ⟨γ.symm u, ⟨((wv.reverse.append wu).map γ.symm.toHom).copy
      (γ.symm_apply_apply v₀) rfl, ?_⟩, γ.apply_symm_apply u⟩
    simp only [Walk.length_copy, Walk.length_map, Walk.length_append, Walk.length_reverse]
    omega
  have hcard : (walkBall G v R₀).encard ≤ M₀ := by
    calc (walkBall G v R₀).encard
      _ ≤ (γ '' B₀).encard := Set.encard_le_encard hball_sub
      _ = B₀.encard := γ.injective.encard_image B₀
      _ = (hB₀fin.toFinset : Set V).encard := by rw [Set.Finite.coe_toFinset]
      _ = M₀ := Set.encard_coe_eq_coe_finsetCard _
  refine ⟨walkBall_finite G v R₀, hcard, γ '' S₀, ?_, hS₀fin.image γ, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨wx, hwx⟩ := hS₀_ball hx
    refine ⟨wv.append (wx.map γ.toHom), ?_⟩
    simp only [Walk.length_append, Walk.length_map]; omega
  · intro hplan
    let e : G.induce S₀ ≃g G.induce (γ '' S₀) :=
      { toFun := fun x ↦ ⟨γ x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨γ.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2; rwa [← hxy, γ.symm_apply_apply]⟩
        left_inv := fun x ↦ Subtype.ext (γ.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (γ.apply_symm_apply y.1)
        map_rel_iff' := by intro a b; exact γ.map_rel_iff }
    exact hS₀np (e.isWagnerPlanar_iff.mpr hplan)

end NonPlanarLocalization

section WalkTrimming

variable {V : Type u} {G : SimpleGraph V}

/-- Trim a walk starting in `S` to start at its last visit to `S`. -/
lemma exists_walk_last_mem {S : Set V} {u v : V} (p : G.Walk u v) (hu : u ∈ S) :
    ∃ a ∈ S, ∃ q : G.Walk a v,
      (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∈ S → z = a) := by
  classical
  have h : ∀ n {u : V} (p : G.Walk u v), p.length ≤ n → u ∈ S →
      ∃ a ∈ S, ∃ q : G.Walk a v,
        (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∈ S → z = a) := by
    intro n
    induction n with
    | zero =>
      intro u p hlen hu
      cases p with
      | nil =>
        refine ⟨_, hu, .nil, fun _ hz ↦ hz, fun z hz _ ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro u p hlen hu
      cases p with
      | nil =>
        refine ⟨_, hu, .nil, fun _ hz ↦ hz, fun z hz _ ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz
      | cons hadj rest =>
        by_cases hex : ∃ w ∈ rest.support, w ∈ S
        · obtain ⟨w, hw, hwS⟩ := hex
          let rest' := rest.dropUntil w hw
          have hlen' : rest'.length ≤ n := by
            have := Walk.length_dropUntil_le_length rest hw
            simp only [Walk.length_cons] at hlen
            change (rest.dropUntil w hw).length ≤ n; omega
          obtain ⟨a, ha, q, hsub, hav⟩ := ih rest' hlen' hwS
          refine ⟨a, ha, q, fun z hz ↦ ?_, hav⟩
          exact List.mem_cons_of_mem u (Walk.support_dropUntil_subset_support rest hw (hsub z hz))
        · push Not at hex
          refine ⟨u, hu, .cons hadj rest, fun _ hz ↦ hz, fun z hz hzS ↦ ?_⟩
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hrest
          · rfl
          · exact (hex z hrest hzS).elim
  exact h p.length p le_rfl hu

/-- Trim a walk ending in `T` to end at its first visit to `T`. -/
lemma exists_walk_first_mem {T : Set V} {u v : V} (p : G.Walk u v) (hv : v ∈ T) :
    ∃ b ∈ T, ∃ q : G.Walk u b,
      (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∈ T → z = b) := by
  obtain ⟨b, hb, q, hsub, hav⟩ := exists_walk_last_mem p.reverse hv
  refine ⟨b, hb, q.reverse, fun z hz ↦ ?_, fun z hz hzT ↦ ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    have := hsub z hz; rwa [Walk.support_reverse, List.mem_reverse] at this
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hav z hz hzT

/-- Trim a walk from `u ∉ T` to `v ∈ T` to stop at the vertex immediately preceding the first
visit to `T`. -/
lemma exists_walk_before_first_mem {T : Set V} {u v : V} (p : G.Walk u v)
    (hu : u ∉ T) (hv : v ∈ T) :
    ∃ (y t : V), y ∉ T ∧ t ∈ T ∧ t ∈ p.support ∧ G.Adj y t ∧
      ∃ q : G.Walk u y,
        (∀ z ∈ q.support, z ∈ p.support) ∧ (∀ z ∈ q.support, z ∉ T) := by
  classical
  obtain ⟨t, ht, p₁, hsub, hfirst⟩ := exists_walk_first_mem p hv
  let p₂ := p₁.toPath
  have hsub₂ : ∀ z ∈ p₂.1.support, z ∈ p₁.support := fun z hz ↦
    Walk.support_toPath_subset_support p₁ hz
  have hne : t ≠ u := fun h ↦ hu (h ▸ ht)
  obtain ⟨y, hadj, qrev, hrev⟩ := walk_cons_of_ne p₂.1.reverse hne
  have hnodup : p₂.1.reverse.support.Nodup := p₂.2.reverse.support_nodup
  rw [hrev, Walk.support_cons, List.nodup_cons] at hnodup
  have hq_sub : ∀ z ∈ qrev.reverse.support, z ∈ p₁.support := by
    intro z hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have hmem : z ∈ p₂.1.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hz
    rw [Walk.support_reverse, List.mem_reverse] at hmem
    exact hsub₂ z hmem
  have hq_avoid : ∀ z ∈ qrev.reverse.support, z ∉ T := by
    intro z hz hzT
    have hz_eq : z = t := hfirst z (hq_sub z hz) hzT
    subst hz_eq
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hnodup.1 hz
  refine ⟨y, t, hq_avoid y qrev.reverse.end_mem_support, ht,
    hsub t p₁.end_mem_support, hadj.symm, qrev.reverse,
    fun z hz ↦ hsub z (hq_sub z hz), hq_avoid⟩

/-- Lift a walk whose support lies in `S` to a walk in `G.induce S`. -/
lemma exists_induce_walk {S : Set V} :
    ∀ {u v : V} (p : G.Walk u v), (∀ z ∈ p.support, z ∈ S) →
      (hu : u ∈ S) → (hv : v ∈ S) →
      ∃ q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩, ∀ z ∈ q.support, z.1 ∈ p.support
  | _, _, .nil, _, _, _ =>
    ⟨.nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      rw [hz]; exact Walk.start_mem_support _⟩
  | _, _, .cons hadj rest, hall, hu, hv => by
    have hb : _ ∈ S := hall _ (List.mem_cons_of_mem _ rest.start_mem_support)
    obtain ⟨q, hq⟩ := exists_induce_walk rest
      (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) hb hv
    have hadj' : (G.induce S).Adj ⟨_, hu⟩ ⟨_, hb⟩ := hadj
    refine ⟨.cons hadj' q, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (hq z hzq)

end WalkTrimming

section BoxDichotomy

variable {V : Type u} {G : SimpleGraph V}

/-- A clean crossing on `B`: two vertex-disjoint walks between opposite sides `(B, T)` and `(L, R)`
whose internal vertices avoid `boxCycle B`, `boxExt B`, and `Used`. -/
def BrickWall.HasBoxCross (W : BrickWall G) (Used : Set V) (B : BoxSpec) : Prop :=
  ∃ (uB uT uL uR : V),
    uB ∈ BrickWall.boxSide W B 0 ∧ uT ∈ BrickWall.boxSide W B 2 ∧
    uL ∈ BrickWall.boxSide W B 3 ∧ uR ∈ BrickWall.boxSide W B 1 ∧
    ∃ (pBT : G.Walk uB uT) (pLR : G.Walk uL uR),
      List.Disjoint pBT.support pLR.support ∧
      (∀ z ∈ pBT.support, z = uB ∨ z = uT ∨
        (z ∉ BrickWall.boxCycle W B ∧ z ∉ BrickWall.boxExt W B ∧ z ∉ Used)) ∧
      (∀ z ∈ pLR.support, z = uL ∨ z = uR ∨
        (z ∉ BrickWall.boxCycle W B ∧ z ∉ BrickWall.boxExt W B ∧ z ∉ Used))

/-- A clean exterior jump from `boxInt B` to `boxExt B`, avoiding `Used` and internally disjoint
from `W.octVerts`. -/
def BrickWall.HasBoxJump (W : BrickWall G) (Used : Set V) (B : BoxSpec) : Prop :=
  ∃ (a b : V), a ∈ BrickWall.boxInt W B ∧ b ∈ BrickWall.boxExt W B ∧
    ∃ (p : G.Walk a b),
      (∀ z ∈ p.support, z ∉ Used) ∧
      (∀ z ∈ p.support, z ∈ W.octVerts → z = a ∨ z = b)

/-- A clean walk from `boxInt B` to a vertex outside `Used` adjacent to `Used`, internally
disjoint from `W.octVerts`. -/
def BrickWall.HasBoxToUsed (W : BrickWall G) (Used : Set V) (B : BoxSpec) : Prop :=
  ∃ (a y u : V), a ∈ BrickWall.boxInt W B ∧ y ∉ Used ∧ u ∈ Used ∧ G.Adj y u ∧
    ∃ (p : G.Walk a y),
      (∀ z ∈ p.support, z ∉ Used) ∧
      (∀ z ∈ p.support, z ∈ W.octVerts → z = a)

/-- Quotient graph on `U ⊕ Fin 4` obtained by contracting the four boundary sides of `B` into a
4-cycle `0 — 1 — 2 — 3 — 0` (with no chords). -/
private def boxQuotGraph (W : BrickWall G) (B : BoxSpec) (U : Set V) :
    SimpleGraph (U ⊕ Fin 4) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
    | Sum.inl a, Sum.inr s => ∃ w ∈ BrickWall.boxSide W B s, G.Adj a.1 w
    | Sum.inr s, Sum.inl b => ∃ w ∈ BrickWall.boxSide W B s, G.Adj w b.1
    | Sum.inr s, Sum.inr t => t = finRotate 4 s ∨ s = finRotate 4 t
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a => exact G.loopless.irrefl a.1 h
    | inr s =>
      fin_cases s <;> simp at h⟩

private lemma fin4_cyclicOrder4_cases {a b c d : Fin 4} (h : CyclicOrder4 a b c d) :
    (((a = 0 ∧ c = 2) ∨ (a = 2 ∧ c = 0)) ∧ ((b = 1 ∧ d = 3) ∨ (b = 3 ∧ d = 1))) ∨
    (((b = 0 ∧ d = 2) ∨ (b = 2 ∧ d = 0)) ∧ ((a = 1 ∧ c = 3) ∨ (a = 3 ∧ c = 1))) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [cyclicOrder4_iff, q4cDist_def] at h ⊢

/-- Lift a walk in `boxQuotGraph W B U` whose support consists solely of `Sum.inl` vertices. -/
private lemma liftInlQuotWalk (W : BrickWall G) (B : BoxSpec) (U : Set V) :
    ∀ {a b : U ⊕ Fin 4} (r : (boxQuotGraph W B U).Walk a b),
      (∀ w ∈ r.support, ∃ x : U, w = Sum.inl x) →
      ∀ (x y : U), a = Sum.inl x → b = Sum.inl y →
      ∃ q : G.Walk x.1 y.1, ∀ z ∈ q.support, ∃ w : U, z = w.1 ∧ Sum.inl w ∈ r.support
  | _, _, .nil, _, x, y, hx, hy => by
    have hxy : x = y := Sum.inl.inj (hx.symm.trans hy)
    subst hxy
    refine ⟨.nil, fun z hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨x, hz, hx ▸ Walk.start_mem_support _⟩
  | _, _, @Walk.cons _ _ a' b' c' hadj rest, hall, x, y, hx, hy => by
    obtain ⟨x', hx'⟩ := hall b' (List.mem_cons_of_mem _ rest.start_mem_support)
    have hrest_all : ∀ w ∈ rest.support, ∃ t : U, w = Sum.inl t :=
      fun w hw ↦ hall w (List.mem_cons_of_mem _ hw)
    obtain ⟨q, hq⟩ := liftInlQuotWalk W B U rest hrest_all x' y hx' hy
    have hadjG : G.Adj x.1 x'.1 := by rw [hx, hx'] at hadj; exact hadj
    refine ⟨Walk.cons hadjG q, fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact ⟨x, rfl, hx ▸ Walk.start_mem_support _⟩
    · obtain ⟨w, rfl, hw⟩ := hq z hzq
      exact ⟨w, rfl, List.mem_cons_of_mem _ hw⟩

/-- Lift a strict path in `boxQuotGraph W B U` between two non-adjacent boundary vertices
`Sum.inr s₁` and `Sum.inr s₂` to a walk in `G` between `BrickWall.boxSide W B s₁` and
`BrickWall.boxSide W B s₂` whose internal vertices lie in `U` and appear in the quotient walk's
support. -/
private lemma liftStrictQuotWalk (W : BrickWall G) (B : BoxSpec) (U : Set V)
    {s₁ s₂ : Fin 4} (hne : s₁ ≠ s₂)
    (hnadj : ¬ (boxQuotGraph W B U).Adj (Sum.inr s₁) (Sum.inr s₂))
    (p : (boxQuotGraph W B U).Walk (Sum.inr s₁) (Sum.inr s₂))
    (hp : p.IsPath)
    (hstrict : ∀ w ∈ p.support,
      w ∈ Set.range Sum.inr → w = Sum.inr s₁ ∨ w = Sum.inr s₂) :
    ∃ u₁ ∈ BrickWall.boxSide W B s₁, ∃ u₂ ∈ BrickWall.boxSide W B s₂, ∃ q : G.Walk u₁ u₂,
      ∀ z ∈ q.support,
        z = u₁ ∨ z = u₂ ∨ ∃ x : U, z = x.1 ∧ Sum.inl x ∈ p.support := by
  obtain ⟨v₁, h1, rest₁, hp_eq⟩ := walk_cons_of_ne p (fun h ↦ hne (Sum.inr.inj h))
  have hnodup₁ : p.support.Nodup := hp.support_nodup
  rw [hp_eq, Walk.support_cons, List.nodup_cons] at hnodup₁
  cases v₁ with
  | inr s' =>
    have hs'_mem : (Sum.inr s' : U ⊕ Fin 4) ∈ p.support := by
      rw [hp_eq]
      exact List.mem_cons_of_mem _ rest₁.start_mem_support
    have hs' := hstrict (Sum.inr s') hs'_mem ⟨s', rfl⟩
    rcases hs' with heq | heq
    · exact (hnodup₁.1 (heq ▸ rest₁.start_mem_support)).elim
    · have := Sum.inr.inj heq; subst this; exact (hnadj h1).elim
  | inl x₁ =>
    obtain ⟨u₁, hu₁, hadj₁⟩ := h1
    have hne₂ : (Sum.inr s₂ : U ⊕ Fin 4) ≠ Sum.inl x₁ := by simp
    obtain ⟨v₂, h2, rest₂, hrev_eq⟩ := walk_cons_of_ne rest₁.reverse hne₂
    have hnodup₂ : rest₁.reverse.support.Nodup := by
      rw [Walk.support_reverse, List.nodup_reverse]; exact hnodup₁.2
    rw [hrev_eq, Walk.support_cons, List.nodup_cons] at hnodup₂
    cases v₂ with
    | inr s' =>
      have hmem : (Sum.inr s' : U ⊕ Fin 4) ∈ p.support := by
        rw [hp_eq]; refine List.mem_cons_of_mem _ ?_
        have h' : (Sum.inr s' : U ⊕ Fin 4) ∈ rest₁.reverse.support := by
          rw [hrev_eq]; exact List.mem_cons_of_mem _ rest₂.start_mem_support
        rwa [Walk.support_reverse, List.mem_reverse] at h'
      rcases hstrict _ hmem ⟨s', rfl⟩ with heq | heq
      · have h' : (Sum.inr s' : U ⊕ Fin 4) ∈ rest₁.support := by
          have h'' : (Sum.inr s' : U ⊕ Fin 4) ∈ rest₁.reverse.support := by
            rw [hrev_eq]; exact List.mem_cons_of_mem _ rest₂.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at h''
        exact (hnodup₁.1 (heq ▸ h')).elim
      · exact (hnodup₂.1 (heq ▸ rest₂.start_mem_support)).elim
    | inl x₂ =>
      obtain ⟨u₂, hu₂, hadj₂⟩ := h2
      let mid := rest₂.reverse
      have hmid_mem : ∀ w ∈ mid.support, w ∈ rest₁.support := by
        intro w hw
        rw [Walk.support_reverse, List.mem_reverse] at hw
        have h' : w ∈ rest₁.reverse.support := by rw [hrev_eq]; exact List.mem_cons_of_mem _ hw
        rwa [Walk.support_reverse, List.mem_reverse] at h'
      have hmid_inl : ∀ w ∈ mid.support, ∃ x : U, w = Sum.inl x := by
        intro w hw
        cases w with
        | inl x => exact ⟨x, rfl⟩
        | inr s' =>
          have hmem : (Sum.inr s' : U ⊕ Fin 4) ∈ p.support := by
            rw [hp_eq]; exact List.mem_cons_of_mem _ (hmid_mem _ hw)
          rcases hstrict _ hmem ⟨s', rfl⟩ with heq | heq
          · exact (hnodup₁.1 (heq ▸ hmid_mem _ hw)).elim
          · rw [Walk.support_reverse, List.mem_reverse] at hw
            exact (hnodup₂.1 (heq ▸ hw)).elim
      obtain ⟨q_mid, hq_mid⟩ := liftInlQuotWalk W B U mid hmid_inl x₁ x₂ rfl rfl
      refine ⟨u₁, hu₁, u₂, hu₂,
        Walk.cons hadj₁ (q_mid.concat hadj₂.symm), fun z hz ↦ ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Or.inl rfl
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz'
        rcases hz' with hqm | rfl
        · obtain ⟨x, rfl, hx⟩ := hq_mid z hqm
          exact Or.inr (Or.inr ⟨x, rfl,
            by rw [hp_eq]; exact List.mem_cons_of_mem _ (hmid_mem _ hx)⟩)
        · exact Or.inr (Or.inl rfl)

/-- A cross on `Sum.inr` in `boxQuotGraph W B U` lifts to `W.HasBoxCross Used B` whenever `U` is
disjoint from `boxCycle B`, `boxExt B`, and `Used`. -/
private lemma hasBoxCross_of_hasCross (W : BrickWall G) (B : BoxSpec) {Used U : Set V}
    (hdisjC : Disjoint U (BrickWall.boxCycle W B)) (hdisjE : Disjoint U (BrickWall.boxExt W B))
    (hdisjU : Disjoint U Used)
    (hcross : HasCross (boxQuotGraph W B U) Sum.inr) :
    W.HasBoxCross Used B := by
  obtain ⟨a, b, c, d, hord, p₁, p₂, hp₁, hp₂, hdisj, hs₁, hs₂⟩ :=
    hcross.toStrict Sum.inr_injective
  have hpair : ∃ (qBT : (boxQuotGraph W B U).Walk (Sum.inr 0) (Sum.inr 2))
      (qLR : (boxQuotGraph W B U).Walk (Sum.inr 3) (Sum.inr 1)),
      qBT.IsPath ∧ qLR.IsPath ∧ List.Disjoint qBT.support qLR.support ∧
      (∀ w ∈ qBT.support, w ∈ Set.range Sum.inr → w = Sum.inr 0 ∨ w = Sum.inr 2) ∧
      (∀ w ∈ qLR.support, w ∈ Set.range Sum.inr → w = Sum.inr 3 ∨ w = Sum.inr 1) := by
    have orient : ∀ {x y : Fin 4} (p : (boxQuotGraph W B U).Walk (Sum.inr x) (Sum.inr y))
        (_ : p.IsPath)
        (_ : ∀ w ∈ p.support, w ∈ Set.range Sum.inr → w = Sum.inr x ∨ w = Sum.inr y)
        {x' y' : Fin 4}, (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') →
        ∃ q : (boxQuotGraph W B U).Walk (Sum.inr x') (Sum.inr y'),
          q.IsPath ∧ (∀ w ∈ q.support, w ∈ p.support) ∧
          (∀ w ∈ q.support, w ∈ Set.range Sum.inr → w = Sum.inr x' ∨ w = Sum.inr y') := by
      rintro x y p hp hs x' y' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨p, hp, fun _ h ↦ h, hs⟩
      · refine ⟨p.reverse, hp.reverse, fun w hw ↦ ?_, fun w hw hr ↦ ?_⟩
        · rwa [Walk.support_reverse, List.mem_reverse] at hw
        · rw [Walk.support_reverse, List.mem_reverse] at hw
          exact (hs w hw hr).symm
    rcases fin4_cyclicOrder4_cases hord with ⟨hac, hbd⟩ | ⟨hbd, hac⟩
    · obtain ⟨qBT, hqBT, hsubBT, hsBT⟩ := orient p₁ hp₁ hs₁ hac
      obtain ⟨qLR, hqLR, hsubLR, hsLR⟩ := orient p₂ hp₂ hs₂ (Or.symm hbd)
      refine ⟨qBT, qLR, hqBT, hqLR,
        fun w h1 h2 ↦ hdisj (hsubBT w h1) (hsubLR w h2), hsBT, hsLR⟩
    · obtain ⟨qBT, hqBT, hsubBT, hsBT⟩ := orient p₂ hp₂ hs₂ hbd
      obtain ⟨qLR, hqLR, hsubLR, hsLR⟩ := orient p₁ hp₁ hs₁ (Or.symm hac)
      refine ⟨qBT, qLR, hqBT, hqLR,
        fun w h1 h2 ↦ hdisj (hsubLR w h2) (hsubBT w h1), hsBT, hsLR⟩
  obtain ⟨qBT, qLR, hqBT, hqLR, hqdisj, hsBT, hsLR⟩ := hpair
  have hn02 : ¬ (boxQuotGraph W B U).Adj (Sum.inr 0) (Sum.inr 2) := by
    change ¬ ((2 : Fin 4) = finRotate 4 0 ∨ (0 : Fin 4) = finRotate 4 2); decide
  have hn31 : ¬ (boxQuotGraph W B U).Adj (Sum.inr 3) (Sum.inr 1) := by
    change ¬ ((1 : Fin 4) = finRotate 4 3 ∨ (3 : Fin 4) = finRotate 4 1); decide
  obtain ⟨uB, huB, uT, huT, pBT, hpBT⟩ :=
    liftStrictQuotWalk W B U (by decide) hn02 qBT hqBT hsBT
  obtain ⟨uL, huL, uR, huR, pLR, hpLR⟩ :=
    liftStrictQuotWalk W B U (by decide) hn31 qLR hqLR hsLR
  refine ⟨uB, uT, uL, uR, huB, huT, huL, huR, pBT, pLR, ?_, ?_, ?_⟩
  · intro z hz1 hz2
    have hside_disj : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
        ∀ a ∈ BrickWall.boxSide W B s₁, a ∈ BrickWall.boxSide W B s₂ → False :=
      fun s₁ s₂ hne a h1 h2 ↦
        Set.disjoint_left.mp (BrickWall.boxSide_pairwise_disjoint W B hne) h1 h2
    rcases hpBT z hz1 with hzB | hzT | ⟨x₁, rfl, hx₁⟩
    · rw [hzB] at hz2
      rcases hpLR uB hz2 with heq | heq | ⟨x₂, heq, _⟩
      · exact hside_disj 0 3 (by decide) uB huB (heq ▸ huL)
      · exact hside_disj 0 1 (by decide) uB huB (heq ▸ huR)
      · exact Set.disjoint_left.mp hdisjC (heq ▸ x₂.2)
          (BrickWall.boxSide_subset_boxCycle W B 0 huB)
    · rw [hzT] at hz2
      rcases hpLR uT hz2 with heq | heq | ⟨x₂, heq, _⟩
      · exact hside_disj 2 3 (by decide) uT huT (heq ▸ huL)
      · exact hside_disj 2 1 (by decide) uT huT (heq ▸ huR)
      · exact Set.disjoint_left.mp hdisjC (heq ▸ x₂.2)
          (BrickWall.boxSide_subset_boxCycle W B 2 huT)
    · rcases hpLR x₁.1 hz2 with heq | heq | ⟨x₂, heq, hx₂⟩
      · exact Set.disjoint_left.mp hdisjC x₁.2
          (BrickWall.boxSide_subset_boxCycle W B 3 (heq ▸ huL))
      · exact Set.disjoint_left.mp hdisjC x₁.2
          (BrickWall.boxSide_subset_boxCycle W B 1 (heq ▸ huR))
      · have hxeq : x₁ = x₂ := Subtype.ext heq
        exact hqdisj hx₁ (hxeq ▸ hx₂)
  · intro z hz
    rcases hpBT z hz with rfl | rfl | ⟨x, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨Set.disjoint_left.mp hdisjC x.2,
        Set.disjoint_left.mp hdisjE x.2, Set.disjoint_left.mp hdisjU x.2⟩)
  · intro z hz
    rcases hpLR z hz with rfl | rfl | ⟨x, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨Set.disjoint_left.mp hdisjC x.2,
        Set.disjoint_left.mp hdisjE x.2, Set.disjoint_left.mp hdisjU x.2⟩)

/-- Among `M₀ + 5` pairwise disjoint sets, any set of encard `≤ M₀` misses at least `4`. -/
private lemma exists_four_disjoint_radii {M₀ : ℕ} (C : Fin (M₀ + 5) → Set V)
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {ball : Set V} (hcard : ball.encard ≤ M₀) :
    ∃ r : Fin 4 → Fin (M₀ + 5), StrictMono r ∧ ∀ k : Fin 4, Disjoint (C (r k)) ball := by
  classical
  let bad : Finset (Fin (M₀ + 5)) := Finset.univ.filter fun i ↦ ¬ Disjoint (C i) ball
  let good : Finset (Fin (M₀ + 5)) := Finset.univ.filter fun i ↦ Disjoint (C i) ball
  have hbad_le : bad.card ≤ M₀ := by
    let f : {i : Fin (M₀ + 5) // i ∈ bad} → ball := fun ⟨i, hi⟩ ↦ by
      have hne : (C i ∩ ball).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hi).2
      exact ⟨hne.some, hne.some_mem.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
      by_contra hne
      have hij : i ≠ j := fun h ↦ hne (Subtype.ext h)
      have h1 : (f ⟨i, hi⟩).1 ∈ C i :=
        (Set.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hi).2).some_mem.1
      have h2 : (f ⟨j, hj⟩).1 ∈ C j :=
        (Set.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hj).2).some_mem.1
      exact Set.disjoint_left.mp (hdisj hij) h1 (congrArg Subtype.val heq ▸ h2)
    have h1 : (bad.card : ENat) = (bad : Set (Fin (M₀ + 5))).encard :=
      (Set.encard_coe_eq_coe_finsetCard bad).symm
    have h2 : (bad : Set (Fin (M₀ + 5))).encard ≤ ball.encard := by
      have hsub : (Set.range (fun x : {i // i ∈ bad} ↦ (f x).1)) ⊆ ball := by
        rintro _ ⟨x, rfl⟩; exact (f x).2
      have hfinj : Function.Injective (fun x : {i // i ∈ bad} ↦ (f x).1) :=
        Subtype.val_injective.comp hf_inj
      have hval_inj : Function.Injective (fun x : {i // i ∈ bad} ↦ x.1) := Subtype.val_injective
      have hrange :
          Set.range (fun x : {i // i ∈ bad} ↦ x.1) = (bad : Set (Fin (M₀ + 5))) := by
        ext i; simp
      calc (bad : Set (Fin (M₀ + 5))).encard
        _ = (Set.range (fun x : {i // i ∈ bad} ↦ x.1)).encard := by rw [hrange]
        _ = ENat.card {i // i ∈ bad} := hval_inj.encard_range
        _ = (Set.range (fun x : {i // i ∈ bad} ↦ (f x).1)).encard :=
            (hfinj.encard_range).symm
        _ ≤ ball.encard := Set.encard_le_encard hsub
    have h3 : (bad.card : ENat) ≤ (M₀ : ENat) := h1 ▸ le_trans h2 hcard
    exact Nat.cast_le.mp h3
  have hsum : good.card + bad.card = M₀ + 5 := by
    have hunion : good ∪ bad = Finset.univ := by
      ext i; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hgb_disj : Disjoint good bad := by
      rw [Finset.disjoint_left]
      intro i hg hb
      exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hg).2
    rw [← Finset.card_union_of_disjoint hgb_disj, hunion, Finset.card_univ, Fintype.card_fin]
  have hgood : 4 ≤ good.card := by omega
  let emb := good.orderEmbOfFin rfl
  refine ⟨fun k ↦ emb (Fin.castLE hgood k), fun a b hab ↦ emb.strictMono hab, fun k ↦ ?_⟩
  exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem good rfl (Fin.castLE hgood k))).2

/-- From a walk in `G` from `boxInt B` to `boxExt B ∪ Used` avoiding `boxCycle B`, extract either
`HasBoxJump Used B` or `HasBoxToUsed Used B`. -/
private lemma hasJumpOrToUsed_of_walk (W : BrickWall G) {Used : Set V} (B : BoxSpec)
    (hUsed : Disjoint Used W.octVerts) {v target : V} (hv : v ∈ BrickWall.boxInt W B)
    (htarg : target ∈ BrickWall.boxExt W B ∨ target ∈ Used)
    (p : G.Walk v target) (havoid : ∀ z ∈ p.support, z ∉ BrickWall.boxCycle W B) :
    W.HasBoxJump Used B ∨ W.HasBoxToUsed Used B := by
  classical
  have hoct_split : ∀ z ∈ W.octVerts,
      z ∈ BrickWall.boxInt W B ∨ z ∈ BrickWall.boxCycle W B ∨ z ∈ BrickWall.boxExt W B := by
    intro z hz
    by_cases hI : z ∈ BrickWall.boxInt W B
    · exact Or.inl hI
    · by_cases hC : z ∈ BrickWall.boxCycle W B
      · exact Or.inr (Or.inl hC)
      · exact Or.inr (Or.inr ⟨hz, fun h ↦ h.elim hI hC⟩)
  have hjump_of_ext : ∀ {b₀ : V} (q : G.Walk v b₀), b₀ ∈ BrickWall.boxExt W B →
      (∀ z ∈ q.support, z ∉ BrickWall.boxCycle W B ∧ z ∉ Used) → W.HasBoxJump Used B := by
    intro b₀ q hb₀ hq
    obtain ⟨b, hb, q₁, hsub1, hfirst⟩ := exists_walk_first_mem q hb₀
    obtain ⟨a, ha, q₂, hsub2, hlast⟩ := exists_walk_last_mem q₁ hv
    refine ⟨a, b, ha, hb, q₂,
      fun z hz ↦ (hq z (hsub1 z (hsub2 z hz))).2, fun z hz hoct ↦ ?_⟩
    rcases hoct_split z hoct with hI | hC | hE
    · exact Or.inl (hlast z hz hI)
    · exact ((hq z (hsub1 z (hsub2 z hz))).1 hC).elim
    · exact Or.inr (hfirst z (hsub2 z hz) hE)
  by_cases hhitU : ∃ z ∈ p.support, z ∈ Used
  · obtain ⟨u₀, hu₀sup, hu₀⟩ := hhitU
    have hvU : v ∉ Used := fun h ↦
      Set.disjoint_left.mp hUsed h (BrickWall.boxInt_subset_octVerts W B hv)
    obtain ⟨y, u, hyU, huU, _, hyu, q₁, hsub1, hq1U⟩ :=
      exists_walk_before_first_mem (p.takeUntil u₀ hu₀sup) hvU hu₀
    have hq1_sup : ∀ z ∈ q₁.support, z ∈ p.support := fun z hz ↦
      Walk.support_takeUntil_subset_support p hu₀sup (hsub1 z hz)
    by_cases hhitE : ∃ z ∈ q₁.support, z ∈ BrickWall.boxExt W B
    · obtain ⟨e₀, he₀sup, he₀⟩ := hhitE
      left
      refine hjump_of_ext (q₁.takeUntil e₀ he₀sup) he₀ fun z hz ↦ ?_
      have hzq := Walk.support_takeUntil_subset_support q₁ he₀sup hz
      exact ⟨havoid z (hq1_sup z hzq), hq1U z hzq⟩
    · push Not at hhitE
      right
      obtain ⟨a, ha, q₂, hsub2, hlast⟩ := exists_walk_last_mem q₁ hv
      refine ⟨a, y, u, ha, hyU, huU, hyu, q₂,
        fun z hz ↦ hq1U z (hsub2 z hz), fun z hz hoct ↦ ?_⟩
      rcases hoct_split z hoct with hI | hC | hE
      · exact hlast z hz hI
      · exact (havoid z (hq1_sup z (hsub2 z hz)) hC).elim
      · exact (hhitE z (hsub2 z hz) hE).elim
  · push Not at hhitU
    rcases htarg with hE | hU
    · exact Or.inl (hjump_of_ext p hE fun z hz ↦ ⟨havoid z hz, hhitU z hz⟩)
    · exact (hhitU target p.end_mem_support hU).elim

/-- Menger 4-path linkage in `boxQuotGraph W (B 3) U` for any two distinct vertices `u, w`
connected to the box center without crossing any of the four concentric cycles `B 0 .. B 3`,
under quasi-4-connectivity and the inner-cycle separation condition. -/
private lemma exists_four_paths_in_boxQuot (W : BrickWall G)
    (hq4c : G.IsQuasiFourConnected)
    {xc yc : ℕ} {t : Fin 4 → ℕ} (ht3 : ∀ i, 3 ≤ t i) (ht_mono : StrictMono t)
    (hy : t 3 ≤ yc) (hoct : yc + t 3 < xc - t 3)
    (hsep_inner : ∀ (i : Fin 3),
      let Bi := BoxSpec.centered xc yc (t i.castSucc) (by have := ht3 i.castSucc; omega)
        (by have := ht_mono.monotone (show i.castSucc ≤ (3 : Fin 4) from Fin.le_last _); omega)
        (by have := ht_mono.monotone (show i.castSucc ≤ (3 : Fin 4) from Fin.le_last _); omega)
      let B3 := BoxSpec.centered xc yc (t 3) (by have := ht3 3; omega) hy hoct
      ∀ w ∈ BrickWall.boxCycle W B3, ∀ p : G.Walk ((W.ray yc).1 (W.uUp xc yc)) w,
        ∃ z ∈ p.support, z ∈ BrickWall.boxCycle W Bi)
    {u w : V} (huw : u ≠ w)
    (pu : G.Walk ((W.ray yc).1 (W.uUp xc yc)) u)
    (pw : G.Walk ((W.ray yc).1 (W.uUp xc yc)) w)
    (hpu : ∀ k : Fin 4, ∀ z ∈ pu.support,
      z ∉ BrickWall.boxCycle W (BoxSpec.centered xc yc (t k) (by have := ht3 k; omega)
        (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega)
        (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega)))
    (hpw : ∀ k : Fin 4, ∀ z ∈ pw.support,
      z ∉ BrickWall.boxCycle W (BoxSpec.centered xc yc (t k) (by have := ht3 k; omega)
        (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega)
        (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega))) :
    let B3 := BoxSpec.centered xc yc (t 3) (by have := ht3 3; omega) hy hoct
    let v := (W.ray yc).1 (W.uUp xc yc)
    let U : Set V := {x | ∃ p : G.Walk v x, ∀ z ∈ p.support, z ∉ BrickWall.boxCycle W B3}
    let H := boxQuotGraph W B3 U
    let huU : u ∈ U := ⟨pu, hpu 3⟩
    let hwU : w ∈ U := ⟨pw, hpw 3⟩
    ∃ (a b : Fin 4 → U ⊕ Fin 4) (P : ∀ i : Fin 4, H.Walk (a i) (b i)),
      (∀ i, a i ∈
        (H.neighborSet (Sum.inl ⟨u, huU⟩) ∪ H.neighborSet (Sum.inl ⟨w, hwU⟩)) \
        ({Sum.inl ⟨u, huU⟩, Sum.inl ⟨w, hwU⟩} : Set (U ⊕ Fin 4))) ∧
      (∀ i, b i ∈ Set.range Sum.inr) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ z ∈ (P i).support,
        z ≠ Sum.inl ⟨u, huU⟩ ∧ z ≠ Sum.inl ⟨w, hwU⟩) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  dsimp only
  let B : Fin 4 → BoxSpec := fun k ↦
    BoxSpec.centered xc yc (t k) (by have := ht3 k; omega)
      (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega)
      (by have := ht_mono.monotone (show k ≤ (3 : Fin 4) from Fin.le_last _); omega)
  let v : V := (W.ray yc).1 (W.uUp xc yc)
  let U : Set V := {x | ∃ p : G.Walk v x, ∀ z ∈ p.support, z ∉ BrickWall.boxCycle W (B 3)}
  let H : SimpleGraph (U ⊕ Fin 4) := boxQuotGraph W (B 3) U
  have huU : u ∈ U := ⟨pu, hpu 3⟩
  have hwU : w ∈ U := ⟨pw, hpw 3⟩
  let uq : U ⊕ Fin 4 := Sum.inl ⟨u, huU⟩
  let wq : U ⊕ Fin 4 := Sum.inl ⟨w, hwU⟩
  let W' : Set (U ⊕ Fin 4) := ({uq, wq} : Set (U ⊕ Fin 4))ᶜ
  let H' : SimpleGraph W' := H.induce W'
  let A₀ : Set (U ⊕ Fin 4) := (H.neighborSet uq ∪ H.neighborSet wq) \ {uq, wq}
  let A' : Set W' := {x | x.1 ∈ A₀}
  let B' : Set W' := {x | x.1 ∈ Set.range Sum.inr}
  rcases exists_disjoint_paths_or_separator_lt H' A' B' 4 with
    ⟨a', b', P', ha', hb', hP', _, hdisj'⟩ | ⟨S', hS'card, hS'sep⟩
  · let ι : H' →g H := { toFun := Subtype.val, map_rel' := id }
    refine ⟨fun i ↦ (a' i).1, fun i ↦ (b' i).1, fun i ↦ (P' i).map ι,
      fun i ↦ ha' i, fun i ↦ hb' i,
      fun i ↦ (hP' i).map Subtype.val_injective,
      fun i z hz ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Walk.support_map] at hz
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hz
      exact ⟨fun h ↦ x.2 (.inl h), fun h ↦ x.2 (.inr h)⟩
    · dsimp only; rw [List.disjoint_left]; intro z hz1 hz2
      rw [Walk.support_map] at hz1 hz2
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hz1
      obtain ⟨x2, hx2, heq⟩ := List.mem_map.mp hz2
      exact List.disjoint_left.mp (hdisj' hij) hx1 (Subtype.ext heq.symm ▸ hx2)
  · exfalso
    let S : Finset (U ⊕ Fin 4) := S'.image Subtype.val
    have hScard : S.card ≤ 3 := by
      have hle : S.card ≤ S'.card := Finset.card_image_le
      omega
    have huS : uq ∉ (S : Set (U ⊕ Fin 4)) := by
      intro h; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact x.2 (.inl hx)
    have hwS : wq ∉ (S : Set (U ⊕ Fin 4)) := by
      intro h; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
      exact x.2 (.inr hx)
    let R : Set (U ⊕ Fin 4) := {x | x ∉ (S : Set (U ⊕ Fin 4)) ∧
      ((∃ p : H.Walk uq x, ∀ z ∈ p.support, z ∉ (S : Set (U ⊕ Fin 4))) ∨
       (∃ p : H.Walk wq x, ∀ z ∈ p.support, z ∉ (S : Set (U ⊕ Fin 4))))}
    have hR_disj_inr : ∀ s : Fin 4, Sum.inr s ∉ R := by
      intro s hmem
      have hwalk : ∀ {x₀ : U ⊕ Fin 4}, x₀ ∈ ({uq, wq} : Set (U ⊕ Fin 4)) →
          ∀ (p : H.Walk x₀ (Sum.inr s)),
            (∀ z ∈ p.support, z ∉ (S : Set (U ⊕ Fin 4))) → False := by
        intro x₀ hx₀ p hp
        obtain ⟨a₀, ha₀, q, hsub, hlast⟩ := exists_walk_last_mem p hx₀
        have hne : a₀ ≠ Sum.inr s := by rcases ha₀ with rfl | rfl <;> simp [uq, wq]
        let qp := q.toPath
        obtain ⟨b₁, hbadj, qp₁, hqp_eq⟩ := walk_cons_of_ne qp.1 hne
        have hnd := qp.2.support_nodup
        rw [hqp_eq, Walk.support_cons, List.nodup_cons] at hnd
        have hqp₁_W' : ∀ y ∈ qp₁.support, y ∈ W' := by
          intro y hy hyin
          have hsubp : y ∈ q.support := Walk.support_toPath_subset_support q
            (by rw [hqp_eq]; exact List.mem_cons_of_mem _ hy)
          exact hnd.1 ((hlast y hsubp hyin) ▸ hy)
        have hb₁A : b₁ ∈ A₀ := by
          refine ⟨?_, hqp₁_W' b₁ qp₁.start_mem_support⟩
          rcases ha₀ with rfl | rfl
          · exact Or.inl hbadj
          · exact Or.inr hbadj
        have hW'_inr : (Sum.inr s : U ⊕ Fin 4) ∈ W' := by
          rintro (h | h) <;> simp [uq, wq] at h
        obtain ⟨qp', hqp'_sup⟩ := exists_induce_walk qp₁ hqp₁_W'
          (hqp₁_W' b₁ qp₁.start_mem_support) hW'_inr
        obtain ⟨y', hy'sup, hy'S⟩ := hS'sep hb₁A ⟨s, rfl⟩ qp'
        have hy'val := hqp'_sup y' hy'sup
        have hy'p : y'.1 ∈ p.support := hsub y'.1 (Walk.support_toPath_subset_support q
          (by rw [hqp_eq]; exact List.mem_cons_of_mem _ hy'val))
        exact hp y'.1 hy'p (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hy'S))
      rcases hmem.2 with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact hwalk (Or.inl rfl) p hp
      · exact hwalk (Or.inr rfl) p hp
    -- Helper: lift a walk in `G` staying in `U \ S_U` into `H \ S`.
    let R_U : Set V := {x : V | ∃ hx : x ∈ U, Sum.inl ⟨x, hx⟩ ∈ R}
    let S_U : Set V := {x : V | ∃ hx : x ∈ U, Sum.inl ⟨x, hx⟩ ∈ (S : Set (U ⊕ Fin 4))}
    have hv_int3 : v ∈ BrickWall.boxInt W (B 3) :=
      BrickWall.node_subset_boxInt W (B 3)
        (by simp only [B, BoxSpec.centered_xL]; have := ht3 3; omega)
        (by simp only [B, BoxSpec.centered_xR]; have := ht3 3; omega)
        (by simp only [B, BoxSpec.centered_yB]; have := ht3 3; omega)
        (by simp only [B, BoxSpec.centered_yT]; have := ht3 3; omega)
        ⟨W.uUp xc yc, W.uUp_mem_window _ _, rfl⟩
    have hboxInt3_sub_U : BrickWall.boxInt W (B 3) ⊆ U := by
      intro x hx
      obtain ⟨q⟩ := BrickWall.boxInt_connected W (B 3)
        (by simp only [B, BoxSpec.centered_xL, BoxSpec.centered_xR]; have := ht3 3; omega)
        (by simp only [B, BoxSpec.centered_yB, BoxSpec.centered_yT]; have := ht3 3; omega)
        ⟨v, hv_int3⟩ ⟨x, hx⟩
      let ι : G.induce (BrickWall.boxInt W (B 3)) →g G :=
        { toFun := Subtype.val, map_rel' := id }
      refine ⟨q.map ι, fun z hz ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W (B 3)) y.2
    have hR_step : ∀ {x y : U ⊕ Fin 4},
        x ∈ R → H.Adj x y → y ∉ (S : Set (U ⊕ Fin 4)) → y ∈ R := by
      intro x y hx hxy hyS
      refine ⟨hyS, ?_⟩
      have hconcat : ∀ {a : U ⊕ Fin 4} (p : H.Walk a x),
          (∀ z ∈ p.support, z ∉ (S : Set (U ⊕ Fin 4))) →
          ∃ p' : H.Walk a y, ∀ z ∈ p'.support, z ∉ (S : Set (U ⊕ Fin 4)) := by
        intro a p hp
        refine ⟨p.concat hxy, fun z hz ↦ ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact hp z h
        · exact hyS
      rcases hx.2 with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact Or.inl (hconcat p hp)
      · exact Or.inr (hconcat p hp)
    have hR_walk_G : ∀ {x y : V} (p : G.Walk x y),
        x ∈ R_U → (∀ z ∈ p.support, z ∈ U ∧ z ∉ S_U) → y ∈ R_U := by
      intro x y p
      induction p with
      | nil => intro hx _; exact hx
      | @cons a b c hab rest ih =>
        intro ha hall
        obtain ⟨haU, haR⟩ := ha
        have hb := hall b (List.mem_cons_of_mem _ rest.start_mem_support)
        have hbS : (Sum.inl ⟨b, hb.1⟩ : U ⊕ Fin 4) ∉ (S : Set (U ⊕ Fin 4)) :=
          fun h ↦ hb.2 ⟨hb.1, h⟩
        have hbR : b ∈ R_U := ⟨hb.1, hR_step haR hab hbS⟩
        exact ih hbR fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)
    have hRU_closed : ∀ x ∈ R_U, ∀ y : V, G.Adj x y → y ∈ R_U ∪ S_U := by
      intro x ⟨hxU, hxR⟩ y hxy
      by_cases hyU : y ∈ U
      · by_cases hyS : (Sum.inl ⟨y, hyU⟩ : U ⊕ Fin 4) ∈ (S : Set (U ⊕ Fin 4))
        · exact Or.inr ⟨hyU, hyS⟩
        · exact Or.inl ⟨hyU, hR_step hxR hxy hyS⟩
      · exfalso
        have hyC3 : y ∈ BrickWall.boxCycle W (B 3) := by
          by_contra hnot
          obtain ⟨px, hpx⟩ := hxU
          refine hyU ⟨px.concat hxy, fun z hz ↦ ?_⟩
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with h | rfl
          · exact hpx z h
          · exact hnot
        have hySide : ∃ s : Fin 4, y ∈ BrickWall.boxSide W (B 3) s := by
          rcases hyC3 with ((h | h) | h) | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
        obtain ⟨sy, hsy⟩ := hySide
        by_cases hSinr : ∃ s₁ : Fin 4, (Sum.inr s₁ : U ⊕ Fin 4) ∈ (S : Set (U ⊕ Fin 4))
        · obtain ⟨s₁, hs₁⟩ := hSinr
          -- `S_U` has size `≤ 2`, and some `s₀ : Fin 4` is outside `S`.
          have hSU_le2 : S_U.encard ≤ 2 := by
            let f : S_U → {q : U ⊕ Fin 4 // q ∈ (S : Set (U ⊕ Fin 4)) \ {Sum.inr s₁}} :=
              fun a ↦ ⟨Sum.inl ⟨a.1, a.2.choose⟩, a.2.choose_spec, by simp⟩
            have hfinj : Function.Injective (fun a : S_U ↦ (f a).1) := by
              rintro ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ heq
              dsimp only [f] at heq
              injection heq with hU
              exact Subtype.ext (congrArg (Subtype.val : U → V) hU)
            have hsub : Set.range (fun a : S_U ↦ (f a).1) ⊆
                (S : Set (U ⊕ Fin 4)) \ {Sum.inr s₁} := by
              rintro _ ⟨a, rfl⟩; exact (f a).2
            have hSdiff : ((S : Set (U ⊕ Fin 4)) \ {Sum.inr s₁}).encard ≤ 2 := by
              let E : Finset (U ⊕ Fin 4) := S.erase (Sum.inr s₁)
              have hcard_er : (E : Set (U ⊕ Fin 4)).encard ≤ 2 := by
                rw [Set.encard_coe_eq_coe_finsetCard]
                have h1 : E.card = S.card - 1 := Finset.card_erase_of_mem (Finset.mem_coe.mp hs₁)
                have h2 : E.card ≤ 2 := by omega
                exact_mod_cast h2
              rwa [Finset.coe_erase] at hcard_er
            calc S_U.encard
              _ = (Set.range (Subtype.val : S_U → V)).encard := by rw [Subtype.range_val]
              _ = ENat.card S_U := Subtype.val_injective.encard_range
              _ = (Set.range (fun a : S_U ↦ (f a).1)).encard := hfinj.encard_range.symm
              _ ≤ ((S : Set (U ⊕ Fin 4)) \ {Sum.inr s₁}).encard := Set.encard_le_encard hsub
              _ ≤ 2 := hSdiff
          have hs₀_ex :
              ∃ s₀ : Fin 4, (Sum.inr s₀ : U ⊕ Fin 4) ∉ (S : Set (U ⊕ Fin 4)) := by
            by_contra hall; push Not at hall
            have hsub : (Finset.univ.image (Sum.inr : Fin 4 → U ⊕ Fin 4)) ⊆ S := by
              intro q hq; obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hq
              exact Finset.mem_coe.mp (hall s)
            have h4 : 4 ≤ S.card := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
                Fintype.card_fin] at h1
              exact h1
            omega
          obtain ⟨s₀, hs₀⟩ := hs₀_ex
          -- One of the 3 disjoint inner cycles `B 0, B 1, B 2` misses `S_U`.
          have hi_ex : ∃ i : Fin 3, Disjoint (BrickWall.boxCycle W (B i.castSucc)) S_U := by
            by_contra hall; push Not at hall
            let g : Fin 3 → V := fun i ↦ (Set.not_disjoint_iff_nonempty_inter.mp (hall i)).some
            have hg_mem : ∀ i, g i ∈ BrickWall.boxCycle W (B i.castSucc) ∧ g i ∈ S_U :=
              fun i ↦ (Set.not_disjoint_iff_nonempty_inter.mp (hall i)).some_mem
            have hg_inj : Function.Injective g := by
              intro i j heq; by_contra hij
              rcases lt_or_gt_of_ne hij with hlt | hlt
              · have hle : t j.castSucc ≤ t 3 :=
                  ht_mono.monotone (show j.castSucc ≤ (3 : Fin 4) from Fin.le_last _)
                have hdj := BrickWall.boxCycle_centered_disjoint W xc yc
                  (by have := ht3 i.castSucc; omega) (by have := ht3 j.castSucc; omega)
                  (ht_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt))
                  (by omega) (by omega)
                exact Set.disjoint_left.mp hdj (hg_mem i).1 (heq ▸ (hg_mem j).1)
              · have hle : t i.castSucc ≤ t 3 :=
                  ht_mono.monotone (show i.castSucc ≤ (3 : Fin 4) from Fin.le_last _)
                have hdj := BrickWall.boxCycle_centered_disjoint W xc yc
                  (by have := ht3 j.castSucc; omega) (by have := ht3 i.castSucc; omega)
                  (ht_mono (Fin.castSucc_lt_castSucc_iff.mpr hlt))
                  (by omega) (by omega)
                exact Set.disjoint_left.mp hdj (hg_mem j).1 (heq.symm ▸ (hg_mem i).1)
            have h3 : (3 : ENat) ≤ S_U.encard := by
              calc (3 : ENat) = ENat.card (Fin 3) := by simp
                _ = (Set.range g).encard := hg_inj.encard_range.symm
                _ ≤ S_U.encard :=
                    Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact (hg_mem i).2)
            exact not_lt_of_ge hSU_le2 (lt_of_lt_of_le (by decide : (2 : ENat) < 3) h3)
          obtain ⟨i₀, hi₀_disj⟩ := hi_ex
          -- Three radial paths from `B i₀` to `boxSide (B 3) s₀`; one misses `S_U`.
          have hi₀_lt : t i₀.castSucc < t 3 :=
            ht_mono (show i₀.castSucc < (3 : Fin 4) from Fin.castSucc_lt_last i₀)
          obtain ⟨ra, rb, rP, hra, hrb, hrint, hrdisj⟩ :=
            BrickWall.exists_three_radial_paths W xc yc
              (by have := ht3 i₀.castSucc; omega) hi₀_lt hy hoct s₀
          have hj_ex : ∃ j : Fin 3, ∀ z ∈ (rP j).support, z ∉ S_U := by
            by_contra hall; push Not at hall
            let g : Fin 3 → V := fun j ↦ (hall j).choose
            have hg : ∀ j, g j ∈ (rP j).support ∧ g j ∈ S_U :=
              fun j ↦ (hall j).choose_spec
            have hg_inj : Function.Injective g := by
              intro j₁ j₂ heq; by_contra hne
              exact List.disjoint_left.mp (hrdisj hne) (hg j₁).1 (heq ▸ (hg j₂).1)
            have h3 : (3 : ENat) ≤ S_U.encard := by
              calc (3 : ENat) = ENat.card (Fin 3) := by simp
                _ = (Set.range g).encard := hg_inj.encard_range.symm
                _ ≤ S_U.encard := Set.encard_le_encard (by rintro _ ⟨j, rfl⟩; exact (hg j).2)
            exact not_lt_of_ge hSU_le2 (lt_of_lt_of_le (by decide : (2 : ENat) < 3) h3)
          obtain ⟨j₀, hj₀⟩ := hj_ex
          -- Show `BrickWall.boxCycle W (B i₀.castSucc)` is completely disjoint from `R_U`.
          have hCi₀_sub_I3 :
              BrickWall.boxCycle W (B i₀.castSucc) ⊆ BrickWall.boxInt W (B 3) :=
            BrickWall.boxCycle_centered_subset_boxInt W xc yc
              (by have := ht3 i₀.castSucc; omega) (by have := ht3 3; omega)
              hi₀_lt hy hoct
          have hCi₀_disj_RU : Disjoint (BrickWall.boxCycle W (B i₀.castSucc)) R_U := by
            rw [Set.disjoint_left]
            intro z₀ hz₀C hz₀R
            obtain ⟨qc⟩ :=
              BrickWall.boxCycle_connected W (B i₀.castSucc) ⟨z₀, hz₀C⟩ ⟨ra j₀, hra j₀⟩
            let ιC : G.induce (BrickWall.boxCycle W (B i₀.castSucc)) →g G :=
              { toFun := Subtype.val, map_rel' := id }
            have hraj₀_RU : ra j₀ ∈ R_U := by
              refine hR_walk_G (qc.map ιC) hz₀R fun z hz ↦ ?_
              rw [Walk.support_map, List.mem_map] at hz
              obtain ⟨z', -, rfl⟩ := hz
              exact ⟨hboxInt3_sub_U (hCi₀_sub_I3 z'.2), Set.disjoint_left.mp hi₀_disj z'.2⟩
            have hne_ab : ra j₀ ≠ rb j₀ := fun heq ↦
              Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W (B 3))
                (hCi₀_sub_I3 (hra j₀))
                (BrickWall.boxSide_subset_boxCycle W (B 3) s₀ (heq ▸ hrb j₀))
            obtain ⟨bprev, hadj_b, rprev, hrrev⟩ :=
              walk_cons_of_ne (rP j₀).toPath.1.reverse hne_ab.symm
            have hnd := (rP j₀).toPath.2.reverse.support_nodup
            rw [hrrev, Walk.support_cons, List.nodup_cons] at hnd
            have hbprev_RU : bprev ∈ R_U := by
              refine hR_walk_G rprev.reverse hraj₀_RU fun z hz ↦ ?_
              rw [Walk.support_reverse, List.mem_reverse] at hz
              have hzne : z ≠ rb j₀ := fun h ↦ hnd.1 (h ▸ hz)
              have hzsup : z ∈ (rP j₀).support := by
                have h1 : z ∈ (rP j₀).toPath.1.reverse.support := by
                  rw [hrrev]; exact List.mem_cons_of_mem _ hz
                rw [Walk.support_reverse, List.mem_reverse] at h1
                exact Walk.support_toPath_subset_support (rP j₀) h1
              exact ⟨hboxInt3_sub_U ((hrint j₀ z hzsup).resolve_left hzne), hj₀ z hzsup⟩
            obtain ⟨hbpU, hbpR⟩ := hbprev_RU
            have hadj_H : H.Adj (Sum.inl ⟨bprev, hbpU⟩) (Sum.inr s₀) :=
              ⟨rb j₀, hrb j₀, hadj_b.symm⟩
            exact hR_disj_inr s₀ (hR_step hbpR hadj_H hs₀)
          -- Lift `x`'s walk in `H \ S` from `uq` or `wq` to a walk in `G` staying in `R_U`.
          have hlift_R : ∀ {a : U ⊕ Fin 4} (p : H.Walk a (Sum.inl ⟨x, hxU⟩)),
              a = uq ∨ a = wq → (∀ z ∈ p.support, z ∉ (S : Set (U ⊕ Fin 4))) →
              ∃ pG : G.Walk v x,
                ∀ z ∈ pG.support, z ∉ BrickWall.boxCycle W (B i₀.castSucc) := by
            intro a p ha hp
            have hall_inl : ∀ z ∈ p.support, ∃ t : U, z = Sum.inl t ∧ t.1 ∈ R_U := by
              intro z hz
              have hzR : z ∈ R := by
                refine ⟨hp z hz, ?_⟩
                rcases ha with rfl | rfl
                · exact Or.inl ⟨p.takeUntil z hz, fun q hq ↦
                    hp q (Walk.support_takeUntil_subset_support p hz hq)⟩
                · exact Or.inr ⟨p.takeUntil z hz, fun q hq ↦
                    hp q (Walk.support_takeUntil_subset_support p hz hq)⟩
              cases z with
              | inl t => exact ⟨t, rfl, ⟨t.2, hzR⟩⟩
              | inr s => exact (hR_disj_inr s hzR).elim
            rcases ha with rfl | rfl
            · obtain ⟨qG, hqG⟩ := liftInlQuotWalk W (B 3) U p
                (fun z hz ↦ let ⟨t, ht, _⟩ := hall_inl z hz; ⟨t, ht⟩)
                ⟨u, huU⟩ ⟨x, hxU⟩ rfl rfl
              refine ⟨pu.append qG, fun z hz ↦ ?_⟩
              rw [Walk.mem_support_append_iff] at hz
              rcases hz with hz1 | hz2
              · exact hpu i₀.castSucc z hz1
              · obtain ⟨t, rfl, ht⟩ := hqG z hz2
                obtain ⟨t', ht', ht'R⟩ := hall_inl _ ht
                have := Sum.inl.inj ht'; subst this
                exact Set.disjoint_right.mp hCi₀_disj_RU ht'R
            · obtain ⟨qG, hqG⟩ := liftInlQuotWalk W (B 3) U p
                (fun z hz ↦ let ⟨t, ht, _⟩ := hall_inl z hz; ⟨t, ht⟩)
                ⟨w, hwU⟩ ⟨x, hxU⟩ rfl rfl
              refine ⟨pw.append qG, fun z hz ↦ ?_⟩
              rw [Walk.mem_support_append_iff] at hz
              rcases hz with hz1 | hz2
              · exact hpw i₀.castSucc z hz1
              · obtain ⟨t, rfl, ht⟩ := hqG z hz2
                obtain ⟨t', ht', ht'R⟩ := hall_inl _ ht
                have := Sum.inl.inj ht'; subst this
                exact Set.disjoint_right.mp hCi₀_disj_RU ht'R
          obtain ⟨pG, hpG⟩ : ∃ pG : G.Walk v x,
              ∀ z ∈ pG.support, z ∉ BrickWall.boxCycle W (B i₀.castSucc) := by
            rcases hxR.2 with ⟨p, hp⟩ | ⟨p, hp⟩
            · exact hlift_R p (Or.inl rfl) hp
            · exact hlift_R p (Or.inr rfl) hp
          obtain ⟨z, hzsup, hzC⟩ := hsep_inner i₀ y hyC3 (pG.concat hxy)
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzsup
          rcases hzsup with hz1 | rfl
          · exact hpG z hz1 hzC
          · exact Set.disjoint_left.mp
              (BrickWall.boxCycle_centered_disjoint W xc yc
                (by have := ht3 i₀.castSucc; omega) (by have := ht3 3; omega)
                hi₀_lt hy hoct) hzC hyC3
        · push Not at hSinr
          have hadj_H : H.Adj (Sum.inl ⟨x, hxU⟩) (Sum.inr sy) := ⟨y, hsy, hxy⟩
          exact hR_disj_inr sy (hR_step hxR hadj_H (hSinr sy))
    -- Build the `≤ 3`-separation `(R_U ∪ S_U, R_Uᶜ)` of `G` and contradict `hq4c`.
    let AG : Set V := R_U ∪ S_U
    let BG : Set V := R_Uᶜ
    have hsepG : G.IsSeparation AG BG := by
      refine ⟨?_, fun x hx y hy hxy ↦ ?_⟩
      · ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, AG, BG]; tauto
      · have hxR : x ∈ R_U := by
          rcases hx.1 with h | h
          · exact h
          · exact (hx.2 (fun hx' ↦ hx'.2.1 (by
              obtain ⟨hxU, hxS⟩ := h
              have : (⟨x, hx'.1⟩ : U) = ⟨x, hxU⟩ := rfl
              exact hxS))).elim
        exact hy.2 (hRU_closed x hxR y hxy)
    have hAGBG : AG ∩ BG = S_U := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, AG, BG]
      constructor
      · rintro ⟨hR | hS, hnotR⟩
        · exact (hnotR hR).elim
        · exact hS
      · intro hS
        refine ⟨Or.inr hS, fun hR ↦ ?_⟩
        obtain ⟨hzU, hzS⟩ := hS
        exact hR.2.1 hzS
    have hSU_card : (AG ∩ BG).encard ≤ 3 := by
      rw [hAGBG]
      let f : S_U → (S : Set (U ⊕ Fin 4)) :=
        fun a ↦ ⟨Sum.inl ⟨a.1, a.2.choose⟩, a.2.choose_spec⟩
      have hfinj : Function.Injective (fun a : S_U ↦ (f a).1) := by
        rintro ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ heq
        dsimp only [f] at heq
        injection heq with hU
        exact Subtype.ext (congrArg (Subtype.val : U → V) hU)
      calc S_U.encard
        _ = (Set.range (Subtype.val : S_U → V)).encard := by rw [Subtype.range_val]
        _ = ENat.card S_U := Subtype.val_injective.encard_range
        _ = (Set.range (fun a : S_U ↦ (f a).1)).encard := hfinj.encard_range.symm
        _ ≤ (S : Set (U ⊕ Fin 4)).encard :=
            Set.encard_le_encard (by rintro _ ⟨a, rfl⟩; exact (f a).2)
        _ = S.card := Set.encard_coe_eq_coe_finsetCard S
        _ ≤ 3 := Nat.cast_le.mpr hScard
    rcases hq4c.2 hsepG hSU_card with hAsub | hBsub
    · have hu_RU : u ∈ R_U := ⟨huU, huS, Or.inl ⟨.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩⟩
      have hw_RU : w ∈ R_U := ⟨hwU, hwS, Or.inr ⟨.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; rwa [hz]⟩⟩
      have hu_diff : u ∈ AG \ BG := ⟨Or.inl hu_RU, fun h ↦ h hu_RU⟩
      have hw_diff : w ∈ AG \ BG := ⟨Or.inl hw_RU, fun h ↦ h hw_RU⟩
      exact huw (hAsub hu_diff hw_diff)
    · have hC3_sub : BrickWall.boxCycle W (B 3) ⊆ BG \ AG := by
        intro z hz
        have hznotU : z ∉ U := fun ⟨p, hp⟩ ↦ hp z p.end_mem_support hz
        refine ⟨fun hR ↦ hznotU hR.1, ?_⟩
        rintro (hR | hS)
        · exact hznotU hR.1
        · exact hznotU hS.1
      have h5_le : (5 : ENat) ≤ (BrickWall.boxCycle W (B 3)).encard := by
        have hsub := BrickWall.sub_le_encard_boxCycle W (B 3)
        have h5nat : (5 : ENat) ≤ (((B 3).xR - (B 3).xL : ℕ) : ENat) := Nat.cast_le.mpr (by
          simp only [B, BoxSpec.centered_xL, BoxSpec.centered_xR]
          have := ht3 3; omega)
        exact le_trans h5nat hsub
      have h5 : (5 : ENat) ≤ (BG \ AG).encard :=
        le_trans h5_le (Set.encard_le_encard hC3_sub)
      have h1 : (BG \ AG).encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hBsub
      exact not_lt_of_ge h1 (lt_of_lt_of_le (by decide : (1 : ENat) < 5) h5)

/-- **Local Box Dichotomy**: For any center `(xc, yc)` with room for `M₀ + 7` concentric rings on
`W : BrickWall G` and any set `Used` disjoint from `W.octVerts`, some ring `3 ≤ t ≤ M₀ + 7`
admits either a clean box crossing (`HasBoxCross`), a clean exterior jump (`HasBoxJump`), or a
clean walk to a neighbor of `Used` (`HasBoxToUsed`). -/
theorem BrickWall.exists_boxCross_or_boxJump (W : BrickWall G)
    {Used : Set V} (hUsed : Disjoint Used W.octVerts)
    (hq4c : G.IsQuasiFourConnected)
    {R₀ M₀ : ℕ}
    (hball : ∀ v : V, (walkBall G v R₀).Finite ∧ (walkBall G v R₀).encard ≤ M₀ ∧
      ∃ S ⊆ walkBall G v R₀, S.Finite ∧ ¬ (G.induce S).IsWagnerPlanar)
    {xc yc : ℕ} (hy : M₀ + 7 ≤ yc) (hoct : yc + (M₀ + 7) < xc - (M₀ + 7)) :
    ∃ (t : ℕ) (ht : 3 ≤ t) (htmax : t ≤ M₀ + 7),
      let B := BoxSpec.centered xc yc t (by omega) (by omega) (by omega)
      W.HasBoxCross Used B ∨ W.HasBoxJump Used B ∨ W.HasBoxToUsed Used B := by
  classical
  set v : V := (W.ray yc).1 (W.uUp xc yc)
  obtain ⟨_, hball_card, S_v, hSv_sub, hSv_fin, hSv_np⟩ := hball v
  let B_all : Fin (M₀ + 5) → BoxSpec := fun i ↦
    BoxSpec.centered xc yc (3 + i.1) (by omega) (by omega) (by omega)
  have hC_disj : Pairwise fun i j : Fin (M₀ + 5) ↦
      Disjoint (BrickWall.boxCycle W (B_all i)) (BrickWall.boxCycle W (B_all j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact BrickWall.boxCycle_centered_disjoint W xc yc (by omega) (by omega)
        (Nat.add_lt_add_left hlt 3) (by have := j.2; omega) (by have := j.2; omega)
    · exact (BrickWall.boxCycle_centered_disjoint W xc yc (by omega) (by omega)
        (Nat.add_lt_add_left hlt 3) (by have := i.2; omega) (by have := i.2; omega)).symm
  obtain ⟨r, hr_mono, hr_disj⟩ := exists_four_disjoint_radii
    (fun i ↦ BrickWall.boxCycle W (B_all i)) hC_disj hball_card
  set t : Fin 4 → ℕ := fun k ↦ 3 + (r k).1
  have ht3 : ∀ k, 3 ≤ t k := fun k ↦ by dsimp [t]; omega
  have htmax : ∀ k, t k ≤ M₀ + 7 := fun k ↦ by dsimp [t]; have := (r k).2; omega
  have ht_mono : StrictMono t := fun a b hab ↦ by
    dsimp [t]; have := hr_mono hab; exact Nat.add_lt_add_left this 3
  set B : Fin 4 → BoxSpec := fun k ↦
    BoxSpec.centered xc yc (t k) (by have := ht3 k; omega)
      (by have := htmax k; omega) (by have := htmax k; omega)
  have hv_int : ∀ k, v ∈ BrickWall.boxInt W (B k) := fun k ↦
    BrickWall.node_subset_boxInt W (B k)
      (by simp only [B, BoxSpec.centered_xL]; have := ht3 k; omega)
      (by simp only [B, BoxSpec.centered_xR]; have := ht3 k; omega)
      (by simp only [B, BoxSpec.centered_yB]; have := ht3 k; omega)
      (by simp only [B, BoxSpec.centered_yT]; have := ht3 k; omega)
      ⟨W.uUp xc yc, W.uUp_mem_window _ _, rfl⟩
  set U : Set V := {x | ∃ p : G.Walk v x, ∀ z ∈ p.support, z ∉ BrickWall.boxCycle W (B 3)}
  -- Check (Q-SEP)(1): `U` disjoint from `boxExt (B 3) ∪ Used`.
  by_cases hU_esc : ∃ x ∈ U, x ∈ BrickWall.boxExt W (B 3) ∨ x ∈ Used
  · obtain ⟨x, ⟨p, hp⟩, hx_targ⟩ := hU_esc
    refine ⟨t 3, ht3 3, htmax 3, ?_⟩
    rcases hasJumpOrToUsed_of_walk W (B 3) hUsed (hv_int 3) hx_targ p hp with hJ | hU
    · exact Or.inr (Or.inl hJ)
    · exact Or.inr (Or.inr hU)
  push Not at hU_esc
  have hU_disj_E : Disjoint U (BrickWall.boxExt W (B 3)) :=
    Set.disjoint_left.mpr fun x hx hE ↦ (hU_esc x hx).1 hE
  have hU_disj_Used : Disjoint U Used :=
    Set.disjoint_left.mpr fun x hx hU ↦ (hU_esc x hx).2 hU
  have hU_disj_C : Disjoint U (BrickWall.boxCycle W (B 3)) :=
    Set.disjoint_left.mpr fun x ⟨p, hp⟩ hC ↦ hp x p.end_mem_support hC
  -- Check (Q-SEP)(2): no walk from `v` to `boxCycle (B 3)` avoids `boxCycle (B i)`.
  by_cases hInner_esc : ∃ (i : Fin 3) (w : V), w ∈ BrickWall.boxCycle W (B 3) ∧
      ∃ p : G.Walk v w, ∀ z ∈ p.support, z ∉ BrickWall.boxCycle W (B i.castSucc)
  · obtain ⟨i₀, w, hwC3, p, hp⟩ := hInner_esc
    have hw_ext : w ∈ BrickWall.boxExt W (B i₀.castSucc) := by
      refine ⟨BrickWall.boxCycle_subset_octVerts W (B 3) hwC3, ?_⟩
      rintro (hI | hC)
      · have hi₀_lt : t i₀.castSucc < t 3 :=
          ht_mono (show i₀.castSucc < (3 : Fin 4) from Fin.castSucc_lt_last i₀)
        have hIsub : BrickWall.boxInt W (B i₀.castSucc) ⊆ BrickWall.boxInt W (B 3) :=
          BrickWall.boxInt_centered_mono W xc yc
            (by have := ht3 i₀.castSucc; omega) (by have := ht3 3; omega)
            (le_of_lt hi₀_lt)
            (by have := htmax 3; omega) (by have := htmax 3; omega)
        exact Set.disjoint_left.mp (BrickWall.boxInt_disjoint_boxCycle W (B 3)) (hIsub hI) hwC3
      · have hi₀_lt : t i₀.castSucc < t 3 :=
          ht_mono (show i₀.castSucc < (3 : Fin 4) from Fin.castSucc_lt_last i₀)
        exact Set.disjoint_left.mp
          (BrickWall.boxCycle_centered_disjoint W xc yc
            (by have := ht3 i₀.castSucc; omega) (by have := ht3 3; omega)
            hi₀_lt
            (by have := htmax 3; omega) (by have := htmax 3; omega)) hC hwC3
    refine ⟨t i₀.castSucc, ht3 i₀.castSucc, htmax i₀.castSucc, ?_⟩
    rcases hasJumpOrToUsed_of_walk W (B i₀.castSucc) hUsed (hv_int i₀.castSucc)
        (Or.inl hw_ext) p hp with hJ | hU
    · exact Or.inr (Or.inl hJ)
    · exact Or.inr (Or.inr hU)
  push Not at hInner_esc
  -- Both (Q-SEP)(1) and (Q-SEP)(2) hold → produce `HasBoxCross Used (B 3)`!
  refine ⟨t 3, ht3 3, htmax 3, Or.inl ?_⟩
  set H : SimpleGraph (U ⊕ Fin 4) := boxQuotGraph W (B 3) U
  have hwalk_ball : ∀ x ∈ S_v, ∃ p : G.Walk v x, ∀ k : Fin 4, ∀ z ∈ p.support,
      z ∉ BrickWall.boxCycle W (B k) := by
    intro x hx
    obtain ⟨p, hp⟩ := hSv_sub hx
    refine ⟨p, fun k z hz hC ↦ ?_⟩
    have hzball : z ∈ walkBall G v R₀ :=
      ⟨p.takeUntil z hz, le_trans (Walk.length_takeUntil_le_length p hz) hp⟩
    exact Set.disjoint_left.mp (hr_disj k) hC hzball
  have hSv_U : S_v ⊆ U := fun x hx ↦
    let ⟨p, hp⟩ := hwalk_ball x hx; ⟨p, hp 3⟩
  -- For every ordered pair of distinct vertices in `S_v`, pick the 4 disjoint paths in `H`.
  let Ppair := {p : S_v × S_v // p.1.1 ≠ p.2.1}
  have hPpair_ex : ∀ q : Ppair,
      ∃ (a b : Fin 4 → U ⊕ Fin 4) (P : ∀ i : Fin 4, H.Walk (a i) (b i)),
        (∀ i, a i ∈ (H.neighborSet (Sum.inl ⟨q.1.1.1, hSv_U q.1.1.2⟩) ∪
          H.neighborSet (Sum.inl ⟨q.1.2.1, hSv_U q.1.2.2⟩)) \
          ({Sum.inl ⟨q.1.1.1, hSv_U q.1.1.2⟩,
            Sum.inl ⟨q.1.2.1, hSv_U q.1.2.2⟩} : Set (U ⊕ Fin 4))) ∧
        (∀ i, b i ∈ Set.range Sum.inr) ∧
        (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ z ∈ (P i).support,
          z ≠ Sum.inl ⟨q.1.1.1, hSv_U q.1.1.2⟩ ∧
          z ≠ Sum.inl ⟨q.1.2.1, hSv_U q.1.2.2⟩) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
    intro q
    obtain ⟨pu, hpu⟩ := hwalk_ball q.1.1.1 q.1.1.2
    obtain ⟨pw, hpw⟩ := hwalk_ball q.1.2.1 q.1.2.2
    exact exists_four_paths_in_boxQuot W hq4c ht3 ht_mono
      (by have := htmax 3; omega) (by have := htmax 3; omega)
      (fun i w hw p ↦ hInner_esc i w hw p) q.2 pu pw hpu hpw
  let V_fin : Set (U ⊕ Fin 4) :=
    Set.range Sum.inr ∪
    (⋃ x : S_v, {Sum.inl ⟨x.1, hSv_U x.2⟩}) ∪
    (⋃ q : Ppair, ⋃ i : Fin 4,
      {z | z ∈ ((hPpair_ex q).choose_spec.choose_spec.choose i).support})
  have hSv_fin_type : Finite S_v := hSv_fin.to_subtype
  have hPpair_fin : Finite Ppair := Subtype.finite
  have hVfin : V_fin.Finite := by
    refine ((Set.finite_range _).union
      (Set.finite_iUnion fun _ ↦ Set.finite_singleton _)).union ?_
    exact Set.finite_iUnion fun q ↦ Set.finite_iUnion fun i ↦
      ((hPpair_ex q).choose_spec.choose_spec.choose i).support.finite_toSet
  have hVfin_type : Finite V_fin := hVfin.to_subtype
  let C_fin : Fin 4 → V_fin := fun s ↦ ⟨Sum.inr s, Or.inl (Or.inl ⟨s, rfl⟩)⟩
  have hC_inj : Function.Injective C_fin := fun a b h ↦
    Sum.inr.inj (congrArg Subtype.val h)
  have hC_adj : ∀ s : Fin 4, (H.induce V_fin).Adj (C_fin s) (C_fin (finRotate 4 s)) :=
    fun _ ↦ Or.inl rfl
  rcases exists_cross_or_flatDecomp (H.induce V_fin) (by decide : 3 ≤ 4) hC_inj hC_adj with
    hcross_fin | hfd
  · -- Lift cross from `H.induce V_fin` to `H`, then to `W.HasBoxCross Used (B 3)`.
    have hcross : HasCross H Sum.inr := by
      obtain ⟨a, b, c, d, hord, p₁, p₂, hdisj⟩ := hcross_fin
      let ι : H.induce V_fin →g H := { toFun := Subtype.val, map_rel' := id }
      refine ⟨a, b, c, d, hord, p₁.map ι, p₂.map ι, fun z hz1 hz2 ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hz1 hz2
      obtain ⟨x₁, hx₁, rfl⟩ := hz1
      obtain ⟨x₂, hx₂, heq⟩ := hz2
      exact hdisj hx₁ (Subtype.ext heq.symm ▸ hx₂)
    exact hasBoxCross_of_hasCross W (B 3) hU_disj_C hU_disj_E hU_disj_Used hcross
  · -- Contradict `hSv_np` via `isWagnerPlanar_induce_of_flatDecomp_subsingleton_inter`.
    exfalso
    obtain ⟨fd⟩ := hfd
    let S_H : Set V_fin := {x : V_fin | ∃ u : S_v, x.1 = Sum.inl ⟨u.1, hSv_U u.2⟩}
    have hsub : ∀ j : Fin fd.r, (fd.flap j ∩ S_H).Subsingleton := by
      intro j x₁ hx₁ x₂ hx₂
      by_contra hne
      obtain ⟨u₁, hu₁⟩ := hx₁.2
      obtain ⟨u₂, hu₂⟩ := hx₂.2
      have hu_ne : u₁.1 ≠ u₂.1 := fun h ↦ by
        apply hne; apply Subtype.ext; rw [hu₁, hu₂]
        exact congrArg Sum.inl (Subtype.ext h)
      let q : Ppair := ⟨(u₁, u₂), hu_ne⟩
      have hspec := (hPpair_ex q).choose_spec.choose_spec.choose_spec
      set a := (hPpair_ex q).choose
      set b := (hPpair_ex q).choose_spec.choose
      set P := (hPpair_ex q).choose_spec.choose_spec.choose
      have hmemV : ∀ (i : Fin 4) z, z ∈ (P i).support → z ∈ V_fin := fun i z hz ↦
        Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨i, hz⟩⟩)
      -- Each of the 4 disjoint paths `P i` must hit `fd.Ω j`.
      have hhitΩ : ∀ i : Fin 4, ∃ y ∈ fd.Ω j, y.1.1 ∈ (P i).support := by
        intro i
        let aiV : V_fin := ⟨a i, hmemV i (a i) (P i).start_mem_support⟩
        let biV : V_fin := ⟨b i, hmemV i (b i) (P i).end_mem_support⟩
        have hai_cases : aiV ∈ fd.flap j ∨ ∃ y ∈ fd.Ω j, aiV = y.1 := by
          rcases (hspec.1 i).1 with hadj1 | hadj2
          · exact fd.hflap_adj j x₁ aiV hx₁.1
              (by change H.Adj x₁.1 (a i); rw [hu₁]; exact hadj1)
          · exact fd.hflap_adj j x₂ aiV hx₂.1
              (by change H.Adj x₂.1 (a i); rw [hu₂]; exact hadj2)
        rcases hai_cases with hai_flap | ⟨y, hyΩ, hy_eq⟩
        · have hbi_not : biV ∉ fd.flap j := by
            obtain ⟨s, hs⟩ := hspec.2.1 i
            have hbiU : biV ∈ fd.U := by
              have heq : biV = C_fin s := Subtype.ext hs.symm
              rw [heq]; exact fd.hCU s
            exact fun hf ↦ fd.hflap_sub j hf hbiU
          obtain ⟨Q, hQ_sup⟩ := exists_induce_walk (P i) (hmemV i)
            (hmemV i _ (P i).start_mem_support) (hmemV i _ (P i).end_mem_support)
          obtain ⟨y₁, y₂, hy₁F, hy₂notF, hy₂_sup, hy12, q', hq'sub, _⟩ :=
            exists_walk_before_first_mem (T := (fd.flap j)ᶜ) Q (by simpa using hai_flap) hbi_not
          have hy₁_flap : y₁ ∈ fd.flap j := by simpa using hy₁F
          have hy₂_not : y₂ ∉ fd.flap j := hy₂notF
          rcases fd.hflap_adj j y₁ y₂ hy₁_flap hy12 with hF | ⟨y, hyΩ, rfl⟩
          · exact (hy₂_not hF).elim
          · exact ⟨y, hyΩ, hQ_sup y.1 hy₂_sup⟩
        · exact ⟨y, hyΩ, hy_eq ▸ (P i).start_mem_support⟩
      let g : Fin 4 → fd.U := fun i ↦ (hhitΩ i).choose
      have hgΩ : ∀ i, g i ∈ fd.Ω j := fun i ↦ (hhitΩ i).choose_spec.1
      have hgsup : ∀ i, (g i).1.1 ∈ (P i).support := fun i ↦ (hhitΩ i).choose_spec.2
      have hg_inj : Function.Injective g := by
        intro i₁ i₂ heq; by_contra hij
        exact List.disjoint_left.mp (hspec.2.2.2.2 hij) (hgsup i₁)
          (congrArg (fun u ↦ u.1.1) heq ▸ hgsup i₂)
      have h4 : (4 : ENat) ≤ (fd.Ω j).encard := by
        calc (4 : ENat) = ENat.card (Fin 4) := by simp
          _ = (Set.range g).encard := hg_inj.encard_range.symm
          _ ≤ (fd.Ω j).encard := Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact hgΩ i)
      exact not_lt_of_ge (fd.hΩ_card j) (lt_of_lt_of_le (by decide : (3 : ENat) < 4) h4)
    have hplan_SH : ((H.induce V_fin).induce S_H).IsWagnerPlanar :=
      isWagnerPlanar_induce_of_flatDecomp_subsingleton_inter fd hsub
    let e : G.induce S_v ≃g (H.induce V_fin).induce S_H :=
      { toFun := fun x ↦ ⟨⟨Sum.inl ⟨x.1, hSv_U x.2⟩,
          Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x, rfl⟩))⟩, ⟨x, rfl⟩⟩
        invFun := fun y ↦ y.2.choose
        left_inv := fun x ↦ by
          dsimp only
          have h := (Exists.intro x rfl : ∃ u : S_v,
            (Sum.inl ⟨x.1, hSv_U x.2⟩ : U ⊕ Fin 4) = Sum.inl ⟨u.1, hSv_U u.2⟩).choose_spec
          injection h with h1
          exact Subtype.ext (congrArg (Subtype.val : U → V) h1.symm)
        right_inv := fun y ↦ Subtype.ext (Subtype.ext y.2.choose_spec.symm)
        map_rel_iff' := by intro a b; exact Iff.rfl }
    exact hSv_np (e.isWagnerPlanar_iff.mpr hplan_SH)

end BoxDichotomy

end SimpleGraph
