module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# The Star-Comb Lemma and Ray Adherence

Under standard Lean axioms, this module develops combs, subdivided stars, ray adherence to
vertex subsets, and Diestel's star-comb lemma for arbitrary connected simple graphs.

## Main declarations

* `SimpleGraph.Comb`, `SimpleGraph.Comb.injective_tip`, `SimpleGraph.Comb.infinite_range_tip`,
  `SimpleGraph.isEmpty_comb_of_finite`: combs (rays with pairwise disjoint teeth) and basic API.
* `SimpleGraph.StarSubdiv`, `SimpleGraph.StarSubdiv.injective_tip`,
  `SimpleGraph.StarSubdiv.infinite_range_tip`,
  `SimpleGraph.StarSubdiv.infinite_neighborSet_center`,
  `SimpleGraph.isEmpty_starSubdiv_of_finite`: subdivided infinite stars and basic API.
* `SimpleGraph.Ray.AdheresTo`, `SimpleGraph.Ray.adheresTo_def`, `SimpleGraph.Ray.adheresTo_iff`,
  `SimpleGraph.Ray.adheresTo_mono`, `SimpleGraph.Ray.adheresTo_iff_forall_endComponent_nonempty`,
  `SimpleGraph.Ray.adheresTo_of_rayEquiv`, `SimpleGraph.Ray.adheresTo_iff_of_rayEquiv`:
  adherence of a ray to a vertex subset and its invariance under end-equivalence.
* `SimpleGraph.Connected.exists_comb_or_starSubdiv`: the star-comb lemma for any infinite subset
  of a connected simple graph.
* `SimpleGraph.exists_comb_natRayGraph`, `SimpleGraph.exists_starSubdiv_optionStarGraph`,
  `SimpleGraph.isEmpty_comb_optionStarGraph`, `SimpleGraph.isEmpty_starSubdiv_natRayGraph`:
  concrete positive and negative witnesses.
-/

public section

namespace SimpleGraph

/-! ### 1. Combs and Subdivided Stars -/

section CombAndStar

variable {V : Type*}

/-- A *comb* in a simple graph `G` consists of a ray `spine` together with infinitely many
pairwise vertex-disjoint finite paths (`tooth n`) attached at strictly increasing indices
`anchorIdx n` along the spine and meeting the spine only at their anchor vertex. -/
structure Comb (G : SimpleGraph V) where
  /-- The underlying ray forming the spine of the comb. -/
  spine : G.Ray
  /-- Strictly increasing sequence of indices along the spine where teeth attach. -/
  anchorIdx : ℕ → ℕ
  /-- Strict monotonicity of the attachment indices. -/
  strictMono_anchorIdx : StrictMono anchorIdx
  /-- The outer endpoints (tips) of the teeth. -/
  tip : ℕ → V
  /-- The finite walk forming the `n`-th tooth from its spine anchor to its tip. -/
  tooth (n : ℕ) : G.Walk (spine.1 (anchorIdx n)) (tip n)
  /-- Every tooth is a simple path. -/
  isPath_tooth : ∀ n, (tooth n).IsPath
  /-- Each tooth intersects the spine solely at its anchor vertex. -/
  tooth_inter_spine :
    ∀ n v, v ∈ (tooth n).support → v ∈ Set.range spine.1 → v = spine.1 (anchorIdx n)
  /-- Distinct teeth have pairwise vertex-disjoint supports. -/
  pairwise_disjoint_tooth :
    Pairwise fun m n ↦ Disjoint {v | v ∈ (tooth m).support} {v | v ∈ (tooth n).support}

/-- The tip map `c.tip : ℕ → V` of a comb is injective. -/
theorem Comb.injective_tip {G : SimpleGraph V} (c : G.Comb) : Function.Injective c.tip := by
  intro m n hmn
  by_contra hne
  have hm : c.tip m ∈ (c.tooth m).support := (c.tooth m).end_mem_support
  have hn : c.tip m ∈ (c.tooth n).support := by rw [hmn]; exact (c.tooth n).end_mem_support
  exact Set.disjoint_left.mp (c.pairwise_disjoint_tooth hne) hm hn

/-- The range of tips of a comb is infinite. -/
theorem Comb.infinite_range_tip {G : SimpleGraph V} (c : G.Comb) : (Set.range c.tip).Infinite :=
  Set.infinite_range_of_injective c.injective_tip

/-- No simple graph on a finite vertex type contains a comb. -/
theorem isEmpty_comb_of_finite (G : SimpleGraph V) [Finite V] : IsEmpty G.Comb :=
  ⟨fun c ↦ Set.not_infinite.mpr (Set.toFinite _) c.infinite_range_tip⟩

/-- A *subdivided infinite star* in a simple graph `G` consists of a `center` vertex together with
infinitely many nontrivial simple paths (`leg n`) from `center` to `tip n` that pairwise intersect
only at `center`. -/
structure StarSubdiv (G : SimpleGraph V) where
  /-- The center vertex of the subdivided star. -/
  center : V
  /-- The outer endpoints (leaves/tips) of the legs. -/
  tip : ℕ → V
  /-- The `n`-th leg path from `center` to `tip n`. -/
  leg (n : ℕ) : G.Walk center (tip n)
  /-- Every leg is a simple path. -/
  isPath_leg : ∀ n, (leg n).IsPath
  /-- Each tip is distinct from `center`, so every leg is nontrivial. -/
  tip_ne_center : ∀ n, tip n ≠ center
  /-- Any two distinct legs intersect exclusively at `center`. -/
  leg_inter_eq_center :
    Pairwise fun m n ↦ ∀ v, v ∈ (leg m).support → v ∈ (leg n).support → v = center

/-- The tip map `s.tip : ℕ → V` of a subdivided infinite star is injective. -/
theorem StarSubdiv.injective_tip {G : SimpleGraph V} (s : G.StarSubdiv) :
    Function.Injective s.tip := by
  intro m n hmn
  by_contra hne
  have hm : s.tip m ∈ (s.leg m).support := (s.leg m).end_mem_support
  have hn : s.tip m ∈ (s.leg n).support := by rw [hmn]; exact (s.leg n).end_mem_support
  exact s.tip_ne_center m (s.leg_inter_eq_center hne _ hm hn)

/-- The range of tips of a subdivided infinite star is infinite. -/
theorem StarSubdiv.infinite_range_tip {G : SimpleGraph V} (s : G.StarSubdiv) :
    (Set.range s.tip).Infinite :=
  Set.infinite_range_of_injective s.injective_tip

/-- The center of a subdivided infinite star has infinitely many neighbors in `G`. -/
theorem StarSubdiv.infinite_neighborSet_center {G : SimpleGraph V} (s : G.StarSubdiv) :
    (G.neighborSet s.center).Infinite := by
  let nbr : ℕ → V := fun n ↦ (s.leg n).snd
  have hnbr_adj : ∀ n, G.Adj s.center (nbr n) := fun n ↦
    (s.leg n).adj_snd (Walk.not_nil_of_ne (s.tip_ne_center n).symm)
  have hnbr_inj : Function.Injective nbr := fun m n hmn ↦ by
    by_contra hne
    have hm : nbr m ∈ (s.leg m).support := (s.leg m).getVert_mem_support 1
    have hn : nbr m ∈ (s.leg n).support := by rw [hmn]; exact (s.leg n).getVert_mem_support 1
    exact (hnbr_adj m).ne (s.leg_inter_eq_center hne _ hm hn).symm
  exact (Set.infinite_range_of_injective hnbr_inj).mono (Set.range_subset_iff.mpr hnbr_adj)

/-- No simple graph on a finite vertex type contains a subdivided infinite star. -/
theorem isEmpty_starSubdiv_of_finite (G : SimpleGraph V) [Finite V] : IsEmpty G.StarSubdiv :=
  ⟨fun s ↦ Set.not_infinite.mpr (Set.toFinite _) s.infinite_range_tip⟩

end CombAndStar

/-! ### 2. Ray Adherence to Vertex Sets -/

section Adherence

variable {V : Type*}

/-- A ray `r` *adheres* to a vertex subset `U ⊆ V` if `G` contains a comb with spine `r` and all
teeth tips in `U`. -/
def Ray.AdheresTo {G : SimpleGraph V} (r : G.Ray) (U : Set V) : Prop :=
  ∃ c : G.Comb, c.spine = r ∧ ∀ n, c.tip n ∈ U

/-- Definitional expansion of `SimpleGraph.Ray.AdheresTo`. -/
lemma Ray.adheresTo_def {G : SimpleGraph V} (r : G.Ray) (U : Set V) :
    r.AdheresTo U = (∃ c : G.Comb, c.spine = r ∧ ∀ n, c.tip n ∈ U) := (rfl)

/-- Unfolding characterization of `SimpleGraph.Ray.AdheresTo`. -/
@[simp, grind =]
lemma Ray.adheresTo_iff {G : SimpleGraph V} (r : G.Ray) (U : Set V) :
    r.AdheresTo U ↔ ∃ c : G.Comb, c.spine = r ∧ ∀ n, c.tip n ∈ U := Iff.rfl

/-- Ray adherence is monotone with respect to inclusion of target vertex sets. -/
theorem Ray.adheresTo_mono {G : SimpleGraph V} {r : G.Ray} {U₁ U₂ : Set V}
    (hU : U₁ ⊆ U₂) (hr : r.AdheresTo U₁) : r.AdheresTo U₂ :=
  let ⟨c, hc, htip⟩ := hr
  ⟨c, hc, fun n ↦ hU (htip n)⟩

private lemma walk_end_mem_componentCompl {G : SimpleGraph V} {K : Set V}
    {C : G.ComponentCompl K} {u v : V} (p : G.Walk u v) (hu : u ∈ C)
    (hp : ∀ x ∈ p.support, x ∉ K) : v ∈ C := by
  induction p with
  | nil => exact hu
  | @cons a b _ hadj q ih =>
    exact ih (ComponentCompl.mem_of_adj a b hu
      (hp b (List.mem_cons_of_mem _ q.start_mem_support)) hadj)
      fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)

private lemma walk_exists_first_hit {G : SimpleGraph V} {P : V → Prop} {u v : V}
    (p : G.Walk u v) (hv : P v) :
    ∃ x : V, P x ∧ ∃ q : G.Walk u x,
      (∀ z ∈ q.support, z ∈ p.support) ∧ ∀ z ∈ q.support, P z → z = x := by
  classical
  induction p with
  | nil => exact ⟨_, hv, .nil, fun _ hz ↦ hz, fun _ hz _ ↦ by simpa using hz⟩
  | @cons a b c hadj q_tail ih =>
    by_cases ha : P a
    · exact ⟨a, ha, .nil, fun z hz ↦ by simp_all, fun _ hz _ ↦ by simpa using hz⟩
    · obtain ⟨x, hx, q, hsub, huniq⟩ := ih hv
      refine ⟨x, hx, .cons hadj q, fun z hz ↦ ?_, fun z hz hPz ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem _ (hsub z hz')
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact absurd hPz ha
        · exact huniq z hz' hPz

private structure CombStep {G : SimpleGraph V} (r : G.Ray) (U : Set V) where
  idx : ℕ
  tipV : V
  tip_mem : tipV ∈ U
  walk : G.Walk (r.1 idx) tipV
  isPath : walk.IsPath
  inter_spine : ∀ v ∈ walk.support, v ∈ Set.range r.1 → v = r.1 idx
  prevAvoid : Finset V
  disjoint_prev : ∀ v ∈ walk.support, v ∉ prevAvoid
  cumSupp : Finset V
  subset_cumSupp : ∀ v ∈ walk.support, v ∈ cumSupp
  prev_subset_cumSupp : prevAvoid ⊆ cumSupp

private lemma exists_nextCombStep {G : SimpleGraph V} {r : G.Ray} {U : Set V}
    (h : ∀ K : Finset V, (U ∩ (r.endComponent K.finite_toSet : Set V)).Nonempty)
    (minIdx : ℕ) (avoid : Finset V) :
    ∃ s : CombStep r U, minIdx ≤ s.idx ∧ s.prevAvoid = avoid := by
  classical
  let K : Finset V := avoid ∪ (Finset.range minIdx).image r.1
  obtain ⟨u, huU, hu_notK, hu_mk⟩ := h K
  obtain ⟨N, hN⟩ := r.eventually_mem_endComponent K.finite_toSet
  obtain ⟨hN_notK, hN_mk⟩ := hN N le_rfl
  obtain ⟨w'⟩ := ConnectedComponent.exact (hu_mk.trans hN_mk.symm)
  let ι : G.induce (K : Set V)ᶜ →g G := ⟨Subtype.val, fun h ↦ h⟩
  let w : G.Walk u (r.1 N) := w'.map ι
  have hw_notK : ∀ z ∈ w.support, z ∉ (K : Set V) := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨⟨z', hz'⟩, -, rfl⟩ := hz; exact hz'
  obtain ⟨_, ⟨a, rfl⟩, q, hq_sub, hq_uniq⟩ :=
    walk_exists_first_hit (P := (· ∈ Set.range r.1)) w ⟨N, rfl⟩
  let tooth : G.Walk (r.1 a) u := q.reverse.bypass
  have htooth_sub : ∀ z ∈ tooth.support, z ∈ w.support := fun z hz ↦ by
    dsimp only [tooth] at hz
    have hz1 := q.reverse.support_bypass_subset_support hz
    rw [Walk.support_reverse, List.mem_reverse] at hz1; exact hq_sub z hz1
  have ha_ge : minIdx ≤ a := by
    by_contra hlt
    exact hw_notK (r.1 a) (htooth_sub _ tooth.start_mem_support) (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))))
  have hinter : ∀ v ∈ tooth.support, v ∈ Set.range r.1 → v = r.1 a := fun v hv hvr ↦ by
    dsimp only [tooth] at hv
    have hv1 := q.reverse.support_bypass_subset_support hv
    rw [Walk.support_reverse, List.mem_reverse] at hv1; exact hq_uniq v hv1 hvr
  exact ⟨⟨a, u, huU, tooth, q.reverse.bypass_isPath, hinter, avoid,
    fun v hv hva ↦ hw_notK v (htooth_sub v hv) (Finset.mem_union_left _ hva),
    avoid ∪ tooth.support.toFinset,
    fun v hv ↦ Finset.mem_union_right _ (List.mem_toFinset.mpr hv),
    Finset.subset_union_left⟩, ha_ge, rfl⟩

/-- A ray `r` adheres to `U` iff every component `r.endComponent K` (for finite `K : Finset V`)
intersects `U`. -/
theorem Ray.adheresTo_iff_forall_endComponent_nonempty {G : SimpleGraph V} {r : G.Ray}
    {U : Set V} :
    r.AdheresTo U ↔ ∀ K : Finset V, (U ∩ (r.endComponent K.finite_toSet : Set V)).Nonempty := by
  classical
  constructor
  · rintro ⟨c, rfl, hcU⟩ K
    have hbad_fin : (⋃ v ∈ (K : Set V), {n : ℕ | v ∈ (c.tooth n).support}).Finite :=
      K.finite_toSet.biUnion fun v _ ↦ Set.Subsingleton.finite fun m hm n hn ↦ by
        by_contra hne; exact Set.disjoint_left.mp (c.pairwise_disjoint_tooth hne) hm hn
    obtain ⟨N₁, hN₁⟩ := c.spine.eventually_mem_endComponent K.finite_toSet
    obtain ⟨N₂, hN₂⟩ := hbad_fin.bddAbove
    let n := max N₁ (N₂ + 1)
    have hn_anc : c.spine.1 (c.anchorIdx n) ∈ c.spine.endComponent K.finite_toSet :=
      hN₁ (c.anchorIdx n) ((le_max_left N₁ (N₂ + 1)).trans (c.strictMono_anchorIdx.id_le n))
    have hn_avoid : ∀ v ∈ (c.tooth n).support, v ∉ (K : Set V) := fun v hv hvK ↦ by
      have hle : n ≤ N₂ := hN₂ (Set.mem_biUnion hvK hv)
      have hgt : N₂ + 1 ≤ n := le_max_right N₁ (N₂ + 1); omega
    exact ⟨c.tip n, hcU n, walk_end_mem_componentCompl (c.tooth n) hn_anc hn_avoid⟩
  · intro h
    let seq : ℕ → CombStep r U := Nat.rec (exists_nextCombStep h 0 ∅).choose
      fun _ s ↦ (exists_nextCombStep h (s.idx + 1) s.cumSupp).choose
    have hstep_idx : ∀ n, (seq n).idx < (seq (n + 1)).idx := fun n ↦
      (exists_nextCombStep h ((seq n).idx + 1) (seq n).cumSupp).choose_spec.1
    have hstep_prev : ∀ n, (seq (n + 1)).prevAvoid = (seq n).cumSupp := fun n ↦
      (exists_nextCombStep h ((seq n).idx + 1) (seq n).cumSupp).choose_spec.2
    have hlt_sub : ∀ {m n : ℕ}, m < n →
        ∀ v ∈ (seq m).walk.support, v ∈ (seq n).prevAvoid := by
      intro m n hmn; induction n with
      | zero => omega
      | succ n ih =>
        intro v hv; rw [hstep_prev n]
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
        · exact (seq m).subset_cumSupp v hv
        · exact (seq n).prev_subset_cumSupp (ih hlt v hv)
    have hdisj : Pairwise fun m n ↦
        Disjoint {v | v ∈ (seq m).walk.support} {v | v ∈ (seq n).walk.support} := by
      intro m n hne; rw [Set.disjoint_left]; intro v hvm hvn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact (seq n).disjoint_prev v hvn (hlt_sub hlt v hvm)
      · exact hne rfl
      · exact (seq m).disjoint_prev v hvm (hlt_sub hgt v hvn)
    refine ⟨⟨r, fun n ↦ (seq n).idx, strictMono_nat_of_lt_succ hstep_idx, fun n ↦ (seq n).tipV,
      fun n ↦ (seq n).walk, fun n ↦ (seq n).isPath, fun n ↦ (seq n).inter_spine, hdisj⟩, rfl,
      fun n ↦ (seq n).tip_mem⟩

/-- Adherence to `U` is preserved by ray equivalence. -/
theorem Ray.adheresTo_of_rayEquiv {G : SimpleGraph V} {r₁ r₂ : G.Ray} {U : Set V}
    (h : G.RayEquiv r₁ r₂) (hr₁ : r₁.AdheresTo U) : r₂.AdheresTo U := by
  rw [Ray.adheresTo_iff_forall_endComponent_nonempty] at hr₁ ⊢
  intro K; rw [← h K.finite_toSet]; exact hr₁ K

/-- Two end-equivalent rays adhere to the exact same vertex subsets. -/
theorem Ray.adheresTo_iff_of_rayEquiv {G : SimpleGraph V} {r₁ r₂ : G.Ray} {U : Set V}
    (h : G.RayEquiv r₁ r₂) : r₁.AdheresTo U ↔ r₂.AdheresTo U :=
  ⟨Ray.adheresTo_of_rayEquiv h, Ray.adheresTo_of_rayEquiv h.symm⟩

end Adherence

/-! ### 3. The Star-Comb Lemma -/

section StarCombLemma

variable {V : Type*}

private lemma isAncestor_of_mem_uniquePath_of_isAncestor {G : SimpleGraph V} (hG : G.IsTree)
    {o a b z : V} (hab : hG.IsAncestor o a b) (hz : z ∈ (hG.uniquePath a b).support) :
    hG.IsAncestor o a z := by
  have hzo : z ∈ (hG.uniquePath o b).support := by
    rw [← hG.uniquePath_append_of_mem_support hab]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hd_ab := hG.isAncestor_iff_dist_add_dist_eq.mp hab
  have hd_zb := hG.dist_add_dist_eq_of_mem_uniquePath_support hz
  have hd_ob := hG.dist_add_dist_eq_of_mem_uniquePath_support hzo
  rw [hG.isAncestor_iff_dist_add_dist_eq]; omega

private lemma mem_uniquePath_of_isAncestor_of_isAncestor {G : SimpleGraph V} (hG : G.IsTree)
    {o a b z : V} (hab : hG.IsAncestor o a b) (hbz : hG.IsAncestor o b z) :
    b ∈ (hG.uniquePath a z).support := by
  have hd_ab := hG.isAncestor_iff_dist_add_dist_eq.mp hab
  have hd_bz := hG.isAncestor_iff_dist_add_dist_eq.mp hbz
  have hd_az := hG.isAncestor_iff_dist_add_dist_eq.mp (hG.isAncestor_trans hab hbz)
  change hG.IsAncestor a b z
  rw [hG.isAncestor_iff_dist_add_dist_eq]; omega

private lemma starSubdiv_of_infinite_neighborSet {G T : SimpleGraph V} (hTG : T ≤ G)
    {W : Set V} (T' : SimpleGraph W) (hT'eq : T' = T.induce W) (hT' : T'.IsTree) (o' : W)
    {U : Set V} (hW_sector : ∀ w : W, ∃ u ∈ U, ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ hT'.sector o' w)
    {c : W} (hc_inf : (T'.neighborSet c).Infinite) :
    ∃ s : G.StarSubdiv, ∀ n, s.tip n ∈ U := by
  have hsub : T'.neighborSet c \ {hT'.treeParent o' c} ⊆ hT'.children o' c := by
    intro v ⟨hv_adj, hv_ne⟩
    rcases (hT'.adj_iff_isChild_or_isChild (o := o')).mp hv_adj with hc | hp
    · exact hc
    · exact False.elim (hv_ne (hT'.isAncestor_treeParent_of_isChild hp).symm)
  have : Infinite (hT'.children o' c) :=
    ((hc_inf.sdiff (Set.finite_singleton _)).mono hsub).to_subtype
  let f : ℕ → W := fun n ↦ ((Infinite.natEmbedding (hT'.children o' c)) n).1
  have hf_inj : Function.Injective f := fun _ _ hmn ↦
    (Infinite.natEmbedding (hT'.children o' c)).injective (Subtype.ext hmn)
  have hf_child : ∀ n, hT'.IsChild o' c (f n) := fun n ↦
    ((Infinite.natEmbedding (hT'.children o' c)) n).2
  let uW : ℕ → W := fun n ↦ ⟨(hW_sector (f n)).choose, (hW_sector (f n)).choose_spec.2.choose⟩
  have hu_mem : ∀ n, (uW n).1 ∈ U := fun n ↦ (hW_sector (f n)).choose_spec.1
  have hu_sec : ∀ n, uW n ∈ hT'.sector o' (f n) := fun n ↦
    (hW_sector (f n)).choose_spec.2.choose_spec
  let p' : ∀ n, T'.Walk c (uW n) := fun n ↦ hT'.uniquePath c (uW n)
  have hp'_split : ∀ n, (hT'.uniquePath c (f n)).append (hT'.uniquePath (f n) (uW n)) =
      p' n := fun n ↦ hT'.uniquePath_append_of_mem_support
    (mem_uniquePath_of_isAncestor_of_isAncestor hT' (hf_child n).isAncestor (hu_sec n))
  have hp'_mem : ∀ n x, x ∈ (p' n).support → x = c ∨ x ∈ hT'.sector o' (f n) := by
    intro n x hx; rw [← hp'_split n] at hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx1 | hx2
    · have hwalk : hT'.uniquePath c (f n) = Walk.cons (hf_child n).adj Walk.nil :=
        (hT'.uniquePath_eq_of_isPath ((hf_child n).adj.isPath_toWalk)).symm
      rw [hwalk, Walk.support_cons, Walk.support_nil] at hx1
      rcases List.mem_cons.mp hx1 with rfl | hx1'
      · exact Or.inl rfl
      · right; rw [List.mem_singleton.mp hx1']; exact hT'.self_mem_sector o' (f n)
    · right; exact isAncestor_of_mem_uniquePath_of_isAncestor hT' (hu_sec n) hx2
  let ι : T' →g G := ⟨Subtype.val, fun {a b} hadj ↦ hTG (by rw [hT'eq] at hadj; exact hadj)⟩
  let leg : ∀ n, G.Walk c.1 (uW n).1 := fun n ↦ (p' n).map ι
  have hleg_inter : Pairwise fun m n ↦
      ∀ v, v ∈ (leg m).support → v ∈ (leg n).support → v = c.1 := by
    intro m n hne v hvm hvn; rw [Walk.support_map, List.mem_map] at hvm hvn
    obtain ⟨x, hxm, rfl⟩ := hvm; obtain ⟨y, hyn, hyx⟩ := hvn
    have hxy : y = x := Subtype.val_injective hyx; rw [hxy] at hyn
    rcases hp'_mem m x hxm with rfl | hxm'
    · rfl
    · rcases hp'_mem n x hyn with rfl | hyn'
      · rfl
      · exact False.elim (Set.disjoint_left.mp
          (hT'.disjoint_sector_of_isChild_ne (hf_child m) (hf_child n) (hf_inj.ne hne))
          hxm' hyn')
  exact ⟨⟨c.1, fun n ↦ (uW n).1, leg,
    fun n ↦ (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr
      (hT'.uniquePath_isPath c (uW n)),
    fun n h ↦ hT'.notMem_sector_of_isChild (hf_child n) (Subtype.ext h ▸ hu_sec n),
    hleg_inter⟩, hu_mem⟩

private lemma ray_eventually_isChild {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (r : ℕ → V) (hr : T.IsRay r) :
    ∃ N : ℕ, ∀ n ≥ N, hT.IsChild o (r n) (r (n + 1)) := by
  have hdown : ∀ k, hT.IsChild o (r k) (r (k + 1)) →
      ∀ j ≥ k, hT.IsChild o (r j) (r (j + 1)) := by
    intro k hk j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => exact hk
    | succ d ih =>
      have ih' := ih (Nat.le_add_right k d)
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp (hr.2 (k + d + 1)) with hfwd | hback
      · exact hfwd
      · have hinj : k + d = k + d + 2 := hr.1 (ih'.unique_parent hback); omega
  by_contra hnone; push Not at hnone
  have hall : ∀ n, hT.IsChild o (r (n + 1)) (r n) := fun n ↦ by
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp (hr.2 n) with hfwd | hback
    · obtain ⟨j, hj, hjnot⟩ := hnone n; exact absurd (hdown n hfwd j hj) hjnot
    · exact hback
  have hlen : ∀ n, T.vertexLength o (r n) + n = T.vertexLength o (r 0) := fun n ↦ by
    induction n with | zero => simp | succ n ih => have h1 := (hall n).vertexLength_eq; omega
  have hcontra := hlen (T.vertexLength o (r 0) + 1); omega

private structure TreeCombStep {W : Set V} (T' : SimpleGraph W) (hT' : T'.IsTree) (o' : W)
    (r₀ : ℕ → W) (U : Set V) where
  minIdx : ℕ
  idx : ℕ
  min_le_idx : minIdx ≤ idx
  tipW : W
  tip_mem : tipW.1 ∈ U
  walk : T'.Walk (r₀ idx) tipW
  isPath : walk.IsPath
  inter_ray : ∀ v ∈ walk.support, v ∈ Set.range r₀ → v = r₀ idx
  anc_of_mem : ∀ z ∈ walk.support, hT'.IsAncestor o' (r₀ minIdx) z

private lemma exists_nextTreeCombStep {W : Set V} {T' : SimpleGraph W} (hT' : T'.IsTree)
    (o' : W) {r₀ : ℕ → W} (hr₀_child : ∀ n, hT'.IsChild o' (r₀ n) (r₀ (n + 1)))
    {U : Set V} (hW_sector : ∀ w : W, ∃ u ∈ U, ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ hT'.sector o' w)
    (M : ℕ) : ∃ s : TreeCombStep T' hT' o' r₀ U, s.minIdx = M := by
  classical
  have hr₀_len : ∀ n, T'.vertexLength o' (r₀ n) = T'.vertexLength o' (r₀ 0) + n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [(hr₀_child n).vertexLength_eq, ih]; omega
  obtain ⟨u, huU, huW, hu_sec⟩ := hW_sector (r₀ M)
  let uW : W := ⟨u, huW⟩
  let p : T'.Walk (r₀ M) uW := hT'.uniquePath (r₀ M) uW
  obtain ⟨_, ⟨a, rfl⟩, q, hq_sub, hq_uniq⟩ :=
    walk_exists_first_hit (P := (· ∈ Set.range r₀)) p.reverse ⟨M, rfl⟩
  let tooth : T'.Walk (r₀ a) uW := q.reverse.bypass
  have htooth_sub : ∀ z ∈ tooth.support, z ∈ p.support := fun z hz ↦ by
    dsimp only [tooth] at hz
    have hz1 := q.reverse.support_bypass_subset_support hz
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    have hz2 := hq_sub z hz1; rwa [Walk.support_reverse, List.mem_reverse] at hz2
  have hanc : ∀ z ∈ tooth.support, hT'.IsAncestor o' (r₀ M) z := fun z hz ↦
    isAncestor_of_mem_uniquePath_of_isAncestor hT' hu_sec (htooth_sub z hz)
  have hle : M ≤ a := by
    have hlen := hT'.vertexLength_le_of_isAncestor (hanc (r₀ a) tooth.start_mem_support)
    rw [hr₀_len M, hr₀_len a] at hlen; omega
  have hinter : ∀ v ∈ tooth.support, v ∈ Set.range r₀ → v = r₀ a := fun v hv hvr ↦ by
    dsimp only [tooth] at hv
    have hv1 := q.reverse.support_bypass_subset_support hv
    rw [Walk.support_reverse, List.mem_reverse] at hv1; exact hq_uniq v hv1 hvr
  exact ⟨⟨M, a, hle, uW, huU, tooth, q.reverse.bypass_isPath, hinter, hanc⟩, rfl⟩

private lemma comb_of_isRay {G T : SimpleGraph V} (hTG : T ≤ G)
    {W : Set V} (T' : SimpleGraph W) (hT'eq : T' = T.induce W) (hT' : T'.IsTree) (o' : W)
    {U : Set V} (hW_sector : ∀ w : W, ∃ u ∈ U, ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ hT'.sector o' w)
    (r' : T'.Ray) : ∃ c : G.Comb, ∀ n, c.tip n ∈ U := by
  classical
  obtain ⟨N, hN⟩ := ray_eventually_isChild hT' o' r'.1 r'.2
  let r₀ : ℕ → W := fun n ↦ r'.1 (N + n)
  have hr₀_inj : Function.Injective r₀ := fun _ _ hmn ↦ by have := r'.injective hmn; omega
  have hr₀_child : ∀ n, hT'.IsChild o' (r₀ n) (r₀ (n + 1)) := fun n ↦ hN (N + n) (by omega)
  have hr₀_anc : ∀ {m n : ℕ}, m ≤ n → hT'.IsAncestor o' (r₀ m) (r₀ n) := by
    intro m n hmn; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => exact hT'.isAncestor_refl o' (r₀ m)
    | succ d ih =>
      exact hT'.isAncestor_trans (ih (Nat.le_add_right m d)) (hr₀_child (m + d)).isAncestor
  let seq : ℕ → TreeCombStep T' hT' o' r₀ U :=
    Nat.rec (exists_nextTreeCombStep hT' o' hr₀_child hW_sector 0).choose
      fun _ s ↦ (exists_nextTreeCombStep hT' o' hr₀_child hW_sector (s.idx + 1)).choose
  have hstep_min : ∀ n, (seq (n + 1)).minIdx = (seq n).idx + 1 := fun n ↦
    (exists_nextTreeCombStep hT' o' hr₀_child hW_sector ((seq n).idx + 1)).choose_spec
  have hstep_idx : ∀ n, (seq n).idx < (seq (n + 1)).idx := fun n ↦ by
    have hle := (seq (n + 1)).min_le_idx; rw [hstep_min n] at hle
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
  have hmono_idx : StrictMono fun n ↦ (seq n).idx := strictMono_nat_of_lt_succ hstep_idx
  have hdisj' : Pairwise fun m n ↦
      Disjoint {v | v ∈ (seq m).walk.support} {v | v ∈ (seq n).walk.support} := by
    suffices hlt : ∀ {m n : ℕ}, m < n →
        Disjoint {v | v ∈ (seq m).walk.support} {v | v ∈ (seq n).walk.support} by
      intro m n hne
      rcases lt_trichotomy m n with h | rfl | h
      · exact hlt h
      · exact absurd rfl hne
      · exact (hlt h).symm
    intro m n hmn; rw [Set.disjoint_left]; intro z hzm hzn
    have hidx_le : (seq m).idx + 1 ≤ (seq n).minIdx := by
      cases n with
      | zero => omega
      | succ n' => rw [hstep_min n']; exact Nat.succ_le_succ (hmono_idx.monotone (by omega))
    have hanc_next : hT'.IsAncestor o' (r₀ ((seq m).idx + 1)) z :=
      hT'.isAncestor_trans (hr₀_anc hidx_le) ((seq n).anc_of_mem z hzn)
    have hmid := mem_uniquePath_of_isAncestor_of_isAncestor hT'
      (hr₀_child (seq m).idx).isAncestor hanc_next
    have htake : hT'.uniquePath (r₀ (seq m).idx) z = (seq m).walk.takeUntil z hzm :=
      (hT'.uniquePath_eq_of_isPath ((seq m).isPath.takeUntil hzm)).symm
    have hmem_m := Walk.support_takeUntil_subset_support _ hzm (htake ▸ hmid)
    have hcontra := hr₀_inj ((seq m).inter_ray _ hmem_m ⟨(seq m).idx + 1, rfl⟩); omega
  let ι : T' →g G := ⟨Subtype.val, fun {a b} hadj ↦ hTG (by rw [hT'eq] at hadj; exact hadj)⟩
  let spine : G.Ray := ⟨fun n ↦ (r₀ n).1, Subtype.val_injective.comp hr₀_inj,
    fun n ↦ ι.map_rel (r'.adj (N + n))⟩
  let tooth : ∀ n, G.Walk (spine.1 (seq n).idx) (seq n).tipW.1 := fun n ↦ (seq n).walk.map ι
  have htooth_inter : ∀ n v, v ∈ (tooth n).support → v ∈ Set.range spine.1 →
      v = spine.1 (seq n).idx := fun n v hv ⟨k, hk⟩ ↦ by
    rw [Walk.support_map, List.mem_map] at hv; obtain ⟨w, hw, rfl⟩ := hv
    exact congrArg Subtype.val ((seq n).inter_ray w hw ⟨k, (Subtype.val_injective hk.symm).symm⟩)
  have htooth_disj :
      Pairwise fun m n ↦ Disjoint {v | v ∈ (tooth m).support} {v | v ∈ (tooth n).support} := by
    intro m n hne; rw [Set.disjoint_left]; intro v hvm hvn
    simp only [Set.mem_ofPred_eq, tooth, Walk.support_map, List.mem_map] at hvm hvn
    obtain ⟨w₁, hw₁, rfl⟩ := hvm; obtain ⟨w₂, hw₂, hw₂₁⟩ := hvn
    obtain rfl : w₂ = w₁ := Subtype.val_injective hw₂₁
    exact Set.disjoint_left.mp (hdisj' hne) hw₁ hw₂
  exact ⟨⟨spine, fun n ↦ (seq n).idx, hmono_idx, fun n ↦ (seq n).tipW.1, tooth,
    fun n ↦ (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr (seq n).isPath,
    htooth_inter, htooth_disj⟩, fun n ↦ (seq n).tip_mem⟩

/-- **The Star-Comb Lemma**: for every infinite vertex subset `U` in a connected simple graph `G`,
either `G` contains a comb whose tips all belong to `U`, or `G` contains a subdivided infinite
star whose tips all belong to `U`. -/
theorem Connected.exists_comb_or_starSubdiv {G : SimpleGraph V} (hG : G.Connected)
    {U : Set V} (hU : U.Infinite) :
    (∃ c : G.Comb, ∀ n, c.tip n ∈ U) ∨ (∃ s : G.StarSubdiv, ∀ n, s.tip n ∈ U) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨o, hoU⟩ := hU.nonempty
  let W : Set V := {w : V | ∃ u ∈ U, hT.IsAncestor o w u}
  have hUW : U ⊆ W := fun u hu ↦ ⟨u, hu, hT.isAncestor_refl o u⟩
  have : Infinite W := (hU.mono hUW).to_subtype
  let T' : SimpleGraph W := T.induce W
  let o' : W := ⟨o, ⟨o, hoU, hT.isAncestor_refl o o⟩⟩
  have hreach : ∀ w : W, T'.Reachable o' w := fun w ↦ by
    obtain ⟨u, huU, hw_anc⟩ := w.2
    exact ((hT.uniquePath o w.1).induce W fun z hz ↦
      ⟨u, huU, hT.isAncestor_trans hz hw_anc⟩).reachable
  have hT' : T'.IsTree :=
    ⟨(connected_iff _).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨o'⟩⟩,
      hT.isAcyclic.induce W⟩
  have hW_sector : ∀ w : W, ∃ u ∈ U, ∃ hu : u ∈ W, ⟨u, hu⟩ ∈ hT'.sector o' w := by
    intro w; obtain ⟨u, huU, hanc⟩ := w.2; have huW : u ∈ W := hUW huU
    let p : T.Walk o u := hT.uniquePath o u
    have hp_mem : ∀ z ∈ p.support, z ∈ W := fun z hz ↦ ⟨u, huU, hz⟩
    let p' : T'.Walk o' ⟨u, huW⟩ := p.induce W hp_mem
    have hp'_eq : p' = hT'.uniquePath o' ⟨u, huW⟩ := hT'.uniquePath_eq_of_isPath
      ((Walk.isPath_map_iff_of_injective (f := (Embedding.induce W).toHom)
        Subtype.val_injective).mp (by simpa [p', Walk.map_induce] using hT.uniquePath_isPath o u))
    refine ⟨u, huU, huW, ?_⟩
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← hp'_eq, Walk.support_induce]
    exact (List.mem_attachWith hp_mem ⟨w.1, w.2⟩).mpr hanc
  rcases hT'.connected.exists_infinite_neighborSet_or_exists_isRay with
    ⟨c, hc_inf⟩ | ⟨r', hr'⟩
  · exact Or.inr (starSubdiv_of_infinite_neighborSet hTG T' rfl hT' o' hW_sector hc_inf)
  · exact Or.inl (comb_of_isRay hTG T' rfl hT' o' hW_sector ⟨r', hr'⟩)

end StarCombLemma

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive comb witness: `SimpleGraph.natRayGraph` admits a comb whose tips cover `ℕ`. -/
theorem exists_comb_natRayGraph : ∃ c : natRayGraph.Comb, ∀ n, c.tip n ∈ Set.univ := by
  let r : natRayGraph.Ray := ⟨id, Function.injective_id, fun _ ↦ Or.inl rfl⟩
  refine ⟨⟨r, id, strictMono_id, id, fun _ ↦ .nil, fun _ ↦ .nil,
    fun _ _ hv _ ↦ by simpa using hv, fun m n hne ↦ ?_⟩, fun _ ↦ trivial⟩
  · dsimp only
    rw [Set.disjoint_left]; intro v hm hn
    simp only [Set.mem_ofPred_eq, Walk.support_nil, List.mem_singleton, id_eq] at hm hn
    exact hne (hm.symm.trans hn)

/-- Positive subdivided-star witness: `SimpleGraph.optionStarGraph` admits a subdivided infinite
star whose tips lie in `{v : Option ℕ | v.isSome}`. -/
theorem exists_starSubdiv_optionStarGraph :
    ∃ s : optionStarGraph.StarSubdiv, ∀ n, s.tip n ∈ {v : Option ℕ | v.isSome} := by
  let leg : ∀ n : ℕ, optionStarGraph.Walk none (some n) := fun n ↦
    Walk.cons ((optionStarGraph_adj none (some n)).mpr ⟨by simp, Or.inl rfl⟩) Walk.nil
  refine ⟨⟨none, Option.some, leg,
    fun n ↦ ((optionStarGraph_adj none (some n)).mpr ⟨by simp, Or.inl rfl⟩).isPath_toWalk,
    fun _ ↦ by simp, fun m n hne v hvm hvn ↦ ?_⟩, fun _ ↦ rfl⟩
  simp only [leg, Walk.support_cons, Walk.support_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hvm hvn
  rcases hvm with rfl | rfl
  · rfl
  · rcases hvn with hnone | hsome
    · exact hnone
    · exact False.elim (hne (Option.some.inj hsome))

/-- Negative comb witness: the rayless star `SimpleGraph.optionStarGraph` admits no comb. -/
theorem isEmpty_comb_optionStarGraph : IsEmpty optionStarGraph.Comb :=
  ⟨fun c ↦ isRayless_optionStarGraph ⟨c.spine.1, c.spine.2⟩⟩

/-- Negative subdivided-star witness: `SimpleGraph.natRayGraph` admits no subdivided star because
every vertex has degree at most `2`. -/
theorem isEmpty_starSubdiv_natRayGraph : IsEmpty natRayGraph.StarSubdiv := by
  refine ⟨fun s ↦ ?_⟩
  have hsub : natRayGraph.neighborSet s.center ⊆ {s.center - 1, s.center + 1} := by
    intro v hv; rw [mem_neighborSet, natRayGraph_adj] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  exact Set.not_infinite.mpr ((Set.toFinite _).subset hsub) s.infinite_neighborSet_center

end Witnesses

end SimpleGraph
