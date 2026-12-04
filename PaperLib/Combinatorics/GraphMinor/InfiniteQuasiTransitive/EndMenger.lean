module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TreeSetDecomp

/-!
# Ball-Stabilized Menger and End Menger via Halin Slab Concatenation

standard Lean axioms Menger and compactness infrastructure for locally finite connected graphs:

1. **Ball stabilization & induced Menger**: `exists_subseq_stabilizing_finset` and
   `exists_disjoint_paths_induce_of_finite_sep` lifting finite Menger to arbitrary induced
   subgraphs of locally finite graphs.
2. **End Menger via Halin slab concatenation**: `exists_separator_avoid_endComponent_of_endSize_le`
   proving that any finite set `A` can be separated from an end `ω` of size `≤ m` by a vertex set
   of cardinality `≤ m`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section WalkHelpers

variable {V : Type u} {G : SimpleGraph V}

lemma mem_support_append_or {u v w : V} {p : G.Walk u v} {q : G.Walk v w} {z : V}
    (hz : z ∈ (p.append q).support) : z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil => exact .inr hz
  | @cons a b c hab p' ih =>
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact .inl (Walk.start_mem_support _)
    · rcases ih hz' with h | h
      · exact .inl (List.mem_cons_of_mem a h)
      · exact .inr h

lemma mem_support_append_left {u v w : V} (p : G.Walk u v) (q : G.Walk v w) {z : V}
    (hz : z ∈ p.support) : z ∈ (p.append q).support := by
  rw [Walk.support_append]
  exact List.mem_append_left _ hz

lemma mem_support_of_mem_support_induce {S : Set V} {u v : V} {p : G.Walk u v}
    (hp : ∀ z ∈ p.support, z ∈ S) {x : S} (hx : x ∈ (p.induce S hp).support) :
    x.1 ∈ p.support := by
  induction p with
  | nil =>
    have : x = ⟨_, hp _ (Walk.start_mem_support _)⟩ := List.mem_singleton.mp hx
    subst this; exact Walk.start_mem_support _
  | @cons a b c hab q ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem a (ih _ hx')

/-- Walk endpoint crossing: if a walk starts in `D` and ends outside `D`, there is an edge on the
walk leaving `D` with the prefix strictly before that step staying inside `D`. -/
lemma walk_exists_first_exit [DecidableEq V] {u v : V} (p : G.Walk u v) {D : Set V}
    (hu : u ∈ D) (hv : v ∉ D) :
    ∃ (a b : V) (ha : a ∈ p.support), a ∈ D ∧ b ∉ D ∧ G.Adj a b ∧
      ∀ z ∈ (p.takeUntil a ha).support, z ∈ D := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ D
    · obtain ⟨a, b, haq, haD, hbD, hab, hpre⟩ := ih hy hv
      rcases ne_or_eq x a with hxa | rfl
      · refine ⟨a, b, List.mem_cons_of_mem x haq, haD, hbD, hab, fun w hw ↦ ?_⟩
        rw [Walk.takeUntil_cons (h := hxa) (hwp := haq), Walk.support_cons] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hu
        · exact hpre w hw'
      · refine ⟨x, b, Walk.start_mem_support _, hu, hbD, hab, fun w hw ↦ ?_⟩
        simp only [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hw
        exact hw ▸ hu
    · refine ⟨x, y, Walk.start_mem_support _, hu, hy, hxy, fun w hw ↦ ?_⟩
      simp only [Walk.takeUntil_first, Walk.support_nil, List.mem_singleton] at hw
      exact hw ▸ hu

/-- Walk first entry into a set `T`. -/
lemma walk_exists_first_hit [DecidableEq V] {u v : V} (p : G.Walk u v) {T : Set V}
    (h : ∃ z ∈ p.support, z ∈ T) :
    ∃ (x : V) (hx : x ∈ p.support), x ∈ T ∧
      ∀ y ∈ (p.takeUntil x hx).support, y ∈ T → y = x := by
  induction p with
  | @nil a =>
    obtain ⟨z, hz, hzT⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    refine ⟨z, Walk.start_mem_support _, hzT, fun y hy _ ↦ ?_⟩
    simpa using hy
  | @cons a b c hab q ih =>
    by_cases haT : a ∈ T
    · refine ⟨a, Walk.start_mem_support _, haT, fun y hy _ ↦ ?_⟩
      simpa [Walk.takeUntil_first] using hy
    · have hq : ∃ z ∈ q.support, z ∈ T := by
        obtain ⟨z, hz, hzT⟩ := h
        rcases List.mem_cons.mp hz with rfl | hzq
        · exact (haT hzT).elim
        · exact ⟨z, hzq, hzT⟩
      obtain ⟨x, hxq, hxT, hfirst⟩ := ih hq
      have hne : a ≠ x := fun hax ↦ haT (hax ▸ hxT)
      refine ⟨x, List.mem_cons_of_mem a hxq, hxT, fun y hy hyT ↦ ?_⟩
      rw [Walk.takeUntil_cons (h := hne) (hwp := hxq), Walk.support_cons] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (haT hyT).elim
      · exact hfirst y hy' hyT

end WalkHelpers

section BallStabilization

variable {V : Type u} {G : SimpleGraph V}

/-- Every finite set in a connected graph is contained in some finite-radius open ball. -/
lemma exists_subset_ball_of_finite (hconn : G.Connected) (v₀ : V) {F : Set V} (hF : F.Finite) :
    ∃ R : ℕ, F ⊆ G.ball v₀ (R : ℕ∞) := by
  classical
  have hdist : ∀ x : V, ∃ r : ℕ, G.edist x v₀ < (r : ℕ∞) := fun x ↦ by
    obtain ⟨p⟩ := hconn.preconnected x v₀
    exact ⟨p.length + 1, (G.edist_le p).trans_lt (by exact_mod_cast Nat.lt_succ_self p.length)⟩
  let R : ℕ := hF.toFinset.sup fun x ↦ (hdist x).choose
  refine ⟨R, fun x hx ↦ ?_⟩
  rw [mem_ball]
  have hle : (hdist x).choose ≤ R :=
    Finset.le_sup (f := fun y ↦ (hdist y).choose) (hF.mem_toFinset.mpr hx)
  exact (hdist x).choose_spec.trans_le (by exact_mod_cast hle)

/-- From an infinite set of natural numbers, extract a strictly increasing enumeration. -/
lemma exists_strictMono_mem_of_infinite {I : Set ℕ} (hI : I.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ I := by
  classical
  have hex : ∀ N : ℕ, ∃ n > N, n ∈ I := fun N ↦ by
    obtain ⟨n, hnI, hn⟩ := hI.exists_gt N
    exact ⟨n, hn, hnI⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex prev).choose
  have hstep : ∀ n, φ n < φ (n + 1) := fun n ↦ (hex (φ n)).choose_spec.1
  have hmem : ∀ n, φ n ∈ I := fun n ↦ by
    cases n with
    | zero => exact (hex 0).choose_spec.2
    | succ m => exact (hex (φ m)).choose_spec.2
  exact ⟨φ, strictMono_nat_of_lt_succ hstep, hmem⟩

/-- Infinite pigeonhole: any sequence taking values in a finite set has a constant subsequence. -/
lemma exists_strictMono_const_of_finite_range {α : Type*} {f : ℕ → α} {S : Set α}
    (hS : S.Finite) (hf : ∀ n, f n ∈ S) :
    ∃ (φ : ℕ → ℕ) (a : α), StrictMono φ ∧ a ∈ S ∧ ∀ n, f (φ n) = a := by
  have hcov : (Set.univ : Set ℕ) ⊆ ⋃ a ∈ S, {n : ℕ | f n = a} := fun n _ ↦
    Set.mem_biUnion (hf n) rfl
  have hex : ∃ a ∈ S, {n : ℕ | f n = a}.Infinite := by
    by_contra h
    push Not at h
    exact Set.infinite_univ ((hS.biUnion h).subset hcov)
  obtain ⟨a, haS, hainf⟩ := hex
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hainf
  exact ⟨φ, a, hφ_mono, haS, hφ_mem⟩

/-- **Ball-Stabilization Lemma**: any sequence of vertex sets of bounded cardinality `≤ m` in a
locally finite graph has a subsequence that stabilizes to a fixed finite core `T` on every
finite-radius ball. -/
theorem exists_subseq_stabilizing_finset [G.LocallyFinite] (v₀ : V) (m : ℕ)
    (S : ℕ → Set V) (hSfin : ∀ n, (S n).Finite) (hScard : ∀ n, (S n).ncard ≤ m) :
    ∃ (φ : ℕ → ℕ) (T : Set V), StrictMono φ ∧ T.Finite ∧ T.ncard ≤ m ∧
      (∀ n, T ⊆ S (φ n)) ∧
      ∀ R : ℕ, ∃ N : ℕ, ∀ n ≥ N, (S (φ n) \ T) ∩ G.ball v₀ (R : ℕ∞) = ∅ := by
  induction m generalizing S with
  | zero =>
    refine ⟨id, ∅, strictMono_id, Set.finite_empty, by simp, fun _ ↦ Set.empty_subset _, ?_⟩
    intro R
    refine ⟨0, fun n _ ↦ ?_⟩
    have hemp : S n = ∅ := (Set.ncard_eq_zero (hSfin n)).mp (Nat.eq_zero_of_le_zero (hScard n))
    simp [hemp]
  | succ m ih =>
    by_cases hvac : ∀ R : ℕ, ∃ N : ℕ, ∀ n ≥ N, S n ∩ G.ball v₀ (R : ℕ∞) = ∅
    · refine ⟨id, ∅, strictMono_id, Set.finite_empty, by simp, fun _ ↦ Set.empty_subset _, ?_⟩
      intro R
      obtain ⟨N, hN⟩ := hvac R
      exact ⟨N, fun n hn ↦ by simpa using hN n hn⟩
    · push Not at hvac
      obtain ⟨R₀, hR₀⟩ := hvac
      let I : Set ℕ := {n : ℕ | (S n ∩ G.ball v₀ (R₀ : ℕ∞)).Nonempty}
      have hIinf : I.Infinite := Set.infinite_of_forall_exists_gt fun N ↦ by
        obtain ⟨n, hn, hne⟩ := hR₀ (N + 1)
        exact ⟨n, hne, by omega⟩
      have hcov : I ⊆ ⋃ x ∈ G.ball v₀ (R₀ : ℕ∞), {n : ℕ | x ∈ S n} := by
        rintro n ⟨x, hxS, hxB⟩
        exact Set.mem_biUnion hxB hxS
      have hex : ∃ x ∈ G.ball v₀ (R₀ : ℕ∞), {n : ℕ | x ∈ S n}.Infinite := by
        by_contra h
        push Not at h
        exact hIinf (((finite_ball v₀ R₀).biUnion h).subset hcov)
      obtain ⟨x, _, hxinf⟩ := hex
      obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_mem_of_infinite hxinf
      let S' : ℕ → Set V := fun n ↦ S (ψ n) \ {x}
      have hS'fin : ∀ n, (S' n).Finite := fun n ↦ (hSfin (ψ n)).sdiff
      have hS'card : ∀ n, (S' n).ncard ≤ m := fun n ↦ by
        have hxS : x ∈ S (ψ n) := hψ_mem n
        have h1 := Set.ncard_sdiff_singleton_add_one hxS (hSfin (ψ n))
        have h2 := hScard (ψ n)
        change (S (ψ n) \ {x}).ncard ≤ m
        omega
      obtain ⟨φ', T', hφ'_mono, hT'fin, hT'card, hT'sub, hT'stab⟩ := ih S' hS'fin hS'card
      refine ⟨ψ ∘ φ', insert x T', hψ_mono.comp hφ'_mono, hT'fin.insert x, ?_, ?_, ?_⟩
      · exact (Set.ncard_insert_le x T').trans (Nat.add_le_add_right hT'card 1)
      · intro n y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hyT'
        · exact hψ_mem (φ' n)
        · exact (hT'sub n hyT').1
      · intro R
        obtain ⟨N, hN⟩ := hT'stab R
        refine ⟨N, fun n hn ↦ ?_⟩
        have hEq : S (ψ (φ' n)) \ insert x T' = (S (ψ (φ' n)) \ {x}) \ T' := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [Function.comp_apply, hEq]
        exact hN n hn

/-- **Ball-Stabilized Menger on an Induced Subgraph**: in a locally finite connected graph `G`, if
every finite `(A, B)`-separator inside `L` has cardinality at least `k`, then `G.induce L` contains
`k` pairwise vertex-disjoint simple paths from `A` to `B`. -/
theorem exists_disjoint_paths_induce_of_finite_sep [G.LocallyFinite] (hconn : G.Connected)
    (L A B : Set V) (k : ℕ)
    (hsep : ∀ T : Set V, T ⊆ L → T.Finite →
      (G.induce L).IsABSeparator {x : L | x.1 ∈ A} {x : L | x.1 ∈ B} {x : L | x.1 ∈ T} →
      k ≤ T.ncard) :
    ∃ (a b : Fin k → L) (p : ∀ i : Fin k, (G.induce L).Walk (a i) (b i)),
      (∀ i, (a i).1 ∈ A) ∧ (∀ i, (b i).1 ∈ B) ∧
      (∀ i, (p i).IsPath) ∧
      ∀ i j : Fin k, i ≠ j → ∀ z, z ∈ (p i).support → z ∉ (p j).support := by
  classical
  cases k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    by_contra hno
    obtain ⟨v₀⟩ := hconn.nonempty
    let Lr : ℕ → Set V := fun R ↦ L ∩ G.ball v₀ (R : ℕ∞)
    have hLr_fin : ∀ R, (Lr R).Finite := fun R ↦ (finite_ball v₀ R).subset Set.inter_subset_right
    have hsep_R : ∀ R : ℕ, ∃ S : Set V, S ⊆ Lr R ∧ S.Finite ∧ S.ncard ≤ m ∧
        (G.induce (Lr R)).IsABSeparator {x : Lr R | x.1 ∈ A} {x : Lr R | x.1 ∈ B}
          {x : Lr R | x.1 ∈ S} := by
      intro R
      have : Finite (Lr R) := (hLr_fin R).to_subtype
      by_contra hnoS
      have hmenger_hyp : ∀ S' : Set (Lr R),
          (G.induce (Lr R)).IsABSeparator {x : Lr R | x.1 ∈ A} {x : Lr R | x.1 ∈ B} S' →
          m + 1 ≤ S'.ncard := by
        intro S' hS'
        by_contra hlt
        let S : Set V := Subtype.val '' S'
        have hSsub : S ⊆ Lr R := by rintro _ ⟨x, _, rfl⟩; exact x.2
        have hSfin : S.Finite := (hLr_fin R).subset hSsub
        have hScard : S.ncard ≤ m := by
          have : S.ncard = S'.ncard := Set.ncard_image_of_injective S' Subtype.val_injective
          omega
        have hSsep : (G.induce (Lr R)).IsABSeparator {x : Lr R | x.1 ∈ A} {x : Lr R | x.1 ∈ B}
            {x : Lr R | x.1 ∈ S} := by
          intro a b ha hb p
          obtain ⟨z, hzp, hzS'⟩ := hS' ha hb p
          exact ⟨z, hzp, ⟨z, hzS', rfl⟩⟩
        exact hnoS ⟨S, hSsub, hSfin, hScard, hSsep⟩
      obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ :=
        exists_disjoint_paths_menger (G.induce (Lr R)) {x : Lr R | x.1 ∈ A}
          {x : Lr R | x.1 ∈ B} (m + 1) hmenger_hyp
      let ι : G.induce (Lr R) →g G.induce L :=
        { toFun := fun x ↦ ⟨x.1, x.2.1⟩, map_rel' := id }
      have hι_inj : Function.Injective ι := fun x y hxy ↦
        Subtype.ext (congrArg (Subtype.val : L → V) hxy)
      refine hno ⟨fun i ↦ ι (a i), fun i ↦ ι (b i), fun i ↦ (p i).map ι, ha, hb, ?_, ?_⟩
      · intro i
        exact (hp i).map hι_inj
      · intro i j hij z hzi hzj
        rw [Walk.support_map, List.mem_map] at hzi hzj
        obtain ⟨u, hui, rfl⟩ := hzi
        obtain ⟨v, hvj, huv⟩ := hzj
        exact hdisj i j hij u hui ((hι_inj huv) ▸ hvj)
    choose S hSsub hSfin hScard hSsep using hsep_R
    obtain ⟨φ, T, hφ_mono, hTfin, hTcard, hTsub, hTstab⟩ :=
      exists_subseq_stabilizing_finset (G := G) v₀ m S hSfin hScard
    have hTsubL : T ⊆ L := (hTsub 0).trans ((hSsub (φ 0)).trans Set.inter_subset_left)
    have hTsep : (G.induce L).IsABSeparator {x : L | x.1 ∈ A} {x : L | x.1 ∈ B}
        {x : L | x.1 ∈ T} := by
      intro a b ha hb w
      have hsupp_fin : {v : V | ∃ z ∈ w.support, z.1 = v}.Finite :=
        (w.support.finite_toSet.image Subtype.val).subset fun v ⟨z, hz, hzv⟩ ↦ ⟨z, hz, hzv⟩
      obtain ⟨M, hM⟩ := exists_subset_ball_of_finite hconn v₀ hsupp_fin
      obtain ⟨N, hN⟩ := hTstab M
      let n : ℕ := max N M
      have hMn : M ≤ φ n := (le_max_right N M).trans (hφ_mono.id_le n)
      have hsub_ball : G.ball v₀ (M : ℕ∞) ⊆ G.ball v₀ ((φ n : ℕ) : ℕ∞) := fun x hx ↦
        (mem_ball.mp hx).trans_le (by exact_mod_cast hMn)
      have hw_in : ∀ z ∈ w.support, z.1 ∈ Lr (φ n) := fun z hz ↦
        ⟨z.2, hsub_ball (hM ⟨z, hz, rfl⟩)⟩
      let j : (G.induce L).induce {z : L | z.1 ∈ Lr (φ n)} →g G.induce (Lr (φ n)) :=
        { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := id }
      let wL : (G.induce (Lr (φ n))).Walk ⟨a.1, hw_in a (Walk.start_mem_support w)⟩
          ⟨b.1, hw_in b (Walk.end_mem_support w)⟩ :=
        (w.induce {z : L | z.1 ∈ Lr (φ n)} hw_in).map j
      obtain ⟨y, hy_supp, hyS⟩ := hSsep (φ n) ha hb wL
      rw [Walk.support_map, List.mem_map] at hy_supp
      obtain ⟨z', hz'_supp, rfl⟩ := hy_supp
      have hz_supp : z'.1 ∈ w.support := mem_support_of_mem_support_induce hw_in hz'_supp
      have hz_ball : z'.1.1 ∈ G.ball v₀ (M : ℕ∞) := hM ⟨z'.1, hz_supp, rfl⟩
      have hzT : z'.1.1 ∈ T := by
        by_contra hnotT
        have hmem : z'.1.1 ∈ (S (φ n) \ T) ∩ G.ball v₀ (M : ℕ∞) := ⟨⟨hyS, hnotT⟩, hz_ball⟩
        rw [hN n (le_max_left N M)] at hmem
        exact hmem
      exact ⟨z'.1, hz_supp, hzT⟩
    have hge := hsep T hTsubL hTfin hTsep
    omega

end BallStabilization

section EndMenger

variable {V : Type u} {G : SimpleGraph V}

/-- If a finite set `K₁` is disjoint from `ω.endComponent hK₂`, then `ω.endComponent hK₂` is a
subset of `ω.endComponent hK₁`. -/
lemma endComponent_subset_of_disjoint (ω : G.GraphEnd) {K₁ K₂ : Set V}
    (hK₁ : K₁.Finite) (hK₂ : K₂.Finite)
    (hdisj : Disjoint K₁ (ω.endComponent hK₂ : Set V)) :
    (ω.endComponent hK₂ : Set V) ⊆ (ω.endComponent hK₁ : Set V) := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hK₁
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK₂
    let N := max N₁ N₂
    have hr1 : r.1 N ∈ r.endComponent hK₁ := hN₁ N (le_max_left _ _)
    have hr2 : r.1 N ∈ r.endComponent hK₂ := hN₂ N (le_max_right _ _)
    intro x hx2
    have hxK1 : x ∉ K₁ := fun h ↦ Set.disjoint_left.mp hdisj h hx2
    obtain ⟨p⟩ := (r.endComponent hK₂).connected_induce.preconnected ⟨x, hx2⟩ ⟨r.1 N, hr2⟩
    let ι : G.induce (r.endComponent hK₂ : Set V) →g G.induce K₁ᶜ :=
      { toFun := fun z ↦ ⟨z.1, fun h ↦ Set.disjoint_left.mp hdisj h z.2⟩
        map_rel' := id }
    have hreach : (G.induce K₁ᶜ).Reachable ⟨x, hxK1⟩ ⟨r.1 N, hr1.1⟩ := ⟨p.map ι⟩
    exact ⟨hxK1, (ConnectedComponent.sound hreach).trans hr1.2⟩

/-- A finite set `T` is *end-minimal* for `ω` if no smaller finite set separates `T` from `ω`. -/
private def IsEndMinSep (G : SimpleGraph V) (ω : G.GraphEnd) (T : Set V) : Prop :=
  ∀ (U : Set V) (hU : U.Finite), Disjoint T (ω.endComponent hU : Set V) → T.ncard ≤ U.ncard

/-- One Halin slab step: given an end-minimal finite separator `T` and any finite `K ⊇ T`, produces
a new end-minimal separator `T'` inside `D := ω.endComponent hK`, disjoint from `K`, together with
pairwise vertex-disjoint simple paths of length `≥ 1` from every `t ∈ T` to an injective image
`f t ∈ T'` whose internal vertices lie in `C \ (C' ∪ T')`. -/
private lemma halin_slab_step [G.LocallyFinite] (hconn : G.Connected) (ω : G.GraphEnd)
    {T : Set V} (hTfin : T.Finite) (hTmin : G.IsEndMinSep ω T)
    {K : Set V} (hKfin : K.Finite) (hTK : T ⊆ K) :
    ∃ (T' : Set V) (hT'fin : T'.Finite),
      T' ⊆ (ω.endComponent hKfin : Set V) ∧
      (ω.endComponent hT'fin : Set V) ⊆ (ω.endComponent hKfin : Set V) ∧
      G.IsEndMinSep ω T' ∧
      ∃ (f : V → V) (P : ∀ t : V, t ∈ T → G.Walk t (f t)),
        (∀ t, t ∈ T → f t ∈ T') ∧
        Set.InjOn f T ∧
        (∀ t (ht : t ∈ T), (P t ht).IsPath ∧ 1 ≤ (P t ht).length) ∧
        (∀ t (ht : t ∈ T) z, z ∈ (P t ht).support →
          z = t ∨ z = f t ∨
            z ∈ (ω.endComponent hTfin : Set V) \ ((ω.endComponent hT'fin : Set V) ∪ T')) ∧
        ∀ t₁ (ht₁ : t₁ ∈ T) t₂ (ht₂ : t₂ ∈ T), t₁ ≠ t₂ →
          ∀ z, z ∈ (P t₁ ht₁).support → z ∉ (P t₂ ht₂).support := by
  classical
  let C : G.ComponentCompl T := ω.endComponent hTfin
  let D : G.ComponentCompl K := ω.endComponent hKfin
  have hdisjKD : Disjoint K (D : Set V) :=
    Set.disjoint_left.mpr fun _ hxK hxD ↦ D.notMem_of_mem hxD hxK
  have hdisjTD : Disjoint T (D : Set V) := hdisjKD.mono_left hTK
  have hDC : (D : Set V) ⊆ (C : Set V) := endComponent_subset_of_disjoint ω hTfin hKfin hdisjTD
  let bdy : Set V := {u ∈ (D : Set V) | ∃ w ∈ K, G.Adj u w}
  have hbdy_sub : bdy ⊆ (D : Set V) := fun _ h ↦ h.1
  have hbdy_fin : bdy.Finite :=
    (hKfin.biUnion fun w _ ↦ Set.toFinite (G.neighborSet w)).subset fun u ⟨_, w, hwK, huw⟩ ↦
      Set.mem_biUnion hwK huw.symm
  have hbdy_disj : Disjoint K (ω.endComponent hbdy_fin : Set V) := by
    rw [Set.disjoint_left]
    intro w hwK hwC
    obtain ⟨r, rfl⟩ := Quotient.exists_rep ω
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hKfin
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hbdy_fin
    let x := r.1 (max N₁ N₂)
    have hxD : x ∈ (D : Set V) := hN₁ _ (le_max_left _ _)
    have hxC : x ∈ (r.toEnd.endComponent hbdy_fin : Set V) := hN₂ _ (le_max_right _ _)
    obtain ⟨p⟩ := (r.toEnd.endComponent hbdy_fin).connected_induce.preconnected ⟨x, hxC⟩ ⟨w, hwC⟩
    let ι : G.induce (r.toEnd.endComponent hbdy_fin : Set V) →g G :=
      { toFun := Subtype.val, map_rel' := id }
    have hw_notD : w ∉ (D : Set V) := fun hwD ↦ D.notMem_of_mem hwD hwK
    obtain ⟨a, b, ha, haD, hbD, hab, _⟩ := walk_exists_first_exit (p.map ι) hxD hw_notD
    have hbK : b ∈ K := by
      by_contra hbK
      have hEq := G.componentComplMk_eq_of_adj haD.1 hbK hab
      exact hbD ⟨hbK, hEq.symm.trans haD.2⟩
    have ha_bdy : a ∈ bdy := ⟨haD, b, hbK, hab⟩
    rw [Walk.support_map, List.mem_map] at ha
    obtain ⟨a', _, ha'eq⟩ := ha
    change a'.1 = a at ha'eq
    exact (r.toEnd.endComponent hbdy_fin).notMem_of_mem a'.2 (ha'eq ▸ ha_bdy)
  let Pset : Set ℕ := {d : ℕ | ∃ (T' : Set V) (hT' : T'.Finite),
    T' ⊆ (D : Set V) ∧ T'.ncard = d ∧ Disjoint K (ω.endComponent hT' : Set V)}
  have hPne : Pset.Nonempty := ⟨bdy.ncard, bdy, hbdy_fin, hbdy_sub, rfl, hbdy_disj⟩
  obtain ⟨T', hT'fin, hT'subD, hT'card, hdisjKC'⟩ := Nat.sInf_mem hPne
  let C' : G.ComponentCompl T' := ω.endComponent hT'fin
  have hC'subD : (C' : Set V) ⊆ (D : Set V) :=
    endComponent_subset_of_disjoint ω hKfin hT'fin hdisjKC'
  have hC'subC : (C' : Set V) ⊆ (C : Set V) := hC'subD.trans hDC
  have hT'subC : T' ⊆ (C : Set V) := hT'subD.trans hDC
  have hdisjTT' : Disjoint T T' := hdisjTD.mono_right hT'subD
  have hdisjTC' : Disjoint T (C' : Set V) := hdisjTD.mono_right hC'subD
  have hT'min : G.IsEndMinSep ω T' := by
    intro U hU hdisjT'U
    have hUsubC' : (ω.endComponent hU : Set V) ⊆ (C' : Set V) :=
      endComponent_subset_of_disjoint ω hT'fin hU hdisjT'U
    let U' : Set V := U ∩ (D : Set V)
    have hU'fin : U'.Finite := hU.subset Set.inter_subset_left
    have hdisjKU' : Disjoint K (ω.endComponent hU'fin : Set V) := by
      rw [Set.disjoint_left]
      intro w hwK hwCU'
      obtain ⟨r, rfl⟩ := Quotient.exists_rep ω
      obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hKfin
      obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hU
      obtain ⟨N₃, hN₃⟩ := r.eventually_mem_endComponent hU'fin
      let N := max N₁ (max N₂ N₃)
      let x := r.1 N
      have hxD : x ∈ (D : Set V) := hN₁ N (le_max_left _ _)
      have hxU : x ∈ (r.toEnd.endComponent hU : Set V) :=
        hN₂ N ((le_max_left _ _).trans (le_max_right _ _))
      have hxU' : x ∈ (r.toEnd.endComponent hU'fin : Set V) :=
        hN₃ N ((le_max_right _ _).trans (le_max_right _ _))
      obtain ⟨p⟩ :=
        (r.toEnd.endComponent hU'fin).connected_induce.preconnected ⟨x, hxU'⟩ ⟨w, hwCU'⟩
      let ι : G.induce (r.toEnd.endComponent hU'fin : Set V) →g G :=
        { toFun := Subtype.val, map_rel' := id }
      have hw_notD : w ∉ (D : Set V) := fun hwD ↦ D.notMem_of_mem hwD hwK
      obtain ⟨a, b, ha, haD, hbD, hab, hpre⟩ := walk_exists_first_exit (p.map ι) hxD hw_notD
      have hbK : b ∈ K := by
        by_contra hbK
        have hEq := G.componentComplMk_eq_of_adj haD.1 hbK hab
        exact hbD ⟨hbK, hEq.symm.trans haD.2⟩
      have hpre_notU : ∀ z ∈ ((p.map ι).takeUntil a ha).support, z ∉ U := by
        intro z hz hzU
        have hzD : z ∈ (D : Set V) := hpre z hz
        have hzp : z ∈ (p.map ι).support := Walk.support_takeUntil_subset_support _ ha hz
        rw [Walk.support_map, List.mem_map] at hzp
        obtain ⟨z', _, rfl⟩ := hzp
        exact (r.toEnd.endComponent hU'fin).notMem_of_mem z'.2 ⟨hzU, hzD⟩
      let p_pre := ((p.map ι).takeUntil a ha).induce Uᶜ hpre_notU
      have ha_notU : a ∉ U := hpre_notU a (Walk.end_mem_support _)
      have haU : a ∈ (r.toEnd.endComponent hU : Set V) :=
        ⟨ha_notU, (ConnectedComponent.sound ⟨p_pre⟩).symm.trans hxU.2⟩
      have haC' : a ∈ (C' : Set V) := hUsubC' haU
      have hb_notC' : b ∉ (C' : Set V) := fun hbC' ↦ Set.disjoint_left.mp hdisjKC' hbK hbC'
      have hbT' : b ∈ T' := by
        by_contra hbT'
        have hEq := G.componentComplMk_eq_of_adj haC'.1 hbT' hab
        exact hb_notC' ⟨hbT', hEq.symm.trans haC'.2⟩
      exact hbD (hT'subD hbT')
    have hle : sInf Pset ≤ U'.ncard :=
      Nat.sInf_le ⟨U', hU'fin, Set.inter_subset_right, rfl, hdisjKU'⟩
    rw [← hT'card] at hle
    exact hle.trans (Set.ncard_le_ncard Set.inter_subset_left hU)
  let L : Set V := T ∪ ((C : Set V) \ (C' : Set V))
  have hTL : T ⊆ L := Set.subset_union_left
  have hT'L : T' ⊆ L := fun x hx ↦ .inr ⟨hT'subC hx, fun hxC' ↦ C'.notMem_of_mem hxC' hx⟩
  have hmenger_sep : ∀ W : Set V, W ⊆ L → W.Finite →
      (G.induce L).IsABSeparator {x : L | x.1 ∈ T} {x : L | x.1 ∈ T'} {x : L | x.1 ∈ W} →
      T.ncard ≤ W.ncard := by
    intro W _ hWfin hWsep
    apply hTmin W hWfin
    rw [Set.disjoint_left]
    intro t htT htW
    obtain ⟨r, rfl⟩ := Quotient.exists_rep ω
    obtain ⟨N₁, hN₁⟩ := r.eventually_mem_endComponent hT'fin
    obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hWfin
    let x := r.1 (max N₁ N₂)
    have hxC' : x ∈ (C' : Set V) := hN₁ _ (le_max_left _ _)
    have hxW : x ∈ (r.toEnd.endComponent hWfin : Set V) := hN₂ _ (le_max_right _ _)
    obtain ⟨p⟩ :=
      (r.toEnd.endComponent hWfin).connected_induce.preconnected ⟨t, htW⟩ ⟨x, hxW⟩
    let ι : G.induce (r.toEnd.endComponent hWfin : Set V) →g G :=
      { toFun := Subtype.val, map_rel' := id }
    let pg : G.Walk t x := (p.map ι).toPath.1
    have hpg_path : pg.IsPath := (p.map ι).toPath.2
    have hpg_notW : ∀ z ∈ pg.support, z ∉ W := by
      intro z hz
      have hz' : z ∈ (p.map ι).support := Walk.support_toPath_subset_support _ hz
      rw [Walk.support_map, List.mem_map] at hz'
      obtain ⟨z', _, rfl⟩ := hz'
      exact (r.toEnd.endComponent hWfin).notMem_of_mem z'.2
    obtain ⟨t₁, ht₁_rev, ht₁T, hfirst_rev⟩ :=
      walk_exists_first_hit pg.reverse ⟨t, Walk.end_mem_support pg.reverse, htT⟩
    let p₁ : G.Walk t₁ x := (pg.reverse.takeUntil t₁ ht₁_rev).reverse
    have hp₁_path : p₁.IsPath := (hpg_path.reverse.takeUntil ht₁_rev).reverse
    have hp₁_sub : ∀ z ∈ p₁.support, z ∈ pg.support := fun z hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have := Walk.support_takeUntil_subset_support pg.reverse ht₁_rev hz
      rwa [Walk.support_reverse, List.mem_reverse] at this
    have hp₁_tail_notT : ∀ z ∈ p₁.support, z ∈ T → z = t₁ := fun z hz hzT ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact hfirst_rev z hz hzT
    have ht₁_ne_x : t₁ ≠ x := fun h ↦ Set.disjoint_left.mp hdisjTC' ht₁T (h ▸ hxC')
    have hp₁_in_TC : ∀ z ∈ p₁.support, z = t₁ ∨ z ∈ (C : Set V) := by
      cases hp₁_eq : p₁ with
      | nil => exact (ht₁_ne_x rfl).elim
      | @cons _ v₁ _ ht₁v₁ q₁ =>
        have hnodup : (t₁ :: q₁.support).Nodup := by
          have := hp₁_path.support_nodup
          rwa [hp₁_eq, Walk.support_cons] at this
        have ht₁_notq₁ : t₁ ∉ q₁.support := (List.nodup_cons.mp hnodup).1
        have hq₁_notT : ∀ z ∈ q₁.support, z ∉ T := fun z hz hzT ↦ by
          have hzp₁ : z ∈ p₁.support := by rw [hp₁_eq]; exact List.mem_cons_of_mem t₁ hz
          exact ht₁_notq₁ (hp₁_tail_notT z hzp₁ hzT ▸ hz)
        intro z hz
        rw [Walk.support_cons] at hz
        rcases List.mem_cons.mp hz with rfl | hzq₁
        · exact .inl rfl
        · right
          let qz := q₁.dropUntil z hzq₁
          have hqz_notT : ∀ w ∈ qz.support, w ∉ T := fun w hw ↦
            hq₁_notT w (Walk.support_dropUntil_subset_support q₁ hzq₁ hw)
          have hreach : (G.induce Tᶜ).Reachable ⟨z, hq₁_notT z hzq₁⟩ ⟨x, (hC'subC hxC').1⟩ :=
            ⟨qz.induce Tᶜ hqz_notT⟩
          exact ⟨hq₁_notT z hzq₁, (ConnectedComponent.sound hreach).trans (hC'subC hxC').2⟩
    have ht₁_notC' : t₁ ∈ (C' : Set V)ᶜ := fun h ↦ Set.disjoint_left.mp hdisjTC' ht₁T h
    have hx_inC' : x ∉ (C' : Set V)ᶜ := fun h ↦ h hxC'
    obtain ⟨z, y, hz_p₁, hz_notC', hy_notnotC', hzy, hpre_notC'⟩ :=
      walk_exists_first_exit p₁ ht₁_notC' hx_inC'
    have hyC' : y ∈ (C' : Set V) := Classical.not_not.mp hy_notnotC'
    have hzT' : z ∈ T' := by
      by_contra hzT'
      have hEq := G.componentComplMk_eq_of_adj hzT' hyC'.1 hzy
      exact hz_notC' ⟨hzT', hEq.trans hyC'.2⟩
    let p₂ : G.Walk t₁ z := p₁.takeUntil z hz_p₁
    have hp₂_in_L : ∀ w ∈ p₂.support, w ∈ L := fun w hw ↦ by
      have hw_p₁ : w ∈ p₁.support := Walk.support_takeUntil_subset_support p₁ hz_p₁ hw
      rcases hp₁_in_TC w hw_p₁ with rfl | hwC
      · exact .inl ht₁T
      · exact .inr ⟨hwC, hpre_notC' w hw⟩
    obtain ⟨wL, hwL_supp, hwL_W⟩ :=
      hWsep (a := ⟨t₁, hTL ht₁T⟩) (b := ⟨z, hT'L hzT'⟩) ht₁T hzT' (p₂.induce L hp₂_in_L)
    have hw_p₂ : wL.1 ∈ p₂.support := mem_support_of_mem_support_induce hp₂_in_L hwL_supp
    exact hpg_notW wL.1 (hp₁_sub wL.1 (Walk.support_takeUntil_subset_support p₁ hz_p₁ hw_p₂)) hwL_W
  obtain ⟨a, b, p, haT, hbT', hp_path, hp_disj⟩ :=
    exists_disjoint_paths_induce_of_finite_sep hconn L T T' T.ncard hmenger_sep
  have ha_inj : Function.Injective (fun i : Fin T.ncard ↦ (⟨(a i).1, haT i⟩ : T)) := by
    intro i j hij
    by_contra hne
    have ha_eq : a i = a j := Subtype.ext (congrArg (Subtype.val : T → V) hij)
    have hmem_j : a i ∈ (p j).support := by rw [ha_eq]; exact Walk.start_mem_support (p j)
    exact hp_disj i j hne (a i) (Walk.start_mem_support (p i)) hmem_j
  let _ : Fintype T := hTfin.fintype
  have hcard_T : Fintype.card (Fin T.ncard) = Fintype.card T := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have ha_bij : Function.Bijective (fun i : Fin T.ncard ↦ (⟨(a i).1, haT i⟩ : T)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨ha_inj, hcard_T⟩
  let ιL : G.induce L →g G := { toFun := Subtype.val, map_rel' := id }
  have hιL_inj : Function.Injective ιL := Subtype.val_injective
  have htrunc : ∀ i : Fin T.ncard,
      ∃ (y : V) (q : G.Walk (a i).1 y),
        y ∈ T' ∧ q.IsPath ∧ 1 ≤ q.length ∧
        (∀ z ∈ q.support, z ∈ ((p i).map ιL).support) ∧
        (∀ z ∈ q.support, z ∈ T' → z = y) := by
    intro i
    let piG : G.Walk (a i).1 (b i).1 := (p i).map ιL
    have hpi_path : piG.IsPath := (hp_path i).map hιL_inj
    obtain ⟨y, hy_supp, hyT', hfirst⟩ :=
      walk_exists_first_hit piG ⟨(b i).1, Walk.end_mem_support piG, hbT' i⟩
    let q : G.Walk (a i).1 y := piG.takeUntil y hy_supp
    have hq_len : 1 ≤ q.length := by
      cases hq : q with
      | nil => exact (Set.disjoint_left.mp hdisjTT' (haT i) hyT').elim
      | cons _ _ => simp
    exact ⟨y, q, hyT', hpi_path.takeUntil hy_supp, hq_len,
      fun z hz ↦ Walk.support_takeUntil_subset_support piG hy_supp hz, hfirst⟩
  let idxOf (t : V) (ht : t ∈ T) : Fin T.ncard := (ha_bij.2 ⟨t, ht⟩).choose
  have hidx_eq (t : V) (ht : t ∈ T) : (a (idxOf t ht)).1 = t :=
    congrArg Subtype.val (ha_bij.2 ⟨t, ht⟩).choose_spec
  let f : V → V := fun t ↦ if ht : t ∈ T then (htrunc (idxOf t ht)).choose else t
  let P : ∀ t : V, t ∈ T → G.Walk t (f t) := fun t ht ↦
    ((htrunc (idxOf t ht)).choose_spec.choose).copy (hidx_eq t ht)
      (by dsimp [f]; split_ifs; rfl)
  have hf_eq (t : V) (ht : t ∈ T) : f t = (htrunc (idxOf t ht)).choose := by
    dsimp [f]; split_ifs; rfl
  have hP_sub_p (t : V) (ht : t ∈ T) :
      ∀ z ∈ (P t ht).support, z ∈ ((p (idxOf t ht)).map ιL).support := fun z hz ↦ by
    rw [Walk.support_copy] at hz
    exact (htrunc (idxOf t ht)).choose_spec.choose_spec.2.2.2.1 z hz
  have hP_disj : ∀ t₁ (ht₁ : t₁ ∈ T) t₂ (ht₂ : t₂ ∈ T), t₁ ≠ t₂ →
      ∀ z, z ∈ (P t₁ ht₁).support → z ∉ (P t₂ ht₂).support := by
    intro t₁ ht₁ t₂ ht₂ hne z hz₁ hz₂
    have hidx_ne : idxOf t₁ ht₁ ≠ idxOf t₂ ht₂ := fun h ↦ by
      have h1 := hidx_eq t₁ ht₁
      have h2 := hidx_eq t₂ ht₂
      rw [h] at h1
      exact hne (h1.symm.trans h2)
    have h1 := hP_sub_p t₁ ht₁ z hz₁
    have h2 := hP_sub_p t₂ ht₂ z hz₂
    rw [Walk.support_map, List.mem_map] at h1 h2
    obtain ⟨u₁, hu₁, rfl⟩ := h1
    obtain ⟨u₂, hu₂, huEq⟩ := h2
    exact hp_disj (idxOf t₁ ht₁) (idxOf t₂ ht₂) hidx_ne u₁ hu₁ (Subtype.ext huEq.symm ▸ hu₂)
  refine ⟨T', hT'fin, hT'subD, hC'subD, hT'min, f, P, ?_, ?_, ?_, ?_, hP_disj⟩
  · intro t ht
    rw [hf_eq t ht]
    exact (htrunc (idxOf t ht)).choose_spec.choose_spec.1
  · intro t₁ ht₁ t₂ ht₂ hfeq
    by_contra hne
    have hmem2 : f t₁ ∈ (P t₂ ht₂).support := by rw [hfeq]; exact Walk.end_mem_support (P t₂ ht₂)
    exact hP_disj t₁ ht₁ t₂ ht₂ hne (f t₁) (Walk.end_mem_support (P t₁ ht₁)) hmem2
  · intro t ht
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (htrunc (idxOf t ht)).choose_spec.choose_spec.2.1.support_nodup
    · rw [Walk.length_copy]
      exact (htrunc (idxOf t ht)).choose_spec.choose_spec.2.2.1
  · intro t ht z hz
    have hz_p := hP_sub_p t ht z hz
    rw [Walk.support_map, List.mem_map] at hz_p
    obtain ⟨u, _, rfl⟩ := hz_p
    rcases u.2 with huT | ⟨huC, hu_notC'⟩
    · left
      by_contra hne
      exact hP_disj t ht u.1 huT (Ne.symm hne) u.1 hz (Walk.start_mem_support _)
    · by_cases huT' : u.1 ∈ T'
      · right; left
        rw [hf_eq t ht]
        rw [Walk.support_copy] at hz
        exact (htrunc (idxOf t ht)).choose_spec.choose_spec.2.2.2.2 u.1 hz huT'
      · exact .inr (.inr ⟨huC, fun h ↦ h.elim hu_notC' huT'⟩)

/-- Concatenation of an infinite sequence of pairwise vertex-disjoint nonempty `Nodup` vertex
blocks with consecutive adjacency into a `SimpleGraph.Ray`. -/
private lemma ray_of_disjoint_segments (seg : ℕ → List V)
    (hpos : ∀ n, 1 ≤ (seg n).length) (hnodup : ∀ n, (seg n).Nodup)
    (hadj_in : ∀ n j (hj : j + 1 < (seg n).length),
      G.Adj ((seg n)[j]'(by omega)) ((seg n)[j + 1]'hj))
    (hadj_link : ∀ n,
      G.Adj ((seg n)[(seg n).length - 1]'(by have := hpos n; omega))
        ((seg (n + 1))[0]'(by have := hpos (n + 1); omega)))
    (hdisj : ∀ n₁ n₂, n₁ ≠ n₂ → ∀ v ∈ seg n₁, v ∉ seg n₂) :
    ∃ r : G.Ray,
      (∀ t, ∃ n, r.1 t ∈ seg n) ∧
      ∀ N : ℕ, ∃ M : ℕ, ∀ t ≥ M, ∃ n ≥ N, r.1 t ∈ seg n := by
  let stepIdx : ℕ × ℕ → ℕ × ℕ := fun ⟨n, j⟩ ↦
    if j + 1 < (seg n).length then (n, j + 1) else (n + 1, 0)
  let idx : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ prev ↦ stepIdx prev
  have hvalid : ∀ t, (idx t).2 < (seg (idx t).1).length := fun t ↦ by
    induction t with
    | zero => exact hpos 0
    | succ t ih =>
      change (stepIdx (idx t)).2 < (seg (stepIdx (idx t)).1).length
      dsimp only [stepIdx]
      split_ifs with h
      · exact h
      · exact hpos ((idx t).1 + 1)
  have hlex_step : ∀ t, (idx t).1 < (idx (t + 1)).1 ∨
      ((idx t).1 = (idx (t + 1)).1 ∧ (idx t).2 < (idx (t + 1)).2) := fun t ↦ by
    change (idx t).1 < (stepIdx (idx t)).1 ∨
      ((idx t).1 = (stepIdx (idx t)).1 ∧ (idx t).2 < (stepIdx (idx t)).2)
    dsimp only [stepIdx]
    split_ifs <;> omega
  have hlex_lt : ∀ {a b}, a < b →
      (idx a).1 < (idx b).1 ∨ ((idx a).1 = (idx b).1 ∧ (idx a).2 < (idx b).2) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => exact hlex_step a
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hlex_step (a + d + 1)
      rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
      · exact .inl (h1.trans h2)
      · exact .inl (h2a ▸ h1)
      · exact .inl (h1a.symm ▸ h2)
      · exact .inr ⟨h1a.trans h2a, h1b.trans h2b⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · rcases hlex_lt h with hlt | ⟨_, hlt⟩ <;> simp [hab] at hlt
    · rfl
    · rcases hlex_lt h with hlt | ⟨_, hlt⟩ <;> simp [hab] at hlt
  have hfst_mono : Monotone (fun t ↦ (idx t).1) := monotone_nat_of_le_succ fun t ↦ by
    rcases hlex_step t with h | ⟨h, _⟩ <;> omega
  let cum : ℕ → ℕ := Nat.rec 0 fun n prev ↦ prev + (seg n).length
  have hcum_idx : ∀ n j, j < (seg n).length → idx (cum n + j) = (n, j) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (by omega)
        change stepIdx (idx (cum 0 + j)) = (0, j + 1)
        rw [hprev]
        dsimp only [stepIdx]
        split_ifs
        rfl
    | succ n ihn =>
      have h0 : idx (cum (n + 1)) = (n + 1, 0) := by
        have hlen := hpos n
        have hEq : cum (n + 1) = (cum n + ((seg n).length - 1)) + 1 := by
          change cum n + (seg n).length = _; omega
        rw [hEq]
        change stepIdx (idx (cum n + ((seg n).length - 1))) = (n + 1, 0)
        rw [ihn ((seg n).length - 1) (by omega)]
        dsimp only [stepIdx]
        split_ifs with h
        · omega
        · rfl
      intro j hj
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        have hprev := ih (by omega)
        have hEq : cum (n + 1) + (j + 1) = (cum (n + 1) + j) + 1 := by omega
        rw [hEq]
        change stepIdx (idx (cum (n + 1) + j)) = (n + 1, j + 1)
        rw [hprev]
        dsimp only [stepIdx]
        split_ifs
        rfl
  let fAux (p : ℕ × ℕ) (hp : p.2 < (seg p.1).length) : V := (seg p.1)[p.2]'hp
  let f : ℕ → V := fun t ↦ fAux (idx t) (hvalid t)
  have hf_adj_aux : ∀ (p q : ℕ × ℕ) (hp : p.2 < (seg p.1).length) (hq : q.2 < (seg q.1).length),
      q = stepIdx p → G.Adj (fAux p hp) (fAux q hq) := by
    intro ⟨n, j⟩ ⟨n', j'⟩ hp hq hstep
    dsimp only [stepIdx] at hstep
    dsimp only at hp hq
    split_ifs at hstep with h
    · cases hstep
      exact hadj_in n j h
    · cases hstep
      have hj_eq : j = (seg n).length - 1 := by omega
      subst hj_eq
      exact hadj_link n
  have hf_adj : ∀ t, G.Adj (f t) (f (t + 1)) := fun t ↦
    hf_adj_aux (idx t) (idx (t + 1)) (hvalid t) (hvalid (t + 1)) rfl
  have hf_inj_aux : ∀ {p q : ℕ × ℕ} (hp : p.2 < (seg p.1).length)
      (hq : q.2 < (seg q.1).length), fAux p hp = fAux q hq → p = q := by
    intro ⟨na, ja⟩ ⟨nb, jb⟩ hp hq hab
    dsimp only [fAux] at hab
    have hmem_a : (seg na)[ja]'hp ∈ seg na := List.getElem_mem _
    have hmem_b : (seg nb)[jb]'hq ∈ seg nb := List.getElem_mem _
    have hfst : na = nb := by
      by_contra hne
      exact hdisj na nb hne _ hmem_a (hab ▸ hmem_b)
    subst hfst
    have hsnd : ja = jb := (List.Nodup.getElem_inj_iff (hnodup na)).mp hab
    subst hsnd
    rfl
  have hf_inj : Function.Injective f := fun a b hab ↦
    hidx_inj (hf_inj_aux (hvalid a) (hvalid b) hab)
  refine ⟨⟨f, hf_inj, hf_adj⟩, fun t ↦ ⟨(idx t).1, List.getElem_mem _⟩, fun N ↦ ?_⟩
  refine ⟨cum N, fun t ht ↦ ⟨(idx t).1, ?_, List.getElem_mem _⟩⟩
  have hle : (idx (cum N)).1 ≤ (idx t).1 := hfst_mono ht
  have hN : (idx (cum N)).1 = N := by
    have := hcum_idx N 0 (hpos N)
    simpa using congrArg Prod.fst this
  omega

private lemma walk_support_adj {u v : V} (w : G.Walk u v) (j : ℕ)
    (hj : j + 1 < w.support.length) :
    G.Adj (w.support[j]'(by omega)) (w.support[j + 1]'hj) := by
  induction w generalizing j with
  | nil => simp at hj
  | @cons a b c hadj tl ih =>
    cases j with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have h0 : tl.support[0]'(by rw [Walk.length_support]; omega) = b := by
        have h := Walk.head_support tl
        rwa [List.head_eq_getElem] at h
      exact h0.symm ▸ hadj
    | succ j' =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih j' (by simpa using hj)

/-- **End Menger's Theorem**: in a locally finite connected graph, any finite vertex set `A` can be
separated from an end `ω` of size at most `m` by a finite vertex set `S` of cardinality at most `m`.
-/
theorem exists_separator_avoid_endComponent_of_endSize_le [G.LocallyFinite] (hconn : G.Connected)
    (ω : G.GraphEnd) {m : ℕ} (hsize : ω.endSize ≤ (m : ℕ∞)) {A : Set V} (hAfin : A.Finite) :
    ∃ (S : Set V) (hS : S.Finite), S.ncard ≤ m ∧ Disjoint A (ω.endComponent hS : Set V) := by
  classical
  let Pset : Set ℕ := {d : ℕ | ∃ (S : Set V) (hS : S.Finite),
    S.ncard = d ∧ Disjoint A (ω.endComponent hS : Set V)}
  have hPne : Pset.Nonempty := ⟨A.ncard, A, hAfin, rfl,
    Set.disjoint_left.mpr fun _ hxA hxC ↦ (ω.endComponent hAfin).notMem_of_mem hxC hxA⟩
  obtain ⟨T₀, hT₀fin, hT₀card, hdisjAT₀⟩ := Nat.sInf_mem hPne
  by_cases hle : T₀.ncard ≤ m
  · exact ⟨T₀, hT₀fin, hle, hdisjAT₀⟩
  · exfalso
    have hm_lt : m < T₀.ncard := Nat.lt_of_not_le hle
    have hT₀min : G.IsEndMinSep ω T₀ := by
      intro U hU hdisjT₀U
      have hUsub : (ω.endComponent hU : Set V) ⊆ (ω.endComponent hT₀fin : Set V) :=
        endComponent_subset_of_disjoint ω hT₀fin hU hdisjT₀U
      have hdisjAU : Disjoint A (ω.endComponent hU : Set V) := hdisjAT₀.mono_right hUsub
      have hle' : sInf Pset ≤ U.ncard := Nat.sInf_le ⟨U, hU, rfl, hdisjAU⟩
      omega
    obtain ⟨v₀⟩ := hconn.nonempty
    let State := {T : Set V // T.Finite ∧ G.IsEndMinSep ω T}
    let s₀ : State := ⟨T₀, hT₀fin, hT₀min⟩
    let nextData (n : ℕ) (s : State) :=
      halin_slab_step (G := G) hconn ω s.2.1 s.2.2 (s.2.1.union (finite_ball (G := G) v₀ n))
        Set.subset_union_left
    let seq : ℕ → State := Nat.rec s₀ fun n prev ↦
      ⟨(nextData n prev).choose,
        (nextData n prev).choose_spec.choose,
        (nextData n prev).choose_spec.choose_spec.2.2.1⟩
    let T_n (n : ℕ) : Set V := (seq n).1
    have hT_fin (n : ℕ) : (T_n n).Finite := (seq n).2.1
    let C_n (n : ℕ) : G.ComponentCompl (T_n n) := ω.endComponent (hT_fin n)
    let K_n (n : ℕ) : Set V := T_n n ∪ G.ball v₀ (n : ℕ∞)
    have hK_fin (n : ℕ) : (K_n n).Finite := (hT_fin n).union (finite_ball (G := G) v₀ n)
    let D_n (n : ℕ) : G.ComponentCompl (K_n n) := ω.endComponent (hK_fin n)
    have hT_succ_sub_D (n : ℕ) : T_n (n + 1) ⊆ (D_n n : Set V) :=
      (nextData n (seq n)).choose_spec.choose_spec.1
    have hC_succ_sub_D (n : ℕ) : (C_n (n + 1) : Set V) ⊆ (D_n n : Set V) :=
      (nextData n (seq n)).choose_spec.choose_spec.2.1
    have hD_sub_C (n : ℕ) : (D_n n : Set V) ⊆ (C_n n : Set V) :=
      endComponent_subset_of_disjoint ω (hT_fin n) (hK_fin n)
        (Set.disjoint_left.mpr fun _ hxT hxD ↦ (D_n n).notMem_of_mem hxD (.inl hxT))
    have hT_succ_sub_C (n : ℕ) : T_n (n + 1) ⊆ (C_n n : Set V) :=
      (hT_succ_sub_D n).trans (hD_sub_C n)
    have hC_succ_sub_C (n : ℕ) : (C_n (n + 1) : Set V) ⊆ (C_n n : Set V) :=
      (hC_succ_sub_D n).trans (hD_sub_C n)
    have hC_mono : ∀ {a b}, a ≤ b → (C_n b : Set V) ⊆ (C_n a : Set V) := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Set.Subset.rfl
      | succ d ih => exact (hC_succ_sub_C (a + d)).trans (ih (Nat.le_add_right a d))
    have hTC_sub_C : ∀ {a b}, a < b → T_n b ∪ (C_n b : Set V) ⊆ (C_n a : Set V) := by
      intro a b hab
      have h1 : T_n b ∪ (C_n b : Set V) ⊆ (C_n (b - 1) : Set V) := by
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        exact Set.union_subset (hT_succ_sub_C b') (hC_succ_sub_C b')
      exact h1.trans (hC_mono (by omega))
    let Reg (n : ℕ) : Set V :=
      T_n n ∪ ((C_n n : Set V) \ ((C_n (n + 1) : Set V) ∪ T_n (n + 1)))
    have hReg_sub (n : ℕ) : Reg n ⊆ T_n n ∪ (C_n n : Set V) :=
      Set.union_subset_union_right _ Set.sdiff_subset
    have hReg_disj : ∀ {a b}, a < b → Disjoint (Reg a) (Reg b) := by
      intro a b hab
      have hReg_b_sub : Reg b ⊆ (C_n (a + 1) : Set V) ∪ T_n (a + 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
        · exact (hReg_sub (a + 1)).trans (by rw [Set.union_comm])
        · exact (hReg_sub b).trans ((hTC_sub_C hlt).trans Set.subset_union_left)
      have hReg_b_sub_Ca : Reg b ⊆ (C_n a : Set V) :=
        hReg_b_sub.trans (Set.union_subset (hC_succ_sub_C a) (hT_succ_sub_C a))
      rw [Set.disjoint_left]
      intro v hva hvb
      rcases hva with hvT | ⟨_, hv_not⟩
      · exact (C_n a).notMem_of_mem (hReg_b_sub_Ca hvb) hvT
      · exact hv_not (hReg_b_sub hvb)
    let f_n (n : ℕ) : V → V := (nextData n (seq n)).choose_spec.choose_spec.2.2.2.choose
    let P_n (n : ℕ) : ∀ t : V, t ∈ T_n n → G.Walk t (f_n n t) :=
      (nextData n (seq n)).choose_spec.choose_spec.2.2.2.choose_spec.choose
    have hstep_spec (n : ℕ) :=
      (nextData n (seq n)).choose_spec.choose_spec.2.2.2.choose_spec.choose_spec
    let x_seq (t₀ : T₀) : ∀ n : ℕ, {v : V // v ∈ T_n n} :=
      Nat.rec ⟨t₀.1, t₀.2⟩ fun n prev ↦ ⟨f_n n prev.1, (hstep_spec n).1 prev.1 prev.2⟩
    have hx_inj : ∀ n, Function.Injective (fun t₀ : T₀ ↦ (x_seq t₀ n).1) := fun n ↦ by
      induction n with
      | zero => intro a b h; exact Subtype.ext h
      | succ n ih =>
        intro a b h
        exact ih ((hstep_spec n).2.1 (x_seq a n).2 (x_seq b n).2 h)
    have hray_ex : ∀ t₀ : T₀, ∃ r : G.Ray,
        (∀ t, ∃ n, r.1 t ∈ (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support ∧ r.1 t ∈ Reg n) ∧
        r.toEnd = ω := by
      intro t₀
      let seg (n : ℕ) : List V := (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support.dropLast
      have hpath (n : ℕ) := ((hstep_spec n).2.2.1 (x_seq t₀ n).1 (x_seq t₀ n).2).1
      have hlen (n : ℕ) := ((hstep_spec n).2.2.1 (x_seq t₀ n).1 (x_seq t₀ n).2).2
      have hseg_len (n : ℕ) : (seg n).length = (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).length := by
        simp [seg, Walk.length_support]
      have hseg_pos (n : ℕ) : 1 ≤ (seg n).length := by rw [hseg_len]; exact hlen n
      have hseg_nodup (n : ℕ) : (seg n).Nodup :=
        (hpath n).support_nodup.sublist (List.dropLast_sublist _)
      have hseg_sub_supp (n : ℕ) :
          ∀ v ∈ seg n, v ∈ (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support :=
        fun v hv ↦ List.dropLast_subset _ hv
      have hseg_ne_end (n : ℕ) : ∀ v ∈ seg n, v ≠ f_n n (x_seq t₀ n).1 := by
        intro v hv hveq
        have hsupp_eq : (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support =
            seg n ++ [f_n n (x_seq t₀ n).1] := by
          have hne : (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support ≠ [] := Walk.support_ne_nil _
          have hlast : (P_n n (x_seq t₀ n).1 (x_seq t₀ n).2).support.getLast hne =
              f_n n (x_seq t₀ n).1 := Walk.getLast_support _
          exact (List.dropLast_append_getLast hne).symm.trans (by rw [hlast])
        have hnd := (hpath n).support_nodup
        rw [hsupp_eq, List.nodup_append] at hnd
        exact hnd.2.2 v hv (f_n n (x_seq t₀ n).1) (List.mem_singleton.mpr rfl) hveq
      have hseg_in_Reg (n : ℕ) : ∀ v ∈ seg n, v ∈ Reg n := by
        intro v hv
        rcases (hstep_spec n).2.2.2.1 (x_seq t₀ n).1 (x_seq t₀ n).2 v (hseg_sub_supp n v hv) with
          rfl | heq | hmid
        · exact .inl (x_seq t₀ n).2
        · exact (hseg_ne_end n v hv heq).elim
        · exact .inr hmid
      have hseg_adj_in (n : ℕ) (j : ℕ) (hj : j + 1 < (seg n).length) :
          G.Adj ((seg n)[j]'(by omega)) ((seg n)[j + 1]'hj) := by
        let w := P_n n (x_seq t₀ n).1 (x_seq t₀ n).2
        have hlen_w : (seg n).length = w.length := hseg_len n
        have hlt1 : j < w.support.length := by rw [Walk.length_support]; omega
        have hlt2 : j + 1 < w.support.length := by rw [Walk.length_support]; omega
        have hget1 : (seg n)[j]'(by omega) = w.support[j]'hlt1 := List.getElem_dropLast _
        have hget2 : (seg n)[j + 1]'hj = w.support[j + 1]'hlt2 := List.getElem_dropLast _
        rw [hget1, hget2]
        exact walk_support_adj w j hlt2
      have hseg_adj_link (n : ℕ) :
          G.Adj ((seg n)[(seg n).length - 1]'(by have := hseg_pos n; omega))
            ((seg (n + 1))[0]'(by have := hseg_pos (n + 1); omega)) := by
        let w := P_n n (x_seq t₀ n).1 (x_seq t₀ n).2
        have hlen_w : w.length = (seg n).length := (hseg_len n).symm
        have hpos_w : 1 ≤ w.length := hlen n
        have h1 : (seg n)[(seg n).length - 1]'(by have := hseg_pos n; omega) =
            w.support[w.length - 1]'(by rw [Walk.length_support]; omega) := by
          rw [List.getElem_dropLast]
          congr 1; omega
        have h2 : (seg (n + 1))[0]'(by have := hseg_pos (n + 1); omega) =
            w.support[w.length]'(by rw [Walk.length_support]; omega) := by
          rw [List.getElem_dropLast]
          have hs0 : (P_n (n + 1) (x_seq t₀ (n + 1)).1 (x_seq t₀ (n + 1)).2).support[0]'(by
              rw [Walk.length_support]; omega) = (x_seq t₀ (n + 1)).1 := by
            have h := Walk.head_support (P_n (n + 1) (x_seq t₀ (n + 1)).1 (x_seq t₀ (n + 1)).2)
            rwa [List.head_eq_getElem] at h
          have hlast : w.support[w.length]'(by rw [Walk.length_support]; omega) =
              f_n n (x_seq t₀ n).1 := by
            have h := Walk.getLast_support w
            rw [List.getLast_eq_getElem] at h
            convert h using 2
            simp [Walk.length_support]
          rw [hs0, hlast]
        rw [h1, h2]
        have hadj := walk_support_adj w (w.length - 1) (by rw [Walk.length_support]; omega)
        convert hadj using 2; omega
      have hseg_disj : ∀ n₁ n₂, n₁ ≠ n₂ → ∀ v ∈ seg n₁, v ∉ seg n₂ := by
        intro n₁ n₂ hne v hv1 hv2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Set.disjoint_left.mp (hReg_disj hlt) (hseg_in_Reg n₁ v hv1) (hseg_in_Reg n₂ v hv2)
        · exact Set.disjoint_left.mp (hReg_disj hgt) (hseg_in_Reg n₂ v hv2) (hseg_in_Reg n₁ v hv1)
      obtain ⟨r, hr_mem, hr_tail⟩ :=
        ray_of_disjoint_segments seg hseg_pos hseg_nodup hseg_adj_in hseg_adj_link hseg_disj
      refine ⟨r, fun t ↦ ?_, ?_⟩
      · obtain ⟨n, hn⟩ := hr_mem t
        exact ⟨n, hseg_sub_supp n _ hn, hseg_in_Reg n _ hn⟩
      · rw [GraphEnd.eq_iff_endComponent_eq]
        intro K hK
        obtain ⟨N, hN⟩ := exists_subset_ball_of_finite hconn v₀ hK
        have hKN : K ⊆ K_n N := hN.trans Set.subset_union_right
        have hdisjKD : Disjoint K (D_n N : Set V) :=
          Set.disjoint_left.mpr fun _ hxK hxD ↦ (D_n N).notMem_of_mem hxD (hKN hxK)
        have hDN_sub : (D_n N : Set V) ⊆ (ω.endComponent hK : Set V) :=
          endComponent_subset_of_disjoint ω hK (hK_fin N) hdisjKD
        obtain ⟨M, hM⟩ := hr_tail (N + 1)
        change r.endComponent hK = ω.endComponent hK
        rw [r.endComponent_eq_iff hK]
        refine ⟨M, fun t ht ↦ ?_⟩
        obtain ⟨n, hn, hrt⟩ := hM t ht
        have hrt_Reg : r.1 t ∈ Reg n := hseg_in_Reg n _ hrt
        have hrt_DN : r.1 t ∈ (D_n N : Set V) := by
          rcases eq_or_lt_of_le hn with rfl | hgt
          · exact (Set.union_subset (hT_succ_sub_D N) (hC_succ_sub_D N)) (hReg_sub (N + 1) hrt_Reg)
          · exact hC_succ_sub_D N (hTC_sub_C hgt (hReg_sub n hrt_Reg))
        exact hDN_sub hrt_DN
    choose ray hray_mem hray_end using hray_ex
    have hray_disj : ∀ t₁ t₂ : T₀, t₁ ≠ t₂ →
        Disjoint (Set.range (ray t₁).1) (Set.range (ray t₂).1) := by
      intro t₁ t₂ hne
      rw [Set.disjoint_left]
      rintro v ⟨a, rfl⟩ ⟨b, hb⟩
      obtain ⟨n₁, hp₁, hR₁⟩ := hray_mem t₁ a
      obtain ⟨n₂, hp₂, hR₂⟩ := hray_mem t₂ b
      have hnEq : n₁ = n₂ := by
        by_contra hn_ne
        rcases lt_or_gt_of_ne hn_ne with hlt | hgt
        · exact Set.disjoint_left.mp (hReg_disj hlt) hR₁ (hb ▸ hR₂)
        · exact Set.disjoint_left.mp (hReg_disj hgt) (hb ▸ hR₂) hR₁
      subst hnEq
      have hxne : (x_seq t₁ n₁).1 ≠ (x_seq t₂ n₁).1 := fun h ↦ hne (hx_inj n₁ h)
      exact (hstep_spec n₁).2.2.2.2 (x_seq t₁ n₁).1 (x_seq t₁ n₁).2
        (x_seq t₂ n₁).1 (x_seq t₂ n₁).2 hxne _ hp₁ (hb ▸ hp₂)
    have hray_inj : Function.Injective ray := fun t₁ t₂ heq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hray_disj t₁ t₂ hne) ⟨0, rfl⟩ (heq ▸ ⟨0, rfl⟩)
    let R : Set G.Ray := Set.range ray
    have hR_le : R.encard ≤ ω.endSize :=
      GraphEnd.le_endSize_of_pairwise_disjoint
        (by rintro _ ⟨t₀, rfl⟩; exact hray_end t₀)
        (by
          rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ hne
          exact hray_disj t₁ t₂ (fun h ↦ hne (congrArg ray h)))
    have hR_card : R.encard = (T₀.ncard : ℕ∞) := by
      have : Finite T₀ := hT₀fin.to_subtype
      have h1 : R.encard = (Set.univ : Set T₀).encard := by
        dsimp only [R]; rw [← Set.image_univ]; exact hray_inj.injOn.encard_image
      rw [h1, Set.encard_univ, ENat.card_coe_set_eq, hT₀fin.cast_ncard_eq]
    have hle_m : (T₀.ncard : ℕ∞) ≤ (m : ℕ∞) := hR_card ▸ hR_le.trans hsize
    have hle_m' : T₀.ncard ≤ m := by exact_mod_cast hle_m
    omega

end EndMenger

end SimpleGraph
