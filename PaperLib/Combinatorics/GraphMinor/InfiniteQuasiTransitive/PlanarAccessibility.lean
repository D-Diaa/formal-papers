module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking

/-!
# Planar Accessibility Base Cases and Grid-Strip Sharpness

Base cases (under standard Lean axioms) and hypothesis-sharpness counterexample for Dunwoody's
planar
accessibility
theorem on infinite locally finite simple graphs:

1. **At-most-one-ended and two-ended base cases**: every simple graph with at most one graph end
   is vacuously vertex-accessible (`SimpleGraph.isVertexAccessible_of_subsingleton_graphEnd`), and
   the two-ended integer Hasse path `SimpleGraph.hasse ℤ` is vertex-accessible with separator `{0}`
   of cardinality `1` (`SimpleGraph.isVertexAccessible_hasse_int`).
2. **Quasi-transitivity sharpness witness**: the disjoint union of planar grid strips
   $\bigsqcup_{n \in \mathbb{N}} (P_{n+1} \square P_{\mathbb{Z}})$ is locally finite and
   Wagner-planar (every connected finite minor embeds in a finite rectangular grid) yet is neither
   quasi-transitive nor vertex-accessible
   (`SimpleGraph.exists_locallyFinite_not_isQuasiTransitive_not_isVertexAccessible`).

## Main declarations

* `SimpleGraph.isVertexAccessible_of_subsingleton_graphEnd`
* `SimpleGraph.isVertexAccessible_hasse_int`
* `SimpleGraph.exists_locallyFinite_not_isQuasiTransitive_not_isVertexAccessible`
-/

@[expose] public section

namespace SimpleGraph

/-- Base case (under standard Lean axioms) for Dunwoody's vertex-accessibility theorem: every simple
graph with at most
one graph end (including every finite graph and every one-ended graph such as `completeGraph ℕ`)
is vacuously vertex-accessible. -/
theorem isVertexAccessible_of_subsingleton_graphEnd {V : Type*} (G : SimpleGraph V)
    [Subsingleton G.GraphEnd] : G.IsVertexAccessible :=
  ⟨0, fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim⟩

private lemma hasse_int_end_eq_pos_or_neg (ω : (hasse ℤ).GraphEnd) :
    ω = hasseIntPosRay.toEnd ∨ ω = hasseIntNegRay.toEnd := by
  induction ω using GraphEnd.ind with
  | h r =>
    have hstep : ∀ B : ℤ, 0 ≤ B →
        (∃ N : ℕ, ∀ n ≥ N, B < r.1 n) ∨ (∃ N : ℕ, ∀ n ≥ N, r.1 n < -B) := fun B _ ↦ by
      obtain ⟨N, hN⟩ := r.eventually_notMem_of_finite (Set.finite_Icc (-B) B)
      have hout (n : ℕ) (hn : N ≤ n) : B < r.1 n ∨ r.1 n < -B := by
        have hm := hN n hn; simp only [Set.mem_Icc, not_and_or, not_le] at hm; exact hm.symm
      rcases hout N le_rfl with hpos | hneg
      · left; refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction d with
        | zero => simpa using hpos
        | succ d ih =>
          have hadj := adj_hasse_int_iff.mp (r.adj (N + d))
          have ih' := ih (Nat.le_add_right N d)
          rcases hout (N + d + 1) (by omega) with h | h
          · exact h
          · rcases hadj with h1 | h1 <;> omega
      · right; refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        induction d with
        | zero => simpa using hneg
        | succ d ih =>
          have hadj := adj_hasse_int_iff.mp (r.adj (N + d))
          have ih' := ih (Nat.le_add_right N d)
          rcases hout (N + d + 1) (by omega) with h | h
          · rcases hadj with h1 | h1 <;> omega
          · exact h
    have hstep_add : ∀ {K : Set ℤ} (a : ℤ) (d : ℕ)
        (havoid : ∀ j : ℕ, j ≤ d → a + (j : ℤ) ∉ K),
        (hasse ℤ).componentComplMk (by simpa using havoid 0 (Nat.zero_le d)) =
          (hasse ℤ).componentComplMk (havoid d le_rfl) := fun a d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro havoid
        exact (ih fun j hj ↦ havoid j (by omega)).trans
          ((hasse ℤ).componentComplMk_eq_of_adj _ _
            (adj_hasse_int_iff.mpr (.inl (by push_cast; omega))))
    have hconn_side : ∀ {K : Set ℤ} {x y : ℤ}
        (havoid : ∀ z : ℤ, min x y ≤ z → z ≤ max x y → z ∉ K),
        (hasse ℤ).componentComplMk (havoid x (min_le_left _ _) (le_max_left _ _)) =
          (hasse ℤ).componentComplMk (havoid y (min_le_right _ _) (le_max_right _ _)) := by
      intro K x y havoid
      rcases le_total x y with hxy | hyx
      · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
        have hEq : y = x + (d : ℤ) := by omega
        subst hEq; exact hstep_add x d fun j hj ↦ havoid _ (by omega) (by omega)
      · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hyx)
        have hEq : x = y + (d : ℤ) := by omega
        subst hEq; exact (hstep_add y d fun j hj ↦ havoid _ (by omega) (by omega)).symm
    rcases hstep 0 le_rfl with ⟨N₀, hN₀⟩ | ⟨N₀, hN₀⟩
    · left; rw [Ray.toEnd_eq_iff]; intro K hK
      obtain ⟨B, hB⟩ := (hK.insert (0 : ℤ)).bddAbove
      let M := max B 0
      obtain ⟨N₁, hN₁⟩ : ∃ N, ∀ n ≥ N, M < r.1 n := by
        rcases hstep M (le_max_right _ _) with h | ⟨N, hN⟩
        · exact h
        · have h1 := hN₀ (max N₀ N) (le_max_left _ _); have h2 := hN (max N₀ N) (le_max_right _ _)
          have : 0 ≤ M := le_max_right _ _; omega
      obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
      obtain ⟨N₃, hN₃⟩ := hasseIntPosRay.eventually_mem_endComponent hK
      let m := max (max N₁ N₂) (max N₃ (M.toNat + 1))
      have hm1 : M < r.1 m := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
      have hm2 : M < hasseIntPosRay.1 m := by
        change M < (m : ℤ); have : M.toNat + 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
        omega
      obtain ⟨_, hc1⟩ := hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
      obtain ⟨_, hc2⟩ := hN₃ m ((le_max_left _ _).trans (le_max_right _ _))
      have hmid := hconn_side (K := K) (x := r.1 m) (y := hasseIntPosRay.1 m) fun z hz1 _ hmem ↦ by
        have := hB (Set.mem_insert_of_mem _ hmem); have : B ≤ M := le_max_left _ _; omega
      exact hc1.symm.trans (hmid.trans hc2)
    · right; rw [Ray.toEnd_eq_iff]; intro K hK
      obtain ⟨B, hB⟩ := (hK.insert (0 : ℤ)).bddBelow
      let M := max (-B) 0
      obtain ⟨N₁, hN₁⟩ : ∃ N, ∀ n ≥ N, r.1 n < -M := by
        rcases hstep M (le_max_right _ _) with ⟨N, hN⟩ | h
        · have h1 := hN₀ (max N₀ N) (le_max_left _ _); have h2 := hN (max N₀ N) (le_max_right _ _)
          have : 0 ≤ M := le_max_right _ _; omega
        · exact h
      obtain ⟨N₂, hN₂⟩ := r.eventually_mem_endComponent hK
      obtain ⟨N₃, hN₃⟩ := hasseIntNegRay.eventually_mem_endComponent hK
      let m := max (max N₁ N₂) (max N₃ (M.toNat + 1))
      have hm1 : r.1 m < -M := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
      have hm2 : hasseIntNegRay.1 m < -M := by
        change -(m : ℤ) < -M
        have : M.toNat + 1 ≤ m := (le_max_right _ _).trans (le_max_right _ _); omega
      obtain ⟨_, hc1⟩ := hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
      obtain ⟨_, hc2⟩ := hN₃ m ((le_max_left _ _).trans (le_max_right _ _))
      have hmid := hconn_side (K := K) (x := r.1 m) (y := hasseIntNegRay.1 m) fun z _ hz2 hmem ↦ by
        have := hB (Set.mem_insert_of_mem _ hmem); have : -B ≤ M := le_max_left _ _; omega
      exact hc1.symm.trans (hmid.trans hc2)

/-- Under standard Lean axioms, nontrivial infinite base case for Dunwoody's planar accessibility
theorem:
`SimpleGraph.hasse ℤ` is vertex-accessible (its two distinct ends are separated by `{0}` of
cardinality `1`). -/
theorem isVertexAccessible_hasse_int : (hasse ℤ).IsVertexAccessible := by
  have hsep0 : hasseIntPosRay.toEnd.endComponent (Set.finite_singleton (0 : ℤ)) ≠
      hasseIntNegRay.toEnd.endComponent (Set.finite_singleton (0 : ℤ)) := fun hcomp ↦ by
    have hcomp' : hasseIntPosRay.endComponent (Set.finite_singleton (0 : ℤ)) =
        hasseIntNegRay.endComponent (Set.finite_singleton (0 : ℤ)) := hcomp
    obtain ⟨N₁, hN₁⟩ := hasseIntPosRay.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
    obtain ⟨N₂, hN₂⟩ := hasseIntNegRay.eventually_mem_endComponent (Set.finite_singleton (0 : ℤ))
    let m := max (max N₁ N₂) 1
    obtain ⟨_, hc1⟩ := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨_, hc2⟩ := hcomp' ▸ hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
    have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) 1
    let ι : (hasse ℤ).induce ({(0 : ℤ)}ᶜ) →g hasse ℤ := { toFun := Subtype.val, map_rel' := id }
    have hzero := (p.map ι).mem_support_hasse_of_min_le_of_le_max (z := (0 : ℤ))
      (by change min (m : ℤ) (-(m : ℤ)) ≤ 0; omega) (by change 0 ≤ max (m : ℤ) (-(m : ℤ)); omega)
    rw [Walk.support_map] at hzero
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := List.mem_map.mp hzero; exact hz rfl
  refine ⟨1, fun ω₁ ω₂ hne ↦ ⟨{0}, Set.finite_singleton 0, by simp, ?_⟩⟩
  rcases hasse_int_end_eq_pos_or_neg ω₁ with rfl | rfl <;>
  rcases hasse_int_end_eq_pos_or_neg ω₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact hsep0
  · exact hsep0.symm
  · exact (hne rfl).elim

private def gridStripGraph : SimpleGraph (Σ n : ℕ, Fin (n + 1) × ℤ) where
  Adj u v := match u, v with
    | ⟨n, i, m⟩, ⟨n', i', m'⟩ =>
      n = n' ∧ ((i.val = i'.val ∧ (hasse ℤ).Adj m m') ∨
        (m = m' ∧ (i.val + 1 = i'.val ∨ i'.val + 1 = i.val)))
  symm := ⟨by
    rintro ⟨n, i, m⟩ ⟨n', i', m'⟩ ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨rfl, .inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨rfl, .inr ⟨h1.symm, h2.symm⟩⟩⟩
  loopless := ⟨by
    rintro ⟨n, i, m⟩ ⟨_, ⟨_, h⟩ | ⟨_, h | h⟩⟩
    · exact (hasse ℤ).loopless.irrefl m h
    · omega
    · omega⟩

private lemma not_isVertexAccessible_gridStripGraph : ¬ gridStripGraph.IsVertexAccessible := by
  classical
  let G := gridStripGraph
  let posRay (n : ℕ) : G.Ray :=
    ⟨fun k ↦ ⟨n, 0, (k : ℤ)⟩, fun _ _ h ↦ Nat.cast_injective (congrArg (fun z ↦ z.2.2) h),
      fun k ↦ ⟨rfl, .inl ⟨rfl, adj_hasse_int_iff.mpr (.inl (Nat.cast_succ k).symm)⟩⟩⟩
  let negRay (n : ℕ) : G.Ray :=
    ⟨fun k ↦ ⟨n, 0, -(k : ℤ)⟩,
      fun _ _ h ↦ Nat.cast_injective (neg_injective (congrArg (fun z ↦ z.2.2) h)),
      fun k ↦ ⟨rfl, .inl ⟨rfl, adj_hasse_int_iff.mpr (.inr (by push_cast; omega))⟩⟩⟩
  rintro ⟨k, hk⟩
  have hsep : (posRay k).toEnd ≠ (negRay k).toEnd := by
    let K₀ : Set (Σ n : ℕ, Fin (n + 1) × ℤ) := (fun j : Fin (k + 1) ↦ ⟨k, j, 0⟩) '' Set.univ
    have hK₀ : K₀.Finite := (Set.finite_univ (α := Fin (k + 1))).image _
    intro heq; have hcomp := (Ray.toEnd_eq_iff.mp heq) hK₀
    obtain ⟨N₁, hN₁⟩ := (posRay k).eventually_mem_endComponent hK₀
    obtain ⟨N₂, hN₂⟩ := (negRay k).eventually_mem_endComponent hK₀
    let m := max (max N₁ N₂) 1
    obtain ⟨_, hc1⟩ := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨_, hc2⟩ := hcomp ▸ hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨p⟩ := ConnectedComponent.exact (hc1.trans hc2.symm)
    have hm : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) 1
    let ι : G.induce K₀ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
    have hcross : ∀ {a b : Σ n : ℕ, Fin (n + 1) × ℤ} (q : G.Walk a b),
        a.1 = k → min a.2.2 b.2.2 ≤ 0 → 0 ≤ max a.2.2 b.2.2 →
        ∃ w ∈ q.support, w.1 = k ∧ w.2.2 = 0 := by
      intro a b q; induction q with
      | nil => intro ha h1 h2; exact ⟨_, Walk.start_mem_support _, ha, by omega⟩
      | @cons x y c hxy q' ih =>
        intro hx h1 h2
        by_cases hx0 : x.2.2 = 0
        · exact ⟨x, Walk.start_mem_support _, hx, hx0⟩
        · cases x with | mk nx px =>
          cases y with | mk ny py =>
          obtain ⟨hEq, hstep⟩ := hxy; dsimp at hEq hx hx0 h1 h2; subst hEq
          have hzd : px.2 = py.2 ∨ px.2 + 1 = py.2 ∨ py.2 + 1 = px.2 :=
            hstep.elim (fun ⟨_, h⟩ ↦ .inr (adj_hasse_int_iff.mp h)) (fun ⟨h, _⟩ ↦ .inl h)
          have hstep_int : ∀ (a b d : ℤ), a ≠ 0 → (a = b ∨ a + 1 = b ∨ b + 1 = a) →
              (a ≤ 0 ∨ d ≤ 0) → (0 ≤ a ∨ 0 ≤ d) → (b ≤ 0 ∨ d ≤ 0) ∧ (0 ≤ b ∨ 0 ≤ d) := by
            intro a b d _ _ _ _; omega
          have ⟨h1', h2'⟩ := hstep_int px.2 py.2 c.2.2 hx0 hzd
            (min_le_iff.mp h1) (le_max_iff.mp h2)
          obtain ⟨w, hw, hwk, hw0⟩ := ih hx (min_le_iff.mpr h1') (le_max_iff.mpr h2')
          exact ⟨w, List.mem_cons_of_mem _ hw, hwk, hw0⟩
    obtain ⟨⟨w, hw⟩, hw_supp, hwk, hw0⟩ : ∃ z ∈ (p.map ι).support, z.1 = k ∧ z.2.2 = 0 :=
      hcross (p.map ι) rfl (by change min (m : ℤ) (-(m : ℤ)) ≤ 0; omega)
        (by change 0 ≤ max (m : ℤ) (-(m : ℤ)); omega)
    rw [Walk.support_map] at hw_supp
    obtain ⟨⟨⟨nk, j, mz⟩, hnot⟩, -, hEq⟩ := List.mem_map.mp hw_supp
    change (⟨nk, j, mz⟩ : Σ n : ℕ, Fin (n + 1) × ℤ) = ⟨w, hw⟩ at hEq
    rw [← hEq] at hwk hw0; dsimp at hwk hw0; subst hwk; subst hw0
    exact hnot ⟨j, trivial, rfl⟩
  obtain ⟨K, hK, hcard, hneq⟩ := hk hsep
  let cols : Set (Fin (k + 1)) := {j | ∃ z : ℤ, (⟨k, j, z⟩ : Σ n : ℕ, Fin (n + 1) × ℤ) ∈ K}
  have hcols_le : cols.ncard ≤ k := by
    let proj : (Σ n : ℕ, Fin (n + 1) × ℤ) → Option (Fin (k + 1)) := fun x ↦
      if h : x.1 = k then some (h ▸ x.2.1) else none
    have hsub : some '' cols ⊆ proj '' K := by
      rintro _ ⟨j, ⟨z, hz⟩, rfl⟩; exact ⟨⟨k, j, z⟩, hz, by simp [proj]⟩
    have h1 := Set.ncard_le_ncard hsub (hK.image proj)
    rw [Set.ncard_image_of_injective _ (Option.some_injective _)] at h1
    exact h1.trans ((Set.ncard_image_le hK).trans hcard)
  have hex_col : ∃ j₀ : Fin (k + 1), j₀ ∉ cols := by
    by_contra! hall; have hEq : cols = Set.univ := Set.eq_univ_of_forall hall
    rw [hEq, Set.ncard_univ, Nat.card_fin] at hcols_le; omega
  obtain ⟨j₀, hj₀⟩ := hex_col
  obtain ⟨B, hB⟩ := (hK.image fun x ↦ |x.2.2|).bddAbove
  let M : ℕ := B.toNat + 1
  have hM : ∀ (j : Fin (k + 1)) (z : ℤ), (M : ℤ) ≤ |z| →
      (⟨k, j, z⟩ : Σ n : ℕ, Fin (n + 1) × ℤ) ∉ K := fun j z hz hmem ↦ by
    have := hB ⟨⟨k, j, z⟩, hmem, rfl⟩; dsimp at this; omega
  obtain ⟨N₁, hN₁⟩ := (posRay k).eventually_mem_endComponent hK
  obtain ⟨N₂, hN₂⟩ := (negRay k).eventually_mem_endComponent hK
  let m := max (max N₁ N₂) M
  have hmM : (M : ℤ) ≤ (m : ℤ) := by exact_mod_cast le_max_right (max N₁ N₂) M
  obtain ⟨_, hc1⟩ := hN₁ m ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨_, hc2⟩ := hN₂ m ((le_max_right _ _).trans (le_max_left _ _))
  have hcol_avoid (z : ℤ) : (⟨k, j₀, z⟩ : Σ n : ℕ, Fin (n + 1) × ℤ) ∉ K := fun hz ↦ hj₀ ⟨z, hz⟩
  have hhoriz (z : ℤ) (hz : (M : ℤ) ≤ |z|) : ∀ (t : ℕ) (ht : t < k + 1),
      G.componentComplMk (hM 0 z hz) = G.componentComplMk (hM ⟨t, ht⟩ z hz) := fun t ↦ by
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans
        (G.componentComplMk_eq_of_adj _ _ ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩)
  have hvert : ∀ d : ℕ,
      G.componentComplMk (hcol_avoid (-(m : ℤ))) =
        G.componentComplMk (hcol_avoid (-(m : ℤ) + (d : ℤ))) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      exact ih.trans (G.componentComplMk_eq_of_adj _ _
        ⟨rfl, .inl ⟨rfl, adj_hasse_int_iff.mpr (.inl (by push_cast; omega))⟩⟩)
  have h1 := hhoriz (m : ℤ) (by rw [abs_of_nonneg (by omega)]; exact hmM) j₀.val j₀.isLt
  have h2 := hhoriz (-(m : ℤ)) (by rw [abs_neg, abs_of_nonneg (by omega)]; exact hmM) j₀.val j₀.isLt
  have hmk : ∀ {a b : ℤ}, a = b →
      G.componentComplMk (hcol_avoid a) = G.componentComplMk (hcol_avoid b) := by
    rintro a _ rfl; rfl
  have h3 : G.componentComplMk (hcol_avoid (-(m : ℤ))) = G.componentComplMk (hcol_avoid (m : ℤ)) :=
    (hvert (2 * m)).trans (hmk (by push_cast; omega))
  exact hneq (hc1.symm.trans (h1.trans (h3.symm.trans (h2.symm.trans hc2))))

private lemma isMinor_rectGridGraph_of_isMinor_gridStripGraph {W : Type*} [Finite W] [Nonempty W]
    {H : SimpleGraph W} (hH : H.Connected) (hmin : IsMinor H gridStripGraph) :
    ∃ m n : ℕ, IsMinor H (Combinatorics.Grid.rectGridGraph m n) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff _ _).mp hmin
  let r : W → Σ n : ℕ, Fin (n + 1) × ℤ := fun u ↦ (hB.nonempty u).some
  have hr : ∀ u, r u ∈ B u := fun u ↦ (hB.nonempty u).some_mem
  have hex : ∀ p : {q : W × W // H.Adj q.1 q.2}, ∃ a ∈ B p.1.1, ∃ b ∈ B p.1.2,
      gridStripGraph.Adj a b := fun p ↦ hB.exists_adj p.2
  let x : ∀ {u v : W}, H.Adj u v → Σ n : ℕ, Fin (n + 1) × ℤ := fun {u v} h ↦
    (hex ⟨(u, v), h⟩).choose
  let y : ∀ {u v : W}, H.Adj u v → Σ n : ℕ, Fin (n + 1) × ℤ := fun {u v} h ↦
    (hex ⟨(u, v), h⟩).choose_spec.2.choose
  have hx : ∀ {u v : W} (h : H.Adj u v), x h ∈ B u := fun {u v} h ↦
    (hex ⟨(u, v), h⟩).choose_spec.1
  have hy : ∀ {u v : W} (h : H.Adj u v), y h ∈ B v := fun {u v} h ↦
    (hex ⟨(u, v), h⟩).choose_spec.2.choose_spec.1
  have hxy : ∀ {u v : W} (h : H.Adj u v), gridStripGraph.Adj (x h) (y h) := fun {u v} h ↦
    (hex ⟨(u, v), h⟩).choose_spec.2.choose_spec.2
  let T (u : W) : Set ↥(B u) :=
    {⟨r u, hr u⟩} ∪ {t | ∃ (v : W) (h : H.Adj u v), t = ⟨x h, hx h⟩} ∪
      {t | ∃ (v : W) (h : H.Adj v u), t = ⟨y h, hy h⟩}
  have hT_fin (u : W) : (T u).Finite := by
    refine ((Set.finite_singleton _).union ?_).union ?_
    · refine Set.Finite.subset ((Set.finite_univ (α := {v : W // H.Adj u v})).image
        fun v ↦ ⟨x v.2, hx v.2⟩) ?_
      rintro t ⟨v, h, rfl⟩; exact ⟨⟨v, h⟩, trivial, rfl⟩
    · refine Set.Finite.subset ((Set.finite_univ (α := {v : W // H.Adj v u})).image
        fun v ↦ ⟨y v.2, hy v.2⟩) ?_
      rintro t ⟨v, h, rfl⟩; exact ⟨⟨v, h⟩, trivial, rfl⟩
  let walkTo (u : W) (t : ↥(B u)) : (gridStripGraph.induce (B u)).Walk ⟨r u, hr u⟩ t :=
    ((hB.connected u).preconnected ⟨r u, hr u⟩ t).some
  let B' (u : W) : Set (Σ n : ℕ, Fin (n + 1) × ℤ) :=
    ⋃ t ∈ T u, Subtype.val '' {z | z ∈ (walkTo u t).support}
  have hB'_sub (u : W) : B' u ⊆ B u := by
    rintro _ ⟨_, ⟨t, rfl⟩, _, ⟨_, rfl⟩, z, _, rfl⟩; exact z.2
  have hB'_fin (u : W) : (B' u).Finite :=
    (hT_fin u).biUnion fun t _ ↦ ((walkTo u t).support.finite_toSet).image Subtype.val
  have hB'_mem_of_T (u : W) {t : ↥(B u)} (ht : t ∈ T u) : t.1 ∈ B' u :=
    Set.mem_biUnion ht ⟨t, Walk.end_mem_support _, rfl⟩
  have hB'_conn (u : W) : (gridStripGraph.induce (B' u)).Connected := by
    have hr' : r u ∈ B' u := hB'_mem_of_T u (.inl (.inl rfl))
    have hreach_walk : ∀ {a b : ↥(B u)} (w : (gridStripGraph.induce (B u)).Walk a b)
        (hw : ∀ z ∈ w.support, z.1 ∈ B' u),
        (gridStripGraph.induce (B' u)).Reachable ⟨a.1, hw a w.start_mem_support⟩
          ⟨b.1, hw b w.end_mem_support⟩ := by
      intro a b w; induction w with
      | nil => intro _; exact .refl _
      | @cons p q s hpq w' ih =>
        intro hw
        have h1 : (gridStripGraph.induce (B' u)).Adj ⟨p.1, hw p (Walk.start_mem_support _)⟩
            ⟨q.1, hw q (List.mem_cons_of_mem p w'.start_mem_support)⟩ := hpq
        exact h1.reachable.trans (ih fun z hz ↦ hw z (List.mem_cons_of_mem p hz))
    have hreach : ∀ v : ↥(B' u), (gridStripGraph.induce (B' u)).Reachable ⟨r u, hr'⟩ v := by
      rintro ⟨v, hv⟩
      obtain ⟨t, ht, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hv
      exact hreach_walk ((walkTo u t).takeUntil z hz) fun w hw ↦
        Set.mem_biUnion ht ⟨w, (walkTo u t).support_takeUntil_subset_support hz hw, rfl⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨r u, hr'⟩⟩⟩
  have hfst_walk : ∀ {a b : Σ n : ℕ, Fin (n + 1) × ℤ},
      gridStripGraph.Reachable a b → a.1 = b.1 := by
    rintro a b ⟨w⟩; induction w with
    | nil => rfl
    | @cons p q s hpq _ ih => exact hpq.1.trans ih
  obtain ⟨u₀⟩ := ‹Nonempty W›
  let n₀ : ℕ := (r u₀).1
  have hr_fst : ∀ u : W, (r u).1 = n₀ := fun u ↦ by
    obtain ⟨w⟩ := hH.preconnected u u₀
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      have h1 : (r a).1 = (x hab).1 := by
        obtain ⟨q⟩ := (hB.connected a).preconnected ⟨r a, hr a⟩ ⟨x hab, hx hab⟩
        exact hfst_walk ⟨q.map (Embedding.induce (B a)).toHom⟩
      have h2 : (y hab).1 = (r b).1 := by
        obtain ⟨q⟩ := (hB.connected b).preconnected ⟨y hab, hy hab⟩ ⟨r b, hr b⟩
        exact hfst_walk ⟨q.map (Embedding.induce (B b)).toHom⟩
      exact h1.trans ((hxy hab).1.trans (h2.trans ih))
  have hB'_fst : ∀ (u : W) {v}, v ∈ B' u → v.1 = n₀ := fun u {v} hv ↦ by
    obtain ⟨q⟩ := (hB'_conn u).preconnected ⟨v, hv⟩ ⟨r u, hB'_mem_of_T u (.inl (.inl rfl))⟩
    exact (hfst_walk ⟨q.map (Embedding.induce (B' u)).toHom⟩).trans (hr_fst u)
  let U : Set (Σ n : ℕ, Fin (n + 1) × ℤ) := ⋃ u : W, B' u
  have hU_fin : U.Finite := Set.finite_iUnion hB'_fin
  have hr_U : r u₀ ∈ U := Set.mem_iUnion.mpr ⟨u₀, hB'_mem_of_T u₀ (.inl (.inl rfl))⟩
  obtain ⟨a, ha⟩ := (hU_fin.image fun v ↦ v.2.2).bddBelow
  obtain ⟨b, hb⟩ := (hU_fin.image fun v ↦ v.2.2).bddAbove
  have hab_le : a ≤ b := (ha ⟨r u₀, hr_U, rfl⟩).trans (hb ⟨r u₀, hr_U, rfl⟩)
  let L : ℕ := (b - a).toNat + 1
  let φ (v : Σ n : ℕ, Fin (n + 1) × ℤ) : Fin (n₀ + 1) × Fin L :=
    (if h : v.1 = n₀ then h ▸ v.2.1 else 0,
      if h : a ≤ v.2.2 ∧ v.2.2 ≤ b then ⟨(v.2.2 - a).toNat, by omega⟩ else 0)
  have hφ_inj : ∀ {v₁ v₂}, v₁ ∈ U → v₂ ∈ U → φ v₁ = φ v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hv₂ hEq
    obtain ⟨u₁, hu₁⟩ := Set.mem_iUnion.mp hv₁
    obtain ⟨u₂, hu₂⟩ := Set.mem_iUnion.mp hv₂
    have hn₁ : v₁.1 = n₀ := hB'_fst u₁ hu₁
    have hn₂ : v₂.1 = n₀ := hB'_fst u₂ hu₂
    have hbd₁ : a ≤ v₁.2.2 ∧ v₁.2.2 ≤ b := ⟨ha ⟨v₁, hv₁, rfl⟩, hb ⟨v₁, hv₁, rfl⟩⟩
    have hbd₂ : a ≤ v₂.2.2 ∧ v₂.2.2 ≤ b := ⟨ha ⟨v₂, hv₂, rfl⟩, hb ⟨v₂, hv₂, rfl⟩⟩
    have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
    dsimp [φ] at h1 h2
    rw [dite_eq_left hn₁, dite_eq_left hn₂] at h1
    rw [dite_eq_left hbd₁, dite_eq_left hbd₂] at h2
    cases v₁ with | mk n₁ p₁ =>
    cases v₂ with | mk n₂ p₂ =>
    dsimp at hn₁ hn₂ hbd₁ hbd₂ h1 h2; subst hn₁; subst hn₂
    have hm : p₁.2 = p₂.2 := by
      have hv := congrArg Fin.val h2; dsimp at hv; omega
    exact congrArg (Sigma.mk n₀) (Prod.ext h1 hm)
  have hφ_adj : ∀ {v₁ v₂}, v₁ ∈ U → v₂ ∈ U → gridStripGraph.Adj v₁ v₂ →
      (Combinatorics.Grid.rectGridGraph (n₀ + 1) L).Adj (φ v₁) (φ v₂) := by
    intro v₁ v₂ hv₁ hv₂ hadj
    obtain ⟨u₁, hu₁⟩ := Set.mem_iUnion.mp hv₁
    obtain ⟨u₂, hu₂⟩ := Set.mem_iUnion.mp hv₂
    have hn₁ : v₁.1 = n₀ := hB'_fst u₁ hu₁
    have hn₂ : v₂.1 = n₀ := hB'_fst u₂ hu₂
    have hbd₁ : a ≤ v₁.2.2 ∧ v₁.2.2 ≤ b := ⟨ha ⟨v₁, hv₁, rfl⟩, hb ⟨v₁, hv₁, rfl⟩⟩
    have hbd₂ : a ≤ v₂.2.2 ∧ v₂.2.2 ≤ b := ⟨ha ⟨v₂, hv₂, rfl⟩, hb ⟨v₂, hv₂, rfl⟩⟩
    cases v₁ with | mk n₁ p₁ =>
    cases v₂ with | mk n₂ p₂ =>
    dsimp at hn₁ hn₂ hbd₁ hbd₂ hadj; subst hn₁; subst hn₂
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    dsimp [φ]
    simp only [↓reduceIte, dite_eq_left hbd₁, dite_eq_left hbd₂]
    rcases hadj.2 with ⟨hi, hm⟩ | ⟨hm, hi⟩
    · left; refine ⟨Fin.ext hi, ?_⟩
      rcases adj_hasse_int_iff.mp hm with h | h <;> [left; right] <;> omega
    · right; refine ⟨Fin.ext (by dsimp; omega), ?_⟩
      rcases hi with h | h <;> [left; right] <;> omega
  refine ⟨n₀ + 1, L, (isMinor_iff _ _).mpr ⟨fun u ↦ φ '' B' u,
    (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · intro u; exact ⟨φ (r u), r u, hB'_mem_of_T u (.inl (.inl rfl)), rfl⟩
  · intro u
    refine (connected_iff _).mpr ⟨?_, ⟨⟨φ (r u), r u, hB'_mem_of_T u (.inl (.inl rfl)), rfl⟩⟩⟩
    rintro ⟨_, v₁, hv₁, rfl⟩ ⟨_, v₂, hv₂, rfl⟩
    obtain ⟨w⟩ := (hB'_conn u).preconnected ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
    let f : gridStripGraph.induce (B' u) →g
        (Combinatorics.Grid.rectGridGraph (n₀ + 1) L).induce (φ '' B' u) :=
      { toFun := fun z ↦ ⟨φ z.1, z.1, z.2, rfl⟩
        map_rel' := fun {z₁ z₂} hz ↦
          hφ_adj (Set.mem_iUnion.mpr ⟨u, z₁.2⟩) (Set.mem_iUnion.mpr ⟨u, z₂.2⟩) hz }
    exact ⟨w.map f⟩
  · intro u₁ u₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hEq⟩
    have hv := hφ_inj (Set.mem_iUnion.mpr ⟨u₂, hv₂⟩) (Set.mem_iUnion.mpr ⟨u₁, hv₁⟩) hEq
    exact Set.disjoint_left.mp (hB.disjoint hne) (hB'_sub u₁ hv₁) (hv ▸ hB'_sub u₂ hv₂)
  · intro u v huv
    have hx' : x huv ∈ B' u := hB'_mem_of_T u (.inl (.inr ⟨v, huv, rfl⟩))
    have hy' : y huv ∈ B' v := hB'_mem_of_T v (.inr ⟨u, huv, rfl⟩)
    exact ⟨φ (x huv), ⟨x huv, hx', rfl⟩, φ (y huv), ⟨y huv, hy', rfl⟩,
      hφ_adj (Set.mem_iUnion.mpr ⟨u, hx'⟩) (Set.mem_iUnion.mpr ⟨v, hy'⟩) (hxy huv)⟩

private lemma isWagnerPlanar_gridStripGraph : gridStripGraph.IsWagnerPlanar := by
  refine ⟨fun h5 ↦ ?_, fun h33 ↦ ?_⟩
  · have hc5 : (completeGraph (Fin 5)).Connected :=
      (connected_iff _).mpr ⟨fun a b ↦ by
        by_cases h : a = b; · subst h; exact .refl _
        · exact (show (completeGraph (Fin 5)).Adj a b from h).reachable, ⟨0⟩⟩
    obtain ⟨m, n, hmn⟩ := isMinor_rectGridGraph_of_isMinor_gridStripGraph hc5 h5
    exact (isWagnerPlanar_rectGridGraph m n).not_isMinor_completeGraph_fin5 hmn
  · have hc33 : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected :=
      (connected_iff _).mpr ⟨fun a b ↦ by
        rcases a with i | i <;> rcases b with j | j
        · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr 0) from
            .inl ⟨rfl, rfl⟩).reachable.trans
            (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl j) from
            .inr ⟨rfl, rfl⟩).reachable
        · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) from
            .inl ⟨rfl, rfl⟩).reachable
        · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr i) (Sum.inl j) from
            .inr ⟨rfl, rfl⟩).reachable
        · exact (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr i) (Sum.inl 0) from
            .inr ⟨rfl, rfl⟩).reachable.trans
            (show (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr j) from
            .inl ⟨rfl, rfl⟩).reachable, ⟨Sum.inl 0⟩⟩
    obtain ⟨m, n, hmn⟩ := isMinor_rectGridGraph_of_isMinor_gridStripGraph hc33 h33
    exact (isWagnerPlanar_rectGridGraph m n).not_isMinor_completeBipartiteGraph_fin3 hmn

/-- Sharpness witness for Dunwoody's planar accessibility theorem: dropping quasi-transitivity
breaks vertex-accessibility even for locally finite Wagner-planar graphs (realized by the disjoint
union of planar grid strips $\bigsqcup_{n \in \mathbb{N}} (P_{n+1} \square P_{\mathbb{Z}})$). -/
theorem exists_locallyFinite_not_isQuasiTransitive_not_isVertexAccessible :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.IsWagnerPlanar ∧ ¬ G.IsQuasiTransitive ∧ ¬ G.IsVertexAccessible := by
  classical
  let G := gridStripGraph
  let nbrs (x : Σ n : ℕ, Fin (n + 1) × ℤ) : Finset (Σ k : ℕ, Fin (k + 1) × ℤ) :=
    match x with
    | ⟨n, i, m⟩ =>
      ({⟨n, i, m - 1⟩, ⟨n, i, m + 1⟩} : Finset _) ∪
        (if h : 0 < i.val then {⟨n, ⟨i.val - 1, by omega⟩, m⟩} else ∅) ∪
        (if h : i.val + 1 < n + 1 then {⟨n, ⟨i.val + 1, h⟩, m⟩} else ∅)
  have hmem_nbrs : ∀ (x y : Σ n : ℕ, Fin (n + 1) × ℤ), y ∈ nbrs x ↔ G.Adj x y := by
    rintro ⟨n, i, m⟩ ⟨n', i', m'⟩
    simp only [nbrs, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, G, gridStripGraph]
    constructor
    · rintro (((h | h) | h) | h)
      · cases h; exact ⟨rfl, .inl ⟨rfl, adj_hasse_int_iff.mpr (.inr (by omega))⟩⟩
      · cases h; exact ⟨rfl, .inl ⟨rfl, adj_hasse_int_iff.mpr (.inl rfl)⟩⟩
      · split_ifs at h with hi
        · rw [Finset.mem_singleton] at h; cases h
          exact ⟨rfl, .inr ⟨rfl, .inr (by dsimp; omega)⟩⟩
        · exact (Finset.notMem_empty _ h).elim
      · split_ifs at h with hi
        · rw [Finset.mem_singleton] at h; cases h; exact ⟨rfl, .inr ⟨rfl, .inl rfl⟩⟩
        · exact (Finset.notMem_empty _ h).elim
    · rintro ⟨rfl, ⟨hi, hm⟩ | ⟨rfl, h | h⟩⟩
      · have hi' : i' = i := Fin.ext hi.symm; subst hi'
        rcases adj_hasse_int_iff.mp hm with rfl | h
        · exact .inl (.inl (.inr rfl))
        · exact .inl (.inl (.inl (by congr 1; ext <;> [rfl; omega])))
      · right; rw [dite_eq_left (by omega), Finset.mem_singleton]
        exact congrArg (Sigma.mk n) (Prod.ext (Fin.ext h.symm) rfl)
      · left; right; rw [dite_eq_left (by omega), Finset.mem_singleton]
        exact congrArg (Sigma.mk n) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  have hLF : G.LocallyFinite := fun x ↦ Fintype.ofFinset (nbrs x) fun y ↦ hmem_nbrs x y
  let V := Σ k : ℕ, Fin (k + 1) × ℤ
  have hcard_interior (n : ℕ) (i : Fin (n + 1)) (m : ℤ) (h1 : 0 < i.val) (h2 : i.val < n) :
      (nbrs ⟨n, i, m⟩).card = 4 := by
    dsimp [nbrs]
    rw [dite_eq_left h1, dite_eq_left (by omega)]
    have h12 : (⟨n, i, m - 1⟩ : V) ≠ ⟨n, i, m + 1⟩ := fun h ↦ by
      have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
    have hdisj1 : Disjoint ({⟨n, i, m - 1⟩, ⟨n, i, m + 1⟩} : Finset V)
        ({⟨n, ⟨i.val - 1, by omega⟩, m⟩} : Finset V) := by
      rw [Finset.disjoint_singleton_right]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> (have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega)
    have hdisj2 : Disjoint (({⟨n, i, m - 1⟩, ⟨n, i, m + 1⟩} : Finset V) ∪
        {⟨n, ⟨i.val - 1, by omega⟩, m⟩}) ({⟨n, ⟨i.val + 1, by omega⟩, m⟩} : Finset V) := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rintro ((h | h) | h)
      · have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
      · have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
      · have := congrArg (fun u ↦ u.2.1.val) h; dsimp at this; omega
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_pair h12, Finset.card_singleton, Finset.card_singleton]
  have hcard_zero (n : ℕ) (hn : 0 < n) (m : ℤ) : (nbrs ⟨n, 0, m⟩).card = 3 := by
    have h0 : nbrs ⟨n, 0, m⟩ = ({⟨n, 0, m - 1⟩, ⟨n, 0, m + 1⟩} : Finset V) ∪
        {⟨n, ⟨1, by omega⟩, m⟩} := by
      simp [nbrs, hn]
    rw [h0]
    have h12 : (⟨n, 0, m - 1⟩ : V) ≠ ⟨n, 0, m + 1⟩ := fun h ↦ by
      have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega
    have hdisj : Disjoint ({⟨n, 0, m - 1⟩, ⟨n, 0, m + 1⟩} : Finset V)
        ({⟨n, ⟨1, by omega⟩, m⟩} : Finset V) := by
      rw [Finset.disjoint_singleton_right]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> (have := congrArg (fun u ↦ u.2.2) h; dsimp at this; omega)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h12, Finset.card_singleton]
  have hwalk_bound : ∀ {x y : V} (w : G.Walk x y),
      y.1 = x.1 ∧ x.2.1.val ≤ y.2.1.val + w.length ∧ y.2.1.val ≤ x.2.1.val + w.length := by
    intro x y w; induction w with
    | nil => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
    | @cons a b c hab w' ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      cases a with | mk na pa =>
      cases b with | mk nb pb =>
      obtain ⟨hEq, hstep⟩ := hab; dsimp at hEq h1 h2 h3 ⊢; subst hEq
      have hdiff : pa.1.val ≤ pb.1.val + 1 ∧ pb.1.val ≤ pa.1.val + 1 :=
        hstep.elim (fun ⟨h, _⟩ ↦ ⟨by omega, by omega⟩)
          (fun ⟨_, h⟩ ↦ h.elim (fun h ↦ by omega) (fun h ↦ by omega))
      change c.1 = na ∧ pa.1.val ≤ c.2.1.val + (w'.length + 1) ∧
        c.2.1.val ≤ pa.1.val + (w'.length + 1)
      exact ⟨h1, by omega, by omega⟩
  have hex_walk_zero : ∀ (n t : ℕ) (ht : t < n + 1),
      ∃ w : G.Walk ⟨n, ⟨t, ht⟩, 0⟩ ⟨n, 0, 0⟩, w.length = t := fun n t ↦ by
    induction t with
    | zero => intro _; exact ⟨.nil, rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : G.Adj ⟨n, ⟨t + 1, ht⟩, 0⟩ ⟨n, ⟨t, by omega⟩, 0⟩ := ⟨rfl, .inr ⟨rfl, .inr rfl⟩⟩
      exact ⟨.cons hadj w, by simp [hw]⟩
  have hnotQT : ¬ G.IsQuasiTransitive := fun hqt ↦ by
    let pt (k : ℕ) : V := ⟨2 * (k + 1), ⟨k + 1, by omega⟩, 0⟩
    have hdeg_iso : ∀ (f : G ≃g G) (x : V), (nbrs (f x)).card = (nbrs x).card := fun f x ↦ by
      have hbi : (nbrs x).image f = nbrs (f x) := by
        ext y; simp only [Finset.mem_image, hmem_nbrs]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact f.map_rel_iff.mpr hz
        · intro hy; refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
          exact f.map_rel_iff.mp (by rw [f.apply_symm_apply]; exact hy)
      rw [← hbi, Finset.card_image_of_injective _ f.injective]
    have hno_lt : ∀ {k₁ k₂ : ℕ} (f : G ≃g G), k₁ < k₂ → f (pt k₂) ≠ pt k₁ := by
      intro k₁ k₂ f hlt hf
      obtain ⟨w, hw⟩ := hex_walk_zero (2 * (k₁ + 1)) (k₁ + 1) (by omega)
      let y : V := f.symm ⟨2 * (k₁ + 1), 0, 0⟩
      let w' : G.Walk (pt k₂) y := (w.map f.symm.toHom).copy
        (by change f.symm (pt k₁) = pt k₂; rw [← hf, f.symm_apply_apply]) rfl
      have hbd := hwalk_bound w'
      have hlen : w'.length = k₁ + 1 := by simp [w', hw]
      have hy_deg : (nbrs y).card = 3 := by
        have := hdeg_iso f.symm ⟨2 * (k₁ + 1), 0, 0⟩
        rw [hcard_zero (2 * (k₁ + 1)) (by omega) 0] at this; exact this
      have hy_int_of : ∀ (z : V), z.1 = 2 * (k₂ + 1) → k₂ + 1 ≤ z.2.1.val + (k₁ + 1) →
          z.2.1.val ≤ k₂ + 1 + (k₁ + 1) → (nbrs z).card = 4 := by
        rintro ⟨ny, py⟩ rfl hle1 hle2; dsimp at hle1 hle2
        exact hcard_interior (2 * (k₂ + 1)) py.1 py.2 (by omega) (by omega)
      have hy_int : (nbrs y).card = 4 :=
        hy_int_of y hbd.1 (by dsimp [pt] at hbd; omega) (by dsimp [pt] at hbd; omega)
      omega
    have hinj : Function.Injective (fun k : ℕ ↦
        Quotient.mk (MulAction.orbitRel (G ≃g G) _) (pt k)) := by
      intro k₁ k₂ hq
      obtain ⟨f, hf⟩ := Quotient.exact hq; change f (pt k₂) = pt k₁ at hf
      rcases lt_trichotomy k₁ k₂ with h | h | h
      · exact (hno_lt f h hf).elim
      · exact h
      · exact (hno_lt f.symm h (by rw [← hf, f.symm_apply_apply])).elim
    have : Finite (MulAction.orbitRel.Quotient (G ≃g G) _) := hqt
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  exact ⟨Σ n : ℕ, Fin (n + 1) × ℤ, G, hLF, isWagnerPlanar_gridStripGraph,
    hnotQT, not_isVertexAccessible_gridStripGraph⟩

end SimpleGraph
