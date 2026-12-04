module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.IntervalGluing

/-!
# Precolored Proper Conflict-Free List Colorings and Vertex-Cut Gluing

Defines single-vertex precolored proper conflict-free list colorings
(`SimpleGraph.IsPrecoloredPCFListColoring`), establishes bidirectional bridges with
`SimpleGraph.IsIntervalExtensionColoring` and `SimpleGraph.IsProperConflictFreeListColorable`, and
proves binary vertex-cut separator degree bounds and coloring gluing lemmas on finite simple graphs.

## Main declarations

- **Precolored PCF list colorings and interval bridges**:
  `SimpleGraph.IsPrecoloredPCFListColoring`,
  `SimpleGraph.isPrecoloredPCFListColoring_def`,
  `SimpleGraph.isPrecoloredPCFListColoring_iff`,
  `SimpleGraph.IsPrecoloredPCFListColoring.comp_equiv_symm`,
  `SimpleGraph.IsIntervalExtensionColoring.isPrecoloredPCFListColoring`,
  `SimpleGraph.IsPrecoloredPCFListColoring.isIntervalExtensionColoring`,
  `SimpleGraph.AdmitsIntervalExtension.isProperConflictFreeListColorable`.
- **Vertex-cut degree bounds and coloring gluing**:
  `SimpleGraph.card_subtype_lt_of_nonempty_diff`,
  `SimpleGraph.ncard_neighborSet_induce_le`,
  `SimpleGraph.ncard_neighborSet_induce_eq_of_vertex_cut`,
  `SimpleGraph.exists_adj_cut_of_connected`,
  `SimpleGraph.ncard_neighborSet_induce_add_one_le_of_vertex_cut`,
  `SimpleGraph.glueVertexCutPrecoloredSame`,
  `SimpleGraph.glueVertexCutPrecoloredOther`,
  `SimpleGraph.glueVertexCutPCF`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Precolored PCF List Colorings and Interval-Extension Bridges -/

section PrecoloredBridges

variable {V W C : Type*}

/-- Instance-free predicate for a single-vertex precolored proper conflict-free list coloring of a
simple graph `G` at `(v₀, a₀, ξ₀)` (`SimpleGraph.IsPrecoloredPCFListColoring`):
`c v₀ = a₀`, every `v ≠ v₀` satisfies `c v ∈ L v` and admits a unique neighbor color in `G`, `c` is
proper on all edges of `G`, and every neighbor of `v₀` avoids `ξ₀`. -/
def IsPrecoloredPCFListColoring (G : SimpleGraph V) (L : V → Finset C)
    (v₀ : V) (a₀ ξ₀ : C) (c : V → C) : Prop :=
  c v₀ = a₀ ∧
    (∀ v : V, v ≠ v₀ → c v ∈ L v) ∧
    (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
    (∀ v : V, v ≠ v₀ → (∃ u : V, G.Adj v u) → ∃ α : C, ∃! u : V, G.Adj v u ∧ c u = α) ∧
    (∀ u : V, G.Adj v₀ u → c u ≠ ξ₀)

/-- Definitional expansion of `SimpleGraph.IsPrecoloredPCFListColoring`. -/
lemma isPrecoloredPCFListColoring_def (G : SimpleGraph V) (L : V → Finset C)
    (v₀ : V) (a₀ ξ₀ : C) (c : V → C) :
    G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c =
      (c v₀ = a₀ ∧
        (∀ v : V, v ≠ v₀ → c v ∈ L v) ∧
        (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
        (∀ v : V, v ≠ v₀ → (∃ u : V, G.Adj v u) → ∃ α : C, ∃! u : V, G.Adj v u ∧ c u = α) ∧
        (∀ u : V, G.Adj v₀ u → c u ≠ ξ₀)) := rfl

/-- Unfolding characterization of `SimpleGraph.IsPrecoloredPCFListColoring`. -/
@[simp, grind =]
lemma isPrecoloredPCFListColoring_iff {G : SimpleGraph V} {L : V → Finset C}
    {v₀ : V} {a₀ ξ₀ : C} {c : V → C} :
    G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c ↔
      c v₀ = a₀ ∧
        (∀ v : V, v ≠ v₀ → c v ∈ L v) ∧
        (∀ u v : V, G.Adj u v → c u ≠ c v) ∧
        (∀ v : V, v ≠ v₀ → (∃ u : V, G.Adj v u) → ∃ α : C, ∃! u : V, G.Adj v u ∧ c u = α) ∧
        (∀ u : V, G.Adj v₀ u → c u ≠ ξ₀) := Iff.rfl

/-- Pushing forward a precolored PCF list coloring of `G.comap e.toEmbedding` along `e : W ≃ V`. -/
theorem IsPrecoloredPCFListColoring.comp_equiv_symm {G : SimpleGraph V} {L : V → Finset C}
    (e : W ≃ V) {w₀ : W} {v₀ : V} (hew₀ : e w₀ = v₀) {a₀ ξ₀ : C} {c : W → C}
    (hc : (G.comap e.toEmbedding).IsPrecoloredPCFListColoring (L ∘ e) w₀ a₀ ξ₀ c) :
    G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ (c ∘ e.symm) := by
  rcases hc with ⟨hc0, hcL, hprop, huniq, hξ⟩
  have hsymm0 : e.symm v₀ = w₀ := by rw [← hew₀, e.symm_apply_apply]
  refine ⟨by simp [hsymm0, hc0], ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hw : e.symm v ≠ w₀ := fun h ↦ hv (by rw [← hew₀, ← h, e.apply_symm_apply])
    simpa [Function.comp_apply] using hcL (e.symm v) hw
  · intro u v huv
    exact hprop (e.symm u) (e.symm v) (by simpa using huv)
  · intro v hv ⟨u, huv⟩
    have hw : e.symm v ≠ w₀ := fun h ↦ hv (by rw [← hew₀, ← h, e.apply_symm_apply])
    obtain ⟨α, z, ⟨hvz, hcz⟩, hz_uniq⟩ := huniq (e.symm v) hw ⟨e.symm u, by simpa using huv⟩
    refine ⟨α, e z, ⟨by simpa using hvz, by simpa using hcz⟩, fun y ⟨hvy, hcy⟩ ↦ ?_⟩
    have hy : e.symm y = z := hz_uniq (e.symm y) ⟨by simpa using hvy, hcy⟩
    simpa using congrArg e hy
  · intro u huv
    exact hξ (e.symm u) (by simpa [hew₀] using huv)

private lemma proper_of_interval_extension {m : ℕ} (hm : 3 ≤ m) {H : SimpleGraph (Fin m)}
    {a b : C} {c : Fin m → C} (h0_eq : c ⟨0, by omega⟩ = a) (hm_eq : c ⟨m - 1, by omega⟩ = b)
    (hba : b ≠ a)
    (hprop : ∀ x y : Fin m, H.Adj x y →
      ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ (y.val = 0 ∧ x.val + 1 = m) → c x ≠ c y)
    {u v : Fin m} (huv : H.Adj u v) : c u ≠ c v := by
  by_cases hr1 : u.val = 0 ∧ v.val + 1 = m
  · have hu : u = ⟨0, by omega⟩ := Fin.ext hr1.1
    have hv : v = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [congrArg c hu, congrArg c hv, h0_eq, hm_eq]; exact hba.symm
  · by_cases hr2 : v.val = 0 ∧ u.val + 1 = m
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hr2.1
      have hu : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [congrArg c hu, congrArg c hv, hm_eq, h0_eq]; exact hba
    · exact hprop u v huv hr1 hr2

private lemma unique_neighbor_at_last_root {m : ℕ} (hm : 3 ≤ m) {H : SimpleGraph (Fin m)}
    {a : C} {c : Fin m → C} (hroot : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩)
    (h0_eq : c ⟨0, by omega⟩ = a)
    (hη : ∀ z p : Fin m, z.val + 1 = m → 0 < p.val → p.val + 1 < m → H.Adj z p → c p ≠ a) :
    ∃ α : C, ∃! u : Fin m, H.Adj ⟨m - 1, by omega⟩ u ∧ c u = α := by
  refine ⟨a, ⟨0, by omega⟩, ⟨hroot.symm, h0_eq⟩, fun u ⟨hmu, hcu⟩ ↦ ?_⟩
  by_cases hu0 : u.val = 0
  · exact Fin.ext hu0
  · have hum_lt : u.val + 1 < m := by
      have hne : u.val ≠ m - 1 := fun h ↦ hmu.ne (Fin.ext (by dsimp; omega))
      have := u.isLt; omega
    exact False.elim (hη ⟨m - 1, by omega⟩ u (by dsimp; omega) (by omega) hum_lt hmu hcu)

/-- An `(a₀, b, ξ₀, a₀)`-interval extension coloring of `H` on `Fin m` ($m \ge 3$) with closing edge
$0 \sim_H m - 1$ and $b \in L(m - 1) \setminus \{a_0, \xi_0\}$ is a precolored PCF list coloring of
`H` at `(0, a₀, ξ₀)`. -/
theorem IsIntervalExtensionColoring.isPrecoloredPCFListColoring {m : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a₀ b ξ₀ : C} {c : Fin m → C}
    (hc : H.IsIntervalExtensionColoring L a₀ b ξ₀ a₀ c)
    (hroot : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩)
    (hbL : b ∈ L ⟨m - 1, by omega⟩) (hba : b ≠ a₀) (hbξ : b ≠ ξ₀) :
    H.IsPrecoloredPCFListColoring L ⟨0, by omega⟩ a₀ ξ₀ c := by
  rw [isIntervalExtensionColoring_iff_existsUnique] at hc
  rcases hc with ⟨_, hc0, hcm, hcL, hprop, huniq, hξ, hη⟩
  have h0_eq : c ⟨0, by omega⟩ = a₀ := hc0 ⟨0, by omega⟩ rfl
  have hm_eq : c ⟨m - 1, by omega⟩ = b := hcm ⟨m - 1, by omega⟩ (by dsimp; omega)
  refine ⟨h0_eq, ?_, fun u v huv ↦ proper_of_interval_extension hm h0_eq hm_eq hba hprop huv,
    ?_, ?_⟩
  · intro v hv
    have hv0 : 0 < v.val := by
      have : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      omega
    by_cases hvm : v.val + 1 = m
    · have hv_eq : v = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hv_eq, hm_eq]; exact hbL
    · exact hcL v hv0 (by have := v.isLt; omega)
  · intro v hv hex
    have hv0 : 0 < v.val := by
      have : v.val ≠ 0 := fun h ↦ hv (Fin.ext h)
      omega
    by_cases hvm : v.val + 1 = m
    · have hv_eq : v = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hv_eq]
      exact unique_neighbor_at_last_root hm hroot h0_eq hη
    · exact huniq v hv0 (by have := v.isLt; omega) hex
  · intro u h0u
    have hu0 : 0 < u.val := by
      have : u.val ≠ 0 := fun h ↦ h0u.ne (Fin.ext h).symm
      omega
    by_cases hum : u.val + 1 = m
    · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq, hm_eq]; exact hbξ
    · exact hξ ⟨0, by omega⟩ u rfl hu0 (by have := u.isLt; omega) h0u

/-- Conversely, any precolored PCF list coloring `c` of `H` on `Fin m` ($m \ge 3$) at `(0, a₀, ξ₀)`
is an `(a₀, c(m - 1), ξ₀, c(m - 1))`-interval extension coloring of `H`. -/
theorem IsPrecoloredPCFListColoring.isIntervalExtensionColoring {m : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {a₀ ξ₀ : C} {c : Fin m → C}
    (hc : H.IsPrecoloredPCFListColoring L ⟨0, by omega⟩ a₀ ξ₀ c) :
    H.IsIntervalExtensionColoring L a₀ (c ⟨m - 1, by omega⟩) ξ₀ (c ⟨m - 1, by omega⟩) c := by
  rcases hc with ⟨hc0, hcL, hprop, huniq, hξ⟩
  refine isIntervalExtensionColoring_iff_existsUnique.mpr ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0
    have hp : p = ⟨0, by omega⟩ := Fin.ext hp0
    rw [hp]; exact hc0
  · intro p hpm
    have hp : p = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp]
  · intro p hp0 _
    exact hcL p fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  · intro x y hxy _ _
    exact hprop x y hxy
  · intro p hp0 _ hex
    exact huniq p (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hex
  · intro z p hz0 _ _ hzp
    have hz : z = ⟨0, by omega⟩ := Fin.ext hz0
    rw [hz] at hzp
    exact hξ p hzp
  · intro z p hzm _ _ hzp
    have hz : z = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    intro heq
    exact hprop p z hzp.symm (heq.trans (congrArg c hz.symm))

/-- An `(a, b, b, a)`-interval extension of `H` on `Fin m` ($m \ge 3$) with closing edge
$0 \sim_H m - 1$, $a \in L(0)$, and $b \in L(m - 1) \setminus \{a\}$ yields a proper conflict-free
$L$-coloring of `H`. -/
theorem AdmitsIntervalExtension.isProperConflictFreeListColorable {m : ℕ} (hm : 3 ≤ m)
    {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] [DecidableEq C]
    {L : Fin m → Finset C} {a b : C}
    (hadm : H.AdmitsIntervalExtension L a b b a)
    (hroot : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩)
    (haL : a ∈ L ⟨0, by omega⟩) (hbL : b ∈ L ⟨m - 1, by omega⟩) (hba : b ≠ a) :
    H.IsProperConflictFreeListColorable L := by
  obtain ⟨c, hc⟩ := hadm
  obtain ⟨_, hc0, hcm, hcL, hprop, huniq, hξ, hη⟩ :=
    isIntervalExtensionColoring_iff_existsUnique.mp hc
  have h0_eq : c ⟨0, by omega⟩ = a := hc0 ⟨0, by omega⟩ rfl
  have hm_eq : c ⟨m - 1, by omega⟩ = b := hcm ⟨m - 1, by omega⟩ (by dsimp; omega)
  refine ⟨c, fun v ↦ ?_, fun {u v} huv ↦ proper_of_interval_extension hm h0_eq hm_eq hba hprop huv,
    fun v ↦ admitsUniqueColorAt_iff_existsUnique.mpr fun hex ↦ ?_⟩
  · by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv, h0_eq]; exact haL
    · by_cases hvm : v.val + 1 = m
      · have hv : v = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hv, hm_eq]; exact hbL
      · exact hcL v (by omega) (by have := v.isLt; omega)
  · by_cases hv0 : v.val = 0
    · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv]
      refine ⟨b, ⟨m - 1, by omega⟩, ⟨hroot, hm_eq⟩, fun u ⟨h0u, hcu⟩ ↦ ?_⟩
      by_cases hum : u.val + 1 = m
      · exact Fin.ext (by dsimp; omega)
      · have hu0 : 0 < u.val := by
          have hne : u.val ≠ 0 := fun h ↦ h0u.ne (Fin.ext h).symm
          omega
        exact False.elim (hξ ⟨0, by omega⟩ u rfl hu0 (by have := u.isLt; omega) h0u hcu)
    · by_cases hvm : v.val + 1 = m
      · have hv : v = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hv]
        exact unique_neighbor_at_last_root hm hroot h0_eq hη
      · exact huniq v (by omega) (by have := v.isLt; omega) hex

end PrecoloredBridges

/-! ### 2. Vertex-Cut Degree Bounds and Coloring Gluing -/

section VertexCutGluing

variable {V C : Type*}

/-- If $S_1 \cap S_2 = \{w\}$ and $S_2 \setminus \{w\}$ is nonempty, then $|S_1| < |V|$. -/
theorem card_subtype_lt_of_nonempty_diff [Fintype V] {S₁ S₂ : Set V} {w : V} [Fintype S₁]
    (hint : S₁ ∩ S₂ = {w}) (hne₂ : (S₂ \ {w}).Nonempty) :
    Fintype.card S₁ < Fintype.card V := by
  classical
  obtain ⟨y, hy₂, hyw⟩ := hne₂
  have hy_not : y ∉ S₁ := fun hy₁ ↦ by
    have : y ∈ ({w} : Set V) := hint ▸ ⟨hy₁, hy₂⟩
    exact hyw this
  exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : S₁ → V) Subtype.val_injective
    (b := y) fun ⟨⟨z, hz⟩, heq⟩ ↦ hy_not (by dsimp at heq; exact heq ▸ hz)

private lemma mem_side_of_adj_of_ne {G : SimpleGraph V} {S₁ S₂ : Set V} {w : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    {x y : V} (hx : x ∈ S₁) (hxw : x ≠ w) (hxy : G.Adj x y) : y ∈ S₁ := by
  by_contra hy_not
  have hy₂ : y ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov y).resolve_left hy_not
  have hw₁ : w ∈ S₁ := ((Set.ext_iff.mp hint w).mpr rfl).1
  have hyw : y ≠ w := fun h ↦ hy_not (h ▸ hw₁)
  exact hno_cross x ⟨hx, hxw⟩ y ⟨hy₂, hyw⟩ hxy

/-- Induced degree monotonicity in `Set.ncard` form on finite vertex types. -/
theorem ncard_neighborSet_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) (x : S) :
    ((G.induce S).neighborSet x).ncard ≤ (G.neighborSet x.1).ncard := by
  have hsub : Subtype.val '' ((G.induce S).neighborSet x) ⊆ G.neighborSet x.1 := by
    rintro _ ⟨y, hxy, rfl⟩; exact hxy
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Every non-cut vertex `x ∈ S₁ \ {w}` in a vertex-cut decomposition preserves its exact degree. -/
theorem ncard_neighborSet_induce_eq_of_vertex_cut {G : SimpleGraph V} {S₁ S₂ : Set V}
    {w : V} (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    (x : S₁) (hxw : x.1 ≠ w) :
    ((G.induce S₁).neighborSet x).ncard = (G.neighborSet x.1).ncard := by
  have himg : Subtype.val '' ((G.induce S₁).neighborSet x) = G.neighborSet x.1 := by
    ext y
    constructor
    · rintro ⟨z, hxz, rfl⟩; exact hxz
    · intro hxy
      exact ⟨⟨y, mem_side_of_adj_of_ne hcov hint hno_cross x.2 hxw hxy⟩, hxy, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- If `G.induce S` is connected, `w ∈ S`, and `S \ {w}` is nonempty, then `w` has at least one
neighbor in `S \ {w}`. -/
theorem exists_adj_cut_of_connected {G : SimpleGraph V} {S : Set V} {w : V}
    (hw : w ∈ S) (hne : (S \ {w}).Nonempty) (hconn : (G.induce S).Connected) :
    ∃ y ∈ S \ {w}, G.Adj w y := by
  obtain ⟨z, hzS, hzw⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected ⟨w, hw⟩ ⟨z, hzS⟩
  cases p with
  | nil => exact False.elim (hzw rfl)
  | @cons _ u _ hadj _ =>
    exact ⟨u.1, ⟨u.2, fun huw ↦ hadj.ne (Subtype.ext huw.symm)⟩, hadj⟩

/-- In a vertex-cut decomposition with connected right side `G.induce S₂` and nonempty
`S₂ \ {w}`, the cut vertex `w` loses at least $1$ degree in `G.induce S₁`. -/
theorem ncard_neighborSet_induce_add_one_le_of_vertex_cut [Finite V] {G : SimpleGraph V}
    {S₁ S₂ : Set V} {w : V} (hint : S₁ ∩ S₂ = {w}) (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂)
    (hne₂ : (S₂ \ {w}).Nonempty) (hconn₂ : (G.induce S₂).Connected) :
    ((G.induce S₁).neighborSet ⟨w, hw₁⟩).ncard + 1 ≤ (G.neighborSet w).ncard := by
  obtain ⟨y, ⟨hy₂, hyw⟩, hwy⟩ := exists_adj_cut_of_connected hw₂ hne₂ hconn₂
  have hy_not : y ∉ Subtype.val '' ((G.induce S₁).neighborSet ⟨w, hw₁⟩) := by
    rintro ⟨u, _, rfl⟩
    have : u.1 ∈ ({w} : Set V) := hint ▸ ⟨u.2, hy₂⟩
    exact hyw this
  have hsub : insert y (Subtype.val '' ((G.induce S₁).neighborSet ⟨w, hw₁⟩)) ⊆ G.neighborSet w := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨u, hwu, rfl⟩
    · exact hwy
    · exact hwu
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hy_not (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective] at hle
  omega

private noncomputable def glueVertexCutColoring {S₁ S₂ : Set V}
    (hcov : S₁ ∪ S₂ = Set.univ) (c₁ : S₁ → C) (c₂ : S₂ → C) (x : V) : C := by
  classical
  exact if hx : x ∈ S₁ then c₁ ⟨x, hx⟩
    else c₂ ⟨x, (Set.eq_univ_iff_forall.mp hcov x).resolve_left hx⟩

private lemma glueVertexCutColoring_left {S₁ S₂ : Set V} (hcov : S₁ ∪ S₂ = Set.univ)
    (c₁ : S₁ → C) (c₂ : S₂ → C) {x : V} (hx : x ∈ S₁) :
    glueVertexCutColoring hcov c₁ c₂ x = c₁ ⟨x, hx⟩ := by
  simp [glueVertexCutColoring, hx]

private lemma glueVertexCutColoring_right {S₁ S₂ : Set V} {w : V} (hcov : S₁ ∪ S₂ = Set.univ)
    (hint : S₁ ∩ S₂ = {w}) {hw₁ : w ∈ S₁} {hw₂ : w ∈ S₂} {c₁ : S₁ → C} {c₂ : S₂ → C}
    (hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩) {x : V} (hx : x ∈ S₂) :
    glueVertexCutColoring hcov c₁ c₂ x = c₂ ⟨x, hx⟩ := by
  by_cases hx₁ : x ∈ S₁
  · have hxw : x = w := by
      have : x ∈ ({w} : Set V) := hint ▸ ⟨hx₁, hx⟩
      exact this
    subst hxw
    rw [glueVertexCutColoring_left hcov c₁ c₂ hw₁, hagree]
  · simp [glueVertexCutColoring, hx₁]

private lemma glueVertexCutColoring_proper {G : SimpleGraph V} {S₁ S₂ : Set V} {w : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    {hw₁ : w ∈ S₁} {hw₂ : w ∈ S₂} {c₁ : S₁ → C} {c₂ : S₂ → C}
    (hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩)
    (hprop₁ : ∀ x y : S₁, (G.induce S₁).Adj x y → c₁ x ≠ c₁ y)
    (hprop₂ : ∀ x y : S₂, (G.induce S₂).Adj x y → c₂ x ≠ c₂ y)
    {u v : V} (huv : G.Adj u v) :
    glueVertexCutColoring hcov c₁ c₂ u ≠ glueVertexCutColoring hcov c₁ c₂ v := by
  by_cases hu₁ : u ∈ S₁
  · by_cases hv₁ : v ∈ S₁
    · rw [glueVertexCutColoring_left hcov c₁ c₂ hu₁, glueVertexCutColoring_left hcov c₁ c₂ hv₁]
      exact hprop₁ ⟨u, hu₁⟩ ⟨v, hv₁⟩ huv
    · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
      have huw : u = w := by
        by_contra hne
        exact hv₁ (mem_side_of_adj_of_ne hcov hint hno_cross hu₁ hne huv)
      subst huw
      rw [glueVertexCutColoring_right hcov hint hagree hw₂,
        glueVertexCutColoring_right hcov hint hagree hv₂]
      exact hprop₂ ⟨u, hw₂⟩ ⟨v, hv₂⟩ huv
  · have hu₂ : u ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov u).resolve_left hu₁
    have hv₂ : v ∈ S₂ := by
      by_contra hv_not
      have hv₁ : v ∈ S₁ := (Set.eq_univ_iff_forall.mp hcov v).resolve_right hv_not
      have hvw : v ≠ w := fun h ↦ hv_not (h ▸ hw₂)
      exact hu₁ (mem_side_of_adj_of_ne hcov hint hno_cross hv₁ hvw huv.symm)
    rw [glueVertexCutColoring_right hcov hint hagree hu₂,
      glueVertexCutColoring_right hcov hint hagree hv₂]
    exact hprop₂ ⟨u, hu₂⟩ ⟨v, hv₂⟩ huv

private lemma unique_neighbor_lift_side {G : SimpleGraph V} {S : Set V} {c : V → C} {cS : S → C}
    (hcS : ∀ z : S, c z.1 = cS z) {v : V} (hv : v ∈ S)
    (hall_S : ∀ y : V, G.Adj v y → y ∈ S)
    (huniq_S : (∃ u : S, (G.induce S).Adj ⟨v, hv⟩ u) →
      ∃ α : C, ∃! u : S, (G.induce S).Adj ⟨v, hv⟩ u ∧ cS u = α)
    (hex : ∃ u : V, G.Adj v u) :
    ∃ α : C, ∃! u : V, G.Adj v u ∧ c u = α := by
  obtain ⟨u₀, hvu₀⟩ := hex
  obtain ⟨α, z, ⟨hvz, hcz⟩, hz_uniq⟩ := huniq_S ⟨⟨u₀, hall_S u₀ hvu₀⟩, hvu₀⟩
  refine ⟨α, z.1, ⟨hvz, (hcS z).trans hcz⟩, fun y ⟨hvy, hcy⟩ ↦ ?_⟩
  have hyS : y ∈ S := hall_S y hvy
  have heq : (⟨y, hyS⟩ : S) = z := hz_uniq ⟨y, hyS⟩ ⟨hvy, (hcS ⟨y, hyS⟩).symm.trans hcy⟩
  exact congrArg Subtype.val heq

private lemma unique_neighbor_at_cut {G : SimpleGraph V} {S₁ S₂ : Set V} {w : V}
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    {hw₁ : w ∈ S₁} {hw₂ : w ∈ S₂} {c₁ : S₁ → C} {c₂ : S₂ → C}
    (hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩)
    {γ_w : C} {z₀ : S₁} (hwz₀ : (G.induce S₁).Adj ⟨w, hw₁⟩ z₀) (hcz₀ : c₁ z₀ = γ_w)
    (hz₀_uniq : ∀ u : S₁, (G.induce S₁).Adj ⟨w, hw₁⟩ u ∧ c₁ u = γ_w → u = z₀)
    (hξ₂ : ∀ u : S₂, (G.induce S₂).Adj ⟨w, hw₂⟩ u → c₂ u ≠ γ_w) :
    ∃ α : C, ∃! u : V, G.Adj w u ∧ glueVertexCutColoring hcov c₁ c₂ u = α := by
  refine ⟨γ_w, z₀.1, ⟨hwz₀, (glueVertexCutColoring_left hcov c₁ c₂ z₀.2).trans hcz₀⟩,
    fun y ⟨hwy, hcy⟩ ↦ ?_⟩
  by_cases hy₁ : y ∈ S₁
  · rw [glueVertexCutColoring_left hcov c₁ c₂ hy₁] at hcy
    exact congrArg Subtype.val (hz₀_uniq ⟨y, hy₁⟩ ⟨hwy, hcy⟩)
  · have hy₂ : y ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov y).resolve_left hy₁
    rw [glueVertexCutColoring_right hcov hint hagree hy₂] at hcy
    exact False.elim (hξ₂ ⟨y, hy₂⟩ hwy hcy)

/-- **Gluing two precolored PCF list colorings at the precolored cut vertex `w`**. -/
theorem glueVertexCutPrecoloredSame {G : SimpleGraph V} {L : V → Finset C} {S₁ S₂ : Set V}
    {w : V} {a₀ ξ₀ : C} (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂) {c₁ : S₁ → C} {c₂ : S₂ → C}
    (hc₁ : (G.induce S₁).IsPrecoloredPCFListColoring (fun x ↦ L x.1) ⟨w, hw₁⟩ a₀ ξ₀ c₁)
    (hc₂ : (G.induce S₂).IsPrecoloredPCFListColoring (fun x ↦ L x.1) ⟨w, hw₂⟩ a₀ ξ₀ c₂) :
    ∃ c : V → C, G.IsPrecoloredPCFListColoring L w a₀ ξ₀ c := by
  rcases hc₁ with ⟨hc₁0, hc₁L, hprop₁, huniq₁, hξ₁⟩
  rcases hc₂ with ⟨hc₂0, hc₂L, hprop₂, huniq₂, hξ₂⟩
  have hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩ := hc₁0.trans hc₂0.symm
  refine ⟨glueVertexCutColoring hcov c₁ c₂,
    (glueVertexCutColoring_left hcov c₁ c₂ hw₁).trans hc₁0, ?_,
    fun u v huv ↦ glueVertexCutColoring_proper hcov hint hno_cross hagree hprop₁ hprop₂ huv,
    ?_, ?_⟩
  · intro v hvw
    by_cases hv₁ : v ∈ S₁
    · rw [glueVertexCutColoring_left hcov c₁ c₂ hv₁]
      exact hc₁L ⟨v, hv₁⟩ fun h ↦ hvw (congrArg Subtype.val h)
    · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
      rw [glueVertexCutColoring_right hcov hint hagree hv₂]
      exact hc₂L ⟨v, hv₂⟩ fun h ↦ hvw (congrArg Subtype.val h)
  · intro v hvw hex
    by_cases hv₁ : v ∈ S₁
    · exact unique_neighbor_lift_side (fun z ↦ glueVertexCutColoring_left hcov c₁ c₂ z.2) hv₁
        (fun y hvy ↦ mem_side_of_adj_of_ne hcov hint hno_cross hv₁ hvw hvy)
        (huniq₁ ⟨v, hv₁⟩ fun h ↦ hvw (congrArg Subtype.val h)) hex
    · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
      exact unique_neighbor_lift_side (fun z ↦ glueVertexCutColoring_right hcov hint hagree z.2) hv₂
        (fun y hvy ↦ mem_side_of_adj_of_ne (Set.union_comm S₁ S₂ ▸ hcov)
          (Set.inter_comm S₁ S₂ ▸ hint) (fun a ha b hb h ↦ hno_cross b hb a ha h.symm) hv₂ hvw hvy)
        (huniq₂ ⟨v, hv₂⟩ fun h ↦ hvw (congrArg Subtype.val h)) hex
  · intro u hwu
    by_cases hu₁ : u ∈ S₁
    · rw [glueVertexCutColoring_left hcov c₁ c₂ hu₁]
      exact hξ₁ ⟨u, hu₁⟩ hwu
    · have hu₂ : u ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov u).resolve_left hu₁
      rw [glueVertexCutColoring_right hcov hint hagree hu₂]
      exact hξ₂ ⟨u, hu₂⟩ hwu

/-- **Gluing across a cut vertex `w ≠ v₀`**. -/
theorem glueVertexCutPrecoloredOther {G : SimpleGraph V} {L : V → Finset C} {S₁ S₂ : Set V}
    {v₀ w : V} {a₀ ξ₀ : C} (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂) (hv₀ : v₀ ∈ S₁) (hv₀w : v₀ ≠ w)
    (hconn₁ : (G.induce S₁).Connected) {c₁ : S₁ → C}
    (hc₁ : (G.induce S₁).IsPrecoloredPCFListColoring (fun x ↦ L x.1) ⟨v₀, hv₀⟩ a₀ ξ₀ c₁)
    (hc₂_ex : ∀ γ_w : C, ∃ c₂ : S₂ → C,
      (G.induce S₂).IsPrecoloredPCFListColoring (fun x ↦ L x.1) ⟨w, hw₂⟩ (c₁ ⟨w, hw₁⟩) γ_w c₂) :
    ∃ c : V → C, G.IsPrecoloredPCFListColoring L v₀ a₀ ξ₀ c := by
  rcases hc₁ with ⟨hc₁0, hc₁L, hprop₁, huniq₁, hξ₁⟩
  obtain ⟨y₁, ⟨hy₁S, _⟩, hwy₁⟩ := exists_adj_cut_of_connected hw₁ ⟨v₀, hv₀, hv₀w⟩ hconn₁
  obtain ⟨γ_w, z₀, ⟨hwz₀, hcz₀⟩, hz₀_uniq⟩ :=
    huniq₁ ⟨w, hw₁⟩ (fun h ↦ hv₀w (congrArg Subtype.val h).symm) ⟨⟨y₁, hy₁S⟩, hwy₁⟩
  obtain ⟨c₂, hc₂0, hc₂L, hprop₂, huniq₂, hξ₂⟩ := hc₂_ex γ_w
  have hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩ := hc₂0.symm
  refine ⟨glueVertexCutColoring hcov c₁ c₂,
    (glueVertexCutColoring_left hcov c₁ c₂ hv₀).trans hc₁0, ?_,
    fun u v huv ↦ glueVertexCutColoring_proper hcov hint hno_cross hagree hprop₁ hprop₂ huv,
    ?_, ?_⟩
  · intro v hvv₀
    by_cases hv₁ : v ∈ S₁
    · rw [glueVertexCutColoring_left hcov c₁ c₂ hv₁]
      exact hc₁L ⟨v, hv₁⟩ fun h ↦ hvv₀ (congrArg Subtype.val h)
    · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
      rw [glueVertexCutColoring_right hcov hint hagree hv₂]
      exact hc₂L ⟨v, hv₂⟩ fun h ↦ hv₁ (by
        have hv_eq : v = w := congrArg Subtype.val h
        exact hv_eq ▸ hw₁)
  · intro v hvv₀ hex
    by_cases hvw : v = w
    · subst hvw
      exact unique_neighbor_at_cut hcov hint hagree hwz₀ hcz₀ hz₀_uniq hξ₂
    · by_cases hv₁ : v ∈ S₁
      · exact unique_neighbor_lift_side (fun z ↦ glueVertexCutColoring_left hcov c₁ c₂ z.2) hv₁
          (fun y hvy ↦ mem_side_of_adj_of_ne hcov hint hno_cross hv₁ hvw hvy)
          (huniq₁ ⟨v, hv₁⟩ fun h ↦ hvv₀ (congrArg Subtype.val h)) hex
      · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
        exact unique_neighbor_lift_side
          (fun z ↦ glueVertexCutColoring_right hcov hint hagree z.2) hv₂
          (fun y hvy ↦ mem_side_of_adj_of_ne (Set.union_comm S₁ S₂ ▸ hcov)
            (Set.inter_comm S₁ S₂ ▸ hint) (fun a ha b hb h ↦ hno_cross b hb a ha h.symm)
            hv₂ hvw hvy)
          (huniq₂ ⟨v, hv₂⟩ fun h ↦ hvw (congrArg Subtype.val h)) hex
  · intro u hv₀u
    have hu₁ : u ∈ S₁ := mem_side_of_adj_of_ne hcov hint hno_cross hv₀ hv₀w hv₀u
    rw [glueVertexCutColoring_left hcov c₁ c₂ hu₁]
    exact hξ₁ ⟨u, hu₁⟩ hv₀u

/-- **Gluing a full PCF list coloring on `G.induce S₁` with a precolored PCF list coloring on
`G.induce S₂` at cut vertex `w`**. -/
theorem glueVertexCutPCF [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] [DecidableEq C]
    {L : V → Finset C} {S₁ S₂ : Set V} {w : V} [Fintype S₁] [DecidableRel (G.induce S₁).Adj]
    (hcov : S₁ ∪ S₂ = Set.univ) (hint : S₁ ∩ S₂ = {w})
    (hno_cross : ∀ x ∈ S₁ \ {w}, ∀ y ∈ S₂ \ {w}, ¬ G.Adj x y)
    (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂) (hne₁ : (S₁ \ {w}).Nonempty)
    (hconn₁ : (G.induce S₁).Connected)
    (hc₁_ex : (G.induce S₁).IsProperConflictFreeListColorable (fun x ↦ L x.1))
    (hc₂_ex : ∀ a_w γ_w : C, ∃ c₂ : S₂ → C,
      (G.induce S₂).IsPrecoloredPCFListColoring (fun x ↦ L x.1) ⟨w, hw₂⟩ a_w γ_w c₂) :
    G.IsProperConflictFreeListColorable L := by
  obtain ⟨c₁, hc₁L, hprop₁, huniq₁⟩ := hc₁_ex
  obtain ⟨y₁, ⟨hy₁S, _⟩, hwy₁⟩ := exists_adj_cut_of_connected hw₁ hne₁ hconn₁
  obtain ⟨γ_w, z₀, ⟨hwz₀, hcz₀⟩, hz₀_uniq⟩ :=
    (admitsUniqueColorAt_iff_existsUnique.mp (huniq₁ ⟨w, hw₁⟩)) ⟨⟨y₁, hy₁S⟩, hwy₁⟩
  obtain ⟨c₂, hc₂0, hc₂L, hprop₂, huniq₂, hξ₂⟩ := hc₂_ex (c₁ ⟨w, hw₁⟩) γ_w
  have hagree : c₁ ⟨w, hw₁⟩ = c₂ ⟨w, hw₂⟩ := hc₂0.symm
  refine ⟨glueVertexCutColoring hcov c₁ c₂, ?_,
    fun {u v} huv ↦ glueVertexCutColoring_proper hcov hint hno_cross hagree
      (fun _ _ h ↦ hprop₁ h) hprop₂ huv,
    fun v ↦ admitsUniqueColorAt_iff_existsUnique.mpr fun hex ↦ ?_⟩
  · intro v
    by_cases hv₁ : v ∈ S₁
    · rw [glueVertexCutColoring_left hcov c₁ c₂ hv₁]
      exact hc₁L ⟨v, hv₁⟩
    · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
      rw [glueVertexCutColoring_right hcov hint hagree hv₂]
      exact hc₂L ⟨v, hv₂⟩ fun h ↦ hv₁ (by
        have hv_eq : v = w := congrArg Subtype.val h
        exact hv_eq ▸ hw₁)
  · by_cases hvw : v = w
    · subst hvw
      exact unique_neighbor_at_cut hcov hint hagree hwz₀ hcz₀ hz₀_uniq hξ₂
    · by_cases hv₁ : v ∈ S₁
      · exact unique_neighbor_lift_side (fun z ↦ glueVertexCutColoring_left hcov c₁ c₂ z.2) hv₁
          (fun y hvy ↦ mem_side_of_adj_of_ne hcov hint hno_cross hv₁ hvw hvy)
          (admitsUniqueColorAt_iff_existsUnique.mp (huniq₁ ⟨v, hv₁⟩)) hex
      · have hv₂ : v ∈ S₂ := (Set.eq_univ_iff_forall.mp hcov v).resolve_left hv₁
        exact unique_neighbor_lift_side
          (fun z ↦ glueVertexCutColoring_right hcov hint hagree z.2) hv₂
          (fun y hvy ↦ mem_side_of_adj_of_ne (Set.union_comm S₁ S₂ ▸ hcov)
            (Set.inter_comm S₁ S₂ ▸ hint) (fun a ha b hb h ↦ hno_cross b hb a ha h.symm)
            hv₂ hvw hvy)
          (huniq₂ ⟨v, hv₂⟩ fun h ↦ hvw (congrArg Subtype.val h)) hex

end VertexCutGluing

end SimpleGraph
