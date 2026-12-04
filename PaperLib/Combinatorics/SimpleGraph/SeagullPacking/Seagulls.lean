module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.SeagullPacking.Stehlik
public import PaperLib.Combinatorics.SimpleGraph.Fragment

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Set Neighborhoods, Anti-Matchings, Clique Capacity, and Seagull Packings

Foundational layer for Chudnovsky–Seymour seagull-packing theory on `SimpleGraph`:

1. **Set neighborhoods and mixed pairs (`\label{def:sp_seagull_invariants}` parts 1–2)**:
   reuses `SimpleGraph.externalNeighborSet` (`GraphTransport` / `Fragment`),
   `SimpleGraph.setClosedNeighborSet` (`Domination.Basic`), `SimpleGraph.IsCompleteBetween`, and
   `SimpleGraph.IsAntiCompleteBetween` (`VertexCritical`), provides singleton characterizations
   (`isCompleteBetween_singleton_left_iff`, `isAntiCompleteBetween_singleton_left_iff`), and
   introduces `PaperLib.SimpleGraph.IsMixedBetween`.
2. **Anti-matchings (`\label{def:sp_seagull_invariants}` part 3)**:
   `PaperLib.SimpleGraph.HasAntiMatching` and
   `PaperLib.SimpleGraph.HasAntiMatching.of_cliqueNum_add_two_mul_lt`.
3. **Clique capacity (`\label{def:sp_seagull_invariants}` part 4)**:
   `PaperLib.SimpleGraph.cliqueCompleteSet`, `PaperLib.SimpleGraph.cliqueAntiCompleteSet`,
   `PaperLib.SimpleGraph.cliqueMixedSet`, `PaperLib.SimpleGraph.cliqueUnmixedSet`,
   `PaperLib.SimpleGraph.cliqueCapacity`, and `PaperLib.SimpleGraph.two_mul_cliqueCapacity`.
4. **Seagull packings (`\label{def:sp_seagull_invariants}` part 5)**:
   `PaperLib.SimpleGraph.IsSeagull` and `PaperLib.SimpleGraph.HasSeagullPacking`, with `P_3` triple
   characterization and universal adjacency under $\alpha(G) \le 2$.
5. **Bounded deletion, necessity, base cases, $W_5$ obstruction, and contraction
   (`\label{prop:sp_seagull_necessity_and_base}`)**:
   - `PaperLib.SimpleGraph.IsVertexConnected.induce_compl_of_ncard_le` and
     `PaperLib.SimpleGraph.IsVertexConnected.induce_compl_sub_of_ncard_le` (reusing
     `SimpleGraph.IsVertexConnected.induce_compl` from `TauCeti`).
   - `PaperLib.SimpleGraph.HasSeagullPacking.necessity`.
   - `PaperLib.SimpleGraph.Connected.hasSeagullPacking_one_iff_ne_top` and
     `Connected.hasSeagullPacking_one_iff_isVertexConnected_and_hasAntiMatching`.
   - `PaperLib.SimpleGraph.wheelGraph_five_seagull_obstruction`.
   - `PaperLib.SimpleGraph.isMinor_completeSplitGraph_of_hasSeagullPacking`,
     `PaperLib.SimpleGraph.hasCliqueMinor_add_of_hasSeagullPacking_of_isClique`,
     `isMinor_completeSplitGraph_of_adj_of_seagulls_of_subset_setClosedNeighborSet`,
     and
     `hasCliqueMinor_five_of_isClique_three_of_indepNum_le_two_of_compl_iso_wheelGraph_five`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Set Neighborhoods and Mixed Pairs -/

section NeighborhoodsAndMixed

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every vertex set is contained in its closed set neighborhood. -/
theorem subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    A ⊆ G.setClosedNeighborSet A :=
  fun _ hv ↦ (G.mem_setClosedNeighborSet A _).mpr (Or.inl hv)

/-- The external neighborhood of a vertex set is contained in its closed set neighborhood. -/
theorem externalNeighborSet_subset_setClosedNeighborSet (G : SimpleGraph V) (A : Set V) :
    G.externalNeighborSet A ⊆ G.setClosedNeighborSet A := fun v hv ↦ by
  obtain ⟨_, a, ha, hav⟩ := (G.mem_externalNeighborSet_iff).mp hv
  exact (G.mem_setClosedNeighborSet A v).mpr (Or.inr ⟨a, ha, hav⟩)

/-- The closed set neighborhood `G.setClosedNeighborSet A` is `G.externalNeighborSet A ∪ A`. -/
theorem setClosedNeighborSet_eq_externalNeighborSet_union (G : SimpleGraph V) (A : Set V) :
    G.setClosedNeighborSet A = G.externalNeighborSet A ∪ A := by
  ext v
  by_cases hv : v ∈ A
  · simp [hv]
  · simp [mem_setClosedNeighborSet, mem_externalNeighborSet_iff, hv]

/-- A singleton `{v}` is complete to `B` iff `v` is adjacent to every vertex of `B`. -/
theorem isCompleteBetween_singleton_left_iff {v : V} {B : Set V} :
    G.IsCompleteBetween {v} B ↔ ∀ b ∈ B, G.Adj v b := by
  simp [IsCompleteBetween]

/-- A singleton `{v}` is anticomplete to `B` iff `v` is nonadjacent to every vertex of `B`. -/
theorem isAntiCompleteBetween_singleton_left_iff {v : V} {B : Set V} :
    G.IsAntiCompleteBetween {v} B ↔ ∀ b ∈ B, ¬ G.Adj v b := by
  simp [isAntiCompleteBetween_iff]

/-- A subset `A` is **mixed** on `B` in `G` if `A` is neither complete nor anticomplete to `B`. -/
@[expose]
def IsMixedBetween (G : SimpleGraph V) (A B : Set V) : Prop :=
  ¬ G.IsCompleteBetween A B ∧ ¬ G.IsAntiCompleteBetween A B

lemma isMixedBetween_def (G : SimpleGraph V) (A B : Set V) :
    IsMixedBetween G A B = (¬ G.IsCompleteBetween A B ∧ ¬ G.IsAntiCompleteBetween A B) := rfl

@[grind =]
theorem isMixedBetween_iff {A B : Set V} :
    IsMixedBetween G A B ↔ ¬ G.IsCompleteBetween A B ∧ ¬ G.IsAntiCompleteBetween A B := Iff.rfl

/-- `A` is mixed on `B` iff `A × B` contains both an adjacent pair and a nonadjacent pair. -/
theorem isMixedBetween_iff_exists {A B : Set V} :
    IsMixedBetween G A B ↔
      (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b) := by
  rw [isMixedBetween_iff, and_comm]
  exact and_congr (by simp [isAntiCompleteBetween_iff]) (by simp [IsCompleteBetween])

theorem isMixedBetween_comm {A B : Set V} :
    IsMixedBetween G A B ↔ IsMixedBetween G B A := by
  simp only [isMixedBetween_iff, isCompleteBetween_comm, isAntiCompleteBetween_comm]

theorem IsMixedBetween.symm {A B : Set V} (h : IsMixedBetween G A B) : IsMixedBetween G B A :=
  isMixedBetween_comm.mp h

@[simp]
theorem not_isMixedBetween_empty_left (G : SimpleGraph V) (B : Set V) :
    ¬ IsMixedBetween G ∅ B := by simp [isMixedBetween_iff_exists]

@[simp]
theorem not_isMixedBetween_empty_right (G : SimpleGraph V) (A : Set V) :
    ¬ IsMixedBetween G A ∅ := by simp [isMixedBetween_iff_exists]

theorem isMixedBetween_singleton_left_iff {v : V} {B : Set V} :
    IsMixedBetween G {v} B ↔ (∃ b ∈ B, G.Adj v b) ∧ (∃ b ∈ B, ¬ G.Adj v b) := by
  simp [isMixedBetween_iff_exists]

theorem Iso.isMixedBetween_image_iff (e : G ≃g H) (A B : Set V) :
    IsMixedBetween H (e '' A) (e '' B) ↔ IsMixedBetween G A B := by
  simp only [isMixedBetween_iff_exists, Set.mem_image, exists_exists_and_eq_and, e.map_adj_iff]

/-- Positive witness for `IsMixedBetween`: in `pathGraph 3`, `{0}` is mixed on `{1, 2}`. -/
theorem isMixedBetween_pathGraph_three :
    IsMixedBetween (pathGraph 3) {(0 : Fin 3)} {(1 : Fin 3), 2} :=
  isMixedBetween_singleton_left_iff.mpr ⟨⟨1, by simp, by decide⟩, ⟨2, by simp, by decide⟩⟩

/-- Negative witness for `IsMixedBetween`: in `pathGraph 3`, `{0}` is not mixed on `{1}` or
on `{2}`. -/
theorem not_isMixedBetween_pathGraph_three_endpoints :
    ¬ IsMixedBetween (pathGraph 3) {(0 : Fin 3)} {(1 : Fin 3)} ∧
      ¬ IsMixedBetween (pathGraph 3) {(0 : Fin 3)} {(2 : Fin 3)} := by
  simp only [isMixedBetween_singleton_left_iff, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h ↦ h.2 (by decide), fun h ↦ absurd h.1 (by decide)⟩

end NeighborhoodsAndMixed

/-! ### 2. Anti-Matchings -/

section AntiMatching

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma injective_fin_cases {α : Type*} {n : ℕ} {x : α} {f : Fin n → α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) :
    Function.Injective (Fin.cases x f) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ j => exact absurd hab.symm (hx j)
  | succ i =>
    cases b using Fin.cases with
    | zero => exact absurd hab (hx i)
    | succ j => exact congrArg Fin.succ (hf hab)

/-- A graph `G` **admits an anti-matching of cardinality `ℓ`** if `Gᶜ` contains `ℓ` pairwise
vertex-disjoint edges, modeled as `f : Fin ℓ ⊕ Fin ℓ ↪ V` with nonadjacent paired images. -/
@[expose]
def HasAntiMatching (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ f : Fin ℓ ⊕ Fin ℓ ↪ V, ∀ i : Fin ℓ, ¬ G.Adj (f (.inl i)) (f (.inr i))

lemma hasAntiMatching_def (G : SimpleGraph V) (ℓ : ℕ) :
    HasAntiMatching G ℓ =
      ∃ f : Fin ℓ ⊕ Fin ℓ ↪ V, ∀ i : Fin ℓ, ¬ G.Adj (f (.inl i)) (f (.inr i)) := rfl

@[grind =]
theorem hasAntiMatching_iff {G : SimpleGraph V} {ℓ : ℕ} :
    HasAntiMatching G ℓ ↔
      ∃ f : Fin ℓ ⊕ Fin ℓ ↪ V, ∀ i : Fin ℓ, ¬ G.Adj (f (.inl i)) (f (.inr i)) := Iff.rfl

/-- Pair-of-maps characterization of `SimpleGraph.HasAntiMatching`. -/
theorem hasAntiMatching_iff_exists_pairs {G : SimpleGraph V} {ℓ : ℕ} :
    HasAntiMatching G ℓ ↔
      ∃ u v : Fin ℓ → V, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧ ∀ i, ¬ G.Adj (u i) (v i) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i ↦ f (.inl i), fun i ↦ f (.inr i), f.injective.comp Sum.inl_injective,
      f.injective.comp Sum.inr_injective, fun i j h ↦ Sum.inl_ne_inr (f.injective h), hf⟩
  · rintro ⟨u, v, hu, hv, huv, hadj⟩
    refine ⟨⟨Sum.elim u v, fun x y hxy ↦ ?_⟩, hadj⟩
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (hu hxy)
    · exact absurd hxy (huv i j)
    · exact absurd hxy.symm (huv j i)
    · exact congrArg Sum.inr (hv hxy)

@[simp]
theorem hasAntiMatching_zero (G : SimpleGraph V) : HasAntiMatching G 0 :=
  ⟨⟨fun x ↦ x.elim Fin.elim0 Fin.elim0, fun x ↦ x.elim Fin.elim0 Fin.elim0⟩, fun i ↦ i.elim0⟩

/-- A graph admits an anti-matching of size `1` if and only if it is not complete. -/
theorem hasAntiMatching_one_iff (G : SimpleGraph V) : HasAntiMatching G 1 ↔ G ≠ ⊤ := by
  rw [hasAntiMatching_iff_exists_pairs]
  constructor
  · rintro ⟨u, v, _, _, huv, hadj⟩ htop
    exact hadj 0 (by rw [htop]; exact huv 0 0)
  · intro hne
    have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! hall
      exact hne (by ext a b; exact ⟨Adj.ne, fun hab ↦ hall a b hab⟩)
    obtain ⟨a, b, hab, hnadj⟩ := hex
    exact ⟨fun _ ↦ a, fun _ ↦ b, Function.injective_of_subsingleton _,
      Function.injective_of_subsingleton _, fun _ _ ↦ hab, fun _ ↦ hnadj⟩

theorem HasAntiMatching.anti_le {ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) (h : HasAntiMatching G ℓ₂) :
    HasAntiMatching G ℓ₁ := by
  obtain ⟨f, hf⟩ := h
  let emb : Fin ℓ₁ ⊕ Fin ℓ₁ ↪ Fin ℓ₂ ⊕ Fin ℓ₂ :=
    ⟨Sum.map (Fin.castLE hle) (Fin.castLE hle),
      Sum.map_injective.mpr ⟨Fin.castLE_injective hle, Fin.castLE_injective hle⟩⟩
  exact ⟨emb.trans f, fun i ↦ hf (Fin.castLE hle i)⟩

theorem HasAntiMatching.two_mul_le_natCard [Finite V] {ℓ : ℕ} (h : HasAntiMatching G ℓ) :
    2 * ℓ ≤ Nat.card V := by
  cases nonempty_fintype V
  obtain ⟨f, _⟩ := h
  simpa [Nat.card_eq_fintype_card, two_mul] using Fintype.card_le_of_embedding f

theorem HasAntiMatching.mono_le {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {ℓ : ℕ}
    (h : HasAntiMatching G₂ ℓ) : HasAntiMatching G₁ ℓ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun i hadj ↦ hf i (hle hadj)⟩

theorem HasAntiMatching.of_embedding (f : G ↪g H) {ℓ : ℕ} (h : HasAntiMatching G ℓ) :
    HasAntiMatching H ℓ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g.trans f.toEmbedding, fun i hadj ↦ hg i (f.map_rel_iff.mp hadj)⟩

theorem Iso.hasAntiMatching_iff (e : G ≃g H) (ℓ : ℕ) :
    HasAntiMatching G ℓ ↔ HasAntiMatching H ℓ :=
  ⟨HasAntiMatching.of_embedding e.toEmbedding, HasAntiMatching.of_embedding e.symm.toEmbedding⟩

private lemma hasAntiMatching_succ_of_cliqueNum_lt :
    ∀ (k : ℕ) {U : Type*} [Finite U] (H : SimpleGraph U),
      H.cliqueNum + 2 * k < Nat.card U → HasAntiMatching H (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro U _ H hlt
    rw [hasAntiMatching_one_iff]
    intro htop
    rw [htop, cliqueNum_top] at hlt
    omega
  | succ m ih =>
    intro U _ H hlt
    have hne : H ≠ ⊤ := fun htop ↦ by rw [htop, cliqueNum_top] at hlt; omega
    obtain ⟨u', v', _, _, huv', hnadj'⟩ :=
      hasAntiMatching_iff_exists_pairs.mp ((hasAntiMatching_one_iff H).mpr hne)
    let u := u' 0
    let v := v' 0
    have huv : u ≠ v := huv' 0 0
    have hnadj : ¬ H.Adj u v := hnadj' 0
    let S : Set U := ({u, v} : Set U)ᶜ
    have hS_add : ({u, v} : Set U).ncard + S.ncard = Nat.card U :=
      Set.ncard_add_ncard_compl ({u, v} : Set U)
    have hpair : ({u, v} : Set U).ncard = 2 := Set.ncard_pair huv
    have hcardS : Nat.card ↥S = Nat.card U - 2 := by
      rw [Nat.card_coe_set_eq]; omega
    have hlt' : (H.induce S).cliqueNum + 2 * m < Nat.card ↥S := by
      have := H.cliqueNum_induce_le S
      have : 2 ≤ Nat.card U := by omega
      omega
    obtain ⟨u₁, v₁, hu₁, hv₁, huv₁, hnadj₁⟩ :=
      hasAntiMatching_iff_exists_pairs.mp (ih (H.induce S) hlt')
    rw [hasAntiMatching_iff_exists_pairs]
    refine ⟨Fin.cases u (fun j ↦ (u₁ j).1), Fin.cases v (fun j ↦ (v₁ j).1),
      injective_fin_cases (Subtype.val_injective.comp hu₁)
        (fun j h ↦ (u₁ j).2 (h ▸ Set.mem_insert _ _)),
      injective_fin_cases (Subtype.val_injective.comp hv₁)
        (fun j h ↦ (v₁ j).2 (h ▸ Set.mem_insert_of_mem _ rfl)),
      ?_, Fin.cases hnadj hnadj₁⟩
    intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact huv
      | succ j' =>
        intro h
        simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact (v₁ j').2 (h ▸ Set.mem_insert _ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        intro h
        simp only [Fin.cases_zero, Fin.cases_succ] at h
        exact (u₁ i').2 (h ▸ Set.mem_insert_of_mem _ rfl)
      | succ j' => exact fun h ↦ huv₁ i' j' (Subtype.ext h)

/-- **Anti-matching sufficiency criterion**: for $\ell \ge 1$, if $\omega(G) + 2(\ell - 1) < |V|$,
then `G` admits an anti-matching of cardinality `ℓ`. -/
theorem HasAntiMatching.of_cliqueNum_add_two_mul_lt [Finite V] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (h : G.cliqueNum + 2 * (ℓ - 1) < Nat.card V) : HasAntiMatching G ℓ := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  exact hasAntiMatching_succ_of_cliqueNum_lt k G (by simpa using h)

/-- Positive anti-matching witness on `pathGraph 3`. -/
theorem hasAntiMatching_pathGraph_three_one : HasAntiMatching (pathGraph 3) 1 :=
  (hasAntiMatching_one_iff _).mpr fun h ↦
    absurd (h ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)) (by decide)

/-- Negative anti-matching witness on `pathGraph 3`. -/
theorem not_hasAntiMatching_pathGraph_three_two : ¬ HasAntiMatching (pathGraph 3) 2 := by
  intro h; have := h.two_mul_le_natCard; rw [Nat.card_fin] at this; omega

end AntiMatching

/-! ### 3. Clique Decomposition and Capacity -/

section CliqueCapacity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The set $A_G(C)$ of vertices outside `C` complete to `C`. -/
@[expose]
def cliqueCompleteSet (G : SimpleGraph V) (C : Set V) : Set V :=
  {v | v ∉ C ∧ ∀ c ∈ C, G.Adj v c}

lemma cliqueCompleteSet_def (G : SimpleGraph V) (C : Set V) :
    cliqueCompleteSet G C = {v | v ∉ C ∧ ∀ c ∈ C, G.Adj v c} := rfl

@[grind =]
theorem mem_cliqueCompleteSet_iff {C : Set V} {v : V} :
    v ∈ cliqueCompleteSet G C ↔ v ∉ C ∧ ∀ c ∈ C, G.Adj v c := Iff.rfl

/-- The set $B_G(C)$ of vertices outside `C` anticomplete to `C`. -/
@[expose]
def cliqueAntiCompleteSet (G : SimpleGraph V) (C : Set V) : Set V :=
  {v | v ∉ C ∧ ∀ c ∈ C, ¬ G.Adj v c}

lemma cliqueAntiCompleteSet_def (G : SimpleGraph V) (C : Set V) :
    cliqueAntiCompleteSet G C = {v | v ∉ C ∧ ∀ c ∈ C, ¬ G.Adj v c} := rfl

@[grind =]
theorem mem_cliqueAntiCompleteSet_iff {C : Set V} {v : V} :
    v ∈ cliqueAntiCompleteSet G C ↔ v ∉ C ∧ ∀ c ∈ C, ¬ G.Adj v c := Iff.rfl

/-- The set $D_G(C)$ of vertices outside `C` mixed on `C`. -/
@[expose]
def cliqueMixedSet (G : SimpleGraph V) (C : Set V) : Set V :=
  {v | v ∉ C ∧ IsMixedBetween G {v} C}

lemma cliqueMixedSet_def (G : SimpleGraph V) (C : Set V) :
    cliqueMixedSet G C = {v | v ∉ C ∧ IsMixedBetween G {v} C} := rfl

@[grind =]
theorem mem_cliqueMixedSet_iff {C : Set V} {v : V} :
    v ∈ cliqueMixedSet G C ↔ v ∉ C ∧ (∃ c ∈ C, G.Adj v c) ∧ (∃ c ∈ C, ¬ G.Adj v c) := by
  simp [cliqueMixedSet, isMixedBetween_singleton_left_iff]

/-- The set $U_G(C) = A_G(C) \cup B_G(C)$ of vertices outside `C` unmixed on `C`. -/
@[expose]
def cliqueUnmixedSet (G : SimpleGraph V) (C : Set V) : Set V :=
  cliqueCompleteSet G C ∪ cliqueAntiCompleteSet G C

lemma cliqueUnmixedSet_def (G : SimpleGraph V) (C : Set V) :
    cliqueUnmixedSet G C = cliqueCompleteSet G C ∪ cliqueAntiCompleteSet G C := rfl

@[grind =]
theorem mem_cliqueUnmixedSet_iff {C : Set V} {v : V} :
    v ∈ cliqueUnmixedSet G C ↔
      v ∉ C ∧ ((∀ c ∈ C, G.Adj v c) ∨ (∀ c ∈ C, ¬ G.Adj v c)) := by
  simp only [cliqueUnmixedSet, Set.mem_union, mem_cliqueCompleteSet_iff,
    mem_cliqueAntiCompleteSet_iff]
  tauto

/-- The **capacity** $\mathrm{cap}_G(C) = |D_G(C)| + |U_G(C)| / 2 \in \mathbb{Q}$ of `C` in `G`. -/
@[expose]
noncomputable def cliqueCapacity (G : SimpleGraph V) (C : Set V) : ℚ :=
  ((cliqueMixedSet G C).ncard : ℚ) + ((cliqueUnmixedSet G C).ncard : ℚ) / 2

lemma cliqueCapacity_def (G : SimpleGraph V) (C : Set V) :
    cliqueCapacity G C =
      ((cliqueMixedSet G C).ncard : ℚ) + ((cliqueUnmixedSet G C).ncard : ℚ) / 2 := rfl

theorem cliqueCompleteSet_subset_compl (G : SimpleGraph V) (C : Set V) :
    cliqueCompleteSet G C ⊆ Cᶜ := fun _ h ↦ h.1

theorem cliqueAntiCompleteSet_subset_compl (G : SimpleGraph V) (C : Set V) :
    cliqueAntiCompleteSet G C ⊆ Cᶜ := fun _ h ↦ h.1

theorem cliqueMixedSet_subset_compl (G : SimpleGraph V) (C : Set V) :
    cliqueMixedSet G C ⊆ Cᶜ := fun _ h ↦ h.1

theorem cliqueUnmixedSet_subset_compl (G : SimpleGraph V) (C : Set V) :
    cliqueUnmixedSet G C ⊆ Cᶜ := fun _ h ↦ (mem_cliqueUnmixedSet_iff.mp h).1

theorem disjoint_cliqueMixedSet_cliqueUnmixedSet (G : SimpleGraph V) (C : Set V) :
    Disjoint (cliqueMixedSet G C) (cliqueUnmixedSet G C) := by
  rw [Set.disjoint_left]
  intro v hvM hvU
  obtain ⟨_, ⟨c₁, hc₁, hadj⟩, ⟨c₂, hc₂, hnadj⟩⟩ := mem_cliqueMixedSet_iff.mp hvM
  rcases (mem_cliqueUnmixedSet_iff.mp hvU).2 with hcomp | hanti
  · exact hnadj (hcomp c₂ hc₂)
  · exact hanti c₁ hc₁ hadj

theorem cliqueMixedSet_union_cliqueUnmixedSet (G : SimpleGraph V) (C : Set V) :
    cliqueMixedSet G C ∪ cliqueUnmixedSet G C = Cᶜ := by
  ext v
  simp only [Set.mem_union, mem_cliqueMixedSet_iff, mem_cliqueUnmixedSet_iff, Set.mem_compl_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
  by_cases h1 : ∃ c ∈ C, G.Adj v c
  · by_cases h2 : ∃ c ∈ C, ¬ G.Adj v c
    · exact Or.inl ⟨hv, h1, h2⟩
    · push Not at h2; exact Or.inr ⟨hv, Or.inl h2⟩
  · push Not at h1; exact Or.inr ⟨hv, Or.inr h1⟩

theorem cliqueUnmixedSet_eq_compl_sdiff (G : SimpleGraph V) (C : Set V) :
    cliqueUnmixedSet G C = Cᶜ \ cliqueMixedSet G C := by
  rw [← cliqueMixedSet_union_cliqueUnmixedSet G C]
  exact (Set.union_sdiff_cancel_left
    (disjoint_cliqueMixedSet_cliqueUnmixedSet G C).inter_eq.subset).symm

theorem disjoint_cliqueCompleteSet_cliqueAntiCompleteSet_of_nonempty {C : Set V}
    (hC : C.Nonempty) :
    Disjoint (cliqueCompleteSet G C) (cliqueAntiCompleteSet G C) := by
  rw [Set.disjoint_left]
  intro v hvA hvB
  obtain ⟨c, hc⟩ := hC
  exact (mem_cliqueAntiCompleteSet_iff.mp hvB).2 c hc
    ((mem_cliqueCompleteSet_iff.mp hvA).2 c hc)

/-- Universal capacity identity: $2\,\mathrm{cap}_G(C) = |V \setminus C| + |D_G(C)|$. -/
theorem two_mul_cliqueCapacity [Finite V] (G : SimpleGraph V) (C : Set V) :
    (2 : ℚ) * cliqueCapacity G C =
      ((Cᶜ : Set V).ncard : ℚ) + ((cliqueMixedSet G C).ncard : ℚ) := by
  have hsum : (cliqueMixedSet G C).ncard + (cliqueUnmixedSet G C).ncard = (Cᶜ : Set V).ncard := by
    rw [← Set.ncard_union_eq (disjoint_cliqueMixedSet_cliqueUnmixedSet G C)
      (Set.toFinite _) (Set.toFinite _), cliqueMixedSet_union_cliqueUnmixedSet]
  rw [cliqueCapacity_def]
  have hsumQ : ((cliqueMixedSet G C).ncard : ℚ) + ((cliqueUnmixedSet G C).ncard : ℚ) =
      ((Cᶜ : Set V).ncard : ℚ) := by exact_mod_cast hsum
  linarith

theorem half_ncard_compl_le_cliqueCapacity [Finite V] (G : SimpleGraph V) (C : Set V) :
    ((Cᶜ : Set V).ncard : ℚ) / 2 ≤ cliqueCapacity G C := by
  have h := two_mul_cliqueCapacity G C
  have hnonneg : (0 : ℚ) ≤ ((cliqueMixedSet G C).ncard : ℚ) := Nat.cast_nonneg _
  linarith

theorem cliqueCapacity_nonneg (G : SimpleGraph V) (C : Set V) : 0 ≤ cliqueCapacity G C := by
  rw [cliqueCapacity_def]; positivity

theorem Iso.cliqueMixedSet_image (e : G ≃g H) (C : Set V) :
    cliqueMixedSet H (e '' C) = e '' cliqueMixedSet G C := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwC, ⟨_, ⟨c₁, hc₁, rfl⟩, hadj₁⟩, ⟨_, ⟨c₂, hc₂, rfl⟩, hnadj₂⟩⟩ :=
      mem_cliqueMixedSet_iff.mp hw
    refine ⟨e.symm w, mem_cliqueMixedSet_iff.mpr
      ⟨fun h ↦ hwC ⟨e.symm w, h, e.apply_symm_apply w⟩,
        ⟨c₁, hc₁, e.map_adj_iff.mp (by simpa using hadj₁)⟩,
        ⟨c₂, hc₂, fun h ↦ hnadj₂ (by simpa using e.map_adj_iff.mpr h)⟩⟩,
      e.apply_symm_apply w⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hvC, ⟨c₁, hc₁, hadj₁⟩, ⟨c₂, hc₂, hnadj₂⟩⟩ := mem_cliqueMixedSet_iff.mp hv
    exact mem_cliqueMixedSet_iff.mpr ⟨fun ⟨x, hx, hxe⟩ ↦ hvC (e.injective hxe ▸ hx),
      ⟨e c₁, ⟨c₁, hc₁, rfl⟩, e.map_adj_iff.mpr hadj₁⟩,
      ⟨e c₂, ⟨c₂, hc₂, rfl⟩, fun h ↦ hnadj₂ (e.map_adj_iff.mp h)⟩⟩

theorem Iso.cliqueUnmixedSet_image (e : G ≃g H) (C : Set V) :
    cliqueUnmixedSet H (e '' C) = e '' cliqueUnmixedSet G C := by
  rw [cliqueUnmixedSet_eq_compl_sdiff, cliqueUnmixedSet_eq_compl_sdiff,
    Iso.cliqueMixedSet_image e C]
  ext w
  simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_image]
  constructor
  · rintro ⟨hwC, hnw⟩
    exact ⟨e.symm w, ⟨fun h ↦ hwC ⟨e.symm w, h, e.apply_symm_apply w⟩,
      fun hmem ↦ hnw ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩, e.apply_symm_apply w⟩
  · rintro ⟨v, ⟨hvC, hvM⟩, rfl⟩
    exact ⟨fun ⟨x, hx, hxe⟩ ↦ hvC (e.injective hxe ▸ hx),
      fun ⟨x, hx, hxe⟩ ↦ hvM (e.injective hxe ▸ hx)⟩

theorem Iso.cliqueCapacity_eq (e : G ≃g H) (C : Set V) :
    cliqueCapacity H (e '' C) = cliqueCapacity G C := by
  rw [cliqueCapacity_def, cliqueCapacity_def, Iso.cliqueMixedSet_image,
    Iso.cliqueUnmixedSet_image, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective _ e.injective]

end CliqueCapacity

/-! ### 4. Seagulls, Bounded Deletion, Necessity, Base Cases, and Contraction -/

section Seagulls

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma exists_inj_of_le_ncard [Finite V] {S : Set V} {r : ℕ} (hr : r ≤ S.ncard) :
    ∃ f : Fin r → V, Function.Injective f ∧ ∀ j, f j ∈ S := by
  classical
  let F : Finset V := (Set.toFinite S).toFinset
  have hcard : Fintype.card (Fin r) ≤ Fintype.card F := by
    rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card S (Set.toFinite S)]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.injective (Subtype.ext h),
    fun j ↦ (Set.Finite.mem_toFinset _).mp (e j).2⟩

private lemma isConnected_singleton (v : V) : (G.induce ({v} : Set V)).Connected := by
  rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨v, rfl⟩⟩⟩

/-- A vertex subset `P ⊆ V` is a **seagull** in `G` if `G.induce P` is isomorphic to `P₃`. -/
@[expose]
def IsSeagull (G : SimpleGraph V) (P : Set V) : Prop :=
  Nonempty (G.induce P ≃g pathGraph 3)

lemma isSeagull_def (G : SimpleGraph V) (P : Set V) :
    IsSeagull G P = Nonempty (G.induce P ≃g pathGraph 3) := rfl

@[grind =]
theorem isSeagull_iff {G : SimpleGraph V} {P : Set V} :
    IsSeagull G P ↔ Nonempty (G.induce P ≃g pathGraph 3) := Iff.rfl

/-- Explicit triple characterization of a seagull: `P = {a, b, c}` with `a ≠ c`, `G.Adj a b`,
`G.Adj b c`, and `¬ G.Adj a c`. -/
theorem isSeagull_iff_exists_triple {P : Set V} :
    IsSeagull G P ↔
      ∃ a b c : V, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c ∧ P = {a, b, c} := by
  constructor
  · rintro ⟨e⟩
    let a := e.symm 0; let b := e.symm 1; let c := e.symm 2
    refine ⟨a.1, b.1, c.1, fun h ↦ absurd (e.symm.injective (Subtype.ext h)) (by decide),
      e.symm.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 0 1),
      e.symm.map_rel_iff.mpr (by decide : (pathGraph 3).Adj 1 2),
      fun hadj ↦ absurd (e.symm.map_rel_iff.mp hadj) (by decide : ¬ (pathGraph 3).Adj 0 2), ?_⟩
    ext x
    refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl); exacts [a.2, b.2, c.2]⟩
    obtain ⟨k, hk⟩ : ∃ k, e ⟨x, hx⟩ = k := ⟨_, rfl⟩
    have hkeq : e.symm k = ⟨x, hx⟩ := hk ▸ e.symm_apply_apply ⟨x, hx⟩
    fin_cases k
    · exact Or.inl (congrArg Subtype.val hkeq).symm
    · exact Or.inr (Or.inl (congrArg Subtype.val hkeq).symm)
    · exact Or.inr (Or.inr (congrArg Subtype.val hkeq).symm)
  · rintro ⟨a, b, c, hac, hab, hbc, hnadj, rfl⟩
    let f : Fin 3 → ({a, b, c} : Set V) | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd (congrArg Subtype.val hij) hab.ne |
          exact absurd (congrArg Subtype.val hij).symm hab.ne |
          exact absurd (congrArg Subtype.val hij) hbc.ne |
          exact absurd (congrArg Subtype.val hij).symm hbc.ne |
          exact absurd (congrArg Subtype.val hij) hac |
          exact absurd (congrArg Subtype.val hij).symm hac
    have hf_surj : Function.Surjective f := by
      rintro ⟨x, rfl | rfl | rfl⟩; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    have hca : ¬ G.Adj c a := fun h ↦ hnadj h.symm
    have map_rel : ∀ i j : Fin 3,
        (G.induce ({a, b, c} : Set V)).Adj (f i) (f j) ↔ (pathGraph 3).Adj i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [f, hab, hab.symm, hbc, hbc.symm, hnadj, hca, pathGraph_adj]
    refine ⟨(RelIso.mk (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) ?_).symm⟩
    intro i j
    exact map_rel i j

theorem IsSeagull.finite {P : Set V} (h : IsSeagull G P) : P.Finite := by
  obtain ⟨e⟩ := h
  have : Finite ↥P := Finite.of_equiv (Fin 3) e.symm.toEquiv
  exact Set.toFinite P

theorem IsSeagull.ncard_eq {P : Set V} (h : IsSeagull G P) : P.ncard = 3 := by
  obtain ⟨e⟩ := h
  rw [Set.ncard_def, ← ENat.card_coe_set_eq, ENat.card_congr e.toEquiv]
  simp

theorem IsSeagull.nonempty {P : Set V} (h : IsSeagull G P) : P.Nonempty := by
  obtain ⟨e⟩ := h; exact ⟨(e.symm 0).1, (e.symm 0).2⟩

theorem IsSeagull.connected_induce {P : Set V} (h : IsSeagull G P) :
    (G.induce P).Connected := by
  obtain ⟨e⟩ := h
  exact e.symm.connected_iff.mp (connected_pathGraph.mpr (by decide : 3 ≠ 0))

theorem IsSeagull.exists_not_adj {P : Set V} (h : IsSeagull G P) :
    ∃ a ∈ P, ∃ c ∈ P, a ≠ c ∧ ¬ G.Adj a c := by
  obtain ⟨a, _, c, hac, _, _, hnadj, rfl⟩ := isSeagull_iff_exists_triple.mp h
  exact ⟨a, by simp, c, by simp, hac, hnadj⟩

/-- In a finite graph with $\alpha(G) \le 2$, every vertex outside a seagull `P` has a neighbor in
`P`. -/
theorem IsSeagull.exists_adj_of_notMem [Finite V] (hα : G.indepNum ≤ 2) {P : Set V}
    (hP : IsSeagull G P) {w : V} (hw : w ∉ P) : ∃ p ∈ P, G.Adj w p := by
  classical
  obtain ⟨a, ha, c, hc, hac, hnadj⟩ := hP.exists_not_adj
  by_contra! hno
  have hwa : w ≠ a := fun h ↦ hw (h ▸ ha)
  have hwc : w ≠ c := fun h ↦ hw (h ▸ hc)
  have hSind : G.IsIndepSet (({w, a, c} : Finset V) : Set V) := by
    intro x hx y hy hne hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hne rfl
    · exact hno _ ha hadj
    · exact hno _ hc hadj
    · exact hno _ ha hadj.symm
    · exact hne rfl
    · exact hnadj hadj
    · exact hno _ hc hadj.symm
    · exact hnadj hadj.symm
    · exact hne rfl
  have hcard : ({w, a, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hwa, hwc]), Finset.card_pair hac]
  have hle := hSind.card_le_indepNum
  omega

theorem Embedding.isSeagull_image_iff (f : G ↪g H) {P : Set V} :
    IsSeagull H (f '' P) ↔ IsSeagull G P := by
  let iso : G.induce P ≃g H.induce (f '' P) :=
    ⟨Equiv.Set.imageOfInjOn f P f.injective.injOn, f.map_rel_iff⟩
  exact ⟨fun ⟨e⟩ ↦ ⟨iso.trans e⟩, fun ⟨e⟩ ↦ ⟨iso.symm.trans e⟩⟩

theorem Iso.isSeagull_image_iff (e : G ≃g H) {P : Set V} :
    IsSeagull H (e '' P) ↔ IsSeagull G P :=
  Embedding.isSeagull_image_iff e.toEmbedding

theorem isSeagull_induce_iff {S : Set V} {P : Set ↥S} :
    IsSeagull (G.induce S) P ↔ IsSeagull G (Subtype.val '' P) :=
  (Embedding.isSeagull_image_iff (Embedding.induce S)).symm

/-- A graph `G` **has a seagull packing of size `ℓ`** if it has `ℓ` pairwise disjoint seagulls. -/
@[expose]
def HasSeagullPacking (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  ∃ P : Fin ℓ → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ∀ i, IsSeagull G (P i)

lemma hasSeagullPacking_def (G : SimpleGraph V) (ℓ : ℕ) :
    HasSeagullPacking G ℓ =
      ∃ P : Fin ℓ → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ∀ i, IsSeagull G (P i) :=
  rfl

@[grind =]
theorem hasSeagullPacking_iff {G : SimpleGraph V} {ℓ : ℕ} :
    HasSeagullPacking G ℓ ↔
      ∃ P : Fin ℓ → Set V, Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ ∀ i, IsSeagull G (P i) :=
  Iff.rfl

@[simp]
theorem hasSeagullPacking_zero (G : SimpleGraph V) : HasSeagullPacking G 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

theorem HasSeagullPacking.anti_le {ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) (h : HasSeagullPacking G ℓ₂) :
    HasSeagullPacking G ℓ₁ := by
  obtain ⟨P, hdisj, hP⟩ := h
  exact ⟨fun i ↦ P (Fin.castLE hle i),
    fun _ _ hij ↦ hdisj (fun h ↦ hij (Fin.castLE_injective hle h)),
    fun i ↦ hP (Fin.castLE hle i)⟩

theorem HasSeagullPacking.of_embedding (f : G ↪g H) {ℓ : ℕ} (h : HasSeagullPacking G ℓ) :
    HasSeagullPacking H ℓ := by
  obtain ⟨P, hdisj, hP⟩ := h
  exact ⟨fun i ↦ f '' P i,
    fun _ _ hij ↦ Set.disjoint_image_of_injective f.injective (hdisj hij),
    fun i ↦ (Embedding.isSeagull_image_iff f).mpr (hP i)⟩

theorem Iso.hasSeagullPacking_iff (e : G ≃g H) (ℓ : ℕ) :
    HasSeagullPacking G ℓ ↔ HasSeagullPacking H ℓ :=
  ⟨HasSeagullPacking.of_embedding e.toEmbedding, HasSeagullPacking.of_embedding e.symm.toEmbedding⟩

/-- Necessity (i): a finite graph with a seagull packing of size `ℓ` has at least `3 * ℓ`
vertices. -/
theorem HasSeagullPacking.three_mul_le_natCard [Finite V] {ℓ : ℕ}
    (hpack : HasSeagullPacking G ℓ) : 3 * ℓ ≤ Nat.card V := by
  classical
  cases nonempty_fintype V
  obtain ⟨P, hdisj, hP⟩ := hpack
  let S : Fin ℓ → Finset V := fun i ↦ (hP i).finite.toFinset
  have hSdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin ℓ)) S :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
      Set.disjoint_left.mp (hdisj hij)
        ((hP i).finite.mem_toFinset.mp hxi) ((hP j).finite.mem_toFinset.mp hxj)
  have hScard : ∀ i, (S i).card = 3 := fun i ↦ by
    rw [← Set.ncard_eq_toFinset_card (P i) (hP i).finite, (hP i).ncard_eq]
  calc 3 * ℓ = ∑ _i : Fin ℓ, 3 := by simp [Nat.mul_comm]
    _ = ∑ i : Fin ℓ, (S i).card := Finset.sum_congr rfl fun i _ ↦ (hScard i).symm
    _ = ((Finset.univ : Finset (Fin ℓ)).biUnion S).card := (Finset.card_biUnion hSdisj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Nat.card V := (Nat.card_eq_fintype_card).symm

/-! #### 4a. Bounded Deletion Preserves Vertex Connectivity -/

/-- Bounded vertex deletion preserves vertex connectivity (`ncard` form): deleting at most `r`
vertices from a finite `(k + r)`-vertex-connected graph leaves a `k`-vertex-connected induced
subgraph. -/
theorem IsVertexConnected.induce_compl_of_ncard_le [Finite V] {k r : ℕ}
    (hG : G.IsVertexConnected ((k + r : ℕ) : ℕ∞)) {S : Set V} (hS : S.ncard ≤ r) :
    (G.induce Sᶜ).IsVertexConnected k := by
  have hfin : S.Finite := Set.toFinite S
  have hle : S.encard + (k : ℕ∞) ≤ ((k + r : ℕ) : ℕ∞) := by
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast (by omega : S.ncard + k ≤ k + r)
  exact (hG.anti hle).induce_compl hfin

/-- Subtraction form of bounded deletion: deleting `S` with `S.ncard ≤ m` from an
`m`-vertex-connected finite graph leaves an `(m - S.ncard)`-vertex-connected subgraph. -/
theorem IsVertexConnected.induce_compl_sub_of_ncard_le [Finite V] {m : ℕ}
    (hG : G.IsVertexConnected m) {S : Set V} (hS : S.ncard ≤ m) :
    (G.induce Sᶜ).IsVertexConnected ((m - S.ncard : ℕ) : ℕ∞) := by
  have hG' : G.IsVertexConnected ((m - S.ncard + S.ncard : ℕ) : ℕ∞) := by
    rwa [Nat.sub_add_cancel hS]
  exact IsVertexConnected.induce_compl_of_ncard_le hG' le_rfl

/-! #### 4b. Necessity of the Chudnovsky–Seymour Conditions -/

/-- Necessity (ii): a nonempty finite graph with $\alpha(G) \le 2$ and a seagull packing of size
`ℓ` is `ℓ`-vertex-connected. -/
theorem HasSeagullPacking.isVertexConnected [Finite V] [Nonempty V] (hα : G.indepNum ≤ 2)
    {ℓ : ℕ} (hpack : HasSeagullPacking G ℓ) : G.IsVertexConnected ℓ := by
  cases ℓ with
  | zero => exact isVertexConnected_zero.mpr inferInstance
  | succ m =>
    classical
    have hcard := hpack.three_mul_le_natCard
    obtain ⟨P, hdisj, hP⟩ := hpack
    rw [isVertexConnected_iff]
    refine ⟨?_, fun {S} hS ↦ ?_⟩
    · rw [ENat.card_eq_coe_natCard]; exact_mod_cast (by omega : m + 1 + 1 ≤ Nat.card V)
    · have hSncard : S.ncard < m + 1 := by
        rw [← (Set.toFinite S).cast_ncard_eq] at hS; exact_mod_cast hS
      have hex_disj : ∃ i : Fin (m + 1), Disjoint (P i) S := by
        by_contra! hmeet
        choose f hfP hfS using fun i ↦ Set.not_disjoint_iff.mp (hmeet i)
        have hfinj : Function.Injective f := fun i j hij ↦ by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) (hfP i) (hij ▸ hfP j)
        have hle := Set.ncard_le_ncard_of_injOn (s := Set.univ) f
          (fun i _ ↦ hfS i) hfinj.injOn (Set.toFinite S)
        simp only [Set.ncard_univ, Nat.card_fin] at hle
        omega
      obtain ⟨i, hi_disj⟩ := hex_disj
      have hPi_sub : P i ⊆ Sᶜ := hi_disj.subset_compl_right
      have hreach_Pi : ∀ x : ↥Sᶜ, ∃ p : ↥Sᶜ, p.1 ∈ P i ∧ (G.induce Sᶜ).Reachable x p := fun x ↦ by
        by_cases hx : x.1 ∈ P i
        · exact ⟨x, hx, Reachable.refl x⟩
        · obtain ⟨p, hp, hxp⟩ := (hP i).exists_adj_of_notMem hα hx
          exact ⟨⟨p, hPi_sub hp⟩, hp, Adj.reachable hxp⟩
      intro u v
      obtain ⟨pu, hpu, hu_reach⟩ := hreach_Pi u
      obtain ⟨pv, hpv, hv_reach⟩ := hreach_Pi v
      let hom : G.induce (P i) →g G.induce Sᶜ := ⟨fun z ↦ ⟨z.1, hPi_sub z.2⟩, id⟩
      exact (hu_reach.trans
        (((hP i).connected_induce.preconnected ⟨pu.1, hpu⟩ ⟨pv.1, hpv⟩).map hom)).trans
        hv_reach.symm

private lemma seagull_ncard_compl_add_mixed_ge_two [Finite V] {P C : Set V}
    (hP : IsSeagull G P) (hC : G.IsClique C) :
    2 ≤ (P ∩ Cᶜ).ncard + (P ∩ cliqueMixedSet G C).ncard := by
  classical
  obtain ⟨a, b, c, hac, hab, hbc, hnadj, rfl⟩ := isSeagull_iff_exists_triple.mp hP
  have hsum : ({a, b, c} ∩ Cᶜ).ncard + ({a, b, c} ∩ C).ncard = 3 := by
    have hdisj : Disjoint ({a, b, c} ∩ Cᶜ) ({a, b, c} ∩ C) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.2
    have hunion : ({a, b, c} ∩ Cᶜ) ∪ ({a, b, c} ∩ C) = {a, b, c} := by
      rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion, hP.ncard_eq]
  by_cases hle1 : ({a, b, c} ∩ C).ncard ≤ 1
  · omega
  · have haC_or : a ∉ C ∨ c ∉ C := by
      by_contra! hboth; exact hnadj (hC hboth.1 hboth.2 hac)
    have h_end : ∀ {x y z : V}, x ∈ ({a, b, c} : Set V) → y ∈ ({a, b, c} : Set V) →
        z ∈ ({a, b, c} : Set V) → G.Adj x y → ¬ G.Adj x z → x ∉ C →
        ({a, b, c} ∩ C ⊆ {y, z}) →
        2 ≤ ({a, b, c} ∩ Cᶜ).ncard + ({a, b, c} ∩ cliqueMixedSet G C).ncard := by
      intro x y z hxP _ _ hxy hxz hxC hsub
      have hcard_yz : ({y, z} : Set V).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
      have heq : {a, b, c} ∩ C = {y, z} :=
        Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
      have hyC : y ∈ C := (heq.symm ▸ (by simp : y ∈ ({y, z} : Set V))).2
      have hzC : z ∈ C := (heq.symm ▸ (by simp : z ∈ ({y, z} : Set V))).2
      have h1 : 1 ≤ ({a, b, c} ∩ Cᶜ).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxP, hxC⟩
      have h2 : 1 ≤ ({a, b, c} ∩ cliqueMixedSet G C).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr
          ⟨x, hxP, mem_cliqueMixedSet_iff.mpr ⟨hxC, ⟨y, hyC, hxy⟩, ⟨z, hzC, hxz⟩⟩⟩
      omega
    rcases haC_or with haC | hcC
    · refine h_end (by simp) (by simp) (by simp) hab hnadj haC fun w ⟨hw, hwC⟩ ↦ ?_
      rcases hw with rfl | rfl | rfl
      · exact absurd hwC haC
      · simp
      · simp
    · refine h_end (by simp) (by simp) (by simp) hbc.symm (fun h ↦ hnadj h.symm) hcC
        fun w ⟨hw, hwC⟩ ↦ ?_
      rcases hw with rfl | rfl | rfl
      · simp
      · simp
      · exact absurd hwC hcC

/-- Necessity (iii): if `G` has a seagull packing of size `ℓ`, then every clique `C` of `G` has
capacity at least `ℓ`. -/
theorem HasSeagullPacking.le_cliqueCapacity [Finite V] {ℓ : ℕ} (hpack : HasSeagullPacking G ℓ)
    {C : Set V} (hC : G.IsClique C) : (ℓ : ℚ) ≤ cliqueCapacity G C := by
  classical
  cases nonempty_fintype V
  obtain ⟨P, hdisj, hP⟩ := hpack
  have hsum_set : ∀ T : Set V, (∑ i : Fin ℓ, (P i ∩ T).ncard) ≤ T.ncard := fun T ↦ by
    let F : Fin ℓ → Finset V := fun i ↦ (Set.toFinite (P i ∩ T)).toFinset
    have hFdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin ℓ)) F :=
      fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
        Set.disjoint_left.mp (hdisj hij)
          ((Set.Finite.mem_toFinset _).mp hxi).1 ((Set.Finite.mem_toFinset _).mp hxj).1
    have hFsub : (Finset.univ : Finset (Fin ℓ)).biUnion F ⊆ (Set.toFinite T).toFinset := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (Set.Finite.mem_toFinset _).mpr ((Set.Finite.mem_toFinset _).mp hxi).2
    calc ∑ i : Fin ℓ, (P i ∩ T).ncard
        = ∑ i : Fin ℓ, (F i).card := Finset.sum_congr rfl fun i _ ↦
            Set.ncard_eq_toFinset_card (P i ∩ T) (Set.toFinite _)
      _ = ((Finset.univ : Finset (Fin ℓ)).biUnion F).card := (Finset.card_biUnion hFdisj).symm
      _ ≤ (Set.toFinite T).toFinset.card := Finset.card_le_card hFsub
      _ = T.ncard := (Set.ncard_eq_toFinset_card T (Set.toFinite _)).symm
  have hbound : 2 * ℓ ≤ Cᶜ.ncard + (cliqueMixedSet G C).ncard := calc
    2 * ℓ = ∑ _i : Fin ℓ, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin ℓ, ((P i ∩ Cᶜ).ncard + (P i ∩ cliqueMixedSet G C).ncard) :=
        Finset.sum_le_sum fun i _ ↦ seagull_ncard_compl_add_mixed_ge_two (hP i) hC
    _ = (∑ i : Fin ℓ, (P i ∩ Cᶜ).ncard) + (∑ i : Fin ℓ, (P i ∩ cliqueMixedSet G C).ncard) :=
        Finset.sum_add_distrib
    _ ≤ Cᶜ.ncard + (cliqueMixedSet G C).ncard :=
        add_le_add (hsum_set Cᶜ) (hsum_set (cliqueMixedSet G C))
  have hboundQ : (2 : ℚ) * (ℓ : ℚ) ≤
      ((Cᶜ : Set V).ncard : ℚ) + ((cliqueMixedSet G C).ncard : ℚ) := by exact_mod_cast hbound
  linarith [two_mul_cliqueCapacity G C]

/-- Necessity (iv): a graph with a seagull packing of size `ℓ` admits an anti-matching of size
`ℓ`. -/
theorem HasSeagullPacking.hasAntiMatching {ℓ : ℕ} (hpack : HasSeagullPacking G ℓ) :
    HasAntiMatching G ℓ := by
  obtain ⟨P, hdisj, hP⟩ := hpack
  have hex : ∀ i : Fin ℓ, ∃ p : V × V, p.1 ∈ P i ∧ p.2 ∈ P i ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 :=
    fun i ↦ by
      obtain ⟨a, ha, c, hc, hac, hnadj⟩ := (hP i).exists_not_adj
      exact ⟨(a, c), ha, hc, hac, hnadj⟩
  choose p hp₁ hp₂ hne hnadj using hex
  rw [hasAntiMatching_iff_exists_pairs]
  refine ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, ?_, ?_, ?_, hnadj⟩
  · intro i j hij
    dsimp only at hij
    by_contra h
    refine Set.disjoint_left.mp (hdisj h) (hp₁ i) ?_
    rw [hij]
    exact hp₁ j
  · intro i j hij
    dsimp only at hij
    by_contra h
    refine Set.disjoint_left.mp (hdisj h) (hp₂ i) ?_
    rw [hij]
    exact hp₂ j
  · intro i j heq
    dsimp only at heq
    by_cases hij : i = j
    · subst hij; exact hne i heq
    · refine Set.disjoint_left.mp (hdisj hij) (hp₁ i) ?_
      rw [heq]
      exact hp₂ j

/-- Combined Chudnovsky–Seymour necessity theorem. -/
theorem HasSeagullPacking.necessity [Finite V] [Nonempty V] (hα : G.indepNum ≤ 2) {ℓ : ℕ}
    (hpack : HasSeagullPacking G ℓ) :
    3 * ℓ ≤ Nat.card V ∧ G.IsVertexConnected ℓ ∧
      (∀ C : Set V, G.IsClique C → (ℓ : ℚ) ≤ cliqueCapacity G C) ∧ HasAntiMatching G ℓ :=
  ⟨hpack.three_mul_le_natCard, hpack.isVertexConnected hα,
    fun _ hC ↦ hpack.le_cliqueCapacity hC, hpack.hasAntiMatching⟩

/-! #### 4c. Unconditional Sufficiency for Size Zero and One -/

/-- A connected simple graph admits a seagull packing of size `1` if and only if it is not
complete. -/
theorem Connected.hasSeagullPacking_one_iff_ne_top (hconn : G.Connected) :
    HasSeagullPacking G 1 ↔ G ≠ ⊤ := by
  constructor
  · intro hpack; exact (hasAntiMatching_one_iff G).mp hpack.hasAntiMatching
  · intro hne
    have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra! hall; exact hne (by ext a b; exact ⟨Adj.ne, fun hab ↦ hall a b hab⟩)
    let S : Set ℕ := {d | ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b ∧ G.edist a b = d}
    have hSne : S.Nonempty := by
      obtain ⟨a, b, hab, hnadj⟩ := hex
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (edist_ne_top_iff_reachable.mpr (hconn a b))
      exact ⟨d, a, b, hab, hnadj, hd.symm⟩
    obtain ⟨u, v, huv, hnadj, hduv⟩ := Nat.sInf_mem hSne
    have h2le : 2 ≤ sInf S := by
      by_contra hlt
      rcases (by omega : sInf S = 0 ∨ sInf S = 1) with h0 | h1
      · rw [h0, Nat.cast_zero, edist_eq_zero_iff] at hduv; exact huv hduv
      · rw [h1, Nat.cast_one, edist_eq_one_iff_adj] at hduv; exact hnadj hduv
    have hd_eq2 : sInf S = 2 := by
      by_contra hne2
      obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe hduv
      cases p with
      | nil => simp at hp; omega
      | @cons _ w₁ _ h01 p₁ =>
        cases p₁ with
        | nil => simp at hp; omega
        | @cons _ w₂ _ h12 p₂ =>
          have hp2_len : p₂.length + 2 = sInf S := by simpa using hp
          have hdw2_le : G.edist u w₂ ≤ 2 := (Walk.cons h01 (Walk.cons h12 Walk.nil)).edist_le
          have hw2v_le : G.edist w₂ v ≤ p₂.length := p₂.edist_le
          have huw2 : u ≠ w₂ := fun heq ↦ by
            have hle1 : G.edist u v ≤ (p₂.length : ℕ∞) := heq ▸ hw2v_le
            rw [hduv] at hle1
            have hle2 : sInf S ≤ p₂.length := by exact_mod_cast hle1
            omega
          have hnadj_uw2 : ¬ G.Adj u w₂ := fun hadj ↦ by
            have hle1 : G.edist u v ≤ 1 + (p₂.length : ℕ∞) :=
              G.edist_triangle.trans (add_le_add (edist_eq_one_iff_adj.mpr hadj |>.le) hw2v_le)
            rw [hduv] at hle1
            have hle2 : sInf S ≤ 1 + p₂.length := by exact_mod_cast hle1
            omega
          obtain ⟨d', hd'⟩ :=
            ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hdw2_le (ENat.natCast_lt_top 2)).ne
          have hmin := Nat.sInf_le (s := S) ⟨u, w₂, huw2, hnadj_uw2, hd'.symm⟩
          have hd'le : d' ≤ 2 := by exact_mod_cast (hd' ▸ hdw2_le : (d' : ℕ∞) ≤ 2)
          omega
    obtain ⟨w, hw⟩ := (edist_eq_two_iff.mp (by simpa [hd_eq2] using hduv)).2.2
    rw [mem_commonNeighbors] at hw
    refine ⟨fun _ ↦ {u, w, v}, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun _ ↦ ?_⟩
    exact isSeagull_iff_exists_triple.mpr ⟨u, w, v, huv, hw.1, hw.2.symm, hnadj, rfl⟩

/-- On a connected graph, having a seagull packing of size `1` is equivalent to being
`1`-vertex-connected and admitting an anti-matching of size `1`. -/
theorem Connected.hasSeagullPacking_one_iff_isVertexConnected_and_hasAntiMatching
    (hconn : G.Connected) :
    HasSeagullPacking G 1 ↔ G.IsVertexConnected 1 ∧ HasAntiMatching G 1 := by
  rw [Connected.hasSeagullPacking_one_iff_ne_top hconn, isVertexConnected_one,
    hasAntiMatching_one_iff]
  refine ⟨fun hne ↦ ⟨⟨hconn, ?_⟩, hne⟩, fun h ↦ h.2⟩
  by_contra! hsub
  exact hne (by ext a b; simp [Subsingleton.elim a b])

/-- Unconditional size-`1` sufficiency. -/
theorem hasSeagullPacking_one_of_isVertexConnected_of_hasAntiMatching
    (hconn : G.IsVertexConnected 1) (hanti : HasAntiMatching G 1) :
    HasSeagullPacking G 1 :=
  (Connected.hasSeagullPacking_one_iff_isVertexConnected_and_hasAntiMatching
    (isVertexConnected_one.mp hconn).1).mpr ⟨hconn, hanti⟩

/-! #### 4d. Five-Wheel Sharpness Obstruction at Size Two -/

private lemma wheelGraph_five_isIndepSet_card_le :
    ∀ S : Finset (Option (Fin 5)),
      (wheelGraph 5).IsIndepSet (S : Set (Option (Fin 5))) → S.card ≤ 2 := by decide

private lemma wheelGraph_five_clique_dichotomy :
    ∀ S : Finset (Option (Fin 5)),
      (wheelGraph 5).IsClique (S : Set (Option (Fin 5))) →
        S.card ≤ 2 ∨
          (S.card = 3 ∧ ∀ x ∉ S,
            (∃ c ∈ S, (wheelGraph 5).Adj x c) ∧ (∃ c ∈ S, ¬ (wheelGraph 5).Adj x c)) := by
  decide

/-- The five-wheel `wheelGraph 5` has independence number `2`. -/
theorem indepNum_wheelGraph_five : (wheelGraph 5).indepNum = 2 := by
  refine le_antisymm (csSup_le' fun n ⟨S, hS⟩ ↦
    hS.card_eq ▸ wheelGraph_five_isIndepSet_card_le S hS.isIndepSet) ?_
  have hind : (wheelGraph 5).IsIndepSet ({some 0, some 2} : Finset (Option (Fin 5))) := by decide
  simpa [Finset.card_pair (by decide : (some (0 : Fin 5) : Option (Fin 5)) ≠ some 2)] using
    hind.card_le_indepNum

/-- The five-wheel `wheelGraph 5` is `2`-vertex-connected. -/
theorem isVertexConnected_wheelGraph_five_two : (wheelGraph 5).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_natCard]; norm_num, fun {S} hS ↦ ?_⟩
  have hSsub := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hS)
  intro u v
  by_cases hnone : none ∈ S
  · have hnone_only : ∀ x : Option (Fin 5), x ∈ S → x = none := fun x hx ↦ hSsub hx hnone
    have extract : ∀ x : ↥Sᶜ, ∃ i : Fin 5, x.1 = some i := fun x ↦ by
      cases hx : x.1 with
      | none => exact absurd (by simpa [hx] using hnone) x.2
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ := extract u
    obtain ⟨j, hj⟩ := extract v
    obtain ⟨p⟩ := (preconnected_cycleGraph (n := 5)) i j
    let hom : cycleGraph 5 →g (wheelGraph 5).induce Sᶜ :=
      ⟨fun k ↦ ⟨some k, fun h ↦ absurd (hnone_only (some k) h) (by simp)⟩,
        fun hadj ↦ (wheelGraph_adj_some_some 5 _ _).mpr hadj⟩
    have hu_eq : u = hom i := Subtype.ext hi
    have hv_eq : v = hom j := Subtype.ext hj
    rw [hu_eq, hv_eq]
    exact (p.map hom).reachable
  · have to_none : ∀ x : ↥Sᶜ, ((wheelGraph 5).induce Sᶜ).Reachable x ⟨none, hnone⟩ := fun x ↦ by
      cases hx : x.1 with
      | none =>
        have hx' : x = ⟨none, hnone⟩ := Subtype.ext hx
        rw [hx']
      | some i => exact Adj.reachable (by change (wheelGraph 5).Adj x.1 none; rw [hx]; trivial)
    exact (to_none u).trans (to_none v).symm

/-- Every clique of the five-wheel `wheelGraph 5` has capacity at least `2`. -/
theorem two_le_cliqueCapacity_wheelGraph_five :
    ∀ C : Set (Option (Fin 5)), (wheelGraph 5).IsClique C →
      (2 : ℚ) ≤ cliqueCapacity (wheelGraph 5) C := by
  classical
  intro C hC
  let Cfin : Finset (Option (Fin 5)) := (Set.toFinite C).toFinset
  have hCcoe : (Cfin : Set (Option (Fin 5))) = C := Set.Finite.coe_toFinset _
  have htwo := two_mul_cliqueCapacity (wheelGraph 5) C
  have hsum := Set.ncard_add_ncard_compl C
  have hCcard : C.ncard = Cfin.card := Set.ncard_eq_toFinset_card C (Set.toFinite C)
  have htot : Nat.card (Option (Fin 5)) = 6 := by simp
  rcases wheelGraph_five_clique_dichotomy Cfin (hCcoe ▸ hC) with hle2 | ⟨h3, hmix⟩
  · have hcompQ : (4 : ℚ) ≤ ((Cᶜ : Set (Option (Fin 5))).ncard : ℚ) := by
      exact_mod_cast (by omega : 4 ≤ (Cᶜ : Set (Option (Fin 5))).ncard)
    have hmixQ : (0 : ℚ) ≤ ((cliqueMixedSet (wheelGraph 5) C).ncard : ℚ) := Nat.cast_nonneg _
    linarith
  · have hccard : (Cᶜ : Set (Option (Fin 5))).ncard = 3 := by omega
    have hsub : Cᶜ ⊆ cliqueMixedSet (wheelGraph 5) C := fun x hx ↦
      mem_cliqueMixedSet_iff.mpr ⟨hx, by simpa [← hCcoe] using hmix x (by simpa [Cfin] using hx)⟩
    have hmix_ge : 3 ≤ (cliqueMixedSet (wheelGraph 5) C).ncard :=
      hccard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have hccardQ : ((Cᶜ : Set (Option (Fin 5))).ncard : ℚ) = 3 := by exact_mod_cast hccard
    have hmixQ : (3 : ℚ) ≤ ((cliqueMixedSet (wheelGraph 5) C).ncard : ℚ) := by
      exact_mod_cast hmix_ge
    linarith

/-- The five-wheel `wheelGraph 5` admits an anti-matching of size `2`. -/
theorem hasAntiMatching_wheelGraph_five_two : HasAntiMatching (wheelGraph 5) 2 := by
  rw [hasAntiMatching_iff_exists_pairs]
  let u : Fin 2 → Option (Fin 5) | 0 => some 0 | 1 => some 1
  let v : Fin 2 → Option (Fin 5) | 0 => some 2 | 1 => some 3
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [u]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro i; fin_cases i <;> decide

/-- The five-wheel `wheelGraph 5` has no seagull packing of size `2`. -/
theorem not_hasSeagullPacking_wheelGraph_five_two : ¬ HasSeagullPacking (wheelGraph 5) 2 := by
  intro ⟨P, hdisj, hP⟩
  have hdisj01 := hdisj (by decide : (0 : Fin 2) ≠ 1)
  have huniv : P 0 ∪ P 1 = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _),
      (hP 0).ncard_eq, (hP 1).ncard_eq]
    simp
  have h_aux : ∀ {i₀ i₁ : Fin 2}, i₀ ≠ i₁ → none ∈ P i₀ → False := by
    intro i₀ i₁ hne hnone
    have hnone1 : none ∉ P i₁ := fun h ↦ Set.disjoint_left.mp (hdisj hne) hnone h
    obtain ⟨a, b, c, hac, _, _, hnadj, hP0eq⟩ := isSeagull_iff_exists_triple.mp (hP i₀)
    have h_not_a : a ≠ none := fun h ↦ by
      cases hc : c with
      | none => exact hac (h.trans hc.symm)
      | some k => exact hnadj (h ▸ hc ▸ wheelGraph_adj_none_some 5 k)
    have h_not_c : c ≠ none := fun h ↦ by
      cases ha : a with
      | none => exact hac (ha.trans h.symm)
      | some k => exact hnadj (ha ▸ h ▸ wheelGraph_adj_some_none 5 k)
    have hb_none : b = none := by
      have h0' := hnone; rw [hP0eq] at h0'
      rcases h0' with rfl | rfl | rfl
      · exact (h_not_a rfl).elim
      · rfl
      · exact (h_not_c rfl).elim
    obtain ⟨i, rfl⟩ : ∃ i : Fin 5, a = some i := by
      cases a with | none => exact (h_not_a rfl).elim | some i => exact ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin 5, c = some j := by
      cases c with | none => exact (h_not_c rfl).elim | some j => exact ⟨j, rfl⟩
    have hisol : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
        ∃ x : Fin 5, x ≠ a ∧ x ≠ b ∧ ∀ y : Fin 5, y ≠ a → y ≠ b → ¬ (cycleGraph 5).Adj x y := by
      decide
    obtain ⟨x, hxi, hxj, hx_nadj⟩ := hisol i j (fun h ↦ hac (congrArg some h))
      (fun hadj ↦ hnadj ((wheelGraph_adj_some_some 5 i j).mpr hadj))
    have hx0 : some x ∉ P i₀ := by rw [hP0eq, hb_none]; simp [hxi, hxj]
    have hx1 : some x ∈ P i₁ := by
      have huniv' : P i₀ ∪ P i₁ = Set.univ := by
        fin_cases i₀ <;> fin_cases i₁ <;>
          first | exact absurd rfl hne | exact huniv | exact Set.union_comm (P 0) (P 1) ▸ huniv
      exact (huniv' ▸ Set.mem_univ (some x)).resolve_left hx0
    obtain ⟨z, hz, hz_ne⟩ : ∃ z ∈ P i₁, z ≠ some x := by
      by_contra! hsub
      have hle1 : (P i₁).ncard ≤ 1 :=
        (Set.ncard_le_ncard (show P i₁ ⊆ {some x} from fun z hz ↦ hsub z hz)
          (Set.toFinite _)).trans (Set.ncard_singleton (some x)).le
      rw [(hP i₁).ncard_eq] at hle1; omega
    obtain ⟨p⟩ := (hP i₁).connected_induce.preconnected ⟨some x, hx1⟩ ⟨z, hz⟩
    cases p with
    | nil => exact hz_ne rfl
    | @cons _ w _ hxw _ =>
      have hw0 : w.1 ∉ P i₀ := fun h ↦ Set.disjoint_left.mp (hdisj hne) h w.2
      cases hw' : w.1 with
      | none => exact hnone1 (hw' ▸ w.2)
      | some y =>
        have hyi : y ≠ i := fun h ↦ hw0 (by rw [hP0eq, hw', h]; simp)
        have hyj : y ≠ j := fun h ↦ hw0 (by rw [hP0eq, hw', h]; simp)
        exact hx_nadj y hyi hyj ((wheelGraph_adj_some_some 5 x y).mp
          (by change (wheelGraph 5).Adj (some x) w.1 at hxw; rwa [hw'] at hxw))
  rcases (huniv ▸ Set.mem_univ (none : Option (Fin 5))) with h0 | h1
  · exact h_aux (by decide : (0 : Fin 2) ≠ 1) h0
  · exact h_aux (by decide : (1 : Fin 2) ≠ 0) h1

/-- Combined five-wheel obstruction at `ℓ = 2`. -/
theorem wheelGraph_five_seagull_obstruction :
    (wheelGraph 5).indepNum = 2 ∧
      3 * 2 ≤ Nat.card (Option (Fin 5)) ∧
      (wheelGraph 5).IsVertexConnected 2 ∧
      (∀ C : Set (Option (Fin 5)), (wheelGraph 5).IsClique C →
        (2 : ℚ) ≤ cliqueCapacity (wheelGraph 5) C) ∧
      HasAntiMatching (wheelGraph 5) 2 ∧
      ¬ HasSeagullPacking (wheelGraph 5) 2 :=
  ⟨indepNum_wheelGraph_five, by simp, isVertexConnected_wheelGraph_five_two,
    two_le_cliqueCapacity_wheelGraph_five, hasAntiMatching_wheelGraph_five_two,
    not_hasSeagullPacking_wheelGraph_five_two⟩

/-! #### 4e. Contraction of Seagulls and the Five-Wheel Triangle-Extension Minor -/

/-- Contraction of seagulls into a complete split graph minor. -/
theorem isMinor_completeSplitGraph_of_hasSeagullPacking [Finite V] (hα : G.indepNum ≤ 2)
    {ℓ r : ℕ} (hpack : HasSeagullPacking G ℓ) (hr : 3 * ℓ + r ≤ Nat.card V) :
    (completeSplitGraph ℓ r).IsMinor G := by
  classical
  cases nonempty_fintype V
  obtain ⟨P, hdisj, hP⟩ := hpack
  let used : Finset V := (Finset.univ : Finset (Fin ℓ)).biUnion fun i ↦ (hP i).finite.toFinset
  have hused_card : used.card = 3 * ℓ := by
    rw [Finset.card_biUnion]
    · simp only [← Set.ncard_eq_toFinset_card _ (hP _).finite, (hP _).ncard_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun _ hxi hxj ↦
        Set.disjoint_left.mp (hdisj hij)
          ((hP i).finite.mem_toFinset.mp hxi) ((hP j).finite.mem_toFinset.mp hxj)
  have hrem_ncard : r ≤ ((used : Set V)ᶜ).ncard := by
    have hsum := Set.ncard_add_ncard_compl (used : Set V)
    rw [Set.ncard_coe_finset, hused_card] at hsum; omega
  obtain ⟨fR, hfR_inj, hfR_mem⟩ := exists_inj_of_le_ncard hrem_ncard
  have hfR_not : ∀ j i, fR j ∉ P i := fun j i hmem ↦ (hfR_mem j)
    (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, (hP i).finite.mem_toFinset.mpr hmem⟩))
  let B : Fin ℓ ⊕ Fin r → Set V
    | .inl i => P i
    | .inr j => {fR j}
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact (hP i).nonempty
    · exact Set.singleton_nonempty _
  · rintro (i | j)
    · exact (hP i).connected_induce
    · exact isConnected_singleton _
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hdisj (fun h ↦ hne (congrArg Sum.inl h))
    · exact Set.disjoint_singleton_right.mpr (hfR_not j₂ i₁)
    · exact Set.disjoint_singleton_left.mpr (hfR_not j₁ i₂)
    · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Sum.inr (hfR_inj h))
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · obtain ⟨w, hw⟩ := (hP i₂).nonempty
      obtain ⟨p, hp, hwp⟩ := (hP i₁).exists_adj_of_notMem hα
        (Set.disjoint_right.mp (hdisj (fun h ↦ hadj.ne (congrArg Sum.inl h))) hw)
      exact ⟨p, hp, w, hw, hwp.symm⟩
    · obtain ⟨p, hp, hwp⟩ := (hP i₁).exists_adj_of_notMem hα (hfR_not j₂ i₁)
      exact ⟨p, hp, fR j₂, rfl, hwp.symm⟩
    · obtain ⟨p, hp, hwp⟩ := (hP i₂).exists_adj_of_notMem hα (hfR_not j₁ i₂)
      exact ⟨fR j₁, rfl, p, hp, hwp⟩
    · exact ((completeSplitGraph_adj_inr_inr ℓ r j₁ j₂) hadj).elim

/-- Contraction of seagulls alongside a disjoint clique `C` of cardinality `c` yields a
`K_{c + ℓ}` minor. -/
theorem hasCliqueMinor_add_of_hasSeagullPacking_of_isClique [Finite V] (hα : G.indepNum ≤ 2)
    {ℓ c : ℕ} {P : Fin ℓ → Set V} (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hP : ∀ i, IsSeagull G (P i)) {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = c)
    (hCdisj : ∀ i, Disjoint C (P i)) : G.HasCliqueMinor (c + ℓ) := by
  obtain ⟨fC, hfC_inj, hfC_mem⟩ := exists_inj_of_le_ncard hCcard.ge
  let B : Fin c ⊕ Fin ℓ → Set V
    | .inl j => {fC j}
    | .inr i => P i
  have hminor : (⊤ : SimpleGraph (Fin c ⊕ Fin ℓ)).IsMinor G := by
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (j | i)
      · exact Set.singleton_nonempty _
      · exact (hP i).nonempty
    · rintro (j | i)
      · exact isConnected_singleton _
      · exact (hP i).connected_induce
    · rintro (j₁ | i₁) (j₂ | i₂) hne
      · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Sum.inl (hfC_inj h))
      · exact Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (hCdisj i₂) (hfC_mem j₁))
      · exact Set.disjoint_singleton_right.mpr (Set.disjoint_left.mp (hCdisj i₁) (hfC_mem j₂))
      · exact hdisj (fun h ↦ hne (congrArg Sum.inr h))
    · rintro (j₁ | i₁) (j₂ | i₂) hne
      · exact ⟨fC j₁, rfl, fC j₂, rfl,
          hC (hfC_mem j₁) (hfC_mem j₂) (fun h ↦ hne (congrArg Sum.inl (hfC_inj h)))⟩
      · obtain ⟨p, hp, hfp⟩ := (hP i₂).exists_adj_of_notMem hα
          (Set.disjoint_left.mp (hCdisj i₂) (hfC_mem j₁))
        exact ⟨fC j₁, rfl, p, hp, hfp⟩
      · obtain ⟨p, hp, hfp⟩ := (hP i₁).exists_adj_of_notMem hα
          (Set.disjoint_left.mp (hCdisj i₁) (hfC_mem j₂))
        exact ⟨p, hp, fC j₂, rfl, hfp.symm⟩
      · obtain ⟨w, hw⟩ := (hP i₂).nonempty
        obtain ⟨p, hp, hwp⟩ := (hP i₁).exists_adj_of_notMem hα
          (Set.disjoint_right.mp (hdisj (fun h ↦ hne (congrArg Sum.inr h))) hw)
        exact ⟨p, hp, w, hw, hwp.symm⟩
  rw [hasCliqueMinor_iff]
  let iso : (⊤ : SimpleGraph (Fin (c + ℓ))) ≃g (⊤ : SimpleGraph (Fin c ⊕ Fin ℓ)) :=
    ⟨finSumFinEquiv.symm, by simp⟩
  exact iso.isMinor_congr_left.mpr hminor

/-- Branch-set contraction helper for an edge `{u, v}`, `m` disjoint seagulls outside `{u, v}`,
and a subset `B ⊆ G.setClosedNeighborSet {u, v}` disjoint from `{u, v}` and all seagulls:
if `r ≤ B.ncard`, then `completeSplitGraph (m + 1) r` is a minor of `G`. -/
theorem isMinor_completeSplitGraph_of_adj_of_seagulls_of_subset_setClosedNeighborSet
    [Finite V] (hα : G.indepNum ≤ 2) {u v : V} (huv : G.Adj u v) {m r : ℕ}
    {P : Fin m → Set V} (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j)))
    (hP : ∀ i, IsSeagull G (P i)) (hPuv : ∀ i, u ∉ P i ∧ v ∉ P i)
    {B : Set V} (hBsub : B ⊆ G.setClosedNeighborSet ({u, v} : Set V))
    (hBdisj : u ∉ B ∧ v ∉ B ∧ ∀ i, Disjoint B (P i)) (hr : r ≤ B.ncard) :
    (completeSplitGraph (m + 1) r).IsMinor G := by
  obtain ⟨fB, hfB_inj, hfB_mem⟩ := exists_inj_of_le_ncard hr
  let L : Fin (m + 1) → Set V := Fin.cases ({u, v} : Set V) P
  let Br : Fin (m + 1) ⊕ Fin r → Set V
    | .inl i => L i
    | .inr j => {fB j}
  have hL_ne : ∀ i, (L i).Nonempty :=
    Fin.cases (show (L 0).Nonempty from ⟨u, by simp [L]⟩) (fun k ↦ (hP k).nonempty)
  have hL_conn : ∀ i, (G.induce (L i)).Connected := by
    refine Fin.cases ?_ (fun k ↦ (hP k).connected_induce)
    rw [connected_iff]
    refine ⟨?_, ⟨⟨u, by simp [L]⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have huv' : (G.induce ({u, v} : Set V)).Adj ⟨u, by simp⟩ ⟨v, by simp⟩ := huv
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable huv'
    · exact (Adj.reachable huv').symm
    · exact Reachable.refl _
  have hL_disj : Pairwise (fun i₁ i₂ ↦ Disjoint (L i₁) (L i₂)) := by
    have hPuv_disj : ∀ k : Fin m, Disjoint ({u, v} : Set V) (P k) := fun k ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rcases hx₁ with rfl | rfl
        · exact (hPuv k).1 hx₂
        · exact (hPuv k).2 hx₂
    intro i₁ i₂ hne
    refine Fin.cases (motive := fun i₁ ↦ ∀ i₂, i₁ ≠ i₂ → Disjoint (L i₁) (L i₂))
      (fun i₂ hi₂ ↦ Fin.cases (fun h ↦ (h rfl).elim) (fun k _ ↦ hPuv_disj k) i₂ hi₂)
      (fun k₁ i₂ hi₂ ↦ Fin.cases (fun _ ↦ (hPuv_disj k₁).symm)
        (fun k₂ hk₂ ↦ hdisj fun h ↦ hk₂ (congrArg Fin.succ h)) i₂ hi₂)
      i₁ i₂ hne
  have hLB_disj : ∀ i j, fB j ∉ L i := fun i j ↦
    Fin.cases (by
      rintro (rfl | rfl)
      · exact hBdisj.1 (hfB_mem j)
      · exact hBdisj.2.1 (hfB_mem j))
      (fun k hmem ↦ Set.disjoint_left.mp (hBdisj.2.2 k) (hfB_mem j) hmem) i
  have hL_adj : ∀ (i : Fin (m + 1)) (T : Set V), i ≠ 0 → T.Nonempty → Disjoint (L i) T →
      ∃ a ∈ L i, ∃ b ∈ T, G.Adj a b := fun i T hi hTne hTd ↦ by
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
    obtain ⟨w, hwT⟩ := hTne
    obtain ⟨p, hp, hwp⟩ := (hP k).exists_adj_of_notMem hα (Set.disjoint_right.mp hTd hwT)
    exact ⟨p, hp, w, hwT, hwp.symm⟩
  have huv_B : ∀ j, ∃ a ∈ ({u, v} : Set V), G.Adj a (fB j) := fun j ↦ by
    rcases (mem_setClosedNeighborSet G {u, v} (fB j)).mp (hBsub (hfB_mem j)) with
      (rfl | rfl) | ⟨a, ha, haj⟩
    · exact (hBdisj.1 (hfB_mem j)).elim
    · exact (hBdisj.2.1 (hfB_mem j)).elim
    · exact ⟨a, ha, haj⟩
  refine (isMinor_iff _ _).mpr ⟨Br, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro (i | j)
    · exact hL_ne i
    · exact Set.singleton_nonempty _
  · rintro (i | j)
    · exact hL_conn i
    · exact isConnected_singleton _
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · exact hL_disj (fun h ↦ hne (congrArg Sum.inl h))
    · exact Set.disjoint_singleton_right.mpr (hLB_disj i₁ j₂)
    · exact Set.disjoint_singleton_left.mpr (hLB_disj i₂ j₁)
    · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Sum.inr (hfB_inj h))
  · rintro (i₁ | j₁) (i₂ | j₂) hadj
    · by_cases hi1 : i₁ = 0
      · subst hi1
        have hi2 : i₂ ≠ 0 := fun h ↦ hadj.ne (congrArg Sum.inl h.symm)
        obtain ⟨b, hb, a, ha, hba⟩ :=
          hL_adj i₂ {u, v} hi2 ⟨u, by simp⟩ (hL_disj hi2.symm).symm
        exact ⟨a, ha, b, hb, hba.symm⟩
      · exact hL_adj i₁ (L i₂) hi1 (hL_ne i₂) (hL_disj fun h ↦ hadj.ne (congrArg Sum.inl h))
    · by_cases hi1 : i₁ = 0
      · subst hi1; obtain ⟨a, ha, haf⟩ := huv_B j₂; exact ⟨a, ha, fB j₂, rfl, haf⟩
      · exact hL_adj i₁ {fB j₂} hi1 (Set.singleton_nonempty _)
          (Set.disjoint_singleton_right.mpr (hLB_disj i₁ j₂))
    · by_cases hi2 : i₂ = 0
      · subst hi2; obtain ⟨a, ha, haf⟩ := huv_B j₁; exact ⟨fB j₁, rfl, a, ha, haf.symm⟩
      · obtain ⟨b, hb, a, ha, hba⟩ := hL_adj i₂ {fB j₁} hi2 (Set.singleton_nonempty _)
          (Set.disjoint_singleton_right.mpr (hLB_disj i₂ j₁))
        exact ⟨a, ha, b, hb, hba.symm⟩
    · exact ((completeSplitGraph_adj_inr_inr (m + 1) r j₁ j₂) hadj).elim

/-- The $W_5$ triangle-extension minor lemma: if `G` is finite with $\alpha(G) \le 2$, `C` is a
clique of size `3`, and `G.induce Cᶜ` is isomorphic to `wheelGraph 5`, then `G` contains a
`K₅`-minor. -/
theorem hasCliqueMinor_five_of_isClique_three_of_indepNum_le_two_of_compl_iso_wheelGraph_five
    [Finite V] (hα : G.indepNum ≤ 2) {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = 3)
    (hiso : Nonempty (G.induce Cᶜ ≃g wheelGraph 5)) : G.HasCliqueMinor 5 := by
  classical
  obtain ⟨e⟩ := hiso
  let f : Option (Fin 5) → V := fun x ↦ (e.symm x).1
  have hf_mem : ∀ x, f x ∉ C := fun x ↦ (e.symm x).2
  have hf_inj : Function.Injective f := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
  have hf_adj : ∀ {x y}, (wheelGraph 5).Adj x y ↔ G.Adj (f x) (f y) := fun {x y} ↦
    e.symm.map_rel_iff.symm
  let T : Fin 5 → Set V := fun j ↦ {f none, f (some j), f (some (j + 1))}
  have hT_sub : ∀ j, T j ⊆ Cᶜ := fun j _ hx ↦ by
    rcases hx with rfl | rfl | rfl <;> exact hf_mem _
  have hT_conn : ∀ j, (G.induce (T j)).Connected := fun j ↦ by
    have h01 : G.Adj (f none) (f (some j)) := hf_adj.mp (wheelGraph_adj_none_some 5 j)
    have h02 : G.Adj (f none) (f (some (j + 1))) := hf_adj.mp (wheelGraph_adj_none_some 5 (j + 1))
    rw [connected_iff]
    refine ⟨?_, ⟨⟨f none, by simp [T]⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have reach_none : ∀ z (hz : z ∈ T j),
        (G.induce (T j)).Reachable ⟨z, hz⟩ ⟨f none, by simp [T]⟩ := fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · exact Reachable.refl _
      · exact (Adj.reachable (show (G.induce (T j)).Adj ⟨f none, by simp [T]⟩
          ⟨f (some j), by simp [T]⟩ from h01)).symm
      · exact (Adj.reachable (show (G.induce (T j)).Adj ⟨f none, by simp [T]⟩
          ⟨f (some (j + 1)), by simp [T]⟩ from h02)).symm
    exact (reach_none a ha).trans (reach_none b hb).symm
  have hpair_rim : ∀ j₁ j₂ : Fin 5, j₁ ≠ j₂ →
      ∃ a ∈ ({j₁, j₁ + 1} : Finset (Fin 5)), ∃ b ∈ ({j₂, j₂ + 1} : Finset (Fin 5)),
        a ≠ b ∧ ¬ (cycleGraph 5).Adj a b := by decide
  have hanti_at_most_one : ∀ c ∈ C, ∀ j₁ j₂ : Fin 5,
      G.IsAntiCompleteBetween {c} (T j₁) → G.IsAntiCompleteBetween {c} (T j₂) → j₁ = j₂ := by
    intro c hc j₁ j₂ hj₁ hj₂
    by_contra hne
    obtain ⟨a, ha, b, hb, hab, hnadj_ab⟩ := hpair_rim j₁ j₂ hne
    have haT : f (some a) ∈ T j₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [T]
    have hbT : f (some b) ∈ T j₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [T]
    have hca : ¬ G.Adj c (f (some a)) := hj₁ rfl haT
    have hcb : ¬ G.Adj c (f (some b)) := hj₂ rfl hbT
    have hab_G : ¬ G.Adj (f (some a)) (f (some b)) :=
      fun hadj ↦ hnadj_ab ((wheelGraph_adj_some_some 5 a b).mp (hf_adj.mpr hadj))
    have hIind : G.IsIndepSet (({c, f (some a), f (some b)} : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact hxy rfl
      · exact hca hadj
      · exact hcb hadj
      · exact hca hadj.symm
      · exact hxy rfl
      · exact hab_G hadj
      · exact hcb hadj.symm
      · exact hab_G hadj.symm
      · exact hxy rfl
    have hc_ne_a : c ≠ f (some a) := fun h ↦ hf_mem (some a) (h ▸ hc)
    have hc_ne_b : c ≠ f (some b) := fun h ↦ hf_mem (some b) (h ▸ hc)
    have hIcard : ({c, f (some a), f (some b)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hc_ne_a, hc_ne_b]),
        Finset.card_pair (fun h ↦ hab (Option.some.inj (hf_inj h)))]
    have hle := hIind.card_le_indepNum
    omega
  have hex_j : ∃ j : Fin 5, ∀ c ∈ C, ∃ t ∈ T j, G.Adj c t := by
    let bad : Finset (Fin 5) :=
      Finset.univ.filter fun j ↦ ∃ c ∈ C, G.IsAntiCompleteBetween {c} (T j)
    let Cfin := (Set.toFinite C).toFinset
    have hbad_le : bad.card ≤ 3 := by
      let g : Fin 5 → V := fun j ↦
        if h : ∃ c ∈ C, G.IsAntiCompleteBetween {c} (T j) then h.choose else f none
      have hmaps : Set.MapsTo g (bad : Set (Fin 5)) (Cfin : Set V) := fun j hj ↦ by
        have hex' := (Finset.mem_filter.mp hj).2
        simp only [g, hex', ↓reduceDIte, Finset.mem_coe, Cfin, Set.Finite.mem_toFinset]
        exact hex'.choose_spec.1
      have hinj : Set.InjOn g (bad : Set (Fin 5)) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have hex₁ := (Finset.mem_filter.mp hj₁).2
        have hex₂ := (Finset.mem_filter.mp hj₂).2
        simp only [g, hex₁, hex₂, ↓reduceDIte] at heq
        exact hanti_at_most_one hex₁.choose hex₁.choose_spec.1 j₁ j₂
          hex₁.choose_spec.2 (heq ▸ hex₂.choose_spec.2)
      exact (Finset.card_le_card_of_injOn g hmaps hinj).trans
        (by rw [← Set.ncard_eq_toFinset_card C (Set.toFinite C), hCcard])
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega : 0 < (Finset.univ \ bad).card)
    refine ⟨j, fun c hc ↦ ?_⟩
    by_contra! hno
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, c, hc,
      fun _ hxc t ht ↦ (Set.mem_singleton_iff.mp hxc) ▸ hno t ht⟩)
  obtain ⟨j, hj⟩ := hex_j
  let P : Set V := {f (some (j + 2)), f (some (j + 3)), f (some (j + 4))}
  have hP_seagull : IsSeagull G P := by
    have h24 : ∀ k : Fin 5, k + 2 ≠ k + 4 := by decide
    have h23 : ∀ k : Fin 5, (cycleGraph 5).Adj (k + 2) (k + 3) := by decide
    have h34 : ∀ k : Fin 5, (cycleGraph 5).Adj (k + 3) (k + 4) := by decide
    have hn24 : ∀ k : Fin 5, ¬ (cycleGraph 5).Adj (k + 2) (k + 4) := by decide
    exact isSeagull_iff_exists_triple.mpr ⟨f (some (j + 2)), f (some (j + 3)), f (some (j + 4)),
      fun h ↦ h24 j (Option.some.inj (hf_inj h)),
      hf_adj.mp ((wheelGraph_adj_some_some 5 _ _).mpr (h23 j)),
      hf_adj.mp ((wheelGraph_adj_some_some 5 _ _).mpr (h34 j)),
      fun h ↦ hn24 j ((wheelGraph_adj_some_some 5 _ _).mp (hf_adj.mpr h)), rfl⟩
  have hP_disj_T : Disjoint P (T j) := by
    rw [Set.disjoint_left]
    intro x hxP hxT
    rcases hxP with rfl | rfl | rfl <;> rcases hxT with h | h | h <;>
      exact absurd (hf_inj h) (by simp)
  have hP_sub : P ⊆ Cᶜ := fun _ hx ↦ by
    rcases hx with rfl | rfl | rfl <;> exact hf_mem _
  obtain ⟨cV, hcV_inj, hcV_mem⟩ := exists_inj_of_le_ncard hCcard.ge
  let B : Fin 3 ⊕ Fin 2 → Set V
    | .inl i => {cV i}
    | .inr 0 => T j
    | .inr 1 => P
  have hminor : (⊤ : SimpleGraph (Fin 3 ⊕ Fin 2)).IsMinor G := by
    refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | x)
      · exact Set.singleton_nonempty _
      · fin_cases x
        · exact ⟨f none, Set.mem_insert _ _⟩
        · exact hP_seagull.nonempty
    · rintro (i | x)
      · exact isConnected_singleton _
      · fin_cases x
        · exact hT_conn j
        · exact hP_seagull.connected_induce
    · rintro (i₁ | x₁) (i₂ | x₂) hne
      · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg Sum.inl (hcV_inj h))
      · fin_cases x₂
        · exact Set.disjoint_singleton_left.mpr fun h ↦ (hT_sub j h) (hcV_mem i₁)
        · exact Set.disjoint_singleton_left.mpr fun h ↦ (hP_sub h) (hcV_mem i₁)
      · fin_cases x₁
        · exact Set.disjoint_singleton_right.mpr fun h ↦ (hT_sub j h) (hcV_mem i₂)
        · exact Set.disjoint_singleton_right.mpr fun h ↦ (hP_sub h) (hcV_mem i₂)
      · fin_cases x₁ <;> fin_cases x₂
        · exact (hne rfl).elim
        · exact hP_disj_T.symm
        · exact hP_disj_T
        · exact (hne rfl).elim
    · have hTP : ∃ p ∈ P, G.Adj (f none) p := hP_seagull.exists_adj_of_notMem hα
        fun hmem ↦ Set.disjoint_left.mp hP_disj_T hmem (Set.mem_insert _ _)
      rintro (i₁ | x₁) (i₂ | x₂) hne
      · exact ⟨cV i₁, rfl, cV i₂, rfl,
          hC (hcV_mem i₁) (hcV_mem i₂) (fun h ↦ hne (congrArg Sum.inl (hcV_inj h)))⟩
      · fin_cases x₂
        · obtain ⟨t, ht, hct⟩ := hj (cV i₁) (hcV_mem i₁); exact ⟨cV i₁, rfl, t, ht, hct⟩
        · obtain ⟨p, hp, hcp⟩ := hP_seagull.exists_adj_of_notMem hα
            fun hm ↦ hP_sub hm (hcV_mem i₁)
          exact ⟨cV i₁, rfl, p, hp, hcp⟩
      · fin_cases x₁
        · obtain ⟨t, ht, hct⟩ := hj (cV i₂) (hcV_mem i₂); exact ⟨t, ht, cV i₂, rfl, hct.symm⟩
        · obtain ⟨p, hp, hcp⟩ := hP_seagull.exists_adj_of_notMem hα
            fun hm ↦ hP_sub hm (hcV_mem i₂)
          exact ⟨p, hp, cV i₂, rfl, hcp.symm⟩
      · fin_cases x₁ <;> fin_cases x₂
        · exact (hne rfl).elim
        · obtain ⟨p, hp, htp⟩ := hTP; exact ⟨f none, Set.mem_insert _ _, p, hp, htp⟩
        · obtain ⟨p, hp, htp⟩ := hTP; exact ⟨p, hp, f none, Set.mem_insert _ _, htp.symm⟩
        · exact (hne rfl).elim
  rw [hasCliqueMinor_iff]
  let iso : (⊤ : SimpleGraph (Fin 5)) ≃g (⊤ : SimpleGraph (Fin 3 ⊕ Fin 2)) :=
    ⟨(finSumFinEquiv (m := 3) (n := 2)).symm, by simp⟩
  exact iso.isMinor_congr_left.mpr hminor

end Seagulls

end PaperLib.SimpleGraph
