module

public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Order.WellQuasiOrder.Higman

/-!
# Labelled Graph Minors

This module develops vertex-labelled graph minor models, the labelled graph minor preorder on the
canonical sigma carrier `Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)`, well-foundedness of the
strict labelled minor relation, well-quasi-ordering base cases, and hypothesis-sharpness
counterexamples.

## Main declarations

* `SimpleGraph.IsLabelledMinorModel`, `SimpleGraph.IsLabelledMinor`,
  `SimpleGraph.IsLabelledMinor.isMinor`, `SimpleGraph.IsLabelledMinor.of_injective_of_adj_of_le`,
  `SimpleGraph.IsLabelledMinor.refl`, `SimpleGraph.IsLabelledMinor.trans`,
  `SimpleGraph.isLabelledMinor_const_iff`, `SimpleGraph.Iso.isLabelledMinor_congr_left`,
  `SimpleGraph.Iso.isLabelledMinor_congr_right`
* `SimpleGraph.finLabelledMinorRel`, `SimpleGraph.instIsPreorderFinLabelledMinorRel`,
  `SimpleGraph.strictFinLabelledMinorRel`, `SimpleGraph.IsLabelledMinorClosed`,
  `SimpleGraph.isLabelledMinorClosed_empty`, `SimpleGraph.isLabelledMinorClosed_univ`,
  `SimpleGraph.IsLabelledMinorClosed.inter`, `SimpleGraph.IsLabelledMinorClosed.union`,
  `SimpleGraph.isLabelledMinorClosed_iInter`, `SimpleGraph.isLabelledMinorClosed_iUnion`,
  `SimpleGraph.isLabelledMinorClosed_not_isLabelledMinor`,
  `SimpleGraph.isLabelledMinorClosed_forall_not_isLabelledMinor`,
  `SimpleGraph.finLabelledCopyRel`
* `SimpleGraph.wellFounded_strictFinLabelledMinorRel`
* `SimpleGraph.exists_lt_isLabelledMinor_of_forall_eq_bot`,
  `SimpleGraph.exists_lt_isLabelledMinor_of_forall_eq_top`,
  `SimpleGraph.exists_lt_isLabelledMinor_of_natCard_le`,
  `SimpleGraph.not_wellQuasiOrdered_finLabelledMinorRel_orderDual_nat`,
  `SimpleGraph.isAntichain_cycleGraph_finLabelledCopyRel`,
  `SimpleGraph.not_wellQuasiOrdered_finLabelledCopyRel`
-/

public section

namespace SimpleGraph

section LabelledMinorFoundations

/-- A branch-set family `B : W → Set V` is a *labelled minor model* of `(H, μ)` in `(G, ν)` over a
type `Q` equipped with `≤` if `B` is a connected branch-set minor model of `H` in `G` and every
branch set `B u` contains at least one vertex `v` satisfying `μ u ≤ ν v`. -/
@[expose] def IsLabelledMinorModel {Q : Type*} [LE Q] {W V : Type*}
    (H : SimpleGraph W) (μ : W → Q) (G : SimpleGraph V) (ν : V → Q) (B : W → Set V) : Prop :=
  IsMinorModel H G B ∧ ∀ u : W, ∃ v ∈ B u, μ u ≤ ν v

/-- Definitional expansion of `SimpleGraph.IsLabelledMinorModel`. -/
lemma isLabelledMinorModel_def {Q : Type*} [LE Q] {W V : Type*}
    (H : SimpleGraph W) (μ : W → Q) (G : SimpleGraph V) (ν : V → Q) (B : W → Set V) :
    IsLabelledMinorModel H μ G ν B =
      (IsMinorModel H G B ∧ ∀ u : W, ∃ v ∈ B u, μ u ≤ ν v) := rfl

/-- Unfolding characterization of `SimpleGraph.IsLabelledMinorModel`. -/
@[grind =] lemma isLabelledMinorModel_iff {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q} {B : W → Set V} :
    IsLabelledMinorModel H μ G ν B ↔
      IsMinorModel H G B ∧ ∀ u : W, ∃ v ∈ B u, μ u ≤ ν v := Iff.rfl

/-- Every labelled minor model is in particular an underlying minor model. -/
theorem IsLabelledMinorModel.isMinorModel {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q} {B : W → Set V}
    (h : IsLabelledMinorModel H μ G ν B) : IsMinorModel H G B := h.1

/-- Every branch set of a labelled minor model contains a vertex dominating the pattern label. -/
theorem IsLabelledMinorModel.exists_le {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q} {B : W → Set V}
    (h : IsLabelledMinorModel H μ G ν B) (u : W) : ∃ v ∈ B u, μ u ≤ ν v := h.2 u

/-- A vertex-labelled simple graph `(H, μ)` is a *labelled minor* of `(G, ν)` over `(Q, ≤)` if `G`
admits a labelled minor model of `(H, μ)`. -/
@[expose] def IsLabelledMinor {Q : Type*} [LE Q] {W V : Type*}
    (H : SimpleGraph W) (μ : W → Q) (G : SimpleGraph V) (ν : V → Q) : Prop :=
  ∃ B : W → Set V, IsLabelledMinorModel H μ G ν B

/-- Definitional expansion of `SimpleGraph.IsLabelledMinor`. -/
lemma isLabelledMinor_def {Q : Type*} [LE Q] {W V : Type*}
    (H : SimpleGraph W) (μ : W → Q) (G : SimpleGraph V) (ν : V → Q) :
    IsLabelledMinor H μ G ν = ∃ B : W → Set V, IsLabelledMinorModel H μ G ν B := rfl

/-- Unfolding characterization of `SimpleGraph.IsLabelledMinor`. -/
@[grind =] lemma isLabelledMinor_iff {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q} :
    IsLabelledMinor H μ G ν ↔ ∃ B : W → Set V, IsLabelledMinorModel H μ G ν B := Iff.rfl

/-- Forgetting vertex labels recovers `SimpleGraph.IsMinor` from `SimpleGraph.IsLabelledMinor`. -/
theorem IsLabelledMinor.isMinor {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q}
    (h : IsLabelledMinor H μ G ν) : IsMinor H G :=
  let ⟨B, hB, _⟩ := h; ⟨B, hB⟩

private lemma isMinorModel_singleton_of_injective {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (hf : Function.Injective f)
    (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsMinorModel H G (fun u ↦ {f u}) := by
  refine (isMinorModel_iff H G _).mpr ⟨fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · intro u v hne; exact Set.disjoint_singleton.mpr (hf.ne hne)
  · intro u v huv; exact ⟨f u, Set.mem_singleton (f u), f v, Set.mem_singleton (f v), hadj huv⟩

/-- An injective adjacency-preserving map that dominates vertex labels exhibits `(H, μ)` as a
labelled minor of `(G, ν)` via singleton branch sets. -/
theorem IsLabelledMinor.of_injective_of_adj_of_le {Q : Type*} [LE Q] {W V : Type*}
    {H : SimpleGraph W} {μ : W → Q} {G : SimpleGraph V} {ν : V → Q} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v))
    (hle : ∀ u : W, μ u ≤ ν (f u)) : IsLabelledMinor H μ G ν :=
  ⟨fun u ↦ {f u}, isMinorModel_singleton_of_injective hf hadj,
    fun u ↦ ⟨f u, Set.mem_singleton (f u), hle u⟩⟩

/-- Reflexivity of `SimpleGraph.IsLabelledMinor` over any preordered label set `Q`. -/
theorem IsLabelledMinor.refl {Q : Type*} [Preorder Q] {V : Type*}
    (G : SimpleGraph V) (ν : V → Q) : IsLabelledMinor G ν G ν :=
  IsLabelledMinor.of_injective_of_adj_of_le Function.injective_id (fun _ _ h ↦ h) (fun _ ↦ le_rfl)

/-- Transitivity of `SimpleGraph.IsLabelledMinor` over any preordered label set `Q`. -/
theorem IsLabelledMinor.trans {Q : Type*} [Preorder Q] {U W V : Type*}
    {K : SimpleGraph U} {ξ : U → Q} {H : SimpleGraph W} {μ : W → Q}
    {G : SimpleGraph V} {ν : V → Q}
    (hKH : IsLabelledMinor K ξ H μ) (hHG : IsLabelledMinor H μ G ν) :
    IsLabelledMinor K ξ G ν := by
  obtain ⟨A, hA, hlab₁⟩ := hKH
  obtain ⟨B, hB, hlab₂⟩ := hHG
  refine ⟨fun u ↦ ⋃ w ∈ A u, B w, hA.comp hB, fun u ↦ ?_⟩
  obtain ⟨w, hw, hξμ⟩ := hlab₁ u
  obtain ⟨v, hv, hμν⟩ := hlab₂ w
  exact ⟨v, Set.mem_iUnion₂.mpr ⟨w, hw, hv⟩, hξμ.trans hμν⟩

/-- Under a constant labelling `q₀ : Q` in a preorder `Q`, `SimpleGraph.IsLabelledMinor` coincides
with `SimpleGraph.IsMinor`. -/
theorem isLabelledMinor_const_iff {Q : Type*} [Preorder Q] {W V : Type*}
    (H : SimpleGraph W) (G : SimpleGraph V) (q₀ : Q) :
    IsLabelledMinor H (fun _ ↦ q₀) G (fun _ ↦ q₀) ↔ IsMinor H G :=
  ⟨IsLabelledMinor.isMinor, fun ⟨B, hB⟩ ↦
    ⟨B, hB, fun u ↦ let ⟨v, hv⟩ := hB.nonempty u; ⟨v, hv, le_rfl⟩⟩⟩

private lemma isMinorModel_comp_iso_left {U W V : Type*} {H₁ : SimpleGraph U} {H₂ : SimpleGraph W}
    {G : SimpleGraph V} {B : W → Set V} (e : H₁ ≃g H₂) (hB : IsMinorModel H₂ G B) :
    IsMinorModel H₁ G (B ∘ e) :=
  (isMinorModel_iff H₁ G _).mpr ⟨fun u ↦ hB.nonempty (e u), fun u ↦ hB.connected (e u),
    fun _ _ hne ↦ hB.disjoint (e.injective.ne hne),
    fun _ _ hadj ↦ hB.exists_adj (e.map_rel_iff.mpr hadj)⟩

private lemma isMinorModel_image_iso_right {U W V : Type*} {H : SimpleGraph U} {G₁ : SimpleGraph W}
    {G₂ : SimpleGraph V} {B : U → Set W} (e : G₁ ≃g G₂) (hB : IsMinorModel H G₁ B) :
    IsMinorModel H G₂ (fun u ↦ e '' B u) := by
  refine (isMinorModel_iff H G₂ _).mpr ⟨fun u ↦ (hB.nonempty u).image e, fun u ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hB.disjoint hne),
    fun _ _ hadj ↦ ?_⟩
  · rw [connected_iff]
    obtain ⟨w₀, hw₀⟩ := hB.nonempty u
    refine ⟨fun ⟨x', hx'⟩ ⟨y', hy'⟩ ↦ ?_, ⟨⟨e w₀, w₀, hw₀, rfl⟩⟩⟩
    rcases hx' with ⟨x, hx, rfl⟩; rcases hy' with ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (hB.connected u).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    let φ : G₁.induce (B u) →g G₂.induce (e '' B u) :=
      { toFun := fun z ↦ ⟨e z.1, z.1, z.2, rfl⟩, map_rel' := fun h ↦ e.map_rel_iff.mpr h }
    exact ⟨p.map φ⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hadj
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e.map_rel_iff.mpr hxy⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsLabelledMinor` in the left argument. -/
theorem Iso.isLabelledMinor_congr_left {Q : Type*} [LE Q] {U W V : Type*}
    {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) {μ : W → Q} {ν : V → Q} :
    IsLabelledMinor H₁ (μ ∘ e) G ν ↔ IsLabelledMinor H₂ μ G ν := by
  refine ⟨fun ⟨B, hB, hlab⟩ ↦ ⟨B ∘ e.symm, isMinorModel_comp_iso_left e.symm hB, fun w ↦ ?_⟩,
    fun ⟨B, hB, hlab⟩ ↦ ⟨B ∘ e, isMinorModel_comp_iso_left e hB, fun u ↦ hlab (e u)⟩⟩
  obtain ⟨v, hv, hle⟩ := hlab (e.symm w); exact ⟨v, hv, by simpa using hle⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsLabelledMinor` in the right argument. -/
theorem Iso.isLabelledMinor_congr_right {Q : Type*} [LE Q] {U W V : Type*}
    {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) {μ : U → Q} {ν : V → Q} :
    IsLabelledMinor H μ G₁ (ν ∘ e) ↔ IsLabelledMinor H μ G₂ ν := by
  refine ⟨fun ⟨B, hB, hlab⟩ ↦ ⟨fun u ↦ e '' B u, isMinorModel_image_iso_right e hB, fun u ↦ ?_⟩,
    fun ⟨B, hB, hlab⟩ ↦ ⟨fun u ↦ e.symm '' B u, isMinorModel_image_iso_right e.symm hB,
      fun u ↦ ?_⟩⟩
  · obtain ⟨w, hw, hle⟩ := hlab u; exact ⟨e w, ⟨w, hw, rfl⟩, hle⟩
  · obtain ⟨v, hv, hle⟩ := hlab u; exact ⟨e.symm v, ⟨v, hv, rfl⟩, by simpa using hle⟩

/-- Positive witness on `Fin 2`: the singleton family exhibits `(K₂, i ↦ i)` as a labelled minor
model in `(K₂, i ↦ i + 1)` over `ℕ`. -/
theorem isLabelledMinorModel_completeGraph_fin2_nat :
    IsLabelledMinorModel (completeGraph (Fin 2)) (fun i ↦ (i : ℕ))
      (completeGraph (Fin 2)) (fun i ↦ (i : ℕ) + 1) (fun v ↦ {v}) :=
  ⟨isMinorModel_singleton_of_injective Function.injective_id (fun _ _ h ↦ h),
    fun i ↦ ⟨i, Set.mem_singleton i, Nat.le_succ _⟩⟩

/-- Negative witness on `Fin 2`: `(K₂, const 2)` is not modelled by the singleton family in
`(K₂, i ↦ i)` over `ℕ`. -/
theorem not_isLabelledMinorModel_completeGraph_fin2_nat :
    ¬ IsLabelledMinorModel (completeGraph (Fin 2)) (fun _ ↦ (2 : ℕ))
      (completeGraph (Fin 2)) (fun i ↦ (i : ℕ)) (fun v ↦ {v}) := by
  rintro ⟨-, hlab⟩; obtain ⟨v, -, hle⟩ := hlab 0; exact absurd hle (not_le_of_gt v.isLt)

/-- Positive contraction witness on `Fin 2` and `Fin 3`: `(K₂, i ↦ i + 1)` is a labelled minor of
`(P₃, i ↦ i)` over `ℕ` via the branch sets `{0, 1}` and `{2}`. -/
theorem isLabelledMinor_completeGraph_fin2_pathGraph_three_nat :
    IsLabelledMinor (completeGraph (Fin 2)) (fun i ↦ (i : ℕ) + 1)
      (pathGraph 3) (fun i ↦ (i : ℕ)) := by
  let B : Fin 2 → Set (Fin 3) | 0 => {0, 1} | 1 => {2}
  refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> simp [B]
  · intro i; fin_cases i
    · rw [connected_iff]
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, ⟨⟨0, by simp [B]⟩⟩⟩
      have hadj01 : ((pathGraph 3).induce (B 0)).Adj ⟨0, by simp [B]⟩ ⟨1, by simp [B]⟩ := by
        change (pathGraph 3).Adj 0 1; simp [pathGraph_adj]
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [.refl _, hadj01.reachable, hadj01.symm.reachable, .refl _]
    · rw [connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨2, by simp [B]⟩⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [B, Set.disjoint_left]
  · intro i j hij; fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, ⟨1, by simp [B], 2, by simp [B], by simp [pathGraph_adj]⟩,
      ⟨2, by simp [B], 1, by simp [B], by simp [pathGraph_adj]⟩, absurd rfl hij]
  · intro i; fin_cases i
    exacts [⟨1, by simp [B], le_rfl⟩, ⟨2, by simp [B], le_rfl⟩]

/-- Negative witness on `Fin 2`: `(K₂, const 2)` is not a labelled minor of `(K₂, i ↦ i)` over `ℕ`,
even though the underlying unlabelled graphs are identical. -/
theorem not_isLabelledMinor_completeGraph_fin2_nat :
    ¬ IsLabelledMinor (completeGraph (Fin 2)) (fun _ ↦ (2 : ℕ))
      (completeGraph (Fin 2)) (fun i ↦ (i : ℕ)) := by
  rintro ⟨_, -, hlab⟩; obtain ⟨v, -, hle⟩ := hlab 0; exact absurd hle (not_le_of_gt v.isLt)

end LabelledMinorFoundations

section CanonicalCarrierAndWellFounded

/-- The labelled graph minor relation on finite `Q`-labelled simple graphs indexed by
`Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)`. -/
@[expose] def finLabelledMinorRel (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) : Prop :=
  IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2

/-- Definitional expansion of `SimpleGraph.finLabelledMinorRel`. -/
lemma finLabelledMinorRel_def (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) :
    finLabelledMinorRel Q G H = IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 := rfl

/-- Unfolding characterization of `SimpleGraph.finLabelledMinorRel`. -/
@[simp, grind =] lemma finLabelledMinorRel_iff {Q : Type*} [LE Q]
    {G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)} :
    finLabelledMinorRel Q G H ↔ IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 := Iff.rfl

/-- `SimpleGraph.finLabelledMinorRel Q` is a preorder on
`Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)` for every preordered label type `Q`. -/
instance instIsPreorderFinLabelledMinorRel {Q : Type*} [Preorder Q] :
    IsPreorder (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) (finLabelledMinorRel Q) where
  refl G := IsLabelledMinor.refl G.2.1 G.2.2
  trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- The strict labelled minor relation on `Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)`: `G` is a
labelled minor of `H` while `H` is not a labelled minor of `G`. -/
@[expose] def strictFinLabelledMinorRel (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) : Prop :=
  finLabelledMinorRel Q G H ∧ ¬ finLabelledMinorRel Q H G

/-- Definitional expansion of `SimpleGraph.strictFinLabelledMinorRel`. -/
lemma strictFinLabelledMinorRel_def (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) :
    strictFinLabelledMinorRel Q G H =
      (finLabelledMinorRel Q G H ∧ ¬ finLabelledMinorRel Q H G) := rfl

/-- Unfolding characterization of `SimpleGraph.strictFinLabelledMinorRel`. -/
@[simp, grind =] lemma strictFinLabelledMinorRel_iff {Q : Type*} [LE Q]
    {G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)} :
    strictFinLabelledMinorRel Q G H ↔
      IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 ∧
        ¬ IsLabelledMinor H.2.1 H.2.2 G.2.1 G.2.2 := Iff.rfl

/-- A class `ℱ` of finite `Q`-labelled simple graphs on
`Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)` is *labelled-minor-closed* if every labelled minor of
a graph in `ℱ` also belongs to `ℱ`. -/
@[expose] def IsLabelledMinorClosed (Q : Type*) [LE Q]
    (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))) : Prop :=
  ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)⦄,
    H ∈ ℱ → IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 → G ∈ ℱ

/-- Definitional expansion of `SimpleGraph.IsLabelledMinorClosed`. -/
lemma isLabelledMinorClosed_def (Q : Type*) [LE Q]
    (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))) :
    IsLabelledMinorClosed Q ℱ =
      ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)⦄,
        H ∈ ℱ → IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 → G ∈ ℱ := rfl

/-- Unfolding characterization of `SimpleGraph.IsLabelledMinorClosed`. -/
@[grind =] lemma isLabelledMinorClosed_iff {Q : Type*} [LE Q]
    {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))} :
    IsLabelledMinorClosed Q ℱ ↔
      ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)⦄,
        H ∈ ℱ → IsLabelledMinor G.2.1 G.2.2 H.2.1 H.2.2 → G ∈ ℱ := Iff.rfl

/-- The empty class of finite `Q`-labelled simple graphs is labelled-minor-closed. -/
@[simp] theorem isLabelledMinorClosed_empty (Q : Type*) [LE Q] : IsLabelledMinorClosed Q ∅ :=
  fun _ _ hH _ ↦ hH.elim

/-- The universal class of all finite `Q`-labelled simple graphs is labelled-minor-closed. -/
@[simp] theorem isLabelledMinorClosed_univ (Q : Type*) [LE Q] : IsLabelledMinorClosed Q Set.univ :=
  fun _ _ _ _ ↦ Set.mem_univ _

/-- The intersection of two labelled-minor-closed classes is labelled-minor-closed. -/
theorem IsLabelledMinorClosed.inter {Q : Type*} [LE Q]
    {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))}
    (h₁ : IsLabelledMinorClosed Q ℱ₁) (h₂ : IsLabelledMinorClosed Q ℱ₂) :
    IsLabelledMinorClosed Q (ℱ₁ ∩ ℱ₂) :=
  fun _ _ hH hGH ↦ ⟨h₁ hH.1 hGH, h₂ hH.2 hGH⟩

/-- The union of two labelled-minor-closed classes is labelled-minor-closed. -/
theorem IsLabelledMinorClosed.union {Q : Type*} [LE Q]
    {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))}
    (h₁ : IsLabelledMinorClosed Q ℱ₁) (h₂ : IsLabelledMinorClosed Q ℱ₂) :
    IsLabelledMinorClosed Q (ℱ₁ ∪ ℱ₂) :=
  fun _ _ hH hGH ↦ hH.imp (fun h ↦ h₁ h hGH) (fun h ↦ h₂ h hGH)

/-- An arbitrary intersection of labelled-minor-closed classes is labelled-minor-closed. -/
theorem isLabelledMinorClosed_iInter {Q : Type*} [LE Q] {ι : Type*}
    {ℱ : ι → Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))}
    (h : ∀ i, IsLabelledMinorClosed Q (ℱ i)) : IsLabelledMinorClosed Q (⋂ i, ℱ i) :=
  fun _ _ hH hGH ↦ Set.mem_iInter.mpr fun i ↦ h i (Set.mem_iInter.mp hH i) hGH

/-- An arbitrary union of labelled-minor-closed classes is labelled-minor-closed. -/
theorem isLabelledMinorClosed_iUnion {Q : Type*} [LE Q] {ι : Type*}
    {ℱ : ι → Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))}
    (h : ∀ i, IsLabelledMinorClosed Q (ℱ i)) : IsLabelledMinorClosed Q (⋃ i, ℱ i) :=
  fun _ _ hH hGH ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hH; Set.mem_iUnion.mpr ⟨i, h i hi hGH⟩

/-- The class of finite `Q`-labelled simple graphs excluding a fixed labelled graph `(H, μ)` as a
labelled minor is labelled-minor-closed. -/
theorem isLabelledMinorClosed_not_isLabelledMinor {Q : Type*} [Preorder Q] {W : Type*}
    (H : SimpleGraph W) (μ : W → Q) :
    IsLabelledMinorClosed Q
      {G : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q) | ¬ IsLabelledMinor H μ G.2.1 G.2.2} :=
  fun _ _ hH hGH hmin ↦ hH (hmin.trans hGH)

/-- The class of finite `Q`-labelled simple graphs excluding every labelled graph in a family as a
labelled minor is labelled-minor-closed. -/
theorem isLabelledMinorClosed_forall_not_isLabelledMinor {Q : Type*} [Preorder Q] {ι : Type*}
    {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) (μ : ∀ i, W i → Q) :
    IsLabelledMinorClosed Q
      {G : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q) |
        ∀ i, ¬ IsLabelledMinor (H i) (μ i) G.2.1 G.2.2} :=
  fun _ _ hH hGH i hmin ↦ hH i (hmin.trans hGH)

/-- Non-vacuity witness on `Fin 2`: the singleton `{⟨2, K₂, i ↦ i⟩}` is not labelled-minor-closed
because its edgeless spanning subgraph `⟨2, ⊥, i ↦ i⟩` is a proper labelled minor outside it. -/
theorem not_isLabelledMinorClosed_singleton_completeGraph_fin2 :
    ¬ IsLabelledMinorClosed ℕ
      ({⟨2, (completeGraph (Fin 2), fun i ↦ (i : ℕ))⟩} :
        Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → ℕ))) := by
  intro hclosed
  have hmin : IsLabelledMinor (⊥ : SimpleGraph (Fin 2)) (fun i ↦ (i : ℕ))
      (completeGraph (Fin 2)) (fun i ↦ (i : ℕ)) :=
    IsLabelledMinor.of_injective_of_adj_of_le Function.injective_id
      (fun _ _ h ↦ h.elim) (fun _ ↦ le_rfl)
  have hmem : (⟨2, ((⊥ : SimpleGraph (Fin 2)), fun i ↦ (i : ℕ))⟩ :
        Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → ℕ)) ∈
      ({⟨2, (completeGraph (Fin 2), fun i ↦ (i : ℕ))⟩} :
        Set (Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → ℕ))) :=
    hclosed (Set.mem_singleton _) hmin
  rw [Set.mem_singleton_iff, Sigma.mk.inj_iff] at hmem
  have heq : (⊥ : SimpleGraph (Fin 2)) = completeGraph (Fin 2) :=
    congrArg Prod.fst (eq_of_heq hmem.2)
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  rw [← heq] at hadj; exact hadj

/-- The labelled subgraph-copy relation on `Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)`: there
exists a subgraph copy `f : Copy G.2.1 H.2.1` satisfying `G.2.2 u ≤ H.2.2 (f u)` for all `u`. -/
@[expose] def finLabelledCopyRel (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) : Prop :=
  ∃ f : Copy G.2.1 H.2.1, ∀ u : Fin G.1, G.2.2 u ≤ H.2.2 (f u)

/-- Definitional expansion of `SimpleGraph.finLabelledCopyRel`. -/
lemma finLabelledCopyRel_def (Q : Type*) [LE Q]
    (G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)) :
    finLabelledCopyRel Q G H =
      ∃ f : Copy G.2.1 H.2.1, ∀ u : Fin G.1, G.2.2 u ≤ H.2.2 (f u) := rfl

/-- Unfolding characterization of `SimpleGraph.finLabelledCopyRel`. -/
@[grind =] lemma finLabelledCopyRel_iff {Q : Type*} [LE Q]
    {G H : Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q)} :
    finLabelledCopyRel Q G H ↔
      ∃ f : Copy G.2.1 H.2.1, ∀ u : Fin G.1, G.2.2 u ≤ H.2.2 (f u) := Iff.rfl

private lemma exists_forall_eq_of_antitone_succ {a : ℕ → ℕ} (ha : ∀ k, a (k + 1) ≤ a k) :
    ∃ k₀ : ℕ, ∀ k, a (k₀ + k) = a k₀ := by
  have hanti : ∀ i d : ℕ, a (i + d) ≤ a i := fun i d ↦ by
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (ha (i + d)) ih
  obtain ⟨m, ⟨k₀, rfl⟩, hmin⟩ := wellFounded_lt.has_min (Set.range a) ⟨a 0, 0, rfl⟩
  refine ⟨k₀, fun k ↦ Nat.le_antisymm (hanti k₀ k) ?_⟩
  by_contra hlt
  exact hmin (a (k₀ + k)) ⟨k₀ + k, rfl⟩ (Nat.lt_of_not_ge hlt)

/-- Well-foundedness of the strict labelled minor relation
`SimpleGraph.strictFinLabelledMinorRel Q` for every well-quasi-ordered preorder `Q`: any strictly
descending sequence has non-increasing vertex and edge counts, hence is eventually isomorphic to a
fixed finite graph with vertex labels in `Fin n₀ → Q`, contradicting Dickson's lemma
(`Pi.wellQuasiOrderedLE`). -/
theorem wellFounded_strictFinLabelledMinorRel (Q : Type*) [Preorder Q] [WellQuasiOrderedLE Q] :
    WellFounded (strictFinLabelledMinorRel Q) := by
  refine WellFounded.intro fun x ↦ ?_
  by_contra hnot
  obtain ⟨f, -, hdesc⟩ := not_acc_iff_exists_descending_chain.mp hnot
  have hv_anti : ∀ k, (f (k + 1)).1 ≤ (f k).1 := fun k ↦ by
    simpa using (hdesc k).1.isMinor.card_le
  obtain ⟨k₀, hk₀⟩ := exists_forall_eq_of_antitone_succ (a := fun k ↦ (f k).1) hv_anti
  have he_anti : ∀ k, (f (k₀ + (k + 1))).2.1.edgeSet.ncard ≤ (f (k₀ + k)).2.1.edgeSet.ncard :=
    fun k ↦ (hdesc (k₀ + k)).1.isMinor.ncard_edgeSet_le
  obtain ⟨k₁, hk₁⟩ :=
    exists_forall_eq_of_antitone_succ (a := fun k ↦ (f (k₀ + k)).2.1.edgeSet.ncard) he_anti
  let g : ℕ → Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q) := fun k ↦ f (k₀ + k₁ + k)
  have hg_desc : ∀ k, strictFinLabelledMinorRel Q (g (k + 1)) (g k) := fun k ↦ by
    simpa [g, Nat.add_assoc] using hdesc (k₀ + k₁ + k)
  have hg_card : ∀ k, (g k).1 = (g 0).1 := fun k ↦ by
    have h1 : (f (k₀ + (k₁ + k))).1 = (f k₀).1 := hk₀ (k₁ + k)
    have h2 : (f (k₀ + k₁)).1 = (f k₀).1 := hk₀ k₁
    simpa [g, Nat.add_assoc] using h1.trans h2.symm
  have hg_edge : ∀ k, (g k).2.1.edgeSet.ncard = (g 0).2.1.edgeSet.ncard := fun k ↦ by
    dsimp [g]; rw [Nat.add_assoc]; exact hk₁ k
  have hstep_iso : ∀ k, Nonempty ((g (k + 1)).2.1 ≃g (g k).2.1) := fun k ↦
    nonempty_iso_of_isMinor_of_card_eq_of_ncard_edgeSet_eq (hg_desc k).1.isMinor
      (by simp [hg_card (k + 1), hg_card k]) ((hg_edge (k + 1)).trans (hg_edge k).symm)
  let φ : ∀ k, (g (k + 1)).2.1 ≃g (g k).2.1 := fun k ↦ Classical.choice (hstep_iso k)
  let ψ : ∀ k, (g k).2.1 ≃g (g 0).2.1 := Nat.rec Iso.refl (fun k ih ↦ (φ k).trans ih)
  let lab : ℕ → (Fin (g 0).1 → Q) := fun k u ↦ (g k).2.2 ((ψ k).symm u)
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := Fin (g 0).1 → Q) lab
  have hgi_gj : finLabelledMinorRel Q (g i) (g j) := by
    let e : (g i).2.1 ≃g (g j).2.1 := (ψ i).trans (ψ j).symm
    refine IsLabelledMinor.of_injective_of_adj_of_le e.injective
      (fun _ _ hadj ↦ e.map_rel_iff.mpr hadj) fun u ↦ ?_
    have h := hle (ψ i u)
    simpa [lab, e] using h
  have hle_trans : ∀ a d : ℕ, finLabelledMinorRel Q (g (a + d)) (g a) := fun a d ↦ by
    induction d with
    | zero => exact IsLabelledMinor.refl _ _
    | succ d ih => exact (hg_desc (a + d)).1.trans ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  rw [hd] at hgi_gj
  exact (hg_desc i).2 (hgi_gj.trans (hle_trans (i + 1) d))

end CanonicalCarrierAndWellFounded

section BaseCasesAndSharpness

universe u v

private lemma exists_lt_injective_le_seq {Q : Type v} [Preorder Q] [WellQuasiOrderedLE Q]
    {V : ℕ → Type u} [∀ n, Finite (V n)] (lab : ∀ n, V n → Q) :
    ∃ i j : ℕ, i < j ∧ ∃ f : V i → V j, Function.Injective f ∧ ∀ x : V i, lab i x ≤ lab j (f x) :=
  by
  let e : ∀ n, V n ≃ Fin (Nat.card (V n)) := fun n ↦ Finite.equivFin (V n)
  let w : ℕ → List Q := fun n ↦ List.ofFn (lab n ∘ (e n).symm)
  obtain ⟨i, j, hij, hdom⟩ := Order.wellQuasiOrdered_injectiveWordDom_le (α := Q) w
  obtain ⟨emb, hemb⟩ := Order.injectiveWordDom_ofFn_iff.mp hdom
  let f : V i → V j := (e j).symm ∘ emb ∘ e i
  have hf_inj : Function.Injective f :=
    (e j).symm.injective.comp (emb.injective.comp (e i).injective)
  refine ⟨i, j, hij, f, hf_inj, fun x ↦ ?_⟩
  simpa [f] using hemb (e i x)

/-- Over any well-quasi-ordered preorder `Q`, every infinite sequence of `Q`-labelled edgeless
finite simple graphs admits indices `i < j` with
`IsLabelledMinor (G i) (lab i) (G j) (lab j)`. -/
theorem exists_lt_isLabelledMinor_of_forall_eq_bot {Q : Type v} [Preorder Q] [WellQuasiOrderedLE Q]
    {V : ℕ → Type u} [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)) (lab : ∀ n, V n → Q)
    (hbot : ∀ n, G n = ⊥) :
    ∃ i j : ℕ, i < j ∧ IsLabelledMinor (G i) (lab i) (G j) (lab j) := by
  obtain ⟨i, j, hij, f, hf, hle⟩ := exists_lt_injective_le_seq lab
  exact ⟨i, j, hij, hbot i ▸ IsLabelledMinor.of_injective_of_adj_of_le hf
    (fun _ _ hadj ↦ hadj.elim) hle⟩

/-- Over any well-quasi-ordered preorder `Q`, every infinite sequence of `Q`-labelled complete
finite simple graphs admits indices `i < j` with
`IsLabelledMinor (G i) (lab i) (G j) (lab j)`. -/
theorem exists_lt_isLabelledMinor_of_forall_eq_top {Q : Type v} [Preorder Q] [WellQuasiOrderedLE Q]
    {V : ℕ → Type u} [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)) (lab : ∀ n, V n → Q)
    (htop : ∀ n, G n = ⊤) :
    ∃ i j : ℕ, i < j ∧ IsLabelledMinor (G i) (lab i) (G j) (lab j) := by
  obtain ⟨i, j, hij, f, hf, hle⟩ := exists_lt_injective_le_seq lab
  exact ⟨i, j, hij, htop j ▸ IsLabelledMinor.of_injective_of_adj_of_le hf
    (fun _ _ hadj ↦ hf.ne hadj.ne) hle⟩

/-- Over any well-quasi-ordered preorder `Q`, every infinite sequence of `Q`-labelled finite simple
graphs of uniformly bounded vertex order `Nat.card (V n) ≤ B` admits indices `i < j` with
`IsLabelledMinor (G i) (lab i) (G j) (lab j)`. -/
theorem exists_lt_isLabelledMinor_of_natCard_le {Q : Type v} [Preorder Q] [WellQuasiOrderedLE Q]
    {V : ℕ → Type u} [∀ n, Finite (V n)] (G : ∀ n, SimpleGraph (V n)) (lab : ∀ n, V n → Q)
    {B : ℕ} (hB : ∀ n, Nat.card (V n) ≤ B) :
    ∃ i j : ℕ, i < j ∧ IsLabelledMinor (G i) (lab i) (G j) (lab j) := by
  let Carrier := Σ m : Fin (B + 1), SimpleGraph (Fin m.1)
  have hfin_carrier : Finite Carrier := inferInstance
  let e : ∀ n, V n ≃ Fin (Nat.card (V n)) := fun n ↦ Finite.equivFin (V n)
  let enc : ℕ → Carrier := fun n ↦
    ⟨⟨Nat.card (V n), Nat.lt_succ_of_le (hB n)⟩, (G n).comap (e n).symm⟩
  obtain ⟨g, hg⟩ :=
    (Finite.wellQuasiOrdered (· = · : Carrier → Carrier → Prop)).exists_monotone_subseq enc
  let H₀ : SimpleGraph (Fin (enc (g 0)).1.1) := (enc (g 0)).2
  have heq : ∀ k, enc (g k) = enc (g 0) := fun k ↦ (hg 0 k (Nat.zero_le k)).symm
  have hiso_enc : ∀ k, Nonempty (G (g k) ≃g H₀) := fun k ↦ by
    have hmid : Nonempty ((enc (g k)).2 ≃g H₀) := by rw [heq k]; exact ⟨Iso.refl⟩
    obtain ⟨eMid⟩ := hmid
    let eL : G (g k) ≃g (enc (g k)).2 :=
      { toEquiv := e (g k)
        map_rel_iff' := fun {x y} ↦ by
          change (G (g k)).Adj ((e (g k)).symm (e (g k) x)) ((e (g k)).symm (e (g k) y)) ↔
            (G (g k)).Adj x y
          simp }
    exact ⟨eL.trans eMid⟩
  let iso : ∀ k, G (g k) ≃g H₀ := fun k ↦ Classical.choice (hiso_enc k)
  let μ : ℕ → (Fin (enc (g 0)).1.1 → Q) := fun k x ↦ lab (g k) ((iso k).symm x)
  obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le (α := Fin (enc (g 0)).1.1 → Q) μ
  let eTot : G (g a) ≃g G (g b) := (iso a).trans (iso b).symm
  refine ⟨g a, g b, g.strictMono hab, IsLabelledMinor.of_injective_of_adj_of_le eTot.injective
    (fun _ _ hadj ↦ eTot.map_rel_iff.mpr hadj) fun x ↦ ?_⟩
  have h := hle (iso a x)
  simpa [μ, eTot] using h

/-- Sharpness counterexample: dropping `[WellQuasiOrderedLE Q]` breaks well-quasi-ordering of
`SimpleGraph.finLabelledMinorRel Q` even on single-vertex edgeless graphs over `ℕᵒᵈ`. -/
theorem not_wellQuasiOrdered_finLabelledMinorRel_orderDual_nat :
    ¬ WellQuasiOrdered (finLabelledMinorRel ℕᵒᵈ) := by
  intro hwqo
  obtain ⟨i, j, hij, hmin⟩ :=
    hwqo fun n : ℕ ↦ ⟨1, ((⊥ : SimpleGraph (Fin 1)), fun _ ↦ OrderDual.toDual n)⟩
  obtain ⟨B, -, hlab⟩ := hmin
  obtain ⟨_, _, hle⟩ := hlab 0
  exact hij.not_ge hle

/-- The family of constant-labelled cycle graphs `{⟨k + 3, C_{k + 3}, const q₀⟩ | k : ℕ}` forms an
infinite antichain under the labelled subgraph-copy relation `SimpleGraph.finLabelledCopyRel Q`. -/
theorem isAntichain_cycleGraph_finLabelledCopyRel {Q : Type*} [LE Q] (q₀ : Q) :
    IsAntichain (finLabelledCopyRel Q)
      (Set.range fun k : ℕ ↦
        (⟨k + 3, (cycleGraph (k + 3), fun _ ↦ q₀)⟩ :
          Σ n : ℕ, SimpleGraph (Fin n) × (Fin n → Q))) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij ⟨f, -⟩
  have hne : i + 3 ≠ j + 3 := fun h ↦ by
    have : i = j := by omega
    subst this; exact hij rfl
  exact (isEmpty_copy_cycleGraph_of_ne (by omega) hne).false f

/-- Sharpness counterexample: replacing labelled minors by labelled subgraph copies breaks
well-quasi-ordering for every nonempty label type `Q` (in particular for the trivial
well-quasi-order `PUnit`), as witnessed by the infinite cycle antichain. -/
theorem not_wellQuasiOrdered_finLabelledCopyRel (Q : Type*) [LE Q] [Nonempty Q] :
    ¬ WellQuasiOrdered (finLabelledCopyRel Q) := by
  intro hwqo
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨i, j, hij, f, -⟩ :=
    hwqo fun k : ℕ ↦ ⟨k + 3, (cycleGraph (k + 3), fun _ ↦ q₀)⟩
  exact (isEmpty_copy_cycleGraph_of_ne (by omega) (by omega)).false f

end BaseCasesAndSharpness

end SimpleGraph
