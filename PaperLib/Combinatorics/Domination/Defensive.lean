module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeCliqueCover
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.Hall.Finite

/-!
# $k$-Defensive Domination, Hall Characterization, and Clique-Cover Constructions

Reusable Layer-3 foundations for the $k$-defensive domination problem on canonical `Mathlib`
`SimpleGraph` carriers:

1. **Attack defense, $k$-defensive dominating sets, and $k$-defensive domination number**:
   `SimpleGraph.Defends`, `SimpleGraph.IsKDefensiveDominatingSet`, and `SimpleGraph.kDefDomNumber`,
   with basic set/graph monotonicity, isomorphism covariance, exact equivalence with ordinary
   domination at `k = 1`, explicit boundary guards when `|V| < k` (where `k`-defensiveness holds
   vacuously), and exact evaluations on `⊥` and `⊤`.
2. **Hall's marriage theorem for defensive domination**:
   `SimpleGraph.defends_coe_iff_hall_encard` on arbitrary (possibly infinite) graphs, finite
   characterization `SimpleGraph.defends_coe_iff_hall`, and global $k$-defensive Hall
   characterization `SimpleGraph.isKDefensiveDominatingSet_coe_iff_hall` for `k ≤ Fintype.card V`.
3. **Graph-square ($G^2$) decomposition and connected-attack preprocessing**:
   pairwise neighborhood disjointness `SimpleGraph.disjoint_closedNeighborSet_of_not_square_adj`,
   reachability equivalence `SimpleGraph.square_reachable_iff`, component splitting of `Defends`,
   unconditional `|A| ≤ k` $G^2$-connected reduction
   `SimpleGraph.isKDefensiveDominatingSet_iff_forall_square_connected_hall`, and repaired
   exact-`k` $G^2$-connected reduction
   `SimpleGraph.isKDefensiveDominatingSet_iff_forall_square_connected_exact` when every component
   has cardinality at least `k`.
4. **Clique-cover constructions and pool-invariant matching fold**:
   unconditional clique-cover sufficiency `SimpleGraph.isKDefensiveDominatingSet_of_cliqueCover`
   and the pool-invariant sequential matching invariant `SimpleGraph.IsPoolValid` with step and
   fold theorems guaranteeing `IsKDefensiveDominatingSet`.
5. **Concrete witnesses**: evaluations and separations on `cycleGraph 4` and $K_1 \oplus K_3$.

## Main declarations

- `SimpleGraph.Defends`, `SimpleGraph.IsKDefensiveDominatingSet`, `SimpleGraph.kDefDomNumber`
- `SimpleGraph.defends_coe_iff_hall_encard`, `SimpleGraph.defends_coe_iff_hall`,
  `SimpleGraph.isKDefensiveDominatingSet_coe_iff_hall`
- `SimpleGraph.disjoint_closedNeighborSet_of_not_square_adj`,
  `SimpleGraph.square_reachable_iff`,
  `SimpleGraph.isKDefensiveDominatingSet_iff_forall_square_connected_hall`,
  `SimpleGraph.isKDefensiveDominatingSet_iff_forall_square_connected_exact`
- `SimpleGraph.isKDefensiveDominatingSet_of_cliqueCover`, `SimpleGraph.IsPoolValid`,
  `SimpleGraph.IsPoolValid.step`, `SimpleGraph.IsPoolValid.isKDefensiveDominatingSet`
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Attack Defense, $k$-Defensive Dominating Sets, and $k$-Defensive Domination Number -/

section DefendsDefs

variable {V W : Type*}

/-- A vertex set `D` **defends** (or counters) an attack set `A` in `G` if there is a map `f`
injective on `A` assigning each `a ∈ A` to a defender `f a ∈ D ∩ G.closedNeighborSet a`. -/
def Defends (G : SimpleGraph V) (D A : Set V) : Prop :=
  ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ D ∧ f a ∈ G.closedNeighborSet a

lemma defends_def (G : SimpleGraph V) (D A : Set V) :
    G.Defends D A =
      (∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ D ∧ f a ∈ G.closedNeighborSet a) := rfl

lemma defends_iff (G : SimpleGraph V) (D A : Set V) :
    G.Defends D A ↔
      ∃ f : V → V, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ D ∧ f a ∈ G.closedNeighborSet a := Iff.rfl

/-- Subtype-function characterization of `SimpleGraph.Defends`. -/
theorem defends_iff_exists_inj_subtype (G : SimpleGraph V) (D A : Set V) :
    G.Defends D A ↔
      ∃ f : A → D, Function.Injective f ∧ ∀ a : A, (f a : V) ∈ G.closedNeighborSet a.1 := by
  classical
  constructor
  · rintro ⟨f, hinj, hmap⟩
    refine ⟨fun a ↦ ⟨f a.1, (hmap a.1 a.2).1⟩, fun a₁ a₂ heq ↦ ?_, fun a ↦ (hmap a.1 a.2).2⟩
    exact Subtype.ext (hinj a₁.2 a₂.2 (congrArg Subtype.val heq))
  · rintro ⟨f, hinj, hmap⟩
    let g : V → V := fun v ↦ if hv : v ∈ A then (f ⟨v, hv⟩ : V) else v
    refine ⟨g, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun a ha ↦ ?_⟩
    · simp only [g, ha₁, ha₂, ↓reduceDIte] at heq
      have hf : f ⟨a₁, ha₁⟩ = f ⟨a₂, ha₂⟩ := Subtype.ext heq
      exact congrArg Subtype.val (hinj hf)
    · simp only [g, ha, ↓reduceDIte]
      exact ⟨(f ⟨a, ha⟩).2, hmap ⟨a, ha⟩⟩

@[simp]
lemma defends_empty (G : SimpleGraph V) (D : Set V) : G.Defends D ∅ :=
  ⟨id, Set.injOn_empty id, fun _ h ↦ False.elim h⟩

lemma Defends.mono_left {G : SimpleGraph V} {D D' A : Set V} (hDD' : D ⊆ D')
    (h : G.Defends D A) : G.Defends D' A :=
  let ⟨f, hinj, hmap⟩ := h
  ⟨f, hinj, fun a ha ↦ ⟨hDD' (hmap a ha).1, (hmap a ha).2⟩⟩

lemma Defends.anti_right {G : SimpleGraph V} {D A' A : Set V} (hAA' : A' ⊆ A)
    (h : G.Defends D A) : G.Defends D A' :=
  let ⟨f, hinj, hmap⟩ := h
  ⟨f, hinj.mono hAA', fun a ha ↦ hmap a (hAA' ha)⟩

lemma Defends.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {D A : Set V}
    (h : G.Defends D A) : H.Defends D A :=
  let ⟨f, hinj, hmap⟩ := h
  ⟨f, hinj, fun a ha ↦ ⟨(hmap a ha).1, G.closedNeighborSet_mono hGH a (hmap a ha).2⟩⟩

lemma Defends.subset_self {G : SimpleGraph V} {D A : Set V} (hAD : A ⊆ D) :
    G.Defends D A :=
  ⟨id, Set.injOn_id A, fun a ha ↦ ⟨hAD ha, G.self_mem_closedNeighborSet a⟩⟩

/-- If `D` defends `A`, then `A.encard ≤ (G.setClosedNeighborSet A ∩ D).encard`. -/
theorem Defends.encard_le {G : SimpleGraph V} {D A : Set V} (h : G.Defends D A) :
    A.encard ≤ (G.setClosedNeighborSet A ∩ D).encard := by
  rcases h with ⟨f, hinj, hmap⟩
  calc
    A.encard = (f '' A).encard := (hinj.encard_image).symm
    _ ≤ (G.setClosedNeighborSet A ∩ D).encard := Set.encard_le_encard fun _ ⟨a, ha, hfa⟩ ↦
        hfa ▸ ⟨(G.setClosedNeighborSet_eq_biUnion_closedNeighborSet A).symm ▸
          Set.mem_biUnion ha (hmap a ha).2, (hmap a ha).1⟩

/-- If `D` defends `A`, then `A.encard ≤ D.encard`. -/
theorem Defends.encard_le_defenders {G : SimpleGraph V} {D A : Set V} (h : G.Defends D A) :
    A.encard ≤ D.encard :=
  h.encard_le.trans (Set.encard_le_encard Set.inter_subset_right)

@[simp]
lemma defends_singleton_iff (G : SimpleGraph V) (D : Set V) (a : V) :
    G.Defends D {a} ↔ (G.closedNeighborSet a ∩ D).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, _, hmap⟩
    have ha := hmap a rfl
    exact ⟨f a, ha.2, ha.1⟩
  · rintro ⟨d, hdN, hdD⟩
    exact ⟨fun _ ↦ d, Set.injOn_singleton _ a, fun _ hx ↦ by rw [hx]; exact ⟨hdD, hdN⟩⟩

/-- If the closed neighborhoods of `A₁` and `A₂` meet `D` disjointly, then `D` defends `A₁ ∪ A₂`
if and only if `D` defends both `A₁` and `A₂`. -/
theorem defends_union_of_disjoint {G : SimpleGraph V} {D A₁ A₂ : Set V}
    (hdisj : Disjoint (G.setClosedNeighborSet A₁ ∩ D) (G.setClosedNeighborSet A₂ ∩ D)) :
    G.Defends D (A₁ ∪ A₂) ↔ G.Defends D A₁ ∧ G.Defends D A₂ := by
  classical
  refine ⟨fun h ↦ ⟨h.anti_right Set.subset_union_left, h.anti_right Set.subset_union_right⟩, ?_⟩
  rintro ⟨⟨f₁, hinj₁, hmap₁⟩, ⟨f₂, hinj₂, hmap₂⟩⟩
  let g : V → V := fun v ↦ if v ∈ A₁ then f₁ v else f₂ v
  refine ⟨g, fun a ha b hb heq ↦ ?_, fun a ha ↦ ?_⟩
  · have hmem₁ : ∀ x ∈ A₁, f₁ x ∈ G.setClosedNeighborSet A₁ ∩ D := fun x hx ↦
      ⟨(G.setClosedNeighborSet_eq_biUnion_closedNeighborSet A₁).symm ▸
        Set.mem_biUnion hx (hmap₁ x hx).2, (hmap₁ x hx).1⟩
    have hmem₂ : ∀ x ∈ A₂, f₂ x ∈ G.setClosedNeighborSet A₂ ∩ D := fun x hx ↦
      ⟨(G.setClosedNeighborSet_eq_biUnion_closedNeighborSet A₂).symm ▸
        Set.mem_biUnion hx (hmap₂ x hx).2, (hmap₂ x hx).1⟩
    by_cases ha₁ : a ∈ A₁ <;> by_cases hb₁ : b ∈ A₁
    · exact hinj₁ ha₁ hb₁ (by simpa [g, ha₁, hb₁] using heq)
    · have hb₂ : b ∈ A₂ := hb.resolve_left hb₁
      have heq' : f₁ a = f₂ b := by simpa [g, ha₁, hb₁] using heq
      exact False.elim (Set.disjoint_left.mp hdisj (hmem₁ a ha₁) (heq' ▸ hmem₂ b hb₂))
    · have ha₂ : a ∈ A₂ := ha.resolve_left ha₁
      have heq' : f₂ a = f₁ b := by simpa [g, ha₁, hb₁] using heq
      exact False.elim (Set.disjoint_left.mp hdisj (hmem₁ b hb₁) (heq'.symm ▸ hmem₂ a ha₂))
    · exact hinj₂ (ha.resolve_left ha₁) (hb.resolve_left hb₁) (by simpa [g, ha₁, hb₁] using heq)
  · by_cases ha₁ : a ∈ A₁
    · simpa [g, ha₁] using hmap₁ a ha₁
    · simpa [g, ha₁] using hmap₂ a (ha.resolve_left ha₁)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.Defends`. -/
theorem Iso.defends_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D A : Set V) : H.Defends (e '' D) (e '' A) ↔ G.Defends D A := by
  constructor
  · rintro ⟨f, hinj, hmap⟩
    refine ⟨fun v ↦ e.symm (f (e v)), fun a ha b hb heq ↦ e.injective ?_, fun a ha ↦ ?_⟩
    · exact hinj (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) (e.symm.injective heq)
    · obtain ⟨⟨d, hdD, hdEq⟩, hN⟩ := hmap (e a) (Set.mem_image_of_mem e ha)
      refine ⟨by simpa [← hdEq] using hdD, ?_⟩
      rw [← e.image_closedNeighborSet a] at hN
      obtain ⟨w, hwN, hwEq⟩ := hN
      simpa [← hwEq] using hwN
  · rintro ⟨f, hinj, hmap⟩
    refine ⟨fun w ↦ e (f (e.symm w)), ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
      simp only [e.symm_apply_apply] at heq
      exact congrArg e (hinj ha hb (e.injective heq))
    · rintro _ ⟨a, ha, rfl⟩
      simp only [e.symm_apply_apply]
      refine ⟨Set.mem_image_of_mem e (hmap a ha).1, ?_⟩
      rw [← e.image_closedNeighborSet a]
      exact Set.mem_image_of_mem e (hmap a ha).2

end DefendsDefs

section KDefensiveDominatingSet

variable {V W : Type*}

/-- A vertex set `D` is a **`k`-defensive dominating set** of `G` if `D` defends every `k`-element
finite vertex subset `A`. When `|V| < k`, there are no `k`-element subsets `A`, so the condition
holds vacuously for every `D`. -/
def IsKDefensiveDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  ∀ A : Finset V, A.card = k → G.Defends D (A : Set V)

lemma isKDefensiveDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsKDefensiveDominatingSet k D =
      (∀ A : Finset V, A.card = k → G.Defends D (A : Set V)) := rfl

lemma isKDefensiveDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A : Finset V, A.card = k → G.Defends D (A : Set V) := Iff.rfl

@[simp]
theorem isKDefensiveDominatingSet_zero (G : SimpleGraph V) (D : Set V) :
    G.IsKDefensiveDominatingSet 0 D := by
  intro A hA
  rw [Finset.card_eq_zero.mp hA, Finset.coe_empty]
  exact G.defends_empty D

@[simp]
theorem isKDefensiveDominatingSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsKDefensiveDominatingSet k Set.univ := fun _ _ ↦
  Defends.subset_self (Set.subset_univ _)

/-- When `|V| < k` (in `ℕ∞`), every vertex subset is vacuously `k`-defensive dominating. -/
theorem isKDefensiveDominatingSet_of_encard_lt {G : SimpleGraph V} {k : ℕ} (D : Set V)
    (hlt : (Set.univ : Set V).encard < k) : G.IsKDefensiveDominatingSet k D := by
  intro A hA
  have hle : (A.card : ℕ∞) ≤ (Set.univ : Set V).encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard (Set.subset_univ _)
  exact absurd (hA ▸ hle) (not_le_of_gt hlt)

/-- On a finite graph with `Fintype.card V < k`, every subset `D` is `k`-defensive dominating. -/
theorem isKDefensiveDominatingSet_of_card_lt [Fintype V] {G : SimpleGraph V} {k : ℕ} (D : Set V)
    (hlt : Fintype.card V < k) : G.IsKDefensiveDominatingSet k D :=
  fun A hA ↦ absurd (hA ▸ A.card_le_univ) (not_le_of_gt hlt)

/-- `1`-defensive domination coincides unconditionally with ordinary domination. -/
theorem isKDefensiveDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    G.IsKDefensiveDominatingSet 1 D ↔ G.IsDominatingSet D := by
  rw [isKDefensiveDominatingSet_iff, isDominatingSet_iff]
  refine ⟨fun h v hv ↦ ?_, fun h A hA ↦ ?_⟩
  · have hsing : G.Defends D {v} := by
      simpa using h {v} (Finset.card_singleton v)
    obtain ⟨d, hdN, hdD⟩ := (G.defends_singleton_iff D v).mp hsing
    rcases (G.mem_closedNeighborSet v d).mp hdN with rfl | hadj
    · exact False.elim (hv hdD)
    · exact ⟨d, hdD, hadj⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hA
    rw [Finset.coe_singleton, defends_singleton_iff]
    by_cases hv : v ∈ D
    · exact ⟨v, G.self_mem_closedNeighborSet v, hv⟩
    · obtain ⟨d, hdD, hadj⟩ := h v hv
      exact ⟨d, (G.mem_closedNeighborSet v d).mpr (Or.inr hadj), hdD⟩

/-- On arbitrary graphs, `∅` is `k`-defensive dominating iff `k = 0` or `|V| < k`. -/
theorem isKDefensiveDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsKDefensiveDominatingSet k ∅ ↔ k = 0 ∨ (Set.univ : Set V).encard < k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hk ↦ hk ▸ G.isKDefensiveDominatingSet_zero ∅)
    (G.isKDefensiveDominatingSet_of_encard_lt ∅)⟩
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · right
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨t, _, ht⟩ := Set.exists_subset_encard_eq hle
    have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
    have hcard : hfin.toFinset.card = k := Nat.cast_injective <| by
      rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, ht]
    obtain ⟨_, _, hmap⟩ := h hfin.toFinset hcard
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.pos_of_ne_zero hk0)
    obtain ⟨a, ha⟩ := hne
    exact (hmap a ha).1

theorem IsKDefensiveDominatingSet.mono {G : SimpleGraph V} {k : ℕ} {D D' : Set V}
    (hDD' : D ⊆ D') (hD : G.IsKDefensiveDominatingSet k D) :
    G.IsKDefensiveDominatingSet k D' := fun A hA ↦ (hD A hA).mono_left hDD'

theorem IsKDefensiveDominatingSet.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {D : Set V}
    (hD : G.IsKDefensiveDominatingSet k D) : H.IsKDefensiveDominatingSet k D :=
  fun A hA ↦ (hD A hA).of_le hGH

/-- Downward monotonicity of `IsKDefensiveDominatingSet` in `k`, guarded by `k' ≤ |V|` so that
`k'`-defensiveness is non-vacuous. -/
theorem IsKDefensiveDominatingSet.anti_left {G : SimpleGraph V} {k k' : ℕ} {D : Set V}
    (hk' : (k' : ℕ∞) ≤ (Set.univ : Set V).encard) (hkk' : k ≤ k')
    (hD : G.IsKDefensiveDominatingSet k' D) : G.IsKDefensiveDominatingSet k D := by
  classical
  intro A hA
  have hdiff : ((k' - k : ℕ) : ℕ∞) ≤ (Set.univ \ (A : Set V)).encard := by
    have hsum : (A : Set V).encard + (Set.univ \ (A : Set V)).encard =
        (Set.univ : Set V).encard := by
      rw [add_comm, Set.encard_sdiff_add_encard_of_subset (Set.subset_univ _)]
    have hAenc : (A : Set V).encard = k := by
      rw [Set.encard_coe_eq_coe_finsetCard, hA]
    rw [hAenc] at hsum
    have hle : (k : ℕ∞) + ((k' - k : ℕ) : ℕ∞) ≤ (k : ℕ∞) + (Set.univ \ (A : Set V)).encard := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hkk', hsum]
      exact hk'
    exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).mp hle
  obtain ⟨t, ht_sub, ht_enc⟩ := Set.exists_subset_encard_eq hdiff
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_enc
  have hdisj : Disjoint A ht_fin.toFinset := Finset.disjoint_left.mpr fun x hxA hxT ↦
    (ht_sub (ht_fin.mem_toFinset.mp hxT)).2 hxA
  have hcardU : (A ∪ ht_fin.toFinset).card = k' := by
    rw [Finset.card_union_of_disjoint hdisj, hA]
    have htc : ht_fin.toFinset.card = k' - k := Nat.cast_injective <| by
      rw [← Set.encard_coe_eq_coe_finsetCard, ht_fin.coe_toFinset, ht_enc]
    omega
  exact (hD (A ∪ ht_fin.toFinset) hcardU).anti_right (by simp)

/-- Finite-vertex version of `IsKDefensiveDominatingSet.anti_left`. -/
theorem IsKDefensiveDominatingSet.anti_left_of_le_card [Fintype V] {G : SimpleGraph V}
    {k k' : ℕ} {D : Set V} (hk' : k' ≤ Fintype.card V) (hkk' : k ≤ k')
    (hD : G.IsKDefensiveDominatingSet k' D) : G.IsKDefensiveDominatingSet k D :=
  hD.anti_left (by simpa using (Nat.cast_le (α := ℕ∞)).mpr hk') hkk'

/-- For `1 ≤ k ≤ |V|`, any `k`-defensive dominating set is an ordinary dominating set. -/
theorem IsKDefensiveDominatingSet.isDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hkpos : 1 ≤ k) (hk : (k : ℕ∞) ≤ (Set.univ : Set V).encard)
    (hD : G.IsKDefensiveDominatingSet k D) : G.IsDominatingSet D :=
  (G.isKDefensiveDominatingSet_one_iff D).mp (hD.anti_left hk hkpos)

/-- For `k ≤ |V|`, every `k`-defensive dominating set has cardinality at least `k`. -/
theorem IsKDefensiveDominatingSet.encard_ge {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hk : (k : ℕ∞) ≤ (Set.univ : Set V).encard)
    (hD : G.IsKDefensiveDominatingSet k D) : (k : ℕ∞) ≤ D.encard := by
  obtain ⟨t, _, ht⟩ := Set.exists_subset_encard_eq hk
  have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
  have hcard : hfin.toFinset.card = k := Nat.cast_injective <| by
    rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, ht]
  have hle := (hD hfin.toFinset hcard).encard_le_defenders
  rw [hfin.coe_toFinset, ht] at hle
  exact hle

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsKDefensiveDominatingSet`. -/
theorem Iso.isKDefensiveDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (D : Set V) :
    H.IsKDefensiveDominatingSet k (e '' D) ↔ G.IsKDefensiveDominatingSet k D := by
  refine ⟨fun h A hA ↦ ?_, fun h B hB ↦ ?_⟩
  · rw [← e.defends_image_iff D (A : Set V)]
    simpa [Finset.coe_map] using h (A.map e.toEquiv.toEmbedding) (by simpa using hA)
  · have himg : (B : Set W) = e '' ((B.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
      ext w; simp
    rw [himg, e.defends_image_iff]
    exact h (B.map e.symm.toEquiv.toEmbedding) (by simpa using hB)

/-- Characterization of `k`-defensive dominating sets on the edgeless graph `⊥`. -/
theorem isKDefensiveDominatingSet_bot_iff (k : ℕ) (D : Set V) :
    (⊥ : SimpleGraph V).IsKDefensiveDominatingSet k D ↔
      k = 0 ∨ (Set.univ : Set V).encard < k ∨ D = Set.univ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk0 : k = 0
    · exact Or.inl hk0
    · by_cases hlt : (Set.univ : Set V).encard < k
      · exact Or.inr (Or.inl hlt)
      · right; right
        rw [not_lt] at hlt
        ext v
        refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
        by_contra hvD
        have hdom : (⊥ : SimpleGraph V).IsDominatingSet D :=
          h.isDominatingSet (Nat.pos_of_ne_zero hk0) hlt
        obtain ⟨d, _, hadj⟩ := (isDominatingSet_iff _ _).mp hdom v hvD
        exact (bot_adj _ _).mp hadj
  · rcases h with rfl | hlt | rfl
    · exact (⊥ : SimpleGraph V).isKDefensiveDominatingSet_zero D
    · exact isKDefensiveDominatingSet_of_encard_lt D hlt
    · exact (⊥ : SimpleGraph V).isKDefensiveDominatingSet_univ k

/-- Characterization of `k`-defensive dominating sets on the complete graph `⊤`. -/
theorem isKDefensiveDominatingSet_top_iff (k : ℕ) (D : Set V) :
    (⊤ : SimpleGraph V).IsKDefensiveDominatingSet k D ↔
      (Set.univ : Set V).encard < k ∨ (k : ℕ∞) ≤ D.encard := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hlt : (Set.univ : Set V).encard < k
    · exact Or.inl hlt
    · exact Or.inr (h.encard_ge (not_lt.mp hlt))
  · rcases h with hlt | hle
    · exact isKDefensiveDominatingSet_of_encard_lt D hlt
    · intro A hA
      obtain ⟨t, htD, ht⟩ := Set.exists_subset_encard_eq hle
      have hfin : t.Finite := Set.finite_of_encard_eq_coe ht
      have ht_card : hfin.toFinset.card = k := Nat.cast_injective <| by
        rw [← Set.encard_coe_eq_coe_finsetCard, hfin.coe_toFinset, ht]
      have heq : A.card = hfin.toFinset.card := hA.trans ht_card.symm
      let e : A ≃ hfin.toFinset := Finset.equivOfCardEq heq
      refine ⟨fun a ↦ if ha : a ∈ A then (e ⟨a, ha⟩ : V) else a, fun a ha b hb hab ↦ ?_,
        fun a ha ↦ ?_⟩
      · simp only [Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte] at hab
        have he : (⟨a, Finset.mem_coe.mp ha⟩ : A) = ⟨b, Finset.mem_coe.mp hb⟩ :=
          e.injective (Subtype.ext hab)
        exact congrArg Subtype.val he
      · simp only [Finset.mem_coe.mp ha, ↓reduceDIte]
        exact ⟨htD (hfin.mem_toFinset.mp (e ⟨a, Finset.mem_coe.mp ha⟩).2), by simp⟩

/-- Decidability of `G.IsKDefensiveDominatingSet k (D : Set V)` for finite decidable graphs. -/
instance decidableIsKDefensiveDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    Decidable (G.IsKDefensiveDominatingSet k (D : Set V)) :=
  decidable_of_iff
    (∀ A : Finset V, A.card = k → ∃ f : ↥(A : Set V) → ↥(D : Set V),
      Function.Injective f ∧ ∀ a, (f a : V) = a.1 ∨ G.Adj a.1 (f a : V)) <| by
    simp only [isKDefensiveDominatingSet_iff, defends_iff_exists_inj_subtype, mem_closedNeighborSet]

/-- Positive non-vacuity witness for `SimpleGraph.IsKDefensiveDominatingSet` on nontrivial types. -/
theorem exists_isKDefensiveDominatingSet_nontrivial [Nontrivial V] :
    ∃ D : Set V, D.Nonempty ∧ D ≠ Set.univ ∧ (⊤ : SimpleGraph V).IsKDefensiveDominatingSet 1 D := by
  obtain ⟨v, _⟩ := exists_pair_ne V
  refine ⟨{v}, Set.singleton_nonempty v, fun h ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne v
    have hmem : w ∈ ({v} : Set V) := h ▸ Set.mem_univ w
    exact hw hmem
  · rw [isKDefensiveDominatingSet_top_iff]; right; simp

/-- Negative non-vacuity witness for `SimpleGraph.IsKDefensiveDominatingSet` on nontrivial
types. -/
theorem exists_not_isKDefensiveDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ D : Set V, ¬ G.IsKDefensiveDominatingSet 1 D := by
  refine ⟨∅, fun h ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  rw [isKDefensiveDominatingSet_empty_iff] at h
  rcases h with h0 | hlt
  · omega
  · have h2 : (2 : ℕ∞) ≤ (Set.univ : Set V).encard := by
      rw [← Set.encard_pair huv]
      exact Set.encard_le_encard (Set.subset_univ _)
    exact absurd (hlt.trans_le' h2) (by decide)

end KDefensiveDominatingSet

section KDefDomNumber

variable {V W : Type*} [Fintype V]

/-- The **$k$-defensive domination number** `G.kDefDomNumber k` of a finite graph `G`: the minimum
cardinality of a `k`-defensive dominating finset in `G`. Because `Finset.univ` is always
`k`-defensive dominating, the infimum is taken over a nonempty set of natural numbers; when
`Fintype.card V < k`, `∅` is vacuously `k`-defensive dominating so `G.kDefDomNumber k = 0`. -/
noncomputable def kDefDomNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧
    ∃ D : Finset V, G.IsKDefensiveDominatingSet k (D : Set V) ∧ D.card = m}

lemma kDefDomNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.kDefDomNumber k =
      sInf {m | ∃ D : Finset V, G.IsKDefensiveDominatingSet k (D : Set V) ∧ D.card = m} := by
  rw [kDefDomNumber]
  congr 1
  ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Every finite graph admits a `k`-defensive dominating finset attaining `G.kDefDomNumber k`. -/
theorem exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Finset V, G.IsKDefensiveDominatingSet k (D : Set V) ∧ D.card = G.kDefDomNumber k := by
  rw [kDefDomNumber_def]
  exact Nat.sInf_mem
    (s := {m | ∃ D : Finset V, G.IsKDefensiveDominatingSet k (D : Set V) ∧ D.card = m})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma kDefDomNumber_le_of_isKDefensiveDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : G.IsKDefensiveDominatingSet k (D : Set V)) : G.kDefDomNumber k ≤ D.card := by
  rw [kDefDomNumber_def]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

lemma kDefDomNumber_le_card (G : SimpleGraph V) (k : ℕ) :
    G.kDefDomNumber k ≤ Fintype.card V :=
  (G.kDefDomNumber_le_of_isKDefensiveDominatingSet (D := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

@[simp]
theorem kDefDomNumber_zero (G : SimpleGraph V) : G.kDefDomNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (G.kDefDomNumber_le_of_isKDefensiveDominatingSet (D := ∅) (by simp)).trans_eq
      Finset.card_empty

@[simp]
theorem kDefDomNumber_eq_zero_of_card_lt (G : SimpleGraph V) {k : ℕ}
    (hlt : Fintype.card V < k) : G.kDefDomNumber k = 0 :=
  Nat.eq_zero_of_le_zero <|
    (G.kDefDomNumber_le_of_isKDefensiveDominatingSet (D := ∅)
      (isKDefensiveDominatingSet_of_card_lt _ hlt)).trans_eq Finset.card_empty

@[simp]
theorem kDefDomNumber_one (G : SimpleGraph V) : G.kDefDomNumber 1 = G.dominationNumber := by
  rw [kDefDomNumber_def, dominationNumber_def]
  simp_rw [isKDefensiveDominatingSet_one_iff]

/-- When `k ≤ Fintype.card V`, every `k`-defensive dominating set has size at least `k`. -/
theorem le_kDefDomNumber_of_le_card (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    k ≤ G.kDefDomNumber k := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
  have hle := hD.encard_ge (by simpa using (Nat.cast_le (α := ℕ∞)).mpr hk)
  rw [Set.encard_coe_eq_coe_finsetCard, hcard, Nat.cast_le] at hle
  exact hle

/-- Monotonicity of `kDefDomNumber` in `k` when `ℓ ≤ Fintype.card V`. -/
theorem kDefDomNumber_mono_right (G : SimpleGraph V) {k ℓ : ℕ} (hkℓ : k ≤ ℓ)
    (hℓ : ℓ ≤ Fintype.card V) : G.kDefDomNumber k ≤ G.kDefDomNumber ℓ := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber ℓ
  exact hcard ▸ G.kDefDomNumber_le_of_isKDefensiveDominatingSet (hD.anti_left_of_le_card hℓ hkℓ)

/-- Adding edges (`G ≤ H`) never increases `kDefDomNumber`. -/
theorem kDefDomNumber_anti_graph {G H : SimpleGraph V} (hGH : G ≤ H) (k : ℕ) :
    H.kDefDomNumber k ≤ G.kDefDomNumber k := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
  exact hcard ▸ H.kDefDomNumber_le_of_isKDefensiveDominatingSet (hD.of_le hGH)

/-- Graph isomorphisms preserve `SimpleGraph.kDefDomNumber`. -/
theorem Iso.kDefDomNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.kDefDomNumber k = H.kDefDomNumber k := by
  rw [kDefDomNumber_def, kDefDomNumber_def]
  congr 1
  ext m
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isKDefensiveDominatingSet_image_iff k (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (e.symm.isKDefensiveDominatingSet_image_iff k (T : Set W)).mpr hT

@[simp]
theorem kDefDomNumber_top (k : ℕ) :
    (⊤ : SimpleGraph V).kDefDomNumber k = if k ≤ Fintype.card V then k else 0 := by
  by_cases hk : k ≤ Fintype.card V
  · simp only [hk, ↓reduceIte]
    refine le_antisymm ?_ ((⊤ : SimpleGraph V).le_kDefDomNumber_of_le_card hk)
    obtain ⟨D, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) hk
    refine ((⊤ : SimpleGraph V).kDefDomNumber_le_of_isKDefensiveDominatingSet ?_).trans_eq hcard
    rw [isKDefensiveDominatingSet_top_iff]
    right
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  · simp only [hk, ↓reduceIte]
    exact (⊤ : SimpleGraph V).kDefDomNumber_eq_zero_of_card_lt (not_le.mp hk)

@[simp]
theorem kDefDomNumber_bot (k : ℕ) :
    (⊥ : SimpleGraph V).kDefDomNumber k =
      if k = 0 ∨ Fintype.card V < k then 0 else Fintype.card V := by
  by_cases hcond : k = 0 ∨ Fintype.card V < k
  · simp only [hcond, ↓reduceIte]
    rcases hcond with rfl | hlt
    · simp
    · exact (⊥ : SimpleGraph V).kDefDomNumber_eq_zero_of_card_lt hlt
  · simp only [hcond, ↓reduceIte]
    push Not at hcond
    refine le_antisymm ((⊥ : SimpleGraph V).kDefDomNumber_le_card k) ?_
    obtain ⟨D, hD, hcard⟩ :=
      (⊥ : SimpleGraph V).exists_isKDefensiveDominatingSet_card_eq_kDefDomNumber k
    rw [isKDefensiveDominatingSet_bot_iff] at hD
    rcases hD with rfl | hlt | huniv
    · exact absurd rfl hcond.1
    · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hlt
      omega
    · have hD_univ : D = Finset.univ := Finset.coe_injective (by simpa using huniv)
      rw [← hcard, hD_univ, Finset.card_univ]

end KDefDomNumber

/-! ### 2. Hall's Marriage Characterization of Defensive Domination -/

section HallCharacterization

variable {V : Type*}

/-- **Hall's Marriage Criterion for Attack Defense** on an arbitrary (possibly infinite) graph `G`:
`D` defends a finite attack `A` if and only if `|S| ≤ |N[S] ∩ D|` (in `ℕ∞`) for every `S ⊆ A`. -/
theorem defends_coe_iff_hall_encard (G : SimpleGraph V) (D : Set V) (A : Finset V) :
    G.Defends D (A : Set V) ↔
      ∀ S ⊆ A, (S.card : ℕ∞) ≤ (G.setClosedNeighborSet (S : Set V) ∩ D).encard := by
  classical
  refine ⟨fun h S hSA ↦ ?_, fun hHall ↦ ?_⟩
  · have hsub := (h.anti_right (Finset.coe_subset.mpr hSA)).encard_le
    simpa [Set.encard_coe_eq_coe_finsetCard] using hsub
  · have hexF : ∀ a ∈ A, ∃ F : Finset V, (F : Set V) ⊆ G.closedNeighborSet a ∩ D ∧
        (((G.closedNeighborSet a ∩ D).Finite ∧ (F : Set V) = G.closedNeighborSet a ∩ D) ∨
          (¬ (G.closedNeighborSet a ∩ D).Finite ∧ F.card = A.card)) := by
      intro a _
      by_cases hfin : (G.closedNeighborSet a ∩ D).Finite
      · exact ⟨hfin.toFinset, fun _ hx ↦ hfin.mem_toFinset.mp hx, Or.inl ⟨hfin, hfin.coe_toFinset⟩⟩
      · have htop : (G.closedNeighborSet a ∩ D).encard = ⊤ := Set.Infinite.encard_eq hfin
        obtain ⟨t, ht_sub, ht_enc⟩ := Set.exists_subset_encard_eq (htop ▸ le_top :
          (A.card : ℕ∞) ≤ (G.closedNeighborSet a ∩ D).encard)
        have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_enc
        have ht_card : ht_fin.toFinset.card = A.card := Nat.cast_injective <| by
          rw [← Set.encard_coe_eq_coe_finsetCard, ht_fin.coe_toFinset, ht_enc]
        exact ⟨ht_fin.toFinset, fun _ hx ↦ ht_sub (ht_fin.mem_toFinset.mp hx),
          Or.inr ⟨hfin, ht_card⟩⟩
    let F : V → Finset V := fun a ↦ if ha : a ∈ A then (hexF a ha).choose else ∅
    have hF_spec : ∀ a (ha : a ∈ A), (F a : Set V) ⊆ G.closedNeighborSet a ∩ D ∧
        (((G.closedNeighborSet a ∩ D).Finite ∧ (F a : Set V) = G.closedNeighborSet a ∩ D) ∨
          (¬ (G.closedNeighborSet a ∩ D).Finite ∧ (F a).card = A.card)) :=
      fun a ha ↦ by simpa [F, ha] using (hexF a ha).choose_spec
    have hHallF : ∀ s : Finset A, s.card ≤ (s.biUnion fun a ↦ F a.1).card := by
      intro s
      let S : Finset V := s.image Subtype.val
      have hScard : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hSA : S ⊆ A := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact a.2
      have hbi_eq : (s.biUnion fun a ↦ F a.1) = S.biUnion F := by
        ext x
        simp only [Finset.mem_biUnion, S, Finset.mem_image]
        exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a.1, ⟨a, ha, rfl⟩, hax⟩,
          fun ⟨v, ⟨a, has, hav⟩, hvx⟩ ↦ ⟨a, has, hav ▸ hvx⟩⟩
      rw [← hScard, hbi_eq]
      by_cases hinf : ∃ a ∈ S, ¬ (G.closedNeighborSet a ∩ D).Finite
      · obtain ⟨a, haS, haInf⟩ := hinf
        rcases (hF_spec a (hSA haS)).2 with ⟨hfin, _⟩ | ⟨_, hcard⟩
        · exact absurd hfin haInf
        · exact (Finset.card_le_card hSA).trans
            (hcard.symm.trans_le (Finset.card_le_card (Finset.subset_biUnion_of_mem F haS)))
      · push Not at hinf
        have hsub_eq : ((S.biUnion F : Finset V) : Set V) =
            G.setClosedNeighborSet (S : Set V) ∩ D := by
          ext d
          simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop,
            Set.mem_inter_iff, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
          refine ⟨fun ⟨a, haS, hda⟩ ↦ ?_, fun ⟨⟨a, haS, hdaN⟩, hdD⟩ ↦ ?_⟩
          · have hda' := (hF_spec a (hSA haS)).1 hda
            exact ⟨⟨a, haS, hda'.1⟩, hda'.2⟩
          · rcases (hF_spec a (hSA haS)).2 with ⟨_, hFeq⟩ | ⟨haInf, _⟩
            · refine ⟨a, haS, ?_⟩
              rw [← Finset.mem_coe, hFeq]
              exact ⟨hdaN, hdD⟩
            · exact absurd (hinf a haS) haInf
        have hle := hHall S hSA
        rw [← hsub_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hle
        exact hle
    obtain ⟨f, hinj, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun a : A ↦ F a.1)).mp hHallF
    refine ⟨fun v ↦ if hv : v ∈ A then f ⟨v, hv⟩ else v, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_,
      fun a ha ↦ ?_⟩
    · rw [Finset.mem_coe] at ha₁ ha₂
      simp only [ha₁, ha₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hinj heq)
    · rw [Finset.mem_coe] at ha
      simp only [ha, ↓reduceDIte]
      have hfa := (hF_spec a ha).1 (hmem ⟨a, ha⟩)
      exact ⟨hfa.2, hfa.1⟩

/-- Finite-graph Hall characterization of `SimpleGraph.Defends`. -/
theorem defends_coe_iff_hall [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D A : Finset V) :
    G.Defends (D : Set V) (A : Set V) ↔
      ∀ S ⊆ A, S.card ≤ (G.finsetClosedNeighborFinset S ∩ D).card := by
  rw [defends_coe_iff_hall_encard]
  refine forall₂_congr fun S _ ↦ ?_
  rw [← G.coe_finsetClosedNeighborFinset S, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
    Nat.cast_le]

/-- Unconditional Hall sufficiency for `k`-defensive dominating sets. -/
theorem isKDefensiveDominatingSet_of_hall {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (h : ∀ S : Finset V, S.card ≤ k →
      (S.card : ℕ∞) ≤ (G.setClosedNeighborSet (S : Set V) ∩ D).encard) :
    G.IsKDefensiveDominatingSet k D := by
  intro A hA
  rw [defends_coe_iff_hall_encard]
  intro S hSA
  exact h S ((Finset.card_le_card hSA).trans_eq hA)

/-- Global Hall characterization of `k`-defensive dominating sets on finite graphs with
`k ≤ Fintype.card V`. -/
theorem isKDefensiveDominatingSet_coe_iff_hall [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : k ≤ Fintype.card V) (D : Finset V) :
    G.IsKDefensiveDominatingSet k (D : Set V) ↔
      ∀ S : Finset V, S.card ≤ k → S.card ≤ (G.finsetClosedNeighborFinset S ∩ D).card := by
  constructor
  · intro hD S hSk
    have hdiff : k - S.card ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxS
    have hcard : (S ∪ T).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card]
      omega
    exact ((G.defends_coe_iff_hall D (S ∪ T)).mp (hD (S ∪ T) hcard)) S Finset.subset_union_left
  · intro h
    refine isKDefensiveDominatingSet_of_hall fun S hSk ↦ ?_
    rw [← G.coe_finsetClosedNeighborFinset S, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard,
      Nat.cast_le]
    exact h S hSk

end HallCharacterization

/-! ### 3. Graph-Square Decomposition and Connected-Attack Preprocessing -/

section SquareDecomposition

variable {V : Type*}

/-- Vertices at distance greater than `2` in `G` (non-adjacent in `G.square` and distinct) have
disjoint closed neighborhoods in `G`. -/
lemma disjoint_closedNeighborSet_of_not_square_adj (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hn : ¬ G.square.Adj u v) :
    Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := by
  rw [Set.disjoint_left]
  intro w hwu hwv
  apply hn
  refine ⟨hne, ?_⟩
  rcases hwu with rfl | huw
  · rcases hwv with rfl | hvw
    · exact absurd rfl hne
    · exact Or.inl hvw.symm
  · rcases hwv with rfl | hvw
    · exact Or.inl huw
    · exact Or.inr ⟨w, huw, hvw.symm⟩

private lemma square_walk_reachable {V : Type*} (G : SimpleGraph V) {u v : V}
    (w : G.square.Walk u v) : G.Reachable u v := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    have habG : G.Reachable a b := by
      rcases hab.2 with h1 | ⟨z, h1, h2⟩
      · exact h1.reachable
      · exact h1.reachable.trans h2.reachable
    exact habG.trans ih

/-- `G.square` and `G` have identical reachability classes and connected components. -/
theorem square_reachable_iff (G : SimpleGraph V) {u v : V} :
    G.square.Reachable u v ↔ G.Reachable u v :=
  ⟨fun ⟨w⟩ ↦ G.square_walk_reachable w, fun h ↦ h.mono G.le_square⟩

/-- Closed neighborhoods of subsets with no cross-edges in `G.square` are disjoint. -/
lemma disjoint_setClosedNeighborSet_of_no_square_adj (G : SimpleGraph V) {A₁ A₂ : Set V}
    (hdisj : Disjoint A₁ A₂) (hno : ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₂, ¬ G.square.Adj a₁ a₂) :
    Disjoint (G.setClosedNeighborSet A₁) (G.setClosedNeighborSet A₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet] at hw₁ hw₂
  obtain ⟨a₁, ha₁, hwa₁⟩ := Set.mem_iUnion₂.mp hw₁
  obtain ⟨a₂, ha₂, hwa₂⟩ := Set.mem_iUnion₂.mp hw₂
  have hne : a₁ ≠ a₂ := fun heq ↦ Set.disjoint_left.mp hdisj ha₁ (heq ▸ ha₂)
  exact Set.disjoint_left.mp
    (G.disjoint_closedNeighborSet_of_not_square_adj hne (hno a₁ ha₁ a₂ ha₂)) hwa₁ hwa₂

/-- Defense of `A` decomposes across `G.square`-connected components of `A`. -/
theorem defends_iff_forall_connectedComponent_square (G : SimpleGraph V) (D : Set V)
    (A : Set V) :
    G.Defends D A ↔
      ∀ c : (G.square.induce A).ConnectedComponent,
        G.Defends D (Subtype.val '' c.supp) := by
  classical
  refine ⟨fun h c ↦ h.anti_right fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ x.2, fun hcomp ↦ ?_⟩
  let fComp : (G.square.induce A).ConnectedComponent → V → V := fun c ↦ (hcomp c).choose
  let g : V → V := fun v ↦
    if hv : v ∈ A then fComp ((G.square.induce A).connectedComponentMk ⟨v, hv⟩) v else v
  have hg_eq : ∀ v (hv : v ∈ A),
      g v = fComp ((G.square.induce A).connectedComponentMk ⟨v, hv⟩) v :=
    fun v hv ↦ by simp only [g, hv, ↓reduceDIte]
  refine ⟨g, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun a ha ↦ ?_⟩
  · generalize hc₁ : (G.square.induce A).connectedComponentMk ⟨a₁, ha₁⟩ = c₁
    generalize hc₂ : (G.square.induce A).connectedComponentMk ⟨a₂, ha₂⟩ = c₂
    have ha₁c : a₁ ∈ Subtype.val '' c₁.supp := ⟨⟨a₁, ha₁⟩, hc₁, rfl⟩
    have ha₂c : a₂ ∈ Subtype.val '' c₂.supp := ⟨⟨a₂, ha₂⟩, hc₂, rfl⟩
    by_cases hceq : c₁ = c₂
    · subst hceq
      have hc₁_spec := (hcomp c₁).choose_spec
      have heq' : fComp c₁ a₁ = fComp c₁ a₂ := by
        calc fComp c₁ a₁ = g a₁ := by rw [← hc₁, ← hg_eq a₁ ha₁]
          _ = g a₂ := heq
          _ = fComp c₁ a₂ := by rw [← hc₂, ← hg_eq a₂ ha₂]
      exact hc₁_spec.1 ha₁c ha₂c heq'
    · have hc₁_spec := (hcomp c₁).choose_spec
      have hc₂_spec := (hcomp c₂).choose_spec
      have hadj : ∀ x ∈ Subtype.val '' c₁.supp, ∀ y ∈ Subtype.val '' c₂.supp,
          ¬ G.square.Adj x y := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
        apply hceq
        have hreach : (G.square.induce A).Reachable x y := Adj.reachable hxy
        exact hx.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hy)
      have hdisjA : Disjoint (Subtype.val '' c₁.supp) (Subtype.val '' c₂.supp) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
        have : x = y := Subtype.ext hxy.symm
        exact hceq (hx.symm.trans (this ▸ hy))
      have hdisjN := G.disjoint_setClosedNeighborSet_of_no_square_adj hdisjA hadj
      have h1 : g a₁ ∈ G.setClosedNeighborSet (Subtype.val '' c₁.supp) := by
        rw [hg_eq a₁ ha₁, hc₁, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
        exact Set.mem_biUnion ha₁c (hc₁_spec.2 a₁ ha₁c).2
      have h2 : g a₂ ∈ G.setClosedNeighborSet (Subtype.val '' c₂.supp) := by
        rw [hg_eq a₂ ha₂, hc₂, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
        exact Set.mem_biUnion ha₂c (hc₂_spec.2 a₂ ha₂c).2
      exact False.elim (Set.disjoint_left.mp hdisjN h1 (heq ▸ h2))
  · let c := (G.square.induce A).connectedComponentMk ⟨a, ha⟩
    have hc := (hcomp c).choose_spec
    rw [hg_eq a ha]
    exact hc.2 a ⟨⟨a, ha⟩, rfl, rfl⟩

private lemma connected_induce_supp {H : SimpleGraph V} (c : H.ConnectedComponent) :
    (H.induce c.supp).Connected := by
  classical
  obtain ⟨x, hx⟩ := c.nonempty_supp
  let _ : Nonempty c.supp := ⟨⟨x, hx⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach : H.Reachable u v := (ConnectedComponent.eq.mp (hu.trans hv.symm))
  obtain ⟨w⟩ := hreach
  refine ⟨Walk.induce c.supp w fun z hz ↦ ?_⟩
  exact hu ▸ (ConnectedComponent.eq.mpr (w.takeUntil z hz).reachable).symm

private lemma connected_induce_image_supp {H : SimpleGraph V} {A : Set V}
    (c : (H.induce A).ConnectedComponent) : (H.induce (Subtype.val '' c.supp)).Connected := by
  have hc := connected_induce_supp c
  let _ : Nonempty (Subtype.val '' c.supp) := ⟨⟨(hc.nonempty.some : A).1,
    ⟨hc.nonempty.some, hc.nonempty.some.2, rfl⟩⟩⟩
  refine ⟨fun ⟨u, x, hx, hux⟩ ⟨v, y, hy, hvy⟩ ↦ ?_⟩
  subst hux hvy
  obtain ⟨w⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let f : ((H.induce A).induce c.supp) →g (H.induce (Subtype.val '' c.supp)) :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨z.1, z, hz, rfl⟩
      map_rel' := id }
  exact ⟨w.map f⟩

/-- Unconditional $G^2$-connected Hall preprocessing characterization for finite graphs with
`k ≤ Fintype.card V`: `D` is `k`-defensive dominating if and only if `|A| ≤ |N[A] ∩ D|` for every
subset `A` of size at most `k` inducing a connected subgraph of `G.square`. -/
theorem isKDefensiveDominatingSet_iff_forall_square_connected_hall [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A : Finset V, A.card ≤ k → (G.square.induce (A : Set V)).Connected →
        (A.card : ℕ∞) ≤ (G.setClosedNeighborSet (A : Set V) ∩ D).encard := by
  classical
  refine ⟨fun hD A hAk _ ↦ ?_, fun hconn ↦ ?_⟩
  · have hdiff : k - A.card ≤ (Finset.univ \ A).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hdiff
    have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
      (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxA
    have hcard : (A ∪ T).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
    have hdef : G.Defends D (A : Set V) :=
      (hD (A ∪ T) hcard).anti_right (Finset.coe_subset.mpr Finset.subset_union_left)
    simpa [Set.encard_coe_eq_coe_finsetCard] using hdef.encard_le
  · refine isKDefensiveDominatingSet_of_hall fun S hSk ↦ ?_
    let DF : Finset V := Finset.univ.filter (· ∈ D)
    have hDF_coe : (DF : Set V) = D := by ext x; simp [DF]
    let compOf : (G.square.induce (S : Set V)).ConnectedComponent → Finset V := fun c ↦
      S.filter fun v ↦ ∃ hv : v ∈ S, (G.square.induce (S : Set V)).connectedComponentMk ⟨v, hv⟩ = c
    let _ : Fintype (G.square.induce (S : Set V)).ConnectedComponent := Fintype.ofFinite _
    have hcomp_coe : ∀ c, (compOf c : Set V) = Subtype.val '' c.supp := by
      intro c; ext v
      simp only [compOf, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image,
        ConnectedComponent.mem_supp_iff, Subtype.exists]
      exact ⟨fun ⟨hv, hv', h⟩ ↦ ⟨v, hv', h, rfl⟩,
        fun ⟨w, hw, h, hEq⟩ ↦ by subst hEq; exact ⟨hw, hw, h⟩⟩
    have hpart : (Finset.univ : Finset (G.square.induce (S : Set V)).ConnectedComponent).biUnion
        compOf = S := by
      ext v
      simp only [Finset.mem_biUnion, compOf, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, Finset.mem_univ _, hv, hv, rfl⟩⟩
    have hdisjS : ((Finset.univ : Finset (G.square.induce (S : Set V)).ConnectedComponent) :
        Set _).PairwiseDisjoint compOf := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro v hv₁ hv₂
      obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hv₂
      exact hne (hc1.symm.trans hc2)
    have hdisjN : ((Finset.univ : Finset (G.square.induce (S : Set V)).ConnectedComponent) :
        Set _).PairwiseDisjoint fun c ↦ G.finsetClosedNeighborFinset (compOf c) ∩ DF := by
      intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [← Finset.disjoint_coe]
      have hdisj_set : Disjoint (G.setClosedNeighborSet (compOf c₁ : Set V))
          (G.setClosedNeighborSet (compOf c₂ : Set V)) := by
        refine G.disjoint_setClosedNeighborSet_of_no_square_adj ?_ ?_
        · rw [Finset.disjoint_coe]; exact hdisjS (by simp) (by simp) hne
        · intro x hx y hy hadj
          rw [hcomp_coe] at hx hy
          obtain ⟨⟨x', hx'⟩, hx'', rfl⟩ := hx
          obtain ⟨⟨y', hy'⟩, hy'', rfl⟩ := hy
          have hreach : (G.square.induce (S : Set V)).Reachable ⟨x', hx'⟩ ⟨y', hy'⟩ :=
            Adj.reachable hadj
          exact hne (hx''.symm.trans ((ConnectedComponent.eq.mpr hreach).trans hy''))
      rw [Finset.coe_inter, Finset.coe_inter, G.coe_finsetClosedNeighborFinset,
        G.coe_finsetClosedNeighborFinset]
      exact hdisj_set.mono Set.inter_subset_left Set.inter_subset_left
    have hsub_all : (Finset.univ : Finset (G.square.induce (S : Set V)).ConnectedComponent).biUnion
        (fun c ↦ G.finsetClosedNeighborFinset (compOf c) ∩ DF) ⊆
        G.finsetClosedNeighborFinset S ∩ DF := by
      intro d hd
      obtain ⟨c, _, hdc⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨hdN, hdD⟩ := Finset.mem_inter.mp hdc
      refine Finset.mem_inter.mpr ⟨?_, hdD⟩
      rw [← Finset.mem_coe, G.coe_finsetClosedNeighborFinset] at hdN ⊢
      rw [← hpart]
      exact (G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _).symm ▸
        let ⟨a, ha, had⟩ := (G.setClosedNeighborSet_eq_biUnion_closedNeighborSet _ ▸ hdN)
          |> Set.mem_iUnion₂.mp
        Set.mem_iUnion₂.mpr ⟨a, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
          Finset.mem_coe.mp ha⟩), had⟩
    have hsum_le : S.card ≤ (G.finsetClosedNeighborFinset S ∩ DF).card := by
      calc S.card = ((Finset.univ : Finset (G.square.induce (S : Set V)).ConnectedComponent).biUnion
              compOf).card := congrArg Finset.card hpart.symm
        _ = ∑ c, (compOf c).card := Finset.card_biUnion hdisjS
        _ ≤ ∑ c, (G.finsetClosedNeighborFinset (compOf c) ∩ DF).card := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            have hle_c : (compOf c).card ≤ k :=
              (Finset.card_le_card (Finset.filter_subset _ S)).trans hSk
            have hc_conn : (G.square.induce (compOf c : Set V)).Connected := by
              rw [hcomp_coe c]; exact connected_induce_image_supp c
            have henc := hconn (compOf c) hle_c hc_conn
            rw [← G.coe_finsetClosedNeighborFinset, ← hDF_coe, ← Finset.coe_inter,
              Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at henc
            exact henc
        _ = ((Finset.univ : Finset _).biUnion
              fun c ↦ G.finsetClosedNeighborFinset (compOf c) ∩ DF).card :=
            (Finset.card_biUnion hdisjN).symm
        _ ≤ (G.finsetClosedNeighborFinset S ∩ DF).card := Finset.card_le_card hsub_all
    rw [← G.coe_finsetClosedNeighborFinset S, ← hDF_coe, ← Finset.coe_inter,
      Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact hsum_le

/-- Extending a nonempty connected finite subset `S` inside a connected component of cardinality at
least `k` to a connected subset `A ⊇ S` of cardinality exactly `k`. -/
private lemma exists_edge_crossing {V : Type*} {H : SimpleGraph V} {A : Finset V}
    {u v : V} (hu : u ∈ A) (hv : v ∉ A) (w : H.Walk u v) :
    ∃ x ∈ A, ∃ y ∉ A, H.Adj x y := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons a b c hab _ ih =>
    by_cases hbA : b ∈ A
    · exact ih hbA hv
    · exact ⟨a, hu, b, hbA, hab⟩

/-- Extending a nonempty connected finite subset `S` inside a connected component of cardinality at
least `k` to a connected subset `A ⊇ S` of cardinality exactly `k`. -/
theorem exists_finset_superset_card_eq_connected [Finite V] (H : SimpleGraph V) {k : ℕ}
    {S : Finset V} (hSne : S.Nonempty) (hSconn : (H.induce (S : Set V)).Connected)
    (hSk : S.card ≤ k)
    (hcomp : ∀ s ∈ S, k ≤ Nat.card (H.connectedComponentMk s).supp) :
    ∃ A : Finset V, S ⊆ A ∧ A.card = k ∧ (H.induce (A : Set V)).Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ d : ℕ, ∀ A : Finset V, S ⊆ A → A.Nonempty → (H.induce (A : Set V)).Connected →
      A.card + d = k → ∃ B : Finset V, A ⊆ B ∧ B.card = k ∧ (H.induce (B : Set V)).Connected by
    obtain ⟨B, hSB, hBk, hBconn⟩ := this (k - S.card) S Subset.rfl hSne hSconn (by omega)
    exact ⟨B, hSB, hBk, hBconn⟩
  intro d
  induction d with
  | zero =>
    intro A _ _ hAconn hcard
    exact ⟨A, Subset.rfl, by omega, hAconn⟩
  | succ d ih =>
    intro A hSA hAne hAconn hcard
    obtain ⟨s₀, hs₀⟩ := hSne
    let compFin : Finset V := Finset.univ.filter fun v ↦ v ∈ (H.connectedComponentMk s₀).supp
    have hcomp_card : k ≤ compFin.card := by
      let _ : Fintype (H.connectedComponentMk s₀).supp := Fintype.ofFinite _
      have hcard_eq : Nat.card (H.connectedComponentMk s₀).supp = compFin.card := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_of_subtype compFin (by simp [compFin])
      rw [← hcard_eq]
      exact hcomp s₀ hs₀
    have hAsub : A ⊆ compFin := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_⟩
      let _ : Nonempty (A : Set V) := ⟨⟨a, ha⟩⟩
      obtain ⟨w⟩ := hAconn.preconnected ⟨a, ha⟩ ⟨s₀, hSA hs₀⟩
      have hreach : H.Reachable a s₀ := ⟨w.map (Embedding.induce (A : Set V)).toHom⟩
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact hreach
    have hdiff : (compFin \ A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hle : compFin.card ≤ A.card :=
        Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hempty)
      omega
    obtain ⟨t, ht⟩ := hdiff
    obtain ⟨ht_comp, ht_nA⟩ := Finset.mem_sdiff.mp ht
    have hreach : H.Reachable s₀ t := by
      have hmem : t ∈ (H.connectedComponentMk s₀).supp := (Finset.mem_filter.mp ht_comp).2
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hmem
      exact hmem.symm
    obtain ⟨w⟩ := hreach
    obtain ⟨u, huA, v, hvA, huv⟩ := exists_edge_crossing (hSA hs₀) ht_nA w
    let A' := insert v A
    have hA'conn : (H.induce (A' : Set V)).Connected := by
      let _ : Nonempty (A' : Set V) := ⟨⟨v, Finset.mem_insert_self v A⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      have hreach_u : ∀ z (hz : z ∈ A'), (H.induce (A' : Set V)).Reachable ⟨z, hz⟩
          ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem huA)⟩ := by
        intro z hz
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzA
        · exact Adj.reachable huv.symm
        · obtain ⟨wz⟩ := hAconn.preconnected ⟨z, hzA⟩ ⟨u, huA⟩
          let f : H.induce (A : Set V) →g H.induce (A' : Set V) :=
            { toFun := fun p ↦ ⟨p.1, Finset.mem_insert_of_mem p.2⟩
              map_rel' := id }
          exact ⟨wz.map f⟩
      exact (hreach_u x hx).trans (hreach_u y hy).symm
    obtain ⟨B, hA'B, hBk, hBconn⟩ := ih A' (hSA.trans (Finset.subset_insert v A))
      ⟨v, Finset.mem_insert_self v A⟩ hA'conn (by rw [Finset.card_insert_of_notMem hvA]; omega)
    exact ⟨B, (Finset.subset_insert v A).trans hA'B, hBk, hBconn⟩

/-- Repaired exact-$k$ $G^2$-connected attack-scenario preprocessing characterization: if `1 ≤ k`
and every connected component of `G` has size at least `k`, then `D` is `k`-defensive dominating if
and only if `D` defends every `k`-attack `A` inducing a connected subgraph of `G.square`. -/
theorem isKDefensiveDominatingSet_iff_forall_square_connected_exact [Finite V]
    (G : SimpleGraph V) {k : ℕ} (hk_pos : 1 ≤ k)
    (hcomp : ∀ v : V, k ≤ Nat.card (G.connectedComponentMk v).supp) (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A : Finset V, A.card = k → (G.square.induce (A : Set V)).Connected →
        G.Defends D (A : Set V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hk_card : k ≤ Fintype.card V := by
      let _ : Fintype (G.connectedComponentMk v₀).supp := Fintype.ofFinite _
      calc k ≤ Nat.card (G.connectedComponentMk v₀).supp := hcomp v₀
        _ = Fintype.card (G.connectedComponentMk v₀).supp := Nat.card_eq_fintype_card
        _ ≤ Fintype.card V := Fintype.card_subtype_le _
    refine ⟨fun hD A hA _ ↦ hD A hA, fun hconn ↦ ?_⟩
    rw [G.isKDefensiveDominatingSet_iff_forall_square_connected_hall hk_card D]
    intro S hSk hSconn
    have hSne : S.Nonempty := by
      obtain ⟨x⟩ := hSconn.nonempty
      exact ⟨x.1, Finset.mem_coe.mp x.2⟩
    have hcomp_sq : ∀ s ∈ S, k ≤ Nat.card (G.square.connectedComponentMk s).supp := by
      intro s _
      let e : (G.square.connectedComponentMk s).supp ≃ (G.connectedComponentMk s).supp :=
        { toFun := fun ⟨w, hw⟩ ↦ ⟨w, by
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
            exact G.square_reachable_iff.mp hw⟩
          invFun := fun ⟨w, hw⟩ ↦ ⟨w, by
            rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw ⊢
            exact G.square_reachable_iff.mpr hw⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (hcomp s).trans_eq (Nat.card_congr e).symm
    obtain ⟨A, hSA, hAk, hAconn⟩ :=
      G.square.exists_finset_superset_card_eq_connected hSne hSconn hSk hcomp_sq
    have hdef := (hconn A hAk hAconn).anti_right (Finset.coe_subset.mpr hSA)
    simpa [Set.encard_coe_eq_coe_finsetCard] using hdef.encard_le
  · have hlt : Fintype.card V < k := by
      rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)]
      omega
    exact ⟨fun hD A hA _ ↦ hD A hA, fun _ ↦ isKDefensiveDominatingSet_of_card_lt D hlt⟩

/-- On a connected finite graph with `1 ≤ k ≤ Fintype.card V`, `D` is `k`-defensive dominating if
and only if `D` defends every `G.square`-connected `k`-attack. -/
theorem isKDefensiveDominatingSet_iff_forall_square_connected_exact_of_connected [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ Fintype.card V)
    (D : Set V) :
    G.IsKDefensiveDominatingSet k D ↔
      ∀ A : Finset V, A.card = k → (G.square.induce (A : Set V)).Connected →
        G.Defends D (A : Set V) := by
  classical
  refine G.isKDefensiveDominatingSet_iff_forall_square_connected_exact hk_pos (fun v ↦ ?_) D
  let e : (G.connectedComponentMk v).supp ≃ V :=
    { toFun := Subtype.val
      invFun := fun w ↦ ⟨w, by
        rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
        exact hG.preconnected w v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact hk.trans_eq (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr e).symm)

end SquareDecomposition

/-! ### 4. Clique-Cover Constructions and Pool-Invariant Sequential Matching -/

section CliqueCoverConstruction

variable {V : Type*}

/-- **Baseline Clique-Cover Heuristic Sufficiency**: for any finite (possibly overlapping) clique
cover `𝒞` of `G` and any subset `D` containing at least `min k |C|` vertices from every clique
`C ∈ 𝒞`, `D` is a `k`-defensive dominating set of `G`. -/
theorem isKDefensiveDominatingSet_of_cliqueCover {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Finset (Set V)} (hcl : ∀ C ∈ 𝒞, G.IsClique C) (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C)
    {D : Set V} (hD : ∀ C ∈ 𝒞, min (k : ℕ∞) C.encard ≤ (C ∩ D).encard) :
    G.IsKDefensiveDominatingSet k D := by
  refine isKDefensiveDominatingSet_of_hall fun S hSk ↦ ?_
  by_cases hbig : ∃ C ∈ 𝒞, (S : Set V).Nonempty ∧ (∃ s ∈ S, s ∈ C) ∧
      (k : ℕ∞) ≤ (C ∩ D).encard
  · obtain ⟨C, hC, _, ⟨s, hsS, hsC⟩, hkC⟩ := hbig
    have hCsub : C ∩ D ⊆ G.setClosedNeighborSet (S : Set V) ∩ D := by
      rintro d ⟨hdC, hdD⟩
      refine ⟨(G.setClosedNeighborSet_eq_biUnion_closedNeighborSet (S : Set V)).symm ▸
        Set.mem_biUnion (Finset.mem_coe.mpr hsS) ?_, hdD⟩
      by_cases heq : d = s
      · exact heq ▸ G.self_mem_closedNeighborSet s
      · exact Or.inr ((hcl C hC) hsC hdC (Ne.symm heq))
    exact ((Nat.cast_le (α := ℕ∞)).mpr hSk).trans (hkC.trans (Set.encard_le_encard hCsub))
  · push Not at hbig
    have hSD : (S : Set V) ⊆ D := by
      intro s hsS
      obtain ⟨C, hC, hsC⟩ := hcov s
      have hlt : (C ∩ D).encard < (k : ℕ∞) := hbig C hC ⟨s, hsS⟩ ⟨s, hsS, hsC⟩
      have hmin := hD C hC
      have hC_lt : C.encard < (k : ℕ∞) := by
        rcases lt_or_ge C.encard (k : ℕ∞) with hlt' | hle
        · exact hlt'
        · rw [min_eq_left hle] at hmin
          exact absurd (hlt.trans_le' hmin) (lt_irrefl _)
      have hCfin : C.Finite := Set.encard_ne_top_iff.mp (ne_top_of_lt hC_lt)
      have heq_sub : C ∩ D = C := (hCfin.subset Set.inter_subset_left).eq_of_subset_of_encard_le
        Set.inter_subset_left (by simpa [min_eq_right hC_lt.le] using hmin)
      exact (heq_sub ▸ hsC).2
    have hsub : (S : Set V) ⊆ G.setClosedNeighborSet (S : Set V) ∩ D := fun s hs ↦
      ⟨(G.setClosedNeighborSet_eq_biUnion_closedNeighborSet (S : Set V)).symm ▸
        Set.mem_biUnion hs (G.self_mem_closedNeighborSet s), hSD hs⟩
    simpa [Set.encard_coe_eq_coe_finsetCard] using Set.encard_le_encard hsub

/-- Finite-`Finset` specialization of `SimpleGraph.isKDefensiveDominatingSet_of_cliqueCover`. -/
theorem isKDefensiveDominatingSet_of_cliqueCover_finset [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {𝒞 : Finset (Finset V)}
    (hcl : ∀ C ∈ 𝒞, G.IsClique (C : Set V)) (hcov : ∀ v : V, ∃ C ∈ 𝒞, v ∈ C)
    {D : Finset V} (hD : ∀ C ∈ 𝒞, min k C.card ≤ (C ∩ D).card) :
    G.IsKDefensiveDominatingSet k (D : Set V) := by
  classical
  let 𝒞set : Finset (Set V) := 𝒞.image fun C : Finset V ↦ (C : Set V)
  refine isKDefensiveDominatingSet_of_cliqueCover (𝒞 := 𝒞set) ?_ ?_ ?_
  · intro _ hC; rw [Finset.mem_image] at hC
    rcases hC with ⟨C, hC, rfl⟩; exact hcl C hC
  · intro v; obtain ⟨C, hC, hv⟩ := hcov v; exact ⟨(C : Set V), Finset.mem_image_of_mem _ hC, hv⟩
  · intro _ hC; rw [Finset.mem_image] at hC
    rcases hC with ⟨C, hC, rfl⟩
    rw [Set.encard_coe_eq_coe_finsetCard, ← Finset.coe_inter, Set.encard_coe_eq_coe_finsetCard]
    simpa [Nat.cast_min] using (Nat.cast_le (α := ℕ∞)).mpr (hD C hC)

/-- **Pool-Invariant Sequential Matching Property**: along a partial clique partition covering
`covered`, `D` is the defender set built so far and `P ⊆ D` is the reusable defender pool if every
attack `S ⊆ covered` and reserved pool subset `R ⊆ P` with `|S| + |R| ≤ k` can be defended by
`D \ R`. -/
def IsPoolValid (G : SimpleGraph V) (k : ℕ) (covered D P : Set V) : Prop :=
  P ⊆ D ∧ ∀ (S R : Finset V), (S : Set V) ⊆ covered → (R : Set V) ⊆ P →
    S.card + R.card ≤ k → G.Defends (D \ (R : Set V)) (S : Set V)

lemma isPoolValid_def (G : SimpleGraph V) (k : ℕ) (covered D P : Set V) :
    G.IsPoolValid k covered D P =
      (P ⊆ D ∧ ∀ (S R : Finset V), (S : Set V) ⊆ covered → (R : Set V) ⊆ P →
        S.card + R.card ≤ k → G.Defends (D \ (R : Set V)) (S : Set V)) := rfl

lemma isPoolValid_empty (G : SimpleGraph V) (k : ℕ) : G.IsPoolValid k ∅ ∅ ∅ := by
  refine ⟨Set.Subset.rfl, fun S _ hS _ _ ↦ ?_⟩
  have hSe : S = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hS)
  subst hSe; simp

/-- Once `Set.univ ⊆ covered`, any pool-valid `D` is a `k`-defensive dominating set. -/
theorem IsPoolValid.isKDefensiveDominatingSet {G : SimpleGraph V} {k : ℕ} {covered D P : Set V}
    (hvalid : G.IsPoolValid k covered D P) (hcov : Set.univ ⊆ covered) :
    G.IsKDefensiveDominatingSet k D := by
  intro A hA
  have hdef := hvalid.2 A ∅ (Set.Subset.trans (Set.subset_univ _) hcov) (by simp) (by simp [hA])
  simpa using hdef

/-- **Pool-Invariant Step Theorem**: advancing past a clique `C` disjoint from `covered` and `D`
by matching `V_m ⊆ C` injectively into `Q_m ⊆ P` and adding `W ⊆ C \ V_m` preserves `IsPoolValid`
with updated pool `P' = (P \ Q_m) ∪ W` when `k ≤ W.card` and `P' = P \ Q_m` when `W = C \ V_m`. -/
theorem IsPoolValid.step {G : SimpleGraph V} {k : ℕ} {covered D P P' : Set V}
    (hvalid : G.IsPoolValid k covered D P)
    {C : Set V} (hC : G.IsClique C) (hcov_disj : Disjoint covered C) (hD_disj : Disjoint D C)
    {V_m Q_m : Finset V} (hVC : (V_m : Set V) ⊆ C) (hQP : (Q_m : Set V) ⊆ P)
    {m : V → V} (hm_inj : Set.InjOn m (V_m : Set V))
    (hm_map : ∀ v ∈ V_m, m v ∈ Q_m ∧ m v ∈ G.closedNeighborSet v)
    {W : Finset V} (hWC : (W : Set V) ⊆ C \ (V_m : Set V))
    (hW_cond : (k ≤ W.card ∧ P' = (P \ (Q_m : Set V)) ∪ (W : Set V)) ∨
      ((W : Set V) = C \ (V_m : Set V) ∧ P' = P \ (Q_m : Set V))) :
    G.IsPoolValid k (covered ∪ C) (D ∪ (W : Set V)) P' := by
  classical
  have hPW : P' ⊆ D ∪ (W : Set V) := by
    rcases hW_cond with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Set.union_subset ((Set.sdiff_subset.trans hvalid.1).trans Set.subset_union_left)
        Set.subset_union_right
    · exact (Set.sdiff_subset.trans hvalid.1).trans Set.subset_union_left
  refine ⟨hPW, fun S R hS hR hcard ↦ ?_⟩
  let S_lt : Finset V := S.filter (· ∈ covered)
  let S_V : Finset V := S.filter (· ∈ V_m)
  let S_U : Finset V := S.filter fun v ↦ v ∈ C ∧ v ∉ V_m
  have hS_eq : S = S_lt ∪ (S_V ∪ S_U) := by
    ext v; simp only [S_lt, S_V, S_U, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hvS ↦ ?_, by rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv⟩
    rcases hS (Finset.mem_coe.mpr hvS) with hvC | hvC
    · exact Or.inl ⟨hvS, hvC⟩
    · by_cases hvV : v ∈ V_m
      · exact Or.inr (Or.inl ⟨hvS, hvV⟩)
      · exact Or.inr (Or.inr ⟨hvS, hvC, hvV⟩)
  have hdisj_lt_VU : Disjoint S_lt (S_V ∪ S_U) := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    have hvcov := (Finset.mem_filter.mp hv₁).2
    rcases Finset.mem_union.mp hv₂ with hvV | hvU
    · exact Set.disjoint_left.mp hcov_disj hvcov (hVC (Finset.mem_filter.mp hvV).2)
    · exact Set.disjoint_left.mp hcov_disj hvcov (Finset.mem_filter.mp hvU).2.1
  have hdisj_V_U : Disjoint S_V S_U := Finset.disjoint_left.mpr fun v hvV hvU ↦
    (Finset.mem_filter.mp hvU).2.2 (Finset.mem_filter.mp hvV).2
  have hScard : S.card = S_lt.card + S_V.card + S_U.card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj_lt_VU,
      Finset.card_union_of_disjoint hdisj_V_U, add_assoc]
  let Q_S : Finset V := S_V.image m
  have hQ_S_sub : (Q_S : Set V) ⊆ Q_m := fun _ hx ↦ by
    rw [Finset.mem_coe, Finset.mem_image] at hx; rcases hx with ⟨v, hv, rfl⟩
    exact (hm_map v (Finset.mem_filter.mp hv).2).1
  have hQ_S_card : Q_S.card = S_V.card := Finset.card_image_of_injOn <|
    hm_inj.mono fun v hv ↦ Finset.mem_coe.mpr (Finset.mem_filter.mp hv).2
  have hW_disj_D : Disjoint (W : Set V) D :=
    hD_disj.symm.mono_left (hWC.trans Set.sdiff_subset)
  have hW_disj_P : Disjoint (W : Set V) P := hW_disj_D.mono_right hvalid.1
  rcases hW_cond with ⟨hkW, rfl⟩ | ⟨hWeq, rfl⟩
  · let R_P : Finset V := R.filter (· ∈ P)
    let R_W : Finset V := R.filter (· ∈ W)
    have hR_eq : R = R_P ∪ R_W := by
      ext v; simp only [R_P, R_W, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hvR ↦ ?_, fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1)⟩
      rcases hR (Finset.mem_coe.mpr hvR) with ⟨hvP, _⟩ | hvW
      · exact Or.inl ⟨hvR, hvP⟩
      · exact Or.inr ⟨hvR, hvW⟩
    have hdisj_RP_RW : Disjoint R_P R_W := Finset.disjoint_left.mpr fun v h₁ h₂ ↦
      Set.disjoint_left.mp hW_disj_P (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hRcard : R.card = R_P.card + R_W.card := by
      rw [hR_eq, Finset.card_union_of_disjoint hdisj_RP_RW]
    have hdisj_RP_QS : Disjoint R_P Q_S := Finset.disjoint_left.mpr fun v h₁ h₂ ↦ by
      rcases hR (Finset.mem_coe.mpr (Finset.mem_filter.mp h₁).1) with ⟨_, hnQ⟩ | hvW
      · exact hnQ (hQ_S_sub (Finset.mem_coe.mpr h₂))
      · exact Set.disjoint_left.mp hW_disj_P hvW (hQP (hQ_S_sub (Finset.mem_coe.mpr h₂)))
    let R_prev : Finset V := R_P ∪ Q_S
    have hR_prev_sub : (R_prev : Set V) ⊆ P := by
      rw [Finset.coe_union]
      exact Set.union_subset (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (hQ_S_sub.trans hQP)
    have hprev_card : S_lt.card + R_prev.card ≤ k := by
      rw [Finset.card_union_of_disjoint hdisj_RP_QS, hQ_S_card]; omega
    obtain ⟨f_lt, hinj_lt, hmap_lt⟩ := hvalid.2 S_lt R_prev
      (fun _ hv ↦ (Finset.mem_filter.mp hv).2) hR_prev_sub hprev_card
    have hU_le_W : S_U.card ≤ (W \ R_W).card := by
      have hcard_sdiff : W.card ≤ (W \ R_W).card + R_W.card := by
        have := Finset.card_sdiff_add_card_inter W R_W
        have hle : (W ∩ R_W).card ≤ R_W.card := Finset.card_le_card Finset.inter_subset_right
        omega
      omega
    obtain ⟨W', hW'_sub, hW'_card⟩ := Finset.exists_subset_card_eq hU_le_W
    let eU : S_U ≃ W' := Finset.equivOfCardEq hW'_card.symm
    let g : V → V := fun v ↦
      if hvlt : v ∈ S_lt then f_lt v
      else if hvV : v ∈ S_V then m v
      else if hvU : v ∈ S_U then (eU ⟨v, hvU⟩ : V)
      else v
    have hg_lt : ∀ v ∈ S_lt, g v = f_lt v ∧ g v ∈ D \ (R_prev : Set V) := fun v hv ↦ by
      have hgv : g v = f_lt v := by simp [g, hv]
      exact ⟨hgv, hgv ▸ (hmap_lt v hv).1⟩
    have hg_V : ∀ v ∈ S_V, g v = m v ∧ g v ∈ Q_S := fun v hv ↦ by
      have hgv : g v = m v := by
        simp [g, Finset.disjoint_left.mp hdisj_lt_VU.symm (Finset.mem_union_left _ hv), hv]
      exact ⟨hgv, hgv ▸ Finset.mem_image_of_mem m hv⟩
    have hg_U : ∀ v (hv : v ∈ S_U),
        g v = (eU ⟨v, hv⟩ : V) ∧ g v ∈ W \ R_W := fun v hv ↦ by
      have hgv : g v = (eU ⟨v, hv⟩ : V) := by
        simp [g, Finset.disjoint_left.mp hdisj_lt_VU.symm (Finset.mem_union_right _ hv),
          Finset.disjoint_left.mp hdisj_V_U.symm hv, hv]
      exact ⟨hgv, hgv ▸ hW'_sub (eU ⟨v, hv⟩).2⟩
    refine ⟨g, fun a ha b hb heq ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : a ∈ S_lt ∨ a ∈ S_V ∨ a ∈ S_U := by simpa [hS_eq, Finset.mem_union] using ha
      have hb' : b ∈ S_lt ∨ b ∈ S_V ∨ b ∈ S_U := by simpa [hS_eq, Finset.mem_union] using hb
      rcases ha' with ha_lt | ha_V | ha_U <;> rcases hb' with hb_lt | hb_V | hb_U
      · exact hinj_lt ha_lt hb_lt (by rw [← (hg_lt a ha_lt).1, ← (hg_lt b hb_lt).1, heq])
      · exact False.elim ((hg_lt a ha_lt).2.2
          (Finset.mem_coe.mpr (Finset.mem_union_right R_P (heq ▸ (hg_V b hb_V).2))))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (heq ▸ (Finset.mem_sdiff.mp (hg_U b hb_U).2).1) (hg_lt a ha_lt).2.1)
      · exact False.elim ((hg_lt b hb_lt).2.2
          (Finset.mem_coe.mpr (Finset.mem_union_right R_P (heq.symm ▸ (hg_V a ha_V).2))))
      · exact hm_inj (Finset.mem_filter.mp ha_V).2 (Finset.mem_filter.mp hb_V).2
          (by rw [← (hg_V a ha_V).1, ← (hg_V b hb_V).1, heq])
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (heq ▸ (Finset.mem_sdiff.mp (hg_U b hb_U).2).1)
          (hvalid.1 (hQP (hQ_S_sub (Finset.mem_coe.mpr (hg_V a ha_V).2)))))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (Finset.mem_sdiff.mp (hg_U a ha_U).2).1 (heq ▸ (hg_lt b hb_lt).2.1))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (Finset.mem_sdiff.mp (hg_U a ha_U).2).1
          (heq ▸ hvalid.1 (hQP (hQ_S_sub (Finset.mem_coe.mpr (hg_V b hb_V).2)))))
      · have heq' : (eU ⟨a, ha_U⟩ : V) = (eU ⟨b, hb_U⟩ : V) := by
          rw [← (hg_U a ha_U).1, ← (hg_U b hb_U).1, heq]
        exact congrArg Subtype.val (eU.injective (Subtype.ext heq'))
    · have ha' : a ∈ S_lt ∨ a ∈ S_V ∨ a ∈ S_U := by simpa [hS_eq, Finset.mem_union] using ha
      rcases ha' with ha_lt | ha_V | ha_U
      · refine ⟨⟨Or.inl (hg_lt a ha_lt).2.1, ?_⟩, ?_⟩
        · intro haR; rw [Finset.mem_coe, hR_eq, Finset.mem_union] at haR
          rcases haR with hRP | hRW
          · exact (hg_lt a ha_lt).2.2 (Finset.mem_coe.mpr (Finset.mem_union_left Q_S hRP))
          · exact Set.disjoint_left.mp hW_disj_D (Finset.mem_filter.mp hRW).2 (hg_lt a ha_lt).2.1
        · rw [(hg_lt a ha_lt).1]; exact (hmap_lt a ha_lt).2
      · have hm := hm_map a (Finset.mem_filter.mp ha_V).2
        refine ⟨⟨Or.inl (hvalid.1 (hQP ((hg_V a ha_V).1 ▸ hm.1))), ?_⟩, ?_⟩
        · intro haR
          rcases hR (Finset.mem_coe.mpr haR) with ⟨_, hnQ⟩ | haW
          · exact hnQ ((hg_V a ha_V).1 ▸ hm.1)
          · exact Set.disjoint_left.mp hW_disj_D haW (hvalid.1 (hQP ((hg_V a ha_V).1 ▸ hm.1)))
        · rw [(hg_V a ha_V).1]; exact hm.2
      · have hmem := Finset.mem_sdiff.mp (hg_U a ha_U).2
        refine ⟨⟨Or.inr hmem.1, ?_⟩, ?_⟩
        · intro haR; rw [Finset.mem_coe, hR_eq, Finset.mem_union] at haR
          rcases haR with haRP | haRW
          · exact Set.disjoint_left.mp hW_disj_P hmem.1 (Finset.mem_filter.mp haRP).2
          · exact hmem.2 haRW
        · have haC : a ∈ C := (Finset.mem_filter.mp ha_U).2.1
          have hgC : g a ∈ C := (hWC hmem.1).1
          by_cases heq : g a = a
          · rw [heq]; exact G.self_mem_closedNeighborSet a
          · exact (G.mem_closedNeighborSet _ _).mpr (Or.inr (hC haC hgC (Ne.symm heq)))
  · have hdisj_R_QS : Disjoint R Q_S := Finset.disjoint_left.mpr fun v hvR hvQ ↦
      (hR (Finset.mem_coe.mpr hvR)).2 (hQ_S_sub (Finset.mem_coe.mpr hvQ))
    let R_prev : Finset V := R ∪ Q_S
    have hR_prev_sub : (R_prev : Set V) ⊆ P := by
      rw [Finset.coe_union]; exact Set.union_subset (hR.trans Set.sdiff_subset) (hQ_S_sub.trans hQP)
    have hprev_card : S_lt.card + R_prev.card ≤ k := by
      rw [Finset.card_union_of_disjoint hdisj_R_QS, hQ_S_card]; omega
    obtain ⟨f_lt, hinj_lt, hmap_lt⟩ := hvalid.2 S_lt R_prev
      (fun _ hv ↦ (Finset.mem_filter.mp hv).2) hR_prev_sub hprev_card
    let g : V → V := fun v ↦
      if hvlt : v ∈ S_lt then f_lt v else if hvV : v ∈ S_V then m v else v
    have hg_lt : ∀ v ∈ S_lt, g v = f_lt v ∧ g v ∈ D \ (R_prev : Set V) := fun v hv ↦ by
      have hgv : g v = f_lt v := by simp [g, hv]
      exact ⟨hgv, hgv ▸ (hmap_lt v hv).1⟩
    have hg_V : ∀ v ∈ S_V, g v = m v ∧ g v ∈ Q_S := fun v hv ↦ by
      have hgv : g v = m v := by
        simp [g, Finset.disjoint_left.mp hdisj_lt_VU.symm (Finset.mem_union_left _ hv), hv]
      exact ⟨hgv, hgv ▸ Finset.mem_image_of_mem m hv⟩
    have hg_U : ∀ v ∈ S_U, g v = v ∧ g v ∈ (W : Set V) := fun v hv ↦ by
      have hgv : g v = v := by
        simp [g, Finset.disjoint_left.mp hdisj_lt_VU.symm (Finset.mem_union_right _ hv),
          Finset.disjoint_left.mp hdisj_V_U.symm hv]
      exact ⟨hgv, by rw [hgv, hWeq]; exact (Finset.mem_filter.mp hv).2⟩
    refine ⟨g, fun a ha b hb heq ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' : a ∈ S_lt ∨ a ∈ S_V ∨ a ∈ S_U := by simpa [hS_eq, Finset.mem_union] using ha
      have hb' : b ∈ S_lt ∨ b ∈ S_V ∨ b ∈ S_U := by simpa [hS_eq, Finset.mem_union] using hb
      rcases ha' with ha_lt | ha_V | ha_U <;> rcases hb' with hb_lt | hb_V | hb_U
      · exact hinj_lt ha_lt hb_lt (by rw [← (hg_lt a ha_lt).1, ← (hg_lt b hb_lt).1, heq])
      · exact False.elim ((hg_lt a ha_lt).2.2
          (Finset.mem_coe.mpr (Finset.mem_union_right R (heq ▸ (hg_V b hb_V).2))))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (heq ▸ (hg_U b hb_U).2) (hg_lt a ha_lt).2.1)
      · exact False.elim ((hg_lt b hb_lt).2.2
          (Finset.mem_coe.mpr (Finset.mem_union_right R (heq.symm ▸ (hg_V a ha_V).2))))
      · exact hm_inj (Finset.mem_filter.mp ha_V).2 (Finset.mem_filter.mp hb_V).2
          (by rw [← (hg_V a ha_V).1, ← (hg_V b hb_V).1, heq])
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (heq ▸ (hg_U b hb_U).2)
          (hvalid.1 (hQP (hQ_S_sub (Finset.mem_coe.mpr (hg_V a ha_V).2)))))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (hg_U a ha_U).2 (heq ▸ (hg_lt b hb_lt).2.1))
      · exact False.elim (Set.disjoint_left.mp hW_disj_D
          (hg_U a ha_U).2
          (heq ▸ hvalid.1 (hQP (hQ_S_sub (Finset.mem_coe.mpr (hg_V b hb_V).2)))))
      · rw [← (hg_U a ha_U).1, ← (hg_U b hb_U).1, heq]
    · have ha' : a ∈ S_lt ∨ a ∈ S_V ∨ a ∈ S_U := by simpa [hS_eq, Finset.mem_union] using ha
      rcases ha' with ha_lt | ha_V | ha_U
      · refine ⟨⟨Or.inl (hg_lt a ha_lt).2.1, ?_⟩, ?_⟩
        · intro haR
          exact (hg_lt a ha_lt).2.2
            (Finset.mem_coe.mpr (Finset.mem_union_left Q_S (Finset.mem_coe.mp haR)))
        · rw [(hg_lt a ha_lt).1]; exact (hmap_lt a ha_lt).2
      · have hm := hm_map a (Finset.mem_filter.mp ha_V).2
        refine ⟨⟨Or.inl (hvalid.1 (hQP ((hg_V a ha_V).1 ▸ hm.1))), ?_⟩, ?_⟩
        · intro haR; exact (hR (Finset.mem_coe.mpr haR)).2 ((hg_V a ha_V).1 ▸ hm.1)
        · rw [(hg_V a ha_V).1]; exact hm.2
      · refine ⟨⟨Or.inr (hg_U a ha_U).2, ?_⟩, ?_⟩
        · intro haR
          exact Set.disjoint_left.mp hW_disj_D (hg_U a ha_U).2 (hvalid.1 (hR haR).1)
        · rw [(hg_U a ha_U).1]; exact G.self_mem_closedNeighborSet a

end CliqueCoverConstruction

/-! ### 5. Concrete Witnesses and Separations -/

section Witnesses

/-- On `cycleGraph 4`, `{0, 1, 2}` is a `3`-defensive dominating set. -/
theorem isKDefensiveDominatingSet_cycleGraph_four_three :
    (cycleGraph 4).IsKDefensiveDominatingSet 3
      (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isKDefensiveDominatingSet_coe_iff_hall (cycleGraph 4) (by decide)]
  intro S hS
  have hadj01 : (cycleGraph 4).Adj 0 1 := by decide
  have hadj21 : (cycleGraph 4).Adj 2 1 := by decide
  have hadj30 : (cycleGraph 4).Adj 3 0 := by decide
  have hadj32 : (cycleGraph 4).Adj 3 2 := by decide
  by_cases h3 : (3 : Fin 4) ∈ S
  · have h02 : ({0, 2} : Finset (Fin 4)) ⊆
        (cycleGraph 4).finsetClosedNeighborFinset S ∩ {0, 1, 2} := by
      intro x hx
      rw [Finset.mem_inter, (mem_finsetClosedNeighborFinset _ _ _)]
      refine ⟨Or.inr ⟨3, h3, ?_⟩, by fin_cases x <;> simp at hx ⊢⟩
      fin_cases x <;> simp at hx <;> [exact hadj30; exact hadj32]
    by_cases h1 : (1 : Fin 4) ∈ (cycleGraph 4).finsetClosedNeighborFinset S
    · have h012 : ({0, 1, 2} : Finset (Fin 4)) ⊆
          (cycleGraph 4).finsetClosedNeighborFinset S ∩ {0, 1, 2} := by
        intro x hx; fin_cases x
        · exact h02 (by decide)
        · exact Finset.mem_inter.mpr ⟨h1, by decide⟩
        · exact h02 (by decide)
        · simp at hx
      exact hS.trans ((by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans
        (Finset.card_le_card h012))
    · have hSsub : S ⊆ {3} := by
        intro x hx; fin_cases x
        · exact False.elim
            (h1 ((mem_finsetClosedNeighborFinset _ _ _).mpr (Or.inr ⟨0, hx, hadj01⟩)))
        · exact False.elim (h1 ((mem_finsetClosedNeighborFinset _ _ _).mpr (Or.inl hx)))
        · exact False.elim
            (h1 ((mem_finsetClosedNeighborFinset _ _ _).mpr (Or.inr ⟨2, hx, hadj21⟩)))
        · simp
      exact (Finset.card_le_card hSsub).trans ((by decide : ({3} : Finset (Fin 4)).card ≤
        ({0, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card h02))
  · have hSsub : S ⊆ (cycleGraph 4).finsetClosedNeighborFinset S ∩ {0, 1, 2} := fun x hx ↦
      Finset.mem_inter.mpr ⟨(mem_finsetClosedNeighborFinset _ _ _).mpr (Or.inl hx),
        by fin_cases x <;> simp_all⟩
    exact Finset.card_le_card hSsub

/-- On `cycleGraph 4`, `{0, 1}` is **not** a `3`-defensive dominating set. -/
theorem not_isKDefensiveDominatingSet_cycleGraph_four_two :
    ¬ (cycleGraph 4).IsKDefensiveDominatingSet 3
      (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
  intro h
  have hle := h.encard_ge (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; decide)
  have hcard : (({0, 1} : Finset (Fin 4)) : Set (Fin 4)).encard = 2 := by
    rw [Set.encard_coe_eq_coe_finsetCard]; decide
  rw [hcard] at hle
  exact absurd hle (by decide)

/-- Exact evaluation: `(cycleGraph 4).kDefDomNumber 3 = 3`. -/
theorem kDefDomNumber_cycleGraph_four_three : (cycleGraph 4).kDefDomNumber 3 = 3 := by
  refine le_antisymm ?_ ((cycleGraph 4).le_kDefDomNumber_of_le_card (by decide))
  exact ((cycleGraph 4).kDefDomNumber_le_of_isKDefensiveDominatingSet
    isKDefensiveDominatingSet_cycleGraph_four_three).trans_eq (by decide)

/-- Separation witness for disconnected `G.square`-connected preprocessing on `K₁ ⊕ K₃`
(`Fin 1 ⊕ Fin 3`): `D = range Sum.inr` defends every `G.square`-connected `2`-attack, yet `D` is
not a `2`-defensive dominating set (attack `{Sum.inl 0, Sum.inr 0}` fails). -/
theorem exists_square_connected_exact_vs_kDefDom_fin_four :
    let G : SimpleGraph (Fin 1 ⊕ Fin 3) := (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 3))
    let D : Set (Fin 1 ⊕ Fin 3) := Set.range Sum.inr
    (∀ A : Finset (Fin 1 ⊕ Fin 3), A.card = 2 →
      (G.square.induce (A : Set (Fin 1 ⊕ Fin 3))).Connected → G.Defends D (A : Set (Fin 1 ⊕ Fin 3)))
    ∧ ¬ G.IsKDefensiveDominatingSet 2 D := by
  intro G D
  refine ⟨fun A hA hconn ↦ Defends.subset_self fun x hx ↦ ?_, fun hD ↦ ?_⟩
  · rcases x with u | v
    · obtain ⟨y, hyA, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) (Sum.inl u)
      have hreach : (G.square.induce (A : Set (Fin 1 ⊕ Fin 3))).Reachable
          ⟨Sum.inl u, hx⟩ ⟨y, hyA⟩ := hconn.preconnected _ _
      have hreachSq : G.square.Reachable (Sum.inl u) y :=
        hreach.map (Embedding.induce (A : Set (Fin 1 ⊕ Fin 3))).toHom
      rcases G.square_reachable_iff.mp hreachSq with ⟨w⟩
      exfalso
      cases w with
      | nil => exact hyne rfl
      | @cons _ b _ hab _ =>
        cases b with
        | inl u' => exact hab (Subsingleton.elim u u')
        | inr v' => simp [G] at hab
    · exact Set.mem_range_self v
  · have hdom : G.IsDominatingSet D :=
      hD.isDominatingSet (by decide)
        (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; decide)
    obtain ⟨d, hdD, hadj⟩ := (isDominatingSet_iff G D).mp hdom (Sum.inl 0) (by simp [D])
    rcases hdD with ⟨v, rfl⟩
    simp [G] at hadj

end Witnesses
end SimpleGraph
