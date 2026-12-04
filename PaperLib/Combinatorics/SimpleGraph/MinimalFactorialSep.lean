module

public import PaperLib.Combinatorics.SimpleGraph.HereditarySpeedCounting
import Mathlib.Tactic.Linarith

/-!
# Mutual Separation of the Nine Minimal Factorial Graph Families

This module proves that for any two distinct `k₁ ≠ k₂ : MinimalFactorialKind`, the canonical
generator `minimalFactorialGenerator k₁ 5` on `10` vertices does not belong to
`minimalFactorialFamily k₂`, establishing pairwise incomparability of the nine minimal factorial
families of Alekseev (1997) and Balogh–Bollobás–Weinreich (2000).

## Main results

* `PaperLib.SimpleGraph.not_mem_minimalFactorialFamily_of_ne`: for `k₁ ≠ k₂`,
  `minimalFactorialGenerator k₁ 5` is not a member of `minimalFactorialFamily k₂`.

## References

* V. E. Alekseev, "On Lower Layers of a Lattice of Hereditary Classes of Graphs",
  *Diskret. Anal. Issled. Oper.* **4**:1 (1997), 3–12, `MR1465596`.
* J. Balogh, B. Bollobás, and D. Weinreich, "The Speed of Hereditary Graph Properties",
  *J. Combin. Theory Ser. B* **79**:2 (2000), 131–156, `doi:10.1006/jctb.2000.1952`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-- Decidability of a `Bool`-branched proposition. -/
local instance instDecidableCond (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q] :
    Decidable (cond b P Q) :=
  match b with
  | false => inferInstance
  | true => inferInstance

/-- Decidable adjacency for `canonicalCrossGraph`. -/
local instance instDecidableRelCanonicalCrossGraph (lc rc cm : Bool) (k : ℕ) :
    DecidableRel (canonicalCrossGraph lc rc cm k).Adj := by
  rintro (i | i) (j | j)
  · dsimp [canonicalCrossGraph]; infer_instance
  · dsimp [canonicalCrossGraph]; cases cm <;> infer_instance
  · dsimp [canonicalCrossGraph]; cases cm <;> infer_instance
  · dsimp [canonicalCrossGraph]; infer_instance

/-- Decidable adjacency for `halfGraph`. -/
local instance instDecidableRelHalfGraph (k : ℕ) : DecidableRel (halfGraph k).Adj := by
  rintro (i | i) (j | j) <;> dsimp [halfGraph] <;> infer_instance

/-- Decidable adjacency for `thresholdChainGraph`. -/
local instance instDecidableRelThresholdChainGraph (k : ℕ) :
    DecidableRel (thresholdChainGraph k).Adj := by
  rintro (i | i) (j | j) <;> dsimp [thresholdChainGraph] <;> infer_instance

/-- Decidable adjacency for `coHalfGraph`. -/
local instance instDecidableRelCoHalfGraph (k : ℕ) : DecidableRel (coHalfGraph k).Adj := by
  rintro (i | i) (j | j) <;> dsimp [coHalfGraph] <;> infer_instance

/-- Decidable adjacency for `minimalFactorialGenerator`. -/
local instance instDecidableRelMinimalFactorialGenerator (kind : MinimalFactorialKind) (k : ℕ) :
    DecidableRel (minimalFactorialGenerator kind k).Adj := by
  cases kind <;> dsimp [minimalFactorialGenerator] <;> infer_instance

/-- Mutual separation of the nine minimal factorial families at parameter `5`: for `k₁ ≠ k₂`,
`minimalFactorialGenerator k₁ 5` does not belong to `minimalFactorialFamily k₂`. -/
theorem not_mem_minimalFactorialFamily_of_ne {k₁ k₂ : MinimalFactorialKind} (hne : k₁ ≠ k₂) :
    ¬(minimalFactorialFamily k₂).Mem (minimalFactorialGenerator k₁ 5) := by
  -- Characterize `minimalFactorialFamily k₂` membership by structural properties on `Fin 5 ⊕ Fin 5`
  have hmem_cross : ∀ (lc rc cm : Bool) (G : SimpleGraph (Fin 5 ⊕ Fin 5)) [DecidableRel G.Adj],
      (∀ n H, H ∈ (minimalFactorialFamily k₂).slice n ↔ HasBoundedCrossDegreePartition H lc rc cm) →
      (minimalFactorialFamily k₂).Mem G →
      ∃ side : Fin 5 ⊕ Fin 5 → Bool,
        (∀ u v, u ≠ v → side u = false → side v = false → (G.Adj u v ↔ lc = true)) ∧
        (∀ u v, u ≠ v → side u = true → side v = true → (G.Adj u v ↔ rc = true)) ∧
        (∀ u, (Finset.univ.filter fun v ↦
          side v = !side u ∧ cond cm (¬G.Adj u v) (G.Adj u v)).card ≤ 1) := by
    intro lc rc cm G hdec hslice ⟨n, H, hH, ⟨iso⟩⟩
    obtain ⟨side, h0, h1, hdeg⟩ := (hslice n H).mp hH
    refine ⟨fun u ↦ side (iso u),
      fun u v huv hu hv ↦ iso.map_adj_iff.symm.trans (h0 _ _ (iso.injective.ne huv) hu hv),
      fun u v huv hu hv ↦ iso.map_adj_iff.symm.trans (h1 _ _ (iso.injective.ne huv) hu hv),
      fun u ↦ ?_⟩
    classical
    refine (Finset.card_le_card_of_injOn iso (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ iso.injective h)).trans (hdeg (iso u))
    obtain ⟨_, hside, hcond⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside,
      by cases cm <;> simpa [iso.map_adj_iff] using hcond⟩
  -- Helper: any bipartite graph (`K_3`-free) has no triangle
  have hno_tri_of_bip : ∀ {V : Type} {G : SimpleGraph V}
      (side : V → Bool), (∀ u v, u ≠ v → side u = false → side v = false → ¬G.Adj u v) →
      (∀ u v, u ≠ v → side u = true → side v = true → ¬G.Adj u v) →
      ∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj a c := by
    intro V G side h0 h1 a b c hab hbc hac
    cases ha : side a <;> cases hb : side b <;> cases hc : side c
    · exact h0 a b hab.ne ha hb hab
    · exact h0 a b hab.ne ha hb hab
    · exact h0 a c hac.ne ha hc hac
    · exact h1 b c hbc.ne hb hc hbc
    · exact h0 b c hbc.ne hb hc hbc
    · exact h1 a c hac.ne ha hc hac
    · exact h1 a b hab.ne ha hb hab
    · exact h1 a b hab.ne ha hb hab
  -- Helper: any co-bipartite graph (`I_3`-free) has no independent triple
  have hno_ind3_of_cobip : ∀ {V : Type} {G : SimpleGraph V}
      (side : V → Bool), (∀ u v, u ≠ v → side u = false → side v = false → G.Adj u v) →
      (∀ u v, u ≠ v → side u = true → side v = true → G.Adj u v) →
      ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → ¬G.Adj a b → ¬G.Adj b c → G.Adj a c := by
    intro V G side h0 h1 a b c hab hbc hac h1' h2'
    cases ha : side a <;> cases hb : side b <;> cases hc : side c
    · exact (h1' (h0 a b hab ha hb)).elim
    · exact (h1' (h0 a b hab ha hb)).elim
    · exact h0 a c hac ha hc
    · exact (h2' (h1 b c hbc hb hc)).elim
    · exact (h2' (h0 b c hbc hb hc)).elim
    · exact h1 a c hac ha hc
    · exact (h1' (h1 a b hab ha hb)).elim
    · exact (h1' (h1 a b hab ha hb)).elim
  -- Helper: split graph + 3-edge matching + K_3-free is impossible
  have hno_bip_split : ∀ {V : Type} [DecidableEq V] {G : SimpleGraph V}
      (side : V → Bool), (∀ u v, u ≠ v → side u = true → side v = true → ¬G.Adj u v) →
      (∀ u v, u ≠ v → side u = false → side v = false → G.Adj u v) →
      (∀ a b c : V, G.Adj a b → G.Adj b c → ¬G.Adj a c) →
      ∀ x₁ y₁ x₂ y₂ x₃ y₃ : V,
        G.Adj x₁ y₁ → G.Adj x₂ y₂ → G.Adj x₃ y₃ →
        ({x₁, y₁, x₂, y₂, x₃, y₃} : Finset V).card = 6 → False := by
    intro V _ G side hI hQ hnotri x₁ y₁ x₂ y₂ x₃ y₃ h1 h2 h3 hcard6
    have hexQ : ∀ a b : V, G.Adj a b → side a = false ∨ side b = false := fun a b hab ↦ by
      by_contra h; push Not at h
      exact hI a b hab.ne (Bool.eq_true_of_not_eq_false h.1) (Bool.eq_true_of_not_eq_false h.2) hab
    let vec : Fin 6 → V := ![x₁, y₁, x₂, y₂, x₃, y₃]
    have himg : Finset.univ.image vec = {x₁, y₁, x₂, y₂, x₃, y₃} := by
      ext z; simp [vec, Fin.exists_fin_succ, eq_comm]
    have hinj : Set.InjOn vec (Finset.univ : Finset (Fin 6)) :=
      Finset.card_image_iff.mp (by rw [himg, hcard6, Finset.card_univ, Fintype.card_fin])
    have hne_vec : ∀ i j : Fin 6, i ≠ j → vec i ≠ vec j := fun i j hij h ↦
      hij (hinj (Finset.mem_univ i) (Finset.mem_univ j) h)
    have hx1x2 : x₁ ≠ x₂ := hne_vec 0 2 (by decide)
    have hx1y2 : x₁ ≠ y₂ := hne_vec 0 3 (by decide)
    have hx1x3 : x₁ ≠ x₃ := hne_vec 0 4 (by decide)
    have hx1y3 : x₁ ≠ y₃ := hne_vec 0 5 (by decide)
    have hy1x2 : y₁ ≠ x₂ := hne_vec 1 2 (by decide)
    have hy1y2 : y₁ ≠ y₂ := hne_vec 1 3 (by decide)
    have hy1x3 : y₁ ≠ x₃ := hne_vec 1 4 (by decide)
    have hy1y3 : y₁ ≠ y₃ := hne_vec 1 5 (by decide)
    have hx2x3 : x₂ ≠ x₃ := hne_vec 2 4 (by decide)
    have hx2y3 : x₂ ≠ y₃ := hne_vec 2 5 (by decide)
    have hy2x3 : y₂ ≠ x₃ := hne_vec 3 4 (by decide)
    have hy2y3 : y₂ ≠ y₃ := hne_vec 3 5 (by decide)
    let s1 := if side x₁ = false then x₁ else y₁
    let s2 := if side x₂ = false then x₂ else y₂
    let s3 := if side x₃ = false then x₃ else y₃
    have hs1 : side s1 = false := by
      dsimp [s1]; split_ifs with h
      · exact h
      · exact (hexQ x₁ y₁ h1).resolve_left h
    have hs2 : side s2 = false := by
      dsimp [s2]; split_ifs with h
      · exact h
      · exact (hexQ x₂ y₂ h2).resolve_left h
    have hs3 : side s3 = false := by
      dsimp [s3]; split_ifs with h
      · exact h
      · exact (hexQ x₃ y₃ h3).resolve_left h
    have hne12 : s1 ≠ s2 := by dsimp [s1, s2]; split_ifs <;> assumption
    have hne23 : s2 ≠ s3 := by dsimp [s2, s3]; split_ifs <;> assumption
    have hne13 : s1 ≠ s3 := by dsimp [s1, s3]; split_ifs <;> assumption
    exact hnotri s1 s2 s3 (hQ s1 s2 hne12 hs1 hs2) (hQ s2 s3 hne23 hs2 hs3) (hQ s1 s3 hne13 hs1 hs3)
  -- Helper: `2 K_2`-freeness of `halfGraph k` (and `coHalfGraph k` via complement)
  have hno_2K2_half : ∀ (k : ℕ) (a b c d : Fin k ⊕ Fin k),
      (halfGraph k).Adj a b → (halfGraph k).Adj c d →
      ¬(halfGraph k).Adj a c → ¬(halfGraph k).Adj a d →
      ¬(halfGraph k).Adj b c → ¬(halfGraph k).Adj b d → False := by
    intro k a b c d hab hcd hac had hbc hbd
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
      simp at hab hcd hac had hbc hbd <;> omega
  -- Helper: `P_4`-freeness of `thresholdChainGraph k`
  have hno_P4_thresh : ∀ (k : ℕ) (a b c d : Fin k ⊕ Fin k),
      (thresholdChainGraph k).Adj a b → (thresholdChainGraph k).Adj b c →
      (thresholdChainGraph k).Adj c d → ¬(thresholdChainGraph k).Adj a c →
      ¬(thresholdChainGraph k).Adj a d → ¬(thresholdChainGraph k).Adj b d → False := by
    intro k a b c d hab hbc hcd hac had hbd
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
      simp at hab hbc hcd hac had hbd <;> omega
  -- Helper: `coHalfGraph k` has no `2 K_2` in its complement (i.e. no induced `C_4`)
  have hno_C4_coHalf : ∀ (k : ℕ) (a b c d : Fin k ⊕ Fin k),
      a ≠ b → c ≠ d → a ≠ c → b ≠ d →
      ¬(coHalfGraph k).Adj a b → ¬(coHalfGraph k).Adj c d →
      (coHalfGraph k).Adj a c → (coHalfGraph k).Adj a d →
      (coHalfGraph k).Adj b c → (coHalfGraph k).Adj b d → False := by
    intro k a b c d hab_ne hcd_ne hac_ne hbd_ne hab hcd hac had hbc hbd
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rcases d with d | d <;>
      simp at hab hcd hac had hbc hbd hab_ne hcd_ne hac_ne hbd_ne <;> omega
  -- Extract embedding into `halfGraph`/`thresholdChainGraph`/`coHalfGraph` from `.Mem`
  have hmem_chain : ∀ {G : SimpleGraph (Fin 5 ⊕ Fin 5)},
      (∀ (T : ∀ k : ℕ, SimpleGraph (Fin k ⊕ Fin k)),
        (∀ n H, H ∈ (minimalFactorialFamily k₂).slice n ↔
          ∃ (m : ℕ) (K : SimpleGraph (Fin m)),
            (∃ k, Nonempty (K ↪g T k)) ∧ Nonempty (H ↪g K)) →
        (minimalFactorialFamily k₂).Mem G → ∃ k, Nonempty (G ↪g T k)) := by
    intro G T hslice ⟨n, H, hH, ⟨iso⟩⟩
    obtain ⟨m, K, ⟨k, ⟨e1⟩⟩, ⟨e2⟩⟩ := (hslice n H).mp hH
    exact ⟨k, ⟨(iso.toEmbedding.trans e2).trans e1⟩⟩
  -- Helper for split partition degree bound on `Fin 5 ⊕ Fin 5`
  have hsplit_overlap : ∀ (G : SimpleGraph (Fin 5 ⊕ Fin 5))
      (hLcl : ∀ i j : Fin 5, i ≠ j → G.Adj (Sum.inl i) (Sum.inl j))
      (hRind : ∀ i j : Fin 5, ¬G.Adj (Sum.inr i) (Sum.inr j))
      (side : Fin 5 ⊕ Fin 5 → Bool)
      (hQ : ∀ u v, u ≠ v → side u = false → side v = false → G.Adj u v)
      (hI : ∀ u v, u ≠ v → side u = true → side v = true → ¬G.Adj u v),
      4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card ∧
      4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card := by
    intro G hLcl hRind side hQ hI
    have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        by_contra hij
        exact hI _ _ (fun h ↦ hij (Sum.inl.inj h)) (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp hj).2 (hLcl i j hij)
    have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        by_contra hij
        exact hRind i j (hQ _ _ (fun h ↦ hij (Sum.inr.inj h)) (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp hj).2)
    have hsumL : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
        (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases side (Sum.inl i) <;> simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro i h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; cases b
    have hsumR : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
        (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
      rw [← Finset.card_union_of_disjoint]
      · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases side (Sum.inr j) <;> simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro j h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        rw [a] at b; cases b
    omega
  -- Dispatch all 9 × 9 cases cleanly
  intro hmem
  cases k₂
  · -- `k₂ = .matchingBipartite`: `K_3`-free, max degree `≤ 1`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross false false false _ (fun _ _ ↦ Iff.rfl) hmem
    have h0' : ∀ u v, u ≠ v → side u = false → side v = false →
        ¬(minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv h ↦ by
      have h' := (h0 u v huv hu hv).mp h; cases h'
    have h1' : ∀ u v, u ≠ v → side u = true → side v = true →
        ¬(minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv h ↦ by
      have h' := (h1 u v huv hu hv).mp h; cases h'
    have hdeg1 : ∀ u : Fin 5 ⊕ Fin 5,
        (Finset.univ.filter fun v ↦ (minimalFactorialGenerator k₁ 5).Adj u v).card ≤ 1 := fun u ↦ by
      refine (Finset.card_le_card fun v hv ↦ ?_).trans (hdeg u)
      have hadj := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hadj⟩
      cases hu : side u <;> cases hv' : side v
      · exact (h0' u v hadj.ne hu hv' hadj).elim
      · rfl
      · rfl
      · exact (h1' u v hadj.ne hu hv' hadj).elim
    cases k₁
    · exact hne rfl
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
    · have h4 : ({Sum.inr 1, Sum.inr 2} : Finset (Fin 5 ⊕ Fin 5)) ⊆
          Finset.univ.filter fun v ↦
            (minimalFactorialGenerator .coMatchingBipartite 5).Adj (Sum.inl 0) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have := (Finset.card_le_card h4).trans (hdeg1 (Sum.inl 0)); simp at this
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
    · have h2 : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5)) ⊆
          Finset.univ.filter fun v ↦
            (minimalFactorialGenerator .chainBipartite 5).Adj (Sum.inl 0) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      have := (Finset.card_le_card h2).trans (hdeg1 (Sum.inl 0)); simp at this
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
        (by decide) (by decide) (by decide)
  · -- `k₂ = .matchingSplit`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross true false false _ (fun _ _ ↦ Iff.rfl) hmem
    have hQ : ∀ u v, u ≠ v → side u = false → side v = false →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h0 u v huv hu hv).mpr rfl
    have hI : ∀ u v, u ≠ v → side u = true → side v = true →
        ¬(minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv h ↦ by
      have := (h1 u v huv hu hv).mp h; cases this
    cases k₁
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 1) (Sum.inr 1) (Sum.inl 2) (Sum.inr 2)
        (by decide) (by decide) (by decide) (by decide)
    · exact hne rfl
    · -- `matchingCobipartite` has no `I_3`, while `matchingCobipartite` has two cliques
      -- of size 5 with matching cross-edges
      -- just use complement of `hno_bip_split`!
      have hQ1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj ↦ by
          by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            (by simp [hij])
      have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
        Finset.card_le_one.mpr fun i hi j hj ↦ by
          by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
            (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            (by simp [hij])
      -- At least 4 in `inl` have `side = false` and at least 4 in `inr` have `side = false` →
      -- clique!
      -- So some `inl i` and `inr j` (`i ≠ j`) BOTH have `side = false`, contradicting non-adj!
      have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      obtain ⟨i, hi⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) =
          false).card)
      obtain ⟨j, hj, hij⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) =
          false).card) i
      have hadj := hQ (Sum.inl i) (Sum.inr j) (by simp)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact hij.symm hadj
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 1) (Sum.inr 2) (Sum.inl 2) (Sum.inr 0)
        (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨hL4, hR4⟩ :=
      hsplit_overlap _ (fun i j hij ↦ by simp [hij])
        (fun i j ↦ by simp) side hQ hI
      obtain ⟨i, hi⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) =
          false).card)
      let R' := (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).erase i
      have hR'3 : 3 ≤ R'.card := by
        dsimp only [R']
        by_cases h : i ∈ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
      have hsub : R'.image Sum.inr ⊆ Finset.univ.filter fun v ↦
          side v = !side (Sum.inl i) ∧
            (minimalFactorialGenerator .coMatchingSplit 5).Adj (Sum.inl i) v := by
        intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2]
        · exact (Finset.ne_of_mem_erase hj).symm
      have hcard := (Finset.card_le_card hsub).trans (hdeg (Sum.inl i))
      rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard; omega
    · -- `coMatchingCobipartite`: both `inl` and `inr` are cliques → ≥ 4 of each in `side = false`,
      -- pick `i` in BOTH `inl` and `inr` with `side = false` → non-adjacent (`i = i`),
      -- contradiction!
      have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hinter : ((Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∩
          (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)).Nonempty := by
        rw [← Finset.card_pos]
        have hu := Finset.card_union_add_card_inter
          (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false)
          (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)
        have hle : ((Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)).card ≤ 5 :=
          (Finset.card_le_univ _).trans_eq (by simp)
        omega
      obtain ⟨i, hi⟩ := hinter
      have hadj := hQ (Sum.inl i) (Sum.inr i) (by simp)
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
      exact hadj rfl
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 1) (Sum.inr 1) (Sum.inl 2) (Sum.inr 2)
        (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨hL4, hR4⟩ :=
      hsplit_overlap _ (fun i j hij ↦ by simp [hij])
        (fun i j ↦ by simp) side hQ hI
      have h01 : side (Sum.inl 0) = false ∨ side (Sum.inl 1) = false := by
        by_contra h; push Not at h
        have hsub : ({0,
          1} : Finset (Fin 5)) ⊆ Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this; omega
      have hgo : ∀ i : Fin 5, i.1 ≤ 1 → side (Sum.inl i) = false → False := fun i hi_le hi ↦ by
        let R' := (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).erase 0
        have hR'3 : 3 ≤ R'.card := by
          dsimp only [R']
          by_cases h : (0 : Fin 5) ∈ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        have hsub : R'.image Sum.inr ⊆ Finset.univ.filter fun v ↦
            side v = !side (Sum.inl i) ∧
              (minimalFactorialGenerator .chainThreshold 5).Adj (Sum.inl i) v := by
          intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [hi, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2], ?_⟩
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          change i ≤ j; simp only [Fin.le_def]; have := j.2
          have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun hz ↦ hj0 (Fin.ext hz))
          omega
        have hcard := (Finset.card_le_card hsub).trans (hdeg (Sum.inl i))
        rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard; omega
      rcases h01 with h0' | h1'
      · exact hgo 0 (by decide) h0'
      · exact hgo 1 (by decide) h1'
    · -- `chainCobipartite`: both `inl` and `inr` are cliques → ≥ 4 in `side = false` on each side;
      -- pick `i ≥ 1` on `inl` and `j < i` on `inr`? Specifically `4` in each means `inl 4` or `inl
      -- 3`
      -- and `inr 0` or `inr 1` are in `side = false`, non-adjacent!
      have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have h34 : side (Sum.inl 3) = false ∨ side (Sum.inl 4) = false := by
        by_contra h; push Not at h
        have hsub : ({3,
          4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have h01 : side (Sum.inr 0) = false ∨ side (Sum.inr 1) = false := by
        by_contra h; push Not at h
        have hsub : ({0,
          1} : Finset (Fin 5)) ⊆ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      rcases h34 with h3 | h4 <;> rcases h01 with h0' | h1'
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 3) (Sum.inr 0)) (hQ _ _ (by simp) h3 h0')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 3) (Sum.inr 1)) (hQ _ _ (by simp) h3 h1')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 4) (Sum.inr 0)) (hQ _ _ (by simp) h4 h0')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 4) (Sum.inr 1)) (hQ _ _ (by simp) h4 h1')
  · -- `k₂ = .matchingCobipartite`: `I_3`-free, max cross-degree `≤ 1`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross true true false _ (fun _ _ ↦ Iff.rfl) hmem
    have h0' : ∀ u v, u ≠ v → side u = false → side v = false →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h0 u v huv hu hv).mpr rfl
    have h1' : ∀ u v, u ≠ v → side u = true → side v = true →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h1 u v huv hu hv).mpr rfl
    cases k₁
    · exact (by decide : ¬(canonicalCrossGraph false false false 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false false 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hne rfl
    · exact (by decide : ¬(canonicalCrossGraph false false true 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false true 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · -- `coMatchingCobipartite` has a vertex of degree 8, whereas in `matchingCobipartite`
      -- every vertex has degree ≤ |same side| - 1 + 1 = |same side|! On 10 verts, both sides have
      -- size ≥ 1
      -- since `coMatchingCobipartite` has non-edges, wait: `inl i` and `inr i` are non-adjacent, so
      -- they
      -- MUST be on OPPOSITE sides! Thus `|side=false| = 5, |side=true| = 5`, so max degree ≤ 5,
      -- contradicting deg(inl 0) = 8!
      have hopp : ∀ i : Fin 5, side (Sum.inr i) = !side (Sum.inl i) := fun i ↦ by
        cases h1i : side (Sum.inl i) <;> cases h2i : side (Sum.inr i)
        · exact ((fun h ↦ h rfl : ¬(canonicalCrossGraph true true true 5).Adj (Sum.inl i)
            (Sum.inr i)) (h0' _ _ (by simp) h1i h2i)).elim
        · rfl
        · rfl
        · exact ((fun h ↦ h rfl : ¬(canonicalCrossGraph true true true 5).Adj (Sum.inl i)
            (Sum.inr i)) (h1' _ _ (by simp) h1i h2i)).elim
      have hcard_opp : 4 ≤ (Finset.univ.filter fun v : Fin 5 ⊕ Fin 5 ↦
          side v = !side (Sum.inl 0) ∧
          cond false (¬(canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)
            ((canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)).card := by
        let f : Fin 4 → Fin 5 ⊕ Fin 5 := fun j ↦
          if side (Sum.inl j.succ) = !side (Sum.inl 0) then Sum.inl j.succ else Sum.inr j.succ
        have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
          dsimp only [f] at h
          split_ifs at h <;> first
            | exact Fin.succ_injective 4 (Sum.inl.inj h)
            | exact Fin.succ_injective 4 (Sum.inr.inj h)
        have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun v ↦
            side v = !side (Sum.inl 0) ∧
              cond false (¬(canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)
                ((canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v) := by
          intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [f]; split_ifs with h
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ⟨(Fin.succ_ne_zero j).symm, rfl⟩⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Fin.succ_ne_zero j).symm⟩
            rw [hopp j.succ]
            cases h0s : side (Sum.inl 0) <;> cases hjs : side (Sum.inl j.succ) <;>
              simp only [h0s, hjs, Bool.not_true, Bool.not_false] at h ⊢
            · exact (h trivial).elim
            · exact (h trivial).elim
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have h1_le : (Finset.univ.filter fun v : Fin 5 ⊕ Fin 5 ↦
          side v = !side (Sum.inl 0) ∧
          cond false (¬(canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)
            ((canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)).card ≤ 1 := by
        have h0d := hdeg (Sum.inl 0)
        rwa [show (Finset.univ.filter fun v : Fin 5 ⊕ Fin 5 ↦
            side v = !side (Sum.inl 0) ∧
            cond false (¬(canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)
              ((canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v)) =
            (Finset.univ.filter fun v : Fin 5 ⊕ Fin 5 ↦
              side v = !side (Sum.inl 0) ∧
              (canonicalCrossGraph true true true 5).Adj (Sum.inl 0) v) from by ext v; simp]
      omega
    · exact (by decide : ¬(halfGraph 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(thresholdChainGraph 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · -- `chainCobipartite`: `inl 4` is non-adj to `inr 0, 1, 2, 3`, so `inr 0, 1, 2, 3` all lie on
      -- `!side (inl 4)`. Similarly `inl 0` is adjacent to ALL `inr 0, 1, 2, 3` — if `side (inl 0) =
      -- side (inl 4)`,
      -- then `inl 0` has 4 cross-neighbors (`> 1`); else `side (inl 0) = !side (inl 4)`, wait: `inl
      -- 4` is
      -- adjacent to `inl 0, 1, 2, 3`! If `side (inl 0) ≠ side (inl 4)`, then `inl 0` has the same
      -- side as
      -- `inr 0..3`, while `inl 4` has opposite side — wait: `inl 3` is ALSO non-adj to `inr 0, 1,
      -- 2`, so
      -- `side (inl 3) = side (inl 4)`! And `inl 2` non-adj to `inr 0, 1`, so `side (inl 2) = side
      -- (inl 4)`!
      -- Then `inl 2` is adjacent to `inr 2, 3` (2 cross-neighbors `> 1`)!
      have hopp4 : ∀ j : Fin 4, side (Sum.inr j.castSucc) = !side (Sum.inl 4) := fun j ↦ by
        have hn : ¬(coHalfGraph 5).Adj (Sum.inl 4) (Sum.inr j.castSucc) := by
          change ¬(4 ≤ j.1); have := j.2; omega
        cases ha : side (Sum.inl 4) <;> cases hb : side (Sum.inr j.castSucc)
        · exact (hn (h0' _ _ (by simp) ha hb)).elim
        · rfl
        · rfl
        · exact (hn (h1' _ _ (by simp) ha hb)).elim
      have h2eq4 : side (Sum.inl 2) = side (Sum.inl 4) := by
        have h0opp : side (Sum.inr 0) = !side (Sum.inl 4) := hopp4 0
        have hn : ¬(coHalfGraph 5).Adj (Sum.inl 2) (Sum.inr 0) := by decide
        cases ha : side (Sum.inl 2) <;> cases hb : side (Sum.inl 4)
        · rfl
        · rw [hb, Bool.not_true] at h0opp
          exact (hn (h0' _ _ (by simp) ha h0opp)).elim
        · rw [hb, Bool.not_false] at h0opp
          exact (hn (h1' _ _ (by simp) ha h0opp)).elim
        · rfl
      have hsub : ({Sum.inr 2, Sum.inr 3} : Finset (Fin 5 ⊕ Fin 5)) ⊆ Finset.univ.filter fun v ↦
          side v = !side (Sum.inl 2) ∧ (coHalfGraph 5).Adj (Sum.inl 2) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h2eq4]; exact hopp4 2, by decide⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h2eq4]; exact hopp4 3, by decide⟩
      have := (Finset.card_le_card hsub).trans (hdeg (Sum.inl 2)); simp at this
  · -- `k₂ = .coMatchingBipartite`: `K_3`-free, max cross-non-degree `≤ 1`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross false false true _ (fun _ _ ↦ Iff.rfl) hmem
    cases k₁
    · -- `matchingBipartite`: `5` disjoint edges, each edge puts 1 vertex on each side
      -- `inl 0` has degree 1, hence 4 cross-non-neighbors (`> 1`)!
      have hopp : ∀ i : Fin 5, side (Sum.inr i) = !side (Sum.inl i) := fun i ↦ by
        have ha : (canonicalCrossGraph false false false 5).Adj (Sum.inl i) (Sum.inr i) := rfl
        cases h1i : side (Sum.inl i) <;> cases h2i : side (Sum.inr i)
        · exact (Bool.false_ne_true ((h0 _ _ (by simp) h1i h2i).mp ha)).elim
        · rfl
        · rfl
        · exact (Bool.false_ne_true ((h1 _ _ (by simp) h1i h2i).mp ha)).elim
      let f : Fin 4 → Fin 5 ⊕ Fin 5 := fun j ↦
        if side (Sum.inl j.succ) = !side (Sum.inl 0) then Sum.inl j.succ else Sum.inr j.succ
      have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
        dsimp only [f] at h
        split_ifs at h <;> first
          | exact Fin.succ_injective 4 (Sum.inl.inj h)
          | exact Fin.succ_injective 4 (Sum.inr.inj h)
      have hsub : Finset.univ.image f ⊆ Finset.univ.filter fun v ↦
          side v = !side (Sum.inl 0) ∧
            ¬(canonicalCrossGraph false false false 5).Adj (Sum.inl 0) v := by
        intro v hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        dsimp only [f]; split_ifs with h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simp⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            by simp [(Fin.succ_ne_zero j).symm]⟩
          rw [hopp j.succ]
          cases h0s : side (Sum.inl 0) <;> cases hjs : side (Sum.inl j.succ) <;>
            simp only [h0s, hjs, Bool.not_true, Bool.not_false] at h ⊢
          · exact (h trivial).elim
          · exact (h trivial).elim
      have := (Finset.card_le_card hsub).trans (hdeg (Sum.inl 0))
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at this
      omega
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hne rfl
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · -- `halfGraph 5`: connected bipartite (`inl 0` adj to all `inr j`), so all `inr j`
      -- are on `!side (inl 0)`
      -- and `inl 4` adj to `inr 4`, so `side (inl 4) = side (inl 0)` → `inl 4` misses `inr 0, 1`
      -- (`> 1`)!
      have hopp0 : ∀ j : Fin 5, side (Sum.inr j) = !side (Sum.inl 0) := fun j ↦ by
        have ha : (halfGraph 5).Adj (Sum.inl 0) (Sum.inr j) := Fin.zero_le j
        cases h1' : side (Sum.inl 0) <;> cases h2' : side (Sum.inr j)
        · exact (Bool.false_ne_true ((h0 _ _ (by simp) h1' h2').mp ha)).elim
        · rfl
        · rfl
        · exact (Bool.false_ne_true ((h1 _ _ (by simp) h1' h2').mp ha)).elim
      have h4eq0 : side (Sum.inl 4) = side (Sum.inl 0) := by
        have ha : (halfGraph 5).Adj (Sum.inl 4) (Sum.inr 4) := le_rfl
        have h4r := hopp0 4
        cases h1' : side (Sum.inl 4) <;> cases h2' : side (Sum.inl 0)
        · rfl
        · rw [h2', Bool.not_true] at h4r
          exact (Bool.false_ne_true ((h0 _ _ (by simp) h1' h4r).mp ha)).elim
        · rw [h2', Bool.not_false] at h4r
          exact (Bool.false_ne_true ((h1 _ _ (by simp) h1' h4r).mp ha)).elim
        · rfl
      have hsub : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5)) ⊆ Finset.univ.filter fun v ↦
          side v = !side (Sum.inl 4) ∧ ¬(halfGraph 5).Adj (Sum.inl 4) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h4eq0]; exact hopp0 0, by decide⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h4eq0]; exact hopp0 1, by decide⟩
      have := (Finset.card_le_card hsub).trans (hdeg (Sum.inl 4)); simp at this
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hno_tri_of_bip side
        (fun u v huv hu hv h ↦ by have h' := (h0 u v huv hu hv).mp h; cases h')
        (fun u v huv hu hv h ↦ by have h' := (h1 u v huv hu hv).mp h; cases h')
        (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
  · -- `k₂ = .coMatchingSplit`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross true false true _ (fun _ _ ↦ Iff.rfl) hmem
    have hQ : ∀ u v, u ≠ v → side u = false → side v = false →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h0 u v huv hu hv).mpr rfl
    have hI : ∀ u v, u ≠ v → side u = true → side v = true →
        ¬(minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv h ↦ by
      have := (h1 u v huv hu hv).mp h; cases this
    cases k₁
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 1) (Sum.inr 1) (Sum.inl 2) (Sum.inr 2)
        (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨hL4, hR4⟩ :=
      hsplit_overlap _ (fun i j hij ↦ by simp [hij])
        (fun i j ↦ by simp) side hQ hI
      obtain ⟨i, hi⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) =
          false).card)
      let R' := (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).erase i
      have hR'3 : 3 ≤ R'.card := by
        dsimp only [R']
        by_cases h : i ∈ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
      have hsub : R'.image Sum.inr ⊆ Finset.univ.filter fun v ↦
          side v = !side (Sum.inl i) ∧
            ¬(minimalFactorialGenerator .matchingSplit 5).Adj (Sum.inl i) v := by
        intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [(Finset.mem_filter.mp hi).2,
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2],
          (Finset.ne_of_mem_erase hj).symm⟩
      have hcard := (Finset.card_le_card hsub).trans (hdeg (Sum.inl i))
      rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard; omega
    · -- `matchingCobipartite`: same 4-vs-4 argument as in `.matchingSplit`
      have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      obtain ⟨i, hi⟩ :=
        Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) =
          false).card)
      obtain ⟨j, hj, hij⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) =
          false).card) i
      exact hij.symm (hQ (Sum.inl i) (Sum.inr j) (by simp)
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 1) (Sum.inl 1) (Sum.inr 2) (Sum.inl 2) (Sum.inr 0)
        (by decide) (by decide) (by decide) (by decide)
    · exact hne rfl
    · have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hinter : ((Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∩
          (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)).Nonempty := by
        rw [← Finset.card_pos]
        have hu := Finset.card_union_add_card_inter
          (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false)
          (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)
        have hle : ((Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false)).card ≤ 5 :=
          (Finset.card_le_univ _).trans_eq (by simp)
        omega
      obtain ⟨i, hi⟩ := hinter
      exact hQ (Sum.inl i) (Sum.inr i) (by simp)
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2 rfl
    · exact hno_bip_split side hI hQ (fun a b c hab hbc hac ↦ by
          rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
            simp at hab hbc hac)
        (Sum.inl 0) (Sum.inr 0) (Sum.inl 1) (Sum.inr 1) (Sum.inl 2) (Sum.inr 2)
        (by decide) (by decide) (by decide) (by decide)
    · obtain ⟨hL4, hR4⟩ :=
      hsplit_overlap _ (fun i j hij ↦ by simp [hij])
        (fun i j ↦ by simp) side hQ hI
      have h34 : side (Sum.inl 3) = false ∨ side (Sum.inl 4) = false := by
        by_contra h; push Not at h
        have hsub : ({3,
          4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hgo : ∀ i : Fin 5, 3 ≤ i.1 → side (Sum.inl i) = false → False := fun i hi_ge hi ↦ by
        let R' := ((Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).erase 4).erase 3
        have hR'2 : 2 ≤ R'.card := by
          dsimp only [R']
          have h1 : 3 ≤ ((Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) =
            true).erase 4).card := by
            by_cases h : (4 : Fin 5) ∈ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true
            · rw [Finset.card_erase_of_mem h]; omega
            · rw [Finset.erase_eq_of_notMem h]; omega
          by_cases h : (3 : Fin 5) ∈ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) =
            true).erase 4
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        have hsub : R'.image Sum.inr ⊆ Finset.univ.filter fun v ↦
            side v = !side (Sum.inl i) ∧
              ¬(minimalFactorialGenerator .chainThreshold 5).Adj (Sum.inl i) v := by
          intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          have hj3 : j ≠ 3 := Finset.ne_of_mem_erase hj
          have hj4 : j ≠ 4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hjR := (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi, hjR], ?_⟩
          change ¬(i ≤ j); simp only [Fin.le_def]; have := j.2
          have hj_lt : j.1 < 3 := by
            by_contra hge; push Not at hge
            have : j.1 = 3 ∨ j.1 = 4 := by omega
            rcases this with h | h
            · exact hj3 (Fin.ext h)
            · exact hj4 (Fin.ext h)
          omega
        have hcard := (Finset.card_le_card hsub).trans (hdeg (Sum.inl i))
        rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard; omega
      rcases h34 with h3 | h4
      · exact hgo 3 (by decide) h3
      · exact hgo 4 (by decide) h4
    · -- `chainCobipartite` vs `coMatchingSplit` (same 4-vs-4 contradiction)
      have hL4 : 4 ≤ (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card := by
        have hL1 : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inl.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have hR4 : 4 ≤ (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card := by
        have hR1 : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun i hi j hj ↦ by
            by_contra hij; exact hI _ _ (fun h ↦ hij (Sum.inr.inj h))
              (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
              (by simp [hij])
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have h34 : side (Sum.inl 3) = false ∨ side (Sum.inl 4) = false := by
        by_contra h; push Not at h
        have hsub : ({3,
          4} : Finset (Fin 5)) ⊆ Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this
        have hsum : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false).card +
            (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = false) ∪
                (Finset.univ.filter fun i : Fin 5 ↦ side (Sum.inl i) = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inl i) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro i ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      have h01 : side (Sum.inr 0) = false ∨ side (Sum.inr 1) = false := by
        by_contra h; push Not at h
        have hsub : ({0,
          1} : Finset (Fin 5)) ⊆ Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h.2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this
        have hsum : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false).card +
            (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true).card = 5 := by
          rw [← Finset.card_union_of_disjoint]
          · have : (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = false) ∪
                (Finset.univ.filter fun j : Fin 5 ↦ side (Sum.inr j) = true) = Finset.univ := by
              ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases side (Sum.inr j) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro j ha hb
            have a := (Finset.mem_filter.mp ha).2; have b :=
              (Finset.mem_filter.mp hb).2; rw [a] at b; cases b
        omega
      rcases h34 with h3 | h4 <;> rcases h01 with h0' | h1'
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 3) (Sum.inr 0)) (hQ _ _ (by simp) h3 h0')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 3) (Sum.inr 1)) (hQ _ _ (by simp) h3 h1')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 4) (Sum.inr 0)) (hQ _ _ (by simp) h4 h0')
      · exact (by decide : ¬(coHalfGraph 5).Adj (Sum.inl 4) (Sum.inr 1)) (hQ _ _ (by simp) h4 h1')
  · -- `k₂ = .coMatchingCobipartite`: `I_3`-free, max non-degree `≤ 1`
    obtain ⟨side, h0, h1, hdeg⟩ := hmem_cross true true true _ (fun _ _ ↦ Iff.rfl) hmem
    have h0' : ∀ u v, u ≠ v → side u = false → side v = false →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h0 u v huv hu hv).mpr rfl
    have h1' : ∀ u v, u ≠ v → side u = true → side v = true →
        (minimalFactorialGenerator k₁ 5).Adj u v := fun u v huv hu hv ↦ (h1 u v huv hu hv).mpr rfl
    have hndeg1 : ∀ u : Fin 5 ⊕ Fin 5,
        (Finset.univ.filter fun v ↦ v ≠ u ∧ ¬(minimalFactorialGenerator k₁ 5).Adj u v).card ≤ 1 :=
          fun u ↦ by
      refine (Finset.card_le_card fun v hv ↦ ?_).trans (hdeg u)
      have ⟨hne', hnadj⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simpa using hnadj⟩
      cases hu : side u <;> cases hv' : side v
      · exact (hnadj (h0' u v hne'.symm hu hv')).elim
      · rfl
      · rfl
      · exact (hnadj (h1' u v hne'.symm hu hv')).elim
    cases k₁
    · exact (by decide : ¬(canonicalCrossGraph false false false 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false false 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · have h2 : ({Sum.inr 1, Sum.inr 2} : Finset (Fin 5 ⊕ Fin 5)) ⊆ Finset.univ.filter fun v ↦
          v ≠ Sum.inl 0 ∧ ¬(canonicalCrossGraph true true false 5).Adj (Sum.inl 0) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide,
          by decide⟩
      have := (Finset.card_le_card h2).trans (hndeg1 (Sum.inl 0)); simp at this
    · exact (by decide : ¬(canonicalCrossGraph false false true 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false true 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hne rfl
    · exact (by decide : ¬(halfGraph 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (by decide : ¬(thresholdChainGraph 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hno_ind3_of_cobip side h0' h1' (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
          (by decide) (by decide) (by decide) (by decide) (by decide))
    · have h2 : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 5)) ⊆ Finset.univ.filter fun v ↦
          v ≠ Sum.inl 4 ∧ ¬(coHalfGraph 5).Adj (Sum.inl 4) v := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide,
          by decide⟩
      have := (Finset.card_le_card h2).trans (hndeg1 (Sum.inl 4)); simp at this
  · -- `k₂ = .chainBipartite`: `K_3`-free and `2 K_2`-free
    obtain ⟨k, ⟨emb⟩⟩ := hmem_chain halfGraph (fun _ _ ↦ Iff.rfl) hmem
    have hnotri : ∀ a b c : Fin 5 ⊕ Fin 5, (minimalFactorialGenerator k₁ 5).Adj a b →
        (minimalFactorialGenerator k₁ 5).Adj b c → ¬(minimalFactorialGenerator k₁ 5).Adj a c := by
      intro a b c hab hbc hac
      have e1 := emb.map_adj_iff.mpr hab; have e2 := emb.map_adj_iff.mpr hbc; have e3 :=
        emb.map_adj_iff.mpr hac
      rcases ha : emb a with x | x <;> rcases hb : emb b with y | y <;>
        rcases hc : emb c with z | z <;>
        rw [ha] at e1 e3 <;> rw [hb] at e1 e2 <;> rw [hc] at e2 e3 <;>
        first | exact False.elim e1 | exact False.elim e2 | exact False.elim e3
    cases k₁
    · exact hno_2K2_half k (emb (Sum.inl 0)) (emb (Sum.inr 0)) (emb (Sum.inl 1)) (emb (Sum.inr 1))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hno_2K2_half k (emb (Sum.inl 0)) (emb (Sum.inr 1)) (emb (Sum.inl 1)) (emb (Sum.inr 0))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hne rfl
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
    · exact hnotri (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
  · -- `k₂ = .chainThreshold`: `P_4`-free, `2 K_2`-free, `C_4`-free!
    obtain ⟨k, ⟨emb⟩⟩ := hmem_chain thresholdChainGraph (fun _ _ ↦ Iff.rfl) hmem
    have hno2K2 : ∀ a b c d : Fin k ⊕ Fin k, (thresholdChainGraph k).Adj a b →
        (thresholdChainGraph k).Adj c d → ¬(thresholdChainGraph k).Adj a c →
        ¬(thresholdChainGraph k).Adj a d → ¬(thresholdChainGraph k).Adj b c →
        ¬(thresholdChainGraph k).Adj b d → False := by
      intro a b c d hab hcd hac had hbc hbd
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        rcases d with d | d <;>
        simp at hab hcd hac had hbc hbd <;> omega
    have hnoC4 : ∀ a b c d : Fin k ⊕ Fin k, a ≠ c → b ≠ d →
        (thresholdChainGraph k).Adj a b → (thresholdChainGraph k).Adj b c →
        (thresholdChainGraph k).Adj c d → (thresholdChainGraph k).Adj d a →
        ¬(thresholdChainGraph k).Adj a c → ¬(thresholdChainGraph k).Adj b d → False := by
      intro a b c d hac_ne hbd_ne hab hbc hcd hda hac hbd
      rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
        rcases d with d | d <;>
        simp at hab hbc hcd hda hac hbd hac_ne hbd_ne <;> omega
    cases k₁
    · exact hno2K2 (emb (Sum.inl 0)) (emb (Sum.inr 0)) (emb (Sum.inl 1)) (emb (Sum.inr 1))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hno_P4_thresh k (emb (Sum.inr 0)) (emb (Sum.inl 0)) (emb (Sum.inl 1)) (emb (Sum.inr 1))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hnoC4 (emb (Sum.inl 0)) (emb (Sum.inl 1)) (emb (Sum.inr 1)) (emb (Sum.inr 0))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hno2K2 (emb (Sum.inl 0)) (emb (Sum.inr 1)) (emb (Sum.inl 1)) (emb (Sum.inr 0))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hno_P4_thresh k (emb (Sum.inr 1)) (emb (Sum.inl 0)) (emb (Sum.inl 1)) (emb (Sum.inr 0))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hnoC4 (emb (Sum.inl 0)) (emb (Sum.inl 1)) (emb (Sum.inr 0)) (emb (Sum.inr 1))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hno_P4_thresh k (emb (Sum.inl 1)) (emb (Sum.inr 1)) (emb (Sum.inl 0)) (emb (Sum.inr 0))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
    · exact hne rfl
    · exact hno_P4_thresh k (emb (Sum.inl 2)) (emb (Sum.inl 1)) (emb (Sum.inr 1)) (emb (Sum.inr 0))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
  · -- `k₂ = .chainCobipartite`: `I_3`-free and `C_4`-free
    obtain ⟨k, ⟨emb⟩⟩ := hmem_chain coHalfGraph (fun _ _ ↦ Iff.rfl) hmem
    have hnoind3 : ∀ a b c : Fin 5 ⊕ Fin 5, a ≠ b → b ≠ c → a ≠ c →
        ¬(minimalFactorialGenerator k₁ 5).Adj a b → ¬(minimalFactorialGenerator k₁ 5).Adj b c →
        (minimalFactorialGenerator k₁ 5).Adj a c := by
      intro a b c hab hbc hac h1 h2
      by_contra h3
      have e1 := mt emb.map_adj_iff.mp h1; have e2 := mt emb.map_adj_iff.mp h2
      have e3 := mt emb.map_adj_iff.mp h3
      have n1 := emb.injective.ne hab; have n2 := emb.injective.ne hbc; have n3 :=
        emb.injective.ne hac
      rcases ha : emb a with x | x <;> rcases hb : emb b with y | y <;>
        rcases hc : emb c with z | z <;>
        rw [ha] at e1 e3 n1 n3 <;> rw [hb] at e1 e2 n1 n2 <;> rw [hc] at e2 e3 n2 n3 <;>
        first
        | exact e1 (fun h ↦ n1 (congrArg _ h))
        | exact e2 (fun h ↦ n2 (congrArg _ h))
        | exact e3 (fun h ↦ n3 (congrArg _ h))
    cases k₁
    · exact (by decide : ¬(canonicalCrossGraph false false false 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hnoind3 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false false 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hnoind3 (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact hno_C4_coHalf k (emb (Sum.inl 0)) (emb (Sum.inr 1)) (emb (Sum.inl 1)) (emb (Sum.inr 0))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
    · exact (by decide : ¬(canonicalCrossGraph false false true 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hnoind3 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact (by decide : ¬(canonicalCrossGraph true false true 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hnoind3 (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact hno_C4_coHalf k (emb (Sum.inl 0)) (emb (Sum.inr 0)) (emb (Sum.inl 1)) (emb (Sum.inr 1))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (emb.injective.ne (by decide)) (emb.injective.ne (by decide))
        (mt emb.map_adj_iff.mp (by decide)) (mt emb.map_adj_iff.mp (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
        (emb.map_adj_iff.mpr (by decide)) (emb.map_adj_iff.mpr (by decide))
    · exact (by decide : ¬(halfGraph 5).Adj (Sum.inl 0) (Sum.inl 2))
        (hnoind3 (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact (by decide : ¬(thresholdChainGraph 5).Adj (Sum.inr 0) (Sum.inr 2))
        (hnoind3 (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (by decide) (by decide) (by decide)
          (by decide) (by decide))
    · exact hne rfl


end PaperLib.SimpleGraph
