/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SpanCapacity.Basic

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Tracks, Tours, Vertex Span Equivalence, and Cartesian Graph Capacity

Foundational theory of weak tracks, patient tours, the exact bridge between
`SimpleGraph.cartesianVertexSpan` and `2`-agent patient tours, and Cartesian `d`-capacities
`cap^□_d(G)` on finite simple graphs `G : SimpleGraph V`.

## Main definitions

- `PaperLib.SimpleGraph.IsWeakTrack`, `PaperLib.SimpleGraph.IsPatientTour`,
  `PaperLib.SimpleGraph.cartesianCapacity`.

## Main results

- `PaperLib.SimpleGraph.isWeakTrack_def`, `PaperLib.SimpleGraph.isWeakTrack_iff`,
  `PaperLib.SimpleGraph.isPatientTour_def`, `PaperLib.SimpleGraph.isPatientTour_iff`,
  `PaperLib.SimpleGraph.IsPatientTour.mono`.
- `PaperLib.SimpleGraph.cartesianVertexSpan_eq_sSup_patientTour`.
- `PaperLib.SimpleGraph.cartesianCapacity_def`,
  `PaperLib.SimpleGraph.le_cartesianCapacity_of_isPatientTour`,
  `PaperLib.SimpleGraph.cartesianCapacity_le_card_sub_one`.
- `PaperLib.SimpleGraph.exists_patientTour_marchEDistMin_eq_one_of_collisionFree`,
  `PaperLib.SimpleGraph.cartesianCapacity_one_eq_sSup_collisionFree`,
  `PaperLib.SimpleGraph.cartesianCapacity_one_mono`,
  `PaperLib.SimpleGraph.one_le_cartesianVertexSpan_of_not_isPath`,
  `PaperLib.SimpleGraph.two_le_cartesianCapacity_one_of_not_isPath`,
  `PaperLib.SimpleGraph.cartesianCapacity_eq_zero_of_cartesianVertexSpan_lt`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- I. Banič and A. Taranenko, *Span of a graph: keeping the safety distance*, Discrete Math.
  Theor. Comput. Sci. 25 (2023), no. 1, DOI `10.46298/dmtcs.9859`.
- A. Šubašić and T. Vojković, *Vertex spans of multilayered cycle and path graphs*, Axioms 13
  (2024), no. 4, art. 236, DOI `10.3390/axioms13040236`.
- D. Kornhauser, G. L. Miller, and P. G. Spirakis, *Coordinating pebble motion on graphs, the
  diameter of permutation groups, and applications*, Proc. 25th FOCS (1984), 241–250,
  DOI `10.1109/sfcs.1984.715921`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ToursAndCapacity

variable {V : Type*}

/-- A weak `ℓ`-track on `G` is a surjective weak `ℓ`-walk on `G`. -/
@[expose] def IsWeakTrack (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) : Prop :=
  IsWeakWalk G f ∧ Function.Surjective f

theorem isWeakTrack_def (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsWeakTrack G f = (IsWeakWalk G f ∧ Function.Surjective f) := rfl

@[simp, grind =] theorem isWeakTrack_iff (G : SimpleGraph V) {ℓ : ℕ} (f : Fin (ℓ + 1) → V) :
    IsWeakTrack G f ↔ IsWeakWalk G f ∧ Function.Surjective f := Iff.rfl

/-- A patient `ℓ`-tour on `G` is a patient `ℓ`-march `F` in which every agent visits all of `V`. -/
@[expose] def IsPatientTour (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) : Prop :=
  IsPatientMarch G F ∧ ∀ i : Fin p, Function.Surjective (F i)

theorem isPatientTour_def (G : SimpleGraph V) {p ℓ : ℕ} (F : Fin p → Fin (ℓ + 1) → V) :
    IsPatientTour G F = (IsPatientMarch G F ∧ ∀ i : Fin p, Function.Surjective (F i)) := rfl

@[grind =] theorem isPatientTour_iff (G : SimpleGraph V) {p ℓ : ℕ}
    (F : Fin p → Fin (ℓ + 1) → V) :
    IsPatientTour G F ↔ IsPatientMarch G F ∧ ∀ i : Fin p, Function.Surjective (F i) := Iff.rfl

/-- Monotonicity of `IsPatientTour` under subgraph inclusion. -/
theorem IsPatientTour.mono {G H : SimpleGraph V} (hGH : G ≤ H) {p ℓ : ℕ}
    {F : Fin p → Fin (ℓ + 1) → V} (hF : IsPatientTour G F) : IsPatientTour H F :=
  ⟨hF.1.mono hGH, hF.2⟩

private lemma marchEDistMin_fin_two (G : SimpleGraph V) {ℓ : ℕ} (F : Fin 2 → Fin (ℓ + 1) → V) :
    marchEDistMin G F = pairEDistMin G (F 0) (F 1) := by
  refine le_antisymm ?_ ?_
  · rw [le_pairEDistMin_iff]; intro t
    exact marchEDistMin_le G F (by decide : (0 : Fin 2) ≠ 1) t
  · rw [le_marchEDistMin_iff]; intro i j hij t
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact pairEDistMin_le G (F 0) (F 1) t
    · rw [edist_comm]; exact pairEDistMin_le G (F 0) (F 1) t
    · exact (hij rfl).elim

/-- Exact equivalence between `SimpleGraph.cartesianVertexSpan` and the supremum of `pairDistMin`
over 2-agent patient tours. -/
theorem cartesianVertexSpan_eq_sSup_patientTour [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.cartesianVertexSpan =
      sSup {d : ℕ | ∃ (ℓ : ℕ) (F : Fin 2 → Fin (ℓ + 1) → V),
        IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)} := by
  rw [cartesianVertexSpan_def, traversalVertexSpan_def,
    traversalSpanSet_eq_strictPathDistSet G (G □ G)]
  congr 1; ext d
  constructor
  · rintro ⟨l, f, g, ⟨hconn, hf, hg, hadj⟩, rfl⟩
    have hl : l ≠ 0 := (connected_pathGraph.mp hconn)
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, l = ℓ + 1 := ⟨l - 1, by omega⟩
    let F : Fin 2 → Fin (ℓ + 1) → V := ![f, g]
    have hpat : IsPatientMarch G F := by
      intro t
      have hadj_box : (G □ G).Adj (f t.castSucc, g t.castSucc) (f t.succ, g t.succ) :=
        hadj (pathGraph_adj.mpr (Or.inl (by simp)))
      rcases boxProd_adj.mp hadj_box with ⟨hfadj, hgeq⟩ | ⟨hgadj, hfeq⟩
      · exact ⟨0, hfadj, fun j hj ↦ by fin_cases j <;> simp_all [F]⟩
      · exact ⟨1, hgadj, fun j hj ↦ by fin_cases j <;> simp_all [F]⟩
    refine ⟨ℓ, F, ⟨hpat, fun i ↦ by fin_cases i <;> simpa [F]⟩, ?_⟩
    rw [marchEDistMin_fin_two G F]
    simpa [F] using (Connected.coe_pairDistMin_eq_pairEDistMin hG f g).symm
  · rintro ⟨ℓ, F, ⟨hpat, hsurj⟩, hdist⟩
    refine ⟨ℓ + 1, F 0, F 1, ⟨connected_pathGraph_add_one ℓ, hsurj 0, hsurj 1, ?_⟩, ?_⟩
    · intro x y hxy
      rcases pathGraph_adj.mp hxy with hsucc | hpred
      · let t : Fin ℓ := ⟨x.val, by omega⟩
        have hx : x = t.castSucc := Fin.ext rfl
        have hy : y = t.succ := Fin.ext hsucc.symm
        obtain ⟨i, hadj, hstay⟩ := hpat t
        fin_cases i
        · rw [hx, hy]; exact boxProd_adj.mpr (Or.inl ⟨hadj, hstay 1 (by decide)⟩)
        · rw [hx, hy]; exact boxProd_adj.mpr (Or.inr ⟨hadj, hstay 0 (by decide)⟩)
      · let t : Fin ℓ := ⟨y.val, by omega⟩
        have hy : y = t.castSucc := Fin.ext rfl
        have hx : x = t.succ := Fin.ext hpred.symm
        obtain ⟨i, hadj, hstay⟩ := hpat t
        fin_cases i
        · rw [hx, hy]; exact (boxProd_adj.mpr (Or.inl ⟨hadj, hstay 1 (by decide)⟩)).symm
        · rw [hx, hy]; exact (boxProd_adj.mpr (Or.inr ⟨hadj, hstay 0 (by decide)⟩)).symm
    · rw [marchEDistMin_fin_two G F,
        ← Connected.coe_pairDistMin_eq_pairEDistMin hG (F 0) (F 1)] at hdist
      exact Nat.cast_injective hdist

/-- The Cartesian `d`-capacity `cap^□_d(G)` of a simple graph `G`: the maximum number of agents
`c` admitting a patient `ℓ`-tour `F` on `G` with `m_G(F) = d`. -/
noncomputable def cartesianCapacity (G : SimpleGraph V) (d : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
    IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)}

theorem cartesianCapacity_def (G : SimpleGraph V) (d : ℕ) :
    cartesianCapacity G d =
      sSup {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
        IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)} := by rfl

private lemma bddAbove_cartesianCapacity_set [Finite V] (G : SimpleGraph V) {d : ℕ}
    (hd : 1 ≤ d) :
    BddAbove {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
      IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro c ⟨ℓ, F, htour, hdist⟩
  have h1 : 1 ≤ marchEDistMin G F := hdist ▸ Nat.cast_le.mpr hd
  exact IsCollisionFreeMarch.card_le ⟨htour.1.isWeakMarch, h1⟩

/-- Any patient `ℓ`-tour of `c` agents with `m_G(F) = d` (`1 ≤ d`) yields
`c ≤ cartesianCapacity G d`. -/
theorem le_cartesianCapacity_of_isPatientTour [Finite V] {G : SimpleGraph V} {d c ℓ : ℕ}
    (hd : 1 ≤ d) {F : Fin c → Fin (ℓ + 1) → V} (hF : IsPatientTour G F)
    (hdist : marchEDistMin G F = (d : ℕ∞)) : c ≤ cartesianCapacity G d :=
  le_csSup (bddAbove_cartesianCapacity_set G hd) ⟨ℓ, F, hF, hdist⟩

/-- For every nontrivial finite graph `G` and `1 ≤ d`, `cartesianCapacity G d ≤ |V| - 1`. -/
theorem cartesianCapacity_le_card_sub_one [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    {d : ℕ} (hd : 1 ≤ d) :
    cartesianCapacity G d ≤ Fintype.card V - 1 := by
  refine csSup_le' ?_
  rintro c ⟨ℓ, F, htour, hdist⟩
  have hcf : IsCollisionFreeMarch G F :=
    ⟨htour.1.isWeakMarch, hdist ▸ Nat.cast_le.mpr hd⟩
  have hle : c ≤ Fintype.card V := hcf.card_le
  by_contra hgt
  have hc_eq : c = Fintype.card V := by omega
  subst hc_eq
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hcpos : 0 < Fintype.card V := Fintype.card_pos
  let i₀ : Fin (Fintype.card V) := ⟨0, hcpos⟩
  obtain ⟨t₁, ht₁⟩ := htour.2 i₀ u
  obtain ⟨t₂, ht₂⟩ := htour.2 i₀ v
  have hne : F i₀ t₁ ≠ F i₀ t₂ := by rw [ht₁, ht₂]; exact huv
  have hmove : ∃ t : Fin ℓ, F i₀ t.castSucc ≠ F i₀ t.succ := by
    by_contra hno; push Not at hno
    have hconst : ∀ t : Fin (ℓ + 1), F i₀ t = F i₀ 0 := fun ⟨m, hm⟩ ↦ by
      induction m with
      | zero => rfl
      | succ m ih => exact (hno ⟨m, by omega⟩).symm.trans (ih (Nat.lt_of_succ_lt hm))
    exact hne ((hconst t₁).trans (hconst t₂).symm)
  obtain ⟨t, ht⟩ := hmove
  obtain ⟨k, hadj, hstay⟩ := htour.1 t
  obtain rfl : k = i₀ := htour.1.eq_of_move hadj.ne ht
  have hfull : marchStage F t.castSucc = Finset.univ :=
    Finset.eq_univ_of_card _ (hcf.card_marchStage t.castSucc)
  have hmem : F i₀ t.succ ∈ marchStage F t.castSucc := hfull.symm ▸ Finset.mem_univ _
  obtain ⟨j, hj⟩ := mem_marchStage.mp hmem
  have hji : j ≠ i₀ := fun h ↦ ht (h ▸ hj)
  have hinj := (isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 t.succ
  exact hji (hinj ((hstay j hji).symm.trans hj))

private lemma exists_prefix_adj_march_of_collisionFree {G : SimpleGraph V} (hG : G.Connected)
    {c ℓ : ℕ} (hc : 2 ≤ c) {F : Fin c → Fin (ℓ + 1) → V}
    (hcf : IsCollisionFreeMarch G F) :
    ∃ (ℓ₀ : ℕ) (M : Fin c → Fin (ℓ₀ + 1) → V),
      IsPatientMarch G M ∧ IsCollisionFreeMarch G M ∧
      (∀ s, M s 0 = F s 0) ∧ (∀ s, M s (Fin.last ℓ₀) = F s 0) ∧
      marchEDistMin G M = 1 := by
  classical
  let i₀ : Fin c := ⟨0, by omega⟩
  let i₁ : Fin c := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hne01 : F i₀ 0 ≠ F i₁ 0 :=
    ((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 0).ne hi₀₁
  obtain ⟨p⟩ := hG (F i₀ 0) (F i₁ 0)
  let q : G.Walk (F i₀ 0) (F i₁ 0) := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hqpos : 1 ≤ q.length := by
    by_contra h0
    have hlen0 : q.length = 0 := by omega
    exact hne01 (Walk.eq_of_length_eq_zero hlen0)
  let hit : Finset ℕ := (Finset.Icc 1 q.length).filter
    fun m ↦ ∃ j : Fin c, j ≠ i₀ ∧ F j 0 = q.getVert m
  have hhit_ne : hit.Nonempty := ⟨q.length, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hqpos, le_rfl⟩, i₁, hi₀₁.symm, by simp⟩⟩
  let m₀ : ℕ := hit.min' hhit_ne
  have hm₀_mem : m₀ ∈ hit := Finset.min'_mem hit hhit_ne
  obtain ⟨hm₀_range, j₀, hj₀_ne, hj₀_eq⟩ := Finset.mem_filter.mp hm₀_mem
  have hm₀_ge : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀_range).1
  have hm₀_le : m₀ ≤ q.length := (Finset.mem_Icc.mp hm₀_range).2
  let k : ℕ := m₀ - 1
  have hmin_vac : ∀ u ≤ k, u ≠ 0 → ∀ j : Fin c, F j 0 ≠ q.getVert u := by
    intro u hu hu0 j heq
    have hji : j ≠ i₀ := by
      rintro rfl
      have h0 := Walk.getVert_zero (w := q)
      have := hq.getVert_injOn (Nat.zero_le _) (by omega : u ≤ q.length) (h0.trans heq)
      omega
    have hu_mem : u ∈ hit := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j, hji, heq⟩
    have hle := Finset.min'_le hit u hu_mem
    change m₀ ≤ u at hle
    omega
  let half : Fin c → Fin (k + 1) → V := fun s t ↦
    if s = i₀ then q.getVert t.val else F s 0
  have half_inj : ∀ t : Fin (k + 1), Function.Injective (fun s ↦ half s t) := by
    intro t a b hab
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · exact ha.trans hb.symm
    · subst ha; simp only [half, ↓reduceIte, hb] at hab
      by_cases ht0 : t.val = 0
      · have h0 : q.getVert t.val = F i₀ 0 := by rw [ht0, Walk.getVert_zero]
        exact absurd (h0.symm.trans hab)
          (((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 0).ne hb).symm
      · exact (hmin_vac t.val (Nat.le_of_lt_succ t.isLt) ht0 b hab.symm).elim
    · subst hb; simp only [half, ↓reduceIte, ha] at hab
      by_cases ht0 : t.val = 0
      · have h0 : q.getVert t.val = F i₀ 0 := by rw [ht0, Walk.getVert_zero]
        exact absurd (hab.trans h0)
          (((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 0).ne ha)
      · exact (hmin_vac t.val (Nat.le_of_lt_succ t.isLt) ht0 a hab).elim
    · simp only [half, ha, hb, ↓reduceIte] at hab
      exact ((isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 0) hab
  have half_pat : IsPatientMarch G half := by
    intro t
    refine ⟨i₀, ?_, fun j hj ↦ by simp [half, hj]⟩
    simp only [half, ↓reduceIte, Fin.val_castSucc, Fin.val_succ]
    exact q.adj_getVert_succ (by omega)
  have half_cf : IsCollisionFreeMarch G half :=
    (isCollisionFreeMarch_iff_injective G _).mpr ⟨half_pat.isWeakMarch, half_inj⟩
  have hrev_eq : marchStage half (Fin.last k) = marchStage (marchReverse half) 0 := by
    rw [marchStage_marchReverse, Fin.rev_zero]
  let M := marchExtend half (marchReverse half) hrev_eq
  have hM_pat : IsPatientMarch G M :=
    half_pat.marchExtend hrev_eq half_pat.marchReverse (half_inj (Fin.last k))
  have hM_cf : IsCollisionFreeMarch G M := half_cf.marchExtend hrev_eq half_cf.marchReverse
  have hM_start : ∀ s, M s 0 = F s 0 := fun s ↦ by
    dsimp only [M]
    rw [marchExtend_apply_le _ _ _ _ (by simp)]
    by_cases hs : s = i₀ <;> simp [half, hs]
  have hM_end : ∀ s, M s (Fin.last (k + k)) = F s 0 := fun s ↦ by
    dsimp only [M]
    rw [marchExtend_marchReverse_end half_cf]
    by_cases hs : s = i₀ <;> simp [half, hs]
  have hdist_le : marchEDistMin G M ≤ 1 := by
    have hk_le : (⟨k, by omega⟩ : Fin (k + k + 1)).val ≤ k := by simp
    have hM_i0 : M i₀ ⟨k, by omega⟩ = q.getVert k := by
      dsimp only [M]
      rw [marchExtend_apply_le _ _ _ _ hk_le]; simp [half]
    have hM_j0 : M j₀ ⟨k, by omega⟩ = q.getVert m₀ := by
      dsimp only [M]
      rw [marchExtend_apply_le _ _ _ _ hk_le]; simp [half, hj₀_ne, hj₀_eq]
    have hadj_last : G.Adj (q.getVert k) (q.getVert m₀) := by
      have hm_eq : k + 1 = m₀ := by omega
      rw [← hm_eq]
      exact q.adj_getVert_succ (by omega)
    calc marchEDistMin G M
        ≤ G.edist (M i₀ ⟨k, by omega⟩) (M j₀ ⟨k, by omega⟩) :=
          marchEDistMin_le G M hj₀_ne.symm ⟨k, by omega⟩
      _ = G.edist (q.getVert k) (q.getVert m₀) := by rw [hM_i0, hM_j0]
      _ = 1 := edist_eq_one_iff_adj.mpr hadj_last
  exact ⟨k + k, M, hM_pat, hM_cf, hM_start, hM_end, le_antisymm hdist_le hM_cf.2⟩

/-- Any collision-free patient tour with `c ≥ 2` agents on a connected graph can be modified to a
patient tour of the same size `c` attaining `m_G(F') = 1`. -/
theorem exists_patientTour_marchEDistMin_eq_one_of_collisionFree {G : SimpleGraph V}
    (hG : G.Connected) {c ℓ : ℕ} (hc : 2 ≤ c) {F : Fin c → Fin (ℓ + 1) → V}
    (htour : IsPatientTour G F) (hcf : IsCollisionFreeMarch G F) :
    ∃ (ℓ' : ℕ) (F' : Fin c → Fin (ℓ' + 1) → V),
      IsPatientTour G F' ∧ marchEDistMin G F' = 1 := by
  obtain ⟨ℓ₀, M, hM_pat, hM_cf, _, hM_end, hM_dist⟩ :=
    exists_prefix_adj_march_of_collisionFree hG hc hcf
  have heq : marchStage M (Fin.last ℓ₀) = marchStage F 0 := by
    ext v; simp only [mem_marchStage, hM_end]
  let F' := marchExtend M F heq
  have hMinj : Function.Injective (fun s ↦ M s (Fin.last ℓ₀)) :=
    (isCollisionFreeMarch_iff_injective G M).mp hM_cf |>.2 (Fin.last ℓ₀)
  have hFinj : Function.Injective (fun s ↦ F s 0) :=
    (isCollisionFreeMarch_iff_injective G F).mp hcf |>.2 0
  have hF'_pat : IsPatientMarch G F' := hM_pat.marchExtend heq htour.1 hMinj
  have hF'_cf : IsCollisionFreeMarch G F' := hM_cf.marchExtend heq hcf
  have hmatch_id : ∀ s, marchMatch M F heq s = s := fun s ↦ by
    apply hFinj
    exact (marchMatch_spec M F heq s).trans (hM_end s)
  have hF'_surj : ∀ s : Fin c, Function.Surjective (F' s) := fun s v ↦ by
    obtain ⟨t, ht⟩ := htour.2 s v
    refine ⟨⟨ℓ₀ + t.val, by omega⟩, ?_⟩
    dsimp only [F']
    rw [marchExtend_apply_ge _ _ _ _ (by dsimp; omega), hmatch_id]
    simpa using ht
  have hF'_dist_le : marchEDistMin G F' ≤ 1 := by
    have hex : ∃ (i j : Fin c) (t : Fin (ℓ₀ + 1)), i ≠ j ∧ G.edist (M i t) (M j t) ≤ 1 := by
      by_contra hno; push Not at hno
      have hge2 : (2 : ℕ∞) ≤ marchEDistMin G M := by
        rw [le_marchEDistMin_iff]; intro i j hij t
        have hgt := hno i j t hij
        cases he : G.edist (M i t) (M j t) with
        | top => simp
        | coe n =>
          rw [he] at hgt
          have hn : 1 < n := by exact_mod_cast hgt
          exact_mod_cast (by omega : 2 ≤ n)
      rw [hM_dist] at hge2
      exact absurd hge2 (by decide)
    obtain ⟨i, j, t, hij, hle⟩ := hex
    refine (marchEDistMin_le G F' hij ⟨t.val, by omega⟩).trans ?_
    dsimp only [F']
    rw [marchExtend_apply_le _ _ _ _ (Nat.le_of_lt_succ t.isLt),
      marchExtend_apply_le _ _ _ _ (Nat.le_of_lt_succ t.isLt)]
    simpa using hle
  exact ⟨ℓ₀ + ℓ, F', ⟨hF'_pat, hF'_surj⟩, le_antisymm hF'_dist_le hF'_cf.2⟩

private lemma bddAbove_patientTour_marchEDistMin [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    BddAbove {d : ℕ | ∃ (ℓ : ℕ) (F : Fin 2 → Fin (ℓ + 1) → V),
      IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)} := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro d ⟨ℓ, F, _, hd⟩
  have hed := marchEDistMin_le G F (by decide : (0 : Fin 2) ≠ 1) 0
  rw [hd] at hed
  obtain ⟨w⟩ := hG (F 0 0) (F 1 0)
  have hle_len : G.dist (F 0 0) (F 1 0) ≤ w.bypass.length := dist_le w.bypass
  have hle_card : w.bypass.support.length ≤ Fintype.card V :=
    w.bypass_isPath.support_nodup.length_le_card
  have hsup : w.bypass.support.length = w.bypass.length + 1 := w.bypass.length_support
  have hle : G.dist (F 0 0) (F 1 0) ≤ Fintype.card V := by omega
  have hed' : (d : ℕ∞) ≤ G.dist (F 0 0) (F 1 0) := by
    rwa [(hG (F 0 0) (F 1 0)).coe_dist_eq_edist]
  exact (Nat.cast_le.mp hed').trans hle

/-- When `1 ≤ G.cartesianVertexSpan`, `cartesianCapacity G 1` equals the supremum of agent counts
of all collision-free patient tours, and is at least `2`. -/
theorem cartesianCapacity_one_eq_sSup_collisionFree [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hspan : 1 ≤ G.cartesianVertexSpan) :
    cartesianCapacity G 1 =
      sSup {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
        IsPatientTour G F ∧ IsCollisionFreeMarch G F} ∧
      2 ≤ cartesianCapacity G 1 := by
  have := Fintype.ofFinite V
  rw [cartesianVertexSpan_eq_sSup_patientTour hG] at hspan
  obtain ⟨d₀, ⟨ℓ₀, F₀, htour₀, hdist₀⟩, hd₀⟩ :=
    (lt_csSup_iff' (bddAbove_patientTour_marchEDistMin hG)).mp (by omega : 0 < sSup _)
  have hcf₀ : IsCollisionFreeMarch G F₀ :=
    ⟨htour₀.1.isWeakMarch, hdist₀ ▸ Nat.cast_le.mpr (by omega)⟩
  obtain ⟨ℓ₁, F₁, htour₁, hdist₁⟩ :=
    exists_patientTour_marchEDistMin_eq_one_of_collisionFree hG le_rfl htour₀ hcf₀
  have h2_le : 2 ≤ cartesianCapacity G 1 :=
    le_cartesianCapacity_of_isPatientTour le_rfl htour₁ hdist₁
  refine ⟨le_antisymm ?_ ?_, h2_le⟩
  · refine csSup_le' ?_
    rintro c ⟨ℓ, F, htour, hdist⟩
    refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨ℓ, F, htour, htour.1.isWeakMarch, hdist ▸ le_rfl⟩
    rintro k ⟨ℓ', F', _, hcf'⟩
    exact hcf'.card_le
  · refine csSup_le' ?_
    rintro c ⟨ℓ, F, htour, hcf⟩
    by_cases hc2 : 2 ≤ c
    · obtain ⟨ℓ', F', htour', hdist'⟩ :=
        exists_patientTour_marchEDistMin_eq_one_of_collisionFree hG hc2 htour hcf
      exact le_cartesianCapacity_of_isPatientTour le_rfl htour' hdist'
    · exact (by omega : c ≤ 2).trans h2_le

/-- Spanning-subgraph monotonicity for `cartesianCapacity _ 1`. -/
theorem cartesianCapacity_one_mono [Finite V] {T G : SimpleGraph V}
    (hle : T ≤ G) (hT : T.Connected) (hspan : 1 ≤ T.cartesianVertexSpan) :
    cartesianCapacity T 1 ≤ cartesianCapacity G 1 := by
  have hG : G.Connected := hT.mono hle
  have hGspan : 1 ≤ G.cartesianVertexSpan := by
    have hspan' := hspan
    rw [cartesianVertexSpan_eq_sSup_patientTour hT] at hspan'
    obtain ⟨d₀, ⟨ℓ, F, htour, hdist⟩, hd₀⟩ :=
      (lt_csSup_iff' (bddAbove_patientTour_marchEDistMin hT)).mp (by omega : 0 < sSup _)
    have hcf : IsCollisionFreeMarch T F :=
      ⟨htour.1.isWeakMarch, hdist ▸ Nat.cast_le.mpr (by omega)⟩
    have hne : ∀ t : Fin (ℓ + 1), F 0 t ≠ F 1 t := fun t ↦
      ((isCollisionFreeMarch_iff_injective T F).mp hcf |>.2 t).ne (by decide)
    have hge1 : 1 ≤ G.pairDistMin (F 0) (F 1) :=
      le_pairDistMin_iff.mpr fun t ↦ (hG (F 0 t) (F 1 t)).pos_dist_of_ne (hne t)
    have hmin : marchEDistMin G F = (G.pairDistMin (F 0) (F 1) : ℕ∞) := by
      rw [marchEDistMin_fin_two G F, Connected.coe_pairDistMin_eq_pairEDistMin hG]
    rw [cartesianVertexSpan_eq_sSup_patientTour hG]
    exact hge1.trans (le_csSup (bddAbove_patientTour_marchEDistMin hG)
      ⟨ℓ, F, htour.mono hle, hmin⟩)
  rw [(cartesianCapacity_one_eq_sSup_collisionFree hT hspan).1,
    (cartesianCapacity_one_eq_sSup_collisionFree hG hGspan).1]
  refine csSup_le' ?_
  rintro c ⟨ℓ, F, htour, hcf⟩
  have := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨ℓ, F, htour.mono hle, hcf.mono hle⟩
  rintro k ⟨_, _, _, hcf'⟩
  exact hcf'.card_le

private lemma exists_spanning_isTree_of_adj_center [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (c : V) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ y : V, G.Adj c y → T.Adj c y := by
  classical
  have := Fintype.ofFinite V
  let starC : SimpleGraph V :=
    { Adj := fun u v ↦ (u = c ∧ G.Adj c v) ∨ (v = c ∧ G.Adj c u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;> exact ha.ne rfl⟩ }
  have hstar_le : starC ≤ G := fun _ _ h ↦ by
    rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact ha
    · exact ha.symm
  have hstar_le_star : starC ≤ starGraph c := fun _ _ h ↦ by
    rcases h with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact ⟨ha.ne, Or.inl rfl⟩
    · exact ⟨ha.ne.symm, Or.inr rfl⟩
  have hstar_acyc : starC.IsAcyclic := fun _ q hq ↦
    (isTree_starGraph c).isAcyclic _ (hq.mapLe hstar_le_star)
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter fun H : SimpleGraph V ↦ starC ≤ H ∧ H ≤ G ∧ H.IsAcyclic
  have hS_ne : S.Nonempty := ⟨starC, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, hstar_le, hstar_acyc⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image S (fun H ↦ H.edgeSet.ncard) hS_ne
  obtain ⟨hT_star, hT_le, hT_acyc⟩ := (Finset.mem_filter.mp hT_mem).2
  have hT_conn : T.Connected := by
    refine (connected_iff_exists_forall_reachable T).mpr ⟨c, fun v ↦ ?_⟩
    by_contra hnot
    obtain ⟨p⟩ := hG c v
    have hbd : ∀ {x y : V}, G.Walk x y → T.Reachable c x → ¬ T.Reachable c y →
        ∃ a b : V, G.Adj a b ∧ T.Reachable c a ∧ ¬ T.Reachable c b := by
      intro x y q hx hy
      induction q with
      | nil => exact absurd hx hy
      | @cons u w z huw _ ih =>
        by_cases hw : T.Reachable c w
        · exact ih hw hy
        · exact ⟨u, w, huw, hx, hw⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hbd p (Reachable.refl c) hnot
    let T' : SimpleGraph V := T ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have hTT' : T ≤ T' := le_sup_left
    have hT'_le : T' ≤ G := sup_le hT_le fun x y hxy ↦ by
      rw [fromEdgeSet_adj] at hxy
      obtain ⟨hmem, _⟩ := hxy
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    have hT'_acyc : T'.IsAcyclic := by
      rw [isAcyclic_iff_forall_not_isCycle]
      intro x q hq
      have hsub : T'.deleteEdges {s(a, b)} ≤ T := by
        intro u v huv
        obtain ⟨huv', hne⟩ := deleteEdges_adj.mp huv
        rcases huv' with h | h
        · exact h
        · rw [fromEdgeSet_adj] at h
          exact (hne (Set.mem_singleton_iff.mp h.1)).elim
      by_cases hmem : s(a, b) ∈ q.edges
      · have hnotbr : ¬ T'.IsBridge s(a, b) := fun hbr ↦ hbr.notMem_edges_of_isCycle hq hmem
        rw [isBridge_iff, not_not] at hnotbr
        exact hb (ha.trans (hnotbr.mono hsub))
      · have hdel : ∀ e ∈ q.edges, e ∉ ({s(a, b)} : Set (Sym2 V)) := fun e he heq ↦
          hmem (Set.mem_singleton_iff.mp heq ▸ he)
        have hq_del : (q.toDeleteEdges {s(a, b)} hdel).IsCycle := hq.transfer _
        have hqT : ((q.toDeleteEdges {s(a, b)} hdel).mapLe hsub).IsCycle :=
          (Walk.isCycle_mapLe hsub).mpr hq_del
        exact (isAcyclic_iff_forall_not_isCycle.mp hT_acyc) _ hqT
    have hT'_mem : T' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hT_star.trans hTT', hT'_le, hT'_acyc⟩
    have hcard_le : T'.edgeSet.ncard ≤ T.edgeSet.ncard := hT_max T' hT'_mem
    have hab_T' : T'.Adj a b := Or.inr (by simp [hab.ne])
    have hab_not_T : ¬ T.Adj a b := fun h ↦ hb (ha.trans h.reachable)
    have hssub : T.edgeSet ⊂ T'.edgeSet :=
      ⟨edgeSet_mono hTT',
        fun hsub ↦ hab_not_T (T.mem_edgeSet.mp (hsub (T'.mem_edgeSet.mpr hab_T')))⟩
    have hlt_card : T.edgeSet.ncard < T'.edgeSet.ncard :=
      Set.ncard_lt_ncard hssub (Set.toFinite _)
    omega
  refine ⟨T, hT_le, ⟨hT_conn, hT_acyc⟩, fun y hy ↦ hT_star (Or.inl ⟨rfl, hy⟩)⟩

private lemma offDiagBoxSubgraph_connected_of_isTree_three_le_degree [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {c : V} (hdeg : 3 ≤ T.degree c) :
    T.offDiagBoxSubgraph.Connected := by
  have hcard3 : 3 ≤ (T.neighborFinset c).card := by rwa [card_neighborFinset_eq_degree]
  obtain ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, h01, h02, h12⟩ := Finset.two_lt_card_iff.mp hcard3
  rw [T.mem_neighborFinset] at hu₀ hu₁ hu₂
  let base := T.offDiagVert h01
  have : Nonempty T.offDiagBoxSubgraph.verts := ⟨base⟩
  have rL : ∀ {a₁ a₂ b : V}, T.Adj a₁ a₂ → (h1 : a₁ ≠ b) → (h2 : a₂ ≠ b) →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert h1) (T.offDiagVert h2) :=
    fun hadj h1 h2 ↦ offDiagVert_reachable_left hadj.toWalk (by simp [Ne.symm h1, Ne.symm h2])
  have rR : ∀ {a b₁ b₂ : V}, T.Adj b₁ b₂ → (h1 : a ≠ b₁) → (h2 : a ≠ b₂) →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert h1) (T.offDiagVert h2) :=
    fun hadj h1 h2 ↦ offDiagVert_reachable_right hadj.toWalk (by simp [h1, h2])
  have hmoveL : ∀ {a a' b : V}, T.Adj c a → T.Adj c a' → T.Adj c b →
      (hab : a ≠ b) → (ha'b : a' ≠ b) →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert hab) (T.offDiagVert ha'b) :=
    fun hca hca' hcb hab ha'b ↦
      (rL hca.symm hab hcb.ne).trans (rL hca' hcb.ne ha'b)
  have hmoveR : ∀ {a b b' : V}, T.Adj c a → T.Adj c b → T.Adj c b' →
      (hab : a ≠ b) → (hab' : a ≠ b') →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert hab) (T.offDiagVert hab') :=
    fun hca hcb hcb' hab hab' ↦
      (rR hcb.symm hab hca.ne.symm).trans (rR hcb' hca.ne.symm hab')
  have hex3 : ∀ (a b : V), ∃ z : V, (z = u₀ ∨ z = u₁ ∨ z = u₂) ∧ z ≠ a ∧ z ≠ b := by
    classical
    intro a b
    have h3 : ({u₀, u₁, u₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hlt : ({a, b} : Finset V).card < ({u₀, u₁, u₂} : Finset V).card := by
      have : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z, hz, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨z, by simpa using hz, fun h ↦ hznot (by simp [h]), fun h ↦ hznot (by simp [h])⟩
  have hadj3 : ∀ z : V, (z = u₀ ∨ z = u₁ ∨ z = u₂) → T.Adj c z := fun z hz ↦ by
    rcases hz with rfl | rfl | rfl <;> assumption
  have hswap : ∀ {x y : V}, T.Adj c x → T.Adj c y → (hxy : x ≠ y) →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert hxy) (T.offDiagVert hxy.symm) := by
    intro x y hcx hcy hxy
    obtain ⟨z, hz, hzx, hzy⟩ := hex3 x y
    have hcz := hadj3 z hz
    have h1 := rL hcx.symm hxy hcy.ne
    have h2 := rL hcz hcy.ne hzy
    have h3 := rR hcy.symm hzy hcz.ne.symm
    have h4 := rR hcx hcz.ne.symm hzx
    have h5 := rL hcz.symm hzx hcx.ne
    have h6 := rL hcy hcx.ne hxy.symm
    exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6)
  have htoBase : ∀ {x y : V}, T.Adj c x → T.Adj c y → (hxy : x ≠ y) →
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert hxy) base := by
    intro x y hcx hcy hxy
    by_cases hxu1 : x = u₁
    · subst hxu1
      by_cases hyu0 : y = u₀
      · subst hyu0; exact hswap hcx hcy hxy
      · exact (hmoveL hcx hu₀ hcy hxy (Ne.symm hyu0)).trans
          (hmoveR hu₀ hcy hu₁ (Ne.symm hyu0) h01)
    · exact (hmoveR hcx hcy hu₁ hxy hxu1).trans
        (by by_cases hxu0 : x = u₀
            · subst hxu0; exact Reachable.refl _
            · exact hmoveL hcx hu₀ hu₁ hxu1 h01)
  have hfromC : ∀ {b : V} (hcb : c ≠ b),
      T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert hcb) base := by
    intro b hcb
    let q := hT.uniquePath c b
    have hq : q.IsPath := hT.uniquePath_isPath c b
    cases hqc : q with
    | nil => exact (hcb rfl).elim
    | @cons _ y _ hcy q' =>
      have hcq' : c ∉ q'.support := ((Walk.cons_isPath_iff hcy q').mp (hqc ▸ hq)).2
      have hcy_ne : c ≠ y := hcy.ne
      have hstep1 := offDiagVert_reachable_right q'.reverse
        (by simpa [Walk.support_reverse] using hcq')
      obtain ⟨x, hx, hxy, _⟩ := hex3 y y
      have hcx := hadj3 x hx
      exact hstep1.trans ((rL hcx hcy_ne hxy).trans (htoBase hcx hcy hxy))
  have hreach_base : ∀ p : T.offDiagBoxSubgraph.verts,
      T.offDiagBoxSubgraph.coe.Reachable p base := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hdisj : b ∉ (hT.uniquePath c a).support ∨
        a ∉ (hT.uniquePath c b).support := by
      by_contra hboth; push Not at hboth
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hboth.1
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hboth.2
      rw [T.dist_comm (u := b) (v := a)] at h1
      have h0 : T.dist a b = 0 := by omega
      exact hab (hT.connected.dist_eq_zero_iff.mp h0)
    rcases hdisj with hbnot | hanot
    · have hcb : c ≠ b := fun h ↦ hbnot (h ▸ (hT.uniquePath c a).start_mem_support)
      have h1 := offDiagVert_reachable_left (hT.uniquePath c a).reverse
        (by simpa [Walk.support_reverse] using hbnot)
      exact h1.trans (hfromC hcb)
    · have hac : a ≠ c := fun h ↦ hanot (h.symm ▸ (hT.uniquePath c b).start_mem_support)
      have h1 := offDiagVert_reachable_right (hT.uniquePath c b).reverse
        (by simpa [Walk.support_reverse] using hanot)
      have htoC : ∀ {a' : V} (ha'c : a' ≠ c),
          T.offDiagBoxSubgraph.coe.Reachable (T.offDiagVert ha'c) base := by
        intro a' ha'c
        let q := hT.uniquePath c a'
        have hq : q.IsPath := hT.uniquePath_isPath c a'
        cases hqc : q with
        | nil => exact (ha'c rfl).elim
        | @cons _ x _ hcx q' =>
          have hcq' : c ∉ q'.support := ((Walk.cons_isPath_iff hcx q').mp (hqc ▸ hq)).2
          have hstep1 := offDiagVert_reachable_left q'.reverse
            (by simpa [Walk.support_reverse] using hcq')
          obtain ⟨y, hy, hyx, _⟩ := hex3 x x
          have hcy := hadj3 y hy
          exact hstep1.trans ((rR hcy hcx.ne.symm hyx.symm).trans (htoBase hcx hcy hyx.symm))
      exact h1.trans (htoC hac)
  exact ⟨⟨fun p q ↦ (hreach_base p).trans (hreach_base q).symm⟩⟩

private lemma offDiagBoxSubgraph_connected_of_cycleGraph (k : ℕ) :
    (cycleGraph (k + 3)).offDiagBoxSubgraph.Connected := by
  let C := cycleGraph (k + 3)
  have hadj : ∀ x : Fin (k + 3), C.Adj x (x + 1) :=
    TauCeti.cycleGraph_adj_add_one (by omega)
  have hne_pred : ∀ a : Fin (k + 3), a ≠ a - 1 := fun a h ↦ by
    have h1 : (1 : Fin (k + 3)) = 0 := by
      calc (1 : Fin (k + 3)) = a - (a - 1) := by abel
        _ = a - a := by rw [← h]
        _ = 0 := sub_self a
    have hval : (1 : Fin (k + 3)).val = (0 : Fin (k + 3)).val := congrArg Fin.val h1
    simp only [Fin.val_one, Fin.val_zero] at hval
    exact one_ne_zero hval
  have hsucc_ne_pred : ∀ a : Fin (k + 3), a + 1 ≠ a - 1 := fun a h ↦ by
    have h2 : (2 : Fin (k + 3)) = 0 := by
      calc (2 : Fin (k + 3)) = (a + 1) - (a - 1) := by abel
        _ = (a - 1) - (a - 1) := by rw [h]
        _ = 0 := sub_self _
    have hval : (2 : Fin (k + 3)).val = (0 : Fin (k + 3)).val := congrArg Fin.val h2
    have h2lt : 2 < k + 3 := by omega
    have h2val : (2 : Fin (k + 3)).val = 2 := by
      change 2 % (k + 3) = 2; exact Nat.mod_eq_of_lt h2lt
    rw [h2val, Fin.val_zero] at hval
    omega
  have rL : ∀ {a₁ a₂ b : Fin (k + 3)}, C.Adj a₁ a₂ → (h1 : a₁ ≠ b) → (h2 : a₂ ≠ b) →
      C.offDiagBoxSubgraph.coe.Reachable (C.offDiagVert h1) (C.offDiagVert h2) :=
    fun ha h1 h2 ↦ offDiagVert_reachable_left ha.toWalk (by simp [Ne.symm h1, Ne.symm h2])
  have rR : ∀ {a b₁ b₂ : Fin (k + 3)}, C.Adj b₁ b₂ → (h1 : a ≠ b₁) → (h2 : a ≠ b₂) →
      C.offDiagBoxSubgraph.coe.Reachable (C.offDiagVert h1) (C.offDiagVert h2) :=
    fun ha h1 h2 ↦ offDiagVert_reachable_right ha.toWalk (by simp [h1, h2])
  have hreach_pred : ∀ (r : ℕ) (a b : Fin (k + 3)) (hab : a ≠ b),
      (a - b).val = r + 1 →
      C.offDiagBoxSubgraph.coe.Reachable (C.offDiagVert hab) (C.offDiagVert (hne_pred a)) := by
    intro r
    induction r with
    | zero =>
      intro a b hab hval
      have h1 : a - b = 1 := Fin.ext (by simpa using hval)
      have hb : b = a - 1 := by
        calc b = a - (a - b) := by abel
          _ = a - 1 := by rw [h1]
      subst hb
      exact .rfl
    | succ r ih =>
      intro a b hab hval
      let b' := b + 1
      have hsub' : a - b' = (a - b) - 1 := by simp only [b']; abel
      have hpos : (1 : Fin (k + 3)) ≤ a - b := by
        change (1 : Fin (k + 3)).val ≤ (a - b).val
        rw [Fin.val_one]
        omega
      have hval' : (a - b').val = r + 1 := by
        rw [hsub', Fin.coe_sub_iff_le.mpr hpos, Fin.val_one]
        omega
      have hab' : a ≠ b' := fun h ↦ by
        rw [h, sub_self, Fin.val_zero] at hval'
        omega
      exact (rR (hadj b) hab hab').trans (ih a b' hab' hval')
  have hrot : ∀ a : Fin (k + 3),
      C.offDiagBoxSubgraph.coe.Reachable (C.offDiagVert (hne_pred a))
        (C.offDiagVert (hne_pred (a + 1))) := fun a ↦ by
    have h1 := rL (hadj a) (hne_pred a) (hsucc_ne_pred a)
    have h2 : C.Adj (a - 1) ((a + 1) - 1) := by
      have heq : (a + 1) - 1 = (a - 1) + 1 := by abel
      rw [heq]; exact hadj (a - 1)
    exact h1.trans (rR h2 (hsucc_ne_pred a) (hne_pred (a + 1)))
  have hfrom_zero : ∀ (t : ℕ) (ht : t < k + 3),
      C.offDiagBoxSubgraph.coe.Reachable
        (C.offDiagVert (hne_pred (0 : Fin (k + 3))))
        (C.offDiagVert (hne_pred ⟨t, ht⟩)) := by
    intro t
    induction t with
    | zero => intro _; exact .rfl
    | succ t ih =>
      intro ht
      have ht' : t < k + 3 := Nat.lt_of_succ_lt ht
      have hstep : (⟨t, ht'⟩ : Fin (k + 3)) + 1 = ⟨t + 1, ht⟩ := Fin.ext (by
        change (t + (1 : Fin (k + 3)).val) % (k + 3) = t + 1
        rw [Fin.val_one, Nat.mod_eq_of_lt ht])
      have hrot' := hrot ⟨t, ht'⟩
      have htrans : C.offDiagBoxSubgraph.coe.Reachable
          (C.offDiagVert (hne_pred ⟨t, ht'⟩))
          (C.offDiagVert (hne_pred ⟨t + 1, ht⟩)) := by
        simpa [hstep] using hrot'
      exact (ih ht').trans htrans
  have : Nonempty C.offDiagBoxSubgraph.verts := ⟨C.offDiagVert (hne_pred 0)⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  have hto_zero : ∀ x : C.offDiagBoxSubgraph.verts,
      C.offDiagBoxSubgraph.coe.Reachable x (C.offDiagVert (hne_pred 0)) := by
    rintro ⟨⟨a, b⟩, hab⟩
    have hnz : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hpos : 0 < (a - b).val := Nat.pos_of_ne_zero (fun h ↦ hnz (Fin.ext h))
    have hp := hreach_pred ((a - b).val - 1) a b hab (by omega)
    have ha : (⟨a.val, a.isLt⟩ : Fin (k + 3)) = a := Fin.ext rfl
    have h0 := (hfrom_zero a.val a.isLt).symm
    exact hp.trans (by simpa [ha] using h0)
  exact (hto_zero p).trans (hto_zero q).symm

private lemma offDiagBoxSubgraph_connected_of_cycle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    G.offDiagBoxSubgraph.Connected := by
  classical
  let m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  let k := m - 3
  have hm_eq : m = k + 3 := by omega
  obtain ⟨φ⟩ := (cycleGraph_isContained_iff (G := G) (n := k + 3) (by omega)).mpr
    ⟨u₀, c, hc, hm_eq⟩
  let S : Finset V := Finset.univ.image (fun i : Fin (k + 3) ↦ φ i)
  have hS_closed : ∀ i : Fin (k + 3), ∀ w : V, G.Adj (φ i) w → w ∈ S := by
    intro i w hadjw
    by_contra hw
    let img : Finset V := ((cycleGraph (k + 3)).neighborFinset i).map
      ⟨φ, φ.injective⟩
    have hsub : img ⊆ (G.neighborFinset (φ i)).erase w := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
      refine Finset.mem_erase.mpr
        ⟨fun heq ↦ hw (heq ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j)), ?_⟩
      exact (G.mem_neighborFinset _ _).mpr
        (φ.toHom.map_adj (((cycleGraph (k + 3)).mem_neighborFinset i j).mp hj))
    have hcard_img : img.card = 2 := by
      rw [Finset.card_map, ← _root_.SimpleGraph.degree, cycleGraph_degree_three_le]
    have hmem_w : w ∈ G.neighborFinset (φ i) := (G.mem_neighborFinset _ _).mpr hadjw
    have hcard_erase : ((G.neighborFinset (φ i)).erase w).card + 1 = G.degree (φ i) := by
      rw [Finset.card_erase_add_one hmem_w, _root_.SimpleGraph.degree]
    have hle := Finset.card_le_card hsub
    have hd2 := hdeg (φ i)
    omega
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨w⟩ := hG (φ 0) v
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
      intro a b q haS
      induction q with
      | nil => exact haS
      | @cons x y _ hxy _ ih =>
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp haS
        rw [← hi] at hxy
        exact ih (hS_closed i y hxy)
    have hvS : v ∈ S := hwalk w (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvS
    exact ⟨i, rfl⟩
  have hconnC := offDiagBoxSubgraph_connected_of_cycleGraph k
  let ψ : (cycleGraph (k + 3)).offDiagBoxSubgraph.coe →g G.offDiagBoxSubgraph.coe :=
    { toFun := fun p ↦ ⟨(φ p.1.1, φ p.1.2), φ.injective.ne p.2⟩
      map_rel' := by
        rintro ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩ hadj
        rw [Subgraph.coe_adj, offDiagBoxSubgraph_adj] at hadj ⊢
        refine ⟨φ.injective.ne h1, φ.injective.ne h2, ?_⟩
        rcases boxProd_adj.mp hadj.2.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact boxProd_adj.mpr (Or.inl ⟨φ.toHom.map_adj ha, congrArg φ hb⟩)
        · exact boxProd_adj.mpr (Or.inr ⟨φ.toHom.map_adj hb, congrArg φ ha⟩) }
  have h01_ne : (0 : Fin (k + 3)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_one] at hv
    omega
  have : Nonempty G.offDiagBoxSubgraph.verts := ⟨ψ ⟨(0, 1), h01_ne⟩⟩
  refine ⟨⟨fun p q ↦ ?_⟩⟩
  obtain ⟨a₁, ha₁⟩ := hsurj p.1.1
  obtain ⟨b₁, hb₁⟩ := hsurj p.1.2
  have h1 : a₁ ≠ b₁ := fun h ↦ p.2 (ha₁.symm.trans (congrArg φ h |>.trans hb₁))
  obtain ⟨a₂, ha₂⟩ := hsurj q.1.1
  obtain ⟨b₂, hb₂⟩ := hsurj q.1.2
  have h2 : a₂ ≠ b₂ := fun h ↦ q.2 (ha₂.symm.trans (congrArg φ h |>.trans hb₂))
  have hp_eq : ψ ⟨(a₁, b₁), h1⟩ = p := Subtype.ext (Prod.ext ha₁ hb₁)
  have hq_eq : ψ ⟨(a₂, b₂), h2⟩ = q := Subtype.ext (Prod.ext ha₂ hb₂)
  rw [← hp_eq, ← hq_eq]
  exact (hconnC.coe ⟨(a₁, b₁), h1⟩ ⟨(a₂, b₂), h2⟩).map ψ

/-- Every nontrivial finite connected graph not isomorphic to a path graph has Cartesian vertex
span at least `1`. -/
theorem one_le_cartesianVertexSpan_of_not_isPath [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hnot : ¬ ∃ n : ℕ, Nonempty (G ≃g pathGraph n)) :
    1 ≤ G.cartesianVertexSpan := by
  classical
  have := Fintype.ofFinite V
  have hconn_off : G.offDiagBoxSubgraph.Connected := by
    by_cases hdeg : ∃ c : V, 3 ≤ G.degree c
    · obtain ⟨c, hc⟩ := hdeg
      obtain ⟨T, hTle, hT, hTdeg⟩ := exists_spanning_isTree_of_adj_center hG c
      have hdegT : 3 ≤ T.degree c := by
        refine hc.trans ?_
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun y hy ↦
          (T.mem_neighborFinset c y).mpr (hTdeg y ((G.mem_neighborFinset c y).mp hy))
      have hconnT := offDiagBoxSubgraph_connected_of_isTree_three_le_degree hT hdegT
      obtain ⟨p₀, hp₀⟩ := hconnT.nonempty
      have : Nonempty G.offDiagBoxSubgraph.verts := ⟨⟨p₀, hp₀⟩⟩
      let incl : T.offDiagBoxSubgraph.coe →g G.offDiagBoxSubgraph.coe :=
        ⟨fun x ↦ x, fun ⟨h1, h2, hbox⟩ ↦ ⟨h1, h2, hbox.imp (fun ⟨a, b⟩ ↦ ⟨hTle a, b⟩)
          (fun ⟨a, b⟩ ↦ ⟨hTle a, b⟩)⟩⟩
      exact ⟨⟨fun p q ↦ (hconnT.coe p q).map incl⟩⟩
    · push Not at hdeg
      have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ Nat.lt_succ_iff.mp (hdeg v)
      have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦
        hnot ⟨Fintype.card V,
          ⟨(IsTree.mk hG hacyc).nonempty_iso_pathGraph_of_degree_le_two hdeg2 |>.some⟩⟩
      rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc
      push Not at hnot_acyc
      obtain ⟨u₀, c, hc⟩ := hnot_acyc
      exact offDiagBoxSubgraph_connected_of_cycle hG hdeg2 hc
  have hspan : G.offDiagBoxSubgraph.SpansBothFactors :=
    Subgraph.spansBothFactors_iff.mpr fun v ↦ by
      obtain ⟨w, hw⟩ := exists_ne v
      exact ⟨⟨w, hw.symm⟩, ⟨w, hw⟩⟩
  have hmin : 1 ≤ G.offDiagBoxSubgraph.projDistMin G :=
    (Subgraph.le_projDistMin_iff hconn_off.nonempty).mpr fun p hp ↦
      (hG p.1 p.2).pos_dist_of_ne hp
  exact hmin.trans (le_traversalVertexSpan_of_subgraph hG hconn_off hspan)

/-- Every nontrivial finite connected graph not isomorphic to a path graph has Cartesian
`1`-capacity at least `2`. -/
theorem two_le_cartesianCapacity_one_of_not_isPath [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (hnot : ¬ ∃ n : ℕ, Nonempty (G ≃g pathGraph n)) :
    2 ≤ cartesianCapacity G 1 :=
  (cartesianCapacity_one_eq_sSup_collisionFree hG
    (one_le_cartesianVertexSpan_of_not_isPath hG hnot)).2

/-- If `G.cartesianVertexSpan < d`, then `cartesianCapacity G d = 0`. -/
theorem cartesianCapacity_eq_zero_of_cartesianVertexSpan_lt [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {d : ℕ} (hlt : G.cartesianVertexSpan < d) :
    cartesianCapacity G d = 0 := by
  rw [cartesianCapacity_def]
  have hempty : {c : ℕ | ∃ (ℓ : ℕ) (F : Fin c → Fin (ℓ + 1) → V),
      IsPatientTour G F ∧ marchEDistMin G F = (d : ℕ∞)} = ∅ := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ℓ, F, htour, hdist⟩
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      rw [marchEDistMin_eq_top_of_le_one G (by omega) F] at hdist
      exact absurd hdist (by simp)
    let i₀ : Fin c := ⟨0, by omega⟩
    let i₁ : Fin c := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hpair : IsTraversalPair (G □ G) (pathGraph (ℓ + 1)) (F i₀) (F i₁) := by
      refine ⟨connected_pathGraph_add_one ℓ, htour.2 i₀, htour.2 i₁, fun x y hxy ↦ ?_⟩
      have hadj_step : ∀ t : Fin ℓ, (G □ G).AdjOrEq (F i₀ t.castSucc, F i₁ t.castSucc)
          (F i₀ t.succ, F i₁ t.succ) := fun t ↦ by
        obtain ⟨k, hadj, hstay⟩ := htour.1 t
        by_cases hk0 : k = i₀
        · subst hk0; exact Or.inl (boxProd_adj.mpr (Or.inl ⟨hadj, hstay i₁ hi01.symm⟩))
        · by_cases hk1 : k = i₁
          · subst hk1; exact Or.inl (boxProd_adj.mpr (Or.inr ⟨hadj, hstay i₀ (Ne.symm hk0)⟩))
          · exact Or.inr (Prod.ext (hstay i₀ (Ne.symm hk0)) (hstay i₁ (Ne.symm hk1)))
      rcases pathGraph_adj.mp hxy with hsucc | hpred
      · let t : Fin ℓ := ⟨x.val, by omega⟩
        have hx : x = t.castSucc := Fin.ext rfl
        have hy : y = t.succ := Fin.ext hsucc.symm
        rw [hx, hy]; exact hadj_step t
      · let t : Fin ℓ := ⟨y.val, by omega⟩
        have hy : y = t.castSucc := Fin.ext rfl
        have hx : x = t.succ := Fin.ext hpred.symm
        rw [hx, hy]; exact adjOrEq_symm (hadj_step t)
    have hle_span : G.pairDistMin (F i₀) (F i₁) ≤ G.cartesianVertexSpan :=
      le_csSup (traversalSpanSet_bddAbove hG (G □ G))
        (hpair.pairDistMin_mem_traversalSpanSet G)
    have hd_le : d ≤ G.pairDistMin (F i₀) (F i₁) := by
      rw [← Nat.cast_le (α := ℕ∞), Connected.coe_pairDistMin_eq_pairEDistMin hG]
      rw [← hdist, le_pairEDistMin_iff]
      intro t
      exact marchEDistMin_le G F hi01 t
    omega
  rw [hempty, csSup_empty]; rfl

end ToursAndCapacity

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: Cartesian vertex span
is `1` and Cartesian `1`-capacity equals `2`. -/
private theorem cartesianCapacity_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).cartesianVertexSpan = 1 ∧
      cartesianCapacity (⊤ : SimpleGraph (Fin 3)) 1 = 2 := by
  have hspan : (⊤ : SimpleGraph (Fin 3)).cartesianVertexSpan = 1 :=
    vertexSpan_top_fin_three_witness.2.2.1
  have hle : cartesianCapacity (⊤ : SimpleGraph (Fin 3)) 1 ≤ 2 := by
    simpa using cartesianCapacity_le_card_sub_one (G := (⊤ : SimpleGraph (Fin 3))) (d := 1) le_rfl
  have hge : 2 ≤ cartesianCapacity (⊤ : SimpleGraph (Fin 3)) 1 := by
    have hnot : ¬ ∃ n : ℕ, Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g pathGraph n) := by
      rintro ⟨n, ⟨e⟩⟩
      have hex1 : ∃ v : Fin n, (pathGraph n).degree v ≤ 1 := by
        have hconn : (pathGraph n).Connected := e.symm.connected_iff.mpr connected_top
        have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (connected_pathGraph.mp hconn)
        have : Nonempty (Fin n) := hconn.nonempty
        exact htree.isAcyclic.exists_degree_le_one
      obtain ⟨v, hv⟩ := hex1
      have hdeg' : (⊤ : SimpleGraph (Fin 3)).degree (e.symm v) = (pathGraph n).degree v := by
        rw [← e.degree_eq (e.symm v), e.apply_symm_apply]
      have hall2 : ∀ u : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree u = 2 := by decide
      rw [hall2] at hdeg'
      omega
    exact two_le_cartesianCapacity_one_of_not_isPath connected_top hnot
  exact ⟨hspan, le_antisymm hle hge⟩

/-- Concrete sharpness witness on `pathGraph 4`: its Cartesian vertex span vanishes (`0`), so
`cartesianCapacity` at `d = 1` vanishes (`0`). -/
private theorem cartesianCapacity_pathGraph_four_zero_witness :
    (pathGraph 4).cartesianVertexSpan = 0 ∧ cartesianCapacity (pathGraph 4) 1 = 0 :=
  ⟨cartesianVertexSpan_pathGraph 4,
    cartesianCapacity_eq_zero_of_cartesianVertexSpan_lt
      (connected_pathGraph.mpr (by decide)) (by rw [cartesianVertexSpan_pathGraph]; decide)⟩

end Witnesses

end PaperLib.SimpleGraph
