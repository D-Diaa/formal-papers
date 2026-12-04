module

public import PaperLib.Combinatorics.Hypergraph.TightComponent

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Closed Smooth Cluster-Tuple Tours in Tight Components

Given a `k`-uniform hypergraph `H` (`3 ≤ k`) on `Fin t`, a base hyperedge `e₀ ∈ H.edges`, and a
finite subset `E_supp ⊆ H.edges` of hyperedges tightly connected to `e₀` in `H`:

1. **Spliced `k`-windows and smooth transitions (`ccSpliceTuple`, `ccSmoothStep`)**: two injective
   `k`-tuples `w₁, w₂ : Fin k → Fin t` form a smooth step in `H` if every contiguous length-`k`
   window across `w₁ ++ w₂` (`s : Fin (k + 1)`) is injective and has finset image in `H.edges`.
2. **Closed smooth tour (`exists_closedSmoothTour`)**: loop-erased tight walks of length `≤ 2 ^ t`,
   uniform-length round-trip excursions from `e₀`, single-coordinate tuple lifting `ccNextTuple`,
   and pigeonhole closure over `Fin (k ^ k + 1)` produce a cyclic tour `W : Fin L → (Fin k → Fin t)`
   (`2 ≤ L ≤ 2 * (k ^ k) * (2 ^ t + 1) ^ 2`) with an injective index map `visitIdx : E_supp → Fin L`
   satisfying `univ.image (W (visitIdx e)) = e.1`.
3. **Multiplicity expansion (`exists_expandedSmoothTour`)**: expanding each tour slot `q : Fin L`
   into `cnt3 q` steps of size `3` (`5 * k` vertices) and `cnt4 q` steps of size `4` (`6 * k`
   vertices) preserves cyclic smooth transitions and realizes exact step-length sum
   `∑ q, (5 * cnt3 q + 6 * cnt4 q)`.

## Main declarations

- `Combinatorics.ccSpliceTuple`, `Combinatorics.ccSmoothStep`, `Combinatorics.ccSmoothStep_self`
- `Combinatorics.ccNextTuple`, `Combinatorics.exists_closedSmoothTour`
- `Combinatorics.exists_expandedSmoothTour`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph

section TourWalk

/-- The `s`-th contiguous length-`k` window (`s : Fin (k + 1)`) across the concatenation of two
`k`-tuples `w₁, w₂ : Fin k → Fin t`. -/
def ccSpliceTuple {k t : ℕ} (w₁ w₂ : Fin k → Fin t) (s : Fin (k + 1)) (r : Fin k) : Fin t :=
  if h : s.1 + r.1 < k then
    w₁ ⟨s.1 + r.1, h⟩
  else
    w₂ ⟨s.1 + r.1 - k, by omega⟩

/-- Pointwise evaluation of `ccSpliceTuple w₁ w₂ s r`. -/
@[grind =] lemma ccSpliceTuple_apply {k t : ℕ} (w₁ w₂ : Fin k → Fin t)
    (s : Fin (k + 1)) (r : Fin k) :
    ccSpliceTuple w₁ w₂ s r =
      if h : s.1 + r.1 < k then w₁ ⟨s.1 + r.1, h⟩ else w₂ ⟨s.1 + r.1 - k, by omega⟩ :=
  rfl

/-- Two `k`-tuples `w₁, w₂ : Fin k → Fin t` form a **smooth step** in `H` if every contiguous
`k`-window `ccSpliceTuple w₁ w₂ s` (`s : Fin (k + 1)`) is injective and has finset image in
`H.edges`. -/
def ccSmoothStep {k t : ℕ} (H : UniformHypergraph k (Fin t)) (w₁ w₂ : Fin k → Fin t) : Prop :=
  ∀ s : Fin (k + 1),
    Function.Injective (ccSpliceTuple w₁ w₂ s) ∧ univ.image (ccSpliceTuple w₁ w₂ s) ∈ H.edges

/-- Characterization of `ccSmoothStep H w₁ w₂`. -/
@[simp, grind =] lemma ccSmoothStep_iff {k t : ℕ} {H : UniformHypergraph k (Fin t)}
    {w₁ w₂ : Fin k → Fin t} :
    ccSmoothStep H w₁ w₂ ↔
      ∀ s : Fin (k + 1),
        Function.Injective (ccSpliceTuple w₁ w₂ s) ∧
          univ.image (ccSpliceTuple w₁ w₂ s) ∈ H.edges :=
  Iff.rfl

private def rotIdx {k : ℕ} (s : Fin (k + 1)) (r : Fin k) : Fin k :=
  if h : s.1 + r.1 < k then
    ⟨s.1 + r.1, h⟩
  else
    ⟨s.1 + r.1 - k, by omega⟩

private lemma injective_rotIdx {k : ℕ} (s : Fin (k + 1)) : Function.Injective (rotIdx s) := by
  intro r₁ r₂ hEq
  have hval : (rotIdx s r₁).1 = (rotIdx s r₂).1 := congrArg Fin.val hEq
  dsimp [rotIdx] at hval
  have hs := s.2
  have hr₁ := r₁.2
  have hr₂ := r₂.2
  split_ifs at hval with h1 h2 h2'
  · dsimp only at hval
    exact Fin.ext (by omega)
  · dsimp only at hval
    omega
  · dsimp only at hval
    omega
  · dsimp only at hval
    exact Fin.ext (by omega)

/-- Repeating any injective edge enumeration `w` of `H` forms a smooth step `ccSmoothStep H w w`. -/
lemma ccSmoothStep_self {k t : ℕ} {H : UniformHypergraph k (Fin t)} {w : Fin k → Fin t}
    (hw_inj : Function.Injective w) (hw_mem : univ.image w ∈ H.edges) :
    ccSmoothStep H w w := by
  intro s
  have hcomp : ccSpliceTuple w w s = w ∘ rotIdx s := by
    funext r
    dsimp [ccSpliceTuple, rotIdx]
    split_ifs with hlt
    · rfl
    · rfl
  have hinj_rot : Function.Injective (rotIdx s) := injective_rotIdx s
  have hrot_univ : univ.image (rotIdx s) = (univ : Finset (Fin k)) :=
    eq_univ_of_card _ (by rw [card_image_of_injective _ hinj_rot, card_univ])
  rw [hcomp]
  exact ⟨hw_inj.comp hinj_rot, by rwa [← image_image, hrot_univ]⟩

/-- Single-coordinate tight-step tuple update sending an enumeration `w` of `I₁` to an enumeration
of a tightly adjacent hyperedge `I₂`. -/
noncomputable def ccNextTuple {k t : ℕ} (I₁ I₂ : Finset (Fin t)) (w : Fin k → Fin t) :
    Fin k → Fin t :=
  if h : (I₁ \ I₂).Nonempty ∧ (I₂ \ I₁).Nonempty then
    fun r ↦ if w r = h.1.choose then h.2.choose else w r
  else
    w

private lemma ccNextTuple_spec {k t : ℕ} {H : UniformHypergraph k (Fin t)}
    {I₁ I₂ : Finset (Fin t)} (hI₁ : I₁ ∈ H.edges) (hI₂ : I₂ ∈ H.edges)
    (hstep : TightStep k I₁ I₂) {w : Fin k → Fin t} (hw_inj : Function.Injective w)
    (hw_img : univ.image w = I₁) :
    Function.Injective (ccNextTuple I₁ I₂ w) ∧
      univ.image (ccNextTuple I₁ I₂ w) = I₂ ∧
      ccSmoothStep H w (ccNextTuple I₁ I₂ w) := by
  have hc1 : #I₁ = k := H.edge_card I₁ hI₁
  have hc2 : #I₂ = k := H.edge_card I₂ hI₂
  by_cases hEq : I₁ = I₂
  · subst hEq
    have hnot : ¬ ((I₁ \ I₁).Nonempty ∧ (I₁ \ I₁).Nonempty) := by
      rw [sdiff_self]
      exact fun ⟨hne, _⟩ ↦ not_nonempty_empty hne
    have hnext : ccNextTuple I₁ I₁ w = w := by
      dsimp [ccNextTuple]
      simp only [hnot, ↓reduceDIte]
    rw [hnext]
    exact ⟨hw_inj, hw_img, ccSmoothStep_self hw_inj (hw_img ▸ hI₁)⟩
  · have hne12 : (I₁ \ I₂).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      exact hEq (eq_of_subset_of_card_le hem (by rw [hc1, hc2]))
    have hne21 : (I₂ \ I₁).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
      exact hEq (eq_of_subset_of_card_le hem (by rw [hc1, hc2])).symm
    have hboth : (I₁ \ I₂).Nonempty ∧ (I₂ \ I₁).Nonempty := ⟨hne12, hne21⟩
    set i_drop := hboth.1.choose
    set i_new := hboth.2.choose
    have hdrop_mem : i_drop ∈ I₁ \ I₂ := hboth.1.choose_spec
    have hnew_mem : i_new ∈ I₂ \ I₁ := hboth.2.choose_spec
    obtain ⟨hdrop_I₁, hdrop_not_I₂⟩ := mem_sdiff.mp hdrop_mem
    obtain ⟨hnew_I₂, hnew_not_I₁⟩ := mem_sdiff.mp hnew_mem
    set w' := ccNextTuple I₁ I₂ w
    have hw'_eq : w' = fun r ↦ if w r = i_drop then i_new else w r :=
      dite_eq_left_of_eq_true (eq_true hboth)
    obtain ⟨r₀, _, hr₀⟩ := mem_image.mp (hw_img.symm ▸ hdrop_I₁)
    have hw'_r₀ : ∀ r : Fin k, w' r = if r = r₀ then i_new else w r := by
      intro r
      rw [congrFun hw'_eq r]
      by_cases hr : r = r₀
      · subst hr
        simp only [hr₀, ↓reduceIte]
      · have hne_w : w r ≠ i_drop := fun h ↦ hr (hw_inj (h.trans hr₀.symm))
        simp only [hr, hne_w, ↓reduceIte]
    have hw'_inj : Function.Injective w' := by
      intro r₁ r₂ hEq_w
      rw [hw'_r₀ r₁, hw'_r₀ r₂] at hEq_w
      by_cases h1 : r₁ = r₀
      · by_cases h2 : r₂ = r₀
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at hEq_w
          have hm : w r₂ ∈ I₁ := hw_img ▸ mem_image_of_mem w (mem_univ r₂)
          exact (hnew_not_I₁ (hEq_w ▸ hm)).elim
      · by_cases h2 : r₂ = r₀
        · simp only [h1, h2, ↓reduceIte] at hEq_w
          have hm : w r₁ ∈ I₁ := hw_img ▸ mem_image_of_mem w (mem_univ r₁)
          exact (hnew_not_I₁ (hEq_w.symm ▸ hm)).elim
        · simp only [h1, h2, ↓reduceIte] at hEq_w
          exact hw_inj hEq_w
    have hsdiff_card : #(I₁ \ I₂) ≤ 1 := by
      have hsum := card_sdiff_add_card_inter I₁ I₂
      have hint : k - 1 ≤ #(I₁ ∩ I₂) := tightStep_iff.mp hstep
      omega
    have hw'_sub : univ.image w' ⊆ I₂ := by
      intro x hx
      rcases mem_image.mp hx with ⟨r, _, rfl⟩
      rw [hw'_r₀ r]
      by_cases hr : r = r₀
      · simp only [hr, ↓reduceIte]
        exact hnew_I₂
      · simp only [hr, ↓reduceIte]
        have hwr_I₁ : w r ∈ I₁ := hw_img ▸ mem_image_of_mem w (mem_univ r)
        have hwr_ne : w r ≠ i_drop := fun h ↦ hr (hw_inj (h.trans hr₀.symm))
        by_contra hnot2
        have hwr_sd : w r ∈ I₁ \ I₂ := mem_sdiff.mpr ⟨hwr_I₁, hnot2⟩
        have hpair_sub : ({w r, i_drop} : Finset (Fin t)) ⊆ I₁ \ I₂ := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz2
          · exact hwr_sd
          · exact (mem_singleton.mp hz2) ▸ hdrop_mem
        have hpair_le : #({w r, i_drop} : Finset (Fin t)) ≤ #(I₁ \ I₂) := card_le_card hpair_sub
        rw [card_pair hwr_ne] at hpair_le
        omega
    have hw'_img : univ.image w' = I₂ :=
      eq_of_subset_of_card_le hw'_sub
        (by rw [card_image_of_injective _ hw'_inj, card_univ, Fintype.card_fin, hc2])
    refine ⟨hw'_inj, hw'_img, fun s ↦ ?_⟩
    by_cases hs : s.1 ≤ r₀.1
    · have hsp_eq : ccSpliceTuple w w' s = ccSpliceTuple w w s := by
        funext r
        dsimp [ccSpliceTuple]
        split_ifs with hlt
        · rfl
        · rw [hw'_r₀]
          have hne_r : (⟨s.1 + r.1 - k, by omega⟩ : Fin k) ≠ r₀ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            have hr_lt := r.2
            omega
          simp only [hne_r, ↓reduceIte]
      rw [hsp_eq]
      exact ccSmoothStep_self hw_inj (hw_img ▸ hI₁) s
    · have hsp_eq : ccSpliceTuple w w' s = ccSpliceTuple w' w' s := by
        funext r
        dsimp [ccSpliceTuple]
        split_ifs with hlt
        · rw [hw'_r₀]
          have hne_r : (⟨s.1 + r.1, hlt⟩ : Fin k) ≠ r₀ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          simp only [hne_r, ↓reduceIte]
        · rfl
      rw [hsp_eq]
      exact ccSmoothStep_self hw'_inj (hw'_img ▸ hI₂) s

private lemma exists_inj_tightWalk {k t : ℕ} {H : UniformHypergraph k (Fin t)}
    {e₁ e₂ : Finset (Fin t)} (hconn : H.TightlyConnected e₁ e₂) :
    ∃ (m : ℕ) (f : Fin (m + 1) → Finset (Fin t)),
      m + 1 ≤ 2 ^ t ∧
      Function.Injective f ∧
      f ⟨0, Nat.zero_lt_succ m⟩ = e₁ ∧
      f ⟨m, Nat.lt_succ_self m⟩ = e₂ ∧
      (∀ i : Fin (m + 1), f i ∈ H.edges) ∧
      (∀ i : Fin m,
        TightStep k (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
  obtain ⟨he₁, he₂, hrtg⟩ := tightlyConnected_iff.mp hconn
  clear hconn he₂
  suffices hex : ∃ (m : ℕ) (f : Fin (m + 1) → Finset (Fin t)),
      Function.Injective f ∧
      f ⟨0, Nat.zero_lt_succ m⟩ = e₁ ∧
      f ⟨m, Nat.lt_succ_self m⟩ = e₂ ∧
      (∀ i : Fin (m + 1), f i ∈ H.edges) ∧
      (∀ i : Fin m,
        TightStep k (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) by
    obtain ⟨m, f, hinj, hf0, hfm, hmem, hst⟩ := hex
    have hcard_le : m + 1 ≤ 2 ^ t := by
      calc m + 1 = #(univ : Finset (Fin (m + 1))) := by rw [card_univ, Fintype.card_fin]
        _ = #(univ.image f) := (card_image_of_injective univ hinj).symm
        _ ≤ #((univ : Finset (Fin t)).powerset) :=
            card_le_card fun e he ↦ mem_powerset.mpr (subset_univ e)
        _ = 2 ^ t := by rw [card_powerset, card_univ, Fintype.card_fin]
    exact ⟨m, f, hcard_le, hinj, hf0, hfm, hmem, hst⟩
  induction hrtg with
  | refl =>
    refine ⟨0, fun _ ↦ e₁, fun i₁ i₂ _ ↦ Fin.ext (by omega), rfl, rfl, fun _ ↦ he₁,
      fun i ↦ Fin.elim0 i⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, f, hinj, hf0, hfm, hmem, hst⟩ := ih
    by_cases hex_c : ∃ i₀ : Fin (m + 1), f i₀ = c
    · obtain ⟨i₀, hi₀⟩ := hex_c
      let f' : Fin (i₀.1 + 1) → Finset (Fin t) := fun j ↦ f ⟨j.1, by omega⟩
      refine ⟨i₀.1, f', fun j₁ j₂ hEq ↦ ?_, hf0, hi₀, fun j ↦ hmem ⟨j.1, by omega⟩,
        fun j ↦ hst ⟨j.1, by omega⟩⟩
      have hv := congrArg Fin.val (hinj hEq)
      dsimp only at hv
      exact Fin.ext hv
    · let f' : Fin (m + 2) → Finset (Fin t) := fun j ↦
        if h : j.1 < m + 1 then f ⟨j.1, h⟩ else c
      refine ⟨m + 1, f', fun j₁ j₂ hEq ↦ ?_, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · dsimp [f'] at hEq
        split_ifs at hEq with h1 h2 h2'
        · have hv := congrArg Fin.val (hinj hEq)
          dsimp only at hv
          exact Fin.ext hv
        · exact (hex_c ⟨⟨j₁.1, h1⟩, hEq⟩).elim
        · exact (hex_c ⟨⟨j₂.1, h2'⟩, hEq.symm⟩).elim
        · exact Fin.ext (by omega)
      · exact (dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ m))).trans hf0
      · dsimp [f']
        have hnot : ¬ (m + 1 < m + 1) := lt_irrefl _
        simp only [hnot, ↓reduceDIte]
      · dsimp [f']
        split_ifs with hlt
        · exact hmem ⟨j.1, hlt⟩
        · exact hbc.2.1
      · have hj1 : j.1 < m + 1 := j.2
        have hleft : f' ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = f j :=
          dite_eq_left_of_eq_true (eq_true hj1)
        rw [hleft]
        by_cases hj2 : j.1 + 1 < m + 1
        · have hright : f' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = f ⟨j.1 + 1, hj2⟩ :=
            dite_eq_left_of_eq_true (eq_true hj2)
          rw [hright]
          exact hst ⟨j.1, by omega⟩
        · have hright : f' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ = c := by
            dsimp [f']
            simp only [hj2, ↓reduceDIte]
          have hjm : j = ⟨m, Nat.lt_succ_self m⟩ := by
            apply Fin.ext
            dsimp only
            omega
          rw [hright, hjm, hfm]
          exact tightStep_iff.mpr hbc.2.2

private noncomputable def ccWalkTuple {k t : ℕ} (E_seq : ℕ → Finset (Fin t))
    (w₀ : Fin k → Fin t) : ℕ → (Fin k → Fin t)
  | 0 => w₀
  | n + 1 => ccNextTuple (E_seq n) (E_seq (n + 1)) (ccWalkTuple E_seq w₀ n)

private lemma ccWalkTuple_spec {k t : ℕ} {H : UniformHypergraph k (Fin t)}
    {E_seq : ℕ → Finset (Fin t)} (hmem : ∀ n : ℕ, E_seq n ∈ H.edges)
    (hstep : ∀ n : ℕ, TightStep k (E_seq n) (E_seq (n + 1)))
    {w₀ : Fin k → Fin t} (hw₀_inj : Function.Injective w₀) (hw₀_img : univ.image w₀ = E_seq 0) :
    ∀ n : ℕ, Function.Injective (ccWalkTuple E_seq w₀ n) ∧
      univ.image (ccWalkTuple E_seq w₀ n) = E_seq n ∧
      ccSmoothStep H (ccWalkTuple E_seq w₀ n) (ccWalkTuple E_seq w₀ (n + 1))
  | 0 => by
    have hnx := ccNextTuple_spec (hmem 0) (hmem 1) (hstep 0) hw₀_inj hw₀_img
    exact ⟨hw₀_inj, hw₀_img, hnx.2.2⟩
  | n + 1 => by
    obtain ⟨hinj_n, himg_n, _⟩ := ccWalkTuple_spec hmem hstep hw₀_inj hw₀_img n
    obtain ⟨hinj_s, himg_s, _⟩ :=
      ccNextTuple_spec (hmem n) (hmem (n + 1)) (hstep n) hinj_n himg_n
    have hnx := ccNextTuple_spec (hmem (n + 1)) (hmem (n + 2)) (hstep (n + 1)) hinj_s himg_s
    exact ⟨hinj_s, himg_s, hnx.2.2⟩

/-- **Closed smooth cluster-tuple tour**: for every `3 ≤ k`, hypergraph `H` on `Fin t`, base edge
`e₀ ∈ H.edges`, and set `E_supp` of hyperedges tightly connected to `e₀` in `H`, there exists a
closed smooth tour `W : Fin L → (Fin k → Fin t)` (`2 ≤ L ≤ 2 * (k ^ k) * (2 ^ t + 1) ^ 2`) together
with an injective visit index `visitIdx : E_supp → Fin L` realizing `univ.image (W (visitIdx e)) =
e.1`. -/
theorem exists_closedSmoothTour {k t : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin t)) {e₀ : Finset (Fin t)} (he₀ : e₀ ∈ H.edges)
    (E_supp : Finset (Finset (Fin t)))
    (hsupp : ∀ e ∈ E_supp, H.TightlyConnected e₀ e) :
    ∃ (L : ℕ) (W : Fin L → (Fin k → Fin t)) (visitIdx : E_supp → Fin L),
      2 ≤ L ∧
      L ≤ 2 * (k ^ k) * (2 ^ t + 1) ^ 2 ∧
      Function.Injective visitIdx ∧
      (∀ q : Fin L, Function.Injective (W q) ∧ univ.image (W q) ∈ H.edges) ∧
      (∀ q : Fin L,
        ccSmoothStep H (W q) (W ⟨(q.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt q.2)⟩)) ∧
      (∀ e : E_supp, univ.image (W (visitIdx e)) = e.1) := by
  classical
  have he₀_card : #e₀ = k := H.edge_card e₀ he₀
  have hself_e₀ : TightStep k e₀ e₀ := tightStep_self_of_card (by omega)
  let M₀ : ℕ := 2 ^ t
  have hM₀_pos : 1 ≤ M₀ := Nat.one_le_pow t 2 (by omega)
  have hex_exc : ∀ e : E_supp, ∃ g : Fin (2 * M₀) → Finset (Fin t),
      g ⟨0, by omega⟩ = e₀ ∧
      g ⟨2 * M₀ - 1, by omega⟩ = e₀ ∧
      g ⟨M₀ - 1, by omega⟩ = e.1 ∧
      (∀ i : Fin (2 * M₀), g i ∈ H.edges) ∧
      (∀ i : ℕ, (hi : i + 1 < 2 * M₀) →
        TightStep k (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) := by
    intro e
    obtain ⟨m, f, hm_le, _, hf0, hfm, hf_mem, hf_st⟩ := exists_inj_tightWalk (hsupp e.1 e.2)
    have he_mem : e.1 ∈ H.edges := (tightlyConnected_iff.mp (hsupp e.1 e.2)).2.1
    have he_card : #e.1 = k := H.edge_card e.1 he_mem
    have he_self : TightStep k e.1 e.1 := tightStep_self_of_card (by omega)
    let go : Fin M₀ → Finset (Fin t) := fun j ↦
      if h : j.1 < m + 1 then f ⟨j.1, h⟩ else e.1
    have hgo_0 : go ⟨0, hM₀_pos⟩ = e₀ :=
      (dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ m))).trans hf0
    have hgo_end : go ⟨M₀ - 1, by omega⟩ = e.1 := by
      dsimp [go]
      split_ifs with hlt
      · have hjm : (⟨M₀ - 1, hlt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext
          dsimp only
          omega
        rw [hjm, hfm]
      · rfl
    have hgo_mem : ∀ j : Fin M₀, go j ∈ H.edges := by
      intro j
      dsimp [go]
      split_ifs with hlt
      · exact hf_mem ⟨j.1, hlt⟩
      · exact he_mem
    have hgo_st : ∀ j : ℕ, (hj : j + 1 < M₀) →
        TightStep k (go ⟨j, by omega⟩) (go ⟨j + 1, hj⟩) := by
      intro j hj
      dsimp [go]
      by_cases h1 : j < m + 1
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : j + 1 < m + 1
        · simp only [h2, ↓reduceDIte]
          exact hf_st ⟨j, by omega⟩
        · simp only [h2, ↓reduceDIte]
          have hjm : (⟨j, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
            apply Fin.ext
            dsimp only
            omega
          rw [hjm, hfm]
          exact he_self
      · have h2 : ¬ (j + 1 < m + 1) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact he_self
    let g : Fin (2 * M₀) → Finset (Fin t) := fun i ↦
      if h : i.1 < M₀ then go ⟨i.1, h⟩ else go ⟨2 * M₀ - 1 - i.1, by omega⟩
    refine ⟨g, (dite_eq_left_of_eq_true (eq_true hM₀_pos)).trans hgo_0, ?_, ?_,
      fun i ↦ ?_, fun i hi ↦ ?_⟩
    · dsimp [g]
      have hnot : ¬ (2 * M₀ - 1 < M₀) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨2 * M₀ - 1 - (2 * M₀ - 1), by omega⟩ : Fin M₀) = ⟨0, hM₀_pos⟩ := by
        apply Fin.ext
        dsimp only
        omega
      rw [hidx, hgo_0]
    · dsimp [g]
      have hlt : M₀ - 1 < M₀ := by omega
      simp only [hlt, ↓reduceDIte]
      exact hgo_end
    · dsimp [g]
      split_ifs with hlt
      · exact hgo_mem ⟨i.1, hlt⟩
      · exact hgo_mem ⟨2 * M₀ - 1 - i.1, by omega⟩
    · dsimp [g]
      by_cases h1 : i < M₀
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : i + 1 < M₀
        · simp only [h2, ↓reduceDIte]
          exact hgo_st i h2
        · simp only [h2, ↓reduceDIte]
          have hi1 : (⟨i, h1⟩ : Fin M₀) = ⟨M₀ - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            omega
          have hi2 : (⟨2 * M₀ - 1 - (i + 1), by omega⟩ : Fin M₀) = ⟨M₀ - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            omega
          rw [hi1, hi2, hgo_end]
          exact he_self
      · have h2 : ¬ (i + 1 < M₀) := by omega
        simp only [h1, h2, ↓reduceDIte]
        let u := 2 * M₀ - 1 - (i + 1)
        have hu_lt : u + 1 < M₀ := by omega
        have hi1 : (⟨2 * M₀ - 1 - i, by omega⟩ : Fin M₀) = ⟨u + 1, hu_lt⟩ := by
          apply Fin.ext
          dsimp [u]
          omega
        have hi2 : (⟨2 * M₀ - 1 - (i + 1), by omega⟩ : Fin M₀) = ⟨u, by omega⟩ := rfl
        rw [hi1, hi2]
        exact tightStep_symm (hgo_st u hu_lt)
  choose g_exc hg_exc using hex_exc
  let S_card : ℕ := #E_supp
  have hS_le : S_card ≤ M₀ := by
    calc #E_supp ≤ #((univ : Finset (Fin t)).powerset) :=
          card_le_card fun e _ ↦ mem_powerset.mpr (subset_univ e)
      _ = 2 ^ t := by rw [card_powerset, card_univ, Fintype.card_fin]
  let e_enum : Fin S_card ≃ E_supp := (Fintype.equivFinOfCardEq (Fintype.card_coe E_supp)).symm
  let L_base : ℕ := if S_card = 0 then 2 else S_card * (2 * M₀)
  have hLb_ge2 : 2 ≤ L_base := by
    dsimp [L_base]
    split_ifs with h0
    · omega
    · have h1 : 1 ≤ S_card := by omega
      calc 2 = 1 * (2 * 1) := by ring
        _ ≤ S_card * (2 * M₀) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 hM₀_pos)
  have hLb_le : L_base ≤ 2 * (M₀ + 1) ^ 2 := by
    dsimp [L_base]
    split_ifs with h0
    · nlinarith
    · nlinarith
  let E_base : Fin L_base → Finset (Fin t) := fun q ↦
    if h0 : S_card = 0 then
      e₀
    else
      have hq_div : q.1 / (2 * M₀) < S_card := by
        have hq_lt : q.1 < S_card * (2 * M₀) := by simpa [L_base, h0] using q.2
        rw [mul_comm] at hq_lt
        exact Nat.div_lt_of_lt_mul hq_lt
      g_exc (e_enum ⟨q.1 / (2 * M₀), hq_div⟩) ⟨q.1 % (2 * M₀), Nat.mod_lt _ (by omega)⟩
  have hEb_mem : ∀ q : Fin L_base, E_base q ∈ H.edges := by
    intro q
    dsimp [E_base]
    split_ifs with h0
    · exact he₀
    · exact (hg_exc _).2.2.2.1 _
  have hEb_0 : E_base ⟨0, by omega⟩ = e₀ := by
    dsimp [E_base]
    split_ifs with h0
    · rfl
    · exact (hg_exc _).1
  have hEb_last : E_base ⟨L_base - 1, by omega⟩ = e₀ := by
    dsimp [E_base]
    split_ifs with h0
    · rfl
    · have hmod : (L_base - 1) % (2 * M₀) = 2 * M₀ - 1 := by
        have hLb_eq : L_base = (S_card - 1) * (2 * M₀) + 2 * M₀ := by
          dsimp [L_base]
          simp only [h0, ↓reduceIte]
          have hs1 : S_card = (S_card - 1) + 1 := by omega
          conv_lhs => rw [hs1]
          ring
        have hsub_eq : L_base - 1 = (2 * M₀ - 1) + (S_card - 1) * (2 * M₀) := by omega
        rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hidx : (⟨(L_base - 1) % (2 * M₀), Nat.mod_lt _ (by omega)⟩ : Fin (2 * M₀)) =
          ⟨2 * M₀ - 1, by omega⟩ := Fin.ext hmod
      rw [hidx]
      exact (hg_exc _).2.1
  have hEb_step : ∀ q : ℕ, (hq : q + 1 < L_base) →
      TightStep k (E_base ⟨q, by omega⟩) (E_base ⟨q + 1, hq⟩) := by
    intro q hq
    dsimp [E_base]
    split_ifs with h0
    · exact hself_e₀
    · by_cases hmod_lt : q % (2 * M₀) + 1 < 2 * M₀
      · have hdiv_eq : (q + 1) / (2 * M₀) = q / (2 * M₀) := by
          have hq_decomp := (Nat.div_add_mod q (2 * M₀)).symm
          have hq1 : q + 1 = (q % (2 * M₀) + 1) + (2 * M₀) * (q / (2 * M₀)) := by omega
          rw [hq1, mul_comm (2 * M₀), Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt hmod_lt, zero_add]
        have hmod_eq : (q + 1) % (2 * M₀) = q % (2 * M₀) + 1 := by
          have hq_decomp := (Nat.div_add_mod q (2 * M₀)).symm
          rw [mul_comm] at hq_decomp
          have hq1 : q + 1 = (q % (2 * M₀) + 1) + (q / (2 * M₀)) * (2 * M₀) := by omega
          rw [hq1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
        have he_eq : ∀ (h1 : (q + 1) / (2 * M₀) < S_card) (h2 : q / (2 * M₀) < S_card),
            (⟨(q + 1) / (2 * M₀), h1⟩ : Fin S_card) = ⟨q / (2 * M₀), h2⟩ :=
          fun _ _ ↦ Fin.ext hdiv_eq
        have hi_eq : ∀ (h1 : (q + 1) % (2 * M₀) < 2 * M₀),
            (⟨(q + 1) % (2 * M₀), h1⟩ : Fin (2 * M₀)) = ⟨q % (2 * M₀) + 1, hmod_lt⟩ :=
          fun _ ↦ Fin.ext hmod_eq
        rw [he_eq _ _, hi_eq _]
        exact (hg_exc _).2.2.2.2 (q % (2 * M₀)) hmod_lt
      · have hmod_ub : q % (2 * M₀) < 2 * M₀ := Nat.mod_lt q (by omega)
        have hmod1 : q % (2 * M₀) = 2 * M₀ - 1 := by omega
        have hmod2 : (q + 1) % (2 * M₀) = 0 := by
          have hq_decomp := (Nat.div_add_mod q (2 * M₀)).symm
          rw [mul_comm] at hq_decomp
          have hq1 : q + 1 = (q / (2 * M₀) + 1) * (2 * M₀) := by
            calc q + 1 = (q / (2 * M₀)) * (2 * M₀) + (q % (2 * M₀) + 1) := by omega
              _ = (q / (2 * M₀)) * (2 * M₀) + 2 * M₀ := by omega
              _ = (q / (2 * M₀) + 1) * (2 * M₀) := by ring
          rw [hq1, Nat.mul_mod_left]
        have hi1 : ∀ (h1 : q % (2 * M₀) < 2 * M₀),
            (⟨q % (2 * M₀), h1⟩ : Fin (2 * M₀)) = ⟨2 * M₀ - 1, by omega⟩ :=
          fun _ ↦ Fin.ext hmod1
        have hi2 : ∀ (h1 : (q + 1) % (2 * M₀) < 2 * M₀),
            (⟨(q + 1) % (2 * M₀), h1⟩ : Fin (2 * M₀)) = ⟨0, by omega⟩ :=
          fun _ ↦ Fin.ext hmod2
        rw [hi1 _, hi2 _, (hg_exc _).2.1, (hg_exc _).1]
        exact hself_e₀
  let E_seq : ℕ → Finset (Fin t) := fun n ↦ E_base ⟨n % L_base, Nat.mod_lt _ (by omega)⟩
  have hEs_mem : ∀ n : ℕ, E_seq n ∈ H.edges := fun n ↦ hEb_mem _
  have hEs_0 : E_seq 0 = e₀ := by
    dsimp [E_seq]
    exact hEb_0
  have hEs_step : ∀ n : ℕ, TightStep k (E_seq n) (E_seq (n + 1)) := by
    intro n
    dsimp [E_seq]
    by_cases hlt : n % L_base + 1 < L_base
    · have hmod : (n + 1) % L_base = n % L_base + 1 := by
        have hn := (Nat.div_add_mod n L_base).symm
        rw [mul_comm] at hn
        have hn1 : n + 1 = (n % L_base + 1) + (n / L_base) * L_base := by omega
        rw [hn1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      have hi : ∀ (h1 : (n + 1) % L_base < L_base),
          (⟨(n + 1) % L_base, h1⟩ : Fin L_base) = ⟨n % L_base + 1, hlt⟩ :=
        fun _ ↦ Fin.ext hmod
      rw [hi _]
      exact hEb_step (n % L_base) hlt
    · have hm1 : n % L_base = L_base - 1 := by
        have h := Nat.mod_lt n (by omega : 0 < L_base)
        omega
      have hm2 : (n + 1) % L_base = 0 := by
        have hn := (Nat.div_add_mod n L_base).symm
        rw [mul_comm] at hn
        have hn1 : n + 1 = (n / L_base + 1) * L_base := by
          calc n + 1 = (n / L_base) * L_base + (n % L_base + 1) := by omega
            _ = (n / L_base) * L_base + L_base := by omega
            _ = (n / L_base + 1) * L_base := by ring
        rw [hn1, Nat.mul_mod_left]
      have hi1 : ∀ (h1 : n % L_base < L_base),
          (⟨n % L_base, h1⟩ : Fin L_base) = ⟨L_base - 1, by omega⟩ := fun _ ↦ Fin.ext hm1
      have hi2 : ∀ (h1 : (n + 1) % L_base < L_base),
          (⟨(n + 1) % L_base, h1⟩ : Fin L_base) = ⟨0, by omega⟩ := fun _ ↦ Fin.ext hm2
      rw [hi1 _, hi2 _, hEb_last, hEb_0]
      exact hself_e₀
  let e₀_eq : Fin k ≃ e₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, he₀_card])).symm
  let w₀ : Fin k → Fin t := fun r ↦ (e₀_eq r).1
  have hw₀_inj : Function.Injective w₀ := fun _ _ hEq ↦ e₀_eq.injective (Subtype.ext hEq)
  have hw₀_img : univ.image w₀ = e₀ := by
    ext x
    simp only [w₀, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨r, h⟩ ↦ h ▸ (e₀_eq r).2, fun hx ↦ ⟨e₀_eq.symm ⟨x, hx⟩, by simp⟩⟩
  have hwalk := ccWalkTuple_spec hEs_mem hEs_step hw₀_inj (hw₀_img.trans hEs_0.symm)
  have hlap_img : ∀ m : ℕ, univ.image (ccWalkTuple E_seq w₀ (m * L_base)) = e₀ := by
    intro m
    rw [(hwalk (m * L_base)).2.1]
    dsimp [E_seq]
    have hmod : ∀ (h1 : (m * L_base) % L_base < L_base),
        (⟨(m * L_base) % L_base, h1⟩ : Fin L_base) = ⟨0, by omega⟩ :=
      fun _ ↦ Fin.ext (Nat.mul_mod_left m L_base)
    rw [hmod _, hEb_0]
  let code : Fin (k ^ k + 1) → (Fin k → Fin k) := fun m r ↦
    e₀_eq.symm ⟨ccWalkTuple E_seq w₀ (m.1 * L_base) r,
      hlap_img m.1 ▸ mem_image_of_mem _ (mem_univ r)⟩
  have hcard_lt : Fintype.card (Fin k → Fin k) < Fintype.card (Fin (k ^ k + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨m₁, m₂, hne_m, hcode_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard_lt
  have hlap_eq : ∀ {a b : Fin (k ^ k + 1)}, code a = code b →
      ccWalkTuple E_seq w₀ (a.1 * L_base) = ccWalkTuple E_seq w₀ (b.1 * L_base) := by
    intro a b hc
    funext r
    have hr := congrArg e₀_eq (congrFun hc r)
    simp only [code, Equiv.apply_symm_apply] at hr
    exact congrArg Subtype.val hr
  obtain ⟨p, q, hpq, hq_le, hwalk_pq⟩ : ∃ p q : ℕ, p < q ∧ q ≤ k ^ k ∧
      ccWalkTuple E_seq w₀ (p * L_base) = ccWalkTuple E_seq w₀ (q * L_base) := by
    rcases lt_trichotomy m₁.1 m₂.1 with hlt | hEq | hgt
    · exact ⟨m₁.1, m₂.1, hlt, Nat.le_of_lt_succ m₂.2, hlap_eq hcode_eq⟩
    · exact (hne_m (Fin.ext hEq)).elim
    · exact ⟨m₂.1, m₁.1, hgt, Nat.le_of_lt_succ m₁.2, (hlap_eq hcode_eq).symm⟩
  let d : ℕ := q - p
  have hd_pos : 1 ≤ d := by omega
  have hd_le : d ≤ k ^ k := by omega
  let L : ℕ := d * L_base
  have hL_ge2 : 2 ≤ L := by
    calc 2 = 1 * 2 := by ring
      _ ≤ d * L_base := Nat.mul_le_mul hd_pos hLb_ge2
  have hL_le : L ≤ 2 * (k ^ k) * (2 ^ t + 1) ^ 2 := by
    calc d * L_base ≤ (k ^ k) * (2 * (M₀ + 1) ^ 2) := Nat.mul_le_mul hd_le hLb_le
      _ = 2 * (k ^ k) * (2 ^ t + 1) ^ 2 := by ring
  let W : Fin L → (Fin k → Fin t) := fun u ↦ ccWalkTuple E_seq w₀ (p * L_base + u.1)
  let visitIdx : E_supp → Fin L := fun e ↦
    ⟨(e_enum.symm e).1 * (2 * M₀) + (M₀ - 1), by
      have he_lt : (e_enum.symm e).1 < S_card := (e_enum.symm e).2
      have hS_ne : S_card ≠ 0 := by omega
      have hlt_Lb : (e_enum.symm e).1 * (2 * M₀) + (M₀ - 1) < L_base := by
        dsimp [L_base]
        simp only [hS_ne, ↓reduceIte]
        have hle1 : (e_enum.symm e).1 + 1 ≤ S_card := he_lt
        calc (e_enum.symm e).1 * (2 * M₀) + (M₀ - 1)
            < (e_enum.symm e).1 * (2 * M₀) + 2 * M₀ := by omega
          _ = ((e_enum.symm e).1 + 1) * (2 * M₀) := by ring
          _ ≤ S_card * (2 * M₀) := Nat.mul_le_mul_right _ hle1
      exact hlt_Lb.trans_le (Nat.le_mul_of_pos_left L_base hd_pos)⟩
  refine ⟨L, W, visitIdx, hL_ge2, hL_le, fun e₁ e₂ hEq ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun e ↦ ?_⟩
  · have hv := congrArg Fin.val hEq
    dsimp [visitIdx] at hv
    have hmul_eq : (e_enum.symm e₁).1 * (2 * M₀) = (e_enum.symm e₂).1 * (2 * M₀) := by omega
    have hdiv : (e_enum.symm e₁).1 = (e_enum.symm e₂).1 :=
      Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
    exact e_enum.symm.injective (Fin.ext hdiv)
  · obtain ⟨hinj_u, himg_u, _⟩ := hwalk (p * L_base + u.1)
    exact ⟨hinj_u, himg_u ▸ hEs_mem _⟩
  · by_cases hu_lt : u.1 + 1 < L
    · have hmod : (u.1 + 1) % L = u.1 + 1 := Nat.mod_eq_of_lt hu_lt
      have hidx : (⟨(u.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ : Fin L) =
          ⟨u.1 + 1, hu_lt⟩ := Fin.ext hmod
      rw [hidx]
      exact (hwalk (p * L_base + u.1)).2.2
    · have hu_last : u.1 + 1 = L := by omega
      have hmod : (u.1 + 1) % L = 0 := by rw [hu_last, Nat.mod_self]
      have hidx : (⟨(u.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ : Fin L) =
          ⟨0, by omega⟩ := Fin.ext hmod
      rw [hidx]
      dsimp [W]
      have hstep_sm := (hwalk (p * L_base + u.1)).2.2
      have hsum_eq : p * L_base + u.1 + 1 = q * L_base := by
        have hdl : d * L_base = (q - p) * L_base := rfl
        have hqp : p * L_base + (q - p) * L_base = q * L_base := by
          rw [← add_mul, Nat.add_sub_of_le hpq.le]
        omega
      rw [hsum_eq, ← hwalk_pq] at hstep_sm
      exact hstep_sm
  · dsimp [W, visitIdx]
    rw [(hwalk _).2.1]
    dsimp [E_seq]
    set idx_e := (e_enum.symm e).1 * (2 * M₀) + (M₀ - 1)
    have he_lt : (e_enum.symm e).1 < S_card := (e_enum.symm e).2
    have hS_ne : S_card ≠ 0 := by omega
    have hidx_lt : idx_e < L_base := by
      dsimp [L_base]
      simp only [hS_ne, ↓reduceIte]
      calc idx_e < (e_enum.symm e).1 * (2 * M₀) + 2 * M₀ := by
            dsimp [idx_e]
            omega
        _ = ((e_enum.symm e).1 + 1) * (2 * M₀) := by ring
        _ ≤ S_card * (2 * M₀) := Nat.mul_le_mul_right _ he_lt
    have hmod_Lb : (p * L_base + idx_e) % L_base = idx_e := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
    have hfin_Lb : ∀ (h1 : (p * L_base + idx_e) % L_base < L_base),
        (⟨(p * L_base + idx_e) % L_base, h1⟩ : Fin L_base) = ⟨idx_e, hidx_lt⟩ :=
      fun _ ↦ Fin.ext hmod_Lb
    rw [hfin_Lb _]
    dsimp [E_base]
    simp only [hS_ne, ↓reduceDIte]
    have hdiv_e : idx_e / (2 * M₀) = (e_enum.symm e).1 := by
      dsimp [idx_e]
      rw [add_comm, mul_comm _ (2 * M₀), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
    have hmod_e : idx_e % (2 * M₀) = M₀ - 1 := by
      dsimp [idx_e]
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have he_fin : ∀ (h1 : idx_e / (2 * M₀) < S_card),
        (⟨idx_e / (2 * M₀), h1⟩ : Fin S_card) = e_enum.symm e := fun _ ↦ Fin.ext hdiv_e
    have hm_fin : ∀ (h1 : idx_e % (2 * M₀) < 2 * M₀),
        (⟨idx_e % (2 * M₀), h1⟩ : Fin (2 * M₀)) = ⟨M₀ - 1, by omega⟩ := fun _ ↦ Fin.ext hmod_e
    rw [he_fin _, Equiv.apply_symm_apply, hm_fin _]
    exact (hg_exc e).2.2.1

/-- **Multiplicity and step-size expansion of a closed smooth tour**: given `W : Fin L → (Fin k →
Fin t)` (`2 ≤ L`) with smooth cyclic steps in `H` and counts `cnt3, cnt4 : Fin L → ℕ` satisfying
`1 ≤ cnt3 q + cnt4 q`, expanding slot `q` into `cnt3 q` steps of size `3` and `cnt4 q` steps of
size `4` produces a cyclic step schedule `(origIdx, stepS)` on `Fin K` (`2 ≤ K`) preserving smooth
cyclic transitions and realizing exact counts `cnt3 q`, `cnt4 q` and total step weight
`∑ q, (5 * cnt3 q + 6 * cnt4 q)`. -/
theorem exists_expandedSmoothTour {k t L : ℕ} (hL : 2 ≤ L)
    {H : UniformHypergraph k (Fin t)} {W : Fin L → (Fin k → Fin t)}
    (hW_smooth : ∀ q : Fin L,
      ccSmoothStep H (W q) (W ⟨(q.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt q.2)⟩))
    (cnt3 cnt4 : Fin L → ℕ) (hcnt_pos : ∀ q : Fin L, 1 ≤ cnt3 q + cnt4 q) :
    ∃ (K : ℕ) (origIdx : Fin K → Fin L) (stepS : Fin K → ℕ),
      2 ≤ K ∧
      K = ∑ q : Fin L, (cnt3 q + cnt4 q) ∧
      (∀ u : Fin K, stepS u = 3 ∨ stepS u = 4) ∧
      (∀ u : Fin K,
        ccSmoothStep H (W (origIdx u))
          (W (origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩))) ∧
      (∀ q : Fin L,
        #((univ : Finset (Fin K)).filter fun u ↦ origIdx u = q) = cnt3 q + cnt4 q) ∧
      (∑ u : Fin K, (stepS u + 2) = ∑ q : Fin L, (5 * cnt3 q + 6 * cnt4 q)) := by
  let c : Fin L → ℕ := fun q ↦ cnt3 q + cnt4 q
  let pref : ℕ → ℕ := fun j ↦ ∑ q ∈ univ.filter (fun q : Fin L ↦ q.1 < j), c q
  have hpref_0 : pref 0 = 0 := by
    dsimp [pref]
    have hem : (univ : Finset (Fin L)).filter (fun q : Fin L ↦ q.1 < 0) = ∅ :=
      filter_eq_empty_iff.mpr fun q _ ↦ by omega
    rw [hem, sum_empty]
  have hpref_succ : ∀ q : Fin L, pref (q.1 + 1) = pref q.1 + c q := by
    intro q
    dsimp [pref]
    have hins : (univ : Finset (Fin L)).filter (fun i : Fin L ↦ i.1 < q.1 + 1) =
        insert q (univ.filter (fun i : Fin L ↦ i.1 < q.1)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun h ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | hEq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext hEq),
        fun h ↦ h.elim (fun hEq ↦ by
          rw [hEq]
          omega) (fun hlt ↦ by omega)⟩
    have hnot : q ∉ (univ : Finset (Fin L)).filter (fun i : Fin L ↦ i.1 < q.1) := by
      simp only [mem_filter, mem_univ, true_and, lt_irrefl, not_false_eq_true]
    rw [hins, sum_insert hnot, add_comm]
  have hpref_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → pref j₁ ≤ pref j₂ := by
    intro j₁ j₂ hle
    exact sum_le_sum_of_subset fun q hq ↦
      mem_filter.mpr ⟨mem_univ q, (mem_filter.mp hq).2.trans_le hle⟩
  have hpref_L : pref L = ∑ q : Fin L, c q := by
    dsimp [pref]
    have hall : (univ : Finset (Fin L)).filter (fun q : Fin L ↦ q.1 < L) = univ :=
      filter_true_of_mem fun q _ ↦ q.2
    rw [hall]
  let K : ℕ := pref L
  have hK_ge2 : 2 ≤ K := by
    have h01 : pref 2 ≤ K := hpref_mono hL
    have hp1 : pref 1 = pref 0 + c ⟨0, by omega⟩ := hpref_succ ⟨0, by omega⟩
    have hp2 : pref 2 = pref 1 + c ⟨1, by omega⟩ := hpref_succ ⟨1, by omega⟩
    have hc0 : 1 ≤ c ⟨0, by omega⟩ := hcnt_pos ⟨0, by omega⟩
    have hc1 : 1 ≤ c ⟨1, by omega⟩ := hcnt_pos ⟨1, by omega⟩
    omega
  let origIdx : Fin K → Fin L := fun u ↦
    let S_u := (range L).filter (fun j ↦ pref j ≤ u.1)
    have h0S : 0 ∈ S_u :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_eq_of_le hpref_0 u.1.zero_le⟩
    ⟨S_u.max' ⟨0, h0S⟩, mem_range.mp (mem_filter.mp (max'_mem S_u ⟨0, h0S⟩)).1⟩
  have horig_bounds : ∀ u : Fin K,
      pref (origIdx u).1 ≤ u.1 ∧ u.1 < pref ((origIdx u).1 + 1) := by
    intro u
    let S_u := (range L).filter (fun j ↦ pref j ≤ u.1)
    have h0S : 0 ∈ S_u :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_eq_of_le hpref_0 u.1.zero_le⟩
    set j₀ := S_u.max' ⟨0, h0S⟩
    have hj₀_mem : j₀ ∈ S_u := max'_mem S_u ⟨0, h0S⟩
    obtain ⟨hj₀_r, hj₀_le⟩ := mem_filter.mp hj₀_mem
    have hj₀_lt : j₀ < L := mem_range.mp hj₀_r
    refine ⟨hj₀_le, ?_⟩
    change u.1 < pref (j₀ + 1)
    by_cases htop : j₀ + 1 = L
    · rw [htop]
      exact u.2
    · by_contra hge
      have hmem1 : j₀ + 1 ∈ S_u :=
        mem_filter.mpr ⟨mem_range.mpr (by omega), le_of_not_gt hge⟩
      have hle_max : j₀ + 1 ≤ j₀ := le_max' S_u (j₀ + 1) hmem1
      omega
  have horig_iff : ∀ (u : Fin K) (q : Fin L),
      origIdx u = q ↔ pref q.1 ≤ u.1 ∧ u.1 < pref (q.1 + 1) := by
    intro u q
    constructor
    · rintro rfl
      exact horig_bounds u
    · rintro ⟨hq1, hq2⟩
      obtain ⟨hu1, hu2⟩ := horig_bounds u
      rcases lt_trichotomy (origIdx u).1 q.1 with hlt | hEq | hgt
      · have hle := hpref_mono (by omega : (origIdx u).1 + 1 ≤ q.1)
        omega
      · exact Fin.ext hEq
      · have hle := hpref_mono (by omega : q.1 + 1 ≤ (origIdx u).1)
        omega
  let stepS : Fin K → ℕ := fun u ↦
    if u.1 < pref (origIdx u).1 + cnt3 (origIdx u) then 3 else 4
  have hW_self : ∀ q : Fin L, ccSmoothStep H (W q) (W q) := by
    intro q
    have hsm0 := (hW_smooth q) ⟨0, Nat.zero_lt_succ k⟩
    have hsp0 : ccSpliceTuple (W q) (W ⟨(q.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)
        ⟨0, Nat.zero_lt_succ k⟩ = W q := by
      funext r
      dsimp [ccSpliceTuple]
      have hr : 0 + r.1 < k := by simp [r.2]
      simp only [hr, ↓reduceDIte]
      congr 1
      exact Fin.ext (Nat.zero_add r.1)
    rw [hsp0] at hsm0
    exact ccSmoothStep_self hsm0.1 hsm0.2
  refine ⟨K, origIdx, stepS, hK_ge2, hpref_L, fun u ↦ ?_, fun u ↦ ?_, fun q ↦ ?_, ?_⟩
  · dsimp [stepS]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · let q := origIdx u
    have hu1 : pref q.1 ≤ u.1 := (horig_bounds u).1
    have hu2 : u.1 < pref (q.1 + 1) := (horig_bounds u).2
    by_cases hsame : u.1 + 1 < pref (q.1 + 1)
    · have hu_lt_K : u.1 + 1 < K := hsame.trans_le (hpref_mono (by omega : q.1 + 1 ≤ L))
      have hmod : (u.1 + 1) % K = u.1 + 1 := Nat.mod_eq_of_lt hu_lt_K
      have hnext_eq : origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ = q := by
        refine (horig_iff _ q).mpr ⟨?_, ?_⟩
        · dsimp only
          rw [hmod]
          omega
        · dsimp only
          rw [hmod]
          exact hsame
      rw [hnext_eq]
      exact hW_self q
    · have hu_end : u.1 + 1 = pref (q.1 + 1) := by omega
      by_cases hq_lt : q.1 + 1 < L
      · let q_nx : Fin L := ⟨q.1 + 1, hq_lt⟩
        have hc_nx : 1 ≤ c q_nx := hcnt_pos q_nx
        have hp_nx : pref (q.1 + 2) = pref (q.1 + 1) + c q_nx := hpref_succ q_nx
        have hle_K : pref (q.1 + 2) ≤ K := hpref_mono (by omega)
        have hu_lt_K : u.1 + 1 < K := by omega
        have hmod_K : (u.1 + 1) % K = pref (q.1 + 1) := by
          rw [Nat.mod_eq_of_lt hu_lt_K, hu_end]
        have hmod_L : (q.1 + 1) % L = q.1 + 1 := Nat.mod_eq_of_lt hq_lt
        have hnext_eq : origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ =
            ⟨(q.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt q.2)⟩ := by
          have h1 : origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ = q_nx := by
            refine (horig_iff _ q_nx).mpr ⟨?_, ?_⟩
            · change pref (q.1 + 1) ≤ (u.1 + 1) % K
              rw [hmod_K]
            · change (u.1 + 1) % K < pref (q.1 + 2)
              rw [hmod_K]
              omega
          exact h1.trans (Fin.ext hmod_L.symm)
        rw [hnext_eq]
        exact hW_smooth q
      · have hq_end : q.1 + 1 = L := by omega
        have hu_K : u.1 + 1 = K := by rw [hu_end, hq_end]
        have hmod_K : (u.1 + 1) % K = 0 := by rw [hu_K, Nat.mod_self]
        have hmod_L : (q.1 + 1) % L = 0 := by rw [hq_end, Nat.mod_self]
        let q0 : Fin L := ⟨0, by omega⟩
        have hc0 : 1 ≤ c q0 := hcnt_pos q0
        have hp1 : pref 1 = pref 0 + c q0 := hpref_succ q0
        have hnext_eq : origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ =
            ⟨(q.1 + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt q.2)⟩ := by
          have h1 : origIdx ⟨(u.1 + 1) % K, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2)⟩ = q0 := by
            refine (horig_iff _ q0).mpr ⟨?_, ?_⟩
            · change pref 0 ≤ (u.1 + 1) % K
              rw [hmod_K, hpref_0]
            · change (u.1 + 1) % K < pref 1
              rw [hmod_K]
              omega
          exact h1.trans (Fin.ext hmod_L.symm)
        rw [hnext_eq]
        exact hW_smooth q
  · have hbij : #((univ : Finset (Fin K)).filter fun u ↦ origIdx u = q) =
        #(univ : Finset (Fin (c q))) := by
      refine card_bij (fun u hu ↦ ⟨u.1 - pref q.1, by
          obtain ⟨_, h2⟩ := (horig_iff u q).mp (mem_filter.mp hu).2
          have hp := hpref_succ q
          omega⟩)
        (fun _ _ ↦ mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ hEq ↦ by
          have h1 := ((horig_iff u₁ q).mp (mem_filter.mp hu₁).2).1
          have h2 := ((horig_iff u₂ q).mp (mem_filter.mp hu₂).2).1
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun i _ ↦ by
          have hp := hpref_succ q
          have hle_K : pref (q.1 + 1) ≤ K := hpref_mono q.2
          let u : Fin K := ⟨pref q.1 + i.1, by omega⟩
          refine ⟨u, mem_filter.mpr ⟨mem_univ u, (horig_iff u q).mpr ⟨?_, ?_⟩⟩, ?_⟩
          · dsimp [u]
            omega
          · dsimp [u]
            omega
          · apply Fin.ext
            dsimp [u]
            omega)
    rw [hbij, card_univ, Fintype.card_fin]
  · have hpart : (univ : Finset (Fin K)) =
        univ.biUnion (fun q : Fin L ↦ univ.filter fun u : Fin K ↦ origIdx u = q) := by
      ext u
      simp only [mem_univ, mem_biUnion, mem_filter, true_and, exists_eq']
    conv_lhs => rw [hpart]
    rw [sum_biUnion fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu1 hu2 ↦
      hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)]
    refine sum_congr rfl fun q _ ↦ ?_
    set F_q := (univ : Finset (Fin K)).filter fun u ↦ origIdx u = q
    have hsplit_F := sum_filter_add_sum_filter_not F_q
      (fun u ↦ u.1 < pref q.1 + cnt3 q) (fun u ↦ stepS u + 2)
    rw [← hsplit_F]
    have hsum3 : ∑ u ∈ F_q.filter (fun u ↦ u.1 < pref q.1 + cnt3 q), (stepS u + 2) =
        5 * cnt3 q := by
      have hval3 : ∀ u ∈ F_q.filter (fun u ↦ u.1 < pref q.1 + cnt3 q), stepS u + 2 = 5 := by
        intro u hu
        obtain ⟨huF, hult⟩ := mem_filter.mp hu
        have huq : origIdx u = q := (mem_filter.mp huF).2
        dsimp [stepS]
        rw [huq]
        simp only [hult, ↓reduceIte]
      rw [sum_congr rfl hval3, sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hb3 : #(F_q.filter (fun u ↦ u.1 < pref q.1 + cnt3 q)) =
          #(univ : Finset (Fin (cnt3 q))) := by
        refine card_bij (fun u hu ↦ ⟨u.1 - pref q.1, by
            obtain ⟨huF, hult⟩ := mem_filter.mp hu
            have h1 := ((horig_iff u q).mp (mem_filter.mp huF).2).1
            omega⟩)
          (fun _ _ ↦ mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ hEq ↦ by
            have h1 := ((horig_iff u₁ q).mp (mem_filter.mp (mem_filter.mp hu₁).1).2).1
            have h2 := ((horig_iff u₂ q).mp (mem_filter.mp (mem_filter.mp hu₂).1).2).1
            have hv := congrArg Fin.val hEq
            dsimp only at hv
            exact Fin.ext (by omega))
          (fun i _ ↦ by
            have hp := hpref_succ q
            have hle_K : pref (q.1 + 1) ≤ K := hpref_mono q.2
            have hi_lt : i.1 < cnt3 q := i.2
            have hu_lt_K : pref q.1 + i.1 < K := by
              dsimp [c] at hp
              omega
            let u : Fin K := ⟨pref q.1 + i.1, hu_lt_K⟩
            refine ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u,
              (horig_iff u q).mpr ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
            · dsimp [u]
              omega
            · dsimp [u]
              dsimp [c] at hp
              omega
            · dsimp [u]
              omega
            · apply Fin.ext
              dsimp [u]
              omega)
      rw [hb3, card_univ, Fintype.card_fin]
    have hsum4 : ∑ u ∈ F_q.filter (fun u ↦ ¬ (u.1 < pref q.1 + cnt3 q)), (stepS u + 2) =
        6 * cnt4 q := by
      have hval4 : ∀ u ∈ F_q.filter (fun u ↦ ¬ (u.1 < pref q.1 + cnt3 q)),
          stepS u + 2 = 6 := by
        intro u hu
        obtain ⟨huF, hunlt⟩ := mem_filter.mp hu
        have huq : origIdx u = q := (mem_filter.mp huF).2
        dsimp [stepS]
        rw [huq]
        simp only [hunlt, ↓reduceIte]
      rw [sum_congr rfl hval4, sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hb4 : #(F_q.filter (fun u ↦ ¬ (u.1 < pref q.1 + cnt3 q))) =
          #(univ : Finset (Fin (cnt4 q))) := by
        refine card_bij (fun u hu ↦ ⟨u.1 - (pref q.1 + cnt3 q), by
            obtain ⟨huF, hunlt⟩ := mem_filter.mp hu
            have h2 := ((horig_iff u q).mp (mem_filter.mp huF).2).2
            have hp := hpref_succ q
            dsimp [c] at hp
            omega⟩)
          (fun _ _ ↦ mem_univ _)
          (fun u₁ hu₁ u₂ hu₂ hEq ↦ by
            have h1 : pref q.1 + cnt3 q ≤ u₁.1 := by
              have h := (mem_filter.mp hu₁).2
              omega
            have h2 : pref q.1 + cnt3 q ≤ u₂.1 := by
              have h := (mem_filter.mp hu₂).2
              omega
            have hv := congrArg Fin.val hEq
            dsimp only at hv
            exact Fin.ext (by omega))
          (fun i _ ↦ by
            have hp := hpref_succ q
            have hle_K : pref (q.1 + 1) ≤ K := hpref_mono q.2
            have hi_lt : i.1 < cnt4 q := i.2
            have hu_lt_K : pref q.1 + cnt3 q + i.1 < K := by
              dsimp [c] at hp
              omega
            let u : Fin K := ⟨pref q.1 + cnt3 q + i.1, hu_lt_K⟩
            refine ⟨u, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ u,
              (horig_iff u q).mpr ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
            · dsimp [u]
              omega
            · dsimp [u]
              dsimp [c] at hp
              omega
            · dsimp [u]
              omega
            · apply Fin.ext
              dsimp [u]
              omega)
      rw [hb4, card_univ, Fintype.card_fin]
    rw [hsum3, hsum4]

end TourWalk

end Combinatorics
