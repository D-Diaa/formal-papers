module

public import PaperLib.InformationTheory.ListDecodableDeletionCode.Basic
public import PaperLib.InformationTheory.ListDecodableDeletionCode.ListRecovery
public import PaperLib.InformationTheory.ListDecodableDeletionCode.RandomExistence
public import PaperLib.InformationTheory.ListDecodableDeletionCode.RunDecomposition

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Synchronization and Parvaresh–Vardy Binary List-Decodable Deletion Codes

This file develops the sliding-window synchronization decoder and concatenated Parvaresh–Vardy
outer / binary list-decodable inner code construction against a `1 / 2 - ε` fraction of worst-case
deletions over the binary alphabet:

* `TauCeti.ceil_add_floor_le_ceil_add`: for `x, y ≥ 0`, `⌈x⌉₊ + ⌊y⌋₊ ≤ ⌈x + y⌉₊`, ensuring exact
  discrete window-plus-stride containment inside surviving inner blocks without rounding loss.
* `TauCeti.slidingWindows`: extracts fixed-width `W` windows spaced at stride `S` across a received
  word `y : List α` together with the trailing width-`W` suffix window, and proves that every
  contiguous subslice `(y.drop a).take b` of length `b ≥ W + S` contains at least one window in
  `slidingWindows W S y` (`TauCeti.exists_mem_slidingWindows_sublist`).
* `TauCeti.windowListRecoverSets`: aggregates per-coordinate outer-symbol candidate sets across all
  sliding windows, bounding the total candidate list size
  (`TauCeti.sum_card_windowListRecoverSets_le`) and lower-bounding the number of outer blocks whose
  true symbol is recovered (`TauCeti.ncard_agree_windowListRecoverSets_ge`).
* `TauCeti.isListDeletionCode_concat_windowListRecover` and
  `TauCeti.exists_binary_windowPV_listDeletionCode`: combines Frobenius Parvaresh–Vardy list
  recovery over an extension of `ZMod 2` with binary `(1 / 2 - ε / 4)`-list-decodable inner codes
  to produce binary `(1 / 2 - ε)`-list-decodable codes of rate `Ω(ε ^ 3 / (log₂ (1 / ε)) ^ 2)` and
  list size `(1 / ε) ^ O(log₂ log₂ (1 / ε))`.
-/

@[expose] public section

open scoped List Polynomial

namespace TauCeti

/-! ### Ceiling-Plus-Floor Inequality and Sliding Windows -/

/-- For nonnegative reals `x` and `y`, `⌈x⌉₊ + ⌊y⌋₊ ≤ ⌈x + y⌉₊`. -/
theorem ceil_add_floor_le_ceil_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ⌈x⌉₊ + ⌊y⌋₊ ≤ ⌈x + y⌉₊ := by
  have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  have h3 : x + y ≤ (⌈x + y⌉₊ : ℝ) := Nat.le_ceil (x + y)
  have hlt : ((⌈x⌉₊ + ⌊y⌋₊ : ℕ) : ℝ) < ((⌈x + y⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)

/-- Sliding windows of width `W` and stride `S` across `y : List α`, augmented with the trailing
suffix window of width `W` when `W ≤ y.length` (and empty when `y.length < W`). -/
def slidingWindows {α : Type*} (W S : ℕ) (y : List α) : List (List α) :=
  if y.length < W then []
  else
    (y.drop (y.length - W)) ::
      ((List.range ((y.length - W) / S + 1)).map fun t ↦ (y.drop (t * S)).take W)

/-- Unfolding characterization of `slidingWindows`. -/
theorem slidingWindows_def {α : Type*} (W S : ℕ) (y : List α) :
    slidingWindows W S y =
      if y.length < W then []
      else
        (y.drop (y.length - W)) ::
          ((List.range ((y.length - W) / S + 1)).map fun t ↦ (y.drop (t * S)).take W) := rfl

/-- Every window in `slidingWindows W S y` has length exactly `W`. -/
theorem length_eq_of_mem_slidingWindows {α : Type*} {W S : ℕ} {y w : List α}
    (hw : w ∈ slidingWindows W S y) : w.length = W := by
  rw [slidingWindows_def] at hw
  split_ifs at hw with hlt
  · simp at hw
  · have hle : W ≤ y.length := Nat.not_lt.mp hlt
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hw
    rcases hw with rfl | ⟨t, ht, rfl⟩
    · simp only [List.length_drop]; omega
    · have ht_le : t ≤ (y.length - W) / S := Nat.lt_succ_iff.mp ht
      have hmul : t * S ≤ y.length - W :=
        (Nat.mul_le_mul_right S ht_le).trans (Nat.div_mul_le_self (y.length - W) S)
      simp only [List.length_take, List.length_drop]
      omega

/-- The number of windows in `slidingWindows W S y` is at most `y.length / S + 2`. -/
theorem length_slidingWindows_le {α : Type*} (W S : ℕ) (y : List α) :
    (slidingWindows W S y).length ≤ y.length / S + 2 := by
  rw [slidingWindows_def]
  split_ifs with hlt
  · exact Nat.zero_le _
  · simp only [List.length_cons, List.length_map, List.length_range]
    have hdiv : (y.length - W) / S ≤ y.length / S := Nat.div_le_div_right (Nat.sub_le _ _)
    omega

private lemma subslice_sublist_take {α : Type*} :
    ∀ (xs : List α) (d W b : ℕ), d + W ≤ b → (xs.drop d).take W <+ xs.take b
  | [], _, _, _, _ => by simp
  | x :: xs, 0, W, b, h => by
    have hmin : min W b = W := Nat.min_eq_left (by omega)
    have hsub := List.take_sublist W ((x :: xs).take b)
    rwa [List.take_take, hmin] at hsub
  | x :: xs, d + 1, W, 0, h => by omega
  | x :: xs, d + 1, W, b + 1, h =>
    List.Sublist.cons _ (subslice_sublist_take xs d W b (by omega))

/-- Every contiguous slice `(y.drop a).take b` inside `y` (`a + b ≤ y.length`) of length
`b ≥ W + S` (`S ≥ 1`) contains at least one width-`W` window from `slidingWindows W S y` as a
sublist. -/
theorem exists_mem_slidingWindows_sublist {α : Type*} {W S a b : ℕ} (hS : 1 ≤ S)
    {y : List α} (hab : a + b ≤ y.length) (hWS : W + S ≤ b) :
    ∃ w ∈ slidingWindows W S y, w.length = W ∧ w <+ (y.drop a).take b := by
  have hWy : W ≤ y.length := by omega
  let t : ℕ := (a + S - 1) / S
  have ha_le : a ≤ t * S := by
    have hdiv := Nat.div_add_mod (a + S - 1) S
    have hmod : (a + S - 1) % S < S := Nat.mod_lt _ hS
    have hcomm : S * ((a + S - 1) / S) = t * S := Nat.mul_comm S t
    omega
  have htS_le : t * S ≤ a + S - 1 := by
    have hmul := Nat.div_mul_le_self (a + S - 1) S
    dsimp only [t]
    exact hmul
  have htS_W : t * S + W ≤ y.length := by omega
  have ht_lt : t < (y.length - W) / S + 1 := by
    have hle_div : t ≤ (y.length - W) / S := by
      have hsub : t * S ≤ y.length - W := by omega
      exact (Nat.le_div_iff_mul_le hS).mpr hsub
    omega
  let w := (y.drop (t * S)).take W
  have hw_mem : w ∈ slidingWindows W S y := by
    rw [slidingWindows_def]
    simp only [Nat.not_lt.mpr hWy, ↓reduceIte]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht_lt, rfl⟩)
  refine ⟨w, hw_mem, length_eq_of_mem_slidingWindows hw_mem, ?_⟩
  let d := t * S - a
  have hdW : d + W ≤ b := by omega
  have heq_w : ((y.drop a).drop d).take W = w := by
    rw [List.drop_drop, show a + d = t * S by omega]
  rw [← heq_w]
  exact subslice_sublist_take (y.drop a) d W b hdW

/-! ### Per-Coordinate Candidate Sets from Sliding Windows -/

/-- Candidate outer symbols at coordinate `i : Fin N` obtained by testing inner subword membership
across all windows in `slidingWindows W S y`. -/
def windowListRecoverSets {α β : Type*} [DecidableEq α] [Fintype β]
    {N m : ℕ} (W S : ℕ) (Ein : Fin N × β → Fin m → α) (y : List α) (i : Fin N) : Finset β :=
  Finset.univ.filter fun b : β ↦
    ∃ w ∈ slidingWindows W S y, w <+ List.ofFn (Ein (i, b))

/-- Unfolding characterization of `windowListRecoverSets`. -/
theorem windowListRecoverSets_def {α β : Type*} [DecidableEq α] [Fintype β]
    {N m : ℕ} (W S : ℕ) (Ein : Fin N × β → Fin m → α) (y : List α) (i : Fin N) :
    windowListRecoverSets W S Ein y i =
      Finset.univ.filter fun b : β ↦
        ∃ w ∈ slidingWindows W S y, w <+ List.ofFn (Ein (i, b)) := rfl

/-- Membership characterization for `windowListRecoverSets`. -/
theorem mem_windowListRecoverSets_iff {α β : Type*} [DecidableEq α] [Fintype β]
    {N m : ℕ} {W S : ℕ} {Ein : Fin N × β → Fin m → α} {y : List α} {i : Fin N} {b : β} :
    b ∈ windowListRecoverSets W S Ein y i ↔
      ∃ w ∈ slidingWindows W S y, w <+ List.ofFn (Ein (i, b)) := by
  simp [windowListRecoverSets]

private lemma card_filter_exists_mem_le_sum {α γ : Type*}
    (U : Finset γ) (P : List α → γ → Prop) [∀ w g, Decidable (P w g)] :
    ∀ ws : List (List α),
      (U.filter fun g ↦ ∃ w ∈ ws, P w g).card ≤
        (ws.map fun w ↦ (U.filter (P w)).card).sum
  | [] => by simp
  | w :: ws => by
    classical
    have hsub : (U.filter fun g ↦ ∃ w' ∈ w :: ws, P w' g) ⊆
        (U.filter (P w)) ∪ (U.filter fun g ↦ ∃ w' ∈ ws, P w' g) := by
      intro g hg
      simp only [Finset.mem_filter, List.mem_cons] at hg
      rcases hg with ⟨hgU, w', rfl | hw', hP⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hgU, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hgU, w', hw', hP⟩)
    calc
      (U.filter fun g ↦ ∃ w' ∈ w :: ws, P w' g).card
        ≤ ((U.filter (P w)) ∪ (U.filter fun g ↦ ∃ w' ∈ ws, P w' g)).card :=
          Finset.card_le_card hsub
      _ ≤ (U.filter (P w)).card + (U.filter fun g ↦ ∃ w' ∈ ws, P w' g).card :=
          Finset.card_union_le _ _
      _ ≤ (U.filter (P w)).card + (ws.map fun w' ↦ (U.filter (P w')).card).sum :=
          Nat.add_le_add_left (card_filter_exists_mem_le_sum U P ws) _
      _ = ((w :: ws).map fun w' ↦ (U.filter (P w')).card).sum := by simp

private lemma list_sum_le_length_mul {L_in : ℕ} :
    ∀ {xs : List ℕ}, (∀ x ∈ xs, x ≤ L_in) → xs.sum ≤ xs.length * L_in
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := list_sum_le_length_mul (fun z hz ↦ h z (List.mem_cons_of_mem x hz))
    omega

/-- Total candidate list size across all `N` outer coordinates is at most
`(slidingWindows W S y).length * L_in` whenever the inner code is `(δ, L_in)`-list-decodable and
`(1 - δ) * m ≤ W`. -/
theorem sum_card_windowListRecoverSets_le {α β : Type*} [DecidableEq α] [Fintype β]
    {N m W S L_in : ℕ} {δ : ℝ} {Ein : Fin N × β → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsListDeletionCode δ L_in
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α)))
    (hW : (1 - δ) * (m : ℝ) ≤ (W : ℝ)) (y : List α) :
    (∑ i : Fin N, (windowListRecoverSets W S Ein y i).card) ≤
      (slidingWindows W S y).length * L_in := by
  classical
  let Cin : Finset (Fin m → α) := Finset.univ.image Ein
  let Pairs : Finset (Fin N × β) :=
    Finset.univ.filter fun p ↦ ∃ w ∈ slidingWindows W S y, w <+ List.ofFn (Ein p)
  have hsum_eq : (∑ i : Fin N, (windowListRecoverSets W S Ein y i).card) = Pairs.card := by
    have hprod : Pairs = Finset.univ.biUnion fun i : Fin N ↦
        (windowListRecoverSets W S Ein y i).image (Prod.mk i) := by
      ext ⟨i, b⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, windowListRecoverSets, Prod.mk.injEq]
      exact ⟨fun hw ↦ ⟨i, b, hw, rfl, rfl⟩, fun ⟨_, _, hw, hi, hb⟩ ↦ hi ▸ hb ▸ hw⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N))
        (fun i : Fin N ↦ (windowListRecoverSets W S Ein y i).image (Prod.mk i)) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro p ⟨b₁, _, rfl⟩ ⟨b₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [hprod, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective i)]
  have himg_eq : Pairs.image Ein =
      Cin.filter fun u ↦ ∃ w ∈ slidingWindows W S y, w <+ List.ofFn u := by
    ext u
    simp only [Finset.mem_image, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Cin]
    constructor
    · rintro ⟨p, hw, rfl⟩
      exact ⟨⟨p, rfl⟩, hw⟩
    · rintro ⟨⟨p, rfl⟩, hw⟩
      exact ⟨p, hw, rfl⟩
  rw [hsum_eq, ← Finset.card_image_of_injective Pairs hEin, himg_eq]
  refine (card_filter_exists_mem_le_sum Cin (fun w u ↦ w <+ List.ofFn u)
    (slidingWindows W S y)).trans ?_
  have hlen_map : ((slidingWindows W S y).map fun w ↦
      (Cin.filter fun u ↦ w <+ List.ofFn u).card).length = (slidingWindows W S y).length :=
    List.length_map _
  rw [← hlen_map]
  refine list_sum_le_length_mul ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨w, hw_mem, rfl⟩
  have hw_len : (1 - δ) * (m : ℝ) ≤ (w.length : ℝ) := by
    rw [length_eq_of_mem_slidingWindows hw_mem]
    exact hW
  rw [← listDecodeDeletion_def]
  exact card_listDecodeDeletion_le hCin hw_len

/-! ### Outer-Block Averaging and Subword Recovery -/

private lemma block_slice_sublist_inner {α β : Type*} {N m : ℕ} (hm : 1 ≤ m)
    (Ein : Fin N × β → Fin m → α) (c : Fin N → β) {y : List α}
    {φ : Fin y.length → Fin (N * m)} (hφ_mono : StrictMono φ)
    (hy_eq : y = List.ofFn fun t ↦ concatWord (fun i ↦ Ein (i, c i)) (φ t))
    (i : Fin N) {a b : ℕ} (hab : a + b ≤ y.length)
    (hdiv : ∀ s : Fin b, (φ ⟨a + s.1, by omega⟩).1 / m = i.1) :
    (y.drop a).take b <+ List.ofFn (Ein (i, c i)) := by
  let ψ : Fin b → Fin m := fun s ↦ ⟨(φ ⟨a + s.1, by omega⟩).1 % m, Nat.mod_lt _ hm⟩
  have hψ_mono : StrictMono ψ := by
    intro s₁ s₂ hs
    have hlt_phi : (φ ⟨a + s₁.1, by omega⟩).1 < (φ ⟨a + s₂.1, by omega⟩).1 :=
      hφ_mono (Fin.mk_lt_mk.mpr (by omega))
    have hd1 := Nat.div_add_mod (φ ⟨a + s₁.1, by omega⟩).1 m
    have hd2 := Nat.div_add_mod (φ ⟨a + s₂.1, by omega⟩).1 m
    rw [hdiv s₁] at hd1
    rw [hdiv s₂] at hd2
    change (φ ⟨a + s₁.1, _⟩).1 % m < (φ ⟨a + s₂.1, _⟩).1 % m
    omega
  have hslice_eq : (y.drop a).take b = List.ofFn (fun s : Fin b ↦ Ein (i, c i) (ψ s)) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega
    · intro k hk1 hk2
      rw [List.length_ofFn] at hk2
      rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
        getElem_of_eq_ofFn hy_eq (a + k) (by omega)]
      let idx := φ ⟨a + k, by omega⟩
      have hidx_eq : idx = ⟨i.1 * m + (ψ ⟨k, hk2⟩).1, by nlinarith [i.2, (ψ ⟨k, hk2⟩).2]⟩ := by
        apply Fin.ext
        have hd := Nat.div_add_mod idx.1 m
        have hdk : idx.1 / m = i.1 := hdiv ⟨k, hk2⟩
        rw [hdk, Nat.mul_comm m i.1] at hd
        exact hd.symm
      rw [show φ ⟨a + k, by omega⟩ = idx from rfl, hidx_eq]
      exact concatWord_mul_add (fun i' ↦ Ein (i', c i')) i (ψ ⟨k, hk2⟩)
  rw [hslice_eq]
  exact ofFn_comp_strictMono_sublist (Ein (i, c i)) hψ_mono

private lemma card_filter_div_eq_le {N m T : ℕ} (hm : 1 ≤ m) {φ : Fin T → Fin (N * m)}
    (hφ_inj : Function.Injective φ) (i : Fin N) :
    (Finset.univ.filter fun t : Fin T ↦ (φ t).1 / m = i.1).card ≤ m := by
  let S_i := Finset.univ.filter fun t : Fin T ↦ (φ t).1 / m = i.1
  let f : Fin T → Fin m := fun t ↦ ⟨(φ t).1 % m, Nat.mod_lt _ hm⟩
  have hinj : Set.InjOn f (S_i : Set (Fin T)) := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    have hd1 : (φ t₁).1 / m = i.1 := (Finset.mem_filter.mp ht₁).2
    have hd2 : (φ t₂).1 / m = i.1 := (Finset.mem_filter.mp ht₂).2
    have hm_eq : (φ t₁).1 % m = (φ t₂).1 % m := congrArg Fin.val hfeq
    have hv : (φ t₁).1 = (φ t₂).1 := by
      have h1 := Nat.div_add_mod (φ t₁).1 m
      have h2 := Nat.div_add_mod (φ t₂).1 m
      rw [hd1, hm_eq] at h1
      rw [hd2] at h2
      exact h1.symm.trans h2
    exact hφ_inj (Fin.ext hv)
  calc
    S_i.card = (S_i.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := Fintype.card_fin m

private lemma sum_card_filter_div_eq {N m T : ℕ} (hm : 1 ≤ m) (φ : Fin T → Fin (N * m)) :
    (∑ i : Fin N, (Finset.univ.filter fun t : Fin T ↦ (φ t).1 / m = i.1).card) = T := by
  have hpart : (Finset.univ : Finset (Fin T)) =
      Finset.univ.biUnion fun i : Fin N ↦
        Finset.univ.filter fun t : Fin T ↦ (φ t).1 / m = i.1 := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    have hpos : 0 < m := hm
    exact ⟨⟨(φ t).1 / m, Nat.div_lt_of_lt_mul (by linarith [(φ t).2, hpos])⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N))
      (fun i : Fin N ↦ Finset.univ.filter fun t : Fin T ↦ (φ t).1 / m = i.1) := by
    intro i₁ _ i₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro t ht₁ ht₂
    exact hne (Fin.ext (((Finset.mem_filter.mp ht₁).2).symm.trans (Finset.mem_filter.mp ht₂).2))
  have hcard := Finset.card_biUnion hdisj
  rw [← hpart, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Whenever `y` is obtained from `concatWord (fun i ↦ Ein (i, c i))` by at most a `1 / 2 - ε`
fraction of deletions (`4 / ε ≤ m`), at least `ε * N` outer coordinates `i : Fin N` satisfy
`c i ∈ windowListRecoverSets ⌈(1 / 2 + ε / 4) * m⌉₊ ⌊(ε / 4) * m⌋₊ Ein y i`. -/
theorem ncard_agree_windowListRecoverSets_ge {α β : Type*} [DecidableEq α] [Fintype β]
    {N m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε)
    (hm_ge : 4 / ε ≤ (m : ℝ)) (Ein : Fin N × β → Fin m → α) (c : Fin N → β)
    {y : List α} (hy : y ∈ fracDeletionOutputs (1 / 2 - ε) (concatWord fun i ↦ Ein (i, c i))) :
    let W := ⌈(1 / 2 + ε / 4) * (m : ℝ)⌉₊
    let S := ⌊(ε / 4) * (m : ℝ)⌋₊
    ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ windowListRecoverSets W S Ein y i} : ℝ) := by
  intro W S
  rcases (mem_fracDeletionOutputs_iff.mp hy) with ⟨hy_sub, hy_len⟩
  rcases exists_strictMono_of_sublist_ofFn hy_sub with ⟨φ, hφ_mono, hy_eq⟩
  let T_blk : Fin N → Finset (Fin y.length) := fun i ↦
    Finset.univ.filter fun t ↦ (φ t).1 / m = i.1
  let thr : ℕ := ⌈(1 / 2 + ε / 2) * (m : ℝ)⌉₊
  let Good : Finset (Fin N) := Finset.univ.filter fun i ↦ thr ≤ (T_blk i).card
  have hS_pos : 1 ≤ S := by
    refine Nat.le_floor ?_
    have : 1 = (ε / 4) * (4 / ε) := by field_simp
    nlinarith
  have hWS_le : W + S ≤ thr := by
    have heq : (1 / 2 + ε / 4) * (m : ℝ) + (ε / 4) * (m : ℝ) = (1 / 2 + ε / 2) * (m : ℝ) := by
      ring
    dsimp only [W, S, thr]
    rw [← heq]
    exact ceil_add_floor_le_ceil_add (by positivity) (by positivity)
  have hthr_pos : 1 ≤ thr := by
    refine Nat.ceil_pos.mpr ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hGood_sub : (Good : Set (Fin N)) ⊆
      {i : Fin N | c i ∈ windowListRecoverSets W S Ein y i} := by
    intro i hi
    have hcard_ge : thr ≤ (T_blk i).card := (Finset.mem_filter.mp hi).2
    have hne : (T_blk i).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_one
      (hthr_pos.trans hcard_ge))
    let tmin := (T_blk i).min' hne
    let tmax := (T_blk i).max' hne
    have htmin_le_tmax : tmin.1 ≤ tmax.1 := Finset.min'_le (T_blk i) tmax (Finset.max'_mem _ hne)
    have hT_eq : T_blk i = Finset.univ.filter fun t : Fin y.length ↦
        tmin.1 ≤ t.1 ∧ t.1 ≤ tmax.1 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ht ↦ ⟨Finset.min'_le _ t ht, Finset.le_max' _ t ht⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd_min : (φ tmin).1 / m = i.1 :=
        (Finset.mem_filter.mp (Finset.min'_mem (T_blk i) hne)).2
      have hd_max : (φ tmax).1 / m = i.1 :=
        (Finset.mem_filter.mp (Finset.max'_mem (T_blk i) hne)).2
      have hlo : (φ tmin).1 / m ≤ (φ t).1 / m := by
        refine Nat.div_le_div_right ?_
        rcases eq_or_lt_of_le h1 with heq | hlt
        · exact le_of_eq (congrArg (fun x ↦ (φ x).1) (Fin.ext heq))
        · exact (hφ_mono (Fin.mk_lt_mk.mpr hlt)).le
      have hhi : (φ t).1 / m ≤ (φ tmax).1 / m := by
        refine Nat.div_le_div_right ?_
        rcases eq_or_lt_of_le h2 with heq | hlt
        · exact le_of_eq (congrArg (fun x ↦ (φ x).1) (Fin.ext heq))
        · exact (hφ_mono (Fin.mk_lt_mk.mpr hlt)).le
      omega
    let b := tmax.1 - tmin.1 + 1
    have hb_card : (T_blk i).card = b := by
      rw [hT_eq]
      exact fin_filter_Icc_card htmin_le_tmax tmax.2
    have hab : tmin.1 + b ≤ y.length := by
      have := tmax.2
      omega
    have hslice : (y.drop tmin.1).take b <+ List.ofFn (Ein (i, c i)) := by
      refine block_slice_sublist_inner hm Ein c hφ_mono hy_eq i hab fun s ↦ ?_
      have ht_mem : (⟨tmin.1 + s.1, by omega⟩ : Fin y.length) ∈ T_blk i := by
        rw [hT_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      exact (Finset.mem_filter.mp ht_mem).2
    have hWS_b : W + S ≤ b := by omega
    rcases exists_mem_slidingWindows_sublist hS_pos hab hWS_b with ⟨w, hw_mem, _, hw_sub⟩
    exact mem_windowListRecoverSets_iff.mpr ⟨w, hw_mem, hw_sub.trans hslice⟩
  have hGood_card : ε * (N : ℝ) ≤ (Good.card : ℝ) := by
    have hsum_T : ((∑ i : Fin N, (T_blk i).card : ℕ) : ℝ) = (y.length : ℝ) := by
      exact_mod_cast sum_card_filter_div_eq hm φ
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun i : Fin N ↦ thr ≤ (T_blk i).card) (fun i ↦ ((T_blk i).card : ℝ))).symm
    have hsum_good : (∑ i ∈ Good, ((T_blk i).card : ℝ)) ≤ (Good.card : ℝ) * (m : ℝ) := by
      calc
        (∑ i ∈ Good, ((T_blk i).card : ℝ))
          ≤ ∑ _i ∈ Good, (m : ℝ) := Finset.sum_le_sum fun i _ ↦
              Nat.cast_le.mpr (card_filter_div_eq_le hm hφ_mono.injective i)
        _ = (Good.card : ℝ) * (m : ℝ) := by simp
    let Bad := (Finset.univ : Finset (Fin N)).filter fun i ↦ ¬ thr ≤ (T_blk i).card
    have hcard_part : Good.card + Bad.card = N := by
      simpa [Good, Bad, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (fun i : Fin N ↦ thr ≤ (T_blk i).card)
    have hsum_bad : (∑ i ∈ Bad, ((T_blk i).card : ℝ)) ≤
        (Bad.card : ℝ) * ((1 / 2 + ε / 2) * (m : ℝ)) := by
      calc
        (∑ i ∈ Bad, ((T_blk i).card : ℝ))
          ≤ ∑ _i ∈ Bad, ((1 / 2 + ε / 2) * (m : ℝ)) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnot : ¬ thr ≤ (T_blk i).card := (Finset.mem_filter.mp hi).2
              exact (Nat.lt_ceil.mp (Nat.lt_of_not_ge hnot)).le
        _ = (Bad.card : ℝ) * ((1 / 2 + ε / 2) * (m : ℝ)) := by simp
    have hy_tot : (1 / 2 + ε) * (N : ℝ) * (m : ℝ) ≤
        (Good.card : ℝ) * (m : ℝ) + ((N : ℝ) - (Good.card : ℝ)) * ((1 / 2 + ε / 2) * (m : ℝ)) := by
      have hbad_eq : (Bad.card : ℝ) = (N : ℝ) - (Good.card : ℝ) := by
        have hc : ((Good.card + Bad.card : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hcard_part
        push_cast at hc
        linarith
      rw [Nat.cast_mul] at hy_len
      rw [Nat.cast_sum] at hsum_T
      have hsum_all : (y.length : ℝ) =
          (∑ i ∈ Good, ((T_blk i).card : ℝ)) + (∑ i ∈ Bad, ((T_blk i).card : ℝ)) := by
        rw [← hsum_T]
        exact hsplit
      rw [← hbad_eq]
      nlinarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hstep1 : ((ε / 2) * (N : ℝ)) * (m : ℝ) ≤
        ((1 / 2 - ε / 2) * (Good.card : ℝ)) * (m : ℝ) := by nlinarith
    have hstep2 : (ε / 2) * (N : ℝ) ≤ (1 / 2 - ε / 2) * (Good.card : ℝ) :=
      le_of_mul_le_mul_right hstep1 hm_pos
    have hgood_nn : (0 : ℝ) ≤ (Good.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hncard_ge : Good.card ≤
      Set.ncard {i : Fin N | c i ∈ windowListRecoverSets W S Ein y i} := by
    rw [← Set.ncard_coe_finset Good]
    exact Set.ncard_le_ncard hGood_sub (Set.toFinite _)
  exact hGood_card.trans (Nat.cast_le.mpr hncard_ge)

/-! ### Concatenated List-Recovery Reduction and Explicit Parameter Bounds -/

private lemma num_windows_le_ten_div_eps {N m : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hm_ge : 8 / ε ≤ (m : ℝ))
    {y_len : ℕ} (hy_le : y_len ≤ N * m) :
    y_len / ⌊(ε / 4) * (m : ℝ)⌋₊ + 2 ≤ N * ⌈10 / ε⌉₊ := by
  let S := ⌊(ε / 4) * (m : ℝ)⌋₊
  have hm_eps : 2 ≤ (ε / 4) * (m : ℝ) := by
    have : (2 : ℝ) = (ε / 4) * (8 / ε) := by field_simp; ring
    nlinarith
  have hS_pos : (0 : ℝ) < (S : ℝ) := by
    have h1 : 1 ≤ S := Nat.le_floor (by linarith)
    exact_mod_cast h1
  have hS_gt : (ε / 8) * (m : ℝ) ≤ (S : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((ε / 4) * (m : ℝ))
    linarith
  have hdiv_real : ((y_len / S : ℕ) : ℝ) ≤ (8 / ε) * (N : ℝ) := by
    have h1 : ((y_len / S : ℕ) : ℝ) * (S : ℝ) ≤ ((N * m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_mul_le_self y_len S).trans hy_le
    have h2 : ((N * m : ℕ) : ℝ) = (8 / ε) * (N : ℝ) * ((ε / 8) * (m : ℝ)) := by
      push_cast; field_simp
    have h3 : ((N * m : ℕ) : ℝ) ≤ (8 / ε) * (N : ℝ) * (S : ℝ) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left hS_gt (by positivity)
    exact le_of_mul_le_mul_right (h1.trans h3) hS_pos
  have htwo_le : (2 : ℝ) ≤ (2 / ε) * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h2eps : (4 : ℝ) < 2 / ε := by
      rw [lt_div_iff₀ hε0]
      linarith
    nlinarith
  have htot : ((y_len / S + 2 : ℕ) : ℝ) ≤ ((N * ⌈10 / ε⌉₊ : ℕ) : ℝ) := by
    have hceil : 10 / ε ≤ (⌈10 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hsum : (8 / ε) * (N : ℝ) + (2 / ε) * (N : ℝ) = (N : ℝ) * (10 / ε) := by ring
    calc
      ((y_len / S + 2 : ℕ) : ℝ) = ((y_len / S : ℕ) : ℝ) + 2 := by push_cast; ring
      _ ≤ (8 / ε) * (N : ℝ) + (2 / ε) * (N : ℝ) := add_le_add hdiv_real htwo_le
      _ = (N : ℝ) * (10 / ε) := hsum
      _ ≤ (N : ℝ) * (⌈10 / ε⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
      _ = ((N * ⌈10 / ε⌉₊ : ℕ) : ℝ) := by push_cast; ring
  exact Nat.cast_le.mp htot

/-- Concatenating an outer `(ε, ℓ, L_out)`-list-recoverable code `Cout` with an injective inner
`(1 / 2 - ε / 4, L_in)`-list-decodable code `Ein` (`ℓ = ⌈10 / ε⌉₊ * L_in`, `8 / ε ≤ m`) yields a
`(1 / 2 - ε, L_out)`-list-decodable code equipped with two-stage sliding-window list recovery via
`windowListRecoverSets`. -/
theorem isListDeletionCode_concat_windowListRecover {α β : Type*} [DecidableEq α] [Fintype β]
    {N m L_in L_out : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hm_ge : 8 / ε ≤ (m : ℝ))
    (Cout : Finset (Fin N → β))
    (hOut_rec : ∀ S_cand : Fin N → Finset β,
      (∑ i : Fin N, (S_cand i).card) ≤ N * (⌈10 / ε⌉₊ * L_in) →
      ∃ Out : Finset (Fin N → β), Out.card ≤ L_out ∧
        ∀ c ∈ Cout, ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S_cand i} : ℝ) → c ∈ Out)
    {Ein : Fin N × β → Fin m → α} (hEin : Function.Injective Ein)
    (hCin : IsListDeletionCode (1 / 2 - ε / 4) L_in
      ((Finset.univ.image Ein : Finset (Fin m → α)) : Set (Fin m → α))) :
    IsListDeletionCode (1 / 2 - ε) L_out
      ((Cout.image fun c ↦ concatWord fun i ↦ Ein (i, c i) : Finset (Fin (N * m) → α)) :
        Set (Fin (N * m) → α)) ∧
    ∀ y : List α, y.length ≤ N * m →
      let S_cand := windowListRecoverSets ⌈(1 / 2 + ε / 4) * (m : ℝ)⌉₊ ⌊(ε / 4) * (m : ℝ)⌋₊ Ein y
      (∑ i : Fin N, (S_cand i).card) ≤ N * (⌈10 / ε⌉₊ * L_in) ∧
      ∃ Out : Finset (Fin N → β), Out.card ≤ L_out ∧
        (∀ c ∈ Cout, ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S_cand i} : ℝ) → c ∈ Out) ∧
        (∀ c ∈ Cout,
          y ∈ fracDeletionOutputs (1 / 2 - ε) (concatWord fun i ↦ Ein (i, c i)) → c ∈ Out) := by
  classical
  have htwo_stage : ∀ y : List α, y.length ≤ N * m →
      let S_cand := windowListRecoverSets ⌈(1 / 2 + ε / 4) * (m : ℝ)⌉₊ ⌊(ε / 4) * (m : ℝ)⌋₊ Ein y
      (∑ i : Fin N, (S_cand i).card) ≤ N * (⌈10 / ε⌉₊ * L_in) ∧
      ∃ Out : Finset (Fin N → β), Out.card ≤ L_out ∧
        (∀ c ∈ Cout, ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S_cand i} : ℝ) → c ∈ Out) ∧
        (∀ c ∈ Cout,
          y ∈ fracDeletionOutputs (1 / 2 - ε) (concatWord fun i ↦ Ein (i, c i)) → c ∈ Out) := by
    intro y hy_le
    let W := ⌈(1 / 2 + ε / 4) * (m : ℝ)⌉₊
    let S := ⌊(ε / 4) * (m : ℝ)⌋₊
    let S_cand := windowListRecoverSets W S Ein y
    have hW_ge : (1 - (1 / 2 - ε / 4)) * (m : ℝ) ≤ (W : ℝ) := by
      have heq : (1 - (1 / 2 - ε / 4)) * (m : ℝ) = (1 / 2 + ε / 4) * (m : ℝ) := by ring
      rw [heq]; exact Nat.le_ceil _
    have hsum_S : (∑ i : Fin N, (S_cand i).card) ≤ N * (⌈10 / ε⌉₊ * L_in) := by
      have h1 := sum_card_windowListRecoverSets_le (S := S) hEin hCin hW_ge y
      have h2 := length_slidingWindows_le W S y
      have h3 := num_windows_le_ten_div_eps hN hε0 hε1 hm_ge hy_le
      calc
        (∑ i : Fin N, (S_cand i).card)
          ≤ (slidingWindows W S y).length * L_in := h1
        _ ≤ (N * ⌈10 / ε⌉₊) * L_in := Nat.mul_le_mul_right L_in (h2.trans h3)
        _ = N * (⌈10 / ε⌉₊ * L_in) := Nat.mul_assoc _ _ _
    rcases hOut_rec S_cand hsum_S with ⟨Out, hOut_card, hOut_mem⟩
    have hm4 : 4 / ε ≤ (m : ℝ) := by
      have : 4 / ε ≤ 8 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      linarith
    refine ⟨hsum_S, Out, hOut_card, hOut_mem, fun c hc_mem hy_out ↦ ?_⟩
    exact hOut_mem c hc_mem (ncard_agree_windowListRecoverSets_ge hm hε0 hm4 Ein c hy_out)
  refine ⟨?_, htwo_stage⟩
  rw [isListDeletionCode_coe_iff]
  intro y hy_len
  let C_cat := Cout.image fun c ↦ concatWord fun i ↦ Ein (i, c i)
  by_cases hy_gt : N * m < y.length
  · have hemp : listDecodeDeletion C_cat y = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hsub := (mem_listDecodeDeletion_iff.mp hx).2
      have hle : y.length ≤ N * m := by simpa using hsub.length_le
      omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · rcases htwo_stage y (Nat.not_lt.mp hy_gt) with ⟨_, Out, hOut_card, _, hOut_del⟩
    let encOuter : (Fin N → β) → (Fin (N * m) → α) := fun c ↦ concatWord fun i ↦ Ein (i, c i)
    have hsub_img : listDecodeDeletion C_cat y ⊆ Out.image encOuter := by
      intro x hx
      rcases mem_listDecodeDeletion_iff.mp hx with ⟨hx_mem, hy_sub⟩
      rcases Finset.mem_image.mp hx_mem with ⟨c, hc_mem, rfl⟩
      exact Finset.mem_image.mpr ⟨c, hOut_del c hc_mem
        (mem_fracDeletionOutputs_iff.mpr ⟨hy_sub, hy_len⟩), rfl⟩
    exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans hOut_card)

private lemma two_mul_succ_le_two_pow : ∀ s : ℕ, 4 ≤ s → 2 * (s + 1) ≤ 2 ^ s
  | s, hs => by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
    clear hs
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hp : 2 ≤ 2 ^ (k + 4) := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        2 * (k + 1 + 4 + 1) = 2 * (k + 4 + 1) + 2 := by ring
        _ ≤ 2 ^ (k + 4) + 2 ^ (k + 4) := add_le_add ih hp
        _ = 2 ^ (k + 1 + 4) := by ring

private lemma pv_threshold_lt_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {K : ℕ} (hK : 1 < K) :
    let s : ℕ := ⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11
    let ℓ : ℕ := ⌈10 / ε⌉₊ * ⌈96 / ε ^ 2⌉₊
    let ratio : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊
    let N : ℕ := ratio * K
    ((s : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
      (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) < ε := by
  intro s ℓ ratio N
  have h1eps_gt2 : (2 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hlog_gt1 : (1 : ℝ) < Real.logb 2 (1 / ε) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    simpa using h1eps_gt2
  have ha_ge : 4 * Real.logb 2 (1 / ε) ≤ (⌈4 * Real.logb 2 (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
  have h1eps_pow4 : (1 / ε) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (⌈4 * Real.logb 2 (1 / ε)⌉₊ : ℝ) := by
    have hrew : (1 / ε) ^ (4 : ℕ) = (2 : ℝ) ^ (4 * Real.logb 2 (1 / ε)) := by
      rw [← Real.rpow_natCast, show ((4 : ℕ) : ℝ) = 4 by norm_num, mul_comm (4 : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
        (by positivity)]
    rw [hrew]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ha_ge
  have hℓ_lt : (ℓ : ℝ) < (2 : ℝ) ^ ((s : ℝ) + 1) := by
    have hc1 : (⌈10 / ε⌉₊ : ℝ) < 11 / ε := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 / ε by positivity)
      have h1 : (1 : ℝ) < 1 / ε := by linarith
      have hring : 10 / ε + 1 / ε = 11 / ε := by ring
      linarith
    have hc2 : (⌈96 / ε ^ 2⌉₊ : ℝ) < 97 / ε ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 96 / ε ^ 2 by positivity)
      have h1 : (1 : ℝ) < 1 / ε ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hring : 96 / ε ^ 2 + 1 / ε ^ 2 = 97 / ε ^ 2 := by ring
      linarith
    have hprod : (ℓ : ℝ) < 2048 * (1 / ε) ^ (3 : ℕ) := by
      dsimp only [ℓ]
      push_cast
      have hm := mul_lt_mul'' hc1 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrew : (11 / ε) * (97 / ε ^ 2) = 1067 * (1 / ε) ^ (3 : ℕ) := by field_simp; ring
      rw [hrew] at hm
      have hp3 : (0 : ℝ) < (1 / ε) ^ (3 : ℕ) := by positivity
      linarith
    have hp34 : (1 / ε) ^ (3 : ℕ) ≤ (1 / ε) ^ (4 : ℕ) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h2s : (2048 : ℝ) * (2 : ℝ) ^ (⌈4 * Real.logb 2 (1 / ε)⌉₊ : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
      have h2048 : (2048 : ℝ) = (2 : ℝ) ^ (11 : ℝ) := by norm_num
      rw [h2048, ← Real.rpow_add (by norm_num)]
      dsimp only [s]
      push_cast
      ring_nf
    have hs_lt : (2 : ℝ) ^ (s : ℝ) < (2 : ℝ) ^ ((s : ℝ) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    nlinarith
  have hℓ_root : (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) < 2 := by
    have hpos_exp : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
    have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg ℓ) hℓ_lt hpos_exp
    rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (by positivity), Real.rpow_one] at h1
    exact h1
  have h2s_ge_inv : 1 / ε ≤ (2 : ℝ) ^ s := by
    have h14 : 1 / ε ≤ (1 / ε) ^ (4 : ℕ) := by
      calc
        1 / ε = (1 / ε) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (1 / ε) ^ (4 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
    have has : (2 : ℝ) ^ (⌈4 * Real.logb 2 (1 / ε)⌉₊ : ℝ) ≤ (2 : ℝ) ^ s := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp only [s]; push_cast; linarith
    exact h14.trans (h1eps_pow4.trans has)
  have h4s_ge : 2 * ((s : ℝ) + 1) / ε ≤ (4 : ℝ) ^ s := by
    have hnat : (2 * (s + 1) : ℕ) ≤ 2 ^ s := two_mul_succ_le_two_pow s (by dsimp [s]; omega)
    have hreal : 2 * ((s : ℝ) + 1) ≤ (2 : ℝ) ^ s := by exact_mod_cast hnat
    calc
      2 * ((s : ℝ) + 1) / ε = (2 * ((s : ℝ) + 1)) * (1 / ε) := by ring
      _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s :=
          mul_le_mul hreal h2s_ge_inv (by positivity) (by positivity)
      _ = (4 : ℝ) ^ s := by rw [← mul_pow]; norm_num
  have hKN_rpow : ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) ≤
      ε / (2 * ((s : ℝ) + 1)) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hK)
    have hKN_eq : (K : ℝ) / (N : ℝ) = 1 / (ratio : ℝ) := by
      dsimp only [N]; push_cast; field_simp
    have hr_ge : 8 * ((s : ℝ) + 1) / ε ≤ (ratio : ℝ) := Nat.le_ceil _
    have hinv_le : 1 / (ratio : ℝ) ≤ ε / (8 * ((s : ℝ) + 1)) := by
      have hpos_lhs : (0 : ℝ) < 8 * ((s : ℝ) + 1) / ε := by positivity
      rw [div_le_iff₀ (lt_of_lt_of_le hpos_lhs hr_ge)]
      have : (ε / (8 * ((s : ℝ) + 1))) * (8 * ((s : ℝ) + 1) / ε) = 1 := by field_simp
      calc
        (1 : ℝ) = (ε / (8 * ((s : ℝ) + 1))) * (8 * ((s : ℝ) + 1) / ε) := this.symm
        _ ≤ (ε / (8 * ((s : ℝ) + 1))) * (ratio : ℝ) :=
            mul_le_mul_of_nonneg_left hr_ge (by positivity)
    rw [hKN_eq]
    have hlhs_pow : (((1 / (ratio : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1))) ^ (s + 1)) =
        (1 / (ratio : ℝ)) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]
    have hp_le : (((1 / (ratio : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1))) ^ (s + 1)) ≤
        (ε / (2 * ((s : ℝ) + 1))) ^ (s + 1) := by
      rw [hlhs_pow]
      have h1 : (1 / (ratio : ℝ)) ^ s ≤ (ε / (8 * ((s : ℝ) + 1))) ^ s :=
        pow_le_pow_left₀ (by positivity) hinv_le s
      have h2 : (ε / (8 * ((s : ℝ) + 1))) ^ s =
          (ε / (2 * ((s : ℝ) + 1))) ^ s * (1 / (4 : ℝ) ^ s) := by
        rw [← one_div_pow, ← mul_pow]
        congr 1; field_simp; ring
      have h3 : 1 / (4 : ℝ) ^ s ≤ ε / (2 * ((s : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 := (div_le_iff₀ hε0).mp h4s_ge
        linarith
      calc
        (1 / (ratio : ℝ)) ^ s ≤ (ε / (2 * ((s : ℝ) + 1))) ^ s * (1 / (4 : ℝ) ^ s) := h2 ▸ h1
        _ ≤ (ε / (2 * ((s : ℝ) + 1))) ^ s * (ε / (2 * ((s : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (ε / (2 * ((s : ℝ) + 1))) ^ (s + 1) := (pow_succ _ _).symm
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero s) (by positivity) hp_le
  have hprod1 : ((s : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) ≤ ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hKN_rpow (show (0 : ℝ) ≤ (s : ℝ) + 1 by positivity)
    have hsimp : ((s : ℝ) + 1) * (ε / (2 * ((s : ℝ) + 1))) = ε / 2 := by field_simp
    linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by
    have h1 : 1 ≤ ⌈10 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h2 : 1 ≤ ⌈96 / ε ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h3 : 1 ≤ ℓ := Nat.mul_le_mul h1 h2
    exact_mod_cast h3
  have hroot_pos : (0 : ℝ) < (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) := Real.rpow_pos_of_pos hℓ_pos _
  calc
    ((s : ℝ) + 1) * ((K : ℝ) / (N : ℝ)) ^ ((s : ℝ) / ((s : ℝ) + 1)) *
        (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1))
      ≤ (ε / 2) * (ℓ : ℝ) ^ (1 / ((s : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hprod1 hroot_pos.le
    _ < (ε / 2) * 2 := mul_lt_mul_of_pos_left hℓ_root (by positivity)
    _ = ε := by ring

private lemma pv_list_size_le_rpow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let s : ℕ := ⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11
    let ℓ : ℕ := ⌈10 / ε⌉₊ * ⌈96 / ε ^ 2⌉₊
    let ratio : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊
    512 * ((2 * s : ℕ) : ℝ) ^ s * ((ratio : ℝ) * (ℓ : ℝ)) ≤
      (1 / ε) ^ (120 * Real.logb 2 (2 * Real.logb 2 (1 / ε))) := by
  intro s ℓ ratio
  set L := Real.logb 2 (1 / ε)
  set Λ := Real.logb 2 (2 * L)
  have h1eps_gt2 : (2 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hL_gt1 : (1 : ℝ) < L := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    simpa using h1eps_gt2
  have hΛ_gt1 : (1 : ℝ) < Λ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num; linarith
  have hs_lt : (s : ℝ) < 16 * L := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * L by positivity)
    dsimp only [s]; push_cast; linarith
  have h2s_le : ((2 * s : ℕ) : ℝ) ≤ (2 * L) ^ (5 : ℕ) := by
    have h16 : (16 : ℝ) ≤ (2 * L) ^ (4 : ℕ) := by
      have hp : (2 : ℝ) ^ (4 : ℕ) ≤ (2 * L) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith) 4
      linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
    push_cast
    calc
      2 * (s : ℝ) ≤ 16 * (2 * L) := by linarith
      _ ≤ (2 * L) ^ (4 : ℕ) * (2 * L) := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = (2 * L) ^ (5 : ℕ) := (pow_succ _ _).symm
  have hpow_2s : ((2 * s : ℕ) : ℝ) ^ s ≤ (1 / ε) ^ (80 * Λ) := by
    have h2s_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by dsimp [s]; positivity
    have hlog_2s : Real.logb 2 ((2 * s : ℕ) : ℝ) ≤ 5 * Λ := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) h2s_pos h2s_le
      rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
      simpa using h1
    have hrew1 : ((2 * s : ℕ) : ℝ) ^ s =
        (2 : ℝ) ^ ((s : ℝ) * Real.logb 2 ((2 * s : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, mul_comm (s : ℝ), Real.rpow_mul (by norm_num),
        Real.rpow_logb (b := 2) (by norm_num) (by norm_num) h2s_pos]
    have hrew2 : (1 / ε) ^ (80 * Λ) = (2 : ℝ) ^ (L * (80 * Λ)) := by
      conv_rhs =>
        rw [Real.rpow_mul (by norm_num),
          Real.rpow_logb (b := 2) (by norm_num) (by norm_num) (by positivity)]
    rw [hrew1, hrew2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hm1 := mul_le_mul hs_lt.le hlog_2s
      (Real.logb_nonneg (by norm_num) (by dsimp [s]; push_cast; linarith)) (by positivity)
    linarith
  have hL_lt_2inv : L < 2 * (1 / ε) := by
    dsimp only [L, Real.logb]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogx : Real.log (1 / ε) ≤ 1 / ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h512_ratio_ℓ : 512 * ((ratio : ℝ) * (ℓ : ℝ)) ≤ (1 / ε) ^ (40 * Λ) := by
    have hr_lt : (ratio : ℝ) < 512 * (1 / ε) ^ (2 : ℕ) := by
      have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) / ε by positivity)
      have hs1 : (s : ℝ) + 1 < 17 * L := by linarith
      have h1 : 8 * ((s : ℝ) + 1) / ε + 1 < (136 * L + 1) * (1 / ε) := by
        have : 1 < 1 / ε := by linarith
        have heq : 8 * ((s : ℝ) + 1) / ε = 8 * ((s : ℝ) + 1) * (1 / ε) := by ring
        rw [heq]
        nlinarith
      nlinarith
    have hℓ_lt : (ℓ : ℝ) < 2048 * (1 / ε) ^ (3 : ℕ) := by
      have hc1 : (⌈10 / ε⌉₊ : ℝ) < 11 / ε := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 / ε by positivity)
        have h1 : (1 : ℝ) < 1 / ε := by linarith
        have hring : 10 / ε + 1 / ε = 11 / ε := by ring
        linarith
      have hc2 : (⌈96 / ε ^ 2⌉₊ : ℝ) < 97 / ε ^ 2 := by
        have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 96 / ε ^ 2 by positivity)
        have h1 : (1 : ℝ) < 1 / ε ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
        have hring : 96 / ε ^ 2 + 1 / ε ^ 2 = 97 / ε ^ 2 := by ring
        linarith
      dsimp only [ℓ]; push_cast
      have hm := mul_lt_mul'' hc1 hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrew : (11 / ε) * (97 / ε ^ 2) = 1067 * (1 / ε) ^ (3 : ℕ) := by field_simp; ring
      rw [hrew] at hm
      have hp3 : (0 : ℝ) < (1 / ε) ^ (3 : ℕ) := by positivity
      linarith
    have hconst : (512 : ℝ) * 512 * 2048 ≤ (1 / ε) ^ (29 : ℕ) := by
      have hp : (2 : ℝ) ^ (29 : ℕ) ≤ (1 / ε) ^ (29 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h1eps_gt2.le 29
      linarith [show (512 : ℝ) * 512 * 2048 = (2 : ℝ) ^ (29 : ℕ) by norm_num]
    have hprod_pow : 512 * ((ratio : ℝ) * (ℓ : ℝ)) ≤ (1 / ε) ^ (34 : ℕ) := by
      have hm := mul_lt_mul'' hr_lt hℓ_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hrew : (512 * (1 / ε) ^ (2 : ℕ)) * (2048 * (1 / ε) ^ (3 : ℕ)) =
          512 * 2048 * (1 / ε) ^ (5 : ℕ) := by ring
      rw [hrew] at hm
      calc
        512 * ((ratio : ℝ) * (ℓ : ℝ)) ≤ 512 * (512 * 2048 * (1 / ε) ^ (5 : ℕ)) := by linarith
        _ = (512 * 512 * 2048) * (1 / ε) ^ (5 : ℕ) := by ring
        _ ≤ (1 / ε) ^ (29 : ℕ) * (1 / ε) ^ (5 : ℕ) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (1 / ε) ^ (34 : ℕ) := by rw [← pow_add]
    rw [← Real.rpow_natCast] at hprod_pow
    refine hprod_pow.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    push_cast; linarith
  calc
    512 * ((2 * s : ℕ) : ℝ) ^ s * ((ratio : ℝ) * (ℓ : ℝ))
      = ((2 * s : ℕ) : ℝ) ^ s * (512 * ((ratio : ℝ) * (ℓ : ℝ))) := by ring
    _ ≤ (1 / ε) ^ (80 * Λ) * (1 / ε) ^ (40 * Λ) :=
        mul_le_mul hpow_2s h512_ratio_ℓ (by positivity) (by positivity)
    _ = (1 / ε) ^ (120 * Λ) := by rw [← Real.rpow_add (by positivity)]; ring_nf

private noncomputable def evalDegreeLT (F : Type*) [Semiring F] (K : ℕ)
    (g : Fin K → F) : Polynomial.degreeLT F K :=
  ⟨∑ j : Fin K, Polynomial.monomial j.1 (g j), by
    rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).mpr fun j _ ↦ ?_)
    exact (Polynomial.degree_monomial_le j.1 (g j)).trans_lt (WithBot.coe_lt_coe.mpr j.2)⟩

private lemma injective_evalDegreeLT (F : Type*) [Semiring F] (K : ℕ) :
    Function.Injective (evalDegreeLT F K) := by
  intro g₁ g₂ h
  have hp : (∑ j : Fin K, Polynomial.monomial j.1 (g₁ j)) =
      ∑ j : Fin K, Polynomial.monomial j.1 (g₂ j) := congrArg Subtype.val h
  funext j₀
  have hc := congrArg (fun p : F[X] ↦ p.coeff j₀.1) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply] at hc
  have h1 : (∑ j : Fin K, if j.1 = j₀.1 then g₁ j else 0) = g₁ j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; have hv : j.1 ≠ j₀.1 := fun hv ↦ hne (Fin.ext hv); simp [hv]
    · intro habs; exact (habs (Finset.mem_univ j₀)).elim
  have h2 : (∑ j : Fin K, if j.1 = j₀.1 then g₂ j else 0) = g₂ j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hne; have hv : j.1 ≠ j₀.1 := fun hv ↦ hne (Fin.ext hv); simp [hv]
    · intro habs; exact (habs (Finset.mem_univ j₀)).elim
  rwa [h1, h2] at hc

private lemma evalDegreeLT_coeff (F : Type*) [Semiring F] (K : ℕ)
    (f : Polynomial.degreeLT F K) :
    evalDegreeLT F K (fun j ↦ f.1.coeff j.1) = f := by
  apply Subtype.ext
  ext n
  simp only [evalDegreeLT, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hn : n < K
  · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin K)]
    · simp
    · intro j _ hne; have hv : j.1 ≠ n := fun hv ↦ hne (Fin.ext hv); simp [hv]
    · intro habs; exact (habs (Finset.mem_univ (⟨n, hn⟩ : Fin K))).elim
  · have h0 : (∑ j : Fin K, if j.1 = n then f.1.coeff j.1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [h0]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp f.2).trans_le
        (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hn)))).symm

private lemma exists_inner_list_ein {N s q : ℕ} (hN : 2 ≤ N) (hs : 11 ≤ s) (hq : 2 ≤ q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {β : Type*} [Fintype β]
    (hβ : Fintype.card β = q ^ s) :
    let m := ⌈64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2⌉₊
    8 / ε ≤ (m : ℝ) ∧ 1 ≤ m ∧
    ∃ Ein : Fin N × β → Fin m → Bool,
      Function.Injective Ein ∧
      IsListDeletionCode (1 / 2 - ε / 4) ⌈96 / ε ^ 2⌉₊
        ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)) := by
  classical
  intro m
  have hM_ge : (2 : ℝ) ^ (12 : ℝ) ≤ ((N * q ^ s : ℕ) : ℝ) := by
    have hnat : 2 ^ 12 ≤ N * q ^ s := by
      calc
        2 ^ 12 = 2 * 2 ^ 11 := by norm_num
        _ ≤ N * 2 ^ s := Nat.mul_le_mul hN (Nat.pow_le_pow_right (by norm_num) hs)
        _ ≤ N * q ^ s := Nat.mul_le_mul_left N (Nat.pow_le_pow_left hq s)
    rw [show (2 : ℝ) ^ (12 : ℝ) = ((2 ^ 12 : ℕ) : ℝ) by norm_num]
    exact_mod_cast hnat
  have hlogM_ge12 : 12 ≤ Real.logb 2 ((N * q ^ s : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((N * q ^ s : ℕ) : ℝ) := by
      linarith [show (0 : ℝ) < (2 : ℝ) ^ (12 : ℝ) by norm_num]
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpos]
    exact hM_ge
  have hm_ge8 : 8 / ε ≤ (m : ℝ) := by
    have h1 : 8 / ε ≤ 64 * 12 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    have h2 : 64 * 12 / ε ^ 2 ≤ 64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    exact h1.trans (h2.trans (Nat.le_ceil _))
  have hm_pos : 1 ≤ m := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge8
    exact_mod_cast hm_pos_r
  refine ⟨hm_ge8, hm_pos, ?_⟩
  rcases exists_binary_listDeletionCode_half_sub hm_pos (ε := ε / 4) (by positivity)
    (by linarith) with ⟨Cin, hCin_ne, hCin_list, hCin_rate⟩
  have hceil_eq : ⌈6 / (ε / 4) ^ 2⌉₊ = ⌈96 / ε ^ 2⌉₊ := by
    congr 1; field_simp; ring
  rw [hceil_eq] at hCin_list
  have hcard_ge : N * q ^ s ≤ Cin.card := by
    rw [blockCodeRate_of_card_two Fintype.card_bool] at hCin_rate
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hlog_ge : Real.logb 2 ((N * q ^ s : ℕ) : ℝ) ≤ Real.logb 2 (Cin.card : ℝ) := by
      have h1 : ((ε / 4) ^ 2 / 4) * (m : ℝ) ≤ Real.logb 2 (Cin.card : ℝ) :=
        (le_div_iff₀ hm_pos_r).mp hCin_rate
      have h2 : Real.logb 2 ((N * q ^ s : ℕ) : ℝ) ≤ ((ε / 4) ^ 2 / 4) * (m : ℝ) := by
        have hm_ceil : 64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
        have hrew : ((ε / 4) ^ 2 / 4) *
            (64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2) =
            Real.logb 2 ((N * q ^ s : ℕ) : ℝ) := by field_simp; ring
        calc
          Real.logb 2 ((N * q ^ s : ℕ) : ℝ)
            = ((ε / 4) ^ 2 / 4) * (64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2) := hrew.symm
          _ ≤ ((ε / 4) ^ 2 / 4) * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ceil (by positivity)
      exact h2.trans h1
    have hCin_pos : (0 : ℝ) < (Cin.card : ℝ) := by exact_mod_cast hCin_ne.card_pos
    have hreal_le : ((N * q ^ s : ℕ) : ℝ) ≤ (Cin.card : ℝ) := by
      have hpos : (0 : ℝ) < ((N * q ^ s : ℕ) : ℝ) := by
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (12 : ℝ) by norm_num]
      have hr := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hlog_ge
      rwa [Real.rpow_logb (by norm_num) (by norm_num) hpos,
        Real.rpow_logb (by norm_num) (by norm_num) hCin_pos] at hr
    exact Nat.cast_le.mp hreal_le
  have hdom_card : Fintype.card (Fin N × β) ≤ Fintype.card Cin := by
    rw [Fintype.card_prod, Fintype.card_fin, hβ, Fintype.card_coe]
    exact hcard_ge
  let embSub : Fin N × β → Cin :=
    (Fintype.equivFin Cin).symm ∘ Fin.castLE hdom_card ∘ Fintype.equivFin (Fin N × β)
  let Ein : Fin N × β → Fin m → Bool := Subtype.val ∘ embSub
  have hEin_inj : Function.Injective Ein :=
    Subtype.val_injective.comp ((Fintype.equivFin Cin).symm.injective.comp
      ((Fin.castLE_injective hdom_card).comp (Fintype.equivFin _).injective))
  have hsub_Cin : (Finset.univ.image Ein : Set (Fin m → Bool)) ⊆ (Cin : Set (Fin m → Bool)) := by
    intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨p, _, rfl⟩
    exact (embSub p).2
  exact ⟨Ein, hEin_inj, hCin_list.subset hsub_Cin⟩

private lemma pv_concat_rate_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {K q : ℕ} (hK : 1 < K) (hq_ge2 : 2 ≤ q)
    (hNq : ⌈8 * ((⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11 : ℕ) + 1 : ℝ) / ε⌉₊ * K ≤ q) :
    let s : ℕ := ⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11
    let N : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊ * K
    let m : ℕ := ⌈64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2⌉₊
    ε ^ 3 / (200000 * (Real.logb 2 (1 / ε)) ^ 2) ≤
      Real.logb 2 ((q ^ K : ℕ) : ℝ) / ((N * m : ℕ) : ℝ) := by
  intro s N m
  set ratio : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hq_ge2)
  have hlog_card : Real.logb 2 ((q ^ K : ℕ) : ℝ) = (K : ℝ) * Real.logb 2 (q : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos]
  have h1eps_gt2 : (2 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hL_gt1 : (1 : ℝ) < Real.logb 2 (1 / ε) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    simpa using h1eps_gt2
  have hlogq_ge1 : (1 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hq_pos]
    simpa using (show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq_ge2)
  have hr_pos : 1 ≤ ratio := Nat.ceil_pos.mpr (by positivity)
  have hN_ge2 : 2 ≤ N := le_trans hK (Nat.le_mul_of_pos_left K hr_pos)
  have hNqs_ge2 : (2 : ℝ) ≤ ((N * q ^ s : ℕ) : ℝ) := by
    have hqs_pos : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
    exact_mod_cast (show 2 ≤ N * q ^ s by nlinarith)
  have hlog_Nqs_ge1 : (1 : ℝ) ≤ Real.logb 2 ((N * q ^ s : ℕ) : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hNqs_ge2
  have hm_le : (m : ℝ) ≤ 65 * ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 := by
    have hnn : (0 : ℝ) ≤ 64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2 :=
      div_nonneg (by linarith) (by positivity)
    have hlt := Nat.ceil_lt_add_one hnn
    have hNqs_le : ((N * q ^ s : ℕ) : ℝ) ≤ (q : ℝ) ^ (s + 1) := by
      have hnat : N * q ^ s ≤ q ^ (s + 1) := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right (q ^ s) hNq
      exact_mod_cast hnat
    have hlog_le : Real.logb 2 ((N * q ^ s : ℕ) : ℝ) ≤
        ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hNqs_le
      rw [← Real.rpow_natCast, Real.logb_rpow_eq_mul_logb_of_pos hq_pos] at h1
      push_cast at h1 ⊢
      exact h1
    have h1_le : (1 : ℝ) ≤ ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hs1 : (12 : ℝ) ≤ (s : ℝ) + 1 := by dsimp [s]; push_cast; linarith
      nlinarith
    have h64 : 64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2 ≤
        64 * ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    have h65_eq : 64 * ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 +
        ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 =
        65 * ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2 := by ring
    dsimp only [m]
    linarith
  have hr_le : (ratio : ℝ) ≤ 9 * ((s : ℝ) + 1) / ε := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) / ε by positivity)
    have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) / ε := by
      rw [le_div_iff₀ hε0]
      have hs1 : (12 : ℝ) ≤ (s : ℝ) + 1 := by dsimp [s]; push_cast; linarith
      nlinarith
    have h9_eq : 8 * ((s : ℝ) + 1) / ε + ((s : ℝ) + 1) / ε = 9 * ((s : ℝ) + 1) / ε := by ring
    dsimp only [ratio]
    linarith
  have hs1_le : (s : ℝ) + 1 ≤ 17 * Real.logb 2 (1 / ε) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * Real.logb 2 (1 / ε) by positivity)
    dsimp only [s]; push_cast; linarith
  have hdenom_le : ((N * m : ℕ) : ℝ) ≤
      (200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * ((K : ℝ) * Real.logb 2 (q : ℝ)) := by
    have hrm : (ratio : ℝ) * (m : ℝ) ≤
        585 * ((s : ℝ) + 1) ^ 2 * Real.logb 2 (q : ℝ) / ε ^ 3 := by
      have hm1 := mul_le_mul hr_le hm_le (Nat.cast_nonneg _) (by positivity)
      have hrew : (9 * ((s : ℝ) + 1) / ε) *
          (65 * ((s : ℝ) + 1) * Real.logb 2 (q : ℝ) / ε ^ 2) =
          585 * ((s : ℝ) + 1) ^ 2 * Real.logb 2 (q : ℝ) / ε ^ 3 := by field_simp; ring
      exact hm1.trans_eq hrew
    have hs_sq : 585 * ((s : ℝ) + 1) ^ 2 ≤ 200000 * (Real.logb 2 (1 / ε)) ^ 2 := by
      have hsq : ((s : ℝ) + 1) ^ 2 ≤ (17 * Real.logb 2 (1 / ε)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs1_le 2
      nlinarith
    have hrm2 : (ratio : ℝ) * (m : ℝ) ≤
        (200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * Real.logb 2 (q : ℝ) := by
      refine hrm.trans ?_
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right hs_sq (by linarith)
    have hNm_eq : ((N * m : ℕ) : ℝ) = (K : ℝ) * ((ratio : ℝ) * (m : ℝ)) := by
      dsimp only [N]; push_cast; ring
    rw [hNm_eq]
    calc
      (K : ℝ) * ((ratio : ℝ) * (m : ℝ))
        ≤ (K : ℝ) * ((200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * Real.logb 2 (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hrm2 (Nat.cast_nonneg _)
      _ = (200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * ((K : ℝ) * Real.logb 2 (q : ℝ)) := by
          ring
  rw [hlog_card]
  have hNm_pos : (0 : ℝ) < ((N * m : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < 64 * Real.logb 2 ((N * q ^ s : ℕ) : ℝ) / ε ^ 2 :=
      div_pos (by linarith) (by positivity)
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hpos
    exact_mod_cast Nat.mul_pos (by omega) hm_pos
  rw [le_div_iff₀ hNm_pos]
  have hrew_lhs : (ε ^ 3 / (200000 * (Real.logb 2 (1 / ε)) ^ 2)) *
      ((200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * ((K : ℝ) * Real.logb 2 (q : ℝ))) =
      (K : ℝ) * Real.logb 2 (q : ℝ) := by
    have hL_ne : Real.logb 2 (1 / ε) ≠ 0 := by linarith
    field_simp
  calc
    ε ^ 3 / (200000 * (Real.logb 2 (1 / ε)) ^ 2) * ((N * m : ℕ) : ℝ)
      ≤ ε ^ 3 / (200000 * (Real.logb 2 (1 / ε)) ^ 2) *
          ((200000 * (Real.logb 2 (1 / ε)) ^ 2 / ε ^ 3) * ((K : ℝ) * Real.logb 2 (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hdenom_le (by positivity)
    _ = (K : ℝ) * Real.logb 2 (q : ℝ) := hrew_lhs

/-- Concatenating an explicit `ZMod 2`-linear Frobenius Parvaresh–Vardy outer code over a finite
extension `F` with an injective binary `(1 / 2 - ε / 4, ⌈96 / ε ^ 2⌉₊)`-list-decodable inner code
yields a nonempty binary `(1 / 2 - ε)`-list-decodable deletion code of rate at least
`ε ^ 3 / (200000 * (log₂ (1 / ε)) ^ 2)` and list size at most
`⌊(1 / ε) ^ (120 * log₂ (2 * log₂ (1 / ε)))⌋₊`, equipped with two-stage sliding-window + Frobenius
Parvaresh–Vardy list-recovery decoding via `windowListRecoverSets`. -/
theorem exists_binary_windowPV_listDeletionCode (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod 2) F] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {K : ℕ} (hK : 1 < K)
    (hNq : ⌈8 * ((⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11 : ℕ) + 1 : ℝ) / ε⌉₊ * K ≤ Fintype.card F) :
    let s : ℕ := ⌈4 * Real.logb 2 (1 / ε)⌉₊ + 11
    let N : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊ * K
    let m : ℕ := ⌈64 * Real.logb 2 ((N * (Fintype.card F) ^ s : ℕ) : ℝ) / ε ^ 2⌉₊
    let L_out : ℕ := ⌊(1 / ε) ^ (120 * Real.logb 2 (2 * Real.logb 2 (1 / ε)))⌋₊
    ∃ (α : Fin N → F) (E : F[X]) (hE : E.Monic) (u : ℕ)
      (Ein : Fin N × (Fin s → F) → Fin m → Bool)
      (Cout : Finset (Fin N → (Fin s → F))),
      let C : Finset (Fin (N * m) → Bool) :=
        Cout.image fun c ↦ concatWord fun i ↦ Ein (i, c i)
      Function.Injective α ∧
      Irreducible E ∧
      E.natDegree = K ∧
      Function.Injective (frobeniusPVLinearMap (ZMod 2) α E hE K s u) ∧
      (Cout : Set (Fin N → (Fin s → F))) =
        Set.range (frobeniusPVLinearMap (ZMod 2) α E hE K s u) ∧
      Function.Injective Ein ∧
      IsListDeletionCode (1 / 2 - ε / 4) ⌈96 / ε ^ 2⌉₊
        ((Finset.univ.image Ein : Finset (Fin m → Bool)) : Set (Fin m → Bool)) ∧
      C.Nonempty ∧
      1 ≤ N * m ∧
      IsListDeletionCode (1 / 2 - ε) L_out (C : Set (Fin (N * m) → Bool)) ∧
      ε ^ 3 / (200000 * (Real.logb 2 (1 / ε)) ^ 2) ≤ blockCodeRate C ∧
      ∀ y : List Bool, y.length ≤ N * m →
        let S_cand := windowListRecoverSets
          ⌈(1 / 2 + ε / 4) * (m : ℝ)⌉₊ ⌊(ε / 4) * (m : ℝ)⌋₊ Ein y
        (∑ i : Fin N, (S_cand i).card) ≤ N * (⌈10 / ε⌉₊ * ⌈96 / ε ^ 2⌉₊) ∧
        ∃ Out : Finset (Fin N → (Fin s → F)), Out.card ≤ L_out ∧
          (∀ c : Fin N → (Fin s → F),
            c ∈ Out ↔
              c ∈ Set.range (frobeniusPVLinearMap (ZMod 2) α E hE K s u) ∧
              ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S_cand i} : ℝ)) ∧
          (∀ c ∈ Cout,
            y ∈ fracDeletionOutputs (1 / 2 - ε) (concatWord fun i ↦ Ein (i, c i)) →
              c ∈ Out) := by
  classical
  intro s N m L_out
  set ratio : ℕ := ⌈8 * ((s : ℝ) + 1) / ε⌉₊
  set L_in : ℕ := ⌈96 / ε ^ 2⌉₊
  set ℓ : ℕ := ⌈10 / ε⌉₊ * L_in
  have hr_pos : 1 ≤ ratio := Nat.ceil_pos.mpr (by positivity)
  have hKN : K ≤ N := Nat.le_mul_of_pos_left K hr_pos
  have hN_ge2 : 2 ≤ N := le_trans hK hKN
  have hq_ge2 : 2 ≤ Fintype.card F := le_trans hN_ge2 hNq
  have hℓ_pos : 1 ≤ ℓ := Nat.mul_le_mul (Nat.ceil_pos.mpr (by positivity))
    (Nat.ceil_pos.mpr (by positivity))
  rcases exists_frobeniusPV_listRecover (ZMod 2) F (s := s) (K := K) (N := N) (ℓ := ℓ)
    (by omega) hK hKN hNq hℓ_pos with ⟨α, E, hE, u, hα, hE_irr, hEK, hPV_inj, hPV_rec⟩
  rcases exists_inner_list_ein hN_ge2 (s := s) (q := Fintype.card F) (by omega)
    hq_ge2 hε0 hε1 (β := Fin s → F) (by simp) with ⟨hm_ge8, hm_pos, Ein, hEin_inj, hCin⟩
  let encPV : (Fin K → F) → (Fin N → (Fin s → F)) :=
    fun g ↦ frobeniusPVLinearMap (ZMod 2) α E hE K s u (evalDegreeLT F K g)
  have hencPV_inj : Function.Injective encPV := hPV_inj.comp (injective_evalDegreeLT F K)
  let Cout : Finset (Fin N → (Fin s → F)) := Finset.univ.image encPV
  have hCout_range : (Cout : Set (Fin N → (Fin s → F))) =
      Set.range (frobeniusPVLinearMap (ZMod 2) α E hE K s u) := by
    ext c
    simp only [Cout, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨evalDegreeLT F K g, hg⟩,
      fun ⟨f, hf⟩ ↦ ⟨fun j ↦ f.1.coeff j.1, by
        dsimp only [encPV]; rw [evalDegreeLT_coeff]; exact hf⟩⟩
  let C : Finset (Fin (N * m) → Bool) := Cout.image fun c ↦ concatWord fun i ↦ Ein (i, c i)
  have hCout_card : Cout.card = (Fintype.card F) ^ K := by
    rw [Finset.card_image_of_injective _ hencPV_inj, Finset.card_univ, Fintype.card_pi]
    simp
  have hC_card : C.card = (Fintype.card F) ^ K := by
    have hinj : Function.Injective (fun c : Fin N → (Fin s → F) ↦
        concatWord fun i ↦ Ein (i, c i)) := fun c₁ c₂ heq ↦
      indexLabelWord_injective (concatWord_comp_injective hEin_inj heq)
    rw [Finset.card_image_of_injective _ hinj, hCout_card]
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by rw [hC_card]; positivity)
  have hPV_bound : ∀ S_cand : Fin N → Finset (Fin s → F),
      (∑ i : Fin N, (S_cand i).card) ≤ N * ℓ →
      ∃ Out : Finset (Fin N → (Fin s → F)), Out.card ≤ L_out ∧
        ∀ c : Fin N → (Fin s → F),
          c ∈ Out ↔
            c ∈ Set.range (frobeniusPVLinearMap (ZMod 2) α E hE K s u) ∧
            ε * (N : ℝ) ≤ (Set.ncard {i : Fin N | c i ∈ S_cand i} : ℝ) := by
    intro S_cand hsum_S
    rcases hPV_rec S_cand hsum_S (pv_threshold_lt_eps hε0 hε1 hK) with ⟨Out, hOut_iff, hOut_card⟩
    refine ⟨Out, ?_, hOut_iff⟩
    have hcard_zmod : Fintype.card (ZMod 2) = 2 := ZMod.card 2
    rw [hcard_zmod] at hOut_card
    have hN_eq : (N : ℝ) = (ratio : ℝ) * (K : ℝ) := by exact_mod_cast (rfl : N = ratio * K)
    have hN_div_K : ((N : ℝ) * (ℓ : ℝ)) / (K : ℝ) = (ratio : ℝ) * (ℓ : ℝ) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hK)
      rw [hN_eq]; field_simp
    rw [hN_div_K] at hOut_card
    exact Nat.le_floor (hOut_card.trans (pv_list_size_le_rpow hε0 hε1))
  have hconcat := isListDeletionCode_concat_windowListRecover (by omega) hm_pos hε0 hε1 hm_ge8 Cout
    (fun S_cand hsum_S ↦ by
      rcases hPV_bound S_cand hsum_S with ⟨Out, hOut_le, hOut_iff⟩
      exact ⟨Out, hOut_le, fun c hc hag ↦
        (hOut_iff c).mpr ⟨hCout_range ▸ Finset.mem_coe.mpr hc, hag⟩⟩)
    hEin_inj hCin
  refine ⟨α, E, hE, u, Ein, Cout, hα, hE_irr, hEK, hPV_inj, hCout_range, hEin_inj, hCin,
    hC_ne, Nat.mul_pos (by omega) hm_pos, hconcat.1, ?_, fun y hy_le ↦ ?_⟩
  · rw [blockCodeRate_of_card_two Fintype.card_bool, hC_card]
    exact pv_concat_rate_ge hε0 hε1 hK hq_ge2 hNq
  · rcases hconcat.2 y hy_le with ⟨hsum_S, _⟩
    rcases hPV_bound _ hsum_S with ⟨Out, hOut_le, hOut_iff⟩
    have hm4 : 4 / ε ≤ (m : ℝ) := by
      have : 4 / ε ≤ 8 / ε := div_le_div_of_nonneg_right (by norm_num) hε0.le
      linarith
    refine ⟨hsum_S, Out, hOut_le, hOut_iff, fun c hc hy_out ↦ (hOut_iff c).mpr
      ⟨hCout_range ▸ Finset.mem_coe.mpr hc,
        ncard_agree_windowListRecoverSets_ge hm_pos hε0 hm4 Ein c hy_out⟩⟩

end TauCeti
