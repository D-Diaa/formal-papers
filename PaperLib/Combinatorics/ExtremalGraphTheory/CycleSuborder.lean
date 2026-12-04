module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge

/-!
# Cycle-Suborder Structure in 2-Vertex-Connected Graphs

This module proves `exists_cycle_suborder_of_isVertexConnected_two`: in any finite
`2`-vertex-connected simple graph `B` with a longest simple cycle `D` of length `t ≥ 4`, there
exist `m ≥ 2` with `t + 1 ≤ 2 * m`, an injective family `φ : Fin m ↪ V` of vertices of degree at
most `t - 1` in `B`, and a path-length matrix `p : Fin m → Fin m → ℕ` such that:

1. `t - 1 ≤ p i ((i + 1) mod m)` for every `i : Fin m`,
2. `t - 3 ≤ 2 * p i j` for every `i ≠ j : Fin m`, and
3. for all `i, j : Fin m`, `B` has a simple path from `φ i` to `φ j` of length at least `p i j`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {B : SimpleGraph V}

/-- Cyclic gap property for a sorted subset `M ⊆ ZMod t`: between two cyclically consecutive
elements `idxM i` and `idxM ((i + 1) mod m)` of `M`, no strictly intermediate element lies in `M`.
-/
private theorem zmod_sorted_gap_not_mem {t : ℕ} [NeZero t] (M : Finset (ZMod t))
    (hm : 2 ≤ M.card) (i : Fin ((M.image fun p : ZMod t ↦ (⟨p.val, ZMod.val_lt p⟩ : Fin t)).sort
      (· ≤ ·)).length) :
    let Mfin : Finset (Fin t) := M.image fun p ↦ ⟨p.val, ZMod.val_lt p⟩
    let ms : List (Fin t) := Mfin.sort (· ≤ ·)
    let m := ms.length
    let idxM : Fin m → ZMod t := fun r ↦ ((ms[r.val]).val : ZMod t)
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by
      have hlen : m = M.card := by
        rw [show m = ms.length from rfl, Finset.length_sort]
        exact Finset.card_image_of_injective M fun _ _ h ↦
          ZMod.val_injective t (congrArg Fin.val h)
      omega)⟩
    ∀ s : ℕ, 0 < s → s < (idxM j - idxM i).val → idxM i + (s : ZMod t) ∉ M := by
  intro Mfin ms m idxM j s hs_pos hs_lt hmemM
  have hMfin_card : Mfin.card = M.card :=
    Finset.card_image_of_injective M fun _ _ h ↦ ZMod.val_injective t (congrArg Fin.val h)
  have hms_len : m = M.card := by rw [show m = ms.length from rfl, Finset.length_sort, hMfin_card]
  have hms_sorted : ms.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Mfin (· ≤ ·)).and (Finset.sort_nodup Mfin (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hms_mem : ∀ x : Fin t, x ∈ ms ↔ x ∈ Mfin := fun _ ↦ Finset.mem_sort _
  have hidxM_val : ∀ r : Fin m, (idxM r).val = (ms[r.val]).val := fun r ↦
    ZMod.val_natCast_of_lt (ms[r.val]).isLt
  have hidxM_strict : StrictMono (fun r : Fin m ↦ (ms[r.val]).val) := fun a b hab ↦
    List.pairwise_iff_getElem.mp hms_sorted a.val b.val a.isLt b.isLt hab
  set d1 := (idxM j - idxM i).val
  have hd1_lt : d1 < t := ZMod.val_lt _
  let xfin : Fin t := ⟨(idxM i + (s : ZMod t)).val, ZMod.val_lt _⟩
  have hxfin_mem : xfin ∈ ms := (hms_mem _).mpr (Finset.mem_image.mpr ⟨_, hmemM, rfl⟩)
  obtain ⟨rIdx, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hxfin_mem
  let rF : Fin m := ⟨rIdx, hr_lt⟩
  have hr_val : (ms[rF.val]).val = (idxM i + (s : ZMod t)).val := congrArg Fin.val hr_eq
  have hi_lt := (ms[i.val]).isLt
  have hj_lt := (ms[j.val]).isLt
  have hr_ltD := (ms[rF.val]).isLt
  have hval_add : (idxM i + (s : ZMod t)).val = ((ms[i.val]).val + s) % t := by
    rw [ZMod.val_add, hidxM_val i, ZMod.val_natCast, Nat.add_mod_mod]
  by_cases hlast : i.val + 1 = m
  · have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by dsimp [j]; rw [hlast, Nat.mod_self])
    have h0_lt_i : (ms[0]'(by omega)).val < (ms[i.val]).val :=
      hidxM_strict (a := ⟨0, by omega⟩) (b := i) (by change 0 < i.val; omega)
    have hj_val : (ms[j.val]).val = (ms[0]'(by omega)).val := by rw [hj0]
    have hd1_eq : d1 = (ms[0]'(by omega)).val + t - (ms[i.val]).val := by
      have h1 : (idxM i + (d1 : ZMod t)).val = (idxM j).val := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      rw [ZMod.val_add, hidxM_val i, hidxM_val j, ZMod.val_natCast_of_lt hd1_lt, hj_val] at h1
      by_cases hsum : (ms[i.val]).val + d1 < t
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h' : (ms[i.val]).val + d1 = ((ms[i.val]).val + d1 - t) + t := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hr_ge0 : (ms[0]'(by omega)).val ≤ (ms[rF.val]).val :=
      hidxM_strict.monotone (a := ⟨0, by omega⟩) (b := rF) (by change 0 ≤ rF.val; omega)
    have hr_lei : (ms[rF.val]).val ≤ (ms[i.val]).val :=
      hidxM_strict.monotone (a := rF) (b := i) (by change rF.val ≤ i.val; omega)
    rw [hval_add] at hr_val
    by_cases hwrap : (ms[i.val]).val + s < t
    · rw [Nat.mod_eq_of_lt hwrap] at hr_val; omega
    · have h' : (ms[i.val]).val + s = ((ms[i.val]).val + s - t) + t := by omega
      rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr_val; omega
  · have hi_lt_m : i.val < m := i.isLt
    have hj_eq : j = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp [j]; exact Nat.mod_eq_of_lt (by omega))
    have hi_lt_j : (ms[i.val]).val < (ms[j.val]).val :=
      hidxM_strict (a := i) (b := j) (by rw [hj_eq]; change i.val < i.val + 1; omega)
    have hd1_eq : d1 = (ms[j.val]).val - (ms[i.val]).val := by
      have h1 : (idxM i + (d1 : ZMod t)).val = (idxM j).val := by
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      rw [ZMod.val_add, hidxM_val i, hidxM_val j, ZMod.val_natCast_of_lt hd1_lt] at h1
      by_cases hsum : (ms[i.val]).val + d1 < t
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have h' : (ms[i.val]).val + d1 = ((ms[i.val]).val + d1 - t) + t := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [hval_add, Nat.mod_eq_of_lt (by omega)] at hr_val
    by_cases hle : rF.val ≤ i.val
    · have := hidxM_strict.monotone (a := rF) (b := i) hle; omega
    · have hge : j.val ≤ rF.val := by rw [hj_eq]; change i.val + 1 ≤ rF.val; omega
      have := hidxM_strict.monotone (a := j) (b := rF) hge; omega

/-- Linear-spacing bridge lemma for the gap-2 case of
`exists_cycle_suborder_of_isVertexConnected_two`: if `dv w` has degree `≥ t = D.length` with all
neighbors in `D ∪ Rout`, and every `r l ∈ Rout` is adjacent to `dv (idxA l)` with
`idxA l ∉ {w, w + 1, w - 1}`, then `B` contains a simple path from `dv (w + 1)` to `dv (w - 1)` of
length at least `t - 1`. -/
private theorem exists_path_gap2_from_w_neighbors [Fintype V] [DecidableRel B.Adj]
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle) (h4 : 4 ≤ D.length)
    (w : ZMod D.length) (hdeg_w : D.length ≤ B.degree (dv D hD w))
    (Rout : Finset V) (hRout_not_D : ∀ x ∈ Rout, x ∉ D.support)
    (hNbr_sub : ∀ y : V, B.Adj (dv D hD w) y → y ∈ D.support ∨ y ∈ Rout)
    {k : ℕ} (r : Fin k → V) (hr_inj : Function.Injective r)
    (hr_surj : ∀ y ∈ Rout, ∃ l : Fin k, r l = y)
    (idxA : Fin k → ZMod D.length) (hidxA_inj : Function.Injective idxA)
    (hidxA_ne : ∀ l : Fin k, r l ∈ Rout →
      idxA l ≠ w ∧ idxA l ≠ w + 1 ∧ idxA l ≠ w - 1)
    (har_adj : ∀ l : Fin k, r l ∈ Rout → B.Adj (dv D hD (idxA l)) (r l)) :
    ∃ P0 : B.Walk (dv D hD (w + 1)) (dv D hD (w - 1)),
      P0.IsPath ∧ D.length - 1 ≤ P0.length := by
  classical
  have : NeZero D.length := ⟨by omega⟩
  let t := D.length
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  let ZsetW : Finset (ZMod D.length) :=
    (Finset.univ.filter fun l : Fin k ↦ r l ∈ Rout ∧ B.Adj (dv D hD w) (r l)).image idxA
  have hZset_bridge : ∀ z ∈ ZsetW,
      ∃ r0 : V, r0 ∉ D.support ∧ B.Adj (dv D hD w) r0 ∧ B.Adj r0 (dv D hD z) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
    obtain ⟨hlR, hlA⟩ := (Finset.mem_filter.mp hl).2
    exact ⟨r l, hRout_not_D (r l) hlR, hlA, (har_adj l hlR).symm⟩
  by_contra hno_lin
  push Not at hno_lin
  let Nlin : Finset ℕ := (Finset.Icc 0 (t - 2)).filter fun s ↦
    B.Adj (dv D hD w) (dv D hD (w + 1 + (s : ZMod D.length)))
  let Zlin : Finset ℕ := (Finset.Icc 0 (t - 2)).filter fun q ↦
    w + 1 + (q : ZMod D.length) ∈ ZsetW
  have hNlin_sub : ∀ s ∈ Nlin, 0 ≤ s ∧ s ≤ t - 2 := fun s hs ↦
    Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  have hZlin_sub : ∀ q ∈ Zlin, 1 ≤ q ∧ q + 1 ≤ t - 2 := by
    intro q hq
    have hqIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqZ := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_image.mp hqZ with ⟨l, hl, hlq⟩
    have hlR := (Finset.mem_filter.mp hl).2.1
    obtain ⟨_, hne_succ, hne_pred⟩ := hidxA_ne l hlR
    have hq_ne0 : q ≠ 0 := by
      rintro rfl
      apply hne_succ
      rw [hlq]; simp
    have hq_ne_end : q ≠ t - 2 := by
      rintro rfl
      apply hne_pred
      rw [hlq]
      have hcast : ((t - 2 : ℕ) : ZMod D.length) + 2 = 0 := by
        rw [show (2 : ZMod D.length) = ((2 : ℕ) : ZMod D.length) from rfl,
          ← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
      have h1 : w + 1 + ((t - 2 : ℕ) : ZMod D.length) + 1 = w := by
        calc w + 1 + ((t - 2 : ℕ) : ZMod D.length) + 1
            = w + (((t - 2 : ℕ) : ZMod D.length) + 2) := by ring
          _ = w + 0 := by rw [hcast]
          _ = w := add_zero w
      calc w + 1 + ((t - 2 : ℕ) : ZMod D.length)
          = (w + 1 + ((t - 2 : ℕ) : ZMod D.length) + 1) - 1 := by ring
        _ = w - 1 := by rw [h1]
    omega
  have hw_ne_lin : ∀ k : ℕ, k ≤ t - 2 →
      dv D hD w ≠ dv D hD (w + 1 + (k : ZMod D.length)) := by
    intro k hk heq
    have h1 : (0 : ZMod D.length) = ((1 + k : ℕ) : ZMod D.length) := by
      push_cast
      have hdv := dv_injective hD heq
      have : w + 0 = w + (1 + (k : ZMod D.length)) := by
        calc w + 0 = w := add_zero w
          _ = w + 1 + (k : ZMod D.length) := hdv
          _ = w + (1 + (k : ZMod D.length)) := by ring
      exact add_left_cancel this
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have hlin_ne : ∀ {a b : ℕ}, a < b → b ≤ t - 2 →
      dv D hD (w + 1 + (a : ZMod D.length)) ≠ dv D hD (w + 1 + (b : ZMod D.length)) := by
    intro a b hab hb heq
    have hv := congrArg ZMod.val (add_left_cancel (dv_injective hD heq))
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hlin_bridge_contra : ∀ {s e : ℕ}, s < e → e ≤ t - 2 →
      ∀ (br : B.Walk (dv D hD (w + 1 + (s : ZMod D.length)))
          (dv D hD (w + 1 + (e : ZMod D.length)))),
      br.IsPath → (e - s) + 1 ≤ br.length →
      (∀ z ∈ br.support,
        z ≠ dv D hD (w + 1 + (s : ZMod D.length)) →
        z ≠ dv D hD (w + 1 + (e : ZMod D.length)) →
        z = dv D hD w ∨ z ∉ D.support) → False := by
    intro s e hse he br hbr hlen hint
    obtain ⟨P0, hP0, hP0l⟩ := exists_path_via_linear_bridge hD w hse he br hbr
      fun z hz hs' he' k hk hzeq ↦ by
        rcases hint z hz hs' he' with rfl | hznot
        · exact hw_ne_lin k hk hzeq
        · exact hznot (hzeq ▸ dv_mem_support hD _)
    have hlt := hno_lin P0 hP0
    omega
  have hlin_space := card_add_card_le_half_of_range_spacing (a := 0) (b := t - 2) Nlin Zlin
    hNlin_sub hZlin_sub
    (fun s hs hs1 ↦ by
      have h1 := (Finset.mem_filter.mp hs).2
      have h2' := (Finset.mem_filter.mp hs1).2
      have hle := (hNlin_sub (s + 1) hs1).2
      have hne_s := (hw_ne_lin s (by omega)).symm
      have hne_e := (hw_ne_lin (s + 1) hle).symm
      have hne_se := hlin_ne (a := s) (b := s + 1) (by omega) hle
      let br : B.Walk _ _ := Walk.cons h1.symm (Walk.cons h2' .nil)
      exact hlin_bridge_contra (s := s) (e := s + 1) (by omega) hle br
        (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]; exact hne_e.symm))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]; exact ⟨hne_s, hne_se⟩))
        (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inl rfl
          · exact (hne rfl).elim))
    (fun s hs hq ↦ by
      have h1 := (Finset.mem_filter.mp hs).2
      obtain ⟨r0, hr0, hwr, hrz⟩ := hZset_bridge _ (Finset.mem_filter.mp hq).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      let br : B.Walk _ _ := Walk.cons h1.symm (Walk.cons hwr (Walk.cons hrz .nil))
      have hbr_p : br.IsPath := by
        have hr0_ne : ∀ z ∈ D.support, r0 ≠ z := fun z hz h ↦ hr0 (h ▸ hz)
        have hw_ne_s := (hw_ne_lin s (by omega)).symm
        have hw_ne_e := (hw_ne_lin (s + 1) hle).symm
        have hse_ne := hlin_ne (a := s) (b := s + 1) (by omega) hle
        refine Walk.IsPath.cons (Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]
                exact hr0_ne _ (dv_mem_support hD _)))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr0_ne _ (dv_mem_support hD _)).symm, hw_ne_e.symm⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hw_ne_s, (hr0_ne _ (dv_mem_support hD _)).symm, hse_ne⟩)
      exact hlin_bridge_contra (s := s) (e := s + 1) (by omega) hle br hbr_p (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inl rfl
          · exact Or.inr hr0
          · exact (hne rfl).elim))
    (fun s hs hq ↦ by
      have h1 := (Finset.mem_filter.mp hs).2
      obtain ⟨r0, hr0, hwr, hrz⟩ := hZset_bridge _ (Finset.mem_filter.mp hq).2
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      let br : B.Walk _ _ := Walk.cons h1.symm (Walk.cons hwr (Walk.cons hrz .nil))
      have hbr_p : br.IsPath := by
        have hr0_ne : ∀ z ∈ D.support, r0 ≠ z := fun z hz h ↦ hr0 (h ▸ hz)
        have hw_ne_s := (hw_ne_lin s (by omega)).symm
        have hw_ne_e := (hw_ne_lin (s + 2) hle).symm
        have hse_ne := hlin_ne (a := s) (b := s + 2) (by omega) hle
        refine Walk.IsPath.cons (Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]
                exact hr0_ne _ (dv_mem_support hD _)))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr0_ne _ (dv_mem_support hD _)).symm, hw_ne_e.symm⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hw_ne_s, (hr0_ne _ (dv_mem_support hD _)).symm, hse_ne⟩)
      exact hlin_bridge_contra (s := s) (e := s + 2) (by omega) hle br hbr_p (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inl rfl
          · exact Or.inr hr0
          · exact (hne rfl).elim))
    (fun q hq hs ↦ by
      obtain ⟨r0, hr0, hwr, hrz⟩ := hZset_bridge _ (Finset.mem_filter.mp hq).2
      have h2' := (Finset.mem_filter.mp hs).2
      have hle := (hNlin_sub (q + 1) hs).2
      let br : B.Walk _ _ := Walk.cons hrz.symm (Walk.cons hwr.symm (Walk.cons h2' .nil))
      have hbr_p : br.IsPath := by
        have hr0_ne : ∀ z ∈ D.support, r0 ≠ z := fun z hz h ↦ hr0 (h ▸ hz)
        have hw_ne_s := (hw_ne_lin q (by omega)).symm
        have hw_ne_e := (hw_ne_lin (q + 1) hle).symm
        have hse_ne := hlin_ne (a := q) (b := q + 1) (by omega) hle
        refine Walk.IsPath.cons (Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]; exact hw_ne_e.symm))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hr0_ne _ (dv_mem_support hD _), hr0_ne _ (dv_mem_support hD _)⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr0_ne _ (dv_mem_support hD _)).symm, hw_ne_s, hse_ne⟩)
      exact hlin_bridge_contra (s := q) (e := q + 1) (by omega) hle br hbr_p (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inr hr0
          · exact Or.inl rfl
          · exact (hne rfl).elim))
    (fun q hq hs ↦ by
      obtain ⟨r0, hr0, hwr, hrz⟩ := hZset_bridge _ (Finset.mem_filter.mp hq).2
      have h2' := (Finset.mem_filter.mp hs).2
      have hle := (hNlin_sub (q + 2) hs).2
      let br : B.Walk _ _ := Walk.cons hrz.symm (Walk.cons hwr.symm (Walk.cons h2' .nil))
      have hbr_p : br.IsPath := by
        have hr0_ne : ∀ z ∈ D.support, r0 ≠ z := fun z hz h ↦ hr0 (h ▸ hz)
        have hw_ne_s := (hw_ne_lin q (by omega)).symm
        have hw_ne_e := (hw_ne_lin (q + 2) hle).symm
        have hse_ne := hlin_ne (a := q) (b := q + 2) (by omega) hle
        refine Walk.IsPath.cons (Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]; exact hw_ne_e.symm))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hr0_ne _ (dv_mem_support hD _), hr0_ne _ (dv_mem_support hD _)⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr0_ne _ (dv_mem_support hD _)).symm, hw_ne_s, hse_ne⟩)
      exact hlin_bridge_contra (s := q) (e := q + 2) (by omega) hle br hbr_p (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inr hr0
          · exact Or.inl rfl
          · exact (hne rfl).elim))
    (fun q hq hq3 ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hq).2 with ⟨l1, hl1, hl1_eq⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hq3).2 with ⟨l2, hl2, hl2_eq⟩
      have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq3).1).2
      have hl12 : l1 ≠ l2 := fun h ↦ by
        subst h
        have hv := congrArg ZMod.val (add_left_cancel (hl1_eq.symm.trans hl2_eq))
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
      have hr12 : r l1 ≠ r l2 := fun h ↦ hl12 (hr_inj h)
      obtain ⟨hr1R, hwr1⟩ := (Finset.mem_filter.mp hl1).2
      obtain ⟨hr2R, hwr2⟩ := (Finset.mem_filter.mp hl2).2
      have hr1_out : r l1 ∉ D.support := hRout_not_D (r l1) hr1R
      have hr2_out : r l2 ∉ D.support := hRout_not_D (r l2) hr2R
      have hq1_r1 : B.Adj (dv D hD (w + 1 + (q : ZMod D.length))) (r l1) := by
        rw [← hl1_eq]; exact har_adj l1 hr1R
      have hr2_q2 : B.Adj (r l2) (dv D hD (w + 1 + ((q + 3 : ℕ) : ZMod D.length))) := by
        rw [← hl2_eq]; exact (har_adj l2 hr2R).symm
      let br : B.Walk _ _ :=
        Walk.cons hq1_r1 (Walk.cons hwr1.symm (Walk.cons hwr2 (Walk.cons hr2_q2 .nil)))
      have hbr_p : br.IsPath := by
        have hr1_ne : ∀ z ∈ D.support, r l1 ≠ z := fun z hz h ↦ hr1_out (h ▸ hz)
        have hr2_ne : ∀ z ∈ D.support, r l2 ≠ z := fun z hz h ↦ hr2_out (h ▸ hz)
        have hw_ne_s := (hw_ne_lin q (by omega)).symm
        have hw_ne_e := (hw_ne_lin (q + 3) hle).symm
        have hse_ne := hlin_ne (a := q) (b := q + 3) (by omega) hle
        refine Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons
          (Walk.IsPath.cons Walk.IsPath.nil
            (by simp only [Walk.support_nil, List.mem_singleton]
                exact hr2_ne _ (dv_mem_support hD _)))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr2_ne _ (dv_mem_support hD _)).symm, hw_ne_e.symm⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨hr1_ne _ (dv_mem_support hD _), hr12, hr1_ne _ (dv_mem_support hD _)⟩))
          (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false, not_or]
              exact ⟨(hr1_ne _ (dv_mem_support hD _)).symm, hw_ne_s,
                (hr2_ne _ (dv_mem_support hD _)).symm, hse_ne⟩)
      exact hlin_bridge_contra (s := q) (e := q + 3) (by omega) hle br hbr_p (by simp [br])
        (fun z hz hns hne ↦ by
          simp only [br, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl
          · exact (hns rfl).elim
          · exact Or.inr hr1_out
          · exact Or.inl rfl
          · exact Or.inr hr2_out
          · exact (hne rfl).elim))
  have hNlin_card : Nlin.card = (B.neighborFinset (dv D hD w) ∩ Dset).card := by
    refine Finset.card_bij (fun s _ ↦ dv D hD (w + 1 + (s : ZMod D.length))) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hs).2,
        (hDset_mem _).mpr (dv_mem_support hD _)⟩
    · intro s1 hs1 s2 hs2 heq
      have hv := congrArg ZMod.val (add_left_cancel (dv_injective hD heq))
      have hs1' := (hNlin_sub s1 hs1).2
      have hs2' := (hNlin_sub s2 hs2).2
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; exact hv
    · intro y hy
      obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
      obtain ⟨q, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
      have hqw : q ≠ w := fun h ↦ B.loopless.irrefl _ (h ▸ (B.mem_neighborFinset _ _).mp hyN)
      let s := (q - (w + 1)).val
      have hs_le : s ≤ t - 2 := by
        have hs_lt := ZMod.val_lt (q - (w + 1))
        by_contra hgt
        have hs_eq : s = t - 1 := by omega
        have h1 : (q - (w + 1)) + 1 = 0 := by
          have : (s : ZMod D.length) + 1 = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, hs_eq, Nat.sub_add_cancel (by omega),
              ZMod.natCast_self]
          rwa [ZMod.natCast_zmod_val] at this
        exact hqw (sub_eq_zero.mp (by calc q - w = (q - (w + 1)) + 1 := by ring
          _ = 0 := h1))
      have hq_eq : w + 1 + (s : ZMod D.length) = q := by rw [ZMod.natCast_zmod_val]; ring
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs_le⟩,
        by rw [hq_eq]; exact (B.mem_neighborFinset _ _).mp hyN⟩, by rw [hq_eq]⟩
  have hZlin_card : Zlin.card = (B.neighborFinset (dv D hD w) ∩ Rout).card := by
    have hZlin_eq_Z : Zlin.card = ZsetW.card := by
      refine Finset.card_bij (fun q _ ↦ w + 1 + (q : ZMod D.length))
        (fun q hq ↦ (Finset.mem_filter.mp hq).2) ?_ ?_
      · intro q1 hq1 q2 hq2 heq
        have hv := congrArg ZMod.val (add_left_cancel heq)
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).2
        have h2' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq2).1).2
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact hv
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
        have hzw : idxA l ≠ w := (hidxA_ne l (Finset.mem_filter.mp hl).2.1).1
        let q := (idxA l - (w + 1)).val
        have hq_le : q ≤ t - 2 := by
          have hq_lt := ZMod.val_lt (idxA l - (w + 1))
          by_contra hgt
          have hq_eq : q = t - 1 := by omega
          have h1 : (idxA l - (w + 1)) + 1 = 0 := by
            have : (q : ZMod D.length) + 1 = 0 := by
              rw [← Nat.cast_one, ← Nat.cast_add, hq_eq, Nat.sub_add_cancel (by omega),
                ZMod.natCast_self]
            rwa [ZMod.natCast_zmod_val] at this
          exact hzw (sub_eq_zero.mp (by calc idxA l - w = (idxA l - (w + 1)) + 1 := by ring
            _ = 0 := h1))
        have hz_eq : w + 1 + (q : ZMod D.length) = idxA l := by rw [ZMod.natCast_zmod_val]; ring
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hq_le⟩,
          hz_eq ▸ hz⟩, hz_eq⟩
    rw [hZlin_eq_Z, Finset.card_image_of_injective _ hidxA_inj]
    refine Finset.card_bij (fun l _ ↦ r l) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_
    · intro l hl
      obtain ⟨h1, h2'⟩ := (Finset.mem_filter.mp hl).2
      exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr h2', h1⟩
    · intro y hy
      obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
      obtain ⟨l, rfl⟩ := hr_surj y hyR
      exact ⟨l, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset _ _).mp hyN⟩, rfl⟩
  have hsub_w : B.neighborFinset (dv D hD w) ⊆
      (B.neighborFinset (dv D hD w) ∩ Dset) ∪ (B.neighborFinset (dv D hD w) ∩ Rout) := by
    intro y hy
    rcases hNbr_sub y ((B.mem_neighborFinset _ _).mp hy) with hyD | hyR
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, (hDset_mem y).mpr hyD⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyR⟩)
  have hcard_w := (Finset.card_le_card hsub_w).trans (Finset.card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at hcard_w
  omega

/-- **2-connected cycle-suborder theorem**: in any finite `2`-vertex-connected simple graph `B`
with a longest simple cycle `D` of length `t ≥ 4`, there exist `m ≥ 2` with `t + 1 ≤ 2 * m`, an
injective map `φ : Fin m ↪ V` into `{v | B.degree v ≤ t - 1}`, and a path-length matrix
`p : Fin m → Fin m → ℕ` satisfying:
- `t - 1 ≤ p i ((i + 1) mod m)` for all `i : Fin m`,
- `t - 3 ≤ 2 * p i j` for all `i ≠ j : Fin m`, and
- every pair `(i, j)` has a simple path `B.Walk (φ i) (φ j)` of length at least `p i j`. -/
theorem exists_cycle_suborder_of_isVertexConnected_two [Fintype V] [DecidableRel B.Adj]
    (h2 : B.IsVertexConnected 2)
    {v₀ : V} {D : B.Walk v₀ v₀} (hD : D.IsCycle)
    (hDmax : ∀ (w : V) (c : B.Walk w w), c.IsCycle → c.length ≤ D.length)
    (h4 : 4 ≤ D.length) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (_ : D.length + 1 ≤ 2 * m) (φ : Fin m ↪ V)
      (p : Fin m → Fin m → ℕ),
      (∀ i : Fin m, B.degree (φ i) ≤ D.length - 1) ∧
      (∀ i : Fin m, D.length - 1 ≤ p i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i j : Fin m, i ≠ j → D.length - 3 ≤ 2 * p i j) ∧
      (∀ i j : Fin m, ∃ P : B.Walk (φ i) (φ j), P.IsPath ∧ p i j ≤ P.length) := by
  classical
  have : NeZero D.length := ⟨by omega⟩
  let t := D.length
  let Dset : Finset V := D.support.toFinset
  have hDset_mem : ∀ x, x ∈ Dset ↔ x ∈ D.support := fun _ ↦ List.mem_toFinset
  let U : Finset V := Finset.univ.filter fun v : V ↦ B.degree v ≤ t - 1
  let UD : Finset V := U ∩ Dset
  let WD : Finset V := Dset \ UD
  let Uout : Finset V := U \ Dset
  obtain ⟨k, a, b, P, R, r, hR_card, hR_not_UD, ha_WD, hb_Uout, hP_path, hP_meet_D, hP_disj,
    hr_supp, hr_mem_R, hr_inj, hR_eq_img, hr_unique_on_P, hWD_nbr_sub, har_adj⟩ :=
    exists_menger_matching_and_empty_Q h2 hD hDmax h4
  let Rout : Finset V := R \ WD
  have hRout_not_D : ∀ x ∈ Rout, x ∉ Dset := by
    intro x hx hxD
    have hxR := (Finset.mem_sdiff.mp hx).1
    have hxnotWD := (Finset.mem_sdiff.mp hx).2
    exact hxnotWD (Finset.mem_sdiff.mpr ⟨hxD, hR_not_UD x hxR⟩)
  -- Define `M` and `Y` as subsets of `ZMod D.length`.
  let idxA : Fin k → ZMod D.length := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose
  have hidxA_eq : ∀ i : Fin k, dv D hD (idxA i) = a i := fun i ↦
    (exists_dv_eq hD ((hDset_mem (a i)).mp (Finset.mem_sdiff.mp (ha_WD i)).1)).choose_spec
  have hidxA_inj : Function.Injective idxA := by
    intro i j hij
    have haeq : a i = a j := (hidxA_eq i).symm.trans ((congrArg (dv D hD) hij).trans (hidxA_eq j))
    by_contra hne
    have hj_st : a i ∈ (P j).support := by
      have h : ∀ u : V, u = a j → u ∈ (P j).support := by
        rintro _ rfl; exact (P j).start_mem_support
      exact h (a i) haeq
    exact List.disjoint_left.mp (hP_disj hne) (P i).start_mem_support hj_st
  let M : Finset (ZMod D.length) :=
    Finset.univ.filter fun p ↦ dv D hD p ∈ UD ∨ ∃ i : Fin k, idxA i = p
  let Y : Finset (ZMod D.length) := Finset.univ \ M
  have hY_in_WD_notR : ∀ w ∈ Y, dv D hD w ∈ WD \ R := by
    intro w hw
    have hw_notM : w ∉ M := (Finset.mem_sdiff.mp hw).2
    have hnotUD : dv D hD w ∉ UD := fun h ↦
      hw_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have hnotA : ∀ i : Fin k, idxA i ≠ w := fun i hi ↦
      hw_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, hi⟩⟩)
    have hwWD : dv D hD w ∈ WD :=
      Finset.mem_sdiff.mpr ⟨(hDset_mem _).mpr (dv_mem_support hD w), hnotUD⟩
    refine Finset.mem_sdiff.mpr ⟨hwWD, fun hwR ↦ ?_⟩
    rw [hR_eq_img] at hwR
    rcases Finset.mem_image.mp hwR with ⟨i, _, hiw⟩
    have haeq : dv D hD w = a i := hP_meet_D i (dv D hD w) (hiw ▸ hr_supp i)
      ((hDset_mem _).mpr (dv_mem_support hD w))
    exact hnotA i (dv_injective hD ((hidxA_eq i).trans haeq.symm))
  -- For every `w ∈ Y`, define `A(w)` (non-neighbors on `D`) and `Z(w)` (Menger indices).
  let Aset (w : ZMod D.length) : Finset (ZMod D.length) :=
    Finset.univ.filter fun q ↦ ¬ B.Adj (dv D hD w) (dv D hD q)
  let Zset (w : ZMod D.length) : Finset (ZMod D.length) :=
    (Finset.univ.filter fun i : Fin k ↦ r i ∈ Rout ∧ B.Adj (dv D hD w) (r i)).image idxA
  have hw_mem_Aset : ∀ w : ZMod D.length, w ∈ Aset w := fun w ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.loopless.irrefl _⟩
  have hAset_le_Zset : ∀ w ∈ Y, (Aset w).card ≤ (Zset w).card := by
    intro w hw
    have hwWD := hY_in_WD_notR w hw
    have hw_notU : dv D hD w ∉ U := fun h ↦
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwWD).1).2
        (Finset.mem_inter.mpr ⟨h, (hDset_mem _).mpr (dv_mem_support hD w)⟩)
    have hdeg_w : t ≤ B.degree (dv D hD w) := by
      by_contra hlt
      exact hw_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hZ_eq : (Zset w).card = (B.neighborFinset (dv D hD w) ∩ Rout).card := by
      rw [Finset.card_image_of_injective _ hidxA_inj]
      refine Finset.card_bij (fun i _ ↦ r i) ?_ (fun _ _ _ _ h ↦ hr_inj h) ?_
      · intro i hi
        obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr hiA, hiR⟩
      · intro y hy
        obtain ⟨hyN, hyR⟩ := Finset.mem_inter.mp hy
        have hyR' : y ∈ R := (Finset.mem_sdiff.mp hyR).1
        rw [hR_eq_img] at hyR'
        rcases Finset.mem_image.mp hyR' with ⟨i, _, rfl⟩
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hyR, (B.mem_neighborFinset _ _).mp hyN⟩, rfl⟩
    let NDw : Finset (ZMod D.length) := Finset.univ.filter fun q ↦ B.Adj (dv D hD w) (dv D hD q)
    have hND_eq : NDw.card = (B.neighborFinset (dv D hD w) ∩ Dset).card := by
      refine Finset.card_bij (fun q _ ↦ dv D hD q) ?_ (fun _ _ _ _ h ↦ dv_injective hD h) ?_
      · intro q hq
        exact Finset.mem_inter.mpr ⟨(B.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hq).2,
          (hDset_mem _).mpr (dv_mem_support hD q)⟩
      · intro y hy
        obtain ⟨hyN, hyD⟩ := Finset.mem_inter.mp hy
        obtain ⟨q, rfl⟩ := exists_dv_eq hD ((hDset_mem y).mp hyD)
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (B.mem_neighborFinset _ _).mp hyN⟩, rfl⟩
    have hA_eq_sdiff : Aset w = Finset.univ \ NDw := by
      ext q; simp [Aset, NDw]
    have hpart : (Aset w).card + NDw.card = D.length := by
      rw [hA_eq_sdiff]
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ NDw)
      simpa [ZMod.card] using h1
    have hsub : B.neighborFinset (dv D hD w) ⊆
        (B.neighborFinset (dv D hD w) ∩ Dset) ∪ (B.neighborFinset (dv D hD w) ∩ Rout) := by
      intro y hy
      rcases hWD_nbr_sub _ hwWD y ((B.mem_neighborFinset _ _).mp hy) with hyD | hyR
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, hyD⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, hyR⟩)
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at hcard_le
    omega
  have hZset_bridge : ∀ (w : ZMod D.length) (z : ZMod D.length), z ∈ Zset w →
      z ∈ M ∧ ∃ r0 : V, r0 ∉ D.support ∧ B.Adj (dv D hD w) r0 ∧ B.Adj r0 (dv D hD z) := by
    intro w z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    obtain ⟨hiR, hiA⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, rfl⟩⟩,
      r i, fun h ↦ hRout_not_D (r i) hiR ((hDset_mem _).mpr h), hiA, ?_⟩
    rw [hidxA_eq i]; exact (har_adj i hiR).symm
  -- Prove `Y ∩ Y⁺ = ∅`.
  have hY_no_adj : ∀ w ∈ Y, w + 1 ∉ Y := by
    intro w1 hw1 hw2
    have hle1 : (Aset w1).card + 1 ≤ (Aset (w1 + 1)).card := by
      have hsub : (Zset w1).image (· + 1) ⊆ (Aset (w1 + 1)).erase (w1 + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        obtain ⟨hzM, r0, hr0, hwr, hrz⟩ := hZset_bridge w1 z hz
        have hzw1 : z ≠ w1 := fun h ↦ (Finset.mem_sdiff.mp hw1).2 (h ▸ hzM)
        refine Finset.mem_erase.mpr ⟨fun h ↦ hzw1 (add_right_cancel h),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_adj_succ_of_external_two_path hD hDmax hr0 hwr hrz⟩⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h),
        Finset.card_erase_of_mem (hw_mem_Aset (w1 + 1))] at hcard
      have h1 := hAset_le_Zset w1 hw1
      have hpos : 1 ≤ (Aset (w1 + 1)).card := Finset.card_pos.mpr ⟨w1 + 1, hw_mem_Aset (w1 + 1)⟩
      omega
    have hle2 : (Aset (w1 + 1)).card + 1 ≤ (Aset w1).card := by
      have hsub : (Zset (w1 + 1)).image (· - 1) ⊆ (Aset w1).erase w1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        obtain ⟨hzM, r0, hr0, hwr, hrz⟩ := hZset_bridge (w1 + 1) z hz
        have hzw2 : z ≠ w1 + 1 := fun h ↦ (Finset.mem_sdiff.mp hw2).2 (h ▸ hzM)
        have hnot := not_adj_pred_of_external_two_path hD hDmax hr0 hwr hrz
        rw [add_sub_cancel_right] at hnot
        refine Finset.mem_erase.mpr ⟨fun h ↦ hzw2 (by rw [← h]; ring),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h),
        Finset.card_erase_of_mem (hw_mem_Aset w1)] at hcard
      have h1 := hAset_le_Zset (w1 + 1) hw2
      have hpos : 1 ≤ (Aset w1).card := Finset.card_pos.mpr ⟨w1, hw_mem_Aset w1⟩
      omega
    omega
  -- Prove `t + 1 ≤ 2 * M.card`.
  have hYM_sum : Y.card + M.card = t := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    simpa [Y, ZMod.card, t] using h1
  have hY_le_M : Y.card ≤ M.card := by
    have hsub : Y.image (· + 1) ⊆ M := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      by_contra hnotM
      exact hY_no_adj w hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩)
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h)] at hle
  have h2M_ge : t + 1 ≤ 2 * M.card := by
    by_contra hlt
    have hY_eq_M : Y.card = M.card := by omega
    have hYplus_eq_M : Y.image (· + 1) = M := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        by_contra hnotM
        exact hY_no_adj w hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩)
      · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_right_cancel h), hY_eq_M]
    have hM_pred_Y : ∀ z ∈ M, z - 1 ∈ Y := by
      intro z hz
      rw [← hYplus_eq_M] at hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      rwa [add_sub_cancel_right]
    let Pairs : Finset (ZMod D.length × ZMod D.length) :=
      (Y ×ˢ M).filter fun p ↦ p.2 ∈ Zset p.1
    have hlower : ∑ w ∈ Y, (Aset w).card ≤ Pairs.card := by
      have hcard_p : Pairs.card = ∑ w ∈ Y, (M.filter fun z ↦ z ∈ Zset w).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_p]
      refine Finset.sum_le_sum fun w hw ↦ (hAset_le_Zset w hw).trans (Finset.card_le_card ?_)
      intro z hz
      exact Finset.mem_filter.mpr ⟨(hZset_bridge w z hz).1, hz⟩
    have hupper : Pairs.card ≤ ∑ z ∈ M, ((Aset (z - 1)).card - 1) := by
      have hcard_p : Pairs.card = ∑ z ∈ M, (Y.filter fun w ↦ z ∈ Zset w).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.card_filter]
      rw [hcard_p]
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hsub : (Y.filter fun w ↦ z ∈ Zset w).image (· - 1) ⊆
          (Aset (z - 1)).erase (z - 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        obtain ⟨hwY, hzw⟩ := Finset.mem_filter.mp hw
        obtain ⟨hzM, r0, hr0, hwr, hrz⟩ := hZset_bridge w z hzw
        have hwz : w ≠ z := fun h ↦ (Finset.mem_sdiff.mp hwY).2 (h ▸ hzM)
        have hnot := not_adj_pred_of_external_two_path hD hDmax hr0 hwr hrz
        refine Finset.mem_erase.mpr ⟨fun h ↦ hwz (sub_left_inj.mp h),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hadj ↦ hnot hadj.symm⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h),
        Finset.card_erase_of_mem (hw_mem_Aset (z - 1))] at hle
      exact hle
    have hsum_eq : ∑ z ∈ M, ((Aset (z - 1)).card - 1) = ∑ u ∈ Y, ((Aset u).card - 1) := by
      refine Finset.sum_bij (fun z _ ↦ z - 1) (fun z hz ↦ hM_pred_Y z hz)
        (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_ (fun _ _ ↦ rfl)
      intro u hu
      refine ⟨u + 1, ?_, by ring⟩
      rw [← hYplus_eq_M]
      exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rw [hsum_eq] at hupper
    have hstrict : ∑ u ∈ Y, ((Aset u).card - 1) < ∑ u ∈ Y, (Aset u).card := by
      have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
      refine Finset.sum_lt_sum (fun u _ ↦ Nat.sub_le _ _) ?_
      rcases hYne with ⟨u0, hu0⟩
      have hpos : 1 ≤ (Aset u0).card := Finset.card_pos.mpr ⟨u0, hw_mem_Aset u0⟩
      exact ⟨u0, hu0, by omega⟩
    omega
  -- Order `M` along `D` in cyclic order and build `φ : Fin m ↪ V` + external legs.
  let Mfin : Finset (Fin D.length) := M.image fun p ↦ ⟨p.val, ZMod.val_lt p⟩
  have hMfin_card : Mfin.card = M.card :=
    Finset.card_image_of_injective M fun _ _ h ↦ ZMod.val_injective D.length (congrArg Fin.val h)
  let ms : List (Fin D.length) := Mfin.sort (· ≤ ·)
  have hms_len : ms.length = M.card := by rw [Finset.length_sort, hMfin_card]
  have hms_sorted : ms.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Mfin (· ≤ ·)).and (Finset.sort_nodup Mfin (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hms_mem : ∀ x : Fin D.length, x ∈ ms ↔ x ∈ Mfin := fun _ ↦ Finset.mem_sort _
  let m := ms.length
  have hm_eq : m = M.card := hms_len
  have hm_ge2 : 2 ≤ m := by omega
  have h2m_ge : D.length + 1 ≤ 2 * m := by omega
  let idxM : Fin m → ZMod D.length := fun i ↦ ((ms[i.val]).val : ZMod D.length)
  have hidxM_val : ∀ i : Fin m, (idxM i).val = (ms[i.val]).val := fun i ↦
    ZMod.val_natCast_of_lt (ms[i.val]).isLt
  have hidxM_mem : ∀ i : Fin m, idxM i ∈ M := fun i ↦ by
    have h1 : ms[i.val] ∈ Mfin := (hms_mem _).mp (List.getElem_mem i.isLt)
    rcases Finset.mem_image.mp h1 with ⟨p, hp, hpeq⟩
    have hp_eq : p = idxM i := ZMod.val_injective D.length
      (by rw [hidxM_val]; exact congrArg Fin.val hpeq)
    exact hp_eq ▸ hp
  have hidxM_inj : Function.Injective idxM := by
    intro i j hij
    have hval : (ms[i.val]).val = (ms[j.val]).val := by
      rw [← hidxM_val i, ← hidxM_val j, hij]
    have hnd : ms.Nodup := hms_sorted.imp fun h ↦ ne_of_lt h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (Fin.ext hval))
  have hex_ext : ∀ i : Fin m, ∃ (u : V) (Q : B.Walk (dv D hD (idxM i)) u),
      u ∈ U ∧ Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ Dset → z = dv D hD (idxM i)) ∧
      ((u = dv D hD (idxM i) ∧ Q.length = 0) ∨
        ∃ j : Fin k, idxA j = idxM i ∧ u = b j ∧ 1 ≤ Q.length ∧
          ∀ z ∈ Q.support, z ∈ (P j).support) := by
    intro i
    have hiM := hidxM_mem i
    rcases (Finset.mem_filter.mp hiM).2 with hUD | ⟨j, hj⟩
    · refine ⟨dv D hD (idxM i), .nil, (Finset.mem_inter.mp hUD).1, Walk.IsPath.nil,
        fun z hz _ ↦ by simpa using hz, Or.inl ⟨rfl, rfl⟩⟩
    · have ha_eq : a j = dv D hD (idxM i) := by rw [← hj, hidxA_eq j]
      let Q : B.Walk (dv D hD (idxM i)) (b j) := (P j).copy ha_eq rfl
      have hQ_pos : 1 ≤ Q.length := by
        by_contra h0
        have heq : dv D hD (idxM i) = b j := Walk.eq_of_length_eq_zero (p := Q) (by omega)
        exact (Finset.mem_sdiff.mp (hb_Uout j)).2
          (heq ▸ (hDset_mem _).mpr (dv_mem_support hD (idxM i)))
      refine ⟨b j, Q, (Finset.mem_sdiff.mp (hb_Uout j)).1, by simpa [Q] using hP_path j,
        fun z hz hzD ↦ ?_, Or.inr ⟨j, hj, rfl, hQ_pos, fun z hz ↦ by simpa [Q] using hz⟩⟩
      have hz' : z ∈ (P j).support := by simpa [Q] using hz
      exact (hP_meet_D j z hz' hzD).trans ha_eq
  let φfun : Fin m → V := fun i ↦ (hex_ext i).choose
  let Pext : ∀ i : Fin m, B.Walk (dv D hD (idxM i)) (φfun i) :=
    fun i ↦ (hex_ext i).choose_spec.choose
  have hPext_spec : ∀ i : Fin m,
      φfun i ∈ U ∧ (Pext i).IsPath ∧
      (∀ z ∈ (Pext i).support, z ∈ Dset → z = dv D hD (idxM i)) ∧
      ((φfun i = dv D hD (idxM i) ∧ (Pext i).length = 0) ∨
        ∃ j : Fin k, idxA j = idxM i ∧ φfun i = b j ∧ 1 ≤ (Pext i).length ∧
          ∀ z ∈ (Pext i).support, z ∈ (P j).support) :=
    fun i ↦ (hex_ext i).choose_spec.choose_spec
  have hlen0_supp : ∀ {s t : V} (w : B.Walk s t), w.length = 0 → ∀ z ∈ w.support, z = s := by
    rintro s t (_ | _) h z hz
    · simpa using hz
    · simp at h
  have hPext_disj : ∀ i j : Fin m, i ≠ j → (Pext i).support.Disjoint (Pext j).support := by
    intro i j hij
    rw [List.disjoint_left]
    intro z hzi hzj
    rcases (hPext_spec i).2.2.2 with ⟨_, hlen_i⟩ | ⟨ki, hki, _, _, hsub_i⟩
    · have hzeq : z = dv D hD (idxM i) := hlen0_supp (Pext i) hlen_i z hzi
      have hzeq2 := (hPext_spec j).2.2.1 z hzj (hzeq ▸ (hDset_mem _).mpr (dv_mem_support hD _))
      exact hij (hidxM_inj (dv_injective hD (hzeq.symm.trans hzeq2)))
    · rcases (hPext_spec j).2.2.2 with ⟨_, hlen_j⟩ | ⟨kj, hkj, _, _, hsub_j⟩
      · have hzeq : z = dv D hD (idxM j) := hlen0_supp (Pext j) hlen_j z hzj
        have hzeq2 := (hPext_spec i).2.2.1 z hzi (hzeq ▸ (hDset_mem _).mpr (dv_mem_support hD _))
        exact hij (hidxM_inj (dv_injective hD (hzeq2.symm.trans hzeq)))
      · have hkikj : ki ≠ kj := fun h ↦
          hij (hidxM_inj (hki.symm.trans ((congrArg idxA h).trans hkj)))
        exact List.disjoint_left.mp (hP_disj hkikj) (hsub_i z hzi) (hsub_j z hzj)
  have hφ_inj : Function.Injective φfun := fun i j hij ↦ by
    by_contra hne
    have hj_end : φfun i ∈ (Pext j).support := by
      have h : ∀ u : V, u = φfun j → u ∈ (Pext j).support := by
        rintro _ rfl; exact (Pext j).end_mem_support
      exact h (φfun i) hij
    exact List.disjoint_left.mp (hPext_disj i j hne) (Pext i).end_mem_support hj_end
  let φ : Fin m ↪ V := ⟨φfun, hφ_inj⟩
  -- Gluing helper `(Pext i).reverse + arc + Pext j` for any path `arc` on `D`.
  have hglue_arc : ∀ {i j : Fin m} (hij : i ≠ j)
      (arc : B.Walk (dv D hD (idxM i)) (dv D hD (idxM j))),
      arc.IsPath → (∀ z ∈ arc.support, z ∈ Dset) →
      ∃ Q : B.Walk (φ i) (φ j), Q.IsPath ∧
        (Pext i).length + arc.length + (Pext j).length ≤ Q.length := by
    intro i j hij arc harc_p harc_D
    let Q1 : B.Walk (φ i) (dv D hD (idxM j)) := (Pext i).reverse.append arc
    have hQ1_p : Q1.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨(hPext_spec i).2.1.reverse.support_nodup, harc_p.support_nodup.tail,
        fun z hzi w hwa hzw ↦ ?_⟩
      subst hzw
      rw [Walk.support_reverse, List.mem_reverse] at hzi
      have hzeq := (hPext_spec i).2.2.1 z hzi (harc_D z (List.mem_of_mem_tail hwa))
      have harc_eq : arc.support = dv D hD (idxM i) :: arc.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil arc)).symm
        rwa [Walk.head_support] at h
      have hnd := harc_p.support_nodup; rw [harc_eq, List.nodup_cons] at hnd
      exact hnd.1 (hzeq ▸ hwa)
    let Q : B.Walk (φ i) (φ j) := Q1.append (Pext j)
    have hQ_p : Q.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hQ1_p.support_nodup, (hPext_spec j).2.1.support_nodup.tail,
        fun z hz1 w hwj hzw ↦ ?_⟩
      subst hzw
      have hzj := List.mem_of_mem_tail hwj
      rw [Walk.support_append, List.mem_append] at hz1
      rcases hz1 with hzi | hza
      · rw [Walk.support_reverse, List.mem_reverse] at hzi
        exact List.disjoint_left.mp (hPext_disj i j hij) hzi hzj
      · have hzeq := (hPext_spec j).2.2.1 z hzj (harc_D z (List.mem_of_mem_tail hza))
        have hPj_eq : (Pext j).support = dv D hD (idxM j) :: (Pext j).support.tail := by
          have h := (List.cons_head_tail (Walk.support_ne_nil (Pext j))).symm
          rwa [Walk.head_support] at h
        have hnd := (hPext_spec j).2.1.support_nodup; rw [hPj_eq, List.nodup_cons] at hnd
        exact hnd.1 (hzeq ▸ hwj)
    refine ⟨Q, hQ_p, by simp [Q, Q1, Walk.length_append, Walk.length_reverse]⟩
  -- All-pairs path bound (`i ≠ j` ⇒ path of length ≥ `(t + 1) / 2`).
  have hall_path : ∀ i j : Fin m, i ≠ j →
      ∃ Q : B.Walk (φ i) (φ j), Q.IsPath ∧ (t + 1) / 2 ≤ Q.length := by
    intro i j hij
    have hne : idxM i ≠ idxM j := fun h ↦ hij (hidxM_inj h)
    set d1 := (idxM j - idxM i).val
    set d2 := (idxM i - idxM j).val
    have hd1_lt : d1 < D.length := ZMod.val_lt _
    have hd2_lt : d2 < D.length := ZMod.val_lt _
    have hsum : d1 + d2 = D.length := by
      have h0 : (idxM j - idxM i) + (idxM i - idxM j) = 0 := by ring
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_add, ZMod.val_zero] at hv
      have hd1_pos : 0 < d1 := by
        by_contra h0'
        have hzero : idxM j - idxM i = 0 :=
          ZMod.val_injective D.length (by rw [ZMod.val_zero]; omega)
        exact hne (sub_eq_zero.mp hzero).symm
      by_cases hlt : d1 + d2 < D.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have h' : d1 + d2 = (d1 + d2 - D.length) + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    by_cases hcmp : d1 ≤ d2
    · obtain ⟨arc, hp, hl, hs⟩ := dv_arc_path hD (idxM j) d2 hd2_lt
      have hend : idxM j + (d2 : ZMod D.length) = idxM i := by
        rw [ZMod.natCast_zmod_val]; ring
      let arc' : B.Walk (dv D hD (idxM i)) (dv D hD (idxM j)) :=
        (arc.copy rfl (by rw [hend])).reverse
      obtain ⟨Q, hQ, hQlen⟩ := hglue_arc hij arc' (by simpa [arc'] using hp.reverse)
        (fun z hz ↦ by
          have hz' : z ∈ arc.support := by simpa [arc', Walk.support_reverse] using hz
          obtain ⟨_, _, rfl⟩ := hs z hz'; exact (hDset_mem _).mpr (dv_mem_support hD _))
      have hal : arc'.length = d2 := by simpa [arc'] using hl
      exact ⟨Q, hQ, by omega⟩
    · obtain ⟨arc, hp, hl, hs⟩ := dv_arc_path hD (idxM i) d1 hd1_lt
      have hend : idxM i + (d1 : ZMod D.length) = idxM j := by
        rw [ZMod.natCast_zmod_val]; ring
      let arc' : B.Walk (dv D hD (idxM i)) (dv D hD (idxM j)) := arc.copy rfl (by rw [hend])
      obtain ⟨Q, hQ, hQlen⟩ := hglue_arc hij arc' (by simpa [arc'] using hp)
        (fun z hz ↦ by
          obtain ⟨_, _, rfl⟩ := hs z (by simpa [arc'] using hz)
          exact (hDset_mem _).mpr (dv_mem_support hD _))
      have hal : arc'.length = d1 := by simpa [arc'] using hl
      exact ⟨Q, hQ, by omega⟩
  -- Adjacent path bound (`i` to `i + 1 mod m` ⇒ path of length ≥ `t - 1`).
  have hadj_path : ∀ i : Fin m,
      ∃ Q : B.Walk (φ i) (φ ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩),
        Q.IsPath ∧ t - 1 ≤ Q.length := by
    intro i
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hij : i ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [j] at hval; have hi := i.isLt
      by_cases hlast : i.val + 1 = m
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    have hne : idxM i ≠ idxM j := fun h ↦ hij (hidxM_inj h)
    set d1 := (idxM j - idxM i).val
    have hd1_pos : 0 < d1 := by
      by_contra h0
      have hzero : idxM j - idxM i = 0 :=
        ZMod.val_injective D.length (by rw [ZMod.val_zero]; omega)
      exact hne (sub_eq_zero.mp hzero).symm
    have hd1_lt : d1 < D.length := ZMod.val_lt _
    have hbetween_Y : ∀ s : ℕ, 0 < s → s < d1 → idxM i + (s : ZMod D.length) ∈ Y := by
      intro s hs_pos hs_lt
      have hnotM := zmod_sorted_gap_not_mem M (by omega) i s hs_pos hs_lt
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotM⟩
    have hd1_le2 : d1 ≤ 2 := by
      by_contra hgt
      have h1Y : idxM i + 1 ∈ Y := by simpa using hbetween_Y 1 (by omega) (by omega)
      have h2Y : idxM i + 1 + 1 ∈ Y := by
        have : idxM i + 1 + 1 = idxM i + ((2 : ℕ) : ZMod D.length) := by push_cast; ring
        rw [this]; exact hbetween_Y 2 (by omega) (by omega)
      exact hY_no_adj (idxM i + 1) h1Y h2Y
    have hd2_eq : (idxM i - idxM j).val = D.length - d1 := by
      have h0 : (idxM j - idxM i) + (idxM i - idxM j) = 0 := by ring
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_add, ZMod.val_zero] at hv
      have hlt2 := ZMod.val_lt (idxM i - idxM j)
      by_cases hlt : d1 + (idxM i - idxM j).val < D.length
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have h' : d1 + (idxM i - idxM j).val =
            (d1 + (idxM i - idxM j).val - D.length) + D.length := by omega
        rw [h', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    by_cases hcase : d1 = 1 ∨ 1 ≤ (Pext i).length + (Pext j).length
    · obtain ⟨arc, hp, hl, hs⟩ := dv_arc_path hD (idxM j) (D.length - d1) (by omega)
      have hend : idxM j + ((D.length - d1 : ℕ) : ZMod D.length) = idxM i := by
        rw [← hd2_eq, ZMod.natCast_zmod_val]; ring
      let arc' : B.Walk (dv D hD (idxM i)) (dv D hD (idxM j)) :=
        (arc.copy rfl (by rw [hend])).reverse
      obtain ⟨Q, hQ, hQlen⟩ := hglue_arc hij arc' (by simpa [arc'] using hp.reverse)
        (fun z hz ↦ by
          have hz' : z ∈ arc.support := by simpa [arc', Walk.support_reverse] using hz
          obtain ⟨_, _, rfl⟩ := hs z hz'; exact (hDset_mem _).mpr (dv_mem_support hD _))
      have hal : arc'.length = D.length - d1 := by simpa [arc'] using hl
      exact ⟨Q, hQ, by rcases hcase with h1 | h2' <;> omega⟩
    · push Not at hcase
      have hd1_2 : d1 = 2 := by omega
      have hlen_i0 : (Pext i).length = 0 := by omega
      have hlen_j0 : (Pext j).length = 0 := by omega
      have hφi_eq : φ i = dv D hD (idxM i) := by
        rcases (hPext_spec i).2.2.2 with ⟨h1, _⟩ | ⟨_, _, _, hpos, _⟩
        · exact h1
        · omega
      have hφj_eq : φ j = dv D hD (idxM j) := by
        rcases (hPext_spec j).2.2.2 with ⟨h1, _⟩ | ⟨_, _, _, hpos, _⟩
        · exact h1
        · omega
      let w : ZMod D.length := idxM i + 1
      have hwY : w ∈ Y := by simpa [w] using hbetween_Y 1 (by omega) (by omega)
      have hwi_eq : w - 1 = idxM i := by dsimp [w]; ring
      have hwj_eq : w + 1 = idxM j := by
        have h1 : idxM i + (2 : ZMod D.length) = idxM j := by
          have : ((2 : ℕ) : ZMod D.length) = idxM j - idxM i := by
            rw [← hd1_2, ZMod.natCast_zmod_val]
          rw [Nat.cast_ofNat] at this; rw [this]; ring
        dsimp [w]; rw [← h1]; ring
      have hwWD := hY_in_WD_notR w hwY
      have hw_notU : dv D hD w ∉ U := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwWD).1).2
          (Finset.mem_inter.mpr ⟨h, (hDset_mem _).mpr (dv_mem_support hD w)⟩)
      have hdeg_w : D.length ≤ B.degree (dv D hD w) := by
        by_contra hlt; exact hw_notU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have hφi_UD : dv D hD (idxM i) ∈ UD := Finset.mem_inter.mpr
        ⟨hφi_eq ▸ (hPext_spec i).1, (hDset_mem _).mpr (dv_mem_support hD _)⟩
      have hφj_UD : dv D hD (idxM j) ∈ UD := Finset.mem_inter.mpr
        ⟨hφj_eq ▸ (hPext_spec j).1, (hDset_mem _).mpr (dv_mem_support hD _)⟩
      obtain ⟨P0, hP0, hP0len⟩ := exists_path_gap2_from_w_neighbors hD h4 w hdeg_w Rout
        (fun x hx hxD ↦ hRout_not_D x hx ((hDset_mem x).mpr hxD))
        (fun y hy ↦ (hWD_nbr_sub _ hwWD y hy).imp (hDset_mem y).mp id)
        r hr_inj
        (fun y hy ↦ by
          have hyR : y ∈ R := (Finset.mem_sdiff.mp hy).1
          rw [hR_eq_img] at hyR
          rcases Finset.mem_image.mp hyR with ⟨l, _, rfl⟩
          exact ⟨l, rfl⟩)
        idxA hidxA_inj
        (fun l _ ↦ ⟨fun h ↦ (Finset.mem_sdiff.mp hwY).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨l, h⟩⟩),
          fun h ↦ (Finset.mem_sdiff.mp (ha_WD l)).2
            (by rw [← hidxA_eq l, h, hwj_eq]; exact hφj_UD),
          fun h ↦ (Finset.mem_sdiff.mp (ha_WD l)).2
            (by rw [← hidxA_eq l, h, hwi_eq]; exact hφi_UD)⟩)
        (fun l hl ↦ by rw [hidxA_eq l]; exact har_adj l hl)
      let Q : B.Walk (φ i) (φ j) :=
        P0.reverse.copy (by rw [hφi_eq, hwi_eq]) (by rw [hφj_eq, hwj_eq])
      exact ⟨Q, by simpa [Q] using hP0.reverse, by simpa [Q, Walk.length_reverse] using hP0len⟩
  -- Assemble the matrix `p : Fin m → Fin m → ℕ`.
  let p : Fin m → Fin m → ℕ := fun i j ↦
    if j.val = (i.val + 1) % m then t - 1
    else if i = j then 0
    else (t + 1) / 2
  refine ⟨m, hm_ge2, h2m_ge, φ, p, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (Finset.mem_filter.mp (hPext_spec i).1).2
  · intro i
    dsimp [p, t]
    simp
  · intro i j hij
    dsimp [p]
    split_ifs <;> omega
  · intro i j
    dsimp [p]
    split_ifs with hstep heq
    · obtain ⟨Q, hQ, hQl⟩ := hadj_path i
      have hj_eq : j = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hstep
      exact ⟨Q.copy rfl (congrArg φ hj_eq.symm), by simpa using hQ, by simpa using hQl⟩
    · subst heq
      exact ⟨.nil, Walk.IsPath.nil, le_rfl⟩
    · exact hall_path i j heq

end PaperLib.SimpleGraph
