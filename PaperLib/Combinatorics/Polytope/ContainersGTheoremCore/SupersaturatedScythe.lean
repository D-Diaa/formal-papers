/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.WeightedHypergraph

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Supersaturated Weighted Scythe Algorithm and Hypergraph Containers

Extends the Balogh--Morris--Samotij weighted scythe algorithm and hypergraph container theorem
over `TauCeti.UniformHypergraph` from strongly independent sets to arbitrary vertex subsets
spanning few induced hyperedges, strictly under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.supersaturated_scythe_single_run`
- `TauCeti.UniformHypergraph.exists_supersaturated_weightedContainer`
- `TauCeti.UniformHypergraph.exists_supersaturated_uniformHypergraph_container`
-/

open Finset
open scoped BigOperators

namespace PaperLib.UniformHypergraph
open PaperLib TauCeti TauCeti.UniformHypergraph

/-! ### Supersaturated weighted scythe algorithm -/

section SupersaturatedScythe

private structure SCfg where (r : ℕ) (cap : ℕ → ℕ) (eT : ℕ) (aT : ℕ)

variable {V : Type*}

private lemma unif_of_le {r : ℕ} {w' w : Finset V → ℕ}
    (h : ∀ e, w' e ≤ w e) (hw : IsUniformWeight r w) : IsUniformWeight r w' :=
  isUniformWeight_iff.mpr fun e he ↦ hw.card_eq (lt_of_lt_of_le he (h e))

private lemma restrictWeight_le [DecidableEq V] (w : Finset V → ℕ) (U e : Finset V) :
    restrictWeight w U e ≤ w e := by rw [restrictWeight_apply]; split_ifs <;> omega

private lemma restrictWeight_mono [DecidableEq V] {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e, w₁ e ≤ w₂ e) (U e : Finset V) :
    restrictWeight w₁ U e ≤ restrictWeight w₂ U e := by
  rw [restrictWeight_apply, restrictWeight_apply]; split_ifs; exacts [hle e, le_rfl]

private lemma restrictWeight_mono_set [DecidableEq V] (w : Finset V → ℕ)
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) (e : Finset V) :
    restrictWeight w U₁ e ≤ restrictWeight w U₂ e := by
  rw [restrictWeight_apply, restrictWeight_apply]
  split_ifs with h1 h2; exacts [le_rfl, absurd (h1.trans hsub) h2, Nat.zero_le _, le_rfl]

private def zV [DecidableEq V] (v : V) (w : Finset V → ℕ) : Finset V → ℕ :=
  fun e ↦ if v ∈ e then 0 else w e

private lemma zV_le [DecidableEq V] (v : V) (w : Finset V → ℕ) (e : Finset V) :
    zV v w e ≤ w e := by dsimp only [zV]; split_ifs <;> omega

variable [Fintype V] [DecidableEq V]

private def mc (w : Finset V → ℕ) (ℓ : ℕ) : ℕ :=
  ((univ : Finset V).powersetCard ℓ).sup (weightCodegree w)

private lemma le_mc (w : Finset V → ℕ) {T : Finset V} {ℓ : ℕ} (h : #T = ℓ) :
    weightCodegree w T ≤ mc w ℓ :=
  le_sup (f := weightCodegree w) (mem_powersetCard.mpr ⟨subset_univ T, h⟩)

private noncomputable def maxV [Nonempty V] (w : Finset V → ℕ) : V :=
  (exists_mem_eq_sup univ univ_nonempty fun v ↦ weightCodegree w {v}).choose

private lemma mul_maxV_ge [Nonempty V] {r : ℕ} {w : Finset V → ℕ} (hw : IsUniformWeight r w) :
    r * totalWeight w ≤ Fintype.card V * weightCodegree w {maxV w} := by
  rw [← sum_weightCodegree_singleton hw]
  refine (sum_le_sum fun v _ ↦ ?_).trans_eq (by rw [sum_const, card_univ, smul_eq_mul])
  dsimp only [maxV]
  rw [← (exists_mem_eq_sup univ univ_nonempty fun u ↦ weightCodegree w {u}).choose_spec.2]
  exact le_sup (f := fun u ↦ weightCodegree w {u}) (mem_univ v)

private lemma maxV_pos [Nonempty V] {r : ℕ} {w : Finset V → ℕ}
    (hr : 1 ≤ r) (hw : IsUniformWeight r w) (h : 0 < totalWeight w) :
    0 < weightCodegree w {maxV w} := by
  have h1 := mul_maxV_ge hw; have h2 := Nat.mul_pos hr h
  by_contra h0; rw [show weightCodegree w {maxV w} = 0 by omega, mul_zero] at h1; omega

private lemma deg_zero_of {w : Finset V → ℕ} {v : V} (h : ∀ e, v ∈ e → w e = 0) :
    weightCodegree w {v} = 0 := by
  rw [weightCodegree_def]
  exact sum_eq_zero fun e he ↦ h e (singleton_subset_iff.mp (mem_filter.mp he).2)

private lemma posDeg_lt {w' w : Finset V → ℕ} {v : V}
    (hle : ∀ e, w' e ≤ w e) (hv0 : weightCodegree w' {v} = 0) (hv : 0 < weightCodegree w {v}) :
    #{u : V | 0 < weightCodegree w' {u}} < #{u : V | 0 < weightCodegree w {u}} :=
  card_lt_card ⟨fun u hu ↦ mem_filter.mpr ⟨mem_univ _,
      lt_of_lt_of_le (mem_filter.mp hu).2 (weightCodegree_le_of_le hle {u})⟩,
    fun h ↦ by have := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _, hv⟩))).2; omega⟩

private lemma sum_le_codeg {A B : Finset (Finset V)} {g : Finset V → Finset V}
    {w w₀ : Finset V → ℕ}
    (h : ∀ e ∈ A, 0 < w e → w e ≤ w₀ e ∧ ∃ T ∈ B, g T ⊆ e) :
    ∑ e ∈ A, w e ≤ ∑ T ∈ B, weightCodegree w₀ (g T) := by
  calc ∑ e ∈ A, w e ≤ ∑ e ∈ A, ∑ T ∈ B, if g T ⊆ e then w₀ e else 0 :=
        sum_le_sum fun e he ↦ by
          by_cases hw : 0 < w e
          · obtain ⟨hle, T, hTB, hTe⟩ := h e he hw
            exact hle.trans <| by
              simpa [hTe] using single_le_sum
                (f := fun T' ↦ if g T' ⊆ e then w₀ e else 0) (fun _ _ ↦ Nat.zero_le _) hTB
          · simp [show w e = 0 by omega]
    _ ≤ _ := by
        rw [sum_comm]; refine sum_le_sum fun T _ ↦ ?_
        conv_rhs => rw [weightCodegree_def, sum_filter]
        exact sum_le_sum_of_subset (subset_univ _)

private def remE (W : Finset V) : Finset (Finset V) :=
  (univ : Finset (Finset V)).filter fun e ↦ e ⊆ univ \ W

private lemma zV_deg0 (v : V) (w : Finset V → ℕ) : weightCodegree (zV v w) {v} = 0 :=
  deg_zero_of fun _ h ↦ by simp [zV, h]

section WithSCfg

variable (c : SCfg)

private def isSat (a : Finset V → ℕ) (T : Finset V) : Prop :=
  1 ≤ #T ∧ #T ≤ c.r - 1 ∧ c.cap #T ≤ weightCodegree a T

private instance instDecIsSat (a : Finset V → ℕ) : DecidablePred (isSat c a) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private lemma isSat_mono {a₁ a₂ : Finset V → ℕ} (h : ∀ g, a₁ g ≤ a₂ g)
    {T : Finset V} (hs : isSat c a₁ T) : isSat c a₂ T :=
  ⟨hs.1, hs.2.1, hs.2.2.trans (weightCodegree_le_of_le h T)⟩

private def newSat (a₁ a₂ : Finset V → ℕ) : Finset (Finset V) :=
  (univ : Finset (Finset V)).filter fun T ↦ ¬ isSat c a₁ T ∧ isSat c a₂ T

private def room (a : Finset V → ℕ) (f : Finset V) : ℕ :=
  let s := f.powerset.filter fun T ↦ 1 ≤ #T
  if h : s.Nonempty then s.inf' h fun T ↦ c.cap #T - weightCodegree a T else 0

private def delta (v : V) (w a : Finset V → ℕ) (e : Finset V) : ℕ :=
  if v ∈ e then min (w e) (room c a (e.erase v)) else 0

private def step (v : V) (w a : Finset V → ℕ) (e : Finset V) : Finset V → ℕ :=
  fun g ↦ a g + if g = e.erase v then delta c v w a e else 0

private lemma step_codeg (v : V) (w a : Finset V → ℕ) (e T : Finset V) :
    weightCodegree (step c v w a e) T =
      weightCodegree a T + if T ⊆ e.erase v then delta c v w a e else 0 := by
  rw [weightCodegree_def, weightCodegree_def]; dsimp only [step]
  rw [sum_add_distrib]; simp only [sum_ite_eq', mem_filter, mem_univ, true_and]

private lemma step_tw (v : V) (w a : Finset V → ℕ) (e : Finset V) :
    totalWeight (step c v w a e) = totalWeight a + delta c v w a e := by
  rw [totalWeight_def, totalWeight_def]; dsimp only [step]; rw [sum_add_distrib]; simp

private lemma step_tw_restrict (v : V) (w a : Finset V → ℕ) (e I : Finset V) (hvI : v ∈ I) :
    totalWeight (restrictWeight (step c v w a e) I) ≤
      totalWeight (restrictWeight a I) + if v ∈ e then restrictWeight w I e else 0 := by
  rw [totalWeight_def, totalWeight_def]
  have hsum : ∑ g : Finset V, restrictWeight (step c v w a e) I g =
      ∑ g : Finset V, restrictWeight a I g + if e.erase v ⊆ I then delta c v w a e else 0 := by
    have h1 : (if e.erase v ⊆ I then delta c v w a e else 0) = ∑ g : Finset V,
        if g = e.erase v then (if g ⊆ I then delta c v w a e else 0) else 0 := by
      simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    rw [h1, ← sum_add_distrib]; refine sum_congr rfl fun g _ ↦ ?_
    rw [restrictWeight_apply, restrictWeight_apply]; dsimp only [step]; split_ifs <;> omega
  rw [hsum]; refine Nat.add_le_add_left ?_ _; dsimp only [delta]
  by_cases hve : v ∈ e
  · by_cases hsub : e.erase v ⊆ I
    · have heI : e ⊆ I := by rw [← insert_erase hve]; exact insert_subset hvI hsub
      simp only [hve, hsub, ↓reduceIte, restrictWeight_apply, heI]; exact min_le_left _ _
    · simp [hve, hsub]
  · simp [hve]

private def addL (v : V) (w : Finset V → ℕ)
    (es : List (Finset V)) (a : Finset V → ℕ) : Finset V → ℕ :=
  es.foldl (step c v w) a

private lemma addL_spec (hr : 2 ≤ c.r) (v : V) {w : Finset V → ℕ}
    (hw : IsUniformWeight c.r w) {I : Finset V} (hvI : v ∈ I) :
    ∀ (es : List (Finset V)) (a : Finset V → ℕ),
      IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) → es.Nodup →
      let a' := addL c v w es a
      (∀ g, a g ≤ a' g) ∧ IsUniformWeight (c.r - 1) a' ∧
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a' T ≤ c.cap #T) ∧
      totalWeight (restrictWeight a' I) ≤ totalWeight (restrictWeight a I) +
          (es.map fun e ↦ if v ∈ e then restrictWeight w I e else 0).sum ∧
      totalWeight a' ≤ totalWeight a + (es.map fun e ↦ if v ∈ e then w e else 0).sum ∧
      (es.map fun e ↦ if v ∈ e then w e else 0).sum ≤ (totalWeight a' - totalWeight a) +
          ∑ e ∈ es.toFinset.filter (fun e ↦ v ∈ e ∧ ∃ T ⊆ e.erase v, isSat c a' T), w e
  | [], _, haU, haC, _ => ⟨fun _ ↦ le_rfl, haU, haC, by simp [addL], by simp [addL], by simp⟩
  | e :: es, a, haU, haC, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    set a1 := step c v w a e; set aE := addL c v w es a1
    have hpos : ∀ {g}, 0 < a1 g → 0 < a g ∨ g = e.erase v ∧ v ∈ e ∧ 0 < w e := fun hg ↦ by
      dsimp only [a1, step, delta] at hg; split_ifs at hg with h1 h2
      · by_cases hwe : 0 < w e
        · exact Or.inr ⟨h1, h2, hwe⟩
        · rw [show w e = 0 by omega, Nat.zero_min, add_zero] at hg; exact Or.inl hg
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have ha1U : IsUniformWeight (c.r - 1) a1 := isUniformWeight_iff.mpr fun _ hg ↦
      (hpos hg).elim haU.card_eq fun ⟨h1, h2, h3⟩ ↦ by rw [h1, card_erase_of_mem h2, hw.card_eq h3]
    have ha1C : ∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a1 T ≤ c.cap #T := fun T h1 h2 ↦ by
      rw [step_codeg]; split_ifs with hTf
      · have hm : T ∈ (e.erase v).powerset.filter (1 ≤ #·) :=
          mem_filter.mpr ⟨mem_powerset.mpr hTf, h1⟩
        have hne : ((e.erase v).powerset.filter (1 ≤ #·)).Nonempty := ⟨T, hm⟩
        have hrm : room c a (e.erase v) ≤ c.cap #T - weightCodegree a T := by
          dsimp only [room]; simp only [hne, ↓reduceDIte]; exact inf'_le _ hm
        have hdl : delta c v w a e ≤ room c a (e.erase v) := by
          dsimp only [delta]; split_ifs; exacts [min_le_right _ _, Nat.zero_le _]
        have := haC T h1 h2; omega
      · rw [add_zero]; exact haC T h1 h2
    obtain ⟨hge, hU, hC, hres, htw, hacc⟩ := addL_spec hr v hw hvI es a1 ha1U ha1C hnd'
    have htw1 : totalWeight a1 = totalWeight a + delta c v w a e := step_tw c v w a e
    have hres1 : totalWeight (restrictWeight a1 I) ≤
        totalWeight (restrictWeight a I) + if v ∈ e then restrictWeight w I e else 0 :=
      step_tw_restrict c v w a e I hvI
    have hdl : delta c v w a e ≤ if v ∈ e then w e else 0 := by
      dsimp only [delta]; split_ifs; exacts [min_le_left _ _, le_rfl]
    let P (x : Finset V) := v ∈ x ∧ ∃ T ⊆ x.erase v, isSat c aE T
    change totalWeight (restrictWeight aE I) ≤ _ at hres; change totalWeight aE ≤ _ at htw
    change _ ≤ (totalWeight aE - totalWeight a1) + ∑ x ∈ es.toFinset.filter P, w x at hacc
    have hsub : es.toFinset.filter P ⊆ (e :: es).toFinset.filter P := fun x hx ↦
      mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem e
        (List.mem_toFinset.mp (mem_filter.mp hx).1)), (mem_filter.mp hx).2⟩
    have htw_a_a1 : totalWeight a ≤ totalWeight a1 :=
      totalWeight_le_of_le (w₁ := a) (w₂ := a1) fun _ ↦ Nat.le_add_right _ _
    have htw_a1_aE : totalWeight a1 ≤ totalWeight aE := totalWeight_le_of_le hge
    have hsum_sub := sum_le_sum_of_subset (f := w) hsub
    refine ⟨fun g ↦ (Nat.le_add_right _ _).trans (hge g), hU, hC, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons]; change totalWeight (restrictWeight aE I) ≤ _; omega
    · rw [List.map_cons, List.sum_cons]; change totalWeight aE ≤ _; omega
    · rw [List.map_cons, List.sum_cons]
      change _ ≤ (totalWeight aE - totalWeight a) + ∑ x ∈ (e :: es).toFinset.filter P, w x
      by_cases hve : v ∈ e
      · simp only [hve, ↓reduceIte]
        by_cases hfull : w e ≤ room c a (e.erase v)
        · have : delta c v w a e = w e := by simp [delta, hve, min_eq_left hfull]
          omega
        · have hwe : 0 < w e := by omega
          have hne : ((e.erase v).powerset.filter (1 ≤ #·)).Nonempty :=
            ⟨e.erase v, mem_filter.mpr ⟨mem_powerset_self _, by
              rw [card_erase_of_mem hve, hw.card_eq hwe]; omega⟩⟩
          obtain ⟨T, hTm, hTeq⟩ := exists_mem_eq_inf' hne fun S ↦ c.cap #S - weightCodegree a S
          obtain ⟨hTp, hT1⟩ := mem_filter.mp hTm; have hTf : T ⊆ e.erase v := mem_powerset.mp hTp
          have hTr : #T ≤ c.r - 1 :=
            (card_le_card hTf).trans_eq (by rw [card_erase_of_mem hve, hw.card_eq hwe])
          have hTs : isSat c a1 T := ⟨hT1, hTr, by
            have hde : delta c v w a e = min (w e) (room c a (e.erase v)) := by simp [delta, hve]
            have hrm : room c a (e.erase v) = c.cap #T - weightCodegree a T := by
              dsimp only [room]; simp only [hne, ↓reduceDIte, hTeq]
            rw [step_codeg]; simp only [hTf, ↓reduceIte, hde, hrm]; have := haC T hT1 hTr; omega⟩
          have := (sum_insert (f := w) (a := e) fun h ↦
            hnot (List.mem_toFinset.mp (mem_filter.mp h).1)).symm.trans_le
            (sum_le_sum_of_subset (insert_subset (mem_filter.mpr
              ⟨List.mem_toFinset.mpr List.mem_cons_self, hve, T, hTf, isSat_mono c hge hTs⟩) hsub))
          omega
      · simp only [hve, ↓reduceIte, zero_add]; omega

private def zVS (v : V) (a w : Finset V → ℕ) : Finset V → ℕ :=
  fun e ↦ if v ∈ e ∨ ∃ T ∈ e.powerset, isSat c a T then 0 else w e

private lemma zVS_le (v : V) (a w : Finset V → ℕ) (e : Finset V) :
    zVS c v a w e ≤ w e := by dsimp only [zVS]; split_ifs <;> omega

private lemma zVS_deg0 (v : V) (a w : Finset V → ℕ) :
    weightCodegree (zVS c v a w) {v} = 0 := deg_zero_of fun _ h ↦ by simp [zVS, h]

private noncomputable def run [Nonempty V] (S : Finset V) :
    ℕ → (Finset V → ℕ) → (Finset V → ℕ) → Finset V →
      (Finset V → ℕ) × (Finset V → ℕ) × Finset V × Finset V
  | 0, w, a, W => (w, a, W, ∅)
  | fuel + 1, w, a, W =>
    if totalWeight w ≤ c.eT ∨ c.aT ≤ totalWeight a then (w, a, W, ∅)
    else
      let v := maxV w
      if v ∈ S then
        let a' := addL c v w (univ : Finset (Finset V)).toList a
        let res := run S fuel (zVS c v a' w) a' W
        (res.1, res.2.1, res.2.2.1, insert v res.2.2.2)
      else run S fuel (zV v w) a (insert v W)

private lemma run_props [Nonempty V] (hr : 1 ≤ c.r) :
    ∀ (fuel : ℕ) (w a : Finset V → ℕ) (W : Finset V), IsUniformWeight c.r w →
      (∀ S u, weightCodegree w {u} = 0 → u ∉ (run c S fuel w a W).2.2.2) ∧
      (∀ S₁ S₂, (∀ u, 0 < weightCodegree w {u} → (u ∈ S₁ ↔ u ∈ S₂)) →
        run c S₁ fuel w a W = run c S₂ fuel w a W) ∧
      (∀ S, run c (run c S fuel w a W).2.2.2 fuel w a W = run c S fuel w a W) ∧
      (∀ S, #{v : V | 0 < weightCodegree w {v}} ≤ fuel →
        totalWeight (run c S fuel w a W).1 ≤ c.eT ∨ c.aT ≤ totalWeight (run c S fuel w a W).2.1)
  | 0, w, _, _, hw =>
      ⟨fun _ _ _ ↦ by simp [run], fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ hc ↦ by
      left
      have h0 : ∀ v : V, weightCodegree w {v} = 0 := fun v ↦ by
        by_contra h
        have : 0 < #{u : V | 0 < weightCodegree w {u}} :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, Nat.pos_of_ne_zero h⟩⟩
        omega
      have hsum := sum_weightCodegree_singleton hw; simp only [h0, sum_const_zero] at hsum
      rcases mul_eq_zero.mp hsum.symm with h | h <;> simp [run] <;> omega⟩
  | fuel + 1, w, a, W, hw => by
    by_cases hstop : totalWeight w ≤ c.eT ∨ c.aT ≤ totalWeight a
    · exact ⟨fun _ _ _ ↦ by simp [run, hstop], fun _ _ _ ↦ by simp [run, hstop],
        fun _ ↦ by simp [run, hstop], fun _ _ ↦ by simp [run, hstop]⟩
    · have hvpos := maxV_pos hr hw (by omega)
      set a' := addL c (maxV w) w (univ : Finset (Finset V)).toList a
      have hle1 := zVS_le c (maxV w) a' w; have hle2 := zV_le (maxV w) w
      have hv01 := zVS_deg0 c (maxV w) a' w; have hv02 := zV_deg0 (maxV w) w
      obtain ⟨h1n, h1a, h1r, h1t⟩ := run_props hr fuel _ a' W (unif_of_le hle1 hw)
      obtain ⟨h2n, h2a, h2r, h2t⟩ := run_props hr fuel _ a (insert (maxV w) W) (unif_of_le hle2 hw)
      refine ⟨fun S u hu ↦ ?_, fun S₁ S₂ hS ↦ ?_, fun S ↦ ?_, fun S hc ↦ ?_⟩
      · simp only [run, hstop, ↓reduceIte]; split_ifs
        · intro hm; rcases mem_insert.mp hm with rfl | ht
          · omega
          · exact h1n S u (Nat.le_zero.mp ((weightCodegree_le_of_le hle1 {u}).trans_eq hu)) ht
        · exact h2n S u (Nat.le_zero.mp ((weightCodegree_le_of_le hle2 {u}).trans_eq hu))
      · simp only [run, hstop, ↓reduceIte]
        by_cases hv : maxV w ∈ S₁
        · simp only [hv, (hS _ hvpos).mp hv, ↓reduceIte]
          rw [h1a S₁ S₂ fun u hu ↦ hS u (lt_of_lt_of_le hu (weightCodegree_le_of_le hle1 {u}))]
        · simp only [hv, mt (hS _ hvpos).mpr hv, ↓reduceIte]
          exact h2a S₁ S₂ fun u hu ↦ hS u (lt_of_lt_of_le hu (weightCodegree_le_of_le hle2 {u}))
      · simp only [run, hstop, ↓reduceIte]
        by_cases hv : maxV w ∈ S
        · simp only [hv, ↓reduceIte, mem_insert_self]
          rw [h1a _ (run c S fuel (zVS c (maxV w) a' w) a' W).2.2.2 fun u hu ↦ by
            simp [a', show u ≠ maxV w from fun h ↦ by rw [h, hv01] at hu; omega], h1r S]
        · simp only [hv, ↓reduceIte, h2n S (maxV w) hv02]; exact h2r S
      · simp only [run, hstop, ↓reduceIte]; split_ifs
        · exact h1t S (by have := posDeg_lt hle1 hv01 hvpos; omega)
        · exact h2t S (by have := posDeg_lt hle2 hv02 hvpos; omega)

private def Inv (w₀ : Finset V → ℕ) (I : Finset V) (w a : Finset V → ℕ) (W : Finset V)
    (res : (Finset V → ℕ) × (Finset V → ℕ) × Finset V × Finset V) : Prop :=
  (∀ e, res.1 e ≤ w e) ∧ (∀ g, a g ≤ res.2.1 g) ∧ W ⊆ res.2.2.1 ∧
  IsUniformWeight (c.r - 1) res.2.1 ∧
  (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree res.2.1 T ≤ c.cap #T) ∧
  totalWeight (restrictWeight res.2.1 I) ≤ totalWeight (restrictWeight a I) +
      ∑ v ∈ res.2.2.2, weightCodegree (restrictWeight w₀ I) {v} ∧
  Disjoint res.2.2.1 I ∧ res.2.2.2 ⊆ I ∧
  (totalWeight a < c.aT → totalWeight res.2.1 ≤ c.aT + mc w₀ 1) ∧
  #res.2.2.2 * (c.r * (c.eT + 1)) ≤ Fintype.card V *
    ((totalWeight res.2.1 - totalWeight a) + ∑ T ∈ newSat c a res.2.1, mc w₀ (#T + 1)) ∧
  ∑ e ∈ remE res.2.2.1, (w e - res.1 e) ≤ (totalWeight res.2.1 - totalWeight a) +
    ∑ T ∈ newSat c a res.2.1, (mc w₀ (#T + 1) + mc w₀ #T)

private lemma run_inv [Nonempty V] (hr : 2 ≤ c.r)
    {w₀ : Finset V → ℕ} (hw₀U : IsUniformWeight c.r w₀) (I : Finset V) :
    ∀ (fuel : ℕ) (w a : Finset V → ℕ) (W : Finset V),
      (∀ e, w e ≤ w₀ e) → IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) →
      (∀ e, 0 < w e → ∀ T ⊆ e, ¬ isSat c a T) → Disjoint W I →
      Inv c w₀ I w a W (run c I fuel w a W) := by
  have hbase : ∀ w a W, IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) →
      Disjoint W I → Inv c w₀ I w a W (w, a, W, ∅) := fun w a W haU haC hWI ↦ by
    simp only [Inv, newSat, card_empty, zero_mul, Nat.sub_self, sum_const_zero,
      not_and_self, filter_false, sum_empty, add_zero, mul_zero]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, Subset.rfl, haU, haC, le_rfl, hWI, empty_subset I,
      fun h ↦ by omega, le_rfl, le_rfl⟩
  intro fuel; induction fuel with
  | zero => intro w a W _ haU haC _ hWI; exact hbase w a W haU haC hWI
  | succ fuel ih =>
    intro w a W hwle haU haC hnosat hWI
    have hwU := unif_of_le hwle hw₀U
    simp only [run]; split_ifs with hstop hvI
    · exact hbase w a W haU haC hWI
    · push Not at hstop; rcases hstop with ⟨hwgt, halt⟩
      set v := maxV w; set es := (univ : Finset (Finset V)).toList
      set a' := addL c v w es a; set w' := zVS c v a' w
      have hw'_w : ∀ e, w' e ≤ w e := zVS_le c v a' w
      obtain ⟨ha_a', ha'U, ha'C, hres', hle, hacc⟩ :=
        addL_spec c hr v hwU hvI es a haU haC (nodup_toList _)
      have hnosat' : ∀ e, 0 < w' e → ∀ T ⊆ e, ¬ isSat c a' T := fun e he T hTe hs ↦ by
        simp only [w', zVS, show v ∈ e ∨ ∃ S ∈ e.powerset, isSat c a' S from
          Or.inr ⟨T, mem_powerset.mpr hTe, hs⟩, ↓reduceIte] at he; omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        ih w' a' W (fun e ↦ (hw'_w e).trans (hwle e)) ha'U ha'C hnosat' hWI
      set res := run c I fuel w' a' W
      have hv_not : v ∉ res.2.2.2 :=
        (run_props c (by omega) fuel w' a' W (unif_of_le hw'_w hwU)).1 I v (zVS_deg0 c v a' w)
      have hS_disj : Disjoint (newSat c a a') (newSat c a' res.2.1) :=
        disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.2
      have hS_union : newSat c a a' ∪ newSat c a' res.2.1 = newSat c a res.2.1 := by
        ext T; simp only [newSat, mem_union, mem_filter, mem_univ, true_and]
        have := isSat_mono c ha_a' (T := T); have := isSat_mono c h2 (T := T); tauto
      have hsum_v : ∀ f : Finset V → ℕ,
          (es.map fun e ↦ if v ∈ e then f e else 0).sum = weightCodegree f {v} := fun f ↦
        (List.sum_toFinset (fun e ↦ if v ∈ e then f e else 0) (nodup_toList univ)).symm.trans <| by
          rw [weightCodegree_def, sum_filter,
            show (univ : Finset (Finset V)).toList.toFinset = univ by ext; simp]
          exact sum_congr rfl fun _ _ ↦ by simp only [singleton_subset_iff]
      have hdeg : weightCodegree w {v} ≤
          (totalWeight a' - totalWeight a) + ∑ T ∈ newSat c a a', mc w₀ (#T + 1) := by
        rw [← hsum_v w]
        refine hacc.trans (Nat.add_le_add_left ((sum_le_codeg
          (B := (newSat c a a').filter (v ∉ ·)) (g := insert v) (w₀ := w₀)
          fun e he hwe ↦ ?_).trans ?_) _)
        · rcases (mem_filter.mp he).2 with ⟨hve, T, hTe, hTs⟩
          exact ⟨hwle e, T, mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_univ _, hnosat e hwe T (hTe.trans (erase_subset v e)), hTs⟩,
            fun h ↦ (mem_erase.mp (hTe h)).1 rfl⟩,
            insert_subset hve (hTe.trans (erase_subset v e))⟩
        · exact (sum_le_sum fun T hT ↦
            le_mc w₀ (card_insert_of_notMem (mem_filter.mp hT).2)).trans
            (sum_le_sum_of_subset (filter_subset _ _))
      have htw_a_a' : totalWeight a ≤ totalWeight a' := totalWeight_le_of_le ha_a'
      have htw_a'_res : totalWeight a' ≤ totalWeight res.2.1 := totalWeight_le_of_le h2
      refine ⟨fun e ↦ (h1 e).trans (hw'_w e), fun g ↦ (ha_a' g).trans (h2 g),
        h3, h4, h5, ?_, h7, insert_subset hvI h8, ?_, ?_, ?_⟩
      · refine h6.trans ?_
        change totalWeight (restrictWeight a' I) +
            ∑ u ∈ res.2.2.2, weightCodegree (restrictWeight w₀ I) {u} ≤
          totalWeight (restrictWeight a I) +
            ∑ u ∈ insert v res.2.2.2, weightCodegree (restrictWeight w₀ I) {u}
        rw [sum_insert hv_not]
        have hcdI := weightCodegree_le_of_le (restrictWeight_mono hwle I) {v}
        change totalWeight (restrictWeight a' I) ≤ _ at hres'
        rw [hsum_v (restrictWeight w I)] at hres'; omega
      · intro _
        by_cases ha'lt : totalWeight a' < c.aT
        · exact h9 ha'lt
        · have heq : res.2.1 = a' := by
            cases fuel with | zero => rfl | succ _ => simp [res, run, not_lt.mp ha'lt]
          have : totalWeight a' ≤ totalWeight a + weightCodegree w {v} := by
            simpa only [hsum_v w] using hle
          have := (weightCodegree_le_of_le hwle {v}).trans (le_mc w₀ (card_singleton v))
          rw [heq]; omega
      · have hstep := ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hwgt)).trans
          (mul_maxV_ge hwU)).trans (Nat.mul_le_mul_left _ hdeg)
        dsimp only; rw [card_insert_of_notMem hv_not, add_mul, one_mul,
          ← hS_union, sum_union hS_disj]
        nlinarith [show (totalWeight a' - totalWeight a) + (totalWeight res.2.1 - totalWeight a') =
          totalWeight res.2.1 - totalWeight a by omega]
      · have hloss : ∑ e ∈ remE res.2.2.1, (w e - w' e) ≤
            weightCodegree w {v} + ∑ T ∈ newSat c a a', mc w₀ #T := by
          rw [← sum_filter_add_sum_filter_not (remE res.2.2.1) (v ∈ ·)]
          refine Nat.add_le_add ?_ ((sum_le_codeg (g := id) fun e he hp ↦ ?_).trans
            (sum_le_sum fun _ _ ↦ le_mc w₀ rfl))
          · rw [weightCodegree_def]
            exact (sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans
              (sum_le_sum_of_subset fun e he ↦ mem_filter.mpr
                ⟨mem_univ _, singleton_subset_iff.mpr (mem_filter.mp he).2⟩)
          · have hve := (mem_filter.mp he).2
            have hs : ∃ T ∈ e.powerset, isSat c a' T := by
              by_contra hs; simp only [w', zVS, hve, hs, or_self, ↓reduceIte, Nat.sub_self,
                lt_self_iff_false] at hp
            obtain ⟨T, hTp, hTs⟩ := hs
            exact ⟨(Nat.sub_le _ _).trans (hwle e), T,
              mem_filter.mpr ⟨mem_univ _, hnosat e (by omega) T (mem_powerset.mp hTp), hTs⟩,
              mem_powerset.mp hTp⟩
        have hsp : ∑ e ∈ remE res.2.2.1, (w e - res.1 e) =
            ∑ e ∈ remE res.2.2.1, (w e - w' e) + ∑ e ∈ remE res.2.2.1, (w' e - res.1 e) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun e _ ↦ by have := h1 e; have := hw'_w e; omega
        dsimp only; rw [hsp, ← hS_union, sum_union hS_disj, sum_add_distrib]; omega
    · set v := maxV w; set w' := zV v w; have hw'_w := zV_le v w
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        ih w' a (insert v W) (fun e ↦ (hw'_w e).trans (hwle e)) haU haC
          (fun e he T hTe ↦ hnosat e (lt_of_lt_of_le he (hw'_w e)) T hTe)
          (disjoint_insert_left.mpr ⟨hvI, hWI⟩)
      exact ⟨fun e ↦ (h1 e).trans (hw'_w e), h2, (subset_insert v W).trans h3, h4, h5, h6, h7,
        h8, h9, h10, (sum_congr rfl fun e he ↦ by
          have hve : v ∉ e := fun h ↦
            (mem_sdiff.mp ((mem_filter.mp he).2 h)).2 (h3 (mem_insert_self v W))
          simp [w', zV, hve]).trans_le h11⟩

end WithSCfg

public section

/-- **Supersaturated single-run weighted scythe dichotomy (`2 ≤ r`)**: for any `(K, τ)`-weight
bounded `r`-uniform weight function `w₀` with small `τ`, every vertex subset `I` (without
assuming `IsWeightIndep w₀ I`) produces a small fingerprint `S_map I ⊆ I`, a disjoint deleted set
`W_map (S_map I)`, and a lower-uniformity auxiliary weight `a_map (S_map I)` whose restriction to
`I` has total weight at most `r * totalWeight (restrictWeight w₀ I)`. -/
theorem supersaturated_scythe_single_run {r : ℕ} (hr : 2 ≤ r) {w₀ : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw₀ : 0 < totalWeight w₀) (hbdd : IsWeightBounded r w₀ K τ)
    (hτsmall : τ < 1 / (16 * (1 + 2 * K * max 1 K))) :
    let B₀ : ℝ := 1 + 2 * K * max 1 K
    let M₀ : ℝ := 16 * (2 : ℝ) ^ r * K * B₀
    ∃ (S_map : Finset V → Finset V) (a_map : Finset V → (Finset V → ℕ))
      (W_map : Finset V → Finset V),
      ∀ I : Finset V,
        S_map I ⊆ I ∧
        (#(S_map I) : ℝ) ≤ (4 * B₀ / (r : ℝ)) * τ * (Fintype.card V : ℝ) ∧
        Disjoint (W_map (S_map I)) I ∧
        totalWeight (restrictWeight (a_map (S_map I)) I) ≤
          r * totalWeight (restrictWeight w₀ I) ∧
        ((#(univ \ W_map (S_map I)) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) ∨
          (τ * (totalWeight w₀ : ℝ) ≤ (totalWeight (a_map (S_map I)) : ℝ) ∧
            IsWeightBounded (r - 1) (a_map (S_map I)) M₀ τ)) := by
  intro B₀ M₀
  have hN := card_pos_of_totalWeight_pos (by omega) hbdd.isUniformWeight hw₀
  have hNE : Nonempty V := Fintype.card_pos_iff.mp hN
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN
  have hEpos : (0 : ℝ) < totalWeight w₀ := Nat.cast_pos.mpr hw₀
  have hB₀1 : (1 : ℝ) ≤ B₀ := by dsimp only [B₀]; linarith [show 0 ≤ 2 * K * max 1 K by positivity]
  let α : ℝ := 16 * (2 : ℝ) ^ r * B₀
  have hα16 : (16 : ℝ) ≤ α := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); dsimp only [α]; nlinarith
  let wt (j : ℕ) : ℝ := K * τ ^ j * (totalWeight w₀ : ℝ) / (Fintype.card V : ℝ)
  have hD : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r → (mc w₀ ℓ : ℝ) ≤ wt (ℓ - 1) := fun ℓ h1 h2 ↦ by
    rcases ((univ : Finset V).powersetCard ℓ).eq_empty_or_nonempty with h | h
    · simp only [mc, h, sup_empty, bot_eq_zero, Nat.cast_zero]; positivity
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_eq_sup _ h (weightCodegree w₀)
      dsimp only [mc]; rw [hTeq]
      exact (le_div_iff₀ hNpos).mpr (hbdd.codegree_le h1 h2 (mem_powersetCard.mp hT).2)
  let c : SCfg := ⟨r, fun j ↦ ⌊α * wt j⌋₊, totalWeight w₀ / 2, ⌈τ * totalWeight w₀⌉₊⟩
  let go S := run c S (Fintype.card V) w₀ (fun _ ↦ 0) ∅
  refine ⟨fun I ↦ (go I).2.2.2, fun S ↦ (go S).2.1, fun S ↦ (go S).2.2.1, fun I ↦ ?_⟩
  have hcap_lb : ∀ j, 1 ≤ j → j ≤ r - 1 → (1 / 2 : ℝ) * (α * wt j) ≤ c.cap j := fun j h1 h2 ↦ by
    have : (1 : ℝ) ≤ wt j :=
      (one_le_div hNpos).mpr (card_le_K_mul_tau_pow_totalWeight h1 h2 hw₀ hbdd)
    have := Nat.sub_one_lt_floor (α * wt j); change _ ≤ (⌊α * wt j⌋₊ : ℝ); nlinarith
  have hnosat0 : ∀ T : Finset V, ¬ isSat c (fun _ ↦ 0) T := by
    rintro T ⟨hT1, hTr, hcd⟩
    have : 0 < c.cap #T :=
      Nat.cast_pos.mp ((by positivity : (0 : ℝ) < (1 / 2) * (α * wt #T)).trans_le
        (hcap_lb #T hT1 hTr))
    rw [weightCodegree_zero] at hcd; omega
  obtain ⟨-, -, hrep, htrm⟩ :=
    run_props c (by dsimp [c]; omega) (Fintype.card V) w₀ (fun _ ↦ 0) ∅ hbdd.isUniformWeight
  have hreplay := hrep I; have hterm := htrm I ((card_le_univ _).trans_eq card_univ)
  obtain ⟨hw_le, -, -, ha_unif, ha_cap, ha_res, hW_disj, hS_sub, ha_ub, hS_inv, hloss_inv⟩ :=
    run_inv c hr hbdd.isUniformWeight I (Fintype.card V) w₀ (fun _ ↦ 0) ∅
      (fun _ ↦ le_rfl) (isUniformWeight_zero _) (fun _ _ _ ↦ by simp)
      (fun _ _ T _ ↦ hnosat0 T) (disjoint_empty_left I)
  set res := run c I (Fintype.card V) w₀ (fun _ ↦ 0) ∅
  have ha_res_bound : totalWeight (restrictWeight res.2.1 I) ≤
      r * totalWeight (restrictWeight w₀ I) := by
    have hz : totalWeight (restrictWeight (fun _ : Finset V ↦ 0) I) = 0 := by
      rw [totalWeight_def]; exact sum_eq_zero fun e _ ↦ by simp [restrictWeight_apply]
    rw [hz, zero_add] at ha_res
    exact ha_res.trans <| (sum_le_sum_of_subset (subset_univ res.2.2.2)).trans_eq
      (sum_weightCodegree_singleton (unif_of_le (restrictWeight_le w₀ I) hbdd.isUniformWeight))
  have haT_pos : 0 < c.aT := Nat.ceil_pos.mpr (by positivity)
  have ha_le_B₀ : (totalWeight res.2.1 : ℝ) ≤ B₀ * τ * totalWeight w₀ := by
    have h1 := Nat.cast_le (α := ℝ).mpr (ha_ub (by rw [totalWeight_zero]; exact haT_pos))
    have h2 := hD 1 le_rfl (by omega)
    have := Nat.ceil_lt_add_one (a := τ * totalWeight w₀) (by positivity)
    have : (1 : ℝ) ≤ K * τ * totalWeight w₀ := by
      have h := (Nat.one_le_cast (α := ℝ).mpr hN).trans
        (card_le_K_mul_tau_pow_totalWeight (j := 1) le_rfl (by omega) hw₀ hbdd)
      rwa [pow_one] at h
    have : wt 0 ≤ K * max 1 K * τ * totalWeight w₀ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < max 1 K)).mp
        (inv_max_le_tau_mul_card hr hK hτ0 hw₀ hbdd)
      dsimp [wt]; rw [pow_zero, mul_one, div_le_iff₀ hNpos]; nlinarith [mul_nonneg hK.le hEpos.le]
    have : (1 : ℝ) ≤ max 1 K := le_max_left 1 K
    push_cast at h1; dsimp only [B₀, c] at *
    nlinarith [mul_nonneg hK.le (mul_nonneg hτ0.le hEpos.le)]
  let Sat := (univ : Finset (Finset V)).filter fun T ↦ isSat c res.2.1 T
  have hSat_eq : newSat c (fun _ ↦ 0) res.2.1 = Sat := by ext T; simp [newSat, Sat, hnosat0 T]
  have hsat_sum : ∑ T ∈ Sat, wt #T ≤ 1 / (8 * B₀) * totalWeight res.2.1 := by
    have h1 : (1 / 2 : ℝ) * α * ∑ T ∈ Sat, wt #T ≤ ∑ T ∈ Sat, (weightCodegree res.2.1 T : ℝ) := by
      rw [mul_sum]; exact sum_le_sum fun T hT ↦ by
        obtain ⟨hT1, hTr, hcd⟩ := (mem_filter.mp hT).2
        have := hcap_lb #T hT1 hTr; have := Nat.cast_le (α := ℝ).mpr hcd; linarith
    have hpw : ∑ T : Finset V, weightCodegree res.2.1 T = 2 ^ (r - 1) * totalWeight res.2.1 := by
      simp_rw [weightCodegree_def, sum_filter]; rw [sum_comm, totalWeight_def, mul_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      by_cases h : res.2.1 e = 0
      · simp [h]
      · rw [← sum_filter, sum_const, smul_eq_mul,
          show (univ : Finset (Finset V)).filter (· ⊆ e) = e.powerset by ext; simp,
          card_powerset, ha_unif.card_eq (Nat.pos_of_ne_zero h)]
    have h2 : ∑ T ∈ Sat, (weightCodegree res.2.1 T : ℝ) ≤ (2 : ℝ) ^ r * totalWeight res.2.1 := by
      have h := Nat.cast_le (α := ℝ).mpr <|
        (sum_le_sum_of_subset (f := weightCodegree res.2.1) (subset_univ Sat)).trans
          (hpw.trans_le (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.sub_le r 1))))
      push_cast at h; exact h
    refine le_of_mul_le_mul_left (a := (1 / 2 : ℝ) * α) ?_ (by positivity)
    linarith [show (1 / 2 : ℝ) * α * (1 / (8 * B₀) * totalWeight res.2.1) =
      (2 : ℝ) ^ r * totalWeight res.2.1 by
      dsimp [α]; field_simp [(show (0 : ℝ) < B₀ by linarith).ne']; ring]
  have hD1 : ((∑ T ∈ Sat, mc w₀ (#T + 1) : ℕ) : ℝ) ≤ ∑ T ∈ Sat, wt #T := by
    rw [Nat.cast_sum]; exact sum_le_sum fun T hT ↦ by
      obtain ⟨hT1, hTr, -⟩ := (mem_filter.mp hT).2
      simpa only [Nat.add_sub_cancel] using hD (#T + 1) (by omega) (by dsimp [c] at hTr; omega)
  have hS_card : (#res.2.2.2 : ℝ) ≤ 4 * B₀ / r * τ * Fintype.card V := by
    rw [totalWeight_zero, Nat.sub_zero, hSat_eq] at hS_inv
    have h1 := Nat.cast_le (α := ℝ).mpr (by
      have : totalWeight w₀ ≤ 2 * (c.eT + 1) := by dsimp [c]; omega
      have := Nat.mul_le_mul_left (#res.2.2.2 * r) this
      have := Nat.mul_le_mul_left 2 hS_inv; dsimp only [c] at *
      linarith [show #res.2.2.2 * r * (2 * (totalWeight w₀ / 2 + 1)) =
        2 * (#res.2.2.2 * (r * (totalWeight w₀ / 2 + 1))) by ring] :
      #res.2.2.2 * r * totalWeight w₀ ≤
        2 * Fintype.card V * (totalWeight res.2.1 + ∑ T ∈ Sat, mc w₀ (#T + 1)))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h1
    have : 1 / (8 * B₀) ≤ (1 : ℝ) := (div_le_one (by positivity)).mpr (by linarith)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hsum : (totalWeight res.2.1 : ℝ) + ((∑ T ∈ Sat, mc w₀ (#T + 1) : ℕ) : ℝ) ≤
        2 * B₀ * τ * totalWeight w₀ := by nlinarith [Nat.cast_nonneg (α := ℝ) (totalWeight res.2.1)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hrpos]
    exact le_of_mul_le_mul_right (by nlinarith : (#res.2.2.2 : ℝ) * r * totalWeight w₀ ≤
      4 * B₀ * τ * Fintype.card V * totalWeight w₀) hEpos
  dsimp only [go]; rw [hreplay]
  refine ⟨hS_sub, hS_card, hW_disj, ha_res_bound, ?_⟩
  by_cases ha_ge : c.aT ≤ totalWeight res.2.1
  · right
    have hτE : τ * totalWeight w₀ ≤ totalWeight res.2.1 := Nat.le_of_ceil_le ha_ge
    refine ⟨hτE, isWeightBounded_iff.mpr ⟨ha_unif, fun ℓ h1 h2 T hT ↦ ?_⟩⟩
    have hm : (weightCodegree res.2.1 T : ℝ) ≤ M₀ * τ ^ ℓ * totalWeight w₀ / Fintype.card V :=
      (Nat.cast_le.mpr (hT ▸ ha_cap T (by omega) (by dsimp [c]; omega))).trans <|
        (Nat.floor_le (mul_nonneg (by linarith) (by dsimp [wt]; positivity))).trans_eq
          (by dsimp only [α, M₀, wt]; ring)
    have heq : M₀ * τ ^ ℓ * totalWeight w₀ = M₀ * τ ^ (ℓ - 1) * (τ * totalWeight w₀) := by
      rw [show τ ^ ℓ = τ ^ (ℓ - 1) * τ by rw [← pow_succ, Nat.sub_add_cancel h1]]; ring
    exact (heq ▸ (le_div_iff₀ hNpos).mp hm).trans (mul_le_mul_of_nonneg_left hτE (by positivity))
  · left
    push Not at ha_ge
    have hw_eT := hterm.resolve_right (not_le.mpr ha_ge)
    have ha_lt : (totalWeight res.2.1 : ℝ) < τ * totalWeight w₀ := Nat.lt_ceil.mp ha_ge
    rw [totalWeight_zero, Nat.sub_zero, hSat_eq, sum_add_distrib] at hloss_inv
    have hloss_lt : ((∑ e ∈ remE res.2.2.1, (w₀ e - res.1 e) : ℕ) : ℝ) ≤
        1 / 4 * totalWeight w₀ := by
      have hlr := Nat.cast_le (α := ℝ).mpr hloss_inv; rw [Nat.cast_add, Nat.cast_add] at hlr
      have hτD0 : τ * ((∑ T ∈ Sat, mc w₀ #T : ℕ) : ℝ) ≤ ∑ T ∈ Sat, wt #T := by
        rw [Nat.cast_sum, mul_sum]; exact sum_le_sum fun T hT ↦ by
          obtain ⟨hT1, hTr, -⟩ := (mem_filter.mp hT).2
          refine (mul_le_mul_of_nonneg_left (hD #T hT1 (by dsimp [c] at hTr; omega))
            hτ0.le).trans_eq ?_
          dsimp only [wt]
          rw [show τ ^ #T = τ ^ (#T - 1) * τ by rw [← pow_succ, Nat.sub_add_cancel hT1]]; ring
      have h18 : 1 / (8 * B₀) ≤ (1 / 8 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hD0 : ((∑ T ∈ Sat, mc w₀ #T : ℕ) : ℝ) ≤ 1 / 8 * totalWeight w₀ :=
        le_of_mul_le_mul_left (by nlinarith [Nat.cast_nonneg (α := ℝ) (totalWeight res.2.1)] :
          τ * ((∑ T ∈ Sat, mc w₀ #T : ℕ) : ℝ) ≤ τ * (1 / 8 * totalWeight w₀)) hτ0
      have : τ < 1 / 16 := by have := (lt_div_iff₀ (by positivity)).mp hτsmall; nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (totalWeight res.2.1)]
    have htot : totalWeight w₀ ≤ totalWeight res.1 +
        ∑ e ∈ remE res.2.2.1, (w₀ e - res.1 e) + #res.2.2.1 * mc w₀ 1 := by
      set U := univ \ res.2.2.1
      have h1 : totalWeight (restrictWeight w₀ U) ≤
          totalWeight res.1 + ∑ e ∈ remE res.2.2.1, (w₀ e - res.1 e) := by
        rw [totalWeight_def, totalWeight_def, remE, sum_filter, ← sum_add_distrib]
        exact sum_le_sum fun e _ ↦ by
          rw [restrictWeight_apply]; have := hw_le e; split_ifs <;> omega
      have h2 := totalWeight_sub_restrictWeight_le w₀ U
      rw [show (univ : Finset V) \ U = res.2.2.1 by ext; simp [U]] at h2
      have h3 : ∑ v ∈ res.2.2.1, weightCodegree w₀ {v} ≤ #res.2.2.1 * mc w₀ 1 :=
        (sum_le_card_nsmul _ _ _ fun v _ ↦ le_mc w₀ (card_singleton v)).trans_eq (smul_eq_mul _ _)
      omega
    have htr := Nat.cast_le (α := ℝ).mpr htot; simp only [Nat.cast_add, Nat.cast_mul] at htr
    have h2r := Nat.cast_le (α := ℝ).mpr
      (by dsimp [c] at hw_eT; omega : 2 * totalWeight res.1 ≤ totalWeight w₀)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2r
    have hmc1 : (mc w₀ 1 : ℝ) * Fintype.card V ≤ K * totalWeight w₀ := by
      simpa [wt] using (le_div_iff₀ hNpos).mp (hD 1 le_rfl (by omega))
    have hW : (Fintype.card V : ℝ) / (4 * K) ≤ #res.2.2.1 :=
      (div_le_iff₀ (by positivity)).mpr <| le_of_mul_le_mul_right (by
        have := mul_le_mul_of_nonneg_left hmc1 (Nat.cast_nonneg (α := ℝ) #res.2.2.1)
        nlinarith : (Fintype.card V : ℝ) * totalWeight w₀ ≤
          (#res.2.2.1 : ℝ) * (4 * K) * totalWeight w₀) hEpos
    have hcd := congrArg ((↑) : ℕ → ℝ)
      ((card_sdiff_add_card_eq_card (subset_univ res.2.2.1)).trans card_univ)
    rw [Nat.cast_add] at hcd
    linarith [show (1 - 1 / (4 * K)) * Fintype.card V =
      Fintype.card V - Fintype.card V / (4 * K) by ring]

end

end SupersaturatedScythe

/-! ### Supersaturated weighted container theorem -/

public section

private def stPair {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : Finset V → Finset V → Fin m → Finset V)
    (g : Finset V → (Fin m → Finset V) → Finset V) (I : Finset V) :
    ℕ → Finset V × Finset V
  | 0 => (univ, I)
  | ℓ + 1 =>
    let p := stPair f g I ℓ
    (g p.1 (f p.1 p.2), p.2 \ univ.biUnion (f p.1 p.2))

private def trC {V : Type*} [Fintype V] {m : ℕ}
    (g : Finset V → (Fin m → Finset V) → Finset V)
    (T : ℕ → Fin m → Finset V) : ℕ → Finset V
  | 0 => univ
  | ℓ + 1 => g (trC g T ℓ) (T ℓ)

private lemma trC_eq_stPair_fst {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : Finset V → Finset V → Fin m → Finset V)
    (g : Finset V → (Fin m → Finset V) → Finset V)
    (I : Finset V) (T : ℕ → Fin m → Finset V) :
    ∀ ℓ, (∀ j < ℓ, T j = f (stPair f g I j).1 (stPair f g I j).2) →
      trC g T ℓ = (stPair f g I ℓ).1
  | 0, _ => rfl
  | ℓ + 1, h => by
    rw [trC, stPair, trC_eq_stPair_fst f g I T ℓ fun j hj ↦ h j (by omega), h ℓ (by omega)]

private lemma iterate_stPair_props {V : Type*} [Fintype V] [DecidableEq V] {L m n : ℕ}
    (eLM : Fin L × Fin m ≃ Fin n)
    (fS : Finset V → Finset V → Fin m → Finset V)
    (gS : Finset V → (Fin m → Finset V) → Finset V)
    (Q : Finset V → Prop) (Φsz : ℕ → Finset V → Prop) (B : ℝ) (I : Finset V)
    (hQmono : ∀ {U₁ U₂}, U₁ ⊆ U₂ → Q U₂ → Q U₁) (hΦ0 : Φsz 0 univ)
    (hstep : ∀ ℓ (U J : Finset V), J ⊆ U → J ⊆ I →
      (∀ j, fS U J j ⊆ J) ∧ Pairwise (fun i j ↦ Disjoint (fS U J i) (fS U J j)) ∧
      (∀ j, (#(fS U J j) : ℝ) ≤ B) ∧ J \ univ.biUnion (fS U J) ⊆ gS U (fS U J) ∧
      gS U (fS U J) ⊆ U ∧
      (¬ Q U → Φsz ℓ U → Q (gS U (fS U J)) ∨ Φsz (ℓ + 1) (gS U (fS U J)))) :
    let F (k : Fin n) : Finset V :=
      let p := stPair fS gS I (eLM.symm k).1.1
      fS p.1 p.2 (eLM.symm k).2
    let C : Finset V :=
      trC gS (fun ℓ j ↦ if hℓ : ℓ < L then F (eLM (⟨ℓ, hℓ⟩, j)) else ∅) L
    (∀ k : Fin n, F k ⊆ I) ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    (∀ k : Fin n, (#(F k) : ℝ) ≤ B) ∧ I \ univ.biUnion F ⊆ C ∧ (Q C ∨ Φsz L C) := by
  intro F C
  have hinv (ℓ : ℕ) :
      let p := stPair fS gS I ℓ
      p.2 ⊆ p.1 ∧ p.2 ⊆ I ∧
      I \ (range ℓ).biUnion (fun k ↦
        univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) ⊆ p.2 ∧
      (∀ k < ℓ, Disjoint
        (univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) p.2) ∧
      (Q p.1 ∨ Φsz ℓ p.1) := by
    induction ℓ with
    | zero =>
      simp only [stPair, range_zero, biUnion_empty, sdiff_empty]
      exact ⟨subset_univ _, Subset.rfl, Subset.rfl, fun _ hk ↦ by omega, Or.inr hΦ0⟩
    | succ ℓ ihℓ =>
      obtain ⟨hJsubU, hJsubI, hIrem, hdisjPrev, hsz⟩ := ihℓ
      obtain ⟨_, _, _, hremStep, hsubStep, hszStep⟩ := hstep ℓ _ _ hJsubU hJsubI
      refine ⟨hremStep, sdiff_subset.trans hJsubI, fun v hv ↦ ?_, fun k hk ↦ ?_, ?_⟩
      · rcases mem_sdiff.mp hv with ⟨hvI, hvNot⟩
        rw [range_add_one, biUnion_insert, mem_union, not_or] at hvNot
        exact mem_sdiff.mpr ⟨hIrem (mem_sdiff.mpr ⟨hvI, hvNot.2⟩), hvNot.1⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact (hdisjPrev k hlt).mono_right sdiff_subset
        · exact disjoint_sdiff_self_right
      · by_cases hQ : Q (stPair fS gS I ℓ).1
        · exact Or.inl (hQmono hsubStep hQ)
        · exact hszStep hQ (hsz.resolve_left hQ)
  have hstep_at (ℓ : ℕ) := hstep ℓ _ _ (hinv ℓ).1 (hinv ℓ).2.1
  have hge : C = (stPair fS gS I L).1 :=
    trC_eq_stPair_fst fS gS I _ L fun ℓ hℓ ↦ by ext j v; simp [hℓ, F]
  have hbiU : (range L).biUnion (fun k ↦
        univ.biUnion (fS (stPair fS gS I k).1 (stPair fS gS I k).2)) = univ.biUnion F := by
    ext v; simp only [mem_biUnion, mem_range, mem_univ, true_and, F]
    exact ⟨fun ⟨k, hk, j, hv⟩ ↦ ⟨eLM (⟨k, hk⟩, j), by simpa only [Equiv.symm_apply_apply] using hv⟩,
      fun ⟨k, hv⟩ ↦ ⟨(eLM.symm k).1.1, (eLM.symm k).1.2, (eLM.symm k).2, hv⟩⟩
  have hpair : Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
    intro i j hij
    set pi := eLM.symm i; set pj := eLM.symm j
    have hpne : pi ≠ pj := fun h ↦ hij (eLM.symm.injective h)
    by_cases h1 : pi.1 = pj.1
    · change Disjoint (fS _ _ pi.2) (fS _ _ pj.2); rw [h1]
      exact (hstep_at pj.1.1).2.1 (fun h ↦ hpne (Prod.ext h1 h))
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hlt
      · exact ((hinv pj.1.1).2.2.2.1 pi.1.1 hlt).mono
          (subset_biUnion_of_mem (fS (stPair fS gS I pi.1.1).1 (stPair fS gS I pi.1.1).2)
            (mem_univ pi.2)) ((hstep_at pj.1.1).1 pj.2)
      · exact (((hinv pi.1.1).2.2.2.1 pj.1.1 hlt).mono
          (subset_biUnion_of_mem (fS (stPair fS gS I pj.1.1).1 (stPair fS gS I pj.1.1).2)
            (mem_univ pj.2)) ((hstep_at pi.1.1).1 pi.2)).symm
  exact ⟨fun k ↦ ((hstep_at (eLM.symm k).1.1).1 (eLM.symm k).2).trans
      (hinv (eLM.symm k).1.1).2.1,
    hpair, fun k ↦ (hstep_at (eLM.symm k).1.1).2.2.1 (eLM.symm k).2,
    hge ▸ hbiU ▸ (hinv L).2.2.1.trans (hinv L).1, hge ▸ (hinv L).2.2.2.2⟩

private lemma disjoint_map_emb {α β : Type*} (f : α ↪ β)
    {s t : Finset α} (h : Disjoint s t) : Disjoint (s.map f) (t.map f) :=
  disjoint_left.mpr fun _ hx hy ↦ by
    rcases mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases mem_map.mp hy with ⟨b, hb, hab⟩
    exact disjoint_left.mp h ha (f.injective hab ▸ hb)

private lemma totalWeight_restrictWeight_one {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℕ} (hunif : IsUniformWeight 1 w) (U : Finset V) :
    totalWeight (restrictWeight w U) = ∑ v ∈ U, w {v} := by
  rw [totalWeight_def, ← sum_subset (s₁ := U.image fun v ↦ ({v} : Finset V)) (subset_univ _)]
  · rw [sum_image fun _ _ _ _ h ↦ singleton_injective h]
    exact sum_congr rfl fun v hv ↦ by simp [restrictWeight_apply, hv]
  · intro e _ he; rw [restrictWeight_apply]; split_ifs with hsub
    · by_contra hne
      obtain ⟨v, rfl⟩ := card_eq_one.mp (hunif.card_eq (Nat.pos_of_ne_zero hne))
      exact he (mem_image.mpr ⟨v, hsub (mem_singleton_self v), rfl⟩)
    · rfl

private lemma weightedContainer_one {V : Type*} [Fintype V] [DecidableEq V]
    (w : Finset V → ℕ) {K ε τ : ℝ} (hε0 : 0 < ε)
    (hw : 0 < totalWeight w) (hb : IsWeightBounded 1 w K τ) :
    ∃ (F : Finset V → Fin 1 → Finset V) (Cmap : (Fin 1 → Finset V) → Finset V),
      ∀ I : Finset V,
        (totalWeight (restrictWeight w I) : ℝ) ≤ ε * τ ^ 1 * (totalWeight w : ℝ) →
        (∀ j : Fin 1, F I j ⊆ I) ∧ Pairwise (fun i j ↦ Disjoint (F I i) (F I j)) ∧
        (∀ j : Fin 1, (#(F I j) : ℝ) ≤ 1 * τ * (Fintype.card V : ℝ)) ∧
        I \ univ.biUnion (F I) ⊆ Cmap (F I) ∧
        (totalWeight (restrictWeight w (Cmap (F I))) : ℝ) ≤ ε * (totalWeight w : ℝ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (card_pos_of_totalWeight_pos le_rfl hb.isUniformWeight hw)
  have hE : (0 : ℝ) < totalWeight w := Nat.cast_pos.mpr hw
  let A : Finset V :=
    univ.filter fun v ↦ ε * (totalWeight w : ℝ) ≤ (w {v} : ℝ) * (Fintype.card V : ℝ)
  refine ⟨fun I _ ↦ I ∩ A, fun _ ↦ univ \ A, fun I hI ↦
    ⟨fun _ ↦ inter_subset_left, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun _ ↦ ?_, fun v hv ↦ ?_, ?_⟩⟩
  · have hsum : (#(I ∩ A) : ℝ) * (ε * totalWeight w) ≤
        (∑ v ∈ I ∩ A, (w {v} : ℝ)) * Fintype.card V := by
      rw [sum_mul]
      exact (by rw [sum_const, nsmul_eq_mul] :
          (#(I ∩ A) : ℝ) * (ε * totalWeight w) = ∑ _v ∈ I ∩ A, ε * totalWeight w).trans_le
        (sum_le_sum fun v hv ↦ (mem_filter.mp (mem_inter.mp hv).2).2)
    have hleI : ∑ v ∈ I ∩ A, (w {v} : ℝ) ≤ totalWeight (restrictWeight w I) := by
      rw [totalWeight_restrictWeight_one hb.isUniformWeight, Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ ↦ Nat.cast_nonneg _
    rw [pow_one] at hI
    exact le_of_mul_le_mul_right (by
      nlinarith [mul_le_mul_of_nonneg_right (hleI.trans hI) hN.le] :
      (#(I ∩ A) : ℝ) * (ε * totalWeight w) ≤
        (1 * τ * Fintype.card V) * (ε * totalWeight w)) (mul_pos hε0 hE)
  · rcases mem_sdiff.mp hv with ⟨hvI, hvU⟩
    exact mem_sdiff.mpr ⟨mem_univ v, fun hvA ↦
      hvU (mem_biUnion.mpr ⟨0, mem_univ _, mem_inter.mpr ⟨hvI, hvA⟩⟩)⟩
  · have h1 : (totalWeight (restrictWeight w (univ \ A)) : ℝ) * Fintype.card V ≤
        #(univ \ A) * (ε * totalWeight w) := by
      rw [totalWeight_restrictWeight_one hb.isUniformWeight, Nat.cast_sum, sum_mul]
      refine (sum_le_sum (g := fun _ ↦ ε * (totalWeight w : ℝ)) fun v hv ↦ ?_).trans_eq (by simp)
      have hnot : ¬ ε * (totalWeight w : ℝ) ≤ (w {v} : ℝ) * Fintype.card V := fun hle ↦
        (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, hle⟩)
      linarith
    have hcard : (#(univ \ A) : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
    exact le_of_mul_le_mul_right
      (h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (mul_comm _ _))) hN

private lemma card_shrunk_of_half_weight {V : Type*} [Fintype V] [DecidableEq V]
    {r' : ℕ} {a : Finset V → ℕ} {M τ : ℝ} {Cu : Finset V}
    (hr' : 1 ≤ r') (hM : 0 < M) (hpos : 0 < totalWeight a) (hbdd : IsWeightBounded r' a M τ)
    (hhalf : (totalWeight (restrictWeight a Cu) : ℝ) ≤ (1 / 2) * (totalWeight a : ℝ)) :
    (#Cu : ℝ) ≤ (1 - 1 / (2 * M)) * (Fintype.card V : ℝ) := by
  have hE : (0 : ℝ) < totalWeight a := Nat.cast_pos.mpr hpos
  have hsub : (totalWeight a : ℝ) - totalWeight (restrictWeight a Cu) ≤
      ∑ v ∈ univ \ Cu, (weightCodegree a {v} : ℝ) := by
    rw [← Nat.cast_sub (totalWeight_le_of_le (restrictWeight_le a Cu)), ← Nat.cast_sum]
    exact_mod_cast totalWeight_sub_restrictWeight_le a Cu
  have hdeg : (∑ v ∈ univ \ Cu, (weightCodegree a {v} : ℝ)) * Fintype.card V ≤
      #(univ \ Cu) * (M * totalWeight a) := by
    rw [sum_mul]; exact (sum_le_sum fun v _ ↦ by
      simpa using hbdd.codegree_le le_rfl hr' (card_singleton v)).trans_eq (by simp)
  have h2 := le_of_mul_le_mul_right (by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] :
    (Fintype.card V : ℝ) * totalWeight a ≤ #(univ \ Cu) * (2 * M) * totalWeight a) hE
  have hc : (#(univ \ Cu) : ℝ) + #Cu = Fintype.card V := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ Cu)).trans card_univ
  have : (Fintype.card V : ℝ) / (2 * M) ≤ #(univ \ Cu) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  nlinarith [show (1 - 1 / (2 * M)) * Fintype.card V =
    Fintype.card V - Fintype.card V / (2 * M) by ring]

private lemma weightedContainer_step {V : Type*} [Fintype V] [DecidableEq V]
    {r' D' : ℕ} (hr' : 1 ≤ r') {K ε τ C' δ' : ℝ}
    (hK : 0 < K) (hε0 : 0 < ε) (hτ : 0 < τ) (hδ' : 0 < δ')
    {w : Finset V → ℕ} (hw : 0 < totalWeight w) (hb : IsWeightBounded (r' + 1) w K τ)
    (hτl : τ < 1 / (16 * (1 + 2 * (K / ε) * max 1 (K / ε))))
    (hrec : ∀ (U : Finset V) (a : Finset ↥U → ℕ), 0 < totalWeight a →
      IsWeightBounded r' a (16 * (2 : ℝ) ^ (r' + 1) * (K / ε) *
        (1 + 2 * (K / ε) * max 1 (K / ε))) τ →
      ∃ (F : Finset ↥U → Fin (D' + 1) → Finset ↥U)
        (Cmap : (Fin (D' + 1) → Finset ↥U) → Finset ↥U),
        ∀ I : Finset ↥U,
          (totalWeight (restrictWeight a I) : ℝ) ≤ δ' * τ ^ r' * (totalWeight a : ℝ) →
          (∀ j, F I j ⊆ I) ∧ Pairwise (fun i j ↦ Disjoint (F I i) (F I j)) ∧
          (∀ j, (#(F I j) : ℝ) ≤ C' * τ * (Fintype.card ↥U : ℝ)) ∧
          I \ univ.biUnion (F I) ⊆ Cmap (F I) ∧
          (totalWeight (restrictWeight a (Cmap (F I))) : ℝ) ≤ (1 / 2) * (totalWeight a : ℝ)) :
    let K₁ : ℝ := K / ε
    let B : ℝ := 1 + 2 * K₁ * max 1 K₁
    let M : ℝ := 16 * (2 : ℝ) ^ (r' + 1) * K₁ * B
    let C : ℝ := max (16 * B) (max (4 * B / (r' + 1 : ℕ)) C')
    let δ_f : ℝ := δ' * ε / (r' + 1 : ℕ)
    let δ_s : ℝ := min (1 / (4 * max 1 K₁)) (1 / (2 * max 1 M))
    ∃ (fS : Finset V → Finset V → Fin (D' + 2) → Finset V)
      (gS : Finset V → (Fin (D' + 2) → Finset V) → Finset V),
      ∀ U J : Finset V,
        (totalWeight (restrictWeight w J) : ℝ) ≤ δ_f * τ ^ (r' + 1) * (totalWeight w : ℝ) →
        J ⊆ U →
        (∀ j, fS U J j ⊆ J) ∧ Pairwise (fun i j ↦ Disjoint (fS U J i) (fS U J j)) ∧
        (∀ j, (#(fS U J j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
        J \ univ.biUnion (fS U J) ⊆ gS U (fS U J) ∧ gS U (fS U J) ⊆ U ∧
        ((totalWeight (restrictWeight w (gS U (fS U J))) : ℝ) ≤ ε * (totalWeight w : ℝ) ∨
          (#(gS U (fS U J)) : ℝ) ≤ (1 - δ_s) * (#U : ℝ)) := by
  classical
  intro K₁ B M C δ_f δ_s
  have hK₁ : 0 < K₁ := div_pos hK hε0
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * B) (le_max_left _ _)
  have hδsM : δ_s ≤ 1 / (2 * M) := (min_le_right _ _).trans <|
    one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right (1 : ℝ) M])
  have hδsK : δ_s ≤ 1 / (4 * K₁) := (min_le_left _ _).trans <|
    one_div_le_one_div_of_le (by positivity) (by linarith [le_max_right (1 : ℝ) K₁])
  let hd (U : Finset V) : Prop := ε * totalWeight w < totalWeight (restrictWeight w U)
  have hsc (U : Finset V) (h : hd U) :=
    supersaturated_scythe_single_run (by omega : 2 ≤ r' + 1) hK₁ hτ
      (by rw [totalWeight_pullbackWeight]
          exact_mod_cast (mul_pos hε0 (Nat.cast_pos.mpr hw)).trans h)
      (isWeightBounded_pullbackWeight hK.le hτ.le hε0 hb U h.le) hτl
  let a U h := (hsc U h).choose_spec.choose
  let P U h S₀ : Prop :=
    τ * (totalWeight (pullbackWeight w U) : ℝ) ≤ (totalWeight (a U h S₀) : ℝ) ∧
      IsWeightBounded r' (a U h S₀) M τ
  have hPpos (U : Finset V) (h : hd U) (S₀ : Finset ↥U) (hP : P U h S₀) :
      0 < totalWeight (a U h S₀) := by
    have hposU : (0 : ℝ) < totalWeight (pullbackWeight w U) := by
      rw [totalWeight_pullbackWeight]; exact (mul_pos hε0 (Nat.cast_pos.mpr hw)).trans h
    exact_mod_cast (mul_pos hτ hposU).trans_le hP.1
  let emb (U : Finset V) : ↥U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let fS (U J : Finset V) : Fin (D' + 2) → Finset V :=
    if h : hd U then
      let Js := J.subtype (· ∈ U); let S₀ := (hsc U h).choose Js
      Fin.cons (S₀.map (emb U)) fun j ↦
        if hP : P U h S₀ then
          ((hrec U (a U h S₀) (hPpos U h S₀ hP) hP.2).choose (Js \ S₀) j).map (emb U)
        else ∅
    else fun _ ↦ ∅
  let gS (U : Finset V) (T : Fin (D' + 2) → Finset V) : Finset V :=
    if h : hd U then
      let S₀ := (T 0).subtype (· ∈ U)
      if hP : P U h S₀ then
        ((hrec U (a U h S₀) (hPpos U h S₀ hP) hP.2).choose_spec.choose
          fun j ↦ (T j.succ).subtype (· ∈ U)).map (emb U)
      else (univ \ (hsc U h).choose_spec.choose_spec.choose S₀).map (emb U)
    else U
  refine ⟨fS, gS, fun U J hJ hJU ↦ ?_⟩
  by_cases h : hd U
  · let Js := J.subtype (· ∈ U); let S₀ := (hsc U h).choose Js
    obtain ⟨hSsub, hScard, hWdisj, haRes, hcases⟩ :=
      (hsc U h).choose_spec.choose_spec.choose_spec Js
    have h0eq : fS U J 0 = S₀.map (emb U) := by simp [fS, h, S₀, Js]
    have h0 : (fS U J 0).subtype (· ∈ U) = S₀ := by rw [h0eq]; ext ⟨v, hv⟩; simp [emb, hv]
    have hcardU : (Fintype.card ↥U : ℝ) ≤ Fintype.card V := by
      rw [Fintype.card_coe]; exact_mod_cast card_le_univ U
    have hsub0 : S₀.map (emb U) ⊆ J := fun _ hv ↦ by
      rcases mem_map.mp hv with ⟨u, hu, rfl⟩; exact mem_subtype.mp (hSsub hu)
    have hsc0 : (#(S₀.map (emb U)) : ℝ) ≤ C * τ * Fintype.card V := by
      rw [card_map]
      have h4 : 4 * B / (r' + 1 : ℕ) ≤ C := (le_max_left _ C').trans (le_max_right _ _)
      exact hScard.trans <| mul_le_mul (mul_le_mul_of_nonneg_right h4 hτ.le) hcardU
        (Nat.cast_nonneg _) (by positivity)
    have hsubU (A : Finset ↥U) : A.map (emb U) ⊆ U := fun _ hv ↦ by
      rcases mem_map.mp hv with ⟨⟨_, hu⟩, -, rfl⟩; exact hu
    by_cases hP : P U h S₀
    · let rc := hrec U (a U h S₀) (hPpos U h S₀ hP) hP.2
      have hJs_map : Js.map (emb U) = J := by
        ext v; simp only [Js, emb, mem_map, mem_subtype, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hvJ⟩ ↦ hvJ, fun hvJ ↦ ⟨hJU hvJ, hvJ⟩⟩
      have hrec_hyp : (totalWeight (restrictWeight (a U h S₀) (Js \ S₀)) : ℝ) ≤
          δ' * τ ^ r' * (totalWeight (a U h S₀) : ℝ) := by
        have h1 : totalWeight (restrictWeight (a U h S₀) (Js \ S₀)) ≤
            (r' + 1) * totalWeight (restrictWeight w J) :=
          (totalWeight_le_of_le (restrictWeight_mono_set _ sdiff_subset)).trans <|
            haRes.trans_eq (by rw [totalWeight_restrictWeight_pullbackWeight, hJs_map])
        have hrpos : (0 : ℝ) < (r' + 1 : ℕ) := by positivity
        have h2 : ((r' + 1 : ℕ) : ℝ) * (δ_f * τ ^ (r' + 1) * totalWeight w) =
            δ' * τ ^ r' * (τ * (ε * totalWeight w)) := by
          dsimp only [δ_f]; rw [pow_succ]; field_simp [hrpos.ne']
        have h3 : τ * (ε * totalWeight w) ≤ totalWeight (a U h S₀) :=
          (mul_le_mul_of_nonneg_left
            (h.le.trans_eq (by exact_mod_cast (totalWeight_pullbackWeight w U).symm))
            hτ.le).trans hP.1
        calc (totalWeight (restrictWeight (a U h S₀) (Js \ S₀)) : ℝ)
            ≤ ((r' + 1 : ℕ) : ℝ) * (totalWeight (restrictWeight w J) : ℝ) := mod_cast h1
          _ ≤ ((r' + 1 : ℕ) : ℝ) * (δ_f * τ ^ (r' + 1) * totalWeight w) :=
              mul_le_mul_of_nonneg_left hJ hrpos.le
          _ = δ' * τ ^ r' * (τ * (ε * totalWeight w)) := h2
          _ ≤ δ' * τ ^ r' * totalWeight (a U h S₀) := mul_le_mul_of_nonneg_left h3 (by positivity)
      obtain ⟨hrc1, hrcDisj, hrc2, hrc3, hrc4⟩ := rc.choose_spec.choose_spec (Js \ S₀) hrec_hyp
      have hsucc (j : Fin (D' + 1)) : fS U J j.succ = (rc.choose (Js \ S₀) j).map (emb U) := by
        simp only [fS, h, ↓reduceDIte, Fin.cons_succ]
        split_ifs with hP'; exacts [rfl, absurd hP hP']
      have ht : (fun j ↦ (fS U J j.succ).subtype (· ∈ U)) = rc.choose (Js \ S₀) := by
        ext j ⟨v, hv⟩; simp [hsucc, emb, hv]
      have hge : gS U (fS U J) = (rc.choose_spec.choose (rc.choose (Js \ S₀))).map (emb U) := by
        dsimp only [gS]; simp only [h, ↓reduceDIte]; rw [h0]; simp only [hP, ↓reduceDIte, ht]
      have hC' : C' ≤ C := (le_max_right _ C').trans (le_max_right _ _)
      have hpair : Pairwise (fun i j ↦ Disjoint (fS U J i) (fS U J j)) := by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · rw [h0eq, hsucc]
          exact disjoint_map_emb (emb U) (disjoint_sdiff_self_right.mono_right (hrc1 j'))
        · rw [h0eq, hsucc]
          exact disjoint_map_emb (emb U) (disjoint_sdiff_self_right.mono_right (hrc1 i')).symm
        · rw [hsucc, hsucc]
          exact disjoint_map_emb (emb U) (hrcDisj fun h' ↦ hij (congrArg Fin.succ h'))
      refine ⟨Fin.cases (h0eq ▸ hsub0) fun j _ hv ↦ by
          rw [hsucc] at hv; rcases mem_map.mp hv with ⟨u, hu, rfl⟩
          exact mem_subtype.mp (sdiff_subset (hrc1 j hu)),
        hpair,
        Fin.cases (h0eq ▸ hsc0) fun j ↦ by
          rw [hsucc, card_map]
          exact (hrc2 j).trans <| mul_le_mul (mul_le_mul_of_nonneg_right hC' hτ.le)
            hcardU (Nat.cast_nonneg _) (by positivity),
        hge ▸ fun v hv ↦ by
          rcases mem_sdiff.mp hv with ⟨hvJ, hvU⟩
          have hu_sdiff : ⟨v, hJU hvJ⟩ ∈ (Js \ S₀) \ univ.biUnion (rc.choose (Js \ S₀)) := by
            refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_subtype.mpr hvJ, fun huS₀ ↦ hvU ?_⟩,
              fun huR ↦ hvU ?_⟩
            · exact mem_biUnion.mpr ⟨0, mem_univ _,
                h0eq.symm ▸ mem_map.mpr ⟨⟨v, hJU hvJ⟩, huS₀, rfl⟩⟩
            · rcases mem_biUnion.mp huR with ⟨j, -, huj⟩
              exact mem_biUnion.mpr ⟨j.succ, mem_univ _,
                (hsucc j).symm ▸ mem_map.mpr ⟨⟨v, hJU hvJ⟩, huj, rfl⟩⟩
          exact mem_map.mpr ⟨⟨v, hJU hvJ⟩, hrc3 hu_sdiff, rfl⟩,
        hge ▸ hsubU _, Or.inr <| hge ▸ by
          have hhalf := card_shrunk_of_half_weight hr' hM (hPpos U h S₀ hP) hP.2 hrc4
          rw [card_map]; simpa only [Fintype.card_coe] using
            hhalf.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
    · have hsucc (j : Fin (D' + 1)) : fS U J j.succ = ∅ := by
        simp only [fS, h, ↓reduceDIte, Fin.cons_succ]
        split_ifs with hP'; exacts [absurd hP' hP, rfl]
      have hge : gS U (fS U J) =
          (univ \ (hsc U h).choose_spec.choose_spec.choose S₀).map (emb U) := by
        simp only [gS, h, ↓reduceDIte, h0, hP]
      have hpair : Pairwise (fun i j ↦ Disjoint (fS U J i) (fS U J j)) := by
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · rw [hsucc]; exact disjoint_empty_right _
        · rw [hsucc]; exact disjoint_empty_left _
        · rw [hsucc]; exact disjoint_empty_left _
      refine ⟨Fin.cases (h0eq ▸ hsub0) fun j ↦ by rw [hsucc]; exact empty_subset _, hpair,
        Fin.cases (h0eq ▸ hsc0) fun j ↦ by rw [hsucc, card_empty, Nat.cast_zero]; positivity,
        hge ▸ fun v hv ↦ mem_map.mpr ⟨⟨v, hJU (mem_sdiff.mp hv).1⟩, mem_sdiff.mpr ⟨mem_univ _,
          disjoint_right.mp hWdisj (mem_subtype.mpr (mem_sdiff.mp hv).1)⟩, rfl⟩,
        hge ▸ hsubU _, Or.inr <| hge ▸ by
          rw [card_map]; simpa only [Fintype.card_coe] using (hcases.resolve_right hP).trans
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
  · exact ⟨fun _ ↦ by simp [fS, h], fun _ _ _ ↦ by simp [fS, h],
      fun _ ↦ by simp only [fS, h, ↓reduceDIte, card_empty, Nat.cast_zero]; positivity,
      by simpa [gS, h] using sdiff_subset.trans hJU, by simp [gS, h],
      Or.inl (by simpa [gS, h] using not_lt.mp h)⟩

private lemma restrictWeight_le_of_card_small {V : Type*} [Fintype V] [DecidableEq V]
    {r' : ℕ} {w : Finset V → ℕ} {K ε τ c : ℝ} {UL : Finset V}
    (hK : 0 < K) (hw : 0 < totalWeight w) (hb : IsWeightBounded (r' + 1) w K τ)
    (hc : c < ε / K) (hcard : (#UL : ℝ) ≤ c * (Fintype.card V : ℝ)) :
    (totalWeight (restrictWeight w UL) : ℝ) ≤ ε * (totalWeight w : ℝ) := by
  by_contra hgt; push Not at hgt
  have hN : (0 : ℝ) < Fintype.card V :=
    Nat.cast_pos.mpr (card_pos_of_totalWeight_pos (by omega) hb.isUniformWeight hw)
  have hsum : totalWeight (restrictWeight w UL) ≤ ∑ v ∈ UL, weightCodegree w {v} := by
    have h1 := sum_weightCodegree_singleton (r := r' + 1) (w := restrictWeight w UL) <|
      unif_of_le (restrictWeight_le w UL) hb.isUniformWeight
    have h2 : ∑ v : V, weightCodegree (restrictWeight w UL) {v} =
        ∑ v ∈ UL, weightCodegree (restrictWeight w UL) {v} :=
      (sum_subset (subset_univ UL) fun v _ hv ↦ by
        rw [weightCodegree_def]; exact sum_eq_zero fun e he ↦ by
          have hn : ¬ e ⊆ UL := fun h ↦ hv (h (singleton_subset_iff.mp (mem_filter.mp he).2))
          simp [restrictWeight_apply, hn]).symm
    have h3 : ∑ v ∈ UL, weightCodegree (restrictWeight w UL) {v} ≤
        ∑ v ∈ UL, weightCodegree w {v} :=
      sum_le_sum fun _ _ ↦ weightCodegree_le_of_le (restrictWeight_le w UL) _
    have := Nat.le_mul_of_pos_left (totalWeight (restrictWeight w UL)) (by omega : 1 ≤ r' + 1)
    omega
  have hc' : (totalWeight (restrictWeight w UL) : ℝ) ≤ ∑ v ∈ UL, (weightCodegree w {v} : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum
  have hd : (totalWeight (restrictWeight w UL) : ℝ) * Fintype.card V ≤
      #UL * (K * totalWeight w) := (mul_le_mul_of_nonneg_right hc' hN.le).trans <| by
    rw [sum_mul]; exact (sum_le_sum fun v _ ↦ by
      simpa using hb.codegree_le le_rfl (by omega) (card_singleton v)).trans_eq (by simp)
  have h1 := mul_lt_mul_of_pos_right (hcard.trans_lt (mul_lt_mul_of_pos_right hc hN))
    (mul_pos hK (Nat.cast_pos.mpr hw))
  rw [show (ε / K * Fintype.card V) * (K * totalWeight w) =
      ε * totalWeight w * Fintype.card V by field_simp [hK.ne']] at h1
  nlinarith

/-- **Supersaturated weighted hypergraph container theorem**: for any `1 ≤ r`, `K > 0`, and
`0 < ε < 1`, there exist `D : ℕ` and constants `C, δ > 0` such that every `(K, τ)`-weight bounded
`r`-uniform weight function `w` admits a pairwise-disjoint fingerprint tuple map
`F : Finset V → Fin (D + 1) → Finset V` and container map
`Cmap : (Fin (D + 1) → Finset V) → Finset V` covering every vertex subset `I` with at most
`δ * τ ^ r * totalWeight w` induced weight. -/
theorem exists_supersaturated_weightedContainer.{u} {r : ℕ} (hr : 1 ≤ r) :
    ∀ {K ε : ℝ}, 0 < K → 0 < ε → ε < 1 →
      ∃ (D : ℕ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (w : Finset V → ℕ) {τ : ℝ},
          0 < τ → 0 < totalWeight w → IsWeightBounded r w K τ →
          ∃ (F : Finset V → Fin (D + 1) → Finset V)
            (Cmap : (Fin (D + 1) → Finset V) → Finset V),
            ∀ I : Finset V,
              (totalWeight (restrictWeight w I) : ℝ) ≤ δ * τ ^ r * (totalWeight w : ℝ) →
              (∀ j : Fin (D + 1), F I j ⊆ I) ∧
              Pairwise (fun i j ↦ Disjoint (F I i) (F I j)) ∧
              (∀ j : Fin (D + 1), (#(F I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
              I \ univ.biUnion (F I) ⊆ Cmap (F I) ∧
              (totalWeight (restrictWeight w (Cmap (F I))) : ℝ) ≤ ε * (totalWeight w : ℝ) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    by_cases hr' : r' = 0
    · subst hr'; rename_i K ε; intro _ hε0 _
      exact ⟨0, 1, ε, zero_lt_one, hε0, fun w _ _ hw hb ↦ weightedContainer_one w hε0 hw hb⟩
    · rename_i K ε; intro hK hε0 _
      classical
      let K₁ : ℝ := K / ε; have hK₁ : 0 < K₁ := div_pos hK hε0
      let B : ℝ := 1 + 2 * K₁ * max 1 K₁; let M : ℝ := 16 * (2 : ℝ) ^ (r' + 1) * K₁ * B
      have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
      have hM : 0 < M := by dsimp only [M]; positivity
      obtain ⟨D', C', δ', _, hδ', hrec⟩ :=
        ih (by omega) hM (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      let C : ℝ := max (16 * B) (max (4 * B / (r' + 1 : ℕ)) C')
      let δ_f : ℝ := δ' * ε / (r' + 1 : ℕ)
      let δ_s : ℝ := min (1 / (4 * max 1 K₁)) (1 / (2 * max 1 M))
      have hC : 0 < C := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16 * B) (le_max_left _ _)
      have hδf : 0 < δ_f := by dsimp only [δ_f]; positivity
      have hδs0 : 0 < δ_s := lt_min (by positivity) (by positivity)
      have hδs1 : δ_s < 1 := (min_le_left _ _).trans_lt
        (by rw [div_lt_one (by positivity)]; linarith [le_max_left (1 : ℝ) K₁])
      obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one (div_pos hε0 hK) (by linarith : 1 - δ_s < 1)
      let L := L₀ + 1
      have hL : (1 - δ_s) ^ L < ε / K := (pow_le_pow_of_le_one (by linarith) (by linarith)
        (Nat.le_succ L₀)).trans_lt hL₀
      let D := L₀ * (D' + 2) + (D' + 1)
      have hD_eq : L * (D' + 2) = D + 1 := by dsimp only [L, D]; ring
      refine ⟨D, C, δ_f, hC, hδf, fun {V} _ _ w τ hτ hw hb ↦ ?_⟩
      by_cases hτl : 1 / (16 * B) ≤ τ
      · refine ⟨fun I k ↦ if k = ⟨0, Nat.succ_pos D⟩ then I else ∅, fun _ ↦ ∅, fun I _ ↦ ?_⟩
        refine ⟨fun k ↦ by dsimp only; split_ifs; exacts [Subset.rfl, empty_subset _],
          fun i j hij ↦ by
            by_cases hi : i = ⟨0, Nat.succ_pos D⟩
            · have hj : j ≠ ⟨0, Nat.succ_pos D⟩ := fun h ↦ hij (hi.trans h.symm)
              simp only [hi, hj, ↓reduceIte, disjoint_empty_right]
            · simp only [hi, ↓reduceIte, disjoint_empty_left],
          fun k ↦ by
            dsimp only; split_ifs
            · have h1 : 1 ≤ 16 * B * τ := by rw [div_le_iff₀ (by positivity)] at hτl; linarith
              have h2 : (#I : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ I
              have : 1 ≤ C * τ := by
                nlinarith [le_max_left (16 * B) (max (4 * B / (r' + 1 : ℕ)) C')]
              nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
            · rw [card_empty, Nat.cast_zero]; positivity,
          fun v hv ↦ by
            rcases mem_sdiff.mp hv with ⟨hvI, hvU⟩
            exact absurd (mem_biUnion.mpr ⟨⟨0, Nat.succ_pos D⟩, mem_univ _, by simp [hvI]⟩) hvU,
          by
            have hz : totalWeight (restrictWeight w ∅) = 0 := by
              rw [totalWeight_def]; refine sum_eq_zero fun e _ ↦ ?_
              rw [restrictWeight_apply]; split_ifs with hsub
              · by_contra hne
                have := hb.isUniformWeight.card_eq (Nat.pos_of_ne_zero hne)
                rw [subset_empty.mp hsub, card_empty] at this; omega
              · rfl
            rw [hz, Nat.cast_zero]; positivity⟩
      · push Not at hτl
        obtain ⟨fS, gS, hstep⟩ := weightedContainer_step (by omega) hK hε0 hτ hδ' hw hb hτl
          (fun _ a hpos hbdd ↦ hrec a hτ hpos hbdd)
        let eLD : Fin L × Fin (D' + 2) ≃ Fin (D + 1) := finProdFinEquiv.trans (finCongr hD_eq)
        let F (I : Finset V) (k : Fin (D + 1)) :=
          let p := stPair fS gS I (eLD.symm k).1.1
          fS p.1 p.2 (eLD.symm k).2
        let Cmap (T : Fin (D + 1) → Finset V) :=
          trC gS (fun ℓ j ↦ if hℓ : ℓ < L then T (eLD (⟨ℓ, hℓ⟩, j)) else ∅) L
        refine ⟨F, Cmap, fun I hI ↦ ?_⟩
        obtain ⟨hsub, hdisj, hcard, hrem, hQ⟩ := iterate_stPair_props eLD fS gS
          (fun U ↦ (totalWeight (restrictWeight w U) : ℝ) ≤ ε * totalWeight w)
          (fun ℓ U ↦ (#U : ℝ) ≤ (1 - δ_s) ^ ℓ * Fintype.card V)
          (C * τ * Fintype.card V) I
          (fun hsubU hle ↦ (Nat.cast_le.mpr (totalWeight_le_of_le
            (restrictWeight_mono_set w hsubU))).trans hle) (by simp)
          (fun ℓ U J hJU hJI ↦ by
            have hJ : (totalWeight (restrictWeight w J) : ℝ) ≤
                δ_f * τ ^ (r' + 1) * totalWeight w :=
              (Nat.cast_le.mpr (totalWeight_le_of_le (restrictWeight_mono_set w hJI))).trans hI
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hstep U J hJ hJU
            exact ⟨h1, h2, h3, h4, h5, fun _ hsz ↦ h6.elim Or.inl fun hsh ↦ Or.inr <|
              hsh.trans <| by
                have hmul := mul_le_mul_of_nonneg_left hsz (by linarith : 0 ≤ 1 - δ_s)
                linarith [show (1 - δ_s) * ((1 - δ_s) ^ ℓ * Fintype.card V) =
                  (1 - δ_s) ^ (ℓ + 1) * Fintype.card V by rw [pow_succ']; ring]⟩)
        exact ⟨hsub, hdisj, hcard, hrem, hQ.elim id fun hsz ↦
          restrictWeight_le_of_card_small hK hw hb hL hsz⟩

/-- **Supersaturated simple hypergraph container theorem**: specialization of
`exists_supersaturated_weightedContainer` to `TauCeti.UniformHypergraph` via `indicatorWeight`. -/
theorem exists_supersaturated_uniformHypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (D : ℕ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → H.edges.Nonempty → H.IsCodegreeBounded K τ →
        ∃ (F : Finset V → Fin (D + 1) → Finset V)
          (Cmap : (Fin (D + 1) → Finset V) → Finset V),
          ∀ I : Finset V,
            (#(H.induce I).edges : ℝ) ≤ δ * τ ^ r * (#H.edges : ℝ) →
            (∀ j : Fin (D + 1), F I j ⊆ I) ∧
            Pairwise (fun i j ↦ Disjoint (F I i) (F I j)) ∧
            (∀ j : Fin (D + 1), (#(F I j) : ℝ) ≤ C * τ * (Fintype.card V : ℝ)) ∧
            I \ univ.biUnion (F I) ⊆ Cmap (F I) ∧
            (#(H.induce (Cmap (F I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  obtain ⟨D, C, δ, hC, hδ, hcont⟩ := exists_supersaturated_weightedContainer.{u} hr hK hε0 hε1
  refine ⟨D, C, δ, hC, hδ, fun {V} _ _ H τ hτ hne hb ↦ ?_⟩
  obtain ⟨F, Cmap, hFC⟩ := hcont (indicatorWeight H) hτ
    (by rw [totalWeight_indicatorWeight]; exact card_pos.mpr hne)
    (isWeightBounded_indicatorWeight hb)
  refine ⟨F, Cmap, fun I hI ↦ ?_⟩
  have hI' : (totalWeight (restrictWeight (indicatorWeight H) I) : ℝ) ≤
      δ * τ ^ r * (totalWeight (indicatorWeight H) : ℝ) := by
    simpa only [totalWeight_restrictWeight_indicatorWeight, totalWeight_indicatorWeight] using hI
  obtain ⟨h1, h2, h3, h4, h5⟩ := hFC I hI'
  exact ⟨h1, h2, h3, h4, by
    simpa only [totalWeight_restrictWeight_indicatorWeight, totalWeight_indicatorWeight] using h5⟩

end

end PaperLib.UniformHypergraph
