module

public import PaperLib.Combinatorics.HypergraphRegularity.WeightedHypergraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Balogh–Morris–Samotij Weighted Scythe Algorithm

Implements the weighted scythe algorithm (`2 ≤ r`) and proves `scythe_single_run`.
-/

open Finset

namespace TauCeti.UniformHypergraph

private structure Cfg where
  r : ℕ
  cap : ℕ → ℕ
  eT : ℕ
  aT : ℕ

section ScytheAlgorithm

variable {V : Type*}

private lemma unif_of_le {r : ℕ} {w' w : Finset V → ℕ}
    (h : ∀ e, w' e ≤ w e) (hw : IsUniformWeight r w) : IsUniformWeight r w' :=
  isUniformWeight_iff.mpr fun e he ↦ hw.card_eq (lt_of_lt_of_le he (h e))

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

section WithCfg

variable (c : Cfg)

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

private def addL (v : V) (w : Finset V → ℕ)
    (es : List (Finset V)) (a : Finset V → ℕ) : Finset V → ℕ :=
  es.foldl (step c v w) a

private lemma addL_spec (hr : 2 ≤ c.r) (v : V) {w : Finset V → ℕ}
    (hw : IsUniformWeight c.r w) {I : Finset V} (hvI : v ∈ I) (hwI : IsWeightIndep w I) :
    ∀ (es : List (Finset V)) (a : Finset V → ℕ),
      IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) →
      IsWeightIndep a I → es.Nodup →
      let a' := addL c v w es a
      (∀ g, a g ≤ a' g) ∧ IsUniformWeight (c.r - 1) a' ∧
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a' T ≤ c.cap #T) ∧
      IsWeightIndep a' I ∧
      totalWeight a' ≤ totalWeight a + (es.map fun e ↦ if v ∈ e then w e else 0).sum ∧
      (es.map fun e ↦ if v ∈ e then w e else 0).sum ≤
        (totalWeight a' - totalWeight a) +
          ∑ e ∈ es.toFinset.filter
            (fun e ↦ v ∈ e ∧ ∃ T ⊆ e.erase v, isSat c a' T), w e
  | [], _, haU, haC, haI, _ => ⟨fun _ ↦ le_rfl, haU, haC, haI, by simp [addL], by simp⟩
  | e :: es, a, haU, haC, haI, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    set a1 := step c v w a e; set aE := addL c v w es a1
    have hpos : ∀ {g}, 0 < a1 g → 0 < a g ∨ g = e.erase v ∧ v ∈ e ∧ 0 < w e := by
      intro g hg; dsimp only [a1, step, delta] at hg
      split_ifs at hg with h1 h2
      · by_cases hwe : 0 < w e
        · exact Or.inr ⟨h1, h2, hwe⟩
        · rw [show w e = 0 by omega, Nat.zero_min, add_zero] at hg; exact Or.inl hg
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
    have ha1U : IsUniformWeight (c.r - 1) a1 :=
      isUniformWeight_iff.mpr fun _ hg ↦ (hpos hg).elim haU.card_eq
        fun ⟨h1, h2, h3⟩ ↦ by rw [h1, card_erase_of_mem h2, hw.card_eq h3]
    have ha1C : ∀ T, 1 ≤ #T → #T ≤ c.r - 1 →
        weightCodegree a1 T ≤ c.cap #T := fun T h1 h2 ↦ by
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
    have ha1I : IsWeightIndep a1 I :=
      isWeightIndep_iff.mpr fun _ hg hs ↦ (hpos hg).elim (fun h ↦ haI.not_subset h hs)
        fun ⟨h1, h2, h3⟩ ↦ hwI.not_subset h3
          (by rw [← insert_erase h2]; exact insert_subset hvI (h1 ▸ hs))
    obtain ⟨hge, hU, hC, hI, htw, hacc⟩ :=
      addL_spec hr v hw hvI hwI es a1 ha1U ha1C ha1I hnd'
    have htw1 : totalWeight a1 = totalWeight a + delta c v w a e := step_tw c v w a e
    have hdl : delta c v w a e ≤ if v ∈ e then w e else 0 := by
      dsimp only [delta]; split_ifs; exacts [min_le_left _ _, le_rfl]
    let P (x : Finset V) := v ∈ x ∧ ∃ T ⊆ x.erase v, isSat c aE T
    change totalWeight aE ≤ _ at htw
    change _ ≤ (totalWeight aE - totalWeight a1) + ∑ x ∈ es.toFinset.filter P, w x at hacc
    have hsub : es.toFinset.filter P ⊆ (e :: es).toFinset.filter P := fun x hx ↦
      mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem e
        (List.mem_toFinset.mp (mem_filter.mp hx).1)), (mem_filter.mp hx).2⟩
    have : totalWeight a ≤ totalWeight a1 := totalWeight_le_of_le fun _ ↦ Nat.le_add_right _ _
    have : totalWeight a1 ≤ totalWeight aE := totalWeight_le_of_le hge
    have := sum_le_sum_of_subset (f := w) hsub
    refine ⟨fun g ↦ (Nat.le_add_right _ _).trans (hge g), hU, hC, hI, ?_, ?_⟩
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
          obtain ⟨T, hTm, hTeq⟩ :=
            exists_mem_eq_inf' hne fun S ↦ c.cap #S - weightCodegree a S
          obtain ⟨hTp, hT1⟩ := mem_filter.mp hTm
          have hTf : T ⊆ e.erase v := mem_powerset.mp hTp
          have hTr : #T ≤ c.r - 1 :=
            (card_le_card hTf).trans_eq (by rw [card_erase_of_mem hve, hw.card_eq hwe])
          have hTs : isSat c a1 T := ⟨hT1, hTr, by
            have hde : delta c v w a e = min (w e) (room c a (e.erase v)) := by simp [delta, hve]
            have hrm : room c a (e.erase v) = c.cap #T - weightCodegree a T := by
              dsimp only [room]; simp only [hne, ↓reduceDIte, hTeq]
            rw [step_codeg]; simp only [hTf, ↓reduceIte, hde, hrm]
            have := haC T hT1 hTr; omega⟩
          have := (sum_insert (f := w) (a := e) fun h ↦
            hnot (List.mem_toFinset.mp (mem_filter.mp h).1)).symm.trans_le
            (sum_le_sum_of_subset (insert_subset
              (mem_filter.mpr ⟨List.mem_toFinset.mpr List.mem_cons_self, hve, T, hTf,
                isSat_mono c hge hTs⟩) hsub))
          omega
      · simp only [hve, ↓reduceIte, zero_add]; omega

private def zVS (v : V) (a w : Finset V → ℕ) : Finset V → ℕ :=
  fun e ↦ if v ∈ e ∨ ∃ T ∈ e.powerset, isSat c a T then 0 else w e

private lemma zVS_le (v : V) (a w : Finset V → ℕ) (e : Finset V) :
    zVS c v a w e ≤ w e := by dsimp only [zVS]; split_ifs <;> omega

private lemma zVS_deg0 (v : V) (a w : Finset V → ℕ) :
    weightCodegree (zVS c v a w) {v} = 0 :=
  deg_zero_of fun _ h ↦ by simp [zVS, h]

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
        totalWeight (run c S fuel w a W).1 ≤ c.eT ∨
          c.aT ≤ totalWeight (run c S fuel w a W).2.1)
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
      obtain ⟨h2n, h2a, h2r, h2t⟩ :=
        run_props hr fuel _ a (insert (maxV w) W) (unif_of_le hle2 hw)
      refine ⟨fun S u hu ↦ ?_, fun S₁ S₂ hS ↦ ?_, fun S ↦ ?_, fun S hc ↦ ?_⟩
      · simp only [run, hstop, ↓reduceIte]; split_ifs
        · intro hm; rcases mem_insert.mp hm with rfl | ht
          · omega
          · exact h1n S u (Nat.le_zero.mp ((weightCodegree_le_of_le hle1 {u}).trans_eq hu)) ht
        · exact h2n S u (Nat.le_zero.mp ((weightCodegree_le_of_le hle2 {u}).trans_eq hu))
      · simp only [run, hstop, ↓reduceIte]
        by_cases hv : maxV w ∈ S₁
        · simp only [hv, (hS _ hvpos).mp hv, ↓reduceIte]
          rw [h1a S₁ S₂ fun u hu ↦
            hS u (lt_of_lt_of_le hu (weightCodegree_le_of_le hle1 {u}))]
        · simp only [hv, mt (hS _ hvpos).mpr hv, ↓reduceIte]
          exact h2a S₁ S₂ fun u hu ↦
            hS u (lt_of_lt_of_le hu (weightCodegree_le_of_le hle2 {u}))
      · simp only [run, hstop, ↓reduceIte]
        by_cases hv : maxV w ∈ S
        · simp only [hv, ↓reduceIte, mem_insert_self]
          rw [h1a _ (run c S fuel (zVS c (maxV w) a' w) a' W).2.2.2
            fun u hu ↦ by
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
  IsWeightIndep res.2.1 I ∧ Disjoint res.2.2.1 I ∧ res.2.2.2 ⊆ I ∧
  (totalWeight a < c.aT → totalWeight res.2.1 ≤ c.aT + mc w₀ 1) ∧
  #res.2.2.2 * (c.r * (c.eT + 1)) ≤ Fintype.card V *
    ((totalWeight res.2.1 - totalWeight a) + ∑ T ∈ newSat c a res.2.1, mc w₀ (#T + 1)) ∧
  ∑ e ∈ remE res.2.2.1, (w e - res.1 e) ≤ (totalWeight res.2.1 - totalWeight a) +
    ∑ T ∈ newSat c a res.2.1, (mc w₀ (#T + 1) + mc w₀ #T)

private lemma run_inv [Nonempty V] (hr : 2 ≤ c.r)
    {w₀ : Finset V → ℕ} (hw₀U : IsUniformWeight c.r w₀)
    {I : Finset V} (hIw₀ : IsWeightIndep w₀ I) :
    ∀ (fuel : ℕ) (w a : Finset V → ℕ) (W : Finset V),
      (∀ e, w e ≤ w₀ e) → IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) →
      (∀ e, 0 < w e → ∀ T ⊆ e, ¬ isSat c a T) → IsWeightIndep a I → Disjoint W I →
      Inv c w₀ I w a W (run c I fuel w a W) := by
  have hbase : ∀ w a W, IsUniformWeight (c.r - 1) a →
      (∀ T, 1 ≤ #T → #T ≤ c.r - 1 → weightCodegree a T ≤ c.cap #T) →
      IsWeightIndep a I → Disjoint W I → Inv c w₀ I w a W (w, a, W, ∅) := by
    intro w a W haU haC haI hWI
    simp only [Inv, newSat, card_empty, zero_mul, Nat.sub_self, sum_const_zero,
      not_and_self, filter_false, sum_empty, add_zero, mul_zero]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, Subset.rfl, haU, haC, haI, hWI, empty_subset I,
      fun h ↦ by omega, le_rfl, le_rfl⟩
  intro fuel; induction fuel with
  | zero => intro w a W _ haU haC _ haI hWI; exact hbase w a W haU haC haI hWI
  | succ fuel ih =>
    intro w a W hwle haU haC hnosat haI hWI
    have hwU := unif_of_le hwle hw₀U
    have hwI : IsWeightIndep w I := isWeightIndep_iff.mpr fun e he hs ↦
      hIw₀.not_subset (lt_of_lt_of_le he (hwle e)) hs
    simp only [run]; split_ifs with hstop hvI
    · exact hbase w a W haU haC haI hWI
    · push Not at hstop; rcases hstop with ⟨hwgt, halt⟩
      set v := maxV w; set es := (univ : Finset (Finset V)).toList
      set a' := addL c v w es a; set w' := zVS c v a' w
      have hw'_w : ∀ e, w' e ≤ w e := zVS_le c v a' w
      obtain ⟨ha_a', ha'U, ha'C, ha'I, hle, hacc⟩ :=
        addL_spec c hr v hwU hvI hwI es a haU haC haI (nodup_toList _)
      have hnosat' : ∀ e, 0 < w' e → ∀ T ⊆ e, ¬ isSat c a' T := fun e he T hTe hs ↦ by
        simp only [w', zVS, show v ∈ e ∨ ∃ S ∈ e.powerset, isSat c a' S from
          Or.inr ⟨T, mem_powerset.mpr hTe, hs⟩, ↓reduceIte] at he; omega
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        ih w' a' W (fun e ↦ (hw'_w e).trans (hwle e)) ha'U ha'C hnosat' ha'I hWI
      set res := run c I fuel w' a' W
      have hv_not := (run_props c (by omega) fuel w' a' W (unif_of_le hw'_w hwU)).1 I v
        (zVS_deg0 c v a' w)
      have hS_disj : Disjoint (newSat c a a') (newSat c a' res.2.1) :=
        disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.2
      have hS_union : newSat c a a' ∪ newSat c a' res.2.1 = newSat c a res.2.1 := by
        ext T; simp only [newSat, mem_union, mem_filter, mem_univ, true_and]
        have := isSat_mono c ha_a' (T := T); have := isSat_mono c h2 (T := T); tauto
      have hsum_v : (es.map fun e ↦ if v ∈ e then w e else 0).sum = weightCodegree w {v} := by
        refine (List.sum_toFinset (fun e ↦ if v ∈ e then w e else 0)
          (nodup_toList univ)).symm.trans ?_
        rw [weightCodegree_def, sum_filter,
          show (univ : Finset (Finset V)).toList.toFinset = univ by ext; simp]
        exact sum_congr rfl fun _ _ ↦ by simp only [singleton_subset_iff]
      have hdeg : weightCodegree w {v} ≤
          (totalWeight a' - totalWeight a) + ∑ T ∈ newSat c a a', mc w₀ (#T + 1) := by
        rw [← hsum_v]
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
      have : totalWeight a ≤ totalWeight a' := totalWeight_le_of_le ha_a'
      have : totalWeight a' ≤ totalWeight res.2.1 := totalWeight_le_of_le h2
      refine ⟨fun e ↦ (h1 e).trans (hw'_w e), fun g ↦ (ha_a' g).trans (h2 g),
        h3, h4, h5, h6, h7, insert_subset hvI h8, ?_, ?_, ?_⟩
      · intro _
        by_cases ha'lt : totalWeight a' < c.aT
        · exact h9 ha'lt
        · have heq : res.2.1 = a' := by
            cases fuel with | zero => rfl | succ _ => simp [res, run, not_lt.mp ha'lt]
          have : totalWeight a' ≤ totalWeight a + weightCodegree w {v} := by
            simpa only [hsum_v] using hle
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
              by_contra hs
              simp only [w', zVS, hve, hs, or_self, ↓reduceIte, Nat.sub_self,
                lt_self_iff_false] at hp
            obtain ⟨T, hTp, hTs⟩ := hs
            exact ⟨(Nat.sub_le _ _).trans (hwle e), T,
              mem_filter.mpr ⟨mem_univ _, hnosat e (by omega) T (mem_powerset.mp hTp), hTs⟩,
              mem_powerset.mp hTp⟩
        have hsp : ∑ e ∈ remE res.2.2.1, (w e - res.1 e) =
            ∑ e ∈ remE res.2.2.1, (w e - w' e) +
              ∑ e ∈ remE res.2.2.1, (w' e - res.1 e) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun e _ ↦ by have := h1 e; have := hw'_w e; omega
        dsimp only; rw [hsp, ← hS_union, sum_union hS_disj, sum_add_distrib]; omega
    · set v := maxV w; set w' := zV v w; have hw'_w := zV_le v w
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        ih w' a (insert v W) (fun e ↦ (hw'_w e).trans (hwle e)) haU haC
          (fun e he T hTe ↦ hnosat e (lt_of_lt_of_le he (hw'_w e)) T hTe) haI
          (disjoint_insert_left.mpr ⟨hvI, hWI⟩)
      exact ⟨fun e ↦ (h1 e).trans (hw'_w e), h2, (subset_insert v W).trans h3, h4, h5, h6, h7,
        h8, h9, h10, (sum_congr rfl fun e he ↦ by
          have hve : v ∉ e := fun h ↦
            (mem_sdiff.mp ((mem_filter.mp he).2 h)).2 (h3 (mem_insert_self v W))
          simp [w', zV, hve]).trans_le h11⟩

end WithCfg

public section

/-- Single-run Balogh–Morris–Samotij weighted scythe dichotomy (`2 ≤ r`). -/
theorem scythe_single_run {r : ℕ} (hr : 2 ≤ r) {w₀ : Finset V → ℕ} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hw₀ : 0 < totalWeight w₀) (hbdd : IsWeightBounded r w₀ K τ)
    (hτsmall : τ < 1 / (16 * (1 + 2 * K * max 1 K))) :
    let B₀ : ℝ := 1 + 2 * K * max 1 K
    let M₀ : ℝ := 16 * (2 : ℝ) ^ r * K * B₀
    ∃ (S_map : Finset V → Finset V) (a_map : Finset V → (Finset V → ℕ))
      (W_map : Finset V → Finset V),
      ∀ I : Finset V, IsWeightIndep w₀ I →
        S_map I ⊆ I ∧
        (#(S_map I) : ℝ) ≤ (4 * B₀ / (r : ℝ)) * τ * (Fintype.card V : ℝ) ∧
        Disjoint (W_map (S_map I)) I ∧
        IsWeightIndep (a_map (S_map I)) I ∧
        ((#(univ \ W_map (S_map I)) : ℝ) ≤ (1 - 1 / (4 * K)) * (Fintype.card V : ℝ) ∨
          (0 < totalWeight (a_map (S_map I)) ∧
            IsWeightBounded (r - 1) (a_map (S_map I)) M₀ τ)) := by
  intro B₀ M₀
  have hN : 0 < Fintype.card V :=
    card_pos_of_totalWeight_pos (by omega) hbdd.isUniformWeight hw₀
  have hNE : Nonempty V := Fintype.card_pos_iff.mp hN
  have hNpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hN
  have hEpos : (0 : ℝ) < totalWeight w₀ := Nat.cast_pos.mpr hw₀
  have hB₀1 : (1 : ℝ) ≤ B₀ := by
    have : 0 ≤ 2 * K * max 1 K := by positivity
    dsimp only [B₀]; linarith
  let α : ℝ := 16 * (2 : ℝ) ^ r * B₀
  have hα16 : (16 : ℝ) ≤ α := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num); dsimp only [α]; nlinarith
  let wt (j : ℕ) : ℝ := K * τ ^ j * (totalWeight w₀ : ℝ) / (Fintype.card V : ℝ)
  have hD : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ r →
      (mc w₀ ℓ : ℝ) ≤ wt (ℓ - 1) := fun ℓ h1 h2 ↦ by
    rcases ((univ : Finset V).powersetCard ℓ).eq_empty_or_nonempty with h | h
    · simp only [mc, h, sup_empty, bot_eq_zero, Nat.cast_zero]; positivity
    · obtain ⟨T, hT, hTeq⟩ := exists_mem_eq_sup _ h (weightCodegree w₀)
      dsimp only [mc]; rw [hTeq]
      exact (le_div_iff₀ hNpos).mpr (hbdd.codegree_le h1 h2 (mem_powersetCard.mp hT).2)
  let c : Cfg :=
    ⟨r, fun j ↦ ⌊α * wt j⌋₊, totalWeight w₀ / 2, ⌈τ * totalWeight w₀⌉₊⟩
  let go S := run c S (Fintype.card V) w₀ (fun _ ↦ 0) ∅
  refine ⟨fun I ↦ (go I).2.2.2, fun S ↦ (go S).2.1, fun S ↦ (go S).2.2.1,
    fun I hIw₀ ↦ ?_⟩
  have hcap_lb : ∀ j, 1 ≤ j → j ≤ r - 1 →
      (1 / 2 : ℝ) * (α * wt j) ≤ c.cap j := fun j h1 h2 ↦ by
    have : (1 : ℝ) ≤ wt j :=
      (one_le_div hNpos).mpr (card_le_K_mul_tau_pow_totalWeight h1 h2 hw₀ hbdd)
    have := Nat.sub_one_lt_floor (α * wt j)
    change _ ≤ (⌊α * wt j⌋₊ : ℝ); nlinarith
  have hnosat0 : ∀ T : Finset V, ¬ isSat c (fun _ ↦ 0) T := by
    rintro T ⟨hT1, hTr, hcd⟩
    have h0 : (0 : ℝ) < (1 / 2 : ℝ) * (α * wt #T) := by positivity
    have : 0 < c.cap #T := Nat.cast_pos.mp (h0.trans_le (hcap_lb #T hT1 hTr))
    rw [weightCodegree_zero] at hcd; omega
  obtain ⟨-, -, hrep, htrm⟩ :=
    run_props c (by dsimp [c]; omega) (Fintype.card V) w₀ (fun _ ↦ 0) ∅ hbdd.isUniformWeight
  have hreplay := hrep I; have hterm := htrm I ((card_le_univ _).trans_eq card_univ)
  obtain ⟨hw_le, -, -, ha_unif, ha_cap, ha_ind, hW_disj, hS_sub, ha_ub, hS_inv, hloss_inv⟩ :=
    run_inv c hr hbdd.isUniformWeight hIw₀ (Fintype.card V) w₀ (fun _ ↦ 0) ∅
      (fun _ ↦ le_rfl) (isUniformWeight_zero _) (fun _ _ _ ↦ by simp)
      (fun _ _ T _ ↦ hnosat0 T) (isWeightIndep_zero I) (disjoint_empty_left I)
  set res := run c I (Fintype.card V) w₀ (fun _ ↦ 0) ∅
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
    have h1 : (1 / 2 : ℝ) * α * ∑ T ∈ Sat, wt #T ≤
        ∑ T ∈ Sat, (weightCodegree res.2.1 T : ℝ) := by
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
    have h2 : ∑ T ∈ Sat, (weightCodegree res.2.1 T : ℝ) ≤
        (2 : ℝ) ^ r * totalWeight res.2.1 := by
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
      have := Nat.mul_le_mul_left 2 hS_inv
      dsimp only [c] at *
      linarith [show #res.2.2.2 * r * (2 * (totalWeight w₀ / 2 + 1)) =
        2 * (#res.2.2.2 * (r * (totalWeight w₀ / 2 + 1))) by ring] :
      #res.2.2.2 * r * totalWeight w₀ ≤
        2 * Fintype.card V * (totalWeight res.2.1 + ∑ T ∈ Sat, mc w₀ (#T + 1)))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at h1
    have : 1 / (8 * B₀) ≤ (1 : ℝ) := (div_le_one (by positivity)).mpr (by linarith)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hsum : (totalWeight res.2.1 : ℝ) + ((∑ T ∈ Sat, mc w₀ (#T + 1) : ℕ) : ℝ) ≤
        2 * B₀ * τ * totalWeight w₀ := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (totalWeight res.2.1)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hrpos]
    exact le_of_mul_le_mul_right (by nlinarith : (#res.2.2.2 : ℝ) * r * totalWeight w₀ ≤
      4 * B₀ * τ * Fintype.card V * totalWeight w₀) hEpos
  dsimp only [go]; rw [hreplay]
  refine ⟨hS_sub, hS_card, hW_disj, ha_ind, ?_⟩
  by_cases ha_ge : c.aT ≤ totalWeight res.2.1
  · right
    refine ⟨lt_of_lt_of_le haT_pos ha_ge,
      isWeightBounded_iff.mpr ⟨ha_unif, fun ℓ h1 h2 T hT ↦ ?_⟩⟩
    have hm : (weightCodegree res.2.1 T : ℝ) ≤
        M₀ * τ ^ ℓ * totalWeight w₀ / Fintype.card V :=
      (Nat.cast_le.mpr (hT ▸ ha_cap T (by omega) (by dsimp [c]; omega))).trans <|
        (Nat.floor_le (mul_nonneg (by linarith) (by dsimp [wt]; positivity))).trans_eq
          (by dsimp only [α, M₀, wt]; ring)
    have hτE : τ * totalWeight w₀ ≤ totalWeight res.2.1 := Nat.le_of_ceil_le ha_ge
    have heq : M₀ * τ ^ ℓ * totalWeight w₀ =
        M₀ * τ ^ (ℓ - 1) * (τ * totalWeight w₀) := by
      rw [show τ ^ ℓ = τ ^ (ℓ - 1) * τ by rw [← pow_succ, Nat.sub_add_cancel h1]]; ring
    exact (heq ▸ (le_div_iff₀ hNpos).mp hm).trans
      (mul_le_mul_of_nonneg_left hτE (by positivity))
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
        (sum_le_card_nsmul _ _ _ fun v _ ↦ le_mc w₀ (card_singleton v)).trans_eq
          (smul_eq_mul _ _)
      omega
    have htr := Nat.cast_le (α := ℝ).mpr htot
    simp only [Nat.cast_add, Nat.cast_mul] at htr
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

end ScytheAlgorithm

end TauCeti.UniformHypergraph
