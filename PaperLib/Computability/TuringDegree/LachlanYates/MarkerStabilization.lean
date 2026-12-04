module

public import PaperLib.Computability.TuringDegree.LachlanYates.MaximalMachine

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Marker Stabilization, $A$-Maximality, and Global $r$-State Ceiling

This module proves the marker convergence, $A$-maximality, and global $r$-state ceiling theorems
for the priority-tree machine defined in
`PaperLib.Computability.TuringDegree.LachlanYates.MaximalMachine`:

1. **Finite marker stabilization and co-infinitude**: By strong induction on marker index `K`,
   graded `(k + 1)`-state potentials bound promotions at `k`, so all complement markers
   `m_k^s → finalMarkerM A k` and `n_k^s → finalMarkerN A k` stabilize in finitely many stages and
   enumerate `(mSet A)ᶜ` and `(nSet A)ᶜ`.
2. **True path and $A$-maximality**: Outcome bounds yield a unique infinite true path
   `lachlanTruePath A`, along which left-injury thresholds `tInit` stabilize and limiting
   `(e + 1)`-states become non-increasing and hence eventually constant on complements, proving
   `(mSet A).IsMaximalIn A` and `(nSet A).IsMaximalIn A`.
3. **Global $r$-state ceiling**: Using least-`j` witness selection in `findTargetJ`, once markers up
   to `I_base ≥ max r (finalTInit A r)` and `rState` at the `I_base`-th marker have stabilized, no
   active complement element above that marker ever exceeds its limiting `r`-state at any stage.

## Main declarations

- `TuringDegree.LachlanYates.actsAtMost`, `TuringDegree.LachlanYates.exists_stage_no_actsAtMost`,
  `TuringDegree.LachlanYates.finalMarkerM`, `TuringDegree.LachlanYates.finalMarkerN`,
  `TuringDegree.LachlanYates.infinite_compl_mSet`, `TuringDegree.LachlanYates.infinite_compl_nSet`.
- `TuringDegree.LachlanYates.lachlanTruePath`, `TuringDegree.LachlanYates.finalTInit`,
  `TuringDegree.LachlanYates.limRState`, `TuringDegree.LachlanYates.isMaximalIn_mSet`,
  `TuringDegree.LachlanYates.isMaximalIn_nSet`.
- `TuringDegree.LachlanYates.exists_tail_const_limRState_m`,
  `TuringDegree.LachlanYates.exists_tail_const_limRState_n`,
  `TuringDegree.LachlanYates.rState_mBits_le_of_gt`,
  `TuringDegree.LachlanYates.rState_nBits_le_of_gt`.
-/

@[expose] public section

open scoped Computability
open Encodable Denumerable Set TauCeti.Oracle.Single PaperLib.Priority

namespace TuringDegree.LachlanYates

/-! ### Bounded monotone and antitone stabilization helpers -/

private theorem exists_const_of_monotone_bdd_aux :
    ∀ rem : ℕ, ∀ {f : ℕ → ℕ} {s₀ B : ℕ},
      B - f s₀ ≤ rem →
      (∀ s ≥ s₀, f s ≤ f (s + 1)) →
      (∀ s ≥ s₀, f s ≤ B) →
      ∃ s₁ ≥ s₀, ∀ s ≥ s₁, f s = f s₁
  | 0, f, s₀, B, hrem, hmono, hbdd => by
    refine ⟨s₀, le_rfl, fun s hs ↦ ?_⟩
    have hge : f s₀ ≤ f s := by
      induction s, hs using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => exact ih.trans (hmono t ht)
    have hle := hbdd s hs
    have h0 := hbdd s₀ le_rfl
    omega
  | rem + 1, f, s₀, B, hrem, hmono, hbdd => by
    by_cases hall : ∀ s ≥ s₀, f s = f s₀
    · exact ⟨s₀, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨s', hs', hne⟩ := hall
      have hge_all : ∀ u ≥ s₀, f s₀ ≤ f u := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => exact le_rfl
        | succ t ht ih => exact ih.trans (hmono t ht)
      have hlt : f s₀ < f s' := lt_of_le_of_ne (hge_all s' hs') (Ne.symm hne)
      have hs'B : f s' ≤ B := hbdd s' hs'
      obtain ⟨s₁, hs₁, hconst⟩ := exists_const_of_monotone_bdd_aux rem
        (s₀ := s') (B := B) (by omega)
        (fun s hs ↦ hmono s (hs'.trans hs))
        (fun s hs ↦ hbdd s (hs'.trans hs))
      exact ⟨s₁, hs'.trans hs₁, hconst⟩

private theorem exists_const_of_monotone_bdd {f : ℕ → ℕ} {s₀ B : ℕ}
    (hmono : ∀ s ≥ s₀, f s ≤ f (s + 1)) (hbdd : ∀ s ≥ s₀, f s ≤ B) :
    ∃ s₁ ≥ s₀, ∀ s ≥ s₁, f s = f s₁ :=
  exists_const_of_monotone_bdd_aux (B - f s₀) le_rfl hmono hbdd

private theorem exists_const_of_antitone_from {g : ℕ → ℕ} {I₀ : ℕ}
    (hanti : ∀ k ≥ I₀, g (k + 1) ≤ g k) :
    ∃ I₁ ≥ I₀, (∀ k ≥ I₁, g k = g I₁) ∧ (∀ k ≥ I₀, g I₁ ≤ g k) := by
  let B := g I₀
  have hleB : ∀ k ≥ I₀, g k ≤ B := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (hanti k hk).trans ih
  let f : ℕ → ℕ := fun k ↦ B - g k
  have hf_mono : ∀ k ≥ I₀, f k ≤ f (k + 1) := by
    intro k hk
    have h1 := hanti k hk
    have h2 := hleB k hk
    dsimp only [f]
    omega
  have hf_bdd : ∀ k ≥ I₀, f k ≤ B := fun k _ ↦ Nat.sub_le B (g k)
  obtain ⟨I₁, hI₁, hconst⟩ := exists_const_of_monotone_bdd hf_mono hf_bdd
  have hg_eq : ∀ k ≥ I₁, g k = g I₁ := by
    intro k hk
    have hfeq := hconst k hk
    have h1 := hleB k (hI₁.trans hk)
    have h2 := hleB I₁ hI₁
    dsimp only [f] at hfeq
    omega
  have hanti_le : ∀ a b, I₀ ≤ a → a ≤ b → g b ≤ g a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hanti m (ha.trans hm)).trans ih
  refine ⟨I₁, hI₁, hg_eq, fun k hk ↦ ?_⟩
  rcases le_or_gt I₁ k with hge | hlt
  · exact (hg_eq k hge).ge
  · exact hanti_le k I₁ hk hlt.le

/-! ### Stage promotion index and finite marker stabilization -/

/-- Selected promotion marker index at stage `s` along `state A`. -/
noncomputable def promoK (A : Set ℕ) (s : ℕ) : ℕ :=
  findPromoK (aMask A s) (state A s) s (accPath A s)

/-- Predicate stating that stage `s` promotes some marker index `k ≤ K`. -/
def actsAtMost (A : Set ℕ) (K s : ℕ) : Prop :=
  promoK A s < s ∧ promoK A s ≤ K

/-- Stage `0` never promotes any marker index. -/
@[simp] theorem not_actsAtMost_zero (A : Set ℕ) (K : ℕ) : ¬ actsAtMost A K 0 := by
  rintro ⟨h, _⟩
  exact Nat.not_lt_zero _ h

private theorem step_mBits_nBits_cases (A : Set ℕ) (s : ℕ) :
    let k := promoK A s
    let st := state A s
    let δ := accPath A s
    if k < s then
      let eM := findPromoE (aMask A s) (pastPaths st) δ (mBits st) s k
      if eM ≤ k then
        let jM := findTargetJ (aMask A s) (mBits st) s k eM
        mBits (state A (s + 1)) =
            dumpRange (mBits st) (marker (mBits st) k) (marker (mBits st) jM) ∧
          nBits (state A (s + 1)) = nBits st
      else
        let eN := findPromoE (aMask A s) (pastPaths st) δ (nBits st) s k
        let jN := findTargetJ (aMask A s) (nBits st) s k eN
        mBits (state A (s + 1)) = mBits st ∧
          nBits (state A (s + 1)) =
            dumpRange (nBits st) (marker (nBits st) k) (marker (nBits st) jN)
    else
      mBits (state A (s + 1)) = mBits st ∧ nBits (state A (s + 1)) = nBits st := by
  dsimp only [promoK]
  rw [state_succ, step_def, ← accPathOf_state_eq A s]
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Promotion parameter validity when `findPromoE` succeeds on `mBits`. -/
theorem promo_params_valid_m {A : Set ℕ} {s k eM : ℕ}
    (heM : eM = findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s k)
    (hle : eM ≤ k) :
    let st := state A s
    let jM := findTargetJ (aMask A s) (mBits st) s k eM
    eM < s ∧ tInit (pastPaths st) ((accPath A s).take (eM + 1)) ≤ marker (mBits st) k ∧
      jM < s ∧ k < jM ∧ marker (mBits st) jM < s ∧
      rState (aMask A s) (eM + 1) s (marker (mBits st) k) <
        rState (aMask A s) (eM + 1) s (marker (mBits st) jM) := by
  have hlt_k1 : findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s k < k + 1 := by omega
  have hspecE := firstTrue_spec hlt_k1
  rw [findPromoE_def] at heM
  rw [← heM] at hspecE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspecE
  rcases hspecE with ⟨⟨hes, hti⟩, hj_lt⟩
  have hspecJ := firstTrue_spec hj_lt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspecJ
  exact ⟨hes, hti, hj_lt, hspecJ.1.1, hspecJ.1.2, hspecJ.2⟩

/-- Promotion parameter validity when `findPromoE` succeeds on `nBits`. -/
theorem promo_params_valid_n {A : Set ℕ} {s k eN : ℕ}
    (heN : eN = findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (nBits (state A s)) s k)
    (hle : eN ≤ k) :
    let st := state A s
    let jN := findTargetJ (aMask A s) (nBits st) s k eN
    eN < s ∧ tInit (pastPaths st) ((accPath A s).take (eN + 1)) ≤ marker (nBits st) k ∧
      jN < s ∧ k < jN ∧ marker (nBits st) jN < s ∧
      rState (aMask A s) (eN + 1) s (marker (nBits st) k) <
        rState (aMask A s) (eN + 1) s (marker (nBits st) jN) := by
  have hlt_k1 : findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (nBits (state A s)) s k < k + 1 := by omega
  have hspecE := firstTrue_spec hlt_k1
  rw [findPromoE_def] at heN
  rw [← heN] at hspecE
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspecE
  rcases hspecE with ⟨⟨hes, hti⟩, hj_lt⟩
  have hspecJ := firstTrue_spec hj_lt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspecJ
  exact ⟨hes, hti, hj_lt, hspecJ.1.1, hspecJ.1.2, hspecJ.2⟩

/-- When `¬ actsAtMost A K s`, all markers `i ≤ K` and bits up to the `K`-th marker on `M` and `N`
remain unchanged from stage `s` to `s + 1`. -/
theorem step_preserves_below_of_not_actsAtMost {A : Set ℕ} {K s : ℕ}
    (hnot : ¬ actsAtMost A K s) :
    (∀ i ≤ K, marker (mBits (state A (s + 1))) i = marker (mBits (state A s)) i) ∧
    (∀ i ≤ K, marker (nBits (state A (s + 1))) i = marker (nBits (state A s)) i) ∧
    (∀ z ≤ marker (mBits (state A s)) K,
      (mBits (state A (s + 1))).testBit z = (mBits (state A s)).testBit z) ∧
    (∀ z ≤ marker (nBits (state A s)) K,
      (nBits (state A (s + 1))).testBit z = (nBits (state A s)).testBit z) := by
  have hcases := step_mBits_nBits_cases A s
  dsimp only at hcases
  by_cases hks : promoK A s < s
  · rw [ite_eq_left hks] at hcases
    have hgt : K < promoK A s := by
      rw [actsAtMost] at hnot
      omega
    have hspecK := firstTrue_spec hks
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hspecK
    let eM := findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s (promoK A s)
    by_cases heM : eM ≤ promoK A s
    · rw [ite_eq_left heM] at hcases
      obtain ⟨_, _, _, hkj, _, _⟩ := promo_params_valid_m rfl heM
      rcases hcases with ⟨hm', hn'⟩
      refine ⟨fun i hi ↦ ?_, fun i _ ↦ by rw [hn'], fun z hz ↦ ?_, fun z _ ↦ by rw [hn']⟩
      · rw [hm']
        exact marker_dumpRange_of_lt hkj (lt_of_le_of_lt hi hgt)
      · rw [hm', testBit_dumpRange]
        have hlt_mk : z < marker (mBits (state A s)) (promoK A s) :=
          lt_of_le_of_lt hz (strictMono_marker _ hgt)
        let jM := findTargetJ (aMask A s) (mBits (state A s)) s (promoK A s) eM
        have hdec : decide (marker (mBits (state A s)) (promoK A s) ≤ z ∧
            z < marker (mBits (state A s)) jM) = false := decide_eq_false (by omega)
        rw [hdec, Bool.or_false]
    · rw [ite_eq_right heM] at hcases
      let eN := findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
        (nBits (state A s)) s (promoK A s)
      have heN : eN ≤ promoK A s := hspecK.resolve_left heM
      obtain ⟨_, _, _, hkj, _, _⟩ := promo_params_valid_n rfl heN
      rcases hcases with ⟨hm', hn'⟩
      refine ⟨fun i _ ↦ by rw [hm'], fun i hi ↦ ?_, fun z _ ↦ by rw [hm'], fun z hz ↦ ?_⟩
      · rw [hn']
        exact marker_dumpRange_of_lt hkj (lt_of_le_of_lt hi hgt)
      · rw [hn', testBit_dumpRange]
        have hlt_nk : z < marker (nBits (state A s)) (promoK A s) :=
          lt_of_le_of_lt hz (strictMono_marker _ hgt)
        let jN := findTargetJ (aMask A s) (nBits (state A s)) s (promoK A s) eN
        have hdec : decide (marker (nBits (state A s)) (promoK A s) ≤ z ∧
            z < marker (nBits (state A s)) jN) = false := decide_eq_false (by omega)
        rw [hdec, Bool.or_false]
  · rw [ite_eq_right hks] at hcases
    rcases hcases with ⟨hm', hn'⟩
    exact ⟨fun _ _ ↦ by rw [hm'], fun _ _ ↦ by rw [hn'],
      fun _ _ ↦ by rw [hm'], fun _ _ ↦ by rw [hn']⟩

private theorem exists_stage_no_promo_lt (A : Set ℕ) :
    ∀ n : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀, ¬ (promoK A s < s ∧ promoK A s < n)
  | 0 => ⟨0, fun _ _ h ↦ by omega⟩
  | k + 1 => by
    obtain ⟨s₀, hs₀⟩ := exists_stage_no_promo_lt A k
    let pot : ℕ → ℕ := fun s ↦
      rState (aMask A s) (k + 1) s (marker (mBits (state A s)) k) +
        rState (aMask A s) (k + 1) s (marker (nBits (state A s)) k)
    have hbdd : ∀ s ≥ s₀, pot s ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by
      intro s _
      have h1 := rState_lt_two_pow (aMask A s) (k + 1) s (marker (mBits (state A s)) k)
      have h2 := rState_lt_two_pow (aMask A s) (k + 1) s (marker (nBits (state A s)) k)
      dsimp only [pot]
      omega
    have hstep_pot : ∀ s ≥ s₀,
        pot s ≤ pot (s + 1) ∧ (promoK A s < s ∧ promoK A s = k → pot s + 1 ≤ pot (s + 1)) := by
      intro s hs
      by_cases hact : promoK A s < s ∧ promoK A s = k
      · rcases hact with ⟨hks, hkeq⟩
        have hcases := step_mBits_nBits_cases A s
        dsimp only at hcases
        rw [ite_eq_left hks] at hcases
        have hspecK := firstTrue_spec hks
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hspecK
        let eM := findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
          (mBits (state A s)) s (promoK A s)
        by_cases heM : eM ≤ promoK A s
        · rw [ite_eq_left heM] at hcases
          rcases hcases with ⟨hm', hn'⟩
          obtain ⟨_, _, _, hkj, _, hr_lt⟩ := promo_params_valid_m rfl heM
          have hmk_next : marker (mBits (state A (s + 1))) k =
              marker (mBits (state A s))
                (findTargetJ (aMask A s) (mBits (state A s)) s (promoK A s) eM) := by
            rw [hm', ← hkeq]
            simpa using marker_dumpRange_add hkj 0
          have hnk_next : marker (nBits (state A (s + 1))) k = marker (nBits (state A s)) k := by
            rw [hn']
          have hr_k1 : rState (aMask A s) (k + 1) s (marker (mBits (state A s)) k) <
              rState (aMask A s) (k + 1) s (marker (mBits (state A (s + 1))) k) := by
            rw [hmk_next, ← hkeq]
            exact rState_lt_of_le (Nat.succ_le_succ heM) hr_lt
          have hmonoM := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
            (marker (mBits (state A (s + 1))) k)
          have hmonoN := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
            (marker (nBits (state A s)) k)
          dsimp only [pot]
          rw [hnk_next]
          exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [ite_eq_right heM] at hcases
          rcases hcases with ⟨hm', hn'⟩
          let eN := findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
            (nBits (state A s)) s (promoK A s)
          have heN : eN ≤ promoK A s := hspecK.resolve_left heM
          obtain ⟨_, _, _, hkj, _, hr_lt⟩ := promo_params_valid_n rfl heN
          have hmk_next : marker (mBits (state A (s + 1))) k = marker (mBits (state A s)) k := by
            rw [hm']
          have hnk_next : marker (nBits (state A (s + 1))) k =
              marker (nBits (state A s))
                (findTargetJ (aMask A s) (nBits (state A s)) s (promoK A s) eN) := by
            rw [hn', ← hkeq]
            simpa using marker_dumpRange_add hkj 0
          have hr_k1 : rState (aMask A s) (k + 1) s (marker (nBits (state A s)) k) <
              rState (aMask A s) (k + 1) s (marker (nBits (state A (s + 1))) k) := by
            rw [hnk_next, ← hkeq]
            exact rState_lt_of_le (Nat.succ_le_succ heN) hr_lt
          have hmonoM := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
            (marker (mBits (state A s)) k)
          have hmonoN := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
            (marker (nBits (state A (s + 1))) k)
          dsimp only [pot]
          rw [hmk_next]
          exact ⟨by omega, fun _ ↦ by omega⟩
      · have hnot_le : ¬ actsAtMost A k s := by
          rintro ⟨hks, hkle⟩
          have hnlt := hs₀ s hs
          exact hact ⟨hks, by omega⟩
        obtain ⟨hm_eq, hn_eq, _, _⟩ := step_preserves_below_of_not_actsAtMost hnot_le
        have hmonoM := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
          (marker (mBits (state A s)) k)
        have hmonoN := rState_aMask_mono (A := A) (s₂ := s + 1) (Nat.le_succ s) (k + 1)
          (marker (nBits (state A s)) k)
        dsimp only [pot]
        rw [hm_eq k le_rfl, hn_eq k le_rfl]
        exact ⟨by omega, fun h ↦ absurd h hact⟩
    obtain ⟨s₁, hs₁, hconst⟩ := exists_const_of_monotone_bdd
      (fun s hs ↦ (hstep_pot s hs).1) hbdd
    refine ⟨s₁, fun s hs ⟨hks, hklt⟩ ↦ ?_⟩
    have hnlt := hs₀ s (hs₁.trans hs)
    have hkeq : promoK A s = k := by omega
    have hinc := (hstep_pot s (hs₁.trans hs)).2 ⟨hks, hkeq⟩
    have heq1 := hconst s hs
    have heq2 := hconst (s + 1) (hs.trans (Nat.le_succ s))
    omega

/-- For every `K`, there exists a stage `s₀` from which no promotion at `≤ K` ever occurs. -/
theorem exists_stage_no_actsAtMost (A : Set ℕ) (K : ℕ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ¬ actsAtMost A K s := by
  obtain ⟨s₀, hs₀⟩ := exists_stage_no_promo_lt A (K + 1)
  exact ⟨s₀, fun s hs ⟨hks, hkle⟩ ↦ hs₀ s hs ⟨hks, Nat.lt_succ_of_le hkle⟩⟩

/-- Chosen stabilization stage after which no marker `≤ K` moves. -/
noncomputable def stabStage (A : Set ℕ) (K : ℕ) : ℕ :=
  (exists_stage_no_actsAtMost A K).choose

theorem not_actsAtMost_of_stabStage_le {A : Set ℕ} {K s : ℕ} (hs : stabStage A K ≤ s) :
    ¬ actsAtMost A K s :=
  (exists_stage_no_actsAtMost A K).choose_spec s hs

theorem marker_eq_of_stabStage_le {A : Set ℕ} {K s i : ℕ} (hs : stabStage A K ≤ s) (hi : i ≤ K) :
    marker (mBits (state A s)) i = marker (mBits (state A (stabStage A K))) i ∧
      marker (nBits (state A s)) i = marker (nBits (state A (stabStage A K))) i := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t ht ih =>
    obtain ⟨hm, hn, _, _⟩ :=
      step_preserves_below_of_not_actsAtMost (not_actsAtMost_of_stabStage_le ht)
    exact ⟨(hm i hi).trans ih.1, (hn i hi).trans ih.2⟩

theorem testBit_eq_of_stabStage_le {A : Set ℕ} {K s : ℕ} (hs : stabStage A K ≤ s) :
    (∀ z ≤ marker (mBits (state A (stabStage A K))) K,
      (mBits (state A s)).testBit z = (mBits (state A (stabStage A K))).testBit z) ∧
    (∀ z ≤ marker (nBits (state A (stabStage A K))) K,
      (nBits (state A s)).testBit z = (nBits (state A (stabStage A K))).testBit z) := by
  induction s, hs using Nat.le_induction with
  | base => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ t ht ih =>
    obtain ⟨_, _, hbm, hbn⟩ :=
      step_preserves_below_of_not_actsAtMost (not_actsAtMost_of_stabStage_le ht)
    obtain ⟨hmK, hnK⟩ := marker_eq_of_stabStage_le ht le_rfl
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hbm z (hmK.symm ▸ hz), ih.1 z hz]
    · rw [hbn z (hnK.symm ▸ hz), ih.2 z hz]

/-- Limiting `k`-th complement marker of `mSet A`. -/
noncomputable def finalMarkerM (A : Set ℕ) (k : ℕ) : ℕ :=
  marker (mBits (state A (stabStage A k))) k

/-- Limiting `k`-th complement marker of `nSet A`. -/
noncomputable def finalMarkerN (A : Set ℕ) (k : ℕ) : ℕ :=
  marker (nBits (state A (stabStage A k))) k

/-- For `s ≥ stabStage A K` and `i ≤ K`, stage markers coincide with `finalMarkerM` and
`finalMarkerN`. -/
theorem marker_state_eq_final_of_le {A : Set ℕ} {K s i : ℕ}
    (hs : stabStage A K ≤ s) (hi : i ≤ K) :
    marker (mBits (state A s)) i = finalMarkerM A i ∧
      marker (nBits (state A s)) i = finalMarkerN A i := by
  have h1 := marker_eq_of_stabStage_le (K := K) (s := max s (stabStage A i))
    (hs.trans (le_max_left s (stabStage A i))) hi
  have h2 := marker_eq_of_stabStage_le (K := K) hs hi
  have h3 := marker_eq_of_stabStage_le (K := i) (le_max_right s (stabStage A i)) le_rfl
  exact ⟨h2.1.trans (h1.1.symm.trans h3.1), h2.2.trans (h1.2.symm.trans h3.2)⟩

/-- Strict monotonicity of `finalMarkerM A`. -/
theorem strictMono_finalMarkerM (A : Set ℕ) : StrictMono (finalMarkerM A) := by
  intro i j hij
  let s := max (stabStage A i) (stabStage A j)
  have hi := (marker_state_eq_final_of_le (A := A) (K := j) (s := s)
    (le_max_right (stabStage A i) (stabStage A j)) hij.le).1
  have hj := (marker_state_eq_final_of_le (A := A) (K := j) (s := s)
    (le_max_right (stabStage A i) (stabStage A j)) le_rfl).1
  rw [← hi, ← hj]
  exact strictMono_marker (mBits (state A s)) hij

/-- Strict monotonicity of `finalMarkerN A`. -/
theorem strictMono_finalMarkerN (A : Set ℕ) : StrictMono (finalMarkerN A) := by
  intro i j hij
  let s := max (stabStage A i) (stabStage A j)
  have hi := (marker_state_eq_final_of_le (A := A) (K := j) (s := s)
    (le_max_right (stabStage A i) (stabStage A j)) hij.le).2
  have hj := (marker_state_eq_final_of_le (A := A) (K := j) (s := s)
    (le_max_right (stabStage A i) (stabStage A j)) le_rfl).2
  rw [← hi, ← hj]
  exact strictMono_marker (nBits (state A s)) hij

theorem le_finalMarkerM (A : Set ℕ) (k : ℕ) : k ≤ finalMarkerM A k :=
  (strictMono_finalMarkerM A).id_le k

theorem le_finalMarkerN (A : Set ℕ) (k : ℕ) : k ≤ finalMarkerN A k :=
  (strictMono_finalMarkerN A).id_le k

/-- Prefix stabilization of `mBits` and `nBits` against `mSet A` and `nSet A`. -/
theorem testBit_eq_decide_mem_of_stabStage_le {A : Set ℕ} {K s : ℕ}
    (hs : stabStage A K ≤ s) :
    (∀ z ≤ finalMarkerM A K, ((mBits (state A s)).testBit z = true ↔ z ∈ mSet A)) ∧
    (∀ z ≤ finalMarkerN A K, ((nBits (state A s)).testBit z = true ↔ z ∈ nSet A)) := by
  obtain ⟨hbm, hbn⟩ := testBit_eq_of_stabStage_le hs
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · constructor
    · intro htb
      exact ⟨s, htb⟩
    · rintro ⟨s', hs'⟩
      rw [hbm z hz]
      have hmax := testBit_mBits_mono (le_max_left s' (stabStage A K)) hs'
      have hst := (testBit_eq_of_stabStage_le (le_max_right s' (stabStage A K))).1 z hz
      exact hst.symm.trans hmax
  · constructor
    · intro htb
      exact ⟨s, htb⟩
    · rintro ⟨s', hs'⟩
      rw [hbn z hz]
      have hmax := testBit_nBits_mono (le_max_left s' (stabStage A K)) hs'
      have hst := (testBit_eq_of_stabStage_le (le_max_right s' (stabStage A K))).2 z hz
      exact hst.symm.trans hmax

/-- `Set.range (finalMarkerM A)` is exact complement `(mSet A)ᶜ`. -/
theorem range_finalMarkerM_eq_compl (A : Set ℕ) :
    Set.range (finalMarkerM A) = (mSet A)ᶜ := by
  ext z
  simp only [mem_range, mem_compl_iff]
  constructor
  · rintro ⟨k, rfl⟩ hmem
    have hbit := ((testBit_eq_decide_mem_of_stabStage_le (A := A) (K := k) le_rfl).1
      (finalMarkerM A k) le_rfl).mpr hmem
    have hfalse : (mBits (state A (stabStage A k))).testBit (finalMarkerM A k) = false :=
      testBit_marker _ k
    rw [hbit] at hfalse
    cases hfalse
  · intro hnot
    let s := stabStage A z
    have hz_le : z ≤ finalMarkerM A z := le_finalMarkerM A z
    have hnottb : ¬ (mBits (state A s)).testBit z = true :=
      mt ((testBit_eq_decide_mem_of_stabStage_le (A := A) (K := z) le_rfl).1 z hz_le).mp hnot
    obtain ⟨i, hi_eq⟩ := exists_marker_eq_iff.mpr (Bool.eq_false_iff.mpr hnottb)
    have hi_le : i ≤ z := by
      by_contra hgt
      have hlt : marker (mBits (state A s)) z < marker (mBits (state A s)) i :=
        strictMono_marker _ (Nat.lt_of_not_ge hgt)
      change finalMarkerM A z < _ at hlt
      omega
    have hfin := (marker_state_eq_final_of_le (A := A) (K := z) le_rfl hi_le).1
    exact ⟨i, hfin.symm.trans hi_eq⟩

/-- `Set.range (finalMarkerN A)` is exact complement `(nSet A)ᶜ`. -/
theorem range_finalMarkerN_eq_compl (A : Set ℕ) :
    Set.range (finalMarkerN A) = (nSet A)ᶜ := by
  ext z
  simp only [mem_range, mem_compl_iff]
  constructor
  · rintro ⟨k, rfl⟩ hmem
    have hbit := ((testBit_eq_decide_mem_of_stabStage_le (A := A) (K := k) le_rfl).2
      (finalMarkerN A k) le_rfl).mpr hmem
    have hfalse : (nBits (state A (stabStage A k))).testBit (finalMarkerN A k) = false :=
      testBit_marker _ k
    rw [hbit] at hfalse
    cases hfalse
  · intro hnot
    let s := stabStage A z
    have hz_le : z ≤ finalMarkerN A z := le_finalMarkerN A z
    have hnottb : ¬ (nBits (state A s)).testBit z = true :=
      mt ((testBit_eq_decide_mem_of_stabStage_le (A := A) (K := z) le_rfl).2 z hz_le).mp hnot
    obtain ⟨i, hi_eq⟩ := exists_marker_eq_iff.mpr (Bool.eq_false_iff.mpr hnottb)
    have hi_le : i ≤ z := by
      by_contra hgt
      have hlt : marker (nBits (state A s)) z < marker (nBits (state A s)) i :=
        strictMono_marker _ (Nat.lt_of_not_ge hgt)
      change finalMarkerN A z < _ at hlt
      omega
    have hfin := (marker_state_eq_final_of_le (A := A) (K := z) le_rfl hi_le).2
    exact ⟨i, hfin.symm.trans hi_eq⟩

/-- `(mSet A)ᶜ` is infinite. -/
theorem infinite_compl_mSet (A : Set ℕ) : (mSet A)ᶜ.Infinite := by
  rw [← range_finalMarkerM_eq_compl A]
  exact Set.infinite_range_of_injective (strictMono_finalMarkerM A).injective

/-- `(nSet A)ᶜ` is infinite. -/
theorem infinite_compl_nSet (A : Set ℕ) : (nSet A)ᶜ.Infinite := by
  rw [← range_finalMarkerN_eq_compl A]
  exact Set.infinite_range_of_injective (strictMono_finalMarkerN A).injective

/-! ### True path, limiting `tInit` and `rState`, and $A$-maximality -/

/-- Unique infinite true path `f_A : ℕ → ℕ` of `stageOutcome A`. -/
noncomputable def lachlanTruePath (A : Set ℕ) : ℕ → ℕ :=
  (existsUnique_isTruePath_nat (g := stageOutcome A) fun α _ ↦
    ⟨2 ^ α.length * 2 ^ α.length,
      Filter.Eventually.of_forall fun s _ ↦ outcome_le (aMask A s) (state A s) s α⟩).choose

/-- `lachlanTruePath A` is the true path of `stageOutcome A`. -/
theorem isTruePath_lachlanTruePath (A : Set ℕ) :
    IsTruePath (stageOutcome A) (lachlanTruePath A) :=
  (existsUnique_isTruePath_nat (g := stageOutcome A) fun α _ ↦
    ⟨2 ^ α.length * 2 ^ α.length,
      Filter.Eventually.of_forall fun s _ ↦ outcome_le (aMask A s) (state A s) s α⟩).choose_spec.1

/-- Every prefix along `lachlanTruePath A` has a stage after which no left-injuries occur and
`tInit` is constant. -/
theorem exists_tInit_stabilization (A : Set ℕ) (n : ℕ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      s ∉ leftInjuryStages (stageOutcome A) (pathPrefix (lachlanTruePath A) n) ∧
        tInit (pastPaths (state A s)) (pathPrefix (lachlanTruePath A) n) =
          tInit (pastPaths (state A s₀)) (pathPrefix (lachlanTruePath A) n) := by
  classical
  let α := pathPrefix (lachlanTruePath A) n
  have hfin : (leftInjuryStages (stageOutcome A) α).Finite :=
    (isTruePath_lachlanTruePath A).finite_leftInjuryStages n
  let s₀ : ℕ := hfin.toFinset.sup id + 1
  have hno : ∀ s ≥ s₀, s ∉ leftInjuryStages (stageOutcome A) α := by
    intro s hs hmem
    have hle : s ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
    omega
  refine ⟨s₀, fun s hs ↦ ⟨hno s hs, ?_⟩⟩
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [tInit_state_succ]
    have hnl : ¬ StrictLeftOf (accPath A t) α := hno t ht
    rw [ite_eq_right hnl, ih]

/-- Stabilized initialization stage `s₀` for `pathPrefix (lachlanTruePath A) n`. -/
noncomputable def tInitStabStage (A : Set ℕ) (n : ℕ) : ℕ :=
  (exists_tInit_stabilization A n).choose

/-- Limiting value of `tInit` at `pathPrefix (lachlanTruePath A) n`. -/
noncomputable def finalTInit (A : Set ℕ) (n : ℕ) : ℕ :=
  tInit (pastPaths (state A (tInitStabStage A n))) (pathPrefix (lachlanTruePath A) n)

theorem no_leftInjury_and_tInit_eq_of_le {A : Set ℕ} {n s : ℕ} (hs : tInitStabStage A n ≤ s) :
    s ∉ leftInjuryStages (stageOutcome A) (pathPrefix (lachlanTruePath A) n) ∧
      tInit (pastPaths (state A s)) (pathPrefix (lachlanTruePath A) n) = finalTInit A n :=
  (exists_tInit_stabilization A n).choose_spec s hs

theorem exists_rState_stabilization (A : Set ℕ) (r x : ℕ) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀,
      rState (aMask A s) r s x = rState (aMask A s₀) r s₀ x := by
  obtain ⟨s₁, _, h⟩ := exists_const_of_monotone_bdd (s₀ := 0) (B := 2 ^ r)
    (fun s _ ↦ rState_aMask_mono (Nat.le_succ s) r x)
    (fun s _ ↦ (rState_lt_two_pow (aMask A s) r s x).le)
  exact ⟨s₁, h⟩

/-- Stabilization stage of `rState (aMask A s) r s x`. -/
noncomputable def rStateStab (A : Set ℕ) (r x : ℕ) : ℕ :=
  (exists_rState_stabilization A r x).choose

/-- Limiting `r`-state of `x` relative to `A`. -/
noncomputable def limRState (A : Set ℕ) (r x : ℕ) : ℕ :=
  rState (aMask A (rStateStab A r x)) r (rStateStab A r x) x

theorem rState_eq_limRState_of_le {A : Set ℕ} {r x s : ℕ} (hs : rStateStab A r x ≤ s) :
    rState (aMask A s) r s x = limRState A r x :=
  (exists_rState_stabilization A r x).choose_spec s hs

theorem rState_le_limRState (A : Set ℕ) (r s x : ℕ) :
    rState (aMask A s) r s x ≤ limRState A r x := by
  let u := max s (rStateStab A r x)
  calc rState (aMask A s) r s x
      ≤ rState (aMask A u) r u x := rState_aMask_mono (le_max_left _ _) r x
    _ = limRState A r x := rState_eq_limRState_of_le (le_max_right _ _)

theorem limRState_lt_two_pow (A : Set ℕ) (r x : ℕ) : limRState A r x < 2 ^ r :=
  rState_lt_two_pow _ r _ x

theorem limRState_zero (A : Set ℕ) (x : ℕ) : limRState A 0 x = 0 := rfl

theorem limRState_succ_mod_two_eq_one_iff (A : Set ℕ) (e x : ℕ) :
    limRState A (e + 1) x % 2 = 1 ↔ (Code.eval A.oracle (ofNat Code e) x).Dom := by
  rw [← exists_wMem_aMask_iff]
  constructor
  · intro hmod
    let s := rStateStab A (e + 1) x
    have heq := rState_succ_mod_two (aMask A s) e s x
    change limRState A (e + 1) x % 2 = _ at heq
    rw [hmod] at heq
    by_cases hw : wMem (aMask A s) s e x = true
    · exact ⟨s, hw⟩
    · rw [ite_eq_right hw] at heq
      omega
  · rintro ⟨s₁, hw₁⟩
    let s := max s₁ (rStateStab A (e + 1) x)
    have hw : wMem (aMask A s) s e x = true := wMem_aMask_mono (le_max_left _ _) hw₁
    rw [← rState_eq_limRState_of_le (le_max_right s₁ (rStateStab A (e + 1) x))]
    rw [rState_succ_mod_two, ite_eq_left hw]

private theorem limRState_antitone_m {A : Set ℕ} {e k j : ℕ}
    (hk : max e (finalTInit A (e + 1)) ≤ k) (hkj : k < j) :
    limRState A (e + 1) (finalMarkerM A j) ≤ limRState A (e + 1) (finalMarkerM A k) := by
  by_contra hgt
  replace hgt : limRState A (e + 1) (finalMarkerM A k) <
      limRState A (e + 1) (finalMarkerM A j) := Nat.lt_of_not_ge hgt
  let α := pathPrefix (lachlanTruePath A) (e + 1)
  let s₀ := max (max (stabStage A j) (tInitStabStage A (e + 1)))
    (max (rStateStab A (e + 1) (finalMarkerM A k))
      (max (rStateStab A (e + 1) (finalMarkerM A j)) (finalMarkerM A j + 1)))
  have hinf := (isTruePath_lachlanTruePath A).infinite_visitStages (e + 1)
  obtain ⟨s, hs_vis, hs_gt⟩ := hinf.exists_gt s₀
  have hs_stab : stabStage A j ≤ s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hs_gt.le)
  have hs_tinit : tInitStabStage A (e + 1) ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_gt.le)
  have hs_rk : rStateStab A (e + 1) (finalMarkerM A k) ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hs_gt.le)
  have hs_rj : rStateStab A (e + 1) (finalMarkerM A j) ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs_gt.le))
  have hmj_lt_s : finalMarkerM A j < s :=
    Nat.lt_of_succ_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_gt.le)
  have hmk_eq : marker (mBits (state A s)) k = finalMarkerM A k :=
    (marker_state_eq_final_of_le hs_stab hkj.le).1
  have hmj_eq : marker (mBits (state A s)) j = finalMarkerM A j :=
    (marker_state_eq_final_of_le hs_stab le_rfl).1
  have htake_eq : (accPath A s).take (e + 1) = α := by
    rcases hs_vis with ⟨ξ, hξ⟩
    have hlenα : α.length = e + 1 := length_pathPrefix _ _
    change α ++ ξ = accPath A s at hξ
    rw [← hξ, List.take_left' hlenα]
  have hti_eq : tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) =
      finalTInit A (e + 1) := by
    rw [htake_eq]
    exact (no_leftInjury_and_tInit_eq_of_le hs_tinit).2
  have hjs : j < s := (le_finalMarkerM A j).trans_lt hmj_lt_s
  have hks : k < s := hkj.trans hjs
  have hes : e < s := (le_max_left _ _).trans_lt (lt_of_le_of_lt hk hks)
  have hj_true : (decide (k < j) && decide (marker (mBits (state A s)) j < s) &&
      decide (rState (aMask A s) (e + 1) s (marker (mBits (state A s)) k) <
        rState (aMask A s) (e + 1) s (marker (mBits (state A s)) j))) = true := by
    rw [hmk_eq, hmj_eq, rState_eq_limRState_of_le hs_rk, rState_eq_limRState_of_le hs_rj]
    simp [hkj, hmj_lt_s, hgt]
  have hj_lt : findTargetJ (aMask A s) (mBits (state A s)) s k e < s :=
    firstTrue_lt_iff.mpr ⟨j, hjs, hj_true⟩
  have he_le_k : e ≤ k := (le_max_left _ _).trans hk
  have hti_le_mk : tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) ≤
      marker (mBits (state A s)) k := by
    rw [hti_eq, hmk_eq]
    exact ((le_max_right _ _).trans hk).trans (le_finalMarkerM A k)
  have he_true : (decide (e < s) &&
      decide (tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) ≤
        marker (mBits (state A s)) k) &&
      decide (findTargetJ (aMask A s) (mBits (state A s)) s k e < s)) = true := by
    simp [hes, hti_le_mk, hj_lt]
  have heM_le : findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s k ≤ k :=
    Nat.le_of_lt_succ (firstTrue_lt_iff.mpr ⟨e, Nat.lt_succ_of_le he_le_k, he_true⟩)
  have hk_true : (decide (findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s k ≤ k) ||
      decide (findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
        (nBits (state A s)) s k ≤ k)) = true := by
    simp [heM_le]
  have hpk_le : promoK A s ≤ k := firstTrue_le_of_true hks hk_true
  exact not_actsAtMost_of_stabStage_le hs_stab ⟨lt_of_le_of_lt hpk_le hks, hpk_le.trans hkj.le⟩

private theorem limRState_antitone_n {A : Set ℕ} {e k j : ℕ}
    (hk : max e (finalTInit A (e + 1)) ≤ k) (hkj : k < j) :
    limRState A (e + 1) (finalMarkerN A j) ≤ limRState A (e + 1) (finalMarkerN A k) := by
  by_contra hgt
  replace hgt : limRState A (e + 1) (finalMarkerN A k) <
      limRState A (e + 1) (finalMarkerN A j) := Nat.lt_of_not_ge hgt
  let α := pathPrefix (lachlanTruePath A) (e + 1)
  let s₀ := max (max (stabStage A j) (tInitStabStage A (e + 1)))
    (max (rStateStab A (e + 1) (finalMarkerN A k))
      (max (rStateStab A (e + 1) (finalMarkerN A j)) (finalMarkerN A j + 1)))
  have hinf := (isTruePath_lachlanTruePath A).infinite_visitStages (e + 1)
  obtain ⟨s, hs_vis, hs_gt⟩ := hinf.exists_gt s₀
  have hs_stab : stabStage A j ≤ s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hs_gt.le)
  have hs_tinit : tInitStabStage A (e + 1) ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_gt.le)
  have hs_rk : rStateStab A (e + 1) (finalMarkerN A k) ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hs_gt.le)
  have hs_rj : rStateStab A (e + 1) (finalMarkerN A j) ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hs_gt.le))
  have hnj_lt_s : finalMarkerN A j < s :=
    Nat.lt_of_succ_le
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_gt.le)
  have hnk_eq : marker (nBits (state A s)) k = finalMarkerN A k :=
    (marker_state_eq_final_of_le hs_stab hkj.le).2
  have hnj_eq : marker (nBits (state A s)) j = finalMarkerN A j :=
    (marker_state_eq_final_of_le hs_stab le_rfl).2
  have htake_eq : (accPath A s).take (e + 1) = α := by
    rcases hs_vis with ⟨ξ, hξ⟩
    have hlenα : α.length = e + 1 := length_pathPrefix _ _
    change α ++ ξ = accPath A s at hξ
    rw [← hξ, List.take_left' hlenα]
  have hti_eq : tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) =
      finalTInit A (e + 1) := by
    rw [htake_eq]
    exact (no_leftInjury_and_tInit_eq_of_le hs_tinit).2
  have hjs : j < s := (le_finalMarkerN A j).trans_lt hnj_lt_s
  have hks : k < s := hkj.trans hjs
  have hes : e < s := (le_max_left _ _).trans_lt (lt_of_le_of_lt hk hks)
  have hj_true : (decide (k < j) && decide (marker (nBits (state A s)) j < s) &&
      decide (rState (aMask A s) (e + 1) s (marker (nBits (state A s)) k) <
        rState (aMask A s) (e + 1) s (marker (nBits (state A s)) j))) = true := by
    rw [hnk_eq, hnj_eq, rState_eq_limRState_of_le hs_rk, rState_eq_limRState_of_le hs_rj]
    simp [hkj, hnj_lt_s, hgt]
  have hj_lt : findTargetJ (aMask A s) (nBits (state A s)) s k e < s :=
    firstTrue_lt_iff.mpr ⟨j, hjs, hj_true⟩
  have he_le_k : e ≤ k := (le_max_left _ _).trans hk
  have hti_le_nk : tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) ≤
      marker (nBits (state A s)) k := by
    rw [hti_eq, hnk_eq]
    exact ((le_max_right _ _).trans hk).trans (le_finalMarkerN A k)
  have he_true : (decide (e < s) &&
      decide (tInit (pastPaths (state A s)) ((accPath A s).take (e + 1)) ≤
        marker (nBits (state A s)) k) &&
      decide (findTargetJ (aMask A s) (nBits (state A s)) s k e < s)) = true := by
    simp [hes, hti_le_nk, hj_lt]
  have heN_le : findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (nBits (state A s)) s k ≤ k :=
    Nat.le_of_lt_succ (firstTrue_lt_iff.mpr ⟨e, Nat.lt_succ_of_le he_le_k, he_true⟩)
  have hk_true : (decide (findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
      (mBits (state A s)) s k ≤ k) ||
      decide (findPromoE (aMask A s) (pastPaths (state A s)) (accPath A s)
        (nBits (state A s)) s k ≤ k)) = true := by
    simp [heN_le]
  have hpk_le : promoK A s ≤ k := firstTrue_le_of_true hks hk_true
  exact not_actsAtMost_of_stabStage_le hs_stab ⟨lt_of_le_of_lt hpk_le hks, hpk_le.trans hkj.le⟩

/-- Tail stabilization of `k ↦ limRState A r (finalMarkerM A k)` from `I₀ = max r (finalTInit A r)`
onward. -/
theorem exists_tail_const_limRState_m (A : Set ℕ) (r : ℕ) :
    let I₀ := max r (finalTInit A r)
    ∃ I_M ≥ I₀,
      (∀ k ≥ I_M, limRState A r (finalMarkerM A k) = limRState A r (finalMarkerM A I_M)) ∧
      (∀ k ≥ I₀, limRState A r (finalMarkerM A I_M) ≤ limRState A r (finalMarkerM A k)) := by
  intro I₀
  cases r with
  | zero =>
    exact ⟨I₀, le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | succ e =>
    refine exists_const_of_antitone_from fun k hk ↦ ?_
    have hk' : max e (finalTInit A (e + 1)) ≤ k :=
      (max_le_max (Nat.le_succ e) le_rfl).trans hk
    exact limRState_antitone_m hk' (Nat.lt_succ_self k)

/-- Tail stabilization of `k ↦ limRState A r (finalMarkerN A k)` from `I₀ = max r (finalTInit A r)`
onward. -/
theorem exists_tail_const_limRState_n (A : Set ℕ) (r : ℕ) :
    let I₀ := max r (finalTInit A r)
    ∃ I_N ≥ I₀,
      (∀ k ≥ I_N, limRState A r (finalMarkerN A k) = limRState A r (finalMarkerN A I_N)) ∧
      (∀ k ≥ I₀, limRState A r (finalMarkerN A I_N) ≤ limRState A r (finalMarkerN A k)) := by
  intro I₀
  cases r with
  | zero =>
    exact ⟨I₀, le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | succ e =>
    refine exists_const_of_antitone_from fun k hk ↦ ?_
    have hk' : max e (finalTInit A (e + 1)) ≤ k :=
      (max_le_max (Nat.le_succ e) le_rfl).trans hk
    exact limRState_antitone_n hk' (Nat.lt_succ_self k)

/-- `mSet A` is an $A$-maximal set. -/
theorem isMaximalIn_mSet (A : Set ℕ) : (mSet A).IsMaximalIn A := by
  rw [Set.isMaximalIn_iff_forall_code]
  refine ⟨rePredIn_mSet A, infinite_compl_mSet A, fun c hMc ↦ ?_⟩
  let e := encode c
  have hc_eq : ofNat Code e = c := ofNat_encode c
  obtain ⟨I_M, _, hconst, _⟩ := exists_tail_const_limRState_m A (e + 1)
  let finInit : Set ℕ := finalMarkerM A '' Set.Iio I_M
  have hfin : finInit.Finite := (Set.finite_Iio I_M).image (finalMarkerM A)
  rcases Nat.mod_two_eq_zero_or_one (limRState A (e + 1) (finalMarkerM A I_M)) with hm0 | hm1
  · refine Or.inl (hfin.subset fun x ⟨hxW, hxnotM⟩ ↦ ?_)
    have hx_range : x ∈ Set.range (finalMarkerM A) := by
      rw [range_finalMarkerM_eq_compl A]
      exact hxnotM
    obtain ⟨k, rfl⟩ := hx_range
    by_cases hk : k < I_M
    · exact ⟨k, hk, rfl⟩
    · have hk_ge : I_M ≤ k := Nat.not_lt.mp hk
      have hmod1 : limRState A (e + 1) (finalMarkerM A k) % 2 = 1 :=
        (limRState_succ_mod_two_eq_one_iff A e _).mpr (hc_eq.symm ▸ hxW)
      rw [hconst k hk_ge, hm0] at hmod1
      omega
  · refine Or.inr (hfin.subset fun x hxnotW ↦ ?_)
    have hxnotM : x ∉ mSet A := fun hxM ↦ hxnotW (hMc hxM)
    have hx_range : x ∈ Set.range (finalMarkerM A) := by
      rw [range_finalMarkerM_eq_compl A]
      exact hxnotM
    obtain ⟨k, rfl⟩ := hx_range
    by_cases hk : k < I_M
    · exact ⟨k, hk, rfl⟩
    · have hk_ge : I_M ≤ k := Nat.not_lt.mp hk
      have hdom : (Code.eval A.oracle c (finalMarkerM A k)).Dom := by
        rw [← hc_eq, ← limRState_succ_mod_two_eq_one_iff A e]
        rw [hconst k hk_ge]
        exact hm1
      exact absurd hdom hxnotW

/-- `nSet A` is an $A$-maximal set. -/
theorem isMaximalIn_nSet (A : Set ℕ) : (nSet A).IsMaximalIn A := by
  rw [Set.isMaximalIn_iff_forall_code]
  refine ⟨rePredIn_nSet A, infinite_compl_nSet A, fun c hNc ↦ ?_⟩
  let e := encode c
  have hc_eq : ofNat Code e = c := ofNat_encode c
  obtain ⟨I_N, _, hconst, _⟩ := exists_tail_const_limRState_n A (e + 1)
  let finInit : Set ℕ := finalMarkerN A '' Set.Iio I_N
  have hfin : finInit.Finite := (Set.finite_Iio I_N).image (finalMarkerN A)
  rcases Nat.mod_two_eq_zero_or_one (limRState A (e + 1) (finalMarkerN A I_N)) with hm0 | hm1
  · refine Or.inl (hfin.subset fun x ⟨hxW, hxnotN⟩ ↦ ?_)
    have hx_range : x ∈ Set.range (finalMarkerN A) := by
      rw [range_finalMarkerN_eq_compl A]
      exact hxnotN
    obtain ⟨k, rfl⟩ := hx_range
    by_cases hk : k < I_N
    · exact ⟨k, hk, rfl⟩
    · have hk_ge : I_N ≤ k := Nat.not_lt.mp hk
      have hmod1 : limRState A (e + 1) (finalMarkerN A k) % 2 = 1 :=
        (limRState_succ_mod_two_eq_one_iff A e _).mpr (hc_eq.symm ▸ hxW)
      rw [hconst k hk_ge, hm0] at hmod1
      omega
  · refine Or.inr (hfin.subset fun x hxnotW ↦ ?_)
    have hxnotN : x ∉ nSet A := fun hxN ↦ hxnotW (hNc hxN)
    have hx_range : x ∈ Set.range (finalMarkerN A) := by
      rw [range_finalMarkerN_eq_compl A]
      exact hxnotN
    obtain ⟨k, rfl⟩ := hx_range
    by_cases hk : k < I_N
    · exact ⟨k, hk, rfl⟩
    · have hk_ge : I_N ≤ k := Nat.not_lt.mp hk
      have hdom : (Code.eval A.oracle c (finalMarkerN A k)).Dom := by
        rw [← hc_eq, ← limRState_succ_mod_two_eq_one_iff A e]
        rw [hconst k hk_ge]
        exact hm1
      exact absurd hdom hxnotW

/-! ### Global $r$-state ceiling above stabilized markers -/

/-- **Global $r$-state ceiling on `M`**: once markers up to `I_base ≥ max r (finalTInit A r)`,
`tInit`, and `rState` at `finalMarkerM A I_base` have stabilized, no complement element above
`finalMarkerM A I_base` ever exceeds `limRState A r (finalMarkerM A I_base)` at any stage. -/
theorem rState_mBits_le_of_gt {A : Set ℕ} {r I_base t y : ℕ}
    (hI : max r (finalTInit A r) ≤ I_base)
    (ht_stab : stabStage A I_base ≤ t)
    (ht_tinit : tInitStabStage A r ≤ t)
    (ht_r : rStateStab A r (finalMarkerM A I_base) ≤ t)
    (hy_out : (mBits (state A t)).testBit y = false)
    (hy_gt : finalMarkerM A I_base < y) :
    rState (aMask A t) r t y ≤ limRState A r (finalMarkerM A I_base) := by
  cases r with
  | zero => exact le_rfl
  | succ e =>
    by_contra hgt
    let σTop := limRState A (e + 1) (finalMarkerM A I_base)
    replace hgt : σTop < rState (aMask A t) (e + 1) t y := Nat.lt_of_not_ge hgt
    have hinf := (isTruePath_lachlanTruePath A).infinite_visitStages (e + 1)
    obtain ⟨s_vis, hsv_vis, hsv_gt⟩ := hinf.exists_gt (max t y)
    have hts : t ≤ s_vis := (le_max_left t y).trans hsv_gt.le
    have hys : y < s_vis := lt_of_le_of_lt (le_max_right t y) hsv_gt
    have hprop : ∀ u, t ≤ u → u ≤ s_vis →
        ∃ z, (mBits (state A u)).testBit z = false ∧
          finalMarkerM A I_base < z ∧ z < s_vis ∧
          σTop < rState (aMask A u) (e + 1) u z := by
      intro u htu hus
      induction u, htu using Nat.le_induction with
      | base => exact ⟨y, hy_out, hy_gt, hys, hgt⟩
      | succ u htu ih =>
        have hu_lt : u < s_vis := Nat.lt_of_succ_le hus
        obtain ⟨z, hz_out, hz_gt, hz_lt, hz_r⟩ := ih hu_lt.le
        by_cases hz_next : (mBits (state A (u + 1))).testBit z = false
        · exact ⟨z, hz_next, hz_gt, hz_lt,
            hz_r.trans_le (rState_aMask_mono (Nat.le_succ u) (e + 1) z)⟩
        · have hz_true : (mBits (state A (u + 1))).testBit z = true :=
            Bool.eq_true_of_not_eq_false hz_next
          have hcases := step_mBits_nBits_cases A u
          dsimp only at hcases
          have hku : promoK A u < u := by
            by_contra hnku
            rw [ite_eq_right hnku] at hcases
            rw [hcases.1, hz_out] at hz_true
            cases hz_true
          rw [ite_eq_left hku] at hcases
          let eM := findPromoE (aMask A u) (pastPaths (state A u)) (accPath A u)
            (mBits (state A u)) u (promoK A u)
          have heM : eM ≤ promoK A u := by
            by_contra hneM
            rw [ite_eq_right hneM] at hcases
            rw [hcases.1, hz_out] at hz_true
            cases hz_true
          rw [ite_eq_left heM] at hcases
          obtain ⟨_, _, hju_lt_u, hku_lt_ju, hmju_lt_u, hr_kj⟩ := promo_params_valid_m rfl heM
          let k_u := promoK A u
          let j_u := findTargetJ (aMask A u) (mBits (state A u)) u k_u eM
          have hdump : mBits (state A (u + 1)) =
              dumpRange (mBits (state A u))
                (marker (mBits (state A u)) k_u) (marker (mBits (state A u)) j_u) := hcases.1
          rw [hdump, testBit_dumpRange, hz_out, Bool.false_or, decide_eq_true_eq] at hz_true
          obtain ⟨q, hq_eq⟩ := exists_marker_eq_iff.mpr hz_out
          have hku_gt_I : I_base < k_u := by
            by_contra hle
            exact not_actsAtMost_of_stabStage_le (ht_stab.trans htu) ⟨hku, Nat.not_lt.mp hle⟩
          have hkq : k_u ≤ q := by
            by_contra hlt_qk
            have hm_lt := strictMono_marker (mBits (state A u)) (Nat.lt_of_not_ge hlt_qk)
            omega
          have hqj : q < j_u := by
            by_contra hge_jq
            have hm_le := (strictMono_marker (mBits (state A u))).monotone (Nat.not_lt.mp hge_jq)
            omega
          have hr_zj : rState (aMask A u) (eM + 1) u z <
              rState (aMask A u) (eM + 1) u (marker (mBits (state A u)) j_u) := by
            rcases eq_or_lt_of_le hkq with rfl | hk_lt_q
            · rwa [hq_eq] at hr_kj
            · have hmq_lt_u : marker (mBits (state A u)) q < u := by
                rw [hq_eq]
                exact hz_true.2.trans hmju_lt_u
              have hq_min : (decide (k_u < q) && decide (marker (mBits (state A u)) q < u) &&
                  decide (rState (aMask A u) (eM + 1) u (marker (mBits (state A u)) k_u) <
                    rState (aMask A u) (eM + 1) u (marker (mBits (state A u)) q))) = false :=
                firstTrue_min hqj
              simp only [hk_lt_q, hmq_lt_u, decide_true, Bool.true_and,
                decide_eq_false_iff_not, not_lt] at hq_min
              rw [← hq_eq]
              exact hq_min.trans_lt hr_kj
          have hr_e1_le : rState (aMask A u) (e + 1) u z ≤
              rState (aMask A u) (e + 1) u (marker (mBits (state A u)) j_u) := by
            rcases le_total (eM + 1) (e + 1) with h1 | h2
            · exact (rState_lt_of_le h1 hr_zj).le
            · exact rState_le_of_lt_of_le h2 hr_zj
          let w := marker (mBits (state A u)) j_u
          have hw_mk : marker (mBits (state A (u + 1))) k_u = w := by
            rw [hdump]
            simpa using marker_dumpRange_add hku_lt_ju 0
          have hw_out : (mBits (state A (u + 1))).testBit w = false := by
            rw [← hw_mk]
            exact testBit_marker _ k_u
          have hw_gt : finalMarkerM A I_base < w := by
            have hmI : marker (mBits (state A (u + 1))) I_base = finalMarkerM A I_base :=
              (marker_state_eq_final_of_le (ht_stab.trans (htu.trans (Nat.le_succ u))) le_rfl).1
            rw [← hmI, ← hw_mk]
            exact strictMono_marker _ hku_gt_I
          have hw_lt_s : w < s_vis := hmju_lt_u.trans hu_lt
          have hw_r : σTop < rState (aMask A (u + 1)) (e + 1) (u + 1) w :=
            lt_of_lt_of_le hz_r
              (hr_e1_le.trans (rState_aMask_mono (Nat.le_succ u) (e + 1) w))
          exact ⟨w, hw_out, hw_gt, hw_lt_s, hw_r⟩
    obtain ⟨z_f, hzf_out, hzf_gt, hzf_lt, hzf_r⟩ := hprop s_vis hts le_rfl
    obtain ⟨qf, hqf⟩ := exists_marker_eq_iff.mpr hzf_out
    have hsv_stab : stabStage A I_base ≤ s_vis := ht_stab.trans hts
    have hmI_eq : marker (mBits (state A s_vis)) I_base = finalMarkerM A I_base :=
      (marker_state_eq_final_of_le hsv_stab le_rfl).1
    have hI_lt_qf : I_base < qf := by
      by_contra hle
      have hm_le := (strictMono_marker (mBits (state A s_vis))).monotone (Nat.not_lt.mp hle)
      omega
    have hqf_lt_s : qf < s_vis := (le_marker _ qf).trans_lt (hqf ▸ hzf_lt)
    have hI_lt_s : I_base < s_vis := hI_lt_qf.trans hqf_lt_s
    have he_le_I : e ≤ I_base := (Nat.le_succ e).trans ((le_max_left _ _).trans hI)
    have he_lt_s : e < s_vis := lt_of_le_of_lt he_le_I hI_lt_s
    have htake_eq : (accPath A s_vis).take (e + 1) = pathPrefix (lachlanTruePath A) (e + 1) := by
      rcases hsv_vis with ⟨ξ, hξ⟩
      have hlenα : (pathPrefix (lachlanTruePath A) (e + 1)).length = e + 1 :=
        length_pathPrefix _ _
      change pathPrefix (lachlanTruePath A) (e + 1) ++ ξ = accPath A s_vis at hξ
      rw [← hξ, List.take_left' hlenα]
    have hti_eq : tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) =
        finalTInit A (e + 1) := by
      rw [htake_eq]
      exact (no_leftInjury_and_tInit_eq_of_le (ht_tinit.trans hts)).2
    have hrI_eq : rState (aMask A s_vis) (e + 1) s_vis (marker (mBits (state A s_vis)) I_base) =
        σTop := by
      rw [hmI_eq]
      exact rState_eq_limRState_of_le (ht_r.trans hts)
    have hj_true : (decide (I_base < qf) &&
        decide (marker (mBits (state A s_vis)) qf < s_vis) &&
        decide (rState (aMask A s_vis) (e + 1) s_vis (marker (mBits (state A s_vis)) I_base) <
          rState (aMask A s_vis) (e + 1) s_vis (marker (mBits (state A s_vis)) qf))) = true := by
      rw [hrI_eq, hqf]
      simp [hI_lt_qf, hzf_lt, hzf_r]
    have hj_lt : findTargetJ (aMask A s_vis) (mBits (state A s_vis)) s_vis I_base e < s_vis :=
      firstTrue_lt_iff.mpr ⟨qf, hqf_lt_s, hj_true⟩
    have hti_le : tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) ≤
        marker (mBits (state A s_vis)) I_base := by
      rw [hti_eq, hmI_eq]
      exact ((le_max_right _ _).trans hI).trans (le_finalMarkerM A I_base)
    have he_true : (decide (e < s_vis) &&
        decide (tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) ≤
          marker (mBits (state A s_vis)) I_base) &&
        decide (findTargetJ (aMask A s_vis) (mBits (state A s_vis)) s_vis I_base e < s_vis)) =
          true := by
      simp [he_lt_s, hti_le, hj_lt]
    have heM_le : findPromoE (aMask A s_vis) (pastPaths (state A s_vis)) (accPath A s_vis)
        (mBits (state A s_vis)) s_vis I_base ≤ I_base :=
      Nat.le_of_lt_succ (firstTrue_lt_iff.mpr ⟨e, Nat.lt_succ_of_le he_le_I, he_true⟩)
    have hk_true : (decide (findPromoE (aMask A s_vis) (pastPaths (state A s_vis))
        (accPath A s_vis) (mBits (state A s_vis)) s_vis I_base ≤ I_base) ||
        decide (findPromoE (aMask A s_vis) (pastPaths (state A s_vis)) (accPath A s_vis)
          (nBits (state A s_vis)) s_vis I_base ≤ I_base)) = true := by
      simp [heM_le]
    have hpk_le : promoK A s_vis ≤ I_base := firstTrue_le_of_true hI_lt_s hk_true
    exact not_actsAtMost_of_stabStage_le hsv_stab ⟨lt_of_le_of_lt hpk_le hI_lt_s, hpk_le⟩

/-- **Global $r$-state ceiling on `N`**: symmetric ceiling for `nBits` above
`finalMarkerN A I_base`. -/
theorem rState_nBits_le_of_gt {A : Set ℕ} {r I_base t y : ℕ}
    (hI : max r (finalTInit A r) ≤ I_base)
    (ht_stab : stabStage A I_base ≤ t)
    (ht_tinit : tInitStabStage A r ≤ t)
    (ht_r : rStateStab A r (finalMarkerN A I_base) ≤ t)
    (hy_out : (nBits (state A t)).testBit y = false)
    (hy_gt : finalMarkerN A I_base < y) :
    rState (aMask A t) r t y ≤ limRState A r (finalMarkerN A I_base) := by
  cases r with
  | zero => exact le_rfl
  | succ e =>
    by_contra hgt
    let σTop := limRState A (e + 1) (finalMarkerN A I_base)
    replace hgt : σTop < rState (aMask A t) (e + 1) t y := Nat.lt_of_not_ge hgt
    have hinf := (isTruePath_lachlanTruePath A).infinite_visitStages (e + 1)
    obtain ⟨s_vis, hsv_vis, hsv_gt⟩ := hinf.exists_gt (max t y)
    have hts : t ≤ s_vis := (le_max_left t y).trans hsv_gt.le
    have hys : y < s_vis := lt_of_le_of_lt (le_max_right t y) hsv_gt
    have hprop : ∀ u, t ≤ u → u ≤ s_vis →
        ∃ z, (nBits (state A u)).testBit z = false ∧
          finalMarkerN A I_base < z ∧ z < s_vis ∧
          σTop < rState (aMask A u) (e + 1) u z := by
      intro u htu hus
      induction u, htu using Nat.le_induction with
      | base => exact ⟨y, hy_out, hy_gt, hys, hgt⟩
      | succ u htu ih =>
        have hu_lt : u < s_vis := Nat.lt_of_succ_le hus
        obtain ⟨z, hz_out, hz_gt, hz_lt, hz_r⟩ := ih hu_lt.le
        by_cases hz_next : (nBits (state A (u + 1))).testBit z = false
        · exact ⟨z, hz_next, hz_gt, hz_lt,
            hz_r.trans_le (rState_aMask_mono (Nat.le_succ u) (e + 1) z)⟩
        · have hz_true : (nBits (state A (u + 1))).testBit z = true :=
            Bool.eq_true_of_not_eq_false hz_next
          have hcases := step_mBits_nBits_cases A u
          dsimp only at hcases
          have hku : promoK A u < u := by
            by_contra hnku
            rw [ite_eq_right hnku] at hcases
            rw [hcases.2, hz_out] at hz_true
            cases hz_true
          rw [ite_eq_left hku] at hcases
          let eM := findPromoE (aMask A u) (pastPaths (state A u)) (accPath A u)
            (mBits (state A u)) u (promoK A u)
          have hneM : ¬ eM ≤ promoK A u := by
            intro heM
            rw [ite_eq_left heM] at hcases
            rw [hcases.2, hz_out] at hz_true
            cases hz_true
          rw [ite_eq_right hneM] at hcases
          have hspecK := firstTrue_spec hku
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hspecK
          have heN : findPromoE (aMask A u) (pastPaths (state A u)) (accPath A u)
              (nBits (state A u)) u (promoK A u) ≤ promoK A u := hspecK.resolve_left hneM
          obtain ⟨_, _, hju_lt_u, hku_lt_ju, hnju_lt_u, hr_kj⟩ := promo_params_valid_n rfl heN
          let k_u := promoK A u
          let e_u := findPromoE (aMask A u) (pastPaths (state A u)) (accPath A u)
            (nBits (state A u)) u k_u
          let j_u := findTargetJ (aMask A u) (nBits (state A u)) u k_u e_u
          have hdump : nBits (state A (u + 1)) =
              dumpRange (nBits (state A u))
                (marker (nBits (state A u)) k_u) (marker (nBits (state A u)) j_u) := hcases.2
          rw [hdump, testBit_dumpRange, hz_out, Bool.false_or, decide_eq_true_eq] at hz_true
          obtain ⟨q, hq_eq⟩ := exists_marker_eq_iff.mpr hz_out
          have hku_gt_I : I_base < k_u := by
            by_contra hle
            exact not_actsAtMost_of_stabStage_le (ht_stab.trans htu) ⟨hku, Nat.not_lt.mp hle⟩
          have hkq : k_u ≤ q := by
            by_contra hlt_qk
            have hm_lt := strictMono_marker (nBits (state A u)) (Nat.lt_of_not_ge hlt_qk)
            omega
          have hqj : q < j_u := by
            by_contra hge_jq
            have hm_le := (strictMono_marker (nBits (state A u))).monotone (Nat.not_lt.mp hge_jq)
            omega
          have hr_zj : rState (aMask A u) (e_u + 1) u z <
              rState (aMask A u) (e_u + 1) u (marker (nBits (state A u)) j_u) := by
            rcases eq_or_lt_of_le hkq with rfl | hk_lt_q
            · rwa [hq_eq] at hr_kj
            · have hmq_lt_u : marker (nBits (state A u)) q < u := by
                rw [hq_eq]
                exact hz_true.2.trans hnju_lt_u
              have hq_min : (decide (k_u < q) && decide (marker (nBits (state A u)) q < u) &&
                  decide (rState (aMask A u) (e_u + 1) u (marker (nBits (state A u)) k_u) <
                    rState (aMask A u) (e_u + 1) u (marker (nBits (state A u)) q))) = false :=
                firstTrue_min hqj
              simp only [hk_lt_q, hmq_lt_u, decide_true, Bool.true_and,
                decide_eq_false_iff_not, not_lt] at hq_min
              rw [← hq_eq]
              exact hq_min.trans_lt hr_kj
          have hr_e1_le : rState (aMask A u) (e + 1) u z ≤
              rState (aMask A u) (e + 1) u (marker (nBits (state A u)) j_u) := by
            rcases le_total (e_u + 1) (e + 1) with h1 | h2
            · exact (rState_lt_of_le h1 hr_zj).le
            · exact rState_le_of_lt_of_le h2 hr_zj
          let w := marker (nBits (state A u)) j_u
          have hw_nk : marker (nBits (state A (u + 1))) k_u = w := by
            rw [hdump]
            simpa using marker_dumpRange_add hku_lt_ju 0
          have hw_out : (nBits (state A (u + 1))).testBit w = false := by
            rw [← hw_nk]
            exact testBit_marker _ k_u
          have hw_gt : finalMarkerN A I_base < w := by
            have hnI : marker (nBits (state A (u + 1))) I_base = finalMarkerN A I_base :=
              (marker_state_eq_final_of_le (ht_stab.trans (htu.trans (Nat.le_succ u))) le_rfl).2
            rw [← hnI, ← hw_nk]
            exact strictMono_marker _ hku_gt_I
          have hw_lt_s : w < s_vis := hnju_lt_u.trans hu_lt
          have hw_r : σTop < rState (aMask A (u + 1)) (e + 1) (u + 1) w :=
            lt_of_lt_of_le hz_r
              (hr_e1_le.trans (rState_aMask_mono (Nat.le_succ u) (e + 1) w))
          exact ⟨w, hw_out, hw_gt, hw_lt_s, hw_r⟩
    obtain ⟨z_f, hzf_out, hzf_gt, hzf_lt, hzf_r⟩ := hprop s_vis hts le_rfl
    obtain ⟨qf, hqf⟩ := exists_marker_eq_iff.mpr hzf_out
    have hsv_stab : stabStage A I_base ≤ s_vis := ht_stab.trans hts
    have hnI_eq : marker (nBits (state A s_vis)) I_base = finalMarkerN A I_base :=
      (marker_state_eq_final_of_le hsv_stab le_rfl).2
    have hI_lt_qf : I_base < qf := by
      by_contra hle
      have hm_le := (strictMono_marker (nBits (state A s_vis))).monotone (Nat.not_lt.mp hle)
      omega
    have hqf_lt_s : qf < s_vis := (le_marker _ qf).trans_lt (hqf ▸ hzf_lt)
    have hI_lt_s : I_base < s_vis := hI_lt_qf.trans hqf_lt_s
    have he_le_I : e ≤ I_base := (Nat.le_succ e).trans ((le_max_left _ _).trans hI)
    have he_lt_s : e < s_vis := lt_of_le_of_lt he_le_I hI_lt_s
    have htake_eq : (accPath A s_vis).take (e + 1) = pathPrefix (lachlanTruePath A) (e + 1) := by
      rcases hsv_vis with ⟨ξ, hξ⟩
      have hlenα : (pathPrefix (lachlanTruePath A) (e + 1)).length = e + 1 :=
        length_pathPrefix _ _
      change pathPrefix (lachlanTruePath A) (e + 1) ++ ξ = accPath A s_vis at hξ
      rw [← hξ, List.take_left' hlenα]
    have hti_eq : tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) =
        finalTInit A (e + 1) := by
      rw [htake_eq]
      exact (no_leftInjury_and_tInit_eq_of_le (ht_tinit.trans hts)).2
    have hrI_eq : rState (aMask A s_vis) (e + 1) s_vis (marker (nBits (state A s_vis)) I_base) =
        σTop := by
      rw [hnI_eq]
      exact rState_eq_limRState_of_le (ht_r.trans hts)
    have hj_true : (decide (I_base < qf) &&
        decide (marker (nBits (state A s_vis)) qf < s_vis) &&
        decide (rState (aMask A s_vis) (e + 1) s_vis (marker (nBits (state A s_vis)) I_base) <
          rState (aMask A s_vis) (e + 1) s_vis (marker (nBits (state A s_vis)) qf))) = true := by
      rw [hrI_eq, hqf]
      simp [hI_lt_qf, hzf_lt, hzf_r]
    have hj_lt : findTargetJ (aMask A s_vis) (nBits (state A s_vis)) s_vis I_base e < s_vis :=
      firstTrue_lt_iff.mpr ⟨qf, hqf_lt_s, hj_true⟩
    have hti_le : tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) ≤
        marker (nBits (state A s_vis)) I_base := by
      rw [hti_eq, hnI_eq]
      exact ((le_max_right _ _).trans hI).trans (le_finalMarkerN A I_base)
    have he_true : (decide (e < s_vis) &&
        decide (tInit (pastPaths (state A s_vis)) ((accPath A s_vis).take (e + 1)) ≤
          marker (nBits (state A s_vis)) I_base) &&
        decide (findTargetJ (aMask A s_vis) (nBits (state A s_vis)) s_vis I_base e < s_vis)) =
          true := by
      simp [he_lt_s, hti_le, hj_lt]
    have heN_le : findPromoE (aMask A s_vis) (pastPaths (state A s_vis)) (accPath A s_vis)
        (nBits (state A s_vis)) s_vis I_base ≤ I_base :=
      Nat.le_of_lt_succ (firstTrue_lt_iff.mpr ⟨e, Nat.lt_succ_of_le he_le_I, he_true⟩)
    have hk_true : (decide (findPromoE (aMask A s_vis) (pastPaths (state A s_vis))
        (accPath A s_vis) (mBits (state A s_vis)) s_vis I_base ≤ I_base) ||
        decide (findPromoE (aMask A s_vis) (pastPaths (state A s_vis)) (accPath A s_vis)
          (nBits (state A s_vis)) s_vis I_base ≤ I_base)) = true := by
      simp [heN_le]
    have hpk_le : promoK A s_vis ≤ I_base := firstTrue_le_of_true hI_lt_s hk_true
    exact not_actsAtMost_of_stabStage_le hsv_stab ⟨lt_of_le_of_lt hpk_le hI_lt_s, hpk_le⟩

end TuringDegree.LachlanYates
