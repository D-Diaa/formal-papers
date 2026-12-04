/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.BlockTraceDiagonalization

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Staircase Witnesses and Stable Linear Independence of Trace Wedges

Building on `PaperLib.Algebra.KTheory.BorelRegulator.BlockTraceDiagonalization`, this module proves
nonvanishing of alternating trace forms on real symmetric traceless staircase tuples
`symmStaircase m hm` in every degree $4m + 1 \ge 5$, and establishes stable linear independence of
both unitary (`linearIndependent_hermTraceWedge`) and real orthogonal
(`linearIndependent_realTraceWedge`) sorted odd trace wedges for all $q < N$.
-/

public noncomputable section

open Matrix Equiv PaperLib.NumberTheory.Iwasawa.BorelRegulator
open PaperLib.NumberTheory.Iwasawa.BorelRegulator.SymmetricTraceForms
open PaperLib.NumberTheory.Iwasawa.BorelRationalVanish
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalTraceExhaustion
open PaperLib.Algebra.KTheory.BorelRegulator.OrthogonalInvariantForms
open PaperLib.Algebra.KTheory.BorelRegulator.AlternatingWedgeAlgebra
open PaperLib.Algebra.KTheory.BorelRegulator.ForwardStaircaseWitness
open PaperLib.Algebra.KTheory.BorelRegulator.BlockTraceDiagonalization
open scoped PaperLib.NumberTheory.Iwasawa.BorelRegulator

namespace PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence

/-- Real symmetric traceless staircase tuple of $4m + 1$ matrices of size $(2m + 1) \times (2m + 1)$
($m \ge 1$) (`\label{def:br-twi-staircase}`). -/
@[expose] def symmStaircase (m : ℕ) (hm : 1 ≤ m) :
    Fin (4 * m + 1) → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ := fun t ↦
  if ht : t.1 < 2 * m + 1 then
    symmUnit ⟨t.1, ht⟩ ⟨(t.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  else
    Matrix.single ⟨t.1 - (2 * m + 1), by omega⟩ ⟨t.1 - (2 * m + 1), by omega⟩ 1 -
      Matrix.single ⟨2 * m, by omega⟩ ⟨2 * m, by omega⟩ 1

theorem symmStaircase_mem_cartan {m : ℕ} (hm : 1 ≤ m) (t : Fin (4 * m + 1)) :
    symmStaircase m hm t ∈ compactDualCartanSubmodule (2 * m + 1) := by
  rw [mem_compactDualCartanSubmodule_iff]; dsimp only [symmStaircase]; split_ifs with ht
  · refine ⟨symmUnit_transpose _ _, ?_⟩
    let a : Fin (2 * m + 1) := ⟨t.1, ht⟩
    let b : Fin (2 * m + 1) := ⟨(t.1 + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
    have hne : a ≠ b := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [a, b] at hv
      by_cases h1 : t.1 + 1 < 2 * m + 1
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show t.1 + 1 = 2 * m + 1 by omega, Nat.mod_self] at hv; omega
    change (Matrix.single a b (1 : ℝ) + Matrix.single b a 1).trace = 0
    simp [Matrix.trace_add, Matrix.trace_single_eq_of_ne _ _ _ hne,
      Matrix.trace_single_eq_of_ne _ _ _ hne.symm]
  · simp [Matrix.transpose_sub, Matrix.trace_sub]

private def symmOrient (j : ℕ) (hj : 2 ≤ j) (dir : Fin j → Bool) :
    Fin (2 * j - 1) → Matrix (Fin j) (Fin j) ℝ := fun t ↦
  if ht : t.1 < j then
    let a : Fin j := ⟨t.1, ht⟩
    let b : Fin j := ⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩
    if dir a then Matrix.single b a 1 else Matrix.single a b 1
  else
    Matrix.single ⟨t.1 - j, by omega⟩ ⟨t.1 - j, by omega⟩ 1 -
      Matrix.single ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ 1

private theorem alternatingTraceForm_symmStaircase_expand {m : ℕ} (hm : 1 ≤ m) :
    let j := 2 * m + 1
    have hj : 2 ≤ j := by omega
    have h4m : 4 * m + 1 = 2 * j - 1 := by omega
    alternatingTraceForm ℝ j (2 * j - 1) (symmStaircase m hm ∘ finCongr h4m.symm) =
      ∑ dir : Fin j → Bool, alternatingTraceForm ℝ j (2 * j - 1) (symmOrient j hj dir) := by
  intro j hj h4m
  have hexpand : ∀ (s : ℕ) (hs : s ≤ j) (A : Fin (2 * j - 1) → Matrix (Fin j) (Fin j) ℝ),
      (∀ (t : Fin (2 * j - 1)) (ht : t.1 < s),
        A t = symmUnit ⟨t.1, by omega⟩ ⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩) →
      alternatingTraceForm ℝ j (2 * j - 1) A =
        ∑ dir ∈ (Finset.univ : Finset (Fin j → Bool)).filter
            (fun dir ↦ ∀ r : Fin j, s ≤ r.1 → dir r = false),
          alternatingTraceForm ℝ j (2 * j - 1) (fun t ↦
            if ht : t.1 < s then
              if dir ⟨t.1, by omega⟩ then
                Matrix.single ⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ ⟨t.1, by omega⟩ 1
              else Matrix.single ⟨t.1, by omega⟩ ⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ 1
            else A t) := by
    intro s; induction s with
    | zero =>
      intro _ A _
      have huniq :
          (Finset.univ.filter fun dir : Fin j → Bool ↦ ∀ r : Fin j, 0 ≤ r.1 → dir r = false) =
          {fun _ ↦ false} := by
        ext dir; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun r ↦ h r (Nat.zero_le _), fun h r _ ↦ by rw [h]⟩
      rw [huniq, Finset.sum_singleton]
      exact congrArg _ (funext fun t ↦ by simp)
    | succ s ih =>
      intro hs A hA
      let t₀ : Fin (2 * j - 1) := ⟨s, by omega⟩
      let a₀ : Fin j := ⟨s, by omega⟩
      let b₀ : Fin j := ⟨(s + 1) % j, Nat.mod_lt _ (by omega)⟩
      have hAt₀ : A t₀ = Matrix.single a₀ b₀ 1 + Matrix.single b₀ a₀ 1 := hA t₀ (Nat.lt_succ_self s)
      have hsplit : alternatingTraceForm ℝ j (2 * j - 1) A =
          alternatingTraceForm ℝ j (2 * j - 1) (Function.update A t₀ (Matrix.single a₀ b₀ 1)) +
          alternatingTraceForm ℝ j (2 * j - 1) (Function.update A t₀ (Matrix.single b₀ a₀ 1)) := by
        conv_lhs => rw [← Function.update_eq_self t₀ A, hAt₀]
        exact (alternatingTraceForm ℝ j (2 * j - 1)).map_update_add A t₀ _ _
      rw [hsplit, ih (by omega) _ (fun t ht ↦ by
          rw [Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [t₀] at this; omega)]
          exact hA t (Nat.lt_succ_of_lt ht)),
        ih (by omega) _ (fun t ht ↦ by
          rw [Function.update_of_ne
            (fun h ↦ by have := congrArg Fin.val h; dsimp [t₀] at this; omega)]
          exact hA t (Nat.lt_succ_of_lt ht))]
      let F_all := (Finset.univ : Finset (Fin j → Bool)).filter
        fun dir ↦ ∀ r : Fin j, s + 1 ≤ r.1 → dir r = false
      rw [← Finset.sum_filter_add_sum_filter_not F_all (fun dir ↦ dir a₀ = false)]
      congr 1
      · refine Finset.sum_bij (fun dir _ ↦ dir) (fun dir hd ↦ by
            simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
            exact ⟨fun r hr ↦ hd r (by omega), hd a₀ le_rfl⟩)
          (fun _ _ _ _ h ↦ h)
          (fun dir hd ↦ ⟨dir, by
            simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
            intro r hr; rcases eq_or_lt_of_le hr with heq | hlt
            · rw [show r = a₀ from Fin.ext heq.symm]; exact hd.2
            · exact hd.1 r hlt, rfl⟩)
          (fun dir hd ↦ congrArg _ (funext fun t ↦ by
            have hd0 : dir a₀ = false := (Finset.mem_filter.mp hd).2 a₀ le_rfl
            by_cases h1 : t.1 < s
            · simp [h1, Nat.lt_succ_of_lt h1]
            · by_cases h2 : t.1 = s
              · have ht0 : t = t₀ := Fin.ext h2
                subst ht0; simp [t₀, a₀, b₀, hd0]
              · have hne : t ≠ t₀ := fun h ↦ h2 (congrArg Fin.val h)
                simp [h1, show ¬ t.1 < s + 1 by omega, hne]))
      · refine Finset.sum_bij (fun dir _ ↦ Function.update dir a₀ true) (fun dir hd ↦ by
            simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
            refine ⟨fun r hr ↦ ?_, by simp⟩
            rw [Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp [a₀] at this; omega)]
            exact hd r (by omega))
          (fun d₁ hd₁ d₂ hd₂ h ↦ funext fun r ↦ by
            by_cases hra : r = a₀
            · subst hra
              exact ((Finset.mem_filter.mp hd₁).2 a₀ le_rfl).trans
                ((Finset.mem_filter.mp hd₂).2 a₀ le_rfl).symm
            · have := congrFun h r; simpa [Function.update_of_ne hra] using this)
          (fun dir hd ↦ ⟨Function.update dir a₀ false, by
            simp only [F_all, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
            intro r hr; by_cases hra : r = a₀
            · subst hra; simp
            · rw [Function.update_of_ne hra]; exact hd.1 r (by
                have : r.1 ≠ s := fun h ↦ hra (Fin.ext h); omega),
            funext fun r ↦ by
              by_cases hra : r = a₀
              · subst hra; simp only [Function.update_self]; cases h : dir a₀ <;> simp_all
              · simp [Function.update_of_ne hra]⟩)
          (fun dir hd ↦ congrArg _ (funext fun t ↦ by
            by_cases h1 : t.1 < s
            · have hne : (⟨t.1, by omega⟩ : Fin j) ≠ a₀ := fun h ↦ by
                have := congrArg Fin.val h; dsimp [a₀] at this; omega
              simp [h1, Nat.lt_succ_of_lt h1, Function.update_of_ne hne]
            · by_cases h2 : t.1 = s
              · have ht0 : t = t₀ := Fin.ext h2
                subst ht0; simp [t₀, a₀, b₀]
              · have hne : t ≠ t₀ := fun h ↦ h2 (congrArg Fin.val h)
                simp [h1, show ¬ t.1 < s + 1 by omega, hne]))
  have h1 := hexpand j le_rfl (symmStaircase m hm ∘ finCongr h4m.symm) (fun t ht ↦ by
    simp [symmStaircase, ht, j])
  rw [h1]
  have hall : (Finset.univ.filter fun dir : Fin j → Bool ↦ ∀ r : Fin j, j ≤ r.1 → dir r = false) =
      Finset.univ := Finset.filter_true_of_mem fun _ _ r hr ↦ False.elim (by omega)
  rw [hall]; refine Finset.sum_congr rfl fun dir _ ↦ congrArg _ (funext fun t ↦ by
    dsimp only [symmOrient]; split_ifs with ht <;> simp [symmStaircase, ht, j])

private theorem alternatingTraceForm_symmOrient_nonconst {j : ℕ} (hj : 2 ≤ j)
    (dir : Fin j → Bool) (hnf : dir ≠ fun _ ↦ false) (hnt : dir ≠ fun _ ↦ true) :
    alternatingTraceForm ℝ j (2 * j - 1) (symmOrient j hj dir) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin j, dir a = false := by
    by_contra hall; push Not at hall
    exact hnt (funext fun r ↦ Bool.eq_true_of_not_eq_false (hall r))
  obtain ⟨b, hb⟩ : ∃ b : Fin j, dir b = true := by
    by_contra hall; push Not at hall
    exact hnf (funext fun r ↦ Bool.eq_false_of_not_eq_true (hall r))
  have htrans :
      ∃ r : Fin j, dir r = false ∧ dir ⟨(r.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ = true := by
    let step (k : ℕ) : Fin j := ⟨(a.1 + k) % j, Nat.mod_lt _ (by omega)⟩
    have hex_k : ∃ k : ℕ, dir (step k) = true := ⟨(b.1 + j - a.1) % j, by
      have : step ((b.1 + j - a.1) % j) = b := Fin.ext <| by
        dsimp [step]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show a.1 + (b.1 + j - a.1) = b.1 + j by omega, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      rwa [this]⟩
    let k₀ := Nat.find hex_k
    have hk₀ : dir (step k₀) = true := Nat.find_spec hex_k
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; have hk0 : k₀ = 0 := by omega
      rw [hk0, show step 0 = a from Fin.ext (by simp [step, Nat.mod_eq_of_lt a.2]), ha] at hk₀
      exact Bool.noConfusion hk₀
    refine ⟨step (k₀ - 1), Bool.eq_false_of_not_eq_true (Nat.find_min hex_k (by omega)), ?_⟩
    have hsucc : (⟨((step (k₀ - 1)).1 + 1) % j, Nat.mod_lt _ (by omega)⟩ : Fin j) = step k₀ :=
      Fin.ext <| by
        dsimp [step]; rw [Nat.mod_add_mod, show a.1 + (k₀ - 1) + 1 = a.1 + k₀ by omega]
    rwa [hsucc]
  obtain ⟨r, hr0, hr1⟩ := htrans
  let x : Fin j := ⟨(r.1 + 1) % j, Nat.mod_lt _ (by omega)⟩
  have hrow_zero : ∀ (t : Fin (2 * j - 1)), t.1 < j →
      ∀ y : Fin j, symmOrient j hj dir t x y = 0 := by
    intro t ht y; dsimp only [symmOrient]; simp only [ht, ↓reduceDIte]
    split_ifs with hdir
    · have hne :
          (⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ : Fin j) ≠ x ∨ (⟨t.1, ht⟩ : Fin j) ≠ y := by
        by_cases htx : (⟨(t.1 + 1) % j, Nat.mod_lt _ (by omega)⟩ : Fin j) = x
        · exfalso
          have htr : t.1 = r.1 := by
            have hv := congrArg Fin.val htx; dsimp [x] at hv
            by_cases h1 : t.1 + 1 < j <;> by_cases h2 : r.1 + 1 < j
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
            · rw [Nat.mod_eq_of_lt h1, show r.1 + 1 = j by omega, Nat.mod_self] at hv; omega
            · rw [show t.1 + 1 = j by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
            · omega
          rw [show (⟨t.1, ht⟩ : Fin j) = r from Fin.ext htr, hr0] at hdir
          exact Bool.noConfusion hdir
        · exact Or.inl htx
      rcases hne with h | h <;> simp [h]
    · have hne : (⟨t.1, ht⟩ : Fin j) ≠ x := fun h ↦ by
        rw [h, hr1] at hdir; exact hdir rfl
      simp [hne]
  rw [alternatingTraceForm_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices htr0 : Matrix.trace (orderedMatrixProd ℝ j (2 * j - 1) (symmOrient j hj dir ∘ σ)) = 0 by
    rw [htr0, smul_zero]
  let rot := finRotate (2 * j - 1)
  let p_r := σ⁻¹ ⟨r.1, by omega⟩
  have hrot_tr : Matrix.trace (orderedMatrixProd ℝ j (2 * j - 1) (symmOrient j hj dir ∘ σ)) =
      Matrix.trace (orderedMatrixProd ℝ j (2 * j - 1)
        (symmOrient j hj dir ∘ ⇑(σ * rot ^ p_r.1))) := by
    have hcyc : ∀ k,
        Matrix.trace (orderedMatrixProd ℝ j (2 * j - 1) (symmOrient j hj dir ∘ ⇑(σ * rot ^ k))) =
        Matrix.trace (orderedMatrixProd ℝ j (2 * j - 1) (symmOrient j hj dir ∘ σ)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc]
        exact (trace_orderedMatrixProd_finRotate ℝ j (2 * j - 1)
          (symmOrient j hj dir ∘ ⇑(σ * rot ^ k))).trans ih
    exact (hcyc p_r.1).symm
  rw [hrot_tr]
  let τ := σ * rot ^ p_r.1
  have hτ0 : τ ⟨0, by omega⟩ = ⟨r.1, by omega⟩ := by
    simp only [τ, Equiv.Perm.mul_apply]
    have h1 : (rot ^ p_r.1) ⟨0, by omega⟩ = p_r := Fin.ext <| by
      rw [finRotate_pow_apply (2 * j - 1) (by omega)]
      dsimp only; rw [zero_add, Nat.mod_eq_of_lt p_r.2]
    rw [h1]; exact σ.apply_symm_apply _
  have hkill : ∀ (m : ℕ) (hm : 1 ≤ m) (hml : m ≤ 2 * j - 1),
      (∃ c : ℝ, orderedMatrixProd ℝ j m (fun t ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) =
        c • Matrix.single r x 1) ∧
      ((∃ t : Fin m, 0 < t.1 ∧ (τ ⟨t.1, by omega⟩).1 < j) →
        orderedMatrixProd ℝ j m (fun t ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) = 0) := by
    intro m hm hml; induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · refine ⟨⟨1, ?_⟩, fun ⟨t, ht, _⟩ ↦ False.elim (by omega)⟩
        rw [orderedMatrixProd_one]
        change symmOrient j hj dir (τ ⟨0, by omega⟩) = 1 • Matrix.single r x 1
        rw [hτ0]; simp only [symmOrient, r.2, hr0, Bool.false_eq_true, ↓reduceIte, one_smul]; rfl
      · obtain ⟨⟨c, hc⟩, hzero⟩ := ih hmpos (by omega)
        have hprod :
            orderedMatrixProd ℝ j (m + 1) (fun t ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) =
            orderedMatrixProd ℝ j m (fun t ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) *
              symmOrient j hj dir (τ ⟨m, by omega⟩) := by
          simp only [orderedMatrixProd_def, List.ofFn_succ', List.concat_eq_append,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one, Fin.val_castSucc,
            Fin.val_last]
        rw [hprod]
        by_cases hu : (τ ⟨m, by omega⟩).1 < j
        · have hmul0 : orderedMatrixProd ℝ j m (fun t ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) *
              symmOrient j hj dir (τ ⟨m, by omega⟩) = 0 := by
            rw [hc]; ext u v; rw [Matrix.mul_apply, Finset.sum_eq_single x]
            · rw [hrow_zero _ hu v, mul_zero]; rfl
            · intro w _ hwx; simp [Ne.symm hwx]
            · intro habs; exact False.elim (habs (Finset.mem_univ x))
          exact ⟨⟨0, by simp [hmul0]⟩, fun _ ↦ hmul0⟩
        · refine ⟨?_, fun ⟨t, ht0, htu⟩ ↦ ?_⟩
          · rw [hc]; dsimp only [symmOrient]; simp only [hu, ↓reduceDIte]
            rw [mul_single_diag]; exact ⟨_, rfl⟩
          · have htm : t.1 < m := by
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp t.2) with h | h
              · exact h
              · exfalso
                rw [show (⟨t.1, by omega⟩ : Fin (2 * j - 1)) = ⟨m, by omega⟩ from Fin.ext h]
                  at htu
                exact hu htu
            rw [hzero ⟨⟨t.1, htm⟩, ht0, htu⟩, zero_mul]
  have hother_edge : ∃ t : Fin (2 * j - 1), 0 < t.1 ∧ (τ ⟨t.1, by omega⟩).1 < j := by
    let u := τ⁻¹ ⟨x.1, by omega⟩
    have hne0 : u.1 ≠ 0 := fun h0 ↦ by
      have hu0 : u = ⟨0, by omega⟩ := Fin.ext h0
      have h1 : (⟨x.1, by omega⟩ : Fin (2 * j - 1)) = ⟨r.1, by omega⟩ := by
        rw [← hτ0, ← hu0]; exact (τ.apply_symm_apply _).symm
      have hv := congrArg Fin.val h1; dsimp [x] at hv
      by_cases h2 : r.1 + 1 < j
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · rw [show r.1 + 1 = j by omega, Nat.mod_self] at hv; omega
    refine ⟨u, Nat.pos_of_ne_zero hne0, ?_⟩
    change (τ u).1 < j; simp [u]
  have h0 := (hkill (2 * j - 1) (by omega) le_rfl).2 hother_edge
  rw [show (fun t : Fin (2 * j - 1) ↦ symmOrient j hj dir (τ ⟨t.1, by omega⟩)) =
      symmOrient j hj dir ∘ τ from rfl] at h0
  rw [h0, Matrix.trace_zero]

private theorem orderedMatrixProd_transpose_rev {K : Type*} [CommRing K] {N : ℕ} :
    ∀ (d : ℕ) (Y : Fin d → Matrix (Fin N) (Fin N) K),
      (orderedMatrixProd K N d Y)ᵀ = orderedMatrixProd K N d (fun t ↦ (Y (revPerm d t))ᵀ)
  | 0, _ => by simp [orderedMatrixProd_zero]
  | d + 1, Y => by
    rw [orderedMatrixProd_succ, Matrix.transpose_mul, orderedMatrixProd_transpose_rev d]
    simp only [orderedMatrixProd_def, List.ofFn_succ', List.concat_eq_append,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    congr 1
    · congr 1; apply List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
        simp only [List.length_ofFn] at hi1
        simp only [List.getElem_ofFn]
        congr 2; ext; simp [revPerm]; omega
    · congr 2; ext; simp [revPerm]

/-- **Real Symmetric Staircase Nonvanishing**: for every $m \ge 1$,
`alternatingTraceForm ℝ (2 * m + 1) (4 * m + 1) (symmStaircase m hm) ≠ 0`
(`\label{thm:br-twi-staircase}`). -/
theorem alternatingTraceForm_symmStaircase_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    alternatingTraceForm ℝ (2 * m + 1) (4 * m + 1) (symmStaircase m hm) ≠ 0 := by
  let j := 2 * m + 1
  have hj : 2 ≤ j := by omega
  have h4m : 4 * m + 1 = 2 * j - 1 := by omega
  have hsum_dir := alternatingTraceForm_symmStaircase_expand hm
  have hfalse : symmOrient j hj (fun _ ↦ false) = forwardStaircase ℝ j hj := funext fun t ↦ by
    change (if ht : t.1 < j then if (false : Bool) = true then _ else _ else _) =
      if ht : t.1 < j then _ else _
    split_ifs <;> first | exact False.elim ‹_› | rfl
  have htrue : symmOrient j hj (fun _ ↦ true) = fun t ↦ (forwardStaircase ℝ j hj t)ᵀ :=
    funext fun t ↦ by
      change (if ht : t.1 < j then _ else _) = (if ht : t.1 < j then _ else _)ᵀ
      split_ifs with ht <;> simp [Matrix.transpose_sub]
  have htr_same : alternatingTraceForm ℝ j (2 * j - 1) (symmOrient j hj (fun _ ↦ true)) =
      alternatingTraceForm ℝ j (2 * j - 1) (forwardStaircase ℝ j hj) := by
    rw [htrue, alternatingTraceForm_apply, alternatingTraceForm_apply]
    let e := Equiv.mulRight (revPerm (2 * j - 1))
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hrev : Equiv.Perm.sign (revPerm (2 * j - 1)) = 1 := Units.ext <| by
      rw [sign_revPerm_two_mul_sub_one (by omega : 1 ≤ j)]
      exact Even.neg_one_pow ⟨m, by omega⟩
    simp only [e, Equiv.coe_mulRight, map_mul, hrev, mul_one]
    congr 1
    have hcomp : ((fun t ↦ (forwardStaircase ℝ j hj t)ᵀ) ∘ ⇑(σ * revPerm (2 * j - 1))) =
        fun t ↦ ((forwardStaircase ℝ j hj ∘ σ) (revPerm (2 * j - 1) t))ᵀ := rfl
    rw [hcomp, ← orderedMatrixProd_transpose_rev, Matrix.trace_transpose]
  have hpair : ∑ dir : Fin j → Bool, alternatingTraceForm ℝ j (2 * j - 1) (symmOrient j hj dir) =
      2 * alternatingTraceForm ℝ j (2 * j - 1) (forwardStaircase ℝ j hj) := by
    rw [Finset.sum_eq_add (fun _ ↦ false) (fun _ ↦ true)
      (fun h ↦ Bool.noConfusion (congrFun h ⟨0, by omega⟩))
      (fun dir _ h ↦ alternatingTraceForm_symmOrient_nonconst hj dir h.1 h.2)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))), hfalse, htr_same]
    ring
  obtain ⟨ε, hε⟩ := alternatingTraceForm_forwardStaircase ℝ hj
  have hne : alternatingTraceForm ℝ j (2 * j - 1) (symmStaircase m hm ∘ finCongr h4m.symm) ≠ 0 := by
    rw [hsum_dir, hpair, hε, zsmul_eq_mul]
    have hε_ne : ((ε : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero ε)
    have hnat_ne : ((j * (2 * j - 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact mul_ne_zero two_ne_zero (mul_ne_zero hε_ne hnat_ne)
  intro h0; apply hne
  have hdom : alternatingTraceForm ℝ j (2 * j - 1) (symmStaircase m hm ∘ finCongr h4m.symm) =
      alternatingTraceForm ℝ j (4 * m + 1) (symmStaircase m hm) := by
    rw [alternatingTraceForm_apply, alternatingTraceForm_apply]
    let eP := Equiv.permCongr (finCongr h4m)
    rw [← eP.symm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show eP.symm σ = Equiv.permCongr (finCongr h4m).symm σ from rfl,
      Equiv.Perm.sign_permCongr]
    congr 1
    simp only [orderedMatrixProd_def]
    congr 2; apply List.ext_getElem (by simp [h4m])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, Function.comp_apply, Equiv.permCongr_apply, finCongr_apply]
    exact congrArg (symmStaircase m hm) (congrArg (Fin.cast h4m.symm) (congrArg σ (Fin.ext rfl)))
  exact hdom.trans h0


theorem isCycleStaircase_symmStaircase {m : ℕ} (hm : 1 ≤ m) :
    IsCycleStaircase (show 2 ≤ 2 * m + 1 by omega)
      (symmStaircase m hm ∘ finCongr (show 2 * (2 * m + 1) - 1 = 4 * m + 1 by omega)) := by
  refine ⟨fun t ht x y hne ↦ ?_, fun t ht x y hne ↦ ?_⟩
  · simp only [Function.comp_apply, symmStaircase, finCongr_apply, Fin.val_cast, ht,
      ↓reduceDIte] at hne
    rcases (symmUnit_apply_ne_zero_iff _ _ _ _).mp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  · simp only [Function.comp_apply, symmStaircase, finCongr_apply, Fin.val_cast,
      show ¬ t.1 < 2 * m + 1 by omega, ↓reduceDIte, Matrix.sub_apply, Matrix.single_apply] at hne
    by_contra hxy
    have h1 : ¬ ((⟨t.1 - (2 * m + 1), by omega⟩ : Fin (2 * m + 1)) = x ∧
        (⟨t.1 - (2 * m + 1), by omega⟩ : Fin (2 * m + 1)) = y) := fun h ↦ hxy (h.1.symm.trans h.2)
    have h2 : ¬ ((⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = x ∧
        (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = y) := fun h ↦ hxy (h.1.symm.trans h.2)
    simp [h1, h2] at hne


/-! ### 3. Stable Linear Independence of `hermTraceWedge` and `realTraceWedge` ($q < N$) -/

private theorem complexify_eq_on_sl_of_eq_on_herm {N q : ℕ}
    (Ψ₁ Ψ₂ : Matrix (Fin N) (Fin N) ℂ [⋀^Fin q]→ₗ[ℂ] ℂ)
    (heq : ∀ X : Fin q → hermCartanSpace N, Ψ₁ (fun t ↦ (X t).1) = Ψ₂ (fun t ↦ (X t).1))
    (Z : Fin q → Matrix (Fin N) (Fin N) ℂ) (htr : ∀ t, (Z t).trace = 0) :
    Ψ₁ Z = Ψ₂ Z := by
  suffices hstep : ∀ (m : ℕ), m ≤ q → ∀ W : Fin q → Matrix (Fin N) (Fin N) ℂ,
      (∀ t : Fin q, t.1 < m → (W t).trace = 0) →
      (∀ t : Fin q, m ≤ t.1 → W t ∈ hermCartanSpace N) → Ψ₁ W = Ψ₂ W from
    hstep q le_rfl Z (fun t _ ↦ htr t) (fun t ht ↦ False.elim (by omega))
  intro m; induction m with
  | zero =>
    intro _ W _ hW; exact heq (fun t ↦ ⟨W t, hW t (Nat.zero_le _)⟩)
  | succ m ih =>
    intro hm W hlo hhi
    let t₀ : Fin q := ⟨m, hm⟩
    let H₁ : Matrix (Fin N) (Fin N) ℂ := ((2 : ℂ)⁻¹) • (W t₀ + (W t₀)ᴴ)
    let H₂ : Matrix (Fin N) (Fin N) ℂ := ((-Complex.I) * (2 : ℂ)⁻¹) • (W t₀ - (W t₀)ᴴ)
    have hH₁ : H₁ ∈ hermCartanSpace N := by
      refine ⟨?_, ?_⟩
      · change H₁ᴴ = H₁; simp [H₁, Matrix.conjTranspose_add, add_comm]
      · simp [H₁, Matrix.trace_add, Matrix.trace_conjTranspose, hlo t₀ (Nat.lt_succ_self m)]
    have hH₂ : H₂ ∈ hermCartanSpace N := by
      refine ⟨?_, ?_⟩
      · change H₂ᴴ = H₂
        simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, star_mul', star_inv₀, star_ofNat, star_neg,
          Complex.star_def, Complex.conj_I, neg_neg]
        ext u v; simp; ring
      · simp [H₂, Matrix.trace_sub, Matrix.trace_conjTranspose, hlo t₀ (Nat.lt_succ_self m)]
    have hdecomp : W t₀ = H₁ + Complex.I • H₂ := by
      ext u v; simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
    conv_lhs => rw [← Function.update_eq_self t₀ W, hdecomp]
    conv_rhs => rw [← Function.update_eq_self t₀ W, hdecomp]
    rw [Ψ₁.map_update_add, Ψ₁.map_update_smul W t₀ Complex.I H₂,
      Ψ₂.map_update_add, Ψ₂.map_update_smul W t₀ Complex.I H₂]
    have hupd : ∀ H ∈ hermCartanSpace N,
        Ψ₁ (Function.update W t₀ H) = Ψ₂ (Function.update W t₀ H) := fun H hH ↦
      ih (by omega) _ (fun t ht ↦ by
        rw [Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl m ht)]
        exact hlo t (Nat.lt_succ_of_lt ht))
        (fun t ht ↦ by
          by_cases h : t = t₀
          · subst h; rw [Function.update_self]; exact hH
          · rw [Function.update_of_ne h]
            have : t.1 ≠ m := Fin.val_ne_of_ne h; exact hhi t (by omega))
    rw [hupd H₁ hH₁, hupd H₂ hH₂]

private theorem listSum_le_listDeg (L : List ℕ) (hL : ∀ j ∈ L, 2 ≤ j) :
    listSum L ≤ listDeg (fun j ↦ 2 * j - 1) L := by
  induction L with
  | nil => exact le_rfl
  | cons j r ih =>
    have hj := hL j List.mem_cons_self
    have hr := ih fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)
    change j + listSum r ≤ (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) r; omega

private theorem blockTuple_trace_zero {K : Type*} [CommRing K] :
    ∀ {N : ℕ} (M : List ℕ) (hM2 : ∀ j ∈ M, 2 ≤ j) (hMs : listSum M ≤ N)
      (BM : ∀ a : Fin M.length, Fin (2 * M[a] - 1) → Matrix (Fin M[a]) (Fin M[a]) K),
      (∀ a s, (BM a s).trace = 0) → ∀ u, (blockTuple M hM2 hMs BM u).trace = 0
  | _, [], _, _, _, _, u => Fin.elim0 u
  | N, j :: r, hM2, hMs, BM, hBM, u => by
    change Matrix.trace (if hu : u.1 < 2 * j - 1 then _ else _) = 0
    split_ifs with hu
    · rw [embedMatBlock_trace]; exact hBM ⟨0, Nat.zero_lt_succ _⟩ _
    · rw [embedMatBlock_trace]
      exact blockTuple_trace_zero r (fun k hk ↦ hM2 k (List.mem_cons_of_mem _ hk))
        (by rw [listSum_cons] at hMs; omega) (fun a ↦ BM a.succ) (fun a s ↦ hBM a.succ s) _

private theorem blockTuple_mem_cartan :
    ∀ {N : ℕ} (M : List ℕ) (hM2 : ∀ j ∈ M, 2 ≤ j) (hMs : listSum M ≤ N)
      (BM : ∀ a : Fin M.length, Fin (2 * M[a] - 1) → Matrix (Fin M[a]) (Fin M[a]) ℝ),
      (∀ (a : Fin M.length) (s : Fin (2 * M[a] - 1)), (BM a s)ᵀ = BM a s ∧ (BM a s).trace = 0) →
      ∀ u, blockTuple M hM2 hMs BM u ∈ compactDualCartanSubmodule N
  | _, [], _, _, _, _, u => Fin.elim0 u
  | N, j :: r, hM2, hMs, BM, hBM, u => by
    change (if hu : u.1 < 2 * j - 1 then _ else _) ∈ compactDualCartanSubmodule N
    split_ifs with hu
    · rw [mem_compactDualCartanSubmodule_iff, embedMatBlock_transpose, embedMatBlock_trace]
      have h0 := hBM ⟨0, Nat.zero_lt_succ _⟩ ⟨u.1, hu⟩
      exact ⟨congrArg (embedMatBlock 0 _) h0.1, h0.2⟩
    · rw [mem_compactDualCartanSubmodule_iff, embedMatBlock_transpose, embedMatBlock_trace]
      have hrec := (mem_compactDualCartanSubmodule_iff _ _).mp <|
        blockTuple_mem_cartan (N := N - j) r (fun k hk ↦ hM2 k (List.mem_cons_of_mem _ hk))
          (by rw [listSum_cons] at hMs; omega) (fun a ↦ BM a.succ) (fun a s ↦ hBM a.succ s)
          ⟨u.1 - (2 * j - 1), by
            have : u.1 < (2 * j - 1) + listDeg (fun j ↦ 2 * j - 1) r := u.2; omega⟩
      exact ⟨congrArg (embedMatBlock j _) hrec.1, hrec.2⟩

private theorem altTraceWedge_eq_hermTraceWedge_scale (N : ℕ) (L : List ℕ) (hL : ∀ j ∈ L, 2 ≤ j) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ X : Fin (listDeg (fun j ↦ 2 * j - 1) L) → hermCartanSpace N,
      iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℂ N (2 * j - 1)) L
        (fun t ↦ (X t).1) =
        c * ((hermTraceWedge N L).domDomCongr (finCongr (oddTraceDeg_eq_listDeg L)) X : ℂ) := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, fun _ ↦ by change (1 : ℂ) = 1 * (1 : ℝ); norm_num⟩
  | cons j rest ih =>
    have hj : 2 ≤ j := hL j List.mem_cons_self
    obtain ⟨c', hc', ih_eval⟩ := ih fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)
    refine ⟨Complex.I ^ (j - 1) * c', mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hc', fun X ↦ ?_⟩
    let dFn : ℕ → ℕ := fun k ↦ 2 * k - 1
    let X' : Fin ((2 * j - 1) + listDeg dFn rest) → hermCartanSpace N := X
    have hq_eq : (2 * j - 1) + oddTraceDeg rest = (2 * j - 1) + listDeg dFn rest :=
      congrArg ((2 * j - 1) + ·) (oddTraceDeg_eq_listDeg rest)
    change altWedge (2 * j - 1) (listDeg dFn rest) (alternatingTraceForm ℂ N (2 * j - 1))
        (iterAltWedge dFn (fun k ↦ alternatingTraceForm ℂ N (2 * k - 1)) rest)
        (fun t ↦ (X' t).1) =
      (Complex.I ^ (j - 1) * c') *
        (altWedge (2 * j - 1) (oddTraceDeg rest) (hermTraceSubspace N j) (hermTraceWedge N rest)
          (X' ∘ finCongr hq_eq) : ℂ)
    have hfac_ne : (((2 * j - 1).factorial * (listDeg dFn rest).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
    apply mul_left_cancel₀ hfac_ne
    have hfac_eq : (2 * j - 1).factorial * (listDeg dFn rest).factorial =
        (2 * j - 1).factorial * (oddTraceDeg rest).factorial := by
      rw [oddTraceDeg_eq_listDeg]
    rw [altWedge_mul_factorial_apply,
      show (((2 * j - 1).factorial * (listDeg dFn rest).factorial : ℕ) : ℂ) *
          ((Complex.I ^ (j - 1) * c') * _) =
        (Complex.I ^ (j - 1) * c') *
          ((((2 * j - 1).factorial * (oddTraceDeg rest).factorial : ℕ) : ℝ) *
            altWedge (2 * j - 1) (oddTraceDeg rest) (hermTraceSubspace N j)
              (hermTraceWedge N rest) (X' ∘ finCongr hq_eq) : ℝ) by
        rw [hfac_eq]; push_cast; ring,
      altWedge_mul_factorial_apply, Complex.ofReal_sum, Finset.mul_sum]
    let eC := Equiv.permCongr (finCongr hq_eq)
    rw [← eC.symm.sum_comp]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show eC.symm σ = Equiv.permCongr (finCongr hq_eq).symm σ from rfl,
      Equiv.Perm.sign_permCongr]
    have h1 := alternatingTraceForm_eq_I_pow_mul_borelHermitianPairing N (by omega : 1 ≤ j)
      (fun i ↦ (X' (σ (Fin.castAdd (listDeg dFn rest) i))).1) (fun i ↦ (X' _).2.1)
    have h2 := ih_eval (fun k ↦ X' (σ (Fin.natAdd (2 * j - 1) k)))
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * (alternatingTraceForm ℂ N (2 * j - 1) _ * _) = _
    rw [h1, h2]
    have harg1 : (fun i : Fin (2 * j - 1) ↦ X' (σ (Fin.castAdd (listDeg dFn rest) i))) =
        fun i ↦ (X' ∘ finCongr hq_eq)
          (Equiv.permCongr (finCongr hq_eq).symm σ (Fin.castAdd (oddTraceDeg rest) i)) :=
      funext fun i ↦ by simp [Equiv.permCongr_apply]
    have harg2 : (fun k : Fin (listDeg dFn rest) ↦ X' (σ (Fin.natAdd (2 * j - 1) k))) ∘
          finCongr (oddTraceDeg_eq_listDeg rest) =
        fun k ↦ (X' ∘ finCongr hq_eq)
          (Equiv.permCongr (finCongr hq_eq).symm σ (Fin.natAdd (2 * j - 1) k)) :=
      funext fun k ↦ by
        simp only [Function.comp_apply, Equiv.permCongr_apply, finCongr_apply]
        exact congrArg X' (congrArg σ (Fin.ext (by simp)))
    simp only [AlternatingMap.domDomCongr_apply]
    rw [← harg1, harg2]
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((Complex.I ^ (j - 1) * (hermTraceSubspace N j _ : ℂ)) *
          (c' * (hermTraceWedge N rest _ : ℂ))) = _
    push_cast; ring

/-- **Stable Linear Independence of Unitary Odd Trace Wedges ($q < N$)**: the sorted `Finset`
wedges `unitaryWedgeBasisVec N q` are `ℝ`-linearly independent for every $q < N$
(`\label{thm:br-twi-linindep}`). -/
theorem linearIndependent_hermTraceWedge {N q : ℕ} (hq : q < N) :
    LinearIndependent ℝ (unitaryWedgeBasisVec N q) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum S₀ hS₀
  let L₀ := S₀.1.sort (· ≤ ·)
  have hL₀_pw : L₀.Pairwise (· < ·) := by
    have h1 := S₀.1.pairwise_sort (· ≤ ·); have hnd := S₀.1.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
        (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij))
  have hL₀2 : ∀ j ∈ L₀, 2 ≤ j := fun j hj ↦ (S₀.2.1 j ((Finset.mem_sort (· ≤ ·)).mp hj)).1
  have hL₀q : listDeg (fun j ↦ 2 * j - 1) L₀ = q :=
    (listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S₀.1).trans S₀.2.2
  have hL₀sum : listSum L₀ ≤ N := le_trans (listSum_le_listDeg L₀ hL₀2) (by omega)
  let B₀ : ∀ a : Fin L₀.length, Fin (2 * L₀[a] - 1) → Matrix (Fin L₀[a]) (Fin L₀[a]) ℂ :=
    fun a ↦ forwardStaircase ℂ L₀[a] (hL₀2 L₀[a] (List.getElem_mem a.2))
  let V₀ : Fin q → Matrix (Fin N) (Fin N) ℂ :=
    blockTuple L₀ hL₀2 hL₀sum B₀ ∘ finCongr hL₀q.symm
  have hscale : ∀ S : UnitaryWedgeIndex N q, ∃ c : ℂ, c ≠ 0 ∧
      ∀ X : Fin q → hermCartanSpace N,
        (iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℂ N (2 * j - 1))
          (S.1.sort (· ≤ ·))).domDomCongr
            (finCongr ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2))
          (fun t ↦ (X t).1) = c * (unitaryWedgeBasisVec N q S X : ℂ) := fun S ↦ by
    obtain ⟨c, hc, hev⟩ := altTraceWedge_eq_hermTraceWedge_scale N (S.1.sort (· ≤ ·))
      (fun j hj ↦ (S.2.1 j ((Finset.mem_sort (· ≤ ·)).mp hj)).1)
    refine ⟨c, hc, fun X ↦ ?_⟩
    have h1 := hev (X ∘ finCongr ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2))
    rw [AlternatingMap.domDomCongr_apply] at h1 ⊢
    exact h1.trans (congrArg (c * ·) (congrArg Complex.ofReal
      (congrArg (hermTraceWedge N (S.1.sort (· ≤ ·)))
        (funext fun t ↦ congrArg X (Fin.ext (by simp))))))
  choose cS hcS hS_ev using hscale
  let Ψ : Matrix (Fin N) (Fin N) ℂ [⋀^Fin q]→ₗ[ℂ] ℂ :=
    ∑ S ∈ s, ((g S : ℂ) * (cS S)⁻¹) •
      (iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℂ N (2 * j - 1))
        (S.1.sort (· ≤ ·))).domDomCongr
          (finCongr ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2))
  have hΨ_herm : ∀ X : Fin q → hermCartanSpace N, Ψ (fun t ↦ (X t).1) = 0 := fun X ↦ by
    simp only [Ψ, sum_apply, smul_apply, smul_eq_mul, hS_ev]
    have h1 : ∑ S ∈ s, ((g S : ℂ) * (cS S)⁻¹) * (cS S * (unitaryWedgeBasisVec N q S X : ℂ)) =
        ((∑ S ∈ s, g S * unitaryWedgeBasisVec N q S X : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Complex.ofReal_mul, ← mul_assoc, mul_assoc (g S : ℂ), inv_mul_cancel₀ (hcS S), mul_one]
    rw [h1]
    have h0 := AlternatingMap.congr_fun hsum X
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at h0
    rw [h0, Complex.ofReal_zero]
  have hV₀_tr : ∀ t : Fin q, (V₀ t).trace = 0 := fun t ↦
    blockTuple_trace_zero L₀ hL₀2 hL₀sum B₀ (fun a s ↦ forwardStaircase_trace_zero ℂ _ s) _
  have hΨ_V₀ : Ψ V₀ = 0 :=
    complexify_eq_on_sl_of_eq_on_herm Ψ 0 (fun X ↦ by simp [hΨ_herm]) V₀ hV₀_tr
  simp only [Ψ, sum_apply, smul_apply, smul_eq_mul, AlternatingMap.domDomCongr_apply] at hΨ_V₀
  rw [Finset.sum_eq_single S₀] at hΨ_V₀
  · have hdiag := (blockDiagonal_iterAltWedge L₀ L₀ hL₀_pw hL₀_pw hL₀2 hL₀2 hL₀q hL₀q hL₀sum B₀
      (fun a ↦ isCycleStaircase_forwardStaircase _)).2 rfl
    have hval_ne :
        (∏ a : Fin L₀.length, alternatingTraceForm ℂ L₀[a] (2 * L₀[a] - 1) (B₀ a)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      obtain ⟨ε, hε⟩ := alternatingTraceForm_forwardStaircase ℂ (hL₀2 L₀[a] (List.getElem_mem a.2))
      rw [show B₀ a = forwardStaircase ℂ L₀[a] _ from rfl, hε, zsmul_eq_mul]
      exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero ε))
        (Nat.cast_ne_zero.mpr (by
          have := hL₀2 L₀[a] (List.getElem_mem a.2)
          exact Nat.mul_ne_zero (by omega) (by omega)))
    have hsub : (iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℂ N (2 * j - 1)) L₀)
        (V₀ ∘ finCongr ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S₀.1).trans S₀.2.2)) ≠ 0 := by
      rw [show V₀ ∘ finCongr ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S₀.1).trans S₀.2.2) =
          V₀ ∘ finCongr hL₀q from rfl]
      rwa [hdiag]
    have hc0 : (g S₀ : ℂ) * (cS S₀)⁻¹ = 0 := (mul_eq_zero.mp hΨ_V₀).resolve_right hsub
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (hcS S₀)))
  · intro S _ hne
    have hL_pw : (S.1.sort (· ≤ ·)).Pairwise (· < ·) := by
      have h1 := S.1.pairwise_sort (· ≤ ·); have hnd := S.1.sort_nodup (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
          (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij))
    have hL_ne : S.1.sort (· ≤ ·) ≠ L₀ := fun hEq ↦ hne <| Subtype.ext <| by
      ext x; rw [← Finset.mem_sort (· ≤ ·), hEq, Finset.mem_sort]
    have h0 := (blockDiagonal_iterAltWedge L₀ (S.1.sort (· ≤ ·)) hL₀_pw hL_pw hL₀2
      (fun j hj ↦ (S.2.1 j ((Finset.mem_sort (· ≤ ·)).mp hj)).1) hL₀q
      ((listDeg_sort_eq_sum (fun j ↦ 2 * j - 1) S.1).trans S.2.2) hL₀sum B₀
      (fun a ↦ isCycleStaircase_forwardStaircase _)).1 hL_ne
    rw [h0, mul_zero]
  · intro habs; exact False.elim (habs hS₀)

private theorem alternatingTraceForm_reindex_symmStaircase {m j : ℕ} (hm : 1 ≤ m)
    (hj : j = 2 * m + 1) (hd : 2 * j - 1 = 4 * m + 1) :
    alternatingTraceForm ℝ j (2 * j - 1)
      (fun t ↦ Matrix.reindex (finCongr hj.symm) (finCongr hj.symm)
        (symmStaircase m hm (finCongr hd t))) =
    alternatingTraceForm ℝ (2 * m + 1) (4 * m + 1) (symmStaircase m hm) := by
  subst hj
  have h1 : (fun t : Fin (2 * (2 * m + 1) - 1) ↦
      Matrix.reindex (finCongr rfl) (finCongr rfl) (symmStaircase m hm (finCongr hd t))) =
      fun t ↦ symmStaircase m hm (finCongr hd t) := funext fun t ↦ by
    ext x y; simp [Matrix.reindex_apply]
  rw [h1]; clear h1
  revert hd; generalize 2 * (2 * m + 1) - 1 = d; rintro rfl; rfl

/-- **Stable Linear Independence of Real Orthogonal Odd Trace Wedges ($q < N$)**: the sorted
`Finset` wedges `orthogWedgeBasisVec N q` are `ℝ`-linearly independent for every $q < N$
(`\label{thm:br-twi-linindep}`). -/
theorem linearIndependent_realTraceWedge {N q : ℕ} (hq : q < N) :
    LinearIndependent ℝ (orthogWedgeBasisVec N q) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum S₀ hS₀
  let M₀ := S₀.1.sort (· ≤ ·)
  let L₀ := M₀.map (fun m ↦ 2 * m + 1)
  have hM₀_pw : M₀.Pairwise (· < ·) := by
    have h1 := S₀.1.pairwise_sort (· ≤ ·); have hnd := S₀.1.sort_nodup (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
        (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij))
  have hL₀_pw : L₀.Pairwise (· < ·) :=
    List.pairwise_map.mpr (hM₀_pw.imp fun h ↦ by omega)
  have hM₀1 : ∀ m ∈ M₀, 1 ≤ m := fun m hm ↦ (S₀.2.1 m ((Finset.mem_sort (· ≤ ·)).mp hm)).1
  have hL₀2 : ∀ j ∈ L₀, 2 ≤ j := fun j hj ↦ by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj; have := hM₀1 m hm; omega
  have hdeg_map : ∀ M : List ℕ,
      listDeg (fun j ↦ 2 * j - 1) (M.map fun m ↦ 2 * m + 1) = realTraceDeg M := by
    intro M; induction M with
    | nil => rfl
    | cons m r ih =>
      change (2 * (2 * m + 1) - 1) + listDeg (fun j ↦ 2 * j - 1) (r.map fun m ↦ 2 * m + 1) =
        (4 * m + 1) + realTraceDeg r
      rw [ih]; omega
  have hL₀q : listDeg (fun j ↦ 2 * j - 1) L₀ = q :=
    (hdeg_map M₀).trans ((realTraceDeg_eq_listDeg _).trans
      ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S₀.1).trans S₀.2.2))
  have hL₀sum : listSum L₀ ≤ N := le_trans (listSum_le_listDeg L₀ hL₀2) (by omega)
  let B₀ : ∀ a : Fin L₀.length, Fin (2 * L₀[a] - 1) → Matrix (Fin L₀[a]) (Fin L₀[a]) ℝ := fun a ↦
    have haM : a.1 < M₀.length := by simpa [L₀] using a.2
    have hL_eq : L₀[a] = 2 * M₀[a.1] + 1 := by simp [L₀]
    have h1 : 1 ≤ M₀[a.1] := hM₀1 M₀[a.1] (List.getElem_mem haM)
    fun t ↦ Matrix.reindex (finCongr hL_eq.symm) (finCongr hL_eq.symm)
      (symmStaircase M₀[a.1] h1 (finCongr (by omega) t))
  have hB₀_cs : ∀ a : Fin L₀.length,
      IsCycleStaircase (hL₀2 L₀[a] (List.getElem_mem a.2)) (B₀ a) := by
    intro a
    have haM : a.1 < M₀.length := by simpa [L₀] using a.2
    have hL_eq : L₀[a] = 2 * M₀[a.1] + 1 := by simp [L₀]
    have h1 : 1 ≤ M₀[a.1] := hM₀1 M₀[a.1] (List.getElem_mem haM)
    have hcs := isCycleStaircase_symmStaircase h1
    refine ⟨fun t ht x y hne ↦ ?_, fun t ht x y hne ↦ ?_⟩
    · have h' := hcs.1 (finCongr (by omega) t) (by simpa [hL_eq] using ht)
        (finCongr hL_eq x) (finCongr hL_eq y) (by simpa [B₀, Matrix.reindex_apply] using hne)
      simpa [hL_eq] using h'
    · have h' := hcs.2 (finCongr (by omega) t) (by simpa [hL_eq] using ht)
        (finCongr hL_eq x) (finCongr hL_eq y) (by simpa [B₀, Matrix.reindex_apply] using hne)
      exact (finCongr hL_eq).injective h'
  have hB₀_mem : ∀ a s, B₀ a s ∈ compactDualCartanSubmodule L₀[a] := by
    intro a s
    have haM : a.1 < M₀.length := by simpa [L₀] using a.2
    have hL_eq : L₀[a] = 2 * M₀[a.1] + 1 := by simp [L₀]
    have h1 : 1 ≤ M₀[a.1] := hM₀1 M₀[a.1] (List.getElem_mem haM)
    have hm := symmStaircase_mem_cartan h1 (finCongr (by omega) s)
    rw [mem_compactDualCartanSubmodule_iff] at hm ⊢
    refine ⟨?_, ?_⟩
    · dsimp only [B₀]; rw [Matrix.transpose_reindex, hm.1]
    · simp only [B₀, Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Equiv.sum_comp (finCongr hL_eq)
        (fun i ↦ symmStaircase M₀[a.1] h1 (finCongr (by omega) s) i i)).trans hm.2
  let V₀ : Fin q → Matrix (Fin N) (Fin N) ℝ :=
    blockTuple L₀ hL₀2 hL₀sum B₀ ∘ finCongr hL₀q.symm
  have hV₀_mem : ∀ t : Fin q, V₀ t ∈ compactDualCartanSubmodule N := fun t ↦
    blockTuple_mem_cartan L₀ hL₀2 hL₀sum B₀
      (fun a s ↦ (mem_compactDualCartanSubmodule_iff _ _).mp (hB₀_mem a s)) _
  have hwedge_map : ∀ (M : List ℕ) (X : Fin (realTraceDeg M) → compactDualCartanSubmodule N),
      realTraceWedge N M X =
        iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℝ N (2 * j - 1))
          (M.map fun m ↦ 2 * m + 1) (fun t ↦ (X (finCongr (hdeg_map M) t)).1) := by
    intro M; induction M with
    | nil => intro _; rfl
    | cons m rest ih =>
      intro X
      have h1 : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
      let X' : Fin ((4 * m + 1) + realTraceDeg rest) → compactDualCartanSubmodule N := X
      have hq_eq : (2 * (2 * m + 1) - 1) +
            listDeg (fun j ↦ 2 * j - 1) (rest.map fun k ↦ 2 * k + 1) =
          (4 * m + 1) + realTraceDeg rest := by rw [h1, hdeg_map]
      change altWedge (4 * m + 1) (realTraceDeg rest) (realTraceSubspace N (4 * m + 1))
          (realTraceWedge N rest) X' =
        altWedge (2 * (2 * m + 1) - 1)
          (listDeg (fun j ↦ 2 * j - 1) (rest.map fun k ↦ 2 * k + 1))
          (alternatingTraceForm ℝ N (2 * (2 * m + 1) - 1))
          (iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℝ N (2 * j - 1))
            (rest.map fun k ↦ 2 * k + 1)) (fun t ↦ (X' (finCongr hq_eq t)).1)
      have hfac_ne : (((4 * m + 1).factorial * (realTraceDeg rest).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)).ne'
      apply mul_left_cancel₀ hfac_ne
      rw [altWedge_mul_factorial_apply,
        show (4 * m + 1).factorial * (realTraceDeg rest).factorial =
          (2 * (2 * m + 1) - 1).factorial *
            (listDeg (fun j ↦ 2 * j - 1) (rest.map fun k ↦ 2 * k + 1)).factorial by
              rw [h1, hdeg_map],
        altWedge_mul_factorial_apply]
      let eC := Equiv.permCongr (finCongr hq_eq)
      rw [← eC.symm.sum_comp]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show eC.symm σ = Equiv.permCongr (finCongr hq_eq).symm σ from rfl,
        Equiv.Perm.sign_permCongr]
      congr 1; congr 1
      · rw [realTraceSubspace_apply]
        have heq : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (Y : Fin d₁ → Matrix (Fin N) (Fin N) ℝ),
            alternatingTraceForm ℝ N d₁ Y = alternatingTraceForm ℝ N d₂ (Y ∘ finCongr hd.symm) := by
          intro d₁ d₂ hd Y; subst hd; rfl
        rw [heq (4 * m + 1) (2 * (2 * m + 1) - 1) h1.symm]
        refine congrArg (alternatingTraceForm ℝ N _) (funext fun i ↦ ?_)
        simp only [Function.comp_apply, Equiv.permCongr_apply, finCongr_apply]
        exact congrArg (fun u ↦ (X' u).1) (congrArg σ (Fin.ext (by simp)))
      · rw [ih]
        refine congrArg _ (funext fun k ↦ ?_)
        simp only [Equiv.permCongr_apply, finCongr_apply]
        exact congrArg (fun u ↦ (X' u).1) (congrArg σ (Fin.ext (by simp [h1])))
  have heval := AlternatingMap.congr_fun hsum (fun t ↦ ⟨V₀ t, hV₀_mem t⟩)
  simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply] at heval
  have heval' : (∑ i ∈ s, g i * realTraceWedge N (i.1.sort (· ≤ ·))
      ((fun t ↦ ⟨V₀ t, hV₀_mem t⟩) ∘ finCongr ((realTraceDeg_eq_listDeg _).trans
        ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) i.1).trans i.2.2)))) = 0 := heval
  rw [Finset.sum_eq_single S₀] at heval'
  · rw [hwedge_map M₀] at heval'
    have hdiag := (blockDiagonal_iterAltWedge L₀ L₀ hL₀_pw hL₀_pw hL₀2 hL₀2 hL₀q hL₀q hL₀sum B₀
      hB₀_cs).2 rfl
    have hval_ne :
        (∏ a : Fin L₀.length, alternatingTraceForm ℝ L₀[a] (2 * L₀[a] - 1) (B₀ a)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      have haM : a.1 < M₀.length := by simpa [L₀] using a.2
      have hL_eq : L₀[a] = 2 * M₀[a.1] + 1 := by simp [L₀]
      have h1 : 1 ≤ M₀[a.1] := hM₀1 M₀[a.1] (List.getElem_mem haM)
      rw [show alternatingTraceForm ℝ L₀[a] (2 * L₀[a] - 1) (B₀ a) =
          alternatingTraceForm ℝ (2 * M₀[a.1] + 1) (4 * M₀[a.1] + 1)
            (symmStaircase M₀[a.1] h1) from
        alternatingTraceForm_reindex_symmStaircase h1 hL_eq (by omega)]
      exact alternatingTraceForm_symmStaircase_ne_zero h1
    have hsub :
        iterAltWedge (fun j ↦ 2 * j - 1) (fun j ↦ alternatingTraceForm ℝ N (2 * j - 1)) L₀
          (fun t ↦ V₀ (finCongr ((realTraceDeg_eq_listDeg _).trans
            ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S₀.1).trans S₀.2.2))
            (finCongr (hdeg_map M₀) t))) ≠ 0 := by
      have harg : (fun t ↦ V₀ (finCongr ((realTraceDeg_eq_listDeg _).trans
            ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S₀.1).trans S₀.2.2))
            (finCongr (hdeg_map M₀) t))) = V₀ ∘ finCongr hL₀q :=
        funext fun t ↦ congrArg V₀ (Fin.ext (by simp))
      rw [harg, hdiag]; exact hval_ne
    exact (mul_eq_zero.mp heval').resolve_right hsub
  · intro S _ hne
    let MS := S.1.sort (· ≤ ·)
    let LS := MS.map (fun m ↦ 2 * m + 1)
    have hMS_pw : MS.Pairwise (· < ·) := by
      have h1 := S.1.pairwise_sort (· ≤ ·); have hnd := S.1.sort_nodup (· ≤ ·)
      exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp h1 i j hi hj hij)
          (fun heq ↦ absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij))
    have hLS_pw : LS.Pairwise (· < ·) := List.pairwise_map.mpr (hMS_pw.imp fun h ↦ by omega)
    have hLS2 : ∀ j ∈ LS, 2 ≤ j := fun j hj ↦ by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
      have := (S.2.1 m ((Finset.mem_sort (· ≤ ·)).mp hm)).1; omega
    have hLSq : listDeg (fun j ↦ 2 * j - 1) LS = q :=
      (hdeg_map MS).trans ((realTraceDeg_eq_listDeg _).trans
        ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S.1).trans S.2.2))
    have hLS_ne : LS ≠ L₀ := fun hEq ↦ hne <| Subtype.ext <| by
      have hM_eq : MS = M₀ := List.map_injective_iff.mpr (fun a b h ↦ by omega) hEq
      ext x; rw [← Finset.mem_sort (· ≤ ·), show S.1.sort (· ≤ ·) = MS from rfl, hM_eq,
        Finset.mem_sort]
    have h0 := (blockDiagonal_iterAltWedge L₀ LS hL₀_pw hLS_pw hL₀2 hLS2 hL₀q hLSq hL₀sum B₀
      hB₀_cs).1 hLS_ne
    rw [hwedge_map MS]
    have harg : (fun t ↦ V₀ (finCongr ((realTraceDeg_eq_listDeg _).trans
          ((listDeg_sort_eq_sum (fun m ↦ 4 * m + 1) S.1).trans S.2.2))
          (finCongr (hdeg_map MS) t))) = V₀ ∘ finCongr hLSq :=
      funext fun t ↦ congrArg V₀ (Fin.ext (by simp))
    exact mul_eq_zero_of_right (g S)
      ((congrArg (iterAltWedge (fun j ↦ 2 * j - 1)
        (fun j ↦ alternatingTraceForm ℝ N (2 * j - 1)) LS) harg).trans h0)
  · intro habs; exact False.elim (habs hS₀)


end PaperLib.Algebra.KTheory.BorelRegulator.TraceWedgeIndependence
