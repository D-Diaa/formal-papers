/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ExcessGirth.Entropy
public import PaperLib.Combinatorics.SimpleGraph.ExcessGirth.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bollobás–Szemerédi Girth Upper Bound and $14/3$ Corollary

This module proves the Bollobás–Szemerédi (2002) girth upper bound for finite excess-$k$ simple
graphs (`SimpleGraph.girth_le_bollobasSzemeredi`,
`SimpleGraph.exists_isCycle_length_le_bollobasSzemeredi`) and its simplified $14/3$ logarithmic
corollary (`SimpleGraph.girth_le_fourteen_thirds_logb_two`,
`SimpleGraph.exists_isCycle_length_le_fourteen_thirds_logb_two`), by subdividing a weighted path
contraction into a Serre graph (`SimpleGraph.subdivSerre`) and applying the Alon–Hoory–Linial
non-backtracking walk entropy bound (`TauCeti.SerreGraph.entropy_bound_excess`). Concrete
non-vacuity and sharpness witnesses on `K₄`, `K₃`, and `K_{1,3}` are also provided.

## Main declarations

* `SimpleGraph.subdivSerre`, `SimpleGraph.subdivSerre_src`, `SimpleGraph.subdivSerre_rev`:
  uniformly subdivided finite Serre graph associated to a weighted path contraction.
* `SimpleGraph.exists_isCycle_of_subdiv`: lifts a cyclically reduced closed Serre path of
  positive length in `subdivSerre C m` to a simple cycle in `H` of length at most `a * p.length`.
* `SimpleGraph.girth_le_bollobasSzemeredi`,
  `SimpleGraph.exists_isCycle_length_le_bollobasSzemeredi`: Bollobás–Szemerédi girth upper bound
  `g(G) ≤ (2 (|V| + k) / (3 k)) (log₂ k + log₂ (log₂ k) + 4)` for `4 ≤ |V|`, `2 ≤ k`, and
  `G.IsExcess k`.
* `SimpleGraph.girth_le_fourteen_thirds_logb_two`,
  `SimpleGraph.exists_isCycle_length_le_fourteen_thirds_logb_two`: simplified corollary
  `g(G) ≤ 14 (|V| + k) log₂ k / (3 k)`.
* `SimpleGraph.isExcess_top_fin_four`, `SimpleGraph.girth_top_fin_four`,
  `SimpleGraph.isExcess_top_fin_three_zero`, `SimpleGraph.not_isExcess_top_fin_three_one`,
  `SimpleGraph.not_isExcess_starGraph_fin_four`, `SimpleGraph.isAcyclic_starGraph_fin_four`:
  concrete `[Nontrivial]` non-vacuity and separating witnesses.
-/

public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Analytic Helpers -/

section Helpers

private lemma logb_two_le_sub_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : Real.logb 2 x ≤ x - 1 := by
  have hxpos : 0 < x := by linarith
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [one_div, Real.log_inv] at h1; linarith
  have hstep := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 2 by linarith)
  rw [Real.log_div hxpos.ne' (by norm_num)] at hstep
  rw [Real.logb, div_le_iff₀ hlog2]; nlinarith

private lemma logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  by_cases h2 : 2 ≤ x
  · linarith [logb_two_le_sub_one_of_two_le h2]
  · have hlt := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith : x ≤ 2)
    rw [Real.logb_self_eq_one one_lt_two] at hlt; linarith

private lemma small_k_factor_gt_one {k : ℕ} (hk2 : 2 ≤ k) (hk4 : k ≤ 4) :
    (1 : ℝ) < (2 / (3 * (k : ℝ))) *
      (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4) := by
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · norm_num [Real.logb_self_eq_one one_lt_two]
  · have hlog3_gt : (3 : ℝ) / 2 < Real.logb 2 3 := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((3 : ℝ) / 2)]
    have := Real.logb_pos one_lt_two (by linarith : (1 : ℝ) < Real.logb 2 3)
    norm_num; nlinarith
  · have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, hlog4, Real.logb_self_eq_one one_lt_two]; norm_num

private lemma bollobas_szemeredi_arith {k : ℕ} (hk : 5 ≤ k) :
    let x := Real.logb 2 (k : ℝ); let t := x + 2
    ((t + 1) / t) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 1 + 1 / t ≤
      x + Real.logb 2 x + 4 := by
  intro x t
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_gt2 : (2 : ℝ) < x := by
    have h4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [← h4]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by exact_mod_cast (show 4 < k by omega))
  have ht_pos : (0 : ℝ) < t := by dsimp [t]; linarith
  have h3t2_pos : (0 : ℝ) < 3 * t + 2 := by dsimp [t]; linarith
  rw [Real.logb_mul hk_pos.ne' h3t2_pos.ne']
  have hid : ((t + 1) / t) * (x + Real.logb 2 (3 * t + 2)) - 1 + 1 / t =
      x + Real.logb 2 (3 * t + 2) + (Real.logb 2 (3 * t + 2) - 1) / t := by
    dsimp [t]; field_simp; ring
  rw [hid]
  have h1 : Real.logb 2 (3 * t + 2) ≤ Real.logb 2 x + 3 := by
    have hle := Real.logb_le_logb_of_le one_lt_two h3t2_pos
      (by dsimp [t]; linarith : 3 * t + 2 ≤ 8 * x)
    rw [Real.logb_mul (by norm_num) (by linarith),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two] at hle
    norm_num at hle; linarith
  have h2 : (Real.logb 2 (3 * t + 2) - 1) / t ≤ 1 := by
    rw [div_le_one ht_pos]
    have hle4 := Real.logb_le_logb_of_le one_lt_two h3t2_pos
      (by dsimp [t]; linarith : 3 * t + 2 ≤ 4 * t)
    rw [Real.logb_mul (by norm_num) ht_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two] at hle4
    have hlogt := logb_two_le_sub_one_of_two_le (by dsimp [t]; linarith : (2 : ℝ) ≤ t)
    norm_num at hle4; linarith
  linarith

private lemma isChain_ne_reverse {α : Type*} {l : List α} (h : List.IsChain (· ≠ ·) l) :
    List.IsChain (· ≠ ·) l.reverse := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons]
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at h
      refine List.isChain_append.mpr ⟨ih h.2, List.isChain_singleton a, fun x hx y hy ↦ ?_⟩
      simp only [Option.mem_def, List.head?_cons, Option.some.injEq] at hy
      rw [Option.mem_def, List.getLast?_reverse, List.head?_cons, Option.some.injEq] at hx
      subst hx; subst hy; exact h.1.symm

private lemma darts_getElem_tgt_eq_src {Γ : TauCeti.SerreGraph} :
    ∀ {a b : Γ.V} (p : Γ.Path a b) (i : ℕ)
      (hi : i + 1 < (TauCeti.SerreGraph.Path.darts Γ p).length),
      Γ.tgt (TauCeti.SerreGraph.Path.darts Γ p)[i] =
        Γ.src (TauCeti.SerreGraph.Path.darts Γ p)[i + 1]
  | _, _, Quiver.Path.nil, i, hi => by simp [TauCeti.SerreGraph.Path.darts_nil] at hi
  | _, _, Quiver.Path.cons q e, i, hi => by
    let ds := TauCeti.SerreGraph.Path.darts Γ q
    have hcons : TauCeti.SerreGraph.Path.darts Γ (q.cons e) = ds ++ [e.1] :=
      TauCeti.SerreGraph.Path.darts_cons Γ q e
    have haux : ∀ (l : List Γ.E), l = ds ++ [e.1] →
        ∀ h1 : i + 1 < l.length, Γ.tgt l[i] = Γ.src l[i + 1] := by
      rintro l rfl h1
      rw [List.length_append, List.length_singleton] at h1
      by_cases hlt : i + 1 < ds.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact darts_getElem_tgt_eq_src q i hlt
      · have hi_lt : i < ds.length := by omega
        have hq_ne : ds ≠ [] := by intro hnil; rw [hnil] at hi_lt; simp at hi_lt
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        have hlast : ds[i] ∈ ds.getLast? := by
          rw [List.getLast?_eq_some_getLast hq_ne, Option.mem_some_iff, List.getLast_eq_getElem]
          congr 1; omega
        exact (TauCeti.SerreGraph.Path.tgt_eq_of_mem_getLast?_darts Γ q hlast).trans e.2.1.symm
    exact haux _ hcons hi

end Helpers

/-! ### 2. Subdivision and the Bollobás–Szemerédi Theorem -/

section BollobasSzemeredi

/-- Subdivided finite Serre graph of a `PathContraction` with `m e` segments per contracted
edge `e`. -/
@[expose] def subdivSerre {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ) :
    TauCeti.SerreGraph where
  V := V₀ ⊕ (Σ e : E₀, Fin (m e - 1))
  E := Σ e : E₀, Fin (m e) × Bool
  src := fun ⟨e, i, b⟩ ↦
    if b then
      if _ : i.1 + 1 < m e then Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ else Sum.inl (C.v e)
    else
      if _ : i.1 = 0 then Sum.inl (C.u e) else Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩
  rev := fun ⟨e, i, b⟩ ↦ ⟨e, i, !b⟩
  rev_rev := fun ⟨_, _, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨_, _, b⟩ h ↦ by cases b <;> simp at h

/-- Local `Fintype` instance on the vertex type of `SimpleGraph.subdivSerre`. -/
local instance instFintypeSubdivSerreV {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ) :
    Fintype (subdivSerre C m).V :=
  inferInstanceAs (Fintype (V₀ ⊕ (Σ e : E₀, Fin (m e - 1))))

/-- Local `Fintype` instance on the dart type of `SimpleGraph.subdivSerre`. -/
local instance instFintypeSubdivSerreE {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ) :
    Fintype (subdivSerre C m).E :=
  inferInstanceAs (Fintype (Σ e : E₀, Fin (m e) × Bool))

/-- Source evaluation on `SimpleGraph.subdivSerre`. -/
@[simp]
theorem subdivSerre_src {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ)
    (d : Σ e : E₀, Fin (m e) × Bool) :
    (subdivSerre C m).src d =
      if d.2.2 then
        if _ : d.2.1.1 + 1 < m d.1 then Sum.inr ⟨d.1, ⟨d.2.1.1, by have := d.2.1.2; omega⟩⟩
        else Sum.inl (C.v d.1)
      else
        if _ : d.2.1.1 = 0 then Sum.inl (C.u d.1)
        else Sum.inr ⟨d.1, ⟨d.2.1.1 - 1, by have := d.2.1.2; omega⟩⟩ := rfl

/-- Dart-reversal evaluation on `SimpleGraph.subdivSerre`. -/
@[simp]
theorem subdivSerre_rev {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ)
    (d : Σ e : E₀, Fin (m e) × Bool) :
    (subdivSerre C m).rev d = ⟨d.1, d.2.1, !d.2.2⟩ := rfl

/-- Any cyclically reduced closed Serre path `p` of positive length in `subdivSerre C m`
(where `1 ≤ m e` and `C.wt e ≤ a * m e` for `a > 0`) lifts to a simple cycle in `H` of length at
most `a * p.length`. -/
theorem exists_isCycle_of_subdiv {W V₀ E₀ : Type*} [Fintype W] [Fintype V₀] [Fintype E₀]
    {H : SimpleGraph W} (C : PathContraction H V₀ E₀) (m : E₀ → ℕ) (hm : ∀ e, 1 ≤ m e)
    (a : ℝ) (ha : 0 < a) (hw_le : ∀ e, (C.wt e : ℝ) ≤ a * (m e : ℝ))
    {v : (subdivSerre C m).V} (p : (subdivSerre C m).Path v v) (hp1 : 1 ≤ p.length)
    (hp_red : TauCeti.SerreGraph.Path.IsCyclicallyReduced (subdivSerre C m) p) :
    ∃ (y : W) (c : H.Walk y y), c.IsCycle ∧ (c.length : ℝ) ≤ a * (p.length : ℝ) := by
  let M_a := subdivSerre C m
  let D_a := Σ e : E₀, Fin (m e) × Bool
  let L : ℕ := p.length
  have hL : 1 ≤ L := hp1
  let ds : List M_a.E := TauCeti.SerreGraph.Path.darts M_a p
  have hds_len : ds.length = L := TauCeti.SerreGraph.Path.length_darts M_a p
  let w : Fin L → D_a := fun i ↦ ds[i.1]'(by rw [hds_len]; exact i.2)
  have hds_ne : ds ≠ [] := by
    intro hnil; have := congrArg List.length hnil; simp [hds_len] at this; omega
  have hp_red' := (TauCeti.SerreGraph.Path.isCyclicallyReduced_def M_a p).mp hp_red
  have hw_chain : List.IsChain (fun d₁ d₂ ↦ d₂ ≠ M_a.rev d₁) ds :=
    (TauCeti.SerreGraph.Path.isReduced_iff_isChain M_a p).mp hp_red'.1
  have hstep_circ : ∀ t : Fin L,
      M_a.tgt (w t) = M_a.src (w ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) ∧
      w ⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ≠ M_a.rev (w t) := by
    intro t
    by_cases ht : t.1 + 1 < L
    · have hnext : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t.1 + 1, ht⟩ :=
        Fin.ext (Nat.mod_eq_of_lt ht)
      rw [hnext]
      refine ⟨darts_getElem_tgt_eq_src p t.1 (by rw [hds_len]; exact ht), ?_⟩
      exact (List.isChain_iff_getElem.mp hw_chain) t.1 (by rw [hds_len]; exact ht)
    · have ht_val : t.1 = L - 1 := by have := t.2; omega
      have h0_eq : (⟨(t.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, hL⟩ :=
        Fin.ext (by dsimp; rw [ht_val, show L - 1 + 1 = L by omega, Nat.mod_self])
      have hmem_head : ds[0]'(by rw [hds_len]; exact hL) ∈ ds.head? := by
        rw [List.head?_eq_some_head hds_ne, Option.mem_some_iff, List.head_eq_getElem]
      have hmem_last : ds[L - 1]'(by rw [hds_len]; omega) ∈ ds.getLast? := by
        rw [List.getLast?_eq_some_getLast hds_ne, Option.mem_some_iff, List.getLast_eq_getElem]
        congr 1; simp [hds_len]
      have hsrc0 := TauCeti.SerreGraph.Path.src_eq_of_mem_head?_darts M_a p hmem_head
      have htgtL := TauCeti.SerreGraph.Path.tgt_eq_of_mem_getLast?_darts M_a p hmem_last
      have hwt : w t = w ⟨L - 1, by omega⟩ := congrArg w (Fin.ext ht_val)
      rw [h0_eq, hwt]
      exact ⟨htgtL.trans hsrc0.symm, hp_red'.2 _ hmem_last _ hmem_head⟩
  have htgt_def : ∀ d : D_a, M_a.tgt d = M_a.src ⟨d.1, d.2.1, !d.2.2⟩ := fun d ↦
    (TauCeti.SerreGraph.tgt_def M_a d).trans rfl
  have hcont_inr : ∀ (d₁ d₂ : D_a),
      M_a.tgt d₁ = M_a.src d₂ → d₂ ≠ M_a.rev d₁ → (∀ x : V₀, M_a.src d₂ ≠ Sum.inl x) →
      d₂.1 = d₁.1 ∧ d₂.2.2 = d₁.2.2 ∧
      (if d₁.2.2 then d₂.2.1.1 + 1 = d₁.2.1.1 else d₂.2.1.1 = d₁.2.1.1 + 1) := by
    rintro ⟨e, i, b⟩ ⟨e', i', b'⟩ hEq hne hnot
    cases b with
    | false =>
      have hi_lt : i.1 + 1 < m e := by
        by_contra hge
        have h1 : M_a.tgt (⟨e, i, false⟩ : D_a) = Sum.inl (C.v e) := by
          simp [htgt_def, M_a, hge]; rfl
        exact hnot (C.v e) (hEq.symm.trans h1)
      have htgt_eq : M_a.tgt (⟨e, i, false⟩ : D_a) = Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ := by
        simp [htgt_def, M_a, hi_lt]; rfl
      rw [htgt_eq] at hEq
      cases b' with
      | false =>
        have hi'0 : i'.1 ≠ 0 := fun h0 ↦ hnot (C.u e') (by simp [M_a, h0]; rfl)
        have hsrc' : M_a.src (⟨e', i', false⟩ : D_a) = Sum.inr ⟨e', ⟨i'.1 - 1, by omega⟩⟩ := by
          simp [M_a, hi'0]; rfl
        rw [hsrc'] at hEq
        have hsig := Sum.inr.inj hEq
        have he_eq : e = e' := congrArg Sigma.fst hsig; subst he_eq
        have hval : i.1 = i'.1 - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hsig).2)
        exact ⟨rfl, rfl, by simp; omega⟩
      | true =>
        have hi'_lt : i'.1 + 1 < m e' := by
          by_contra hge; exact hnot (C.v e') (by simp [M_a, hge]; rfl)
        have hsrc' : M_a.src (⟨e', i', true⟩ : D_a) = Sum.inr ⟨e', ⟨i'.1, by omega⟩⟩ := by
          simp [M_a, hi'_lt]; rfl
        rw [hsrc'] at hEq
        have hsig := Sum.inr.inj hEq
        have he_eq : e = e' := congrArg Sigma.fst hsig; subst he_eq
        have hfin : (⟨i.1, by omega⟩ : Fin (m e - 1)) = ⟨i'.1, by omega⟩ :=
          eq_of_heq (Sigma.mk.inj hsig).2
        have hval : i.1 = i'.1 := congrArg (fun x : Fin (m e - 1) ↦ x.1) hfin
        have hi_eq : i = i' := Fin.ext hval; subst hi_eq; exact (hne rfl).elim
    | true =>
      have hi0 : i.1 ≠ 0 := fun h0 ↦ by
        have h1 : M_a.tgt (⟨e, i, true⟩ : D_a) = Sum.inl (C.u e) := by
          simp [htgt_def, M_a, h0]; rfl
        exact hnot (C.u e) (hEq.symm.trans h1)
      have htgt_eq : M_a.tgt (⟨e, i, true⟩ : D_a) = Sum.inr ⟨e, ⟨i.1 - 1, by omega⟩⟩ := by
        simp [htgt_def, M_a, hi0]; rfl
      rw [htgt_eq] at hEq
      cases b' with
      | true =>
        have hi'_lt : i'.1 + 1 < m e' := by
          by_contra hge; exact hnot (C.v e') (by simp [M_a, hge]; rfl)
        have hsrc' : M_a.src (⟨e', i', true⟩ : D_a) = Sum.inr ⟨e', ⟨i'.1, by omega⟩⟩ := by
          simp [M_a, hi'_lt]; rfl
        rw [hsrc'] at hEq
        have hsig := Sum.inr.inj hEq
        have he_eq : e = e' := congrArg Sigma.fst hsig; subst he_eq
        have hval : i.1 - 1 = i'.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hsig).2)
        exact ⟨rfl, rfl, by simp; omega⟩
      | false =>
        have hi'0 : i'.1 ≠ 0 := fun h0 ↦ hnot (C.u e') (by simp [M_a, h0]; rfl)
        have hsrc' : M_a.src (⟨e', i', false⟩ : D_a) = Sum.inr ⟨e', ⟨i'.1 - 1, by omega⟩⟩ := by
          simp [M_a, hi'0]; rfl
        rw [hsrc'] at hEq
        have hsig := Sum.inr.inj hEq
        have he_eq : e = e' := congrArg Sigma.fst hsig; subst he_eq
        have hval : i.1 - 1 = i'.1 - 1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hsig).2)
        have hi_eq : i = i' := Fin.ext (by omega); subst hi_eq; exact (hne rfl).elim
  have hex_V0 : ∃ t : Fin L, ∃ x : V₀, M_a.src (w t) = Sum.inl x := by
    by_contra hno; push Not at hno
    have hprog : ∀ n ≤ L,
        (w ⟨n % L, Nat.mod_lt _ (by omega)⟩).2.2 = (w ⟨0, by omega⟩).2.2 ∧
        if (w ⟨0, by omega⟩).2.2 then
          (w ⟨n % L, Nat.mod_lt _ (by omega)⟩).2.1.1 + n = (w ⟨0, by omega⟩).2.1.1
        else
          (w ⟨n % L, Nat.mod_lt _ (by omega)⟩).2.1.1 = (w ⟨0, by omega⟩).2.1.1 + n := by
      intro n hn; induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨hb, hi⟩ := ih (by omega)
        have hnb := hstep_circ ⟨n % L, Nat.mod_lt _ (by omega)⟩
        have hst := hcont_inr _ _ hnb.1 hnb.2 (hno _)
        have hfin : (⟨(n % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(n + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
          change (n % L + 1) % L = (n + 1) % L; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hfin] at hst
        refine ⟨hst.2.1.trans hb, ?_⟩; rw [hb] at hst; split_ifs at hi hst ⊢ <;> omega
    have hL_prog := hprog L le_rfl
    have h0 : (⟨L % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self L)
    rw [h0] at hL_prog; split_ifs at hL_prog <;> omega
  obtain ⟨t₀, x₀, ht₀⟩ := hex_V0
  let w' : Fin L → D_a := fun i ↦ w ⟨(t₀.1 + i.1) % L, Nat.mod_lt _ (by omega)⟩
  have hw'_unfold :
      (∀ (i : ℕ) (hi : i + 1 < L),
        M_a.tgt (w' ⟨i, Nat.lt_of_succ_lt hi⟩) = M_a.src (w' ⟨i + 1, hi⟩) ∧
        w' ⟨i + 1, hi⟩ ≠ M_a.rev (w' ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
      M_a.tgt (w' ⟨L - 1, by omega⟩) = M_a.src (w' ⟨0, by omega⟩) ∧
      w' ⟨0, by omega⟩ ≠ M_a.rev (w' ⟨L - 1, by omega⟩) := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hst := hstep_circ ⟨(t₀.1 + i) % L, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨((t₀.1 + i) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(t₀.1 + (i + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
        change ((t₀.1 + i) % L + 1) % L = _
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [hfin] at hst; exact hst
    · have hst := hstep_circ ⟨(t₀.1 + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨((t₀.1 + (L - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(t₀.1 + 0) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
        change ((t₀.1 + (L - 1)) % L + 1) % L = _
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show t₀.1 + (L - 1) + 1 = t₀.1 + L by omega, Nat.add_mod_right, add_zero]
      rw [hfin] at hst; exact hst
  have hw'_0 : M_a.src (w' ⟨0, by omega⟩) = Sum.inl x₀ := by
    have hfin : (⟨(t₀.1 + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t₀ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt t₀.2])
    change M_a.src (w ⟨(t₀.1 + 0) % L, _⟩) = Sum.inl x₀; rw [hfin]; exact ht₀
  have hjunction : ∀ (d₁ d₂ : D_a) (y : V₀),
      M_a.tgt d₁ = Sum.inl y → M_a.src d₂ = Sum.inl y → d₂ ≠ M_a.rev d₁ →
      (if !d₁.2.2 then C.v d₁.1 else C.u d₁.1) = (if d₂.2.2 then C.v d₂.1 else C.u d₂.1) ∧
      (d₁.1, !d₁.2.2) ≠ (d₂.1, d₂.2.2) := by
    rintro ⟨e₁, i₁, b₁⟩ ⟨e₂, i₂, b₂⟩ y htgt hsrc hne
    have h1 : (if !b₁ then C.v e₁ else C.u e₁) = y ∧ i₁.1 = if !b₁ then m e₁ - 1 else 0 := by
      cases b₁ with
      | false =>
        by_cases hlt : i₁.1 + 1 < m e₁
        · simp [htgt_def, M_a, hlt] at htgt
        · have hv : C.v e₁ = y := by
            rw [htgt_def] at htgt
            change (subdivSerre C m).src ⟨e₁, i₁, true⟩ = Sum.inl y at htgt
            rw [subdivSerre_src] at htgt
            simp only [↓reduceIte, hlt, ↓reduceDIte] at htgt
            exact Sum.inl.inj htgt
          exact ⟨hv, by have := i₁.2; simp; omega⟩
      | true =>
        by_cases h0 : i₁.1 = 0
        · have hu : C.u e₁ = y := by
            rw [htgt_def] at htgt
            change (subdivSerre C m).src ⟨e₁, i₁, false⟩ = Sum.inl y at htgt
            rw [subdivSerre_src] at htgt
            simp only [Bool.false_eq_true, ↓reduceIte, h0, ↓reduceDIte] at htgt
            exact Sum.inl.inj htgt
          exact ⟨hu, by simp [h0]⟩
        · simp [htgt_def, M_a, h0] at htgt
    have h2 : (if b₂ then C.v e₂ else C.u e₂) = y ∧ i₂.1 = if b₂ then m e₂ - 1 else 0 := by
      cases b₂ with
      | false =>
        by_cases h0 : i₂.1 = 0
        · have hu : C.u e₂ = y := by
            change (subdivSerre C m).src ⟨e₂, i₂, false⟩ = Sum.inl y at hsrc
            rw [subdivSerre_src] at hsrc
            simp only [Bool.false_eq_true, ↓reduceIte, h0, ↓reduceDIte] at hsrc
            exact Sum.inl.inj hsrc
          exact ⟨hu, by simp [h0]⟩
        · simp [M_a, h0] at hsrc
      | true =>
        by_cases hlt : i₂.1 + 1 < m e₂
        · simp [M_a, hlt] at hsrc
        · have hv : C.v e₂ = y := by
            change (subdivSerre C m).src ⟨e₂, i₂, true⟩ = Sum.inl y at hsrc
            rw [subdivSerre_src] at hsrc
            simp only [↓reduceIte, hlt, ↓reduceDIte] at hsrc
            exact Sum.inl.inj hsrc
          exact ⟨hv, by have := i₂.2; simp; omega⟩
    refine ⟨h1.1.trans h2.1.symm, fun heq ↦ ?_⟩
    have he : e₁ = e₂ := congrArg Prod.fst heq
    have hb : (!b₁) = b₂ := congrArg Prod.snd heq
    subst he; subst hb
    have hi : i₁ = i₂ := Fin.ext (by rw [h1.2, h2.2])
    subst hi; exact hne rfl
  have hlast_eq_rev_head : ∀ (e : E₀) (b : Bool),
      (if b then (C.walk e).reverse.edges.getLast? else (C.walk e).edges.getLast?) =
      (if !b then (C.walk e).reverse.edges.head? else (C.walk e).edges.head?) := fun e b ↦ by
    cases b <;> simp
  have hparse_block : ∀ (pos : ℕ) (hpos : pos < L) (x : V₀),
      M_a.src (w' ⟨pos, hpos⟩) = Sum.inl x →
      ∃ (e : E₀) (b : Bool), (w' ⟨pos, hpos⟩).1 = e ∧ (w' ⟨pos, hpos⟩).2.2 = b ∧
        ∃ hle : pos + m e ≤ L, (x = if b then C.v e else C.u e) ∧
          (∀ j, ∀ hj : j < m e, w' ⟨pos + j, by omega⟩ =
            ⟨e, ⟨if b then m e - 1 - j else j, by split_ifs <;> omega⟩, b⟩) ∧
          M_a.tgt (w' ⟨pos + m e - 1, by have := hm e; omega⟩) =
            Sum.inl (if b then C.u e else C.v e) := by
    intro pos hpos x hx
    rcases hwp : w' ⟨pos, hpos⟩ with ⟨e, i, b⟩
    refine ⟨e, b, rfl, rfl, ?_⟩
    rw [hwp] at hx
    have hi_x : (x = if b then C.v e else C.u e) ∧ i.1 = if b then m e - 1 else 0 := by
      cases b with
      | false =>
        by_cases h0 : i.1 = 0
        · have hx' : C.u e = x := by
            change (subdivSerre C m).src ⟨e, i, false⟩ = Sum.inl x at hx
            rw [subdivSerre_src] at hx
            simp only [Bool.false_eq_true, ↓reduceIte, h0, ↓reduceDIte] at hx
            exact Sum.inl.inj hx
          exact ⟨hx'.symm, by simp [h0]⟩
        · simp [M_a, h0] at hx
      | true =>
        by_cases hlt : i.1 + 1 < m e
        · simp [M_a, hlt] at hx
        · have hx' : C.v e = x := by
            change (subdivSerre C m).src ⟨e, i, true⟩ = Sum.inl x at hx
            rw [subdivSerre_src] at hx
            simp only [↓reduceIte, hlt, ↓reduceDIte] at hx
            exact Sum.inl.inj hx
          exact ⟨hx'.symm, by have := i.2; simp; omega⟩
    have hstep_j : ∀ j, ∀ hj : j < m e, ∃ hlt : pos + j < L,
        w' ⟨pos + j, hlt⟩ = ⟨e, ⟨if b then m e - 1 - j else j, by split_ifs <;> omega⟩, b⟩ := by
      intro j; induction j with
      | zero =>
        intro _; refine ⟨hpos, ?_⟩
        rw [show (⟨pos + 0, hpos⟩ : Fin L) = ⟨pos, hpos⟩ from Fin.ext (by simp), hwp]
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
        cases b <;> simp [hi_x.2]
      | succ j ih =>
        intro hj_lt; obtain ⟨hpj, hwj⟩ := ih (by omega)
        have htgt_inr : ∃ u, M_a.tgt (w' ⟨pos + j, hpj⟩) = Sum.inr u := by
          rw [hwj]; cases b with
          | false => exact ⟨⟨e, ⟨j, by omega⟩⟩, by simp [htgt_def, M_a, hj_lt]; rfl⟩
          | true =>
            have hne0 : m e - 1 - j ≠ 0 := by omega
            exact ⟨⟨e, ⟨m e - 1 - j - 1, by omega⟩⟩,
              by simp [htgt_def, M_a, hne0]; rfl⟩
        have hnot_last : pos + j + 1 < L := by
          by_contra hge
          have heq_last : (⟨pos + j, hpj⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          obtain ⟨u, hu⟩ := htgt_inr
          rw [heq_last, hw'_unfold.2.1, hw'_0] at hu; exact Sum.inl_ne_inr hu
        refine ⟨hnot_last, ?_⟩
        have hnb := hw'_unfold.1 (pos + j) hnot_last
        have hnot_inl : ∀ z : V₀, M_a.src (w' ⟨pos + j + 1, hnot_last⟩) ≠ Sum.inl z := by
          intro z hz; obtain ⟨u, hu⟩ := htgt_inr; rw [← hnb.1, hu] at hz; exact Sum.inr_ne_inl hz
        have hst := hcont_inr _ _ hnb.1 hnb.2 hnot_inl
        rw [hwj] at hst
        rcases hwn : w' ⟨pos + j + 1, hnot_last⟩ with ⟨e', i', b'⟩
        rw [hwn] at hst; rcases hst with ⟨he', hb', hi'⟩
        dsimp only at he' hb' hi'; subst he'; subst hb'
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
        cases b' <;> simp at hi' ⊢ <;> omega
    have hle_L : pos + m e ≤ L := by
      obtain ⟨hlt, _⟩ := hstep_j (m e - 1) (by have := hm e; omega); omega
    refine ⟨hle_L, hi_x.1, fun j hj ↦ (hstep_j j hj).2, ?_⟩
    have hlast := (hstep_j (m e - 1) (by have := hm e; omega)).2
    rw [show (⟨pos + m e - 1, by have := hm e; omega⟩ : Fin L) =
      ⟨pos + (m e - 1), by have := hm e; omega⟩ from Fin.ext (by have := hm e; dsimp; omega), hlast]
    cases b with
    | false =>
      have hnot : ¬ (m e - 1 + 1 < m e) := by omega
      simp [htgt_def, M_a, hnot]; rfl
    | true =>
      simp [htgt_def, M_a]; rfl
  have hbuild_H : ∀ (rem : ℕ) (pos : ℕ) (_ : L - pos = rem) (_ : pos ≤ L) (x : V₀)
      (_ : if h : pos < L then M_a.src (w' ⟨pos, h⟩) = Sum.inl x else x = x₀),
      ∃ p : H.Walk (C.embed x) (C.embed x₀),
        (p.length : ℝ) ≤ a * ((L - pos : ℕ) : ℝ) ∧
        (pos < L → 1 ≤ p.length) ∧ List.IsChain (· ≠ ·) p.edges ∧
        (∀ h : pos < L, p.edges.head? =
          if (w' ⟨pos, h⟩).2.2 then (C.walk (w' ⟨pos, h⟩).1).reverse.edges.head?
          else (C.walk (w' ⟨pos, h⟩).1).edges.head?) ∧
        (∀ _ : pos < L, p.edges.getLast? =
          if (w' ⟨L - 1, by omega⟩).2.2 then
            (C.walk (w' ⟨L - 1, by omega⟩).1).reverse.edges.getLast?
          else (C.walk (w' ⟨L - 1, by omega⟩).1).edges.getLast?) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | ind rem ih =>
      intro pos hrem hpos x hx
      by_cases hlt : pos < L
      · simp only [hlt, ↓reduceDIte] at hx
        obtain ⟨e, b, he_eq, hb_eq, hle_L, hx_eq, hblock, htgt_eq⟩ := hparse_block pos hlt x hx
        let y : V₀ := if b then C.u e else C.v e; let pos' : ℕ := pos + m e
        have hm_pos : 1 ≤ m e := hm e
        let seg : H.Walk (C.embed x) (C.embed y) :=
          if hb : b = true then
            (C.walk e).reverse.copy (by rw [hx_eq, hb]; rfl) (by dsimp [y]; rw [hb]; rfl)
          else
            (C.walk e).copy (by rw [hx_eq, ite_eq_right_iff.mpr fun h ↦ (hb h).elim])
              (by dsimp [y]; rw [ite_eq_right_iff.mpr fun h ↦ (hb h).elim])
        have hseg_len : seg.length = C.wt e := by dsimp [seg]; split_ifs <;> simp [C.walk_len]
        have hseg_chain : List.IsChain (· ≠ ·) seg.edges := by
          dsimp [seg]; split_ifs
          · rw [Walk.edges_copy, Walk.edges_reverse]; exact isChain_ne_reverse (C.walk_nb e)
          · rw [Walk.edges_copy]; exact C.walk_nb e
        have hseg_head : seg.edges.head? =
            if b then (C.walk e).reverse.edges.head? else (C.walk e).edges.head? := by
          dsimp [seg]; split_ifs <;> simp
        have hseg_last : seg.edges.getLast? =
            if b then (C.walk e).reverse.edges.getLast? else (C.walk e).edges.getLast? := by
          dsimp [seg]; split_ifs <;> simp
        have hseg_ne : seg.edges ≠ [] := fun hnil ↦ by
          have := congrArg List.length hnil
          rw [Walk.length_edges, hseg_len, List.length_nil] at this
          have := C.wt_pos e; omega
        have hy_cond : if h : pos' < L then M_a.src (w' ⟨pos', h⟩) = Sum.inl y else y = x₀ := by
          by_cases hlt' : pos' < L
          · simp only [hlt', ↓reduceDIte]
            have hnb := hw'_unfold.1 (pos' - 1) (by dsimp [pos']; omega)
            rw [show (⟨pos' - 1 + 1, by dsimp [pos']; omega⟩ : Fin L) = ⟨pos', hlt'⟩ from
              Fin.ext (by dsimp [pos']; omega)] at hnb
            rw [← hnb.1, htgt_eq]
          · simp only [hlt', ↓reduceDIte]
            have hpeq : pos + m e = L := by dsimp [pos'] at hlt'; omega
            rw [show (⟨pos + m e - 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hw'_unfold.2.1, hw'_0] at htgt_eq
            exact (Sum.inl.inj htgt_eq).symm
        obtain ⟨q, hq_len, hq_pos, hq_chain, hq_head, hq_last⟩ :=
          ih (L - pos') (by dsimp [pos']; omega) pos' rfl hle_L y hy_cond
        refine ⟨seg.append q, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Walk.length_append, Nat.cast_add, hseg_len,
            show ((L - pos : ℕ) : ℝ) = (m e : ℝ) + ((L - pos' : ℕ) : ℝ) from
              by exact_mod_cast (show L - pos = m e + (L - pos') by dsimp [pos']; omega), mul_add]
          linarith [hw_le e]
        · intro _; rw [Walk.length_append, hseg_len]; have := C.wt_pos e; omega
        · rw [Walk.edges_append]
          by_cases hlt' : pos' < L
          · refine List.isChain_append.mpr ⟨hseg_chain, hq_chain, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
            have hnb := hw'_unfold.1 (pos' - 1) (by dsimp [pos']; omega)
            rw [show (⟨pos' - 1 + 1, by dsimp [pos']; omega⟩ : Fin L) = ⟨pos', hlt'⟩ from
              Fin.ext (by dsimp [pos']; omega)] at hnb
            obtain ⟨hsrc_eq, hne_dart⟩ := hjunction _ _ y htgt_eq (hnb.1.symm.trans htgt_eq) hnb.2
            have hlast_block := hblock (m e - 1) (by omega)
            have hfin_last : (⟨pos + m e - 1, by omega⟩ : Fin L) =
                ⟨pos + (m e - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin_last, hlast_block] at hsrc_eq hne_dart
            apply C.dart_first_edge_inj (e, !b) ((w' ⟨pos', hlt'⟩).1, (w' ⟨pos', hlt'⟩).2.2)
              hsrc_eq hne_dart
            rw [← hlast_eq_rev_head e b, ← hseg_last, he₁, heq, ← he₂, hq_head hlt']
          · have hq_nil : q.edges = [] := List.eq_nil_of_length_eq_zero <| by
              rw [Walk.length_edges]
              have hle0 : (q.length : ℝ) ≤ 0 := by
                have h0 : L - pos' = 0 := by dsimp [pos'] at hlt' ⊢; omega
                simpa [h0] using hq_len
              exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
            rw [hq_nil, List.append_nil]; exact hseg_chain
        · intro _
          rw [Walk.edges_append, List.head?_append_of_ne_nil _ hseg_ne, hseg_head]
          rcases hwp : w' ⟨pos, hlt⟩ with ⟨e', i', b'⟩
          rw [hwp] at he_eq hb_eq
          dsimp only at he_eq hb_eq ⊢
          subst he_eq; subst hb_eq; rfl
        · intro _; rw [Walk.edges_append]
          by_cases hlt' : pos' < L
          · have hq_ne : q.edges ≠ [] := fun hnil ↦ by
              have := congrArg List.length hnil
              rw [Walk.length_edges, List.length_nil] at this
              have := hq_pos hlt'; omega
            rw [List.getLast?_append_of_ne_nil _ hq_ne]; exact hq_last hlt'
          · have hq_nil : q.edges = [] := List.eq_nil_of_length_eq_zero <| by
              rw [Walk.length_edges]
              have hle0 : (q.length : ℝ) ≤ 0 := by
                have h0 : L - pos' = 0 := by dsimp [pos'] at hlt' ⊢; omega
                simpa [h0] using hq_len
              exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
            rw [hq_nil, List.append_nil, hseg_last]
            have hpeq : pos + m e = L := by dsimp [pos'] at hlt'; omega
            have hlast_block := hblock (m e - 1) (by omega)
            have hfin_last : (⟨pos + (m e - 1), by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin_last] at hlast_block
            rw [hlast_block]
      · simp only [hlt, ↓reduceDIte] at hx; subst hx
        exact ⟨Walk.nil, by simp only [Walk.length_nil, CharP.cast_eq_zero]; positivity,
          fun h ↦ (hlt h).elim, by simp, fun h ↦ (hlt h).elim, fun h ↦ (hlt h).elim⟩
  obtain ⟨p, hp_len, hp_pos, hp_chain, hp_head, hp_last⟩ := hbuild_H L 0 (by omega) (by omega)
    x₀ (by simp only [show 0 < L by omega, ↓reduceDIte]; exact hw'_0)
  have hp_cyc : p.edges.getLast? ≠ p.edges.head? := by
    intro hopt
    obtain ⟨hsrc_eq, hne_dart⟩ :=
      hjunction _ _ x₀ (hw'_unfold.2.1.trans hw'_0) hw'_0 hw'_unfold.2.2
    apply C.dart_first_edge_inj
      ((w' ⟨L - 1, by omega⟩).1, !(w' ⟨L - 1, by omega⟩).2.2)
      ((w' ⟨0, by omega⟩).1, (w' ⟨0, by omega⟩).2.2) hsrc_eq hne_dart
    rw [← hlast_eq_rev_head, ← hp_last (by omega), hopt, hp_head (by omega)]
  obtain ⟨y, c, hc, hclen⟩ :=
    exists_isCycle_le_of_isChain_edges p (hp_pos (by omega)) hp_chain hp_cyc
  have hclen_r : (c.length : ℝ) ≤ (p.length : ℝ) := by exact_mod_cast hclen
  exact ⟨y, c, hc, le_trans hclen_r (by simpa using hp_len)⟩

/-- **Bollobás–Szemerédi (2002) Girth Upper Bound**: Every finite simple graph on at least `4`
vertices with excess at least `k ≥ 2` (`|E(G)| ≥ |V(G)| + k`) satisfies
`g(G) ≤ (2 (|V| + k) / (3 k)) (log₂ k + log₂ (log₂ k) + 4)`. -/
theorem girth_le_bollobasSzemeredi {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hV : 4 ≤ Fintype.card V) (hk : 2 ≤ k) (hG : G.IsExcess k) :
    (G.girth : ℝ) ≤
      (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
        (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hk4 : k ≤ 4
  · have hg_le : (G.girth : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hG.girth_le_card
    have hfac := small_k_factor_gt_one hk hk4
    have hVk_pos : (0 : ℝ) < (Fintype.card V : ℝ) + (k : ℝ) := by positivity
    have h2 : (Fintype.card V : ℝ) + (k : ℝ) <
        ((Fintype.card V : ℝ) + (k : ℝ)) *
          ((2 / (3 * (k : ℝ))) *
            (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4)) := by nlinarith
    have heq : ((Fintype.card V : ℝ) + (k : ℝ)) *
          ((2 / (3 * (k : ℝ))) *
            (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4)) =
        (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
          (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4) := by ring
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨W, H, hHG, hHex, hdeg2, hcomp⟩ := exists_minimal_excess_subgraph G hG
    obtain ⟨V₀, E₀, _, _, ⟨C⟩⟩ := exists_pathContraction H hdeg2 hcomp
    have hW_le_V : W.card ≤ Fintype.card V := by
      simpa only [Finset.card_univ] using Finset.card_le_univ W
    have hE0_sub_V0 : Fintype.card E₀ = Fintype.card V₀ + k := by
      have := C.card_eq; rw [hHex, Fintype.card_coe] at this; omega
    have h3V0_le_2E0 : 3 * Fintype.card V₀ ≤ 2 * Fintype.card E₀ := by
      have hsum_deg : ∑ x : V₀,
          (Finset.univ.filter fun d : E₀ × Bool ↦
            (if d.2 then C.v d.1 else C.u d.1) = x).card = 2 * Fintype.card E₀ := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (E₀ × Bool))) (t := (Finset.univ : Finset V₀))
          (f := fun d : E₀ × Bool ↦ if d.2 then C.v d.1 else C.u d.1)
          (fun _ _ ↦ Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hfib; omega
      calc 3 * Fintype.card V₀ = ∑ _x : V₀, 3 := by simp [mul_comm]
        _ ≤ ∑ x : V₀, (Finset.univ.filter fun d : E₀ × Bool ↦
              (if d.2 then C.v d.1 else C.u d.1) = x).card :=
            Finset.sum_le_sum fun x _ ↦ by
              have h := C.deg_ge_three x
              rwa [show Set.ncard {d : E₀ × Bool | (if d.2 then C.v d.1 else C.u d.1) = x} =
                (Finset.univ.filter fun d : E₀ × Bool ↦
                  (if d.2 then C.v d.1 else C.u d.1) = x).card from by
                rw [← Set.ncard_coe_finset]; congr 1; ext d; simp] at h
        _ = 2 * Fintype.card E₀ := hsum_deg
    have hE0_le : Fintype.card E₀ ≤ 3 * k := by omega
    have hV0_pos : 1 ≤ Fintype.card V₀ := by
      by_contra h0
      obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card E₀)
      have := Fintype.card_pos_iff.mpr ⟨C.u e⟩; omega
    let x : ℝ := Real.logb 2 (k : ℝ); let t : ℝ := x + 2
    have hx_gt2 : (2 : ℝ) < x := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]; norm_num
      rw [← h4]
      exact Real.logb_lt_logb one_lt_two (by norm_num) (by exact_mod_cast (show 4 < k by omega))
    have ht_pos : (0 : ℝ) < t := by dsimp [t]; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let a : ℝ := ((W.card : ℝ) + (k : ℝ)) / (3 * (k : ℝ) * t)
    have ha_pos : 0 < a := by positivity
    let m : E₀ → ℕ := fun e ↦ Nat.ceil ((C.wt e : ℝ) / a)
    have hm_pos : ∀ e, 1 ≤ m e := fun e ↦
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
        (div_pos (by exact_mod_cast C.wt_pos e) ha_pos)).ne'
    have hw_le_am : ∀ e, (C.wt e : ℝ) ≤ a * (m e : ℝ) := fun e ↦ by
      have hle : (C.wt e : ℝ) / a ≤ (m e : ℝ) := Nat.le_ceil _
      rwa [div_le_iff₀ ha_pos, mul_comm] at hle
    let V_a := V₀ ⊕ (Σ e : E₀, Fin (m e - 1))
    let D_a := Σ e : E₀, Fin (m e) × Bool
    let M_a := subdivSerre C m
    let E_a : ℕ := ∑ e : E₀, m e
    have hDE : Fintype.card M_a.E = 2 * E_a := by
      change Fintype.card D_a = 2 * E_a
      simp only [D_a, E_a, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ 2
    have hVa_card : Fintype.card M_a.V + k = E_a := by
      have hcard : Fintype.card M_a.V = Fintype.card V₀ + ∑ e : E₀, (m e - 1) := by
        change Fintype.card V_a = _
        simp [V_a, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      have hsum_sub : (∑ e : E₀, (m e - 1)) + Fintype.card E₀ = E_a := by
        rw [show Fintype.card E₀ = ∑ _e : E₀, 1 by simp, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ Nat.sub_add_cancel (hm_pos e)
      omega
    have hEa_pos : 0 < E_a := by
      have : Fintype.card E₀ ≤ E_a := by
        calc Fintype.card E₀ = ∑ _e : E₀, 1 := by simp
          _ ≤ ∑ e : E₀, m e := Finset.sum_le_sum fun e _ ↦ hm_pos e
      omega
    have hDa_pos : 0 < Fintype.card M_a.E := by omega
    have hEa_le : (E_a : ℝ) ≤ 3 * (k : ℝ) * (t + 1) := by
      have hsum_wt_real : (∑ e : E₀, (C.wt e : ℝ)) = (W.card : ℝ) + (k : ℝ) := by
        have := C.sum_wt; rw [hHex] at this; exact_mod_cast this
      calc (E_a : ℝ) = ∑ e : E₀, (m e : ℝ) := by push_cast [E_a]; rfl
        _ ≤ ∑ e : E₀, ((C.wt e : ℝ) / a + 1) :=
            Finset.sum_le_sum fun e _ ↦ (Nat.ceil_lt_add_one (by positivity)).le
        _ = (∑ e : E₀, (C.wt e : ℝ)) / a + (Fintype.card E₀ : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one]
        _ = 3 * (k : ℝ) * t + (Fintype.card E₀ : ℝ) := by
            rw [hsum_wt_real]; dsimp only [a]; field_simp
        _ ≤ 3 * (k : ℝ) * t + 3 * (k : ℝ) := by
            have : (Fintype.card E₀ : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hE0_le
            linarith
        _ = 3 * (k : ℝ) * (t + 1) := by ring
    have hVa_le : (Fintype.card M_a.V : ℝ) ≤ (k : ℝ) * (3 * t + 2) := by
      have : (Fintype.card M_a.V : ℝ) + (k : ℝ) = (E_a : ℝ) := by exact_mod_cast hVa_card
      linarith
    have hVa_pos : 1 ≤ Fintype.card M_a.V := by
      have hcard : Fintype.card M_a.V = Fintype.card V₀ + ∑ e : E₀, (m e - 1) := by
        change Fintype.card V_a = _
        simp [V_a, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      omega
    have hdeg_eq : ∀ v : M_a.V,
        M_a.deg v = (Finset.univ.filter fun d : M_a.E ↦ M_a.src d = v).card := fun v ↦
      TauCeti.SerreGraph.deg_eq_card_filter M_a v
    have hdeg_sum : ∀ v : V_a, 2 ≤ M_a.deg v := by
      rintro (x₀ | ⟨e, j⟩)
      · let v₀ : M_a.V := Sum.inl x₀
        have hle : (Finset.univ.filter fun d : E₀ × Bool ↦
              (if d.2 then C.v d.1 else C.u d.1) = x₀).card ≤ M_a.deg v₀ := by
          rw [hdeg_eq]
          let f : E₀ × Bool → M_a.E := fun d ↦
            (⟨d.1, ⟨if d.2 then m d.1 - 1 else 0, by have := hm_pos d.1; split_ifs <;> omega⟩,
              d.2⟩ : D_a)
          refine Finset.card_le_card_of_injOn f ?_ ?_
          · rintro ⟨e, b⟩ hd
            rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            change (subdivSerre C m).src ⟨e, _, b⟩ = Sum.inl x₀
            rw [subdivSerre_src]
            cases b with
            | false =>
              have hcu : C.u e = x₀ := by simpa using hd.2
              simp [hcu]; rfl
            | true =>
              have hcv : C.v e = x₀ := by simpa using hd.2
              simp [show ¬ (m e - 1 + 1 < m e) by omega, hcv]; rfl
          · rintro ⟨e₁, b₁⟩ _ ⟨e₂, b₂⟩ _ heq
            change (⟨e₁, _, b₁⟩ : D_a) = ⟨e₂, _, b₂⟩ at heq
            have he : e₁ = e₂ := congrArg Sigma.fst heq; subst he
            have hb : b₁ = b₂ := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj heq).2); subst hb; rfl
        have h3 := C.deg_ge_three x₀
        rw [show Set.ncard {d : E₀ × Bool | (if d.2 then C.v d.1 else C.u d.1) = x₀} =
          (Finset.univ.filter fun d : E₀ × Bool ↦
            (if d.2 then C.v d.1 else C.u d.1) = x₀).card from by
          rw [← Set.ncard_coe_finset]; congr 1; ext d; simp] at h3
        change 2 ≤ M_a.deg v₀
        omega
      · let v₁ : M_a.V := Sum.inr ⟨e, j⟩
        let d₁ : M_a.E := (⟨e, ⟨j.1, by have := j.2; omega⟩, true⟩ : D_a)
        let d₂ : M_a.E := (⟨e, ⟨j.1 + 1, by have := j.2; omega⟩, false⟩ : D_a)
        have hd₁ : d₁ ∈ Finset.univ.filter (fun d : M_a.E ↦ M_a.src d = v₁) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (subdivSerre C m).src ⟨e, ⟨j.1, by have := j.2; omega⟩, true⟩ = Sum.inr ⟨e, j⟩
          rw [subdivSerre_src]
          have hlt : j.1 + 1 < m e := by have := j.2; omega
          simp [hlt]; rfl
        have hd₂ : d₂ ∈ Finset.univ.filter (fun d : M_a.E ↦ M_a.src d = v₁) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change (subdivSerre C m).src ⟨e, ⟨j.1 + 1, by have := j.2; omega⟩, false⟩ = Sum.inr ⟨e, j⟩
          rw [subdivSerre_src]
          simp; rfl
        have hne : d₁ ≠ d₂ := fun h ↦ by
          change (⟨e, _, true⟩ : D_a) = ⟨e, _, false⟩ at h
          have hb := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2); simp at hb
        have hc := Finset.card_le_card (s := ({d₁, d₂} : Finset M_a.E)) fun d hd ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl <;> assumption
        rw [Finset.card_pair hne, ← hdeg_eq] at hc
        exact hc
    have hdeg_Ma : ∀ v : M_a.V, 2 ≤ M_a.deg v := fun v ↦ hdeg_sum v
    have hlift_cycle : ∀ (y : W) (c : H.Walk y y), c.IsCycle → (G.girth : ℝ) ≤ (c.length : ℝ) := by
      intro y c hc
      let emb : H →g G := ⟨Subtype.val, fun hadj ↦ hHG hadj⟩
      have hle := (hc.map Subtype.val_injective (f := emb)).girth_le_length
      rw [Walk.length_map] at hle; exact_mod_cast hle
    by_cases hVa1 : Fintype.card M_a.V = 1
    · obtain ⟨d⟩ := Fintype.card_pos_iff.mp hDa_pos
      have : Subsingleton M_a.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let e : Quiver.Hom (V := M_a.V) (M_a.src d) (M_a.src d) :=
        ⟨d, rfl, Subsingleton.elim _ _⟩
      let p : M_a.Path (M_a.src d) (M_a.src d) := e.toPath
      have hp1 : 1 ≤ p.length := by rw [Quiver.Path.length_toPath]
      have hp_red : TauCeti.SerreGraph.Path.IsCyclicallyReduced M_a p :=
        TauCeti.SerreGraph.Path.isCyclicallyReduced_toPath M_a e
      obtain ⟨y, c, hc, hclen⟩ :=
        exists_isCycle_of_subdiv C m hm_pos a ha_pos hw_le_am p hp1 hp_red
      have hg_le : (G.girth : ℝ) ≤ a := by
        calc (G.girth : ℝ) ≤ (c.length : ℝ) := hlift_cycle y c hc
          _ ≤ a * (p.length : ℝ) := hclen
          _ = a := by simp [p]
      have hW_real : (W.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hW_le_V
      have hloglog_pos : 0 < Real.logb 2 x := Real.logb_pos one_lt_two (by linarith)
      have hfac : (1 : ℝ) / t ≤ 2 * (x + Real.logb 2 x + 4) := by
        have : (1 : ℝ) / t ≤ 1 := by rw [div_le_one ht_pos]; dsimp [t]; linarith
        linarith
      calc (G.girth : ℝ) ≤ a := hg_le
        _ ≤ ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ) * t) := by dsimp [a]; gcongr
        _ = ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ)) * (1 / t) := by
            rw [mul_one_div, div_div]
        _ ≤ ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ)) *
              (2 * (x + Real.logb 2 x + 4)) := by gcongr
        _ = (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
              (x + Real.logb 2 x + 4) := by ring
    · have hVa2 : 2 ≤ Fintype.card M_a.V := by omega
      have hlogVa_ge1 : (1 : ℝ) ≤ Real.logb 2 (Fintype.card M_a.V : ℝ) := by
        rw [← Real.logb_self_eq_one one_lt_two]
        exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hVa2)
      let B : ℝ := (t + 1) * (Real.logb 2 (Fintype.card M_a.V : ℝ) - 1)
      have hB_nonneg : 0 ≤ B := mul_nonneg (by linarith) (by linarith)
      let r : ℕ := Nat.floor B + 2
      have hex_closed : ∃ (v : M_a.V) (p : M_a.Path v v),
          1 ≤ p.length ∧ p.length ≤ 2 * r ∧
            TauCeti.SerreGraph.Path.IsCyclicallyReduced M_a p := by
        by_contra hno; push Not at hno
        have hent := M_a.entropy_bound_excess hDa_pos hdeg_Ma hDE hVa_card (by omega : 1 ≤ r) hno
        have hr_gt : B < (r : ℝ) - 1 := by
          have hfl : B < (Nat.floor B : ℝ) + 1 := Nat.lt_floor_add_one B
          have hr_cast : (r : ℝ) = (Nat.floor B : ℝ) + 2 := by push_cast [r]; ring
          linarith
        have hEa_pos_real : (0 : ℝ) < (E_a : ℝ) := by exact_mod_cast hEa_pos
        have h1 : (E_a : ℝ) / (3 * (k : ℝ)) * (Real.logb 2 (Fintype.card M_a.V : ℝ) - 1) ≤ B :=
          mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by positivity)).mpr (by linarith [hEa_le])) (by linarith)
        have h3 := mul_lt_mul_of_pos_left (h1.trans_lt hr_gt)
          (show (0 : ℝ) < 3 * (k : ℝ) / (E_a : ℝ) by positivity)
        have hcancel : (3 * (k : ℝ) / (E_a : ℝ)) *
            ((E_a : ℝ) / (3 * (k : ℝ)) * (Real.logb 2 (Fintype.card M_a.V : ℝ) - 1)) =
            Real.logb 2 (Fintype.card M_a.V : ℝ) - 1 := by field_simp
        linarith
      obtain ⟨v, p, hp1, hp_le, hp_red⟩ := hex_closed
      obtain ⟨y, c, hc, hclen⟩ :=
        exists_isCycle_of_subdiv C m hm_pos a ha_pos hw_le_am p hp1 hp_red
      have hL_real :
          (p.length : ℝ) ≤ 2 * (t + 1) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 2 * t + 2 := by
        have hfl_le : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_nonneg
        have hL_r : (p.length : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hp_le
        have hr_cast : (r : ℝ) = (Nat.floor B : ℝ) + 2 := by push_cast [r]; ring
        have hlog_le :
            Real.logb 2 (Fintype.card M_a.V : ℝ) ≤ Real.logb 2 ((k : ℝ) * (3 * t + 2)) :=
          Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hVa_pos) hVa_le
        have hB_le : B ≤ (t + 1) * (Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have hW_real : (W.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hW_le_V
      have harith := bollobas_szemeredi_arith hk5
      dsimp only at harith
      have ha_split : a * (2 * (t + 1) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 2 * t + 2) =
          (2 * ((W.card : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
            (((t + 1) / t) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 1 + 1 / t) := by
        dsimp only [a]; field_simp
      have hloglog_pos : 0 < Real.logb 2 x := Real.logb_pos one_lt_two (by linarith)
      calc (G.girth : ℝ)
          ≤ (c.length : ℝ) := hlift_cycle y c hc
        _ ≤ a * (p.length : ℝ) := hclen
        _ ≤ a * (2 * (t + 1) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 2 * t + 2) :=
            mul_le_mul_of_nonneg_left hL_real ha_pos.le
        _ = (2 * ((W.card : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
              (((t + 1) / t) * Real.logb 2 ((k : ℝ) * (3 * t + 2)) - 1 + 1 / t) := ha_split
        _ ≤ (2 * ((W.card : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) * (x + Real.logb 2 x + 4) :=
            mul_le_mul_of_nonneg_left harith (by positivity)
        _ ≤ (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) * (x + Real.logb 2 x + 4) := by
            gcongr

/-- Cycle-existence form of the Bollobás–Szemerédi girth upper bound: every finite simple graph on
at least `4` vertices with excess at least `k ≥ 2` contains a simple cycle of length at most
`(2 (|V| + k) / (3 k)) (log₂ k + log₂ (log₂ k) + 4)`. -/
theorem exists_isCycle_length_le_bollobasSzemeredi {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hV : 4 ≤ Fintype.card V) (hk : 2 ≤ k) (hG : G.IsExcess k) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      (c.length : ℝ) ≤
        (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
          (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4) := by
  obtain ⟨v, c, hc, hlen⟩ := exists_girth_eq_length.mpr (hG.not_isAcyclic_of_pos (by omega))
  exact ⟨v, c, hc, hlen ▸ girth_le_bollobasSzemeredi G hV hk hG⟩

/-- Simplified $14/3$ logarithmic corollary of the Bollobás–Szemerédi girth upper bound: every
finite simple graph on at least `4` vertices with excess at least `k ≥ 2` satisfies
`g(G) ≤ 14 (|V| + k) log₂ k / (3 k)`. -/
theorem girth_le_fourteen_thirds_logb_two {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hV : 4 ≤ Fintype.card V) (hk : 2 ≤ k) (hG : G.IsExcess k) :
    (G.girth : ℝ) ≤
      14 * ((Fintype.card V : ℝ) + (k : ℝ)) * Real.logb 2 (k : ℝ) / (3 * (k : ℝ)) := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by exact_mod_cast hk)
  have hloglog : Real.logb 2 (Real.logb 2 (k : ℝ)) ≤ Real.logb 2 (k : ℝ) :=
    logb_two_le_self hlog_ge1
  have hfac_nonneg : (0 : ℝ) ≤ 2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ)) := by
    positivity
  calc (G.girth : ℝ)
      ≤ (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
          (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ)) + 4) :=
          girth_le_bollobasSzemeredi G hV hk hG
    _ ≤ (2 * ((Fintype.card V : ℝ) + (k : ℝ)) / (3 * (k : ℝ))) *
          (7 * Real.logb 2 (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg
    _ = 14 * ((Fintype.card V : ℝ) + (k : ℝ)) * Real.logb 2 (k : ℝ) / (3 * (k : ℝ)) := by ring

/-- Cycle-existence form of the $14/3$ logarithmic girth upper bound. -/
theorem exists_isCycle_length_le_fourteen_thirds_logb_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hV : 4 ≤ Fintype.card V) (hk : 2 ≤ k) (hG : G.IsExcess k) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧
      (c.length : ℝ) ≤
        14 * ((Fintype.card V : ℝ) + (k : ℝ)) * Real.logb 2 (k : ℝ) / (3 * (k : ℝ)) := by
  obtain ⟨v, c, hc, hlen⟩ := exists_girth_eq_length.mpr (hG.not_isAcyclic_of_pos (by omega))
  exact ⟨v, c, hc, hlen ▸ girth_le_fourteen_thirds_logb_two G hV hk hG⟩

end BollobasSzemeredi

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `K₄` has `4` vertices and `6` edges, so it has excess at least `2`. -/
theorem isExcess_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsExcess 2 := by
  rw [isExcess_iff_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- The girth of `K₄` equals `3`. -/
theorem girth_top_fin_four : (⊤ : SimpleGraph (Fin 4)).girth = 3 :=
  girth_top (by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide)

/-- `K₃` has `3` vertices and `3` edges, so it has excess at least `0`. -/
theorem isExcess_top_fin_three_zero : (⊤ : SimpleGraph (Fin 3)).IsExcess 0 := by
  rw [isExcess_iff_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- `K₃` has `3` vertices and `3` edges, so it does not have excess at least `1`. -/
theorem not_isExcess_top_fin_three_one : ¬ (⊤ : SimpleGraph (Fin 3)).IsExcess 1 := by
  rw [isExcess_iff_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two]
  decide

/-- The `4`-vertex star `K_{1,3}` has `3` edges and `4` vertices, so it is not excess `0`. -/
theorem not_isExcess_starGraph_fin_four : ¬ (starGraph (0 : Fin 4)).IsExcess 0 := by
  rw [isExcess_iff_card_edgeFinset]
  have hcard := (isTree_starGraph (0 : Fin 4)).card_edgeFinset
  have hV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  omega

/-- The `4`-vertex star `K_{1,3}` is acyclic. -/
theorem isAcyclic_starGraph_fin_four : (starGraph (0 : Fin 4)).IsAcyclic :=
  isAcyclic_starGraph (0 : Fin 4)

end Witnesses

end SimpleGraph
