/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Division

/-!
# Multivariate Composition in Denjoy–Carleman Classes

This module proves stability of Denjoy–Carleman classes `C^M` under multivariate composition for
any normalized, monotone, logarithmically convex weight sequence `M` (`IsWeightSeq M`), together
with the formal multivariate Faà di Bruno chain-rule engine and Cauchy majorants used by the
inverse/implicit function and ODE flow regularity theorems.

All proofs follow the formal-majorant method of Komatsu (1979) and Rainer–Schindl (2016) via the
normalized weight sequence `normWeight M k = M k / (M 1) ^ k`, which satisfies the constant-one
composition inequality `m (l.length) * ∏ a ∈ l, m a ≤ m (l.sum)` for `a ≥ 1`.

## Main declarations

* `Ultradifferentiable.normWeight`, `Ultradifferentiable.IsWeightSeq.normWeight_mul_prod_le`:
  normalized weight `m_k = M_k / M_1^k` and its constant-one log-convexity composition inequality.
* `Ultradifferentiable.ChainMonomial`, `Ultradifferentiable.evalChainList`,
  `Ultradifferentiable.chainTermsOfList`,
  `Ultradifferentiable.partialDerivVec_comp_eq_evalChainList`,
  `Ultradifferentiable.chainTermsOfList_split_head`,
  `Ultradifferentiable.partialDerivVec_tail_majorant_bound`:
  formal multivariate chain-rule monomials, evaluation identity, head/tail splitting, and weighted
  majorant bounds.
* `Ultradifferentiable.invPowMajorant`, `Ultradifferentiable.partialDerivVec_invPowMajorant_zero`,
  `Ultradifferentiable.exists_deriv_bounds_of_analyticAt`:
  real-analytic Cauchy majorant `(1 - c ∑ x_j)⁻¹` and analytic-germ derivative bounds.
* `Ultradifferentiable.IsDenjoyCarlemanOn.comp`, `Ultradifferentiable.IsDenjoyCarlemanAt.comp`:
  multivariate composition stability of `C^M` on open sets and at points.
-/

open Filter Finset Function Metric Set Topology
open scoped ContDiff Nat

namespace Ultradifferentiable

@[expose] public section

/-! ### Normalized weights and the composition inequality -/

/-- Normalized weight sequence `m k = M k / (M 1) ^ k` with `m 0 = m 1 = 1`. -/
noncomputable def normWeight (M : ℕ → ℝ) (k : ℕ) : ℝ := M k / (M 1) ^ k

theorem normWeight_def (M : ℕ → ℝ) (k : ℕ) : normWeight M k = M k / (M 1) ^ k := rfl

section NormWeight

variable {M : ℕ → ℝ}

namespace IsWeightSeq

@[grind =]
theorem normWeight_zero (hM : IsWeightSeq M) : normWeight M 0 = 1 := by
  simp [normWeight_def, hM.zero_eq]

@[grind =]
theorem normWeight_one (hM : IsWeightSeq M) : normWeight M 1 = 1 := by
  simp [normWeight_def, div_self (hM.ne_zero 1)]

theorem normWeight_pos (hM : IsWeightSeq M) (k : ℕ) : 0 < normWeight M k :=
  div_pos (hM.pos k) (pow_pos (hM.pos 1) k)

theorem normWeight_le (hM : IsWeightSeq M) (k : ℕ) : normWeight M k ≤ M k :=
  div_le_self (hM.pos k).le (one_le_pow₀ (hM.one_le 1))

theorem pow_mul_normWeight (hM : IsWeightSeq M) (k : ℕ) :
    (M 1) ^ k * normWeight M k = M k := by
  rw [normWeight_def, mul_div_cancel₀ _ (pow_ne_zero k (hM.ne_zero 1))]

private lemma div_one_le_div_add (hM : IsWeightSeq M) (S : ℕ) :
    ∀ {a : ℕ}, 1 ≤ a → M a / M 1 ≤ M (S + a) / M (S + 1) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => rw [div_self (hM.ne_zero 1), div_self (hM.ne_zero (S + 1))]
  | succ k hk ih =>
    have h1 : M (k + 1) / M 1 = (M k / M 1) * weightQuot M (k + 1) := by
      rw [weightQuot_succ]; field_simp [hM.ne_zero 1, hM.ne_zero k]
    have h2 : M (S + (k + 1)) / M (S + 1) =
        (M (S + k) / M (S + 1)) * weightQuot M (S + k + 1) := by
      rw [weightQuot_succ, Nat.add_assoc]; field_simp [hM.ne_zero (S + 1), hM.ne_zero (S + k)]
    rw [h1, h2]
    exact mul_le_mul ih (hM.weightQuot_mono (Nat.succ_pos k) (by omega))
      (hM.weightQuot_pos (k + 1)).le (div_nonneg (hM.pos _).le (hM.pos _).le)

private lemma normWeight_step_mul_le (hM : IsWeightSeq M) {S a : ℕ}
    (hS : 1 ≤ S) (ha : 1 ≤ a) :
    normWeight M S * normWeight M a ≤ normWeight M (S + a - 1) := by
  have hdiv := hM.div_one_le_div_add (S - 1) ha
  have hS1 : S - 1 + 1 = S := by omega
  have hSa : S - 1 + a = S + a - 1 := by omega
  rw [hS1, hSa] at hdiv
  have hpow : (M 1) ^ (S + a) = (M 1) ^ (S + a - 1) * M 1 := by
    rw [← pow_succ, show S + a - 1 + 1 = S + a by omega]
  have hM1 : M 1 ≠ 0 := hM.ne_zero 1
  have hMS : M S ≠ 0 := hM.ne_zero S
  have hpos : 0 ≤ M S / (M 1) ^ (S + a - 1) :=
    div_nonneg (hM.pos S).le (pow_nonneg (hM.pos 1).le _)
  have hl : normWeight M S * normWeight M a = (M S / (M 1) ^ (S + a - 1)) * (M a / M 1) := by
    rw [normWeight_def, normWeight_def, div_mul_div_comm, ← pow_add, hpow]
    field_simp [hM1, hMS]
  have hr : (M S / (M 1) ^ (S + a - 1)) * (M (S + a - 1) / M S) = normWeight M (S + a - 1) := by
    rw [normWeight_def]; field_simp [hM1, hMS]
  rw [hl, ← hr]
  exact mul_le_mul_of_nonneg_left hdiv hpos

/-- Constant-one log-convexity composition inequality for normalized weights:
`normWeight M l.length * (l.map (normWeight M)).prod ≤ normWeight M l.sum`
whenever every entry of `l` is at least `1`. -/
theorem normWeight_mul_prod_le (hM : IsWeightSeq M) :
    ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a) →
      normWeight M l.length * (l.map (normWeight M)).prod ≤ normWeight M l.sum := by
  have haux : ∀ (p : ℕ), 1 ≤ p → ∀ (l : List ℕ), (∀ a ∈ l, 1 ≤ a) →
      normWeight M p * (l.map (normWeight M)).prod ≤ normWeight M (p + l.sum - l.length) := by
    intro p hp l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hmem
      have ha : 1 ≤ a := hmem a (by simp)
      have ht : ∀ b ∈ t, 1 ≤ b := fun b hb ↦ hmem b (List.mem_cons_of_mem a hb)
      have hlen_le : t.length ≤ t.sum := by
        clear ih hmem ha hp p
        induction t with
        | nil => simp
        | cons x xs ixs =>
          simp only [List.length_cons, List.sum_cons]
          have := ht x (by simp)
          have := ixs fun y hy ↦ ht y (List.mem_cons_of_mem x hy)
          omega
      have hS1 : 1 ≤ p + t.sum - t.length := by omega
      have hidx : p + t.sum - t.length + a - 1 = p + (a + t.sum) - (t.length + 1) := by omega
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons]
      calc normWeight M p * (normWeight M a * (t.map (normWeight M)).prod)
          = (normWeight M p * (t.map (normWeight M)).prod) * normWeight M a := by ring
        _ ≤ normWeight M (p + t.sum - t.length) * normWeight M a :=
            mul_le_mul_of_nonneg_right (ih ht) (hM.normWeight_pos a).le
        _ ≤ normWeight M (p + t.sum - t.length + a - 1) := hM.normWeight_step_mul_le hS1 ha
        _ = normWeight M (p + (a + t.sum) - (t.length + 1)) := by rw [hidx]
  intro l hl
  cases l with
  | nil => simp [hM.normWeight_zero]
  | cons a t =>
    have h1 := haux (a :: t).length (by simp) (a :: t) hl
    simpa [Nat.add_sub_cancel_left] using h1

end IsWeightSeq

end NormWeight

/-! ### Formal multivariate chain-rule monomials and Cauchy majorants -/

section ChainRule

/-- Multi-index obtained by summing unit basis vectors along a list of coordinate indices. -/
def multiIndexOfList {d : ℕ} : List (Fin d) → MultiIndex d
  | [] => 0
  | i :: l => Pi.single i 1 + multiIndexOfList l

theorem degree_multiIndexOfList {d : ℕ} :
    ∀ l : List (Fin d), (multiIndexOfList l).degree = l.length
  | [] => by simp [multiIndexOfList]
  | i :: l => by
    simp [multiIndexOfList, MultiIndex.degree_add, MultiIndex.degree_single,
      degree_multiIndexOfList l, add_comm]

theorem exists_list_multiIndexOfList {d : ℕ} (α : MultiIndex d) :
    ∃ l : List (Fin d), multiIndexOfList l = α ∧ l.length = α.degree := by
  have aux : ∀ (n : ℕ) (α : MultiIndex d), α.degree = n →
      ∃ l : List (Fin d), multiIndexOfList l = α ∧ l.length = n := by
    intro n; induction n with
    | zero =>
      intro α hα
      exact ⟨[], by rw [MultiIndex.eq_zero_of_degree_eq_zero hα]; rfl, rfl⟩
    | succ n ih =>
      intro α hα
      have hne : α ≠ 0 := fun h ↦ by subst h; simp at hα
      obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < α i := by
        by_contra! h; exact hne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
      let α' : MultiIndex d := α - Pi.single i 1
      have hα_eq : α = Pi.single i 1 + α' := by
        ext j; by_cases hji : j = i
        · subst hji; simp [α']; omega
        · simp [α', hji]
      have hα'_deg : α'.degree = n := by
        have h := congr_arg MultiIndex.degree hα_eq
        rw [MultiIndex.degree_add, MultiIndex.degree_single, hα] at h; omega
      obtain ⟨l, hl, hlen⟩ := ih α' hα'_deg
      exact ⟨i :: l, by simp [multiIndexOfList, hl, hα_eq], by simp [hlen]⟩
  exact aux α.degree α rfl

theorem multiIndex_eq_single_of_degree_one {d : ℕ} {γ : MultiIndex d} (hγ : γ.degree = 1) :
    ∃ i : Fin d, γ = Pi.single i 1 := by
  have hne0 : γ ≠ 0 := fun h ↦ by subst h; simp at hγ
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < γ i := by
    by_contra! h; exact hne0 (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
  refine ⟨i, funext fun r ↦ ?_⟩
  by_cases hri : r = i
  · subst hri; have := MultiIndex.apply_le_degree γ r; simp; omega
  · simp only [Pi.single_eq_of_ne hri]
    have hadd := Finset.add_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ r) (Ne.symm hri)
    have : ∑ x : Fin d, γ x = γ.degree := rfl
    omega

/-- A single formal Faà di Bruno monomial `(∂^{outer} f) ∘ g · ∏_{(j,γ) ∈ factors} ∂^γ g_j`. -/
structure ChainMonomial (d k : ℕ) where
  /-- Outer partial-derivative multi-index applied to `f` at `g x`. -/
  outer : MultiIndex k
  /-- List of `(coordinate, multi-index)` inner partial-derivative factors of `g` at `x`. -/
  factors : List (Fin k × MultiIndex d)

/-- Evaluate a formal chain-rule monomial on `f` and `g` at `x`. -/
noncomputable def ChainMonomial.eval {d k : ℕ} (m : ChainMonomial d k)
    (f : (Fin k → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) : ℝ :=
  partialDerivVec ℝ m.outer f (g x) *
    (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod

/-- Sum of evaluations of a list of formal chain-rule monomials. -/
noncomputable def evalChainList {d k : ℕ} (L : List (ChainMonomial d k))
    (f : (Fin k → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ) : ℝ :=
  (L.map fun m ↦ m.eval f g x).sum

/-- Degree-grading predicate for a formal chain-rule monomial of total differentiation order `n`. -/
def ChainMonomial.HasOrder {d k : ℕ} (n : ℕ) (m : ChainMonomial d k) : Prop :=
  m.factors.length = m.outer.degree ∧
    (∀ p ∈ m.factors, 1 ≤ p.2.degree) ∧
    (m.factors.map fun p ↦ p.2.degree).sum = n

theorem ChainMonomial.HasOrder.outer_degree_le {d k n : ℕ} {m : ChainMonomial d k}
    (hm : m.HasOrder n) : m.outer.degree ≤ n := by
  have hle : ∀ L : List (Fin k × MultiIndex d), (∀ p ∈ L, 1 ≤ p.2.degree) →
      L.length ≤ (L.map fun p ↦ p.2.degree).sum := by
    intro L; induction L with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hL; simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := hL p (by simp); have := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq); omega
  have h1 := hm.1; have h2 := hm.2.2; have h3 := hle m.factors hm.2.1; omega

theorem ChainMonomial.HasOrder.factor_degree_le {d k n : ℕ} {m : ChainMonomial d k}
    (hm : m.HasOrder n) {p : Fin k × MultiIndex d} (hp : p ∈ m.factors) : p.2.degree ≤ n :=
  hm.2.2 ▸ List.le_sum_of_mem (List.mem_map_of_mem hp)

theorem ChainMonomial.HasOrder.factor_degree_lt_of_two_le {d k n : ℕ}
    {m : ChainMonomial d k} (hm : m.HasOrder n) (hdeg2 : 2 ≤ m.outer.degree)
    {p : Fin k × MultiIndex d} (hp : p ∈ m.factors) : p.2.degree < n := by
  have hlen2 : 2 ≤ m.factors.length := hm.1.symm ▸ hdeg2
  obtain ⟨idx, hidx, hkp⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨r, hr, hrk⟩ : ∃ r : ℕ, r < m.factors.length ∧ r ≠ idx :=
    if h0 : idx = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, by omega⟩
  have hfin : (m.factors.map fun a ↦ a.2.degree).sum =
      ∑ q : Fin m.factors.length, m.factors[q.1].2.degree := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun a ha _ ↦ by simp
  have hadd := Finset.add_le_sum (f := fun q : Fin m.factors.length ↦ m.factors[q.1].2.degree)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨idx, hidx⟩) (Finset.mem_univ ⟨r, hr⟩)
    (fun heq ↦ hrk (congr_arg Fin.val heq).symm)
  have hr1 : 1 ≤ m.factors[r].2.degree := hm.2.1 _ (List.getElem_mem hr)
  have hsum := hm.2.2; rw [hfin] at hsum
  change m.factors[idx].2.degree + m.factors[r].2.degree ≤ _ at hadd
  rw [← hkp]; omega

/-- Formal differentiation of a chain-rule monomial with respect to coordinate `i`. -/
def ChainMonomial.derivStep {d k : ℕ} (i : Fin d) (m : ChainMonomial d k) :
    List (ChainMonomial d k) :=
  ((List.finRange k).map fun j ↦ ⟨Pi.single j 1 + m.outer, (j, Pi.single i 1) :: m.factors⟩) ++
  ((List.finRange m.factors.length).map fun idx ↦
    ⟨m.outer, m.factors.set idx.1 (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2)⟩)

/-- Formal list of chain-rule monomials generated by differentiating along a list `l`. -/
def chainTermsOfList {d k : ℕ} : List (Fin d) → List (ChainMonomial d k)
  | [] => [⟨0, []⟩]
  | i :: l => (chainTermsOfList l).flatMap (ChainMonomial.derivStep i)

private lemma list_sum_set_nat : ∀ (l : List ℕ) (idx : Fin l.length) (v : ℕ),
    (l.set idx.1 v).sum + l[idx.1] = l.sum + v
  | [], idx, _ => (Nat.not_lt_zero _ idx.2).elim
  | a :: t, ⟨0, _⟩, v => by simp; omega
  | a :: t, ⟨r + 1, hr⟩, v => by
    have h := list_sum_set_nat t ⟨r, Nat.lt_of_succ_lt_succ hr⟩ v
    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at h ⊢
    omega

private lemma ChainMonomial.hasOrder_derivStep {d k n : ℕ} {i : Fin d} {m : ChainMonomial d k}
    (hm : m.HasOrder n) : ∀ m' ∈ m.derivStep i, m'.HasOrder (n + 1) := by
  intro m' hm'
  simp only [ChainMonomial.derivStep, List.mem_append, List.mem_map, List.mem_finRange,
    true_and] at hm'
  rcases hm' with ⟨j, rfl⟩ | ⟨idx, rfl⟩
  · refine ⟨by simp [hm.1, MultiIndex.degree_add, MultiIndex.degree_single, add_comm],
      fun p hp ↦ ?_, by simp [MultiIndex.degree_single, hm.2.2, add_comm]⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [MultiIndex.degree_single]
    · exact hm.2.1 p hp'
  · refine ⟨by simp [hm.1], fun p hp ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hpr⟩ := List.mem_iff_getElem.mp hp
      rw [List.length_set] at hr; rw [← hpr, List.getElem_set]
      split_ifs with hri
      · rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega
      · exact hm.2.1 _ (List.getElem_mem hr)
    · have hmap : ((m.factors.set idx.1
          (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2)).map fun p ↦ p.2.degree) =
          (m.factors.map fun p ↦ p.2.degree).set idx.1 (1 + m.factors[idx.1].2.degree) := by
        rw [List.map_set, MultiIndex.degree_add, MultiIndex.degree_single]
      rw [hmap]
      have hsum := list_sum_set_nat (m.factors.map fun p ↦ p.2.degree)
        ⟨idx.1, by simp [idx.2]⟩ (1 + m.factors[idx.1].2.degree)
      simp only [List.getElem_map] at hsum; have := hm.2.2; omega

theorem hasOrder_chainTermsOfList {d k : ℕ} :
    ∀ (l : List (Fin d)) (m : ChainMonomial d k), m ∈ chainTermsOfList l → m.HasOrder l.length
  | [], m, hm => by
    simp only [chainTermsOfList, List.mem_singleton] at hm; subst hm
    exact ⟨by simp, by simp, by simp⟩
  | i :: l, m, hm => by
    simp only [chainTermsOfList, List.mem_flatMap] at hm
    rcases hm with ⟨m₀, hm₀, hm'⟩
    exact ChainMonomial.hasOrder_derivStep (hasOrder_chainTermsOfList l m₀ hm₀) m hm'

private lemma hasFDerivAt_list_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} : ∀ (fs : List (E → ℝ)) (fs' : List (E →L[ℝ] ℝ)) (hlen : fs.length = fs'.length),
      (∀ idx : Fin fs.length, HasFDerivAt fs[idx.1] (fs'[idx.1]'(hlen ▸ idx.2)) x) →
      HasFDerivAt (fun y ↦ (fs.map fun f ↦ f y).prod)
        (∑ idx : Fin fs.length,
          ((fs.map fun f ↦ f x).set idx.1 1).prod • (fs'[idx.1]'(hlen ▸ idx.2))) x
  | [], [], _, _ => by simpa using hasFDerivAt_const (1 : ℝ) x
  | f :: fs, f' :: fs', hlen, hdiff => by
    have hlen' : fs.length = fs'.length := by simpa using hlen
    have hf0 : HasFDerivAt f f' x := by simpa using hdiff ⟨0, by simp⟩
    have htl : HasFDerivAt (fun y ↦ (fs.map fun h ↦ h y).prod)
        (∑ idx : Fin fs.length,
          ((fs.map fun h ↦ h x).set idx.1 1).prod • (fs'[idx.1]'(hlen' ▸ idx.2))) x :=
      hasFDerivAt_list_prod fs fs' hlen' fun idx ↦ by
        simpa using hdiff ⟨idx.1 + 1, by simp [idx.2]⟩
    have hsum_eq :
        (∑ idx : Fin (f :: fs).length,
          (((f :: fs).map fun h ↦ h x).set idx.1 1).prod • ((f' :: fs')[idx.1]'(hlen ▸ idx.2))) =
        f x • (∑ idx : Fin fs.length,
          ((fs.map fun h ↦ h x).set idx.1 1).prod • (fs'[idx.1]'(hlen' ▸ idx.2))) +
        (fs.map fun h ↦ h x).prod • f' := by
      change (∑ idx : Fin (fs.length + 1),
          (((f :: fs).map fun h ↦ h x).set idx.1 1).prod •
            ((f' :: fs')[idx.1]'(hlen ▸ idx.2))) = _
      rw [Fin.sum_univ_succ]
      simp only [List.map_cons, List.getElem_cons_zero, List.getElem_cons_succ,
        List.set_cons_zero, List.set_cons_succ, List.prod_cons, one_mul, Fin.val_zero, Fin.val_succ,
        Finset.smul_sum, smul_smul, add_comm]
    exact hsum_eq ▸ hf0.fun_mul htl

theorem hasFDerivAt_partialDerivVec {d : ℕ} {h : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (γ : MultiIndex d) (hh : ContDiffAt ℝ (γ.degree + 1 : ℕ) h x) :
    HasFDerivAt (partialDerivVec ℝ γ h) (fderiv ℝ (partialDerivVec ℝ γ h) x) x :=
  (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin γ.degree ↦ Fin d → ℝ) ℝ
    (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.contDiffAt.comp x
    (hh.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega))).differentiableAt
      one_ne_zero).hasFDerivAt

theorem partialDerivVec_single_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hf : ContDiffAt ℝ (1 : ℕ) f x) :
    partialDerivVec ℝ (Pi.single i 1) f x = fderiv ℝ f x (Pi.single i 1) := by
  have h := partialDerivVec_single_add (𝕜 := ℝ) (f := f) (x := x) i 0
    (by simpa [MultiIndex.degree_zero] using hf)
  simpa [show partialDerivVec ℝ (0 : MultiIndex d) f = f from funext (partialDerivVec_zero f)]
    using h

theorem partialDerivVec_clm_eq_zero {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ)
    {β : MultiIndex d} (hβ : 2 ≤ β.degree) (x : Fin d → ℝ) :
    partialDerivVec ℝ β L x = 0 := by
  have hzero : iteratedFDeriv ℝ β.degree (L : (Fin d → ℝ) → ℝ) x = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, β.degree = k + 2 := ⟨β.degree - 2, by omega⟩
    rw [hk, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    have hfderiv : fderiv ℝ (L : (Fin d → ℝ) → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    have hconst : iteratedFDeriv ℝ (k + 1) (fderiv ℝ (L : (Fin d → ℝ) → ℝ)) x = 0 := by
      rw [hfderiv, iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Fin d → ℝ) (Nat.succ_ne_zero k) L]; rfl
    rw [hconst]
    exact (continuousMultilinearCurryRightEquiv' ℝ (k + 1) (Fin d → ℝ) ℝ).symm.toLinearEquiv
      |>.map_zero
  rw [partialDerivVec_def, hzero]; rfl

private lemma fderiv_chainMonomial_eval {d k n : ℕ} (i : Fin d) {m : ChainMonomial d k}
    (hm : m.HasOrder n) {f : (Fin k → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin k → ℝ)} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f (g x)) (hg : ContDiffAt ℝ (n + 1 : ℕ) g x) :
    fderiv ℝ (fun y ↦ m.eval f g y) x (Pi.single i 1) =
      evalChainList (m.derivStep i) f g x := by
  have hg_comp : ∀ j : Fin k, ContDiffAt ℝ (n + 1 : ℕ) (fun y ↦ g y j) x := fun j ↦
    (contDiffAt_apply ℝ (fun _ : Fin k ↦ ℝ) j (g x)).comp x hg
  have hm_out : m.outer.degree ≤ n := hm.outer_degree_le
  have houter_f := hasFDerivAt_partialDerivVec m.outer (hf.of_le (by norm_cast; omega))
  have hg_diff : DifferentiableAt ℝ g x :=
    (hg.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (n + 1 : ℕ))).differentiableAt one_ne_zero
  have houter : HasFDerivAt (fun y ↦ partialDerivVec ℝ m.outer f (g y))
      ((fderiv ℝ (partialDerivVec ℝ m.outer f) (g x)).comp (fderiv ℝ g x)) x :=
    houter_f.comp x hg_diff.hasFDerivAt
  let fs : List ((Fin d → ℝ) → ℝ) :=
    m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1)
  let fs' : List ((Fin d → ℝ) →L[ℝ] ℝ) :=
    m.factors.map fun p ↦ fderiv ℝ (partialDerivVec ℝ p.2 (fun y ↦ g y p.1)) x
  have hlen_fs : fs.length = fs'.length := by simp [fs, fs']
  have hprod := hasFDerivAt_list_prod fs fs' hlen_fs fun idx ↦ by
    simp only [fs, fs', List.getElem_map]
    have hp_le := hm.factor_degree_le (List.getElem_mem (by simpa [fs] using idx.2))
    exact hasFDerivAt_partialDerivVec _ ((hg_comp _).of_le (by norm_cast; omega))
  have hprod_eq : (fun y ↦ (fs.map fun h ↦ h y).prod) =
      (fun y ↦ (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun z ↦ g z p.1) y).prod) := by
    funext y; simp [fs, List.map_map, Function.comp_def]
  rw [hprod_eq] at hprod
  change fderiv ℝ (fun y ↦ partialDerivVec ℝ m.outer f (g y) *
    (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun z ↦ g z p.1) y).prod) x (Pi.single i 1) = _
  rw [(houter.fun_mul hprod).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_eq_mul,
    evalChainList, ChainMonomial.derivStep, List.map_append, List.sum_append]
  rw [add_comm]
  congr 1
  · have hgv : fderiv ℝ g x (Pi.single i 1) =
        ∑ j : Fin k, partialDerivVec ℝ (Pi.single i 1) (fun y ↦ g y j) x • Pi.single j (1 : ℝ) := by
      ext j; rw [Finset.sum_apply]
      have hpd := partialDerivVec_single_eq_fderiv i ((hg_comp j).of_le (by norm_cast; omega))
      have hproj : fderiv ℝ (fun y ↦ g y j) x (Pi.single i 1) = (fderiv ℝ g x (Pi.single i 1)) j :=
        congr_arg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
          ((ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
            hg_diff.hasFDerivAt).fderiv
      simp [Pi.single_apply, hpd, hproj]
    rw [hgv, map_sum, Finset.mul_sum, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      ← partialDerivVec_single_add j m.outer (hf.of_le (by norm_cast; omega))]
    simp only [Function.comp_apply, ChainMonomial.eval, List.map_cons, List.prod_cons]; ring
  · have hlen : fs.length = m.factors.length := by simp [fs]
    rw [Finset.mul_sum]
    have hrhs_fin :
        (List.map (fun m ↦ m.eval f g x)
          (List.map (fun idx : Fin m.factors.length ↦
            ChainMonomial.mk m.outer
              (m.factors.set idx.1 (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2)))
            (List.finRange m.factors.length))).sum =
        ∑ idx : Fin m.factors.length,
          (ChainMonomial.mk m.outer
            (m.factors.set idx.1 (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2))).eval
              f g x := by rw [List.map_map, ← Fin.sum_univ_def]; rfl
    rw [hrhs_fin]
    refine Finset.sum_bij (fun idx _ ↦ ⟨idx.1, hlen ▸ idx.2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun b _ ↦ ⟨⟨b.1, hlen.symm ▸ b.2⟩, Finset.mem_univ _, by ext; rfl⟩) fun idx _ ↦ ?_
    simp only [ChainMonomial.eval, fs, fs', List.getElem_map]
    have hidx_lt : idx.1 < m.factors.length := hlen ▸ idx.2
    have hp_le := hm.factor_degree_le (List.getElem_mem hidx_lt)
    rw [← partialDerivVec_single_add i m.factors[idx.1].2
      ((hg_comp m.factors[idx.1].1).of_le (by norm_cast; omega))]
    have hprod_set :
        ((m.factors.set idx.1 (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2)).map
          fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod =
        partialDerivVec ℝ (Pi.single i 1 + m.factors[idx.1].2)
          (fun y ↦ g y m.factors[idx.1].1) x *
        (((m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).set idx.1 1).prod) := by
      rw [List.map_set]
      have haux : ∀ (L : List ℝ) (r : ℕ) (a : ℝ), r < L.length →
          (L.set r a).prod = a * (L.set r 1).prod := by
        intro L; induction L with
        | nil => intro _ _ h; simp at h
        | cons b ts ih =>
          intro r a hr; cases r with
          | zero => simp
          | succ s =>
            simp only [List.set_cons_succ, List.prod_cons]
            rw [ih s a (by simpa using hr)]; ring
      exact haux _ idx.1 _ (by simpa only [List.length_map] using hidx_lt)
    rw [List.map_map]
    change partialDerivVec ℝ m.outer f (g x) *
      (((m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).set idx.1 1).prod *
        partialDerivVec ℝ (Pi.single i 1 + m.factors[idx.1].2)
          (fun y ↦ g y m.factors[idx.1].1) x) =
      partialDerivVec ℝ m.outer f (g x) *
        ((m.factors.set idx.1 (m.factors[idx.1].1, Pi.single i 1 + m.factors[idx.1].2)).map
          fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod
    rw [hprod_set]; ring

/-- Multivariate Faà di Bruno identity: `partialDerivVec ℝ (multiIndexOfList l) (f ∘ g) x` equals
the formal sum `evalChainList (chainTermsOfList l) f g x`. -/
theorem partialDerivVec_comp_eq_evalChainList {d k : ℕ} :
    ∀ (l : List (Fin d)) {f : (Fin k → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin k → ℝ)}
      {x : Fin d → ℝ}, ContDiffAt ℝ (l.length : ℕ) f (g x) →
      ContDiffAt ℝ (l.length : ℕ) g x →
      partialDerivVec ℝ (multiIndexOfList l) (f ∘ g) x =
        evalChainList (chainTermsOfList l) f g x
  | [], _, _, _, _, _ => by
    simp [multiIndexOfList, chainTermsOfList, evalChainList, ChainMonomial.eval]
  | i :: l, f, g, x, hf, hg => by
    have hfg : ContDiffAt ℝ ((multiIndexOfList l).degree + 1 : ℕ) (f ∘ g) x := by
      rw [degree_multiIndexOfList]; exact hf.comp x hg
    rw [multiIndexOfList, partialDerivVec_single_add i (multiIndexOfList l) hfg]
    have hne : (((l.length + 1 : ℕ) : WithTop ℕ∞)) ≠ ∞ := by simp
    have hev : partialDerivVec ℝ (multiIndexOfList l) (f ∘ g) =ᶠ[𝓝 x]
        fun y ↦ evalChainList (chainTermsOfList l) f g y := by
      filter_upwards [hg.continuousAt.eventually (hf.eventually hne), hg.eventually hne] with
        y hyf hyg
      exact partialDerivVec_comp_eq_evalChainList l
        (hyf.of_le (by simp only [List.length_cons]; norm_cast; omega))
        (hyg.of_le (by simp only [List.length_cons]; norm_cast; omega))
    rw [hev.fderiv_eq]
    have hf' : ContDiffAt ℝ (l.length + 1 : ℕ) f (g x) := by simpa using hf
    have hg' : ContDiffAt ℝ (l.length + 1 : ℕ) g x := by simpa using hg
    have hg_diff : DifferentiableAt ℝ g x :=
      (hg'.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ (l.length + 1 : ℕ))).differentiableAt
        one_ne_zero
    have hdiff_m : ∀ m ∈ chainTermsOfList l,
        DifferentiableAt ℝ (fun y ↦ m.eval f g y) x := fun m hm ↦ by
      have hval := hasOrder_chainTermsOfList l m hm
      have houter : DifferentiableAt ℝ (fun y ↦ partialDerivVec ℝ m.outer f (g y)) x :=
        ((hasFDerivAt_partialDerivVec m.outer
          (hf'.of_le (by norm_cast; have := hval.outer_degree_le; omega))).comp x
            hg_diff.hasFDerivAt).differentiableAt
      have hprod : DifferentiableAt ℝ
          (fun y ↦ (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun z ↦ g z p.1) y).prod) x := by
        have haux : ∀ L : List (Fin k × MultiIndex d), (∀ p ∈ L, p.2.degree ≤ l.length) →
            DifferentiableAt ℝ
              (fun y ↦ (L.map fun p ↦ partialDerivVec ℝ p.2 (fun z ↦ g z p.1) y).prod) x := by
          intro L hL; induction L with
          | nil => exact differentiableAt_const (1 : ℝ)
          | cons p ps ips =>
            simp only [List.map_cons, List.prod_cons]
            have hp_cd : ContDiffAt ℝ (p.2.degree + 1 : ℕ) (fun z ↦ g z p.1) x :=
              ((contDiffAt_apply ℝ (fun _ : Fin k ↦ ℝ) p.1 (g x)).comp x hg').of_le
                (by norm_cast; have := hL p (by simp); omega)
            exact (hasFDerivAt_partialDerivVec p.2 hp_cd).differentiableAt.fun_mul
              (ips fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
        exact haux m.factors fun p hp ↦ hval.factor_degree_le hp
      exact houter.fun_mul hprod
    have hsum_deriv : ∀ L : List (ChainMonomial d k), (∀ m ∈ L, m.HasOrder l.length) →
        (∀ m ∈ L, DifferentiableAt ℝ (fun y ↦ m.eval f g y) x) →
        fderiv ℝ (fun y ↦ evalChainList L f g y) x (Pi.single i 1) =
          evalChainList (L.flatMap (ChainMonomial.derivStep i)) f g x := by
      intro L hLv hL; induction L with
      | nil => simp [evalChainList]
      | cons m ms ims =>
        have h2 : DifferentiableAt ℝ (fun y ↦ evalChainList ms f g y) x := by
          have aux : ∀ M : List (ChainMonomial d k),
              (∀ t ∈ M, DifferentiableAt ℝ (fun y ↦ t.eval f g y) x) →
              DifferentiableAt ℝ (fun y ↦ evalChainList M f g y) x := by
            intro M hM; induction M with
            | nil => simp [evalChainList]
            | cons t ts its =>
              simpa [evalChainList] using (hM t (by simp)).fun_add
                (its fun u hu ↦ hM u (List.mem_cons_of_mem t hu))
          exact aux ms fun t ht ↦ hL t (List.mem_cons_of_mem m ht)
        have hfd := ((hL m (by simp)).hasFDerivAt.fun_add h2.hasFDerivAt).fderiv
        have hlhs : (fun y ↦ evalChainList (m :: ms) f g y) =
            fun y ↦ m.eval f g y + evalChainList ms f g y := funext fun y ↦ by simp [evalChainList]
        have hrhs : evalChainList ((m :: ms).flatMap (ChainMonomial.derivStep i)) f g x =
            evalChainList (m.derivStep i) f g x +
              evalChainList (ms.flatMap (ChainMonomial.derivStep i)) f g x := by
          simp [evalChainList, List.flatMap_cons, List.map_append, List.sum_append]
        rw [hlhs, hrhs, hfd, add_apply, fderiv_chainMonomial_eval i (hLv m (by simp)) hf' hg',
          ims (fun t ht ↦ hLv t (List.mem_cons_of_mem m ht))
            (fun t ht ↦ hL t (List.mem_cons_of_mem m ht))]
    exact hsum_deriv (chainTermsOfList l) (hasOrder_chainTermsOfList l) hdiff_m

theorem evalChainList_abs_le {d k : ℕ} {f F : (Fin k → ℝ) → ℝ}
    {g G : (Fin d → ℝ) → (Fin k → ℝ)} {x x₀ : Fin d → ℝ} {c : ℝ}
    (L : List (ChainMonomial d k))
    (hL : ∀ m ∈ L, |m.eval f g x| ≤ c * m.eval F G x₀) :
    |evalChainList L f g x| ≤ c * evalChainList L F G x₀ := by
  induction L with
  | nil => simp [evalChainList]
  | cons m ms ims =>
    simp only [evalChainList, List.map_cons, List.sum_cons, mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (hL m (by simp)) (ims fun t ht ↦ hL t (List.mem_cons_of_mem m ht)))

private lemma chainTermsOfList_filter_lt_two {d k : ℕ} :
    ∀ (l : List (Fin d)), 1 ≤ l.length →
      (chainTermsOfList (k := k) l).filter (fun m ↦ decide (m.outer.degree < 2)) =
        (List.finRange k).map fun j ↦ ⟨Pi.single j 1, [(j, multiIndexOfList l)]⟩
  | [], h => by simp at h
  | [a], _ => by
    simp only [chainTermsOfList, ChainMonomial.derivStep, multiIndexOfList, add_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_nil,
      List.finRange_zero, List.map_nil, List.filter_map]
    simp [Function.comp_def]
  | a :: b :: s, _ => by
    have ih := chainTermsOfList_filter_lt_two (k := k) (b :: s) (by simp)
    change ((chainTermsOfList (k := k) (b :: s)).flatMap (ChainMonomial.derivStep a)).filter
      (fun m ↦ decide (m.outer.degree < 2)) = _
    rw [List.filter_flatMap]
    let stepFn : ChainMonomial d k → List (ChainMonomial d k) := fun m ↦
      (List.finRange m.factors.length).map fun idx ↦
        ⟨m.outer, m.factors.set idx.1 (m.factors[idx.1].1, Pi.single a 1 + m.factors[idx.1].2)⟩
    have hfilter_deriv : ∀ m ∈ chainTermsOfList (k := k) (b :: s),
        (m.derivStep a).filter (fun m' ↦ decide (m'.outer.degree < 2)) =
          if m.outer.degree < 2 then stepFn m else [] := by
      intro m hm
      rw [ChainMonomial.derivStep, List.filter_append]
      have hleft : ((List.finRange k).map fun j ↦
          ChainMonomial.mk (Pi.single j 1 + m.outer) ((j, Pi.single a 1) :: m.factors)).filter
            (fun m' ↦ decide (m'.outer.degree < 2)) = [] := by
        rw [List.filter_eq_nil_iff]; intro m' hm'
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm'
        have hm_val := hasOrder_chainTermsOfList (b :: s) m hm
        have hm_pos : 1 ≤ m.outer.degree := by
          by_contra h0
          have hsum := hm_val.2.2
          simp [List.eq_nil_of_length_eq_zero (hm_val.1.trans (by omega))] at hsum
        simp only [MultiIndex.degree_add, MultiIndex.degree_single, decide_eq_true_eq, not_lt]
        omega
      rw [hleft, List.nil_append]
      split_ifs with hlt
      · rw [List.filter_eq_self]
        intro m' hm'; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm'; simpa using hlt
      · rw [List.filter_eq_nil_iff]
        intro m' hm'; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm'; simpa using hlt
    have hflat_eq : ∀ L : List (ChainMonomial d k),
        (∀ m ∈ L, (m.derivStep a).filter (fun m' ↦ decide (m'.outer.degree < 2)) =
          if m.outer.degree < 2 then stepFn m else []) →
        L.flatMap (fun m ↦ (m.derivStep a).filter (fun m' ↦ decide (m'.outer.degree < 2))) =
        (L.filter (fun m ↦ decide (m.outer.degree < 2))).flatMap stepFn := by
      intro L hL; induction L with
      | nil => simp
      | cons m ms ims =>
        rw [List.flatMap_cons, List.filter_cons, hL m (by simp)]
        have hims := ims fun t ht ↦ hL t (List.mem_cons_of_mem m ht)
        by_cases hlt : m.outer.degree < 2
        · simp only [hlt, ↓reduceIte, decide_true, List.flatMap_cons, hims]
        · simp only [hlt, ↓reduceIte, decide_false, Bool.false_eq_true, List.nil_append, hims]
    rw [hflat_eq _ hfilter_deriv, ih, List.flatMap_map]
    have hstep : ∀ j : Fin k, stepFn ⟨Pi.single j 1, [(j, multiIndexOfList (b :: s))]⟩ =
        [⟨Pi.single j 1, [(j, multiIndexOfList (a :: b :: s))]⟩] := fun j ↦ by
      simp [stepFn, List.finRange_succ, multiIndexOfList]
    have haux2 : ∀ L : List (Fin k),
        L.flatMap (fun j ↦ [ChainMonomial.mk (Pi.single j 1)
          [(j, multiIndexOfList (a :: b :: s))]]) =
        L.map (fun j ↦ ⟨Pi.single j 1, [(j, multiIndexOfList (a :: b :: s))]⟩) := by
      intro L; induction L with | nil => simp | cons x xs ixs => simp [ixs]
    simpa only [Function.comp_def, hstep] using haux2 (List.finRange k)

/-- Split `evalChainList (chainTermsOfList l)` into its first-order outer-derivative linear head
and the higher-order (`≥ 2`) outer-derivative tail. -/
theorem chainTermsOfList_split_head {d k : ℕ} (l : List (Fin d)) (hl : 1 ≤ l.length) :
    ∃ tail : List (ChainMonomial d k),
      (∀ m ∈ tail, m.HasOrder l.length ∧ 2 ≤ m.outer.degree) ∧
      ∀ (f : (Fin k → ℝ) → ℝ) (g : (Fin d → ℝ) → (Fin k → ℝ)) (x : Fin d → ℝ),
        evalChainList (chainTermsOfList l) f g x =
          (∑ j : Fin k, partialDerivVec ℝ (Pi.single j 1) f (g x) *
            partialDerivVec ℝ (multiIndexOfList l) (fun y ↦ g y j) x) +
          evalChainList tail f g x := by
  let rest := (chainTermsOfList (k := k) l).filter fun m ↦ decide (2 ≤ m.outer.degree)
  refine ⟨rest, fun m hm ↦ ?_, fun f g x ↦ ?_⟩
  · simp only [rest, List.mem_filter, decide_eq_true_eq] at hm
    exact ⟨hasOrder_chainTermsOfList l m hm.1, hm.2⟩
  · have hpart : ∀ (L : List (ChainMonomial d k)) (p : ChainMonomial d k → Bool),
        evalChainList L f g x =
          evalChainList (L.filter p) f g x + evalChainList (L.filter fun m ↦ !p m) f g x := by
      intro L p; induction L with
      | nil => simp [evalChainList]
      | cons m ms ims =>
        rw [List.filter_cons, List.filter_cons]
        cases p m <;>
          (simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
            evalChainList, List.map_cons, List.sum_cons] at ims ⊢; linarith)
    have hnot : (fun m : ChainMonomial d k ↦ !decide (m.outer.degree < 2)) =
        fun m ↦ decide (2 ≤ m.outer.degree) := funext fun m ↦ by
      by_cases h : m.outer.degree < 2
      · simp [h, show ¬(2 ≤ m.outer.degree) by omega]
      · simp [h, show 2 ≤ m.outer.degree by omega]
    rw [hpart _ (fun m ↦ decide (m.outer.degree < 2)), hnot, chainTermsOfList_filter_lt_two l hl]
    congr 1
    simp only [evalChainList, List.map_map, ← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Function.comp_apply, ChainMonomial.eval]

/-- Majorant bound on the degree `≥ 2` tail of `evalChainList` under strong induction on `n`. -/
theorem partialDerivVec_tail_majorant_bound {d : ℕ} {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {H Ψ h g : (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hH_pd : ∀ (r : Fin d) (β : MultiIndex d), 2 ≤ β.degree →
      partialDerivVec ℝ β (fun y ↦ H y r) 0 = C * R ^ β.degree * (β.degree.factorial : ℝ))
    (hh_bd : ∀ (r : Fin d) (β : MultiIndex d), 2 ≤ β.degree →
      |partialDerivVec ℝ β (fun y ↦ h y r) (g x₀)| ≤
        C * R ^ β.degree * (β.degree.factorial : ℝ) * normWeight M β.degree)
    (hΨ_nn : ∀ (j : Fin d) (γ : MultiIndex d), 1 ≤ γ.degree →
      0 ≤ partialDerivVec ℝ γ (fun y ↦ Ψ y j) 0)
    (n : ℕ)
    (hih : ∀ (j : Fin d) (γ : MultiIndex d), 1 ≤ γ.degree → γ.degree < n →
      |partialDerivVec ℝ γ (fun y ↦ g y j) x₀| ≤
        normWeight M γ.degree * partialDerivVec ℝ γ (fun y ↦ Ψ y j) 0)
    {L : List (ChainMonomial d d)}
    (hL : ∀ m ∈ L, m.HasOrder n ∧ 2 ≤ m.outer.degree)
    (hΨ0 : Ψ 0 = 0) (r : Fin d) :
    |evalChainList L (fun y ↦ h y r) g x₀| ≤
      normWeight M n * evalChainList L (fun y ↦ H y r) Ψ 0 := by
  refine evalChainList_abs_le L fun m hm ↦ ?_
  obtain ⟨hval, hdeg2⟩ := hL m hm
  have hf_bd : |partialDerivVec ℝ m.outer (fun y ↦ h y r) (g x₀)| ≤
      normWeight M m.outer.degree * partialDerivVec ℝ m.outer (fun y ↦ H y r) 0 := by
    rw [hH_pd r m.outer hdeg2, mul_comm (normWeight M m.outer.degree)]
    exact hh_bd r m.outer hdeg2
  have hprod_bd :
      |(m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x₀).prod| ≤
        (m.factors.map fun p ↦ normWeight M p.2.degree).prod *
        (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ Ψ y p.1) 0).prod := by
    have aux : ∀ S : List (Fin d × MultiIndex d), (∀ p ∈ S, 1 ≤ p.2.degree ∧ p.2.degree < n) →
        |(S.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x₀).prod| ≤
          (S.map fun p ↦ normWeight M p.2.degree).prod *
          (S.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ Ψ y p.1) 0).prod := by
      intro S hS; induction S with
      | nil => simp
      | cons p ps ips =>
        simp only [List.map_cons, List.prod_cons, abs_mul]
        obtain ⟨hp1, hpn⟩ := hS p (by simp)
        exact (mul_le_mul (hih p.1 p.2 hp1 hpn)
          (ips fun q hq ↦ hS q (List.mem_cons_of_mem p hq)) (abs_nonneg _)
          (mul_nonneg (hM.normWeight_pos _).le (hΨ_nn p.1 p.2 hp1))).trans_eq (by ring)
    exact aux m.factors fun p hp ↦ ⟨hval.2.1 p hp, hval.factor_degree_lt_of_two_le hdeg2 hp⟩
  have hEval_nn : 0 ≤ m.eval (fun y ↦ H y r) Ψ 0 := by
    rw [ChainMonomial.eval, hΨ0, hH_pd r m.outer hdeg2]
    refine mul_nonneg (by positivity) (List.prod_nonneg fun z hz ↦ ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz; exact hΨ_nn p.1 p.2 (hval.2.1 p hp)
  have hwt : normWeight M m.outer.degree *
      (m.factors.map fun p ↦ normWeight M p.2.degree).prod ≤ normWeight M n := by
    have hw := hM.normWeight_mul_prod_le (m.factors.map fun p ↦ p.2.degree) fun a ha ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hval.2.1 p hp
    simpa [List.length_map, List.map_map, Function.comp_def, hval.1, hval.2.2] using hw
  rw [ChainMonomial.eval, abs_mul]
  calc |partialDerivVec ℝ m.outer (fun y ↦ h y r) (g x₀)| *
          |(m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x₀).prod|
      ≤ (normWeight M m.outer.degree * partialDerivVec ℝ m.outer (fun y ↦ H y r) 0) *
          ((m.factors.map fun p ↦ normWeight M p.2.degree).prod *
           (m.factors.map fun p ↦ partialDerivVec ℝ p.2 (fun y ↦ Ψ y p.1) 0).prod) := by
        have hnn : 0 ≤ normWeight M m.outer.degree * partialDerivVec ℝ m.outer (fun y ↦ H y r) 0 :=
          by rw [hH_pd r m.outer hdeg2]; have := (hM.normWeight_pos m.outer.degree).le; positivity
        exact mul_le_mul hf_bd hprod_bd (abs_nonneg _) hnn
    _ = (normWeight M m.outer.degree * (m.factors.map fun p ↦ normWeight M p.2.degree).prod) *
          m.eval (fun y ↦ H y r) Ψ 0 := by rw [ChainMonomial.eval, hΨ0]; ring
    _ ≤ normWeight M n * m.eval (fun y ↦ H y r) Ψ 0 := mul_le_mul_of_nonneg_right hwt hEval_nn

/-- Uniform `normWeight`-scaled Denjoy–Carleman derivative bounds across all components of a vector
map `g : (Fin d → ℝ) → (Fin k → ℝ)` on a set `K`. -/
theorem exists_unif_normWeight_bounds {d k : ℕ} {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {K : Set (Fin d → ℝ)} {g : (Fin d → ℝ) → (Fin k → ℝ)}
    (hbd : ∀ j : Fin k, ∃ A B : ℝ, HasDenjoyCarlemanBoundsOn M K (fun x ↦ g x j) A B) :
    ∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ (j : Fin k) (γ : MultiIndex d), ∀ x ∈ K,
      |partialDerivVec ℝ γ (fun y ↦ g y j) x| ≤
        C * R ^ γ.degree * (γ.degree.factorial : ℝ) * normWeight M γ.degree := by
  choose Aj Bj hAj hBj hbd_g using hbd
  refine ⟨1 + ∑ j : Fin k, Aj j,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (hAj j).le),
    (1 + ∑ j : Fin k, Bj j) * M 1,
    mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ (hBj j).le))
      (hM.pos 1),
    fun j γ x hx ↦ ?_⟩
  have hAle : Aj j ≤ 1 + ∑ s : Fin k, Aj s :=
    (Finset.single_le_sum (fun s _ ↦ (hAj s).le) (Finset.mem_univ j)).trans (by linarith)
  have hBle : Bj j ≤ 1 + ∑ s : Fin k, Bj s :=
    (Finset.single_le_sum (fun s _ ↦ (hBj s).le) (Finset.mem_univ j)).trans (by linarith)
  have h1 := ((HasDenjoyCarlemanBoundsOn.mono_constants hM ⟨hAj j, hBj j, hbd_g j⟩ hAle hBle).2.2)
    γ x hx
  calc |partialDerivVec ℝ γ (fun y ↦ g y j) x|
      ≤ (1 + ∑ s : Fin k, Aj s) * (1 + ∑ s : Fin k, Bj s) ^ γ.degree * (γ.degree.factorial : ℝ) *
          ((M 1) ^ γ.degree * normWeight M γ.degree) := by
        simpa [hM.pow_mul_normWeight] using h1
    _ = (1 + ∑ s : Fin k, Aj s) * ((1 + ∑ s : Fin k, Bj s) * M 1) ^ γ.degree *
          (γ.degree.factorial : ℝ) * normWeight M γ.degree := by rw [mul_pow]; ring

/-- Coordinate-sum continuous linear functional `x ↦ ∑ j, x j` on `Fin k → ℝ`. -/
noncomputable def sumCoordCLM (k : ℕ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin k, (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)

@[simp]
theorem sumCoordCLM_apply {k : ℕ} (x : Fin k → ℝ) : sumCoordCLM k x = ∑ j : Fin k, x j := by
  simp [sumCoordCLM, sum_apply]

theorem sumCoordCLM_coe {k : ℕ} :
    (sumCoordCLM k : (Fin k → ℝ) → ℝ) = fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j :=
  funext sumCoordCLM_apply

theorem smul_sumCoordCLM_coe {k : ℕ} (c : ℝ) :
    ((c • sumCoordCLM k : (Fin k → ℝ) →L[ℝ] ℝ) : (Fin k → ℝ) → ℝ) =
      fun x : Fin k → ℝ ↦ c * ∑ j : Fin k, x j :=
  funext fun x ↦ by simp [sumCoordCLM, smul_apply, sum_apply]

/-- Real-analytic Cauchy majorant `invPowMajorant c p x = ((1 - c * ∑ j, x j) ^ (p + 1))⁻¹`. -/
noncomputable def invPowMajorant {k : ℕ} (c : ℝ) (p : ℕ) (x : Fin k → ℝ) : ℝ :=
  ((1 - c * ∑ j : Fin k, x j) ^ (p + 1))⁻¹

theorem analyticAt_invPowMajorant {k : ℕ} (c : ℝ) (p : ℕ) :
    AnalyticAt ℝ (invPowMajorant (k := k) c p) 0 :=
  ((analyticAt_const.sub (analyticAt_const.mul
    (sumCoordCLM_coe ▸ (sumCoordCLM k).analyticAt 0))).pow (p + 1)).inv (by simp)

private lemma partialDerivVec_invPowMajorant {k : ℕ} (c : ℝ) :
    ∀ (n : ℕ) (β : MultiIndex k), β.degree = n → ∀ (p : ℕ) (x : Fin k → ℝ),
      1 - c * ∑ j : Fin k, x j ≠ 0 →
      (p.factorial : ℝ) * partialDerivVec ℝ β (invPowMajorant c p) x =
        ((p + n).factorial : ℝ) * c ^ n * invPowMajorant c (p + n) x
  | 0, β, hβ, p, x, _ => by
    rw [MultiIndex.eq_zero_of_degree_eq_zero hβ]; simp [partialDerivVec_zero]
  | n + 1, β, hβ, p, x, hx => by
    have hβ_ne : β ≠ 0 := fun h ↦ by subst h; simp at hβ
    have ⟨i, hi⟩ : ∃ i : Fin k, 0 < β i := by
      by_contra! h; exact hβ_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let β' : MultiIndex k := β - Pi.single i 1
    have hβ_eq : β = Pi.single i 1 + β' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [β']; omega
      · simp [β', hji]
    have hβ'_deg : β'.degree = n := by
      have h := congr_arg MultiIndex.degree hβ_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hβ] at h; omega
    have hopen : IsOpen {y : Fin k → ℝ | 1 - c * ∑ j : Fin k, y j ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    have hcd : ContDiffAt ℝ ∞ (invPowMajorant c p) x :=
      (((contDiffAt_const.sub (contDiffAt_const.mul
        (sumCoordCLM_coe ▸ (sumCoordCLM k).contDiff.contDiffAt)))).pow (p + 1)).inv
          (pow_ne_zero _ hx)
    rw [hβ_eq, partialDerivVec_single_add i β' (hcd.of_le (by norm_cast; exact le_top))]
    have hev : partialDerivVec ℝ β' (invPowMajorant c p) =ᶠ[𝓝 x]
        fun y ↦ (((p + n).factorial : ℝ) / (p.factorial : ℝ) * c ^ n) *
          invPowMajorant c (p + n) y := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have h := partialDerivVec_invPowMajorant c n β' hβ'_deg p y hy
      have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      field_simp [hp0]; linarith
    rw [hev.fderiv_eq]
    have hstep_deriv : HasFDerivAt (invPowMajorant c (p + n))
        ((((p + n + 1 : ℕ) : ℝ) * c * invPowMajorant c (p + n + 1) x) • sumCoordCLM k) x := by
      have hlin : HasFDerivAt (fun y : Fin k → ℝ ↦ 1 - c * ∑ j : Fin k, y j)
          (-(c • sumCoordCLM k)) x := by
        simpa [zero_sub] using (hasFDerivAt_const (1 : ℝ) x).fun_sub
          ((sumCoordCLM_coe ▸ (sumCoordCLM k).hasFDerivAt).const_mul c)
      have hpow := (hasDerivAt_inv (pow_ne_zero (p + n + 1) hx)).comp_hasFDerivAt x
        (hlin.pow (p + n + 1))
      have hder_eq :
          -(((1 - c * ∑ j : Fin k, x j) ^ (p + n + 1)) ^ 2)⁻¹ •
            (((p + n + 1 : ℕ) • (1 - c * ∑ j : Fin k, x j) ^ (p + n + 1 - 1)) •
              (-(c • sumCoordCLM k))) =
          (((p + n + 1 : ℕ) : ℝ) * c * invPowMajorant c (p + n + 1) x) • sumCoordCLM k := by
        rw [smul_neg, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul]; congr 1
        simp only [invPowMajorant, nsmul_eq_mul, Nat.add_sub_cancel]; field_simp [hx]; ring
      exact hder_eq ▸ hpow
    rw [(hstep_deriv.const_mul _).fderiv]
    simp only [sumCoordCLM, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul]
    have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    rw [show p + (n + 1) = (p + n) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hp0]

theorem partialDerivVec_invPowMajorant_zero {k : ℕ} (c : ℝ) (β : MultiIndex k) :
    partialDerivVec ℝ β (invPowMajorant c 0) 0 = c ^ β.degree * (β.degree.factorial : ℝ) := by
  simpa [invPowMajorant, mul_comm] using
    partialDerivVec_invPowMajorant c β.degree β rfl 0 0 (by simp)

private lemma isWeightSeq_const_one : IsWeightSeq (fun _ ↦ (1 : ℝ)) :=
  ⟨rfl, monotone_const, fun _ _ ↦ by norm_num⟩

/-- Cauchy derivative bounds at `0` for any real-analytic germ `AnalyticAt ℝ f 0`. -/
theorem exists_deriv_bounds_of_analyticAt {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ α : MultiIndex d,
      |partialDerivVec ℝ α f 0| ≤ A * B ^ α.degree * (α.degree.factorial : ℝ) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have hdc := isDenjoyCarlemanOn_of_analyticOnNhd isWeightSeq_const_one isOpen_ball
    (fun x hx ↦ hball hx)
  obtain ⟨A, B, hA, hB, hbd⟩ := hdc.2 {0} (Set.singleton_subset_iff.mpr (mem_ball_self hr))
    isCompact_singleton
  exact ⟨A, hA, B, hB, fun α ↦ by simpa using hbd α 0 rfl⟩

end ChainRule

/-! ### Multivariate composition stability -/

section Composition

namespace IsDenjoyCarlemanOn

/-- **Multivariate Denjoy–Carleman composition stability on open sets.**
If `f ∈ C^M(V)` and every component `g · j ∈ C^M(U)` with `g(U) ⊆ V`, then `f ∘ g ∈ C^M(U)`. -/
theorem comp {d k : ℕ} {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {U : Set (Fin d → ℝ)} {V : Set (Fin k → ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {f : (Fin k → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin k → ℝ)}
    (hf : IsDenjoyCarlemanOn M V f)
    (hg : ∀ j : Fin k, IsDenjoyCarlemanOn M U (fun x ↦ g x j))
    (hmaps : MapsTo g U V) :
    IsDenjoyCarlemanOn M U (f ∘ g) := by
  have hg_cd : ContDiffOn ℝ ∞ g U := contDiffOn_pi.mpr fun j ↦ (hg j).1
  refine ⟨hf.1.comp hg_cd hmaps, fun K hKU hKc ↦ ?_⟩
  have himg_sub : g '' K ⊆ V := fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hmaps (hKU hx)
  obtain ⟨Af, Bf, hAf, hBf, hbd_f⟩ :=
    hf.2 (g '' K) himg_sub (hKc.image_of_continuousOn (hg_cd.continuousOn.mono hKU))
  obtain ⟨Ag, hAg, Bg', hBg', hbd_g⟩ :=
    exists_unif_normWeight_bounds hM fun j ↦ (hg j).2 K hKU hKc
  let Bf' : ℝ := Bf * M 1
  have hBf' : 0 < Bf' := mul_pos hBf (hM.pos 1)
  let F : (Fin k → ℝ) → ℝ := fun y ↦ Af * invPowMajorant Bf' 0 y
  let G : (Fin d → ℝ) → (Fin k → ℝ) := fun x _ ↦ Ag * (invPowMajorant Bg' 0 x - 1)
  have hF_an : AnalyticAt ℝ F 0 := analyticAt_const.mul (analyticAt_invPowMajorant Bf' 0)
  have hG_an : AnalyticAt ℝ G 0 :=
    ((ContinuousLinearMap.pi fun _ : Fin k ↦ ContinuousLinearMap.id ℝ ℝ).analyticAt _).comp
      (analyticAt_const.mul ((analyticAt_invPowMajorant Bg' 0).sub analyticAt_const))
  have hG0 : G 0 = 0 := by ext _; simp [G, invPowMajorant]
  obtain ⟨A₀, hA₀, B₀, hB₀, hbd_FG⟩ :=
    exists_deriv_bounds_of_analyticAt (hF_an.comp_of_eq hG_an hG0)
  have hF_pd : ∀ β : MultiIndex k,
      _root_.partialDerivVec ℝ β F 0 = Af * Bf' ^ β.degree * (β.degree.factorial : ℝ) := fun β ↦ by
    have hsm := partialDerivVec_smul (𝕜 := ℝ) (α := β) Af
      (analyticAt_invPowMajorant Bf' 0).contDiffAt
    change _root_.partialDerivVec ℝ β (Af • invPowMajorant Bf' 0) 0 = _
    simpa [smul_eq_mul, partialDerivVec_invPowMajorant_zero, mul_assoc] using hsm
  have hG_pd : ∀ (j : Fin k) (γ : MultiIndex d), 1 ≤ γ.degree →
      _root_.partialDerivVec ℝ γ (fun x ↦ G x j) 0 =
        Ag * Bg' ^ γ.degree * (γ.degree.factorial : ℝ) := fun _ γ hγ ↦ by
    have hγ0 : γ ≠ 0 := fun h ↦ by subst h; simp at hγ
    have h1 : _root_.partialDerivVec ℝ γ (invPowMajorant Bg' 0 - fun _ ↦ (1 : ℝ)) 0 =
        Bg' ^ γ.degree * (γ.degree.factorial : ℝ) := by
      have heq : invPowMajorant Bg' 0 - (fun _ : Fin d → ℝ ↦ (1 : ℝ)) =
          invPowMajorant Bg' 0 + fun _ ↦ (-1 : ℝ) := funext fun x ↦ by
        change invPowMajorant Bg' 0 x - 1 = invPowMajorant Bg' 0 x + (-1); ring
      rw [heq, partialDerivVec_add (analyticAt_invPowMajorant Bg' 0).contDiffAt
        (contDiffAt_const (c := (-1 : ℝ))),
        show _root_.partialDerivVec ℝ γ (fun _ : Fin d → ℝ ↦ (-1 : ℝ)) 0 = 0 by
          simp [partialDerivVec_const, hγ0],
        add_zero, partialDerivVec_invPowMajorant_zero]
    have hsm := partialDerivVec_smul (𝕜 := ℝ) (α := γ) Ag
      ((analyticAt_invPowMajorant Bg' 0).sub (analyticAt_const (v := (1 : ℝ)))).contDiffAt
    change _root_.partialDerivVec ℝ γ (Ag • (invPowMajorant Bg' 0 - fun _ ↦ (1 : ℝ))) 0 = _
    simpa [smul_eq_mul, h1, mul_assoc] using hsm
  refine ⟨max Af A₀, B₀, lt_of_lt_of_le hAf (le_max_left _ _), hB₀, fun α x hx ↦ ?_⟩
  rcases eq_or_ne α.degree 0 with hdeg0 | hdeg_ne
  · have hα0 : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hdeg0
    subst hα0
    have h0 := hbd_f 0 (g x) ⟨x, hx, rfl⟩
    simp only [partialDerivVec_zero, Function.comp_apply, MultiIndex.degree_zero, pow_zero,
      mul_one, Nat.factorial_zero, Nat.cast_one, hM.zero_eq] at h0 ⊢
    exact h0.trans (le_max_left Af A₀)
  · obtain ⟨l, hl, hlen⟩ := exists_list_multiIndexOfList α
    have hf_cd : ContDiffAt ℝ (l.length : ℕ) f (g x) :=
      (hf.1.contDiffAt (hV.mem_nhds (hmaps (hKU hx)))).of_le (by norm_cast; exact le_top)
    have hg_cd_x : ContDiffAt ℝ (l.length : ℕ) g x :=
      (hg_cd.contDiffAt (hU.mem_nhds (hKU hx))).of_le (by norm_cast; exact le_top)
    rw [← hl, partialDerivVec_comp_eq_evalChainList l hf_cd hg_cd_x]
    have hFG_eq : _root_.partialDerivVec ℝ α (F ∘ G) 0 =
        evalChainList (chainTermsOfList l) F G 0 :=
      hl ▸ partialDerivVec_comp_eq_evalChainList l (hG0 ▸ hF_an.contDiffAt) hG_an.contDiffAt
    have hsum_le : |evalChainList (chainTermsOfList l) f g x| ≤
        normWeight M α.degree * evalChainList (chainTermsOfList l) F G 0 := by
      refine evalChainList_abs_le _ fun t ht ↦ ?_
      have hval := hasOrder_chainTermsOfList l t ht; rw [hlen] at hval
      have hf_bound : |_root_.partialDerivVec ℝ t.outer f (g x)| ≤
          normWeight M t.outer.degree * _root_.partialDerivVec ℝ t.outer F 0 := by
        rw [hF_pd]
        calc |_root_.partialDerivVec ℝ t.outer f (g x)|
            ≤ Af * Bf ^ t.outer.degree * (t.outer.degree.factorial : ℝ) *
                ((M 1) ^ t.outer.degree * normWeight M t.outer.degree) := by
              simpa [hM.pow_mul_normWeight] using hbd_f t.outer (g x) ⟨x, hx, rfl⟩
          _ = normWeight M t.outer.degree *
                (Af * Bf' ^ t.outer.degree * (t.outer.degree.factorial : ℝ)) := by
              dsimp only [Bf']; rw [mul_pow]; ring
      have hprod_bound :
          |(t.factors.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod| ≤
            (t.factors.map fun p ↦ normWeight M p.2.degree).prod *
            (t.factors.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ G y p.1) 0).prod := by
        have haux : ∀ L : List (Fin k × MultiIndex d), (∀ p ∈ L, 1 ≤ p.2.degree) →
            |(L.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod| ≤
              (L.map fun p ↦ normWeight M p.2.degree).prod *
              (L.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ G y p.1) 0).prod := by
          intro L hL; induction L with
          | nil => simp
          | cons p ps ips =>
            simp only [List.map_cons, List.prod_cons, abs_mul]
            have hp1 : 1 ≤ p.2.degree := hL p (by simp)
            have hp_bd : |_root_.partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x| ≤
                normWeight M p.2.degree * _root_.partialDerivVec ℝ p.2 (fun y ↦ G y p.1) 0 := by
              rw [hG_pd p.1 p.2 hp1, mul_comm (normWeight M p.2.degree)]
              exact hbd_g p.1 p.2 x hx
            have hnn1 : 0 ≤ normWeight M p.2.degree *
                _root_.partialDerivVec ℝ p.2 (fun y ↦ G y p.1) 0 := by
              rw [hG_pd p.1 p.2 hp1]; have := (hM.normWeight_pos p.2.degree).le; positivity
            exact (mul_le_mul hp_bd (ips fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
              (abs_nonneg _) hnn1).trans_eq (by ring)
        exact haux t.factors hval.2.1
      have hEval_nn : 0 ≤ t.eval F G 0 := by
        rw [ChainMonomial.eval, hG0, hF_pd]
        refine mul_nonneg (by positivity) (List.prod_nonneg fun r hr ↦ ?_)
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        rw [hG_pd p.1 p.2 (hval.2.1 p hp)]; positivity
      have hwt : normWeight M t.outer.degree *
          (t.factors.map fun p ↦ normWeight M p.2.degree).prod ≤ normWeight M α.degree := by
        have hw := hM.normWeight_mul_prod_le (t.factors.map fun p ↦ p.2.degree) fun a ha ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hval.2.1 p hp
        simpa [List.length_map, List.map_map, Function.comp_def, hval.1, hval.2.2] using hw
      rw [ChainMonomial.eval, abs_mul]
      calc |_root_.partialDerivVec ℝ t.outer f (g x)| *
              |(t.factors.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ g y p.1) x).prod|
          ≤ (normWeight M t.outer.degree * _root_.partialDerivVec ℝ t.outer F 0) *
              ((t.factors.map fun p ↦ normWeight M p.2.degree).prod *
               (t.factors.map fun p ↦ _root_.partialDerivVec ℝ p.2 (fun y ↦ G y p.1) 0).prod) := by
            have hnn : 0 ≤ normWeight M t.outer.degree * _root_.partialDerivVec ℝ t.outer F 0 := by
              rw [hF_pd]; have := (hM.normWeight_pos t.outer.degree).le; positivity
            exact mul_le_mul hf_bound hprod_bound (abs_nonneg _) hnn
        _ = (normWeight M t.outer.degree *
              (t.factors.map fun p ↦ normWeight M p.2.degree).prod) * t.eval F G 0 := by
            rw [ChainMonomial.eval, hG0]; ring
        _ ≤ normWeight M α.degree * t.eval F G 0 := mul_le_mul_of_nonneg_right hwt hEval_nn
    rw [hl]
    calc |evalChainList (chainTermsOfList l) f g x|
        ≤ normWeight M α.degree * evalChainList (chainTermsOfList l) F G 0 := hsum_le
      _ = normWeight M α.degree * _root_.partialDerivVec ℝ α (F ∘ G) 0 := by rw [hFG_eq]
      _ ≤ normWeight M α.degree * |_root_.partialDerivVec ℝ α (F ∘ G) 0| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hM.normWeight_pos _).le
      _ ≤ M α.degree * (A₀ * B₀ ^ α.degree * (α.degree.factorial : ℝ)) :=
          mul_le_mul (hM.normWeight_le _) (hbd_FG α) (abs_nonneg _) (hM.pos _).le
      _ ≤ M α.degree * (max Af A₀ * B₀ ^ α.degree * (α.degree.factorial : ℝ)) := by
          have hMk := (hM.pos α.degree).le; have hA : A₀ ≤ max Af A₀ := le_max_right _ _; gcongr
      _ = max Af A₀ * B₀ ^ α.degree * (α.degree.factorial : ℝ) * M α.degree := by ring

end IsDenjoyCarlemanOn

namespace IsDenjoyCarlemanAt

/-- **Local multivariate Denjoy–Carleman composition stability.**
If `f ∈ C^M_{g(x₀)}` and every component `g · j ∈ C^M_{x₀}`, then `f ∘ g ∈ C^M_{x₀}`. -/
theorem comp {d k : ℕ} {M : ℕ → ℝ} (hM : IsWeightSeq M)
    {x₀ : Fin d → ℝ} {f : (Fin k → ℝ) → ℝ} {g : (Fin d → ℝ) → (Fin k → ℝ)}
    (hf : IsDenjoyCarlemanAt M (g x₀) f)
    (hg : ∀ j : Fin k, IsDenjoyCarlemanAt M x₀ (fun x ↦ g x j)) :
    IsDenjoyCarlemanAt M x₀ (f ∘ g) := by
  rcases hf with ⟨V, hV_nhds, hV_open, hfV⟩
  choose Uj hUj_nhds hUj_open hgUj using hg
  let U₀ : Set (Fin d → ℝ) := ⋂ j : Fin k, Uj j
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite hUj_open
  have hg_cont : ContinuousOn g U₀ := continuousOn_pi.mpr fun j ↦
    ((hgUj j).1.continuousOn).mono (iInter_subset Uj j)
  let U : Set (Fin d → ℝ) := U₀ ∩ g ⁻¹' V
  have hU_open : IsOpen U := hg_cont.isOpen_inter_preimage hU₀_open hV_open
  have hx₀U : x₀ ∈ U :=
    ⟨mem_of_mem_nhds (iInter_mem.mpr hUj_nhds), show g x₀ ∈ V from mem_of_mem_nhds hV_nhds⟩
  refine ⟨U, hU_open.mem_nhds hx₀U, hU_open,
    hfV.comp hM hU_open hV_open
      (fun j ↦ (hgUj j).mono (inter_subset_left.trans (iInter_subset Uj j)))
      (fun _ hx ↦ hx.2)⟩

end IsDenjoyCarlemanAt

end Composition

end

end Ultradifferentiable
