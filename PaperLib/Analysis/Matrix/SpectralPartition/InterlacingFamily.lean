/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.CommonInterlacer

/-!
# Interlacing Families and Largest-Root Selection

Develops the Marcus–Spielman–Srivastava interlacing-family selection theorem on top of Brändén
interlacing (`Polynomial.BrandenInterlaces`), Wagner's linear-combination lemma, and Fell's
common-interlacer theorem (`Polynomial.exists_common_interlacer_of_pairwise_convex_splits`):

1. **Maximum real root** (`Polynomial.maxRoot`): largest root `q.sortedRootsDesc.headD 0` of a real
   polynomial, with exact membership and upper-bound characterizations for positive-leading
   real-rooted polynomials of positive degree.
2. **Weighted common-interlacer selection**
   (`Polynomial.exists_maxRoot_le_sum_of_brandenInterlaces`): if `(f i)_{i ∈ s}` have equal
   positive degree, positive leading coefficients, and share a common left interlacer `h`, then
   every nontrivial nonnegative combination `∑ i ∈ s, p i • f i` shares the left interlacer `h`
   and dominates `f i` in maximum root for some `i ∈ s` with `0 < p i`.
3. **Inductive interlacing family theorem** (`Polynomial.exists_choice_maxRoot_le_expectation`):
   for any finite product probability space `(κ : Fin m → Type u)`, if every intermediate pairwise
   conditional convex combination splits over `ℝ`, then some positive-weight realization achieves
   a maximum root at most the maximum root of the expected polynomial.

## Main declarations

* `Polynomial.maxRoot`, `Polynomial.maxRoot_def`, `Polynomial.maxRoot_zero`,
  `Polynomial.maxRoot_one`, `Polynomial.maxRoot_C`, `Polynomial.maxRoot_X`,
  `Polynomial.maxRoot_X_sub_C`, `Polynomial.maxRoot_X_add_C`, `Polynomial.maxRoot_eq_getElem_zero`,
  `Polynomial.maxRoot_mem_roots`, `Polynomial.le_maxRoot_of_mem_roots`,
  `Polynomial.maxRoot_le_iff_forall_mem_roots`, `Polynomial.maxRoot_lt_of_eval_ne_zero_of_le`.
* `Polynomial.isPosLeadRealRooted_sum_of_brandenInterlaces`,
  `Polynomial.brandenInterlaces_sum_of_brandenInterlaces`,
  `Polynomial.natDegree_sum_eq_of_pos_leadingCoeff`,
  `Polynomial.exists_maxRoot_le_sum_of_brandenInterlaces`.
* `Polynomial.expectedPoly`, `Polynomial.expectedPoly_def`, `Polynomial.expectedPoly_zero`,
  `Polynomial.IsInterlacingFamily`, `Polynomial.isInterlacingFamily_zero`,
  `Polynomial.isInterlacingFamily_succ_iff`,
  `Polynomial.exists_choice_maxRoot_le_expectation`,
  `Polynomial.exists_choice_maxRoot_le_expectedPoly_of_weighted_splits`.
* `Polynomial.maxRoot_quad_interlacing_witness`,
  `Polynomial.not_splits_convex_comb_noninterlacing_witness`.
-/

public section

namespace Polynomial

/-! ### 1. Maximum Real Root API -/

section MaxRoot

/-- The largest real root of `q : ℝ[X]`, given by `q.sortedRootsDesc.headD 0` (returning `0` when
`q` has no real roots). -/
noncomputable def maxRoot (q : ℝ[X]) : ℝ := q.sortedRootsDesc.headD 0

/-- Definitional expansion of `Polynomial.maxRoot`. -/
theorem maxRoot_def (q : ℝ[X]) : q.maxRoot = q.sortedRootsDesc.headD 0 := by
  rw [maxRoot]

/-- The maximum root of `0` defaults to `0`. -/
@[simp]
theorem maxRoot_zero : (0 : ℝ[X]).maxRoot = 0 := by
  simp [maxRoot_def, sortedRootsDesc_def]

/-- The maximum root of a constant polynomial defaults to `0`. -/
@[simp]
theorem maxRoot_C (c : ℝ) : (C c).maxRoot = 0 := by
  simp [maxRoot_def, sortedRootsDesc_def]

/-- The maximum root of `1` defaults to `0`. -/
@[simp]
theorem maxRoot_one : (1 : ℝ[X]).maxRoot = 0 := by
  simpa using maxRoot_C (1 : ℝ)

private lemma length_sortedRootsDesc_pos {q : ℝ[X]} (hq : q.IsPosLeadRealRooted)
    (hdeg : 1 ≤ q.natDegree) : 0 < q.sortedRootsDesc.length := by
  rw [length_sortedRootsDesc_of_splits hq.splits]
  exact hdeg

private lemma list_headD_eq_getElem_zero {l : List ℝ} (h : 0 < l.length) :
    l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons a t => rfl

/-- For a positive-leading real-rooted polynomial of degree at least `1`, `q.maxRoot` equals
`q.sortedRootsDesc[0]`. -/
theorem maxRoot_eq_getElem_zero {q : ℝ[X]} (hq : q.IsPosLeadRealRooted)
    (hdeg : 1 ≤ q.natDegree) :
    q.maxRoot = q.sortedRootsDesc[0]'(by
      rw [length_sortedRootsDesc_of_splits hq.splits]
      exact hdeg) := by
  rw [maxRoot_def]
  exact list_headD_eq_getElem_zero (length_sortedRootsDesc_pos hq hdeg)

/-- For a positive-leading real-rooted polynomial of degree at least `1`, `q.maxRoot` is a root
of `q`. -/
theorem maxRoot_mem_roots {q : ℝ[X]} (hq : q.IsPosLeadRealRooted) (hdeg : 1 ≤ q.natDegree) :
    q.maxRoot ∈ q.roots := by
  rw [maxRoot_eq_getElem_zero hq hdeg]
  exact mem_sortedRootsDesc.mp (List.getElem_mem (length_sortedRootsDesc_pos hq hdeg))

/-- Every real root of `q` is at most `q.maxRoot` when `q` is positive-leading real-rooted of
degree at least `1`. -/
theorem le_maxRoot_of_mem_roots {q : ℝ[X]} (hq : q.IsPosLeadRealRooted) (hdeg : 1 ≤ q.natDegree)
    {r : ℝ} (hr : r ∈ q.roots) : r ≤ q.maxRoot := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (mem_sortedRootsDesc.mpr hr)
  rw [maxRoot_eq_getElem_zero hq hdeg]
  exact sortedRootsDesc_antitone (length_sortedRootsDesc_pos hq hdeg) hk (Nat.zero_le k)

/-- Upper-bound characterization of `q.maxRoot` for positive-leading real-rooted polynomials of
positive degree: `q.maxRoot ≤ B ↔ ∀ r ∈ q.roots, r ≤ B`. -/
theorem maxRoot_le_iff_forall_mem_roots {q : ℝ[X]} (hq : q.IsPosLeadRealRooted)
    (hdeg : 1 ≤ q.natDegree) {B : ℝ} :
    q.maxRoot ≤ B ↔ ∀ r ∈ q.roots, r ≤ B :=
  ⟨fun h _ hr ↦ (le_maxRoot_of_mem_roots hq hdeg hr).trans h,
    fun h ↦ h q.maxRoot (maxRoot_mem_roots hq hdeg)⟩

/-- The maximum root of `X - C r` is `r`. -/
@[simp]
theorem maxRoot_X_sub_C (r : ℝ) : (X - C r).maxRoot = r := by
  have hpos := isPosLeadRealRooted_X_sub_C r
  have hdeg : 1 ≤ (X - C r : ℝ[X]).natDegree := by rw [natDegree_X_sub_C]
  have hmem : (X - C r).maxRoot ∈ (X - C r).roots := maxRoot_mem_roots hpos hdeg
  rw [roots_X_sub_C, Multiset.mem_singleton] at hmem
  exact hmem

/-- The maximum root of `X + C r` is `-r`. -/
@[simp]
theorem maxRoot_X_add_C (r : ℝ) : (X + C r).maxRoot = -r := by
  rw [show X + C r = X - C (-r) by simp [sub_eq_add_neg]]
  exact maxRoot_X_sub_C (-r)

/-- The maximum root of `X` is `0`. -/
@[simp]
theorem maxRoot_X : (X : ℝ[X]).maxRoot = 0 := by
  simpa using maxRoot_X_sub_C (0 : ℝ)

/-- If `q` is positive-leading real-rooted of degree at least `1` and does not vanish on `[B, ∞)`,
then `q.maxRoot < B`. -/
theorem maxRoot_lt_of_eval_ne_zero_of_le {q : ℝ[X]} (hq : q.IsPosLeadRealRooted)
    (hdeg : 1 ≤ q.natDegree) {B : ℝ} (hne : ∀ x : ℝ, B ≤ x → q.eval x ≠ 0) :
    q.maxRoot < B := by
  by_contra! hle
  exact hne q.maxRoot hle ((mem_roots hq.ne_zero).mp (maxRoot_mem_roots hq hdeg))

end MaxRoot

/-! ### 2. Weighted Finite Sums and Largest-Root Selection -/

section WeightedSelection

private lemma filter_posWeights_spec {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp_pos : 0 < ∑ i ∈ s, p i) :
    let spos := s.filter fun i ↦ 0 < p i
    spos.Nonempty ∧ ∑ i ∈ s, C (p i) * f i = ∑ i ∈ spos, C (p i) * f i := by
  classical
  let spos := s.filter fun i ↦ 0 < p i
  have hspos_ne : spos.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hzero : ∑ i ∈ s, p i = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hnot : ¬ (0 < p i) := fun hlt ↦ by
        have hmem : i ∈ spos := Finset.mem_filter.mpr ⟨hi, hlt⟩
        rw [h0] at hmem
        exact Finset.notMem_empty i hmem
      linarith [hp i hi]
    linarith
  have heq : ∑ i ∈ s, C (p i) * f i = ∑ i ∈ spos, C (p i) * f i := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < p i)]
    have h0 : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < p i), C (p i) * f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        obtain ⟨his, hnp⟩ := Finset.mem_filter.mp hi
        have hpi0 : p i = 0 := le_antisymm (not_lt.mp hnp) (hp i his)
        simp [hpi0]
    rw [h0, add_zero]
  exact ⟨hspos_ne, heq⟩

private lemma natDegree_sum_eq_of_pos_leadingCoeff_posWeights {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ[X]) (p : ι → ℝ) {n : ℕ}
    (hdeg : ∀ i ∈ s, (f i).natDegree = n)
    (hlead : ∀ i ∈ s, 0 < (f i).leadingCoeff)
    (hp : ∀ i ∈ s, 0 < p i) :
    (∑ i ∈ s, C (p i) * f i).natDegree = n ∧
      0 < (∑ i ∈ s, C (p i) * f i).leadingCoeff := by
  set avg := ∑ i ∈ s, C (p i) * f i
  have hle : avg.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le s _ fun i hi ↦ ?_
    exact (natDegree_C_mul_le (p i) (f i)).trans (hdeg i hi).le
  have hcoeff_n : avg.coeff n = ∑ i ∈ s, p i * (f i).leadingCoeff := by
    simp only [avg, finsetSum_coeff, coeff_C_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← hdeg i hi, coeff_natDegree]
  have hpos_n : 0 < avg.coeff n := by
    rw [hcoeff_n]
    exact Finset.sum_pos (fun i hi ↦ mul_pos (hp i hi) (hlead i hi)) hs
  have hge : n ≤ avg.natDegree := le_natDegree_of_ne_zero hpos_n.ne'
  have hdeg_eq : avg.natDegree = n := le_antisymm hle hge
  refine ⟨hdeg_eq, ?_⟩
  rwa [leadingCoeff, hdeg_eq]

/-- Degree and leading-coefficient preservation for nontrivial nonnegative linear combinations of
equal-degree polynomials with positive leading coefficients. -/
theorem natDegree_sum_eq_of_pos_leadingCoeff {ι : Type*} (s : Finset ι)
    (f : ι → ℝ[X]) (p : ι → ℝ) {n : ℕ}
    (hdeg : ∀ i ∈ s, (f i).natDegree = n)
    (hlead : ∀ i ∈ s, 0 < (f i).leadingCoeff)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp_pos : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, C (p i) * f i).natDegree = n ∧
      0 < (∑ i ∈ s, C (p i) * f i).leadingCoeff := by
  classical
  obtain ⟨hspos_ne, heq⟩ := filter_posWeights_spec s f p hp hp_pos
  rw [heq]
  exact natDegree_sum_eq_of_pos_leadingCoeff_posWeights _ hspos_ne f p
    (fun i hi ↦ hdeg i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ hlead i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2)

private lemma sum_brandenInterlaces_posWeights {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {h : ℝ[X]} (hh : h.IsPosLeadRealRooted) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).IsPosLeadRealRooted)
    (hint : ∀ i ∈ s, h.BrandenInterlaces (f i))
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 < p i) :
    (∑ i ∈ s, C (p i) * f i).IsPosLeadRealRooted ∧
      h.BrandenInterlaces (∑ i ∈ s, C (p i) * f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have ha_pos := hf a (Finset.mem_insert_self a t)
    have hpa := hp a (Finset.mem_insert_self a t)
    have hia := hint a (Finset.mem_insert_self a t)
    have hca : (C (p a) * f a).IsPosLeadRealRooted := isPosLeadRealRooted_C_mul hpa ha_pos
    have hica : h.BrandenInterlaces (C (p a) * f a) := by
      have hcomb := hia.linearCombination_right ha_pos ha_pos hh hia hpa.le le_rfl
      simpa using hcomb
    rcases t.eq_empty_or_nonempty with rfl | ht_ne
    · simp only [Finset.sum_empty, add_zero]
      exact ⟨hca, hica⟩
    · obtain ⟨ht_pos, ht_int⟩ := ih ht_ne
        (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
      have hpos := isPosLeadRealRooted_linearCombination_of_brandenInterlaces_left
        hca ht_pos hh hica ht_int zero_le_one zero_le_one (by norm_num)
      have hint' := hica.linearCombination_right hca ht_pos hh ht_int zero_le_one zero_le_one
      simpa only [C_1, one_mul] using And.intro hpos hint'

/-- Any nontrivial nonnegative weighted sum of positive-leading real-rooted polynomials sharing a
common left interlacer `h` is positive-leading real-rooted. -/
theorem isPosLeadRealRooted_sum_of_brandenInterlaces {ι : Type*} (s : Finset ι)
    {h : ℝ[X]} (hh : h.IsPosLeadRealRooted) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).IsPosLeadRealRooted)
    (hint : ∀ i ∈ s, h.BrandenInterlaces (f i))
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hp_pos : 0 < ∑ i ∈ s, p i) :
    (∑ i ∈ s, C (p i) * f i).IsPosLeadRealRooted := by
  classical
  obtain ⟨hspos_ne, heq⟩ := filter_posWeights_spec s f p hp hp_pos
  rw [heq]
  exact (sum_brandenInterlaces_posWeights _ hspos_ne hh f
    (fun i hi ↦ hf i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ hint i (Finset.mem_filter.mp hi).1)
    p (fun i hi ↦ (Finset.mem_filter.mp hi).2)).1

/-- Any nontrivial nonnegative weighted sum of positive-leading real-rooted polynomials sharing a
common left interlacer `h` is still interlaced on the left by `h`. -/
theorem brandenInterlaces_sum_of_brandenInterlaces {ι : Type*} (s : Finset ι)
    {h : ℝ[X]} (hh : h.IsPosLeadRealRooted) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, (f i).IsPosLeadRealRooted)
    (hint : ∀ i ∈ s, h.BrandenInterlaces (f i))
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hp_pos : 0 < ∑ i ∈ s, p i) :
    h.BrandenInterlaces (∑ i ∈ s, C (p i) * f i) := by
  classical
  obtain ⟨hspos_ne, heq⟩ := filter_posWeights_spec s f p hp hp_pos
  rw [heq]
  exact (sum_brandenInterlaces_posWeights _ hspos_ne hh f
    (fun i hi ↦ hf i (Finset.mem_filter.mp hi).1)
    (fun i hi ↦ hint i (Finset.mem_filter.mp hi).1)
    p (fun i hi ↦ (Finset.mem_filter.mp hi).2)).2

private lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

private lemma list_prod_nonneg' : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.prod
  | [], _ => by simp
  | a :: t, ht => by
    rw [List.prod_cons]
    exact mul_nonneg (ht a (by simp)) (list_prod_nonneg' t fun x hx ↦ ht x (by simp [hx]))

private lemma list_prod_pos' : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | a :: t, ht => by
    rw [List.prod_cons]
    exact mul_pos (ht a (by simp)) (list_prod_pos' t fun x hx ↦ ht x (by simp [hx]))

private lemma eval_nonpos_of_le_maxRoot_of_brandenInterlaces {h q avg : ℝ[X]}
    (hh : h.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted) (havg : avg.IsPosLeadRealRooted)
    (hq_deg : 1 ≤ q.natDegree) (havg_deg : 1 ≤ avg.natDegree)
    (hiq : h.BrandenInterlaces q) (hiavg : h.BrandenInterlaces avg)
    {M : ℝ} (hM_gt : avg.maxRoot < M) (hM_le : M ≤ q.maxRoot) :
    q.eval M ≤ 0 := by
  have hq_len : 0 < q.sortedRootsDesc.length := length_sortedRootsDesc_pos hq hq_deg
  have hev : q.eval M = q.leadingCoeff * (q.sortedRootsDesc.map fun r ↦ M - r).prod :=
    eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hq.splits M
  rw [hev]
  cases hlist : q.sortedRootsDesc with
  | nil => simp [hlist] at hq_len
  | cons r₀ tail =>
    rw [List.map_cons, List.prod_cons]
    have hr₀ : r₀ = q.maxRoot := by
      rw [maxRoot_def, hlist]
      rfl
    have hhead_nonpos : M - r₀ ≤ 0 := by linarith
    have htail_nonneg : 0 ≤ (tail.map fun r ↦ M - r).prod := by
      refine list_prod_nonneg' _ ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr_tail, rfl⟩ := hx
      obtain ⟨k, _, hkr⟩ := List.getElem_of_mem hr_tail
      have hj_len : k + 1 < q.sortedRootsDesc.length := by
        rw [hlist, List.length_cons]
        omega
      have hj_eq : q.sortedRootsDesc[k + 1]'hj_len = r := by
        simp [hlist, hkr]
      have hhas_h : h.HasInterlacingRoots q := hiq.hasInterlacingRoots hh.ne_zero hq.ne_zero
      have hh_len : 0 < h.sortedRootsDesc.length := by
        have hlen := hhas_h.1
        omega
      have hle_tail : r ≤ q.sortedRootsDesc[1]'(by omega) := by
        rw [← hj_eq]
        exact sortedRootsDesc_antitone (by omega) hj_len (Nat.le_add_left 1 k)
      have hle_h0 : q.sortedRootsDesc[1]'(by omega) ≤ h.sortedRootsDesc[0]'hh_len :=
        hhas_h.2.2 0 hh_len (by omega)
      have hhas_avg : h.HasInterlacingRoots avg := hiavg.hasInterlacingRoots hh.ne_zero havg.ne_zero
      have havg_len : 0 < avg.sortedRootsDesc.length := length_sortedRootsDesc_pos havg havg_deg
      have hh0_le_avg0 : h.sortedRootsDesc[0]'hh_len ≤ avg.sortedRootsDesc[0]'havg_len :=
        hhas_avg.2.1 0 hh_len havg_len
      have havg0 : avg.sortedRootsDesc[0]'havg_len = avg.maxRoot :=
        (maxRoot_eq_getElem_zero havg havg_deg).symm
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hq.leadingCoeff_pos.le
      (mul_nonpos_of_nonpos_of_nonneg hhead_nonpos htail_nonneg)

/-- **Largest-root selection for weighted interlacing combinations** (Marcus–Spielman–Srivastava,
Lemma 3.2): if `(f i)_{i ∈ s}` all have degree `n ≥ 1`, positive leading coefficients, split
over `ℝ`, and share a common left interlacer `h`, then any nontrivial nonnegative linear
combination `avg = ∑ i ∈ s, C (p i) * f i` has `maxRoot (f i) ≤ maxRoot avg` for some `i ∈ s`
with `0 < p i`. -/
theorem exists_maxRoot_le_sum_of_brandenInterlaces {ι : Type*} (s : Finset ι)
    {h : ℝ[X]} (hh : h.IsPosLeadRealRooted) (f : ι → ℝ[X]) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ i ∈ s, (f i).IsPosLeadRealRooted)
    (hdeg : ∀ i ∈ s, (f i).natDegree = n)
    (hint : ∀ i ∈ s, h.BrandenInterlaces (f i))
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hp_pos : 0 < ∑ i ∈ s, p i) :
    ∃ i ∈ s, 0 < p i ∧ (f i).maxRoot ≤ (∑ j ∈ s, C (p j) * f j).maxRoot := by
  classical
  set avg := ∑ j ∈ s, C (p j) * f j
  have havg_pos : avg.IsPosLeadRealRooted :=
    isPosLeadRealRooted_sum_of_brandenInterlaces s hh f hf hint p hp hp_pos
  have havg_int : h.BrandenInterlaces avg :=
    brandenInterlaces_sum_of_brandenInterlaces s hh f hf hint p hp hp_pos
  have havg_deg : avg.natDegree = n :=
    (natDegree_sum_eq_of_pos_leadingCoeff s f p hdeg
      (fun i hi ↦ (hf i hi).leadingCoeff_pos) hp hp_pos).1
  obtain ⟨hspos_ne, _⟩ := filter_posWeights_spec s f p hp hp_pos
  let spos := s.filter fun i ↦ 0 < p i
  by_contra! hnot
  let M : ℝ := spos.inf' hspos_ne fun i ↦ (f i).maxRoot
  have hM_gt : avg.maxRoot < M := by
    rw [Finset.lt_inf'_iff hspos_ne]
    intro i hi
    obtain ⟨his, hpi⟩ := Finset.mem_filter.mp hi
    exact hnot i his hpi
  have havg_eval_pos : 0 < avg.eval M := by
    rw [eval_eq_leadingCoeff_mul_prod_sortedRootsDesc havg_pos.splits M]
    refine mul_pos havg_pos.leadingCoeff_pos (list_prod_pos' _ ?_)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hr_le := le_maxRoot_of_mem_roots havg_pos (havg_deg ▸ hn) (mem_sortedRootsDesc.mp hr)
    linarith
  have havg_eval_nonpos : avg.eval M ≤ 0 := by
    have heval : avg.eval M = ∑ i ∈ s, p i * (f i).eval M := by
      simp only [avg, eval_finset_sum', eval_mul, eval_C]
    rw [heval]
    refine Finset.sum_nonpos fun i hi ↦ ?_
    by_cases hpi : 0 < p i
    · have hM_le : M ≤ (f i).maxRoot :=
        Finset.inf'_le (fun j ↦ (f j).maxRoot) (Finset.mem_filter.mpr ⟨hi, hpi⟩)
      have hfi_nonpos := eval_nonpos_of_le_maxRoot_of_brandenInterlaces hh (hf i hi) havg_pos
        (hdeg i hi ▸ hn) (havg_deg ▸ hn) (hint i hi) havg_int hM_gt hM_le
      exact mul_nonpos_of_nonneg_of_nonpos hpi.le hfi_nonpos
    · have hpi0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp i hi)
      simp [hpi0]
  linarith

end WeightedSelection

/-! ### 3. Inductive Interlacing Family Theorem -/

section InterlacingFamilyTree

universe u

/-- Expected real polynomial over a finite product distribution `∏ i : Fin m, p i (x i)`. -/
noncomputable def expectedPoly {m : ℕ} (κ : Fin m → Type u)
    (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin m, κ i) → ℝ[X]) (p : ∀ i : Fin m, κ i → ℝ) : ℝ[X] :=
  ∑ x ∈ @Finset.univ (∀ i : Fin m, κ i) (@Pi.instFintype _ _ _ _ hκ),
    C (∏ i : Fin m, p i (x i)) * f x

/-- Definitional expansion of `Polynomial.expectedPoly`. -/
theorem expectedPoly_def {m : ℕ} (κ : Fin m → Type u) (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin m, κ i) → ℝ[X]) (p : ∀ i : Fin m, κ i → ℝ) :
    expectedPoly κ hκ f p =
      ∑ x ∈ @Finset.univ (∀ i : Fin m, κ i) (@Pi.instFintype _ _ _ _ hκ),
        C (∏ i : Fin m, p i (x i)) * f x := by
  rw [expectedPoly]

private def piSuccEquiv {m : ℕ} (κ : Fin (m + 1) → Type u) :
    (∀ i : Fin (m + 1), κ i) ≃ κ 0 × ∀ j : Fin m, κ j.succ where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun z := Fin.cases z.1 z.2
  left_inv x := _root_.funext fun i ↦
    Fin.cases (motive := fun i ↦ Fin.cases (x 0) (fun j ↦ x j.succ) i = x i) rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl rfl

/-- At `m = 0`, `expectedPoly` collapses to evaluating `f` at `finZeroElim`. -/
@[simp]
theorem expectedPoly_zero (κ : Fin 0 → Type u) (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin 0, κ i) → ℝ[X]) (p : ∀ i : Fin 0, κ i → ℝ) :
    expectedPoly κ hκ f p = f finZeroElim := by
  have huniv :
      @Finset.univ (∀ i : Fin 0, κ i) (@Pi.instFintype _ _ _ _ hκ) = {finZeroElim} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact _root_.funext fun i ↦ Fin.elim0 i
  rw [expectedPoly_def, huniv, Finset.sum_singleton]
  simp

private lemma expectedPoly_succ {m : ℕ} (κ : Fin (m + 1) → Type u)
    (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin (m + 1), κ i) → ℝ[X]) (p : ∀ i : Fin (m + 1), κ i → ℝ) :
    expectedPoly κ hκ f p =
      ∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) *
        expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
          (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ) := by
  have hbij :
      ∑ x ∈ @Finset.univ (∀ i : Fin (m + 1), κ i) (@Pi.instFintype _ _ _ _ hκ),
          C (∏ i : Fin (m + 1), p i (x i)) * f x =
        ∑ z ∈ @Finset.univ (κ 0) (hκ 0) ×ˢ
            @Finset.univ (∀ j : Fin m, κ j.succ)
              (@Pi.instFintype (Fin m) (fun j ↦ κ j.succ) _ _ fun j ↦ hκ j.succ),
          C (∏ i : Fin (m + 1), p i ((piSuccEquiv κ).symm z i)) *
            f ((piSuccEquiv κ).symm z) := by
    refine Finset.sum_bij (fun x _ ↦ piSuccEquiv κ x) (fun _ _ ↦ Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ (piSuccEquiv κ).injective h)
      (fun z _ ↦ ⟨(piSuccEquiv κ).symm z, Finset.mem_univ _, (piSuccEquiv κ).apply_symm_apply z⟩)
      (fun x _ ↦ by simp only [Equiv.symm_apply_apply])
  rw [expectedPoly_def, hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [expectedPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [piSuccEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ, Fin.cases_zero,
    Fin.cases_succ, C_mul, mul_assoc]

/-- Recursive Marcus–Spielman–Srivastava interlacing family condition for a finite-product
polynomial family `(f x)` with coordinate weights `(p i)`. -/
def IsInterlacingFamily :
    ∀ {m : ℕ} (κ : Fin m → Type u), (∀ i, Fintype (κ i)) →
      ((∀ i : Fin m, κ i) → ℝ[X]) → (∀ i : Fin m, κ i → ℝ) → Prop
  | 0, _, _, f, _ => (f finZeroElim).IsPosLeadRealRooted
  | _ + 1, κ, hκ, f, p =>
      (∀ a : κ 0, IsInterlacingFamily (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
        (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ)) ∧
      (∀ a₁ a₂ : κ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (C (1 - t) *
            expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
              (fun y ↦ f (Fin.cases a₁ y)) (fun j ↦ p j.succ) +
          C t *
            expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
              (fun y ↦ f (Fin.cases a₂ y)) (fun j ↦ p j.succ)).Splits)

/-- At `m = 0`, `IsInterlacingFamily` holds iff `f finZeroElim` is positive-leading
real-rooted. -/
@[simp]
theorem isInterlacingFamily_zero (κ : Fin 0 → Type u) (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin 0, κ i) → ℝ[X]) (p : ∀ i : Fin 0, κ i → ℝ) :
    IsInterlacingFamily κ hκ f p ↔ (f finZeroElim).IsPosLeadRealRooted := by
  rfl

/-- Unfolding of `IsInterlacingFamily` at `m + 1`. -/
theorem isInterlacingFamily_succ_iff {m : ℕ} (κ : Fin (m + 1) → Type u)
    (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin (m + 1), κ i) → ℝ[X]) (p : ∀ i : Fin (m + 1), κ i → ℝ) :
    IsInterlacingFamily κ hκ f p ↔
      (∀ a : κ 0, IsInterlacingFamily (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
        (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ)) ∧
      (∀ a₁ a₂ : κ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (C (1 - t) *
            expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
              (fun y ↦ f (Fin.cases a₁ y)) (fun j ↦ p j.succ) +
          C t *
            expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
              (fun y ↦ f (Fin.cases a₂ y)) (fun j ↦ p j.succ)).Splits) := by
  rfl

/-- **Inductive interlacing family selection theorem** (Marcus–Spielman–Srivastava 2015,
Theorem 3.6): if `(f x)` is an interlacing family of positive-leading real-rooted polynomials of
equal degree `n ≥ 1` on a finite product space `(κ : Fin m → Type u)` with nonnegative weights
`p i a` having strictly positive coordinate sums, then `expectedPoly κ hκ f p` is positive-leading
real-rooted of degree `n` and some positive-weight realization `x` satisfies
`(f x).maxRoot ≤ (expectedPoly κ hκ f p).maxRoot`. -/
theorem exists_choice_maxRoot_le_expectation :
    ∀ {m : ℕ} (κ : Fin m → Type u) (hκ : ∀ i, Fintype (κ i))
      (f : (∀ i : Fin m, κ i) → ℝ[X]) (p : ∀ i : Fin m, κ i → ℝ) {n : ℕ},
      1 ≤ n →
      (∀ x, (f x).IsPosLeadRealRooted) →
      (∀ x, (f x).natDegree = n) →
      (∀ i a, 0 ≤ p i a) →
      (∀ i, 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a) →
      IsInterlacingFamily κ hκ f p →
      (expectedPoly κ hκ f p).IsPosLeadRealRooted ∧
        (expectedPoly κ hκ f p).natDegree = n ∧
        ∃ x : ∀ i : Fin m, κ i,
          (∀ i, 0 < p i (x i)) ∧ (f x).maxRoot ≤ (expectedPoly κ hκ f p).maxRoot
  | 0, κ, hκ, f, p, n, _, hf, hdeg, _, _, _ => by
    rw [expectedPoly_zero]
    refine ⟨hf finZeroElim, hdeg finZeroElim, finZeroElim, fun i ↦ i.elim0, le_rfl⟩
  | m + 1, κ, hκ, f, p, n, hn, hf, hdeg, hp_nn, hp_pos, hif => by
    have hκ0_ne : (@Finset.univ (κ 0) (hκ 0)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 := hp_pos 0
      rw [h, Finset.sum_empty] at h0
      exact lt_irrefl 0 h0
    let κ' := fun j : Fin m ↦ κ j.succ
    let hκ' := fun j : Fin m ↦ hκ j.succ
    let p' := fun j : Fin m ↦ p j.succ
    let g : κ 0 → ℝ[X] := fun a ↦ expectedPoly κ' hκ' (fun y ↦ f (Fin.cases a y)) p'
    have hg_ih (a : κ 0) := exists_choice_maxRoot_le_expectation κ' hκ' (fun y ↦ f (Fin.cases a y))
      p' hn (fun y ↦ hf (Fin.cases a y)) (fun y ↦ hdeg (Fin.cases a y))
      (fun j b ↦ hp_nn j.succ b) (fun j ↦ hp_pos j.succ) (hif.1 a)
    obtain ⟨h, _, hh_pos, _, hh_int⟩ := exists_common_interlacer_of_pairwise_convex_splits
      (@Finset.univ (κ 0) (hκ 0)) hκ0_ne g (fun a _ ↦ (hg_ih a).1) (fun a _ ↦ (hg_ih a).2.1)
      (fun a₁ _ a₂ _ ↦ hif.2 a₁ a₂)
    rw [expectedPoly_succ]
    change (∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) * g a).IsPosLeadRealRooted ∧
      (∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) * g a).natDegree = n ∧
      ∃ x : ∀ i : Fin (m + 1), κ i,
        (∀ i, 0 < p i (x i)) ∧
          (f x).maxRoot ≤ (∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) * g a).maxRoot
    have hsum_pos :
        (∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) * g a).IsPosLeadRealRooted :=
      isPosLeadRealRooted_sum_of_brandenInterlaces (@Finset.univ (κ 0) (hκ 0)) hh_pos g
        (fun a _ ↦ (hg_ih a).1) (fun a _ ↦ hh_int a (Finset.mem_univ a))
        (p 0) (fun a _ ↦ hp_nn 0 a) (hp_pos 0)
    have hsum_deg : (∑ a ∈ @Finset.univ (κ 0) (hκ 0), C (p 0 a) * g a).natDegree = n :=
      (natDegree_sum_eq_of_pos_leadingCoeff (@Finset.univ (κ 0) (hκ 0)) g (p 0)
        (fun a _ ↦ (hg_ih a).2.1) (fun a _ ↦ (hg_ih a).1.leadingCoeff_pos)
        (fun a _ ↦ hp_nn 0 a) (hp_pos 0)).1
    obtain ⟨a₀, _, ha₀_pos, ha₀_le⟩ := exists_maxRoot_le_sum_of_brandenInterlaces
      (@Finset.univ (κ 0) (hκ 0)) hh_pos g hn (fun a _ ↦ (hg_ih a).1)
      (fun a _ ↦ (hg_ih a).2.1) (fun a _ ↦ hh_int a (Finset.mem_univ a))
      (p 0) (fun a _ ↦ hp_nn 0 a) (hp_pos 0)
    obtain ⟨y₀, hy₀_pos, hy₀_le⟩ := (hg_ih a₀).2.2
    refine ⟨hsum_pos, hsum_deg, Fin.cases a₀ y₀, Fin.cases ha₀_pos hy₀_pos, hy₀_le.trans ha₀_le⟩

private lemma isInterlacingFamily_of_weighted_splits :
    ∀ {m : ℕ} (κ : Fin m → Type u) (hκ : ∀ i, Fintype (κ i))
      (f : (∀ i : Fin m, κ i) → ℝ[X]) (p : ∀ i : Fin m, κ i → ℝ),
      (∀ x, (f x).IsPosLeadRealRooted) →
      (∀ i a, 0 ≤ p i a) →
      (∀ w : (∀ i : Fin m, κ i → ℝ), (∀ i a, 0 ≤ w i a) → (expectedPoly κ hκ f w).Splits) →
      IsInterlacingFamily κ hκ f p
  | 0, κ, hκ, f, _, hf, _, _ => hf finZeroElim
  | m + 1, κ, hκ, f, p, hf, hp_nn, hsplits => by
    classical
    refine ⟨fun a ↦ isInterlacingFamily_of_weighted_splits (fun j ↦ κ j.succ)
      (fun j ↦ hκ j.succ) (fun y ↦ f (Fin.cases a y)) (fun j ↦ p j.succ)
      (fun y ↦ hf (Fin.cases a y)) (fun j b ↦ hp_nn j.succ b) fun w' hw' ↦ ?_,
      fun a₁ a₂ t ht ↦ ?_⟩
    · let w₀ : κ 0 → ℝ := fun b ↦ if b = a then 1 else 0
      let w : ∀ i : Fin (m + 1), κ i → ℝ := Fin.cases w₀ w'
      have hw_nn : ∀ i b, 0 ≤ w i b :=
        Fin.cases (fun b ↦ by simp only [w, Fin.cases_zero, w₀]; split_ifs <;> norm_num) hw'
      have heq : expectedPoly κ hκ f w =
          expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
            (fun y ↦ f (Fin.cases a y)) w' := by
        rw [expectedPoly_succ]
        change ∑ b ∈ @Finset.univ (κ 0) (hκ 0),
            C (w 0 b) * expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
              (fun y ↦ f (Fin.cases b y)) (fun j ↦ w j.succ) =
          expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
            (fun y ↦ f (Fin.cases a y)) w'
        rw [Finset.sum_eq_single a]
        · simp [w, w₀]
        · intro b _ hba
          simp [w, w₀, hba]
        · intro ha
          exact False.elim (ha (@Finset.mem_univ (κ 0) (hκ 0) a))
      rw [← heq]
      exact hsplits w hw_nn
    · let w₀ : κ 0 → ℝ := fun b ↦ (if b = a₁ then 1 - t else 0) + (if b = a₂ then t else 0)
      let w : ∀ i : Fin (m + 1), κ i → ℝ := Fin.cases w₀ (fun j ↦ p j.succ)
      have hw_nn : ∀ i b, 0 ≤ w i b := Fin.cases
        (fun b ↦ add_nonneg (by split_ifs <;> linarith [ht.1, ht.2])
          (by split_ifs <;> linarith [ht.1, ht.2]))
        (fun j b ↦ hp_nn j.succ b)
      have heq : expectedPoly κ hκ f w =
          C (1 - t) *
              expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
                (fun y ↦ f (Fin.cases a₁ y)) (fun j ↦ p j.succ) +
            C t *
              expectedPoly (fun j ↦ κ j.succ) (fun j ↦ hκ j.succ)
                (fun y ↦ f (Fin.cases a₂ y)) (fun j ↦ p j.succ) := by
        rw [expectedPoly_succ]
        simp only [w, Fin.cases_zero, Fin.cases_succ, w₀, C_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single a₁]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hmem
            exact False.elim (hmem (@Finset.mem_univ (κ 0) (hκ 0) a₁))
        · rw [Finset.sum_eq_single a₂]
          · simp
          · intro b _ hb
            simp [hb]
          · intro hmem
            exact False.elim (hmem (@Finset.mem_univ (κ 0) (hκ 0) a₂))
      rw [← heq]
      exact hsplits w hw_nn

/-- Product-splitting specialization of `Polynomial.exists_choice_maxRoot_le_expectation`: if
every nonnegative product weight `w` yields a real-splitting expected polynomial
`expectedPoly κ hκ f w`, then `(f, p)` forms an interlacing family and admits a positive-weight
realization with `(f x).maxRoot ≤ (expectedPoly κ hκ f p).maxRoot`. -/
theorem exists_choice_maxRoot_le_expectedPoly_of_weighted_splits {m : ℕ}
    (κ : Fin m → Type u) (hκ : ∀ i, Fintype (κ i))
    (f : (∀ i : Fin m, κ i) → ℝ[X]) (p : ∀ i : Fin m, κ i → ℝ) {n : ℕ}
    (hn : 1 ≤ n)
    (hf : ∀ x, (f x).IsPosLeadRealRooted)
    (hdeg : ∀ x, (f x).natDegree = n)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_pos : ∀ i, 0 < ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a)
    (hsplits : ∀ w : (∀ i : Fin m, κ i → ℝ), (∀ i a, 0 ≤ w i a) →
      (expectedPoly κ hκ f w).Splits) :
    (expectedPoly κ hκ f p).IsPosLeadRealRooted ∧
      (expectedPoly κ hκ f p).natDegree = n ∧
      ∃ x : ∀ i : Fin m, κ i,
        (∀ i, 0 < p i (x i)) ∧ (f x).maxRoot ≤ (expectedPoly κ hκ f p).maxRoot :=
  exists_choice_maxRoot_le_expectation κ hκ f p hn hf hdeg hp_nn hp_pos
    (isInterlacingFamily_of_weighted_splits κ hκ f p hf hp_nn hsplits)

end InterlacingFamilyTree

/-! ### 4. Base-Case and Non-Interlacing Sharpness Witnesses -/

section Witnesses

/-- Concrete quadratic interlacing witness illustrating
`exists_maxRoot_le_sum_of_brandenInterlaces`: `f₀ = X ^ 2 - 1` and `f₁ = X ^ 2 - 16` share the
common left interlacer `X`, and their weighted combination `(4 / 5) f₀ + (1 / 5) f₁ = X ^ 2 - 4`
satisfies `f₀.maxRoot = 1 ≤ 2 = avg.maxRoot`. -/
theorem maxRoot_quad_interlacing_witness :
    let f₀ : ℝ[X] := (X - C 1) * (X + C 1)
    let f₁ : ℝ[X] := (X - C 4) * (X + C 4)
    let avg : ℝ[X] := C (4 / 5 : ℝ) * f₀ + C (1 / 5 : ℝ) * f₁
    (X : ℝ[X]).BrandenInterlaces f₀ ∧ (X : ℝ[X]).BrandenInterlaces f₁ ∧
      avg = (X - C 2) * (X + C 2) ∧ f₀.maxRoot ≤ avg.maxRoot ∧ avg.maxRoot ≤ f₁.maxRoot := by
  dsimp only
  set f₀ : ℝ[X] := (X - C 1) * (X + C 1)
  set f₁ : ℝ[X] := (X - C 4) * (X + C 4)
  set avg : ℝ[X] := C (4 / 5 : ℝ) * f₀ + C (1 / 5 : ℝ) * f₁
  have havg_eq : avg = (X - C 2) * (X + C 2) := by
    have hc45 : C (4 / 5 : ℝ) + C (1 / 5 : ℝ) = 1 := by
      rw [← C_add]; norm_num
    have hc_const : C (4 / 5 : ℝ) * 1 + C (1 / 5 : ℝ) * C (16 : ℝ) = C (4 : ℝ) := by
      rw [← C_1, ← C_mul, ← C_mul, ← C_add]; norm_num
    have hc4 : (X - C (2 : ℝ)) * (X + C (2 : ℝ)) = X ^ 2 - C (4 : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, C_mul]
      ring
    calc C (4 / 5 : ℝ) * ((X - C 1) * (X + C 1)) + C (1 / 5 : ℝ) * ((X - C 4) * (X + C 4))
        = (C (4 / 5 : ℝ) + C (1 / 5 : ℝ)) * X ^ 2 -
            (C (4 / 5 : ℝ) * 1 + C (1 / 5 : ℝ) * C (16 : ℝ)) := by
          rw [show (16 : ℝ) = 4 * 4 by norm_num, C_mul, C_1]; ring
      _ = X ^ 2 - C 4 := by rw [hc45, one_mul, hc_const]
      _ = (X - C 2) * (X + C 2) := hc4.symm
  have hpair_int (a : ℝ) (_ha : 0 ≤ a) :
      (X : ℝ[X]).BrandenInterlaces ((X - C a) * (X + C a)) := by
    have hX := isPosLeadRealRooted_X
    have hP := isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C a)
      (isPosLeadRealRooted_X_add_C a)
    refine brandenInterlaces_of_hasInterlacingRoots hX hP ?_
    rw [hasInterlacingRoots_iff_count_ge, roots_X, roots_mul
      (mul_ne_zero (X_sub_C_ne_zero a) (X_add_C_ne_zero a)),
      roots_X_sub_C, show X + C a = X - C (-a) by simp [sub_eq_add_neg], roots_X_sub_C]
    refine ⟨by simp, fun t ↦ ?_⟩
    simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
    split_ifs <;> simp <;> linarith
  have hmax (a : ℝ) (ha : 0 ≤ a) :
      ((X - C a) * (X + C a)).maxRoot = a := by
    have hP := isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C a)
      (isPosLeadRealRooted_X_add_C a)
    have hdeg : ((X - C a) * (X + C a)).natDegree = 2 := by
      rw [natDegree_mul (X_sub_C_ne_zero a) (by
        rw [show X + C a = X - C (-a) by simp [sub_eq_add_neg]]; exact X_sub_C_ne_zero (-a)),
        natDegree_X_sub_C, show X + C a = X - C (-a) by simp [sub_eq_add_neg], natDegree_X_sub_C]
    refine le_antisymm ?_ ?_
    · rw [maxRoot_le_iff_forall_mem_roots hP (by omega)]
      intro r hr
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (by
        rw [show X + C a = X - C (-a) by simp [sub_eq_add_neg]]; exact X_sub_C_ne_zero (-a))),
        roots_X_sub_C, show X + C a = X - C (-a) by simp [sub_eq_add_neg], roots_X_sub_C,
        Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> linarith
    · refine le_maxRoot_of_mem_roots hP (by omega) ?_
      rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (by
        rw [show X + C a = X - C (-a) by simp [sub_eq_add_neg]]; exact X_sub_C_ne_zero (-a))),
        roots_X_sub_C]
      simp
  refine ⟨hpair_int 1 zero_le_one, hpair_int 4 (by norm_num), havg_eq, ?_, ?_⟩
  · rw [havg_eq, hmax 1 zero_le_one, hmax 2 (by norm_num)]
    norm_num
  · rw [havg_eq, hmax 2 (by norm_num), hmax 4 (by norm_num)]
    norm_num

/-- Sharpness obstruction showing that equal-degree positive-leading real-rootedness alone does
not make convex combinations split over `ℝ`: for `f₀ = X ^ 2` and `f₁ = (X - C 2) ^ 2`, their
midpoint `(1 / 2) f₀ + (1 / 2) f₁ = (X - 1) ^ 2 + 1` has no real roots and fails to split. -/
theorem not_splits_convex_comb_noninterlacing_witness :
    let f₀ : ℝ[X] := X ^ 2
    let f₁ : ℝ[X] := (X - C 2) ^ 2
    f₀.IsPosLeadRealRooted ∧ f₁.IsPosLeadRealRooted ∧ f₀.natDegree = 2 ∧ f₁.natDegree = 2 ∧
      ¬ (C (1 / 2 : ℝ) * f₀ + C (1 / 2 : ℝ) * f₁).Splits := by
  dsimp only
  have hf₀ : (X ^ 2 : ℝ[X]).IsPosLeadRealRooted :=
    ⟨Splits.pow Splits.X 2, by simp⟩
  have hf₁ : ((X - C 2) ^ 2 : ℝ[X]).IsPosLeadRealRooted := by
    refine ⟨(Splits.X_sub_C 2).pow 2, ?_⟩
    rw [leadingCoeff_pow, (monic_X_sub_C (2 : ℝ)).leadingCoeff, one_pow]
    exact zero_lt_one
  have hd₀ : (X ^ 2 : ℝ[X]).natDegree = 2 := natDegree_X_pow 2
  have hd₁ : ((X - C 2) ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  refine ⟨hf₀, hf₁, hd₀, hd₁, fun hsp ↦ ?_⟩
  set avg : ℝ[X] := C (1 / 2 : ℝ) * X ^ 2 + C (1 / 2 : ℝ) * (X - C 2) ^ 2
  have hdeg : avg.natDegree = 2 := by
    have hle : avg.natDegree ≤ 2 :=
      (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans hd₀.le) ((natDegree_C_mul_le _ _).trans hd₁.le))
    have hc2_0 : (X ^ 2 : ℝ[X]).coeff 2 = 1 := by simp [coeff_X_pow]
    have hc2_1 : ((X - C (2 : ℝ)) ^ 2).coeff 2 = 1 := by
      have hmon : ((X - C (2 : ℝ)) ^ 2).Monic := (monic_X_sub_C 2).pow 2
      exact (congrArg (((X - C (2 : ℝ)) ^ 2).coeff) hd₁.symm).trans
        (by rw [coeff_natDegree, hmon.leadingCoeff])
    have hc2 : avg.coeff 2 = 1 := by
      simp only [avg, coeff_add, coeff_C_mul, hc2_0, hc2_1]
      norm_num
    exact le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc2]; norm_num))
  have hdeg_ne : avg.degree ≠ 0 := degree_ne_of_natDegree_ne (by rw [hdeg]; decide)
  obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero hdeg_ne
  have hev : avg.eval r = (r - 1) ^ 2 + 1 := by
    dsimp [avg]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  rw [hev] at hr
  nlinarith [sq_nonneg (r - 1)]

end Witnesses

end Polynomial
