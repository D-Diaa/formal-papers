module

public import PaperLib.Analysis.Calculus.MultiIndexDeriv
public import PaperLib.Data.Finset.MultiIndexOrder
public import Mathlib.Analysis.Calculus.TaylorIntegral

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Multivariate Taylor Theorem with Integral Remainder in Multi-Index Form

This module connects `iteratedFDeriv` on `EuclideanSpace ℝ (Fin d)` to
`MultiIndex.partialDerivAlpha` and proves the multivariate Taylor theorem with integral remainder
in multi-index form:

- `MultiIndex.iteratedFDeriv_apply_basisFun`, `MultiIndex.iteratedFDeriv_apply_self`: coordinate
  evaluation of `iteratedFDeriv ℝ k f x` on orthonormal basis vectors and on diagonal tuples
  `fun _ ↦ v`.
- `MultiIndex.taylor_integral_multiIndex`, `MultiIndex.taylor_integral_multiIndex_real`:
  vector-valued and real-valued multivariate Taylor formulas with degree-$k$ integral remainder in
  terms of `MultiIndex.partialDerivAlpha`.
- `MultiIndex.partialDerivAlpha_quadratic_two_witness`: concrete mixed and pure partial derivative
  witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Finset
open scoped BigOperators ContDiff

namespace MultiIndex

section TaylorIntegralMultiIndex

private def coordCount {d k : ℕ} (ι : Fin k → Fin d) : MultiIndex d :=
  fun r ↦ (univ.filter fun j : Fin k ↦ ι j = r).card

private lemma coordCount_degree {d k : ℕ} (ι : Fin k → Fin d) :
    (coordCount ι).degree = k := by
  rw [degree_def]
  have hsum : ∑ r : Fin d, (univ.filter fun j : Fin k ↦ ι j = r).card =
      (univ : Finset (Fin k)).card := by
    symm
    exact card_eq_sum_card_fiberwise fun j _ ↦ mem_univ (ι j)
  simpa [coordCount] using hsum

private lemma coordCount_succ {d k : ℕ} (ι : Fin (k + 1) → Fin d) :
    coordCount (Fin.tail ι) + Pi.single (ι 0) 1 = coordCount ι := by
  ext r
  simp only [Pi.add_apply, coordCount, Pi.single_apply, Finset.card_filter]
  rw [Fin.sum_univ_succ (f := fun j : Fin (k + 1) ↦ if ι j = r then 1 else 0)]
  have htail : (∑ j : Fin k, if ι j.succ = r then 1 else 0) =
      ∑ j : Fin k, if Fin.tail ι j = r then 1 else 0 := rfl
  have h0 : (if ι 0 = r then (1 : ℕ) else 0) = if r = ι 0 then 1 else 0 := by
    simp only [eq_comm]
  rw [htail, h0, add_comm]

/-- Evaluating the $k$-th Fr\'echet derivative `iteratedFDeriv ℝ k f x` on standard orthonormal
basis vectors yields the multi-index partial derivative `MultiIndex.partialDerivAlpha`. -/
theorem iteratedFDeriv_apply_basisFun {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (k : ℕ) f x) (ι : Fin k → Fin d) :
    iteratedFDeriv ℝ k f x (fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j)) =
      partialDerivAlpha (fun r ↦ (univ.filter fun j : Fin k ↦ ι j = r).card) f x := by
  induction k generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply]
    have h0 : (fun r : Fin d ↦ (univ.filter fun j : Fin 0 ↦ ι j = r).card) = 0 := by
      ext r; simp
    rw [h0, partialDerivAlpha_zero]
  | succ k ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      hf.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    have hev : ∀ᶠ y in nhds x, ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f y :=
      hf.eventually (by simp)
    have hcongr : (fun y ↦ iteratedFDeriv ℝ k f y
        (Fin.tail fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j))) =ᶠ[nhds x]
        partialDerivAlpha (coordCount (Fin.tail ι)) f := by
      filter_upwards [hev] with y hy
      exact ih (hy.of_le (by exact_mod_cast Nat.le_succ k)) (Fin.tail ι)
    rw [EuclideanSpace.basisFun_apply]
    change PaperLib.Analysis.PDE.partialDeriv (ι 0) (fun y ↦ iteratedFDeriv ℝ k f y
      (Fin.tail fun j ↦ EuclideanSpace.basisFun (Fin d) ℝ (ι j))) x = _
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds (ι 0) hcongr]
    have hdeg : (coordCount (Fin.tail ι)).degree = k := coordCount_degree (Fin.tail ι)
    rw [← partialDerivAlpha_add_single (coordCount (Fin.tail ι)) (ι 0) (by rwa [hdeg]),
      coordCount_succ]
    rfl

private lemma card_fiber_coordCount_mul_factorial {d k : ℕ} (α : MultiIndex d)
    (hα : α.degree = k) :
    (univ.filter fun ι : Fin k → Fin d ↦ coordCount ι = α).card * α.factorial = k.factorial := by
  induction k generalizing α with
  | zero =>
    have hα0 : α = 0 := degree_eq_zero_iff.mp hα
    subst hα0
    have hsub : univ.filter (fun ι : Fin 0 → Fin d ↦ coordCount ι = 0) = univ := by
      ext ι
      simp only [mem_filter, mem_univ, true_and, iff_true]
      ext r
      simp [coordCount]
    rw [hsub, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      factorial_zero, Nat.factorial_zero, mul_one]
  | succ k ih =>
    have hpart : (univ.filter fun ι : Fin (k + 1) → Fin d ↦ coordCount ι = α).card =
        ∑ i : Fin d, (univ.filter fun ι : Fin (k + 1) → Fin d ↦
          ι 0 = i ∧ coordCount ι = α).card := by
      have hcard := card_eq_sum_card_fiberwise
        (s := univ.filter fun ι : Fin (k + 1) → Fin d ↦ coordCount ι = α)
        (t := (univ : Finset (Fin d))) (f := fun ι ↦ ι 0) (fun _ _ ↦ mem_univ _)
      rw [hcard]
      refine sum_congr rfl fun i _ ↦ ?_
      congr 1
      ext ι
      simp only [mem_filter, mem_univ, true_and, and_comm]
    rw [hpart, sum_mul]
    have hterm : ∀ i : Fin d,
        (univ.filter fun ι : Fin (k + 1) → Fin d ↦ ι 0 = i ∧ coordCount ι = α).card *
          α.factorial = k.factorial * α i := by
      intro i
      by_cases hi0 : α i = 0
      · have hempty : univ.filter (fun ι : Fin (k + 1) → Fin d ↦
            ι 0 = i ∧ coordCount ι = α) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro ι hι
          rw [mem_filter] at hι
          have h1 : 0 < coordCount ι i := by
            rw [coordCount, card_pos]
            exact ⟨0, mem_filter.mpr ⟨mem_univ _, hι.2.1⟩⟩
          rw [hι.2.2, hi0] at h1
          exact Nat.not_lt_zero 0 h1
        rw [hempty, card_empty, zero_mul, hi0, mul_zero]
      · have hi_pos : 0 < α i := Nat.pos_of_ne_zero hi0
        let β : MultiIndex d := α - Pi.single i 1
        have hle : Pi.single i 1 ≤ α := fun r ↦ by
          by_cases hr : r = i
          · subst hr; simpa [Pi.single_eq_same] using Nat.succ_le_of_lt hi_pos
          · simp [hr]
        have hαeq : Pi.single i 1 + β = α := by
          rw [add_comm]
          exact sub_add_cancel hle
        have hβdeg : β.degree = k := by
          have := congrArg degree hαeq
          rw [degree_add, degree_single, hα] at this
          omega
        have hαfac : α.factorial = α i * β.factorial := by
          have := congrArg factorial hαeq
          rw [factorial_single_one_add i β] at this
          have hbi : β i + 1 = α i := by
            have := congrFun hαeq i
            simp only [Pi.add_apply, Pi.single_eq_same] at this
            omega
          rw [hbi] at this
          exact this.symm
        have hcard_eq : (univ.filter fun ι : Fin (k + 1) → Fin d ↦
            ι 0 = i ∧ coordCount ι = α).card =
            (univ.filter fun ι' : Fin k → Fin d ↦ coordCount ι' = β).card := by
          refine card_bij (fun ι _ ↦ Fin.tail ι) ?_ ?_ ?_
          · intro ι hι
            rw [mem_filter] at hι ⊢
            refine ⟨mem_univ _, ?_⟩
            have hc := coordCount_succ ι
            rw [hι.2.1, hι.2.2, ← hαeq] at hc
            ext r
            have hcr := congrFun hc r
            simp only [Pi.add_apply] at hcr
            omega
          · intro ι₁ hι₁ ι₂ hι₂ htail
            rw [mem_filter] at hι₁ hι₂
            refine funext fun j ↦ ?_
            cases j using Fin.cases with
            | zero => exact hι₁.2.1.trans hι₂.2.1.symm
            | succ j => exact congrFun htail j
          · intro ι' hι'
            rw [mem_filter] at hι'
            refine ⟨Fin.cons i ι', ?_, by simp⟩
            rw [mem_filter]
            refine ⟨mem_univ _, by simp, ?_⟩
            have hc := coordCount_succ (Fin.cons (α := fun _ ↦ Fin d) i ι')
            have htail : Fin.tail (Fin.cons (α := fun _ ↦ Fin d) i ι') = ι' := by simp
            rw [Fin.cons_zero, htail, hι'.2, add_comm] at hc
            exact hc.symm.trans hαeq
        calc (univ.filter fun ι : Fin (k + 1) → Fin d ↦ ι 0 = i ∧ coordCount ι = α).card *
              α.factorial
            = ((univ.filter fun ι' : Fin k → Fin d ↦ coordCount ι' = β).card * β.factorial) *
                α i := by
              rw [hcard_eq, hαfac]; ring
          _ = k.factorial * α i := by rw [ih β hβdeg]
    simp_rw [hterm, ← mul_sum, ← degree_def, hα, Nat.factorial_succ, mul_comm (k + 1)]

private lemma card_fiber_coordCount {d k : ℕ} (α : MultiIndex d) (hα : α.degree = k) :
    (univ.filter fun ι : Fin k → Fin d ↦ coordCount ι = α).card = k.factorial / α.factorial := by
  exact Nat.eq_div_of_mul_eq_left (factorial_ne_zero α) (card_fiber_coordCount_mul_factorial α hα)

/-- **Multi-index expansion of the $k$-th directional derivative**: for a $C^k$ function $f$ at
$x$, `iteratedFDeriv ℝ k f x (fun _ ↦ v)` equals
$\sum_{|\alpha| = k} \frac{k!}{\alpha!} v^\alpha \partial^\alpha f(x)$. -/
theorem iteratedFDeriv_apply_self {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ (k : ℕ) f x) (v : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k f x (fun _ ↦ v) =
      ∑ α ∈ degreeEqFinset d k,
        ((k.factorial / α.factorial : ℕ) : ℝ) • monomial v.ofLp α • partialDerivAlpha α f x := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i := by
    have hrep := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v
    refine hrep.symm.trans (sum_congr rfl fun i _ ↦ ?_)
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  conv_lhs =>
    rw [show (fun _ : Fin k ↦ v) =
      fun _ : Fin k ↦ ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i from funext fun _ ↦ hv]
    rw [ContinuousMultilinearMap.map_sum_finset]
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ (univ : Finset (Fin d))) = univ := by
    ext ι; simp
  rw [hpi]
  have hterm : ∀ ι : Fin k → Fin d,
      (iteratedFDeriv ℝ k f x fun j ↦ v (ι j) • EuclideanSpace.basisFun (Fin d) ℝ (ι j)) =
        monomial v.ofLp (coordCount ι) • partialDerivAlpha (coordCount ι) f x := by
    intro ι
    rw [ContinuousMultilinearMap.map_smul_univ, iteratedFDeriv_apply_basisFun hf ι]
    congr 1
    rw [monomial_def]
    have hprod := prod_fiberwise_of_maps_to (s := (univ : Finset (Fin k)))
      (t := (univ : Finset (Fin d))) (g := ι) (fun _ _ ↦ mem_univ _) (fun j ↦ v (ι j))
    change (∏ j ∈ univ, v (ι j)) = ∏ r : Fin d, v r ^ coordCount ι r
    rw [← hprod]
    refine prod_congr rfl fun r _ ↦ ?_
    have hconst : ∏ _j ∈ univ.filter (fun j : Fin k ↦ ι j = r), v r = v r ^ coordCount ι r := by
      rw [prod_const, coordCount]
    refine (prod_congr rfl fun j hj ↦ ?_).trans hconst
    rw [(mem_filter.mp hj).2]
  simp_rw [hterm]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Fin k → Fin d)))
    (t := degreeEqFinset d k) (g := coordCount)
    (fun ι _ ↦ mem_degreeEqFinset_iff.mpr (coordCount_degree ι))]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree = k := mem_degreeEqFinset_iff.mp hα
  have hconst : ∑ _ι ∈ univ.filter (fun ι : Fin k → Fin d ↦ coordCount ι = α),
      monomial v.ofLp α • partialDerivAlpha α f x =
      ((univ.filter (fun ι : Fin k → Fin d ↦ coordCount ι = α)).card : ℝ) •
        (monomial v.ofLp α • partialDerivAlpha α f x) := by
    rw [sum_const, (Nat.cast_smul_eq_nsmul ℝ _ _).symm]
  refine (sum_congr rfl fun ι hι ↦ ?_).trans (hconst.trans ?_)
  · rw [(mem_filter.mp hι).2]
  · rw [card_fiber_coordCount α hdeg]

private lemma intervalIntegral_one_sub_pow (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub]
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (x ^ m) x := by
    intro x _
    have hpow := (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ)
    convert hpow using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow m).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegral_finset_sum {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    have hfi := hf i (mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      have hsum : (∑ j ∈ s, f j) = fun t ↦ ∑ j ∈ s, f j t := by
        ext t
        simp only [Finset.sum_apply]
      exact hsum ▸ IntervalIntegrable.sum s fun j hj ↦ hf j (mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (mem_insert_of_mem hj)]

/-- **Multivariate Taylor theorem with integral remainder in multi-index form**:
for any $k \ge 1$ and $f$ that is $C^k$ along the segment $\{x + t v \mid t \in [0, 1]\}$,
$f(x + v) - f(x)$ equals the degree-$[1, k]$ Taylor polynomial plus the $k$-th integral
remainder written in terms of `MultiIndex.partialDerivAlpha`. -/
theorem taylor_integral_multiIndex {d k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F} {x v : EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ k) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) f (x + t • v)) :
    f (x + v) - f x =
      (∑ α ∈ (degreeLeFinset d k).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x) +
      ∑ α ∈ degreeEqFinset d k,
        ((k : ℝ) * (α.factorial : ℝ)⁻¹ * monomial v.ofLp α) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) •
            (partialDerivAlpha α f (x + t • v) - partialDerivAlpha α f x) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ((n : ℕ) + 1) f (x + t • v) := by
    intro t ht
    simpa [Nat.cast_add, Nat.cast_one] using hf t ht
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hf'
  have hpoly : ∀ j : ℕ, j ≤ n + 1 →
      ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x fun _ ↦ v) =
        ∑ α ∈ degreeEqFinset d j,
          ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x := by
    intro j hj
    have hfx : ContDiffAt ℝ (j : ℕ) f x := by
      have h0 := hf 0 (Set.left_mem_Icc.mpr zero_le_one)
      rw [zero_smul, add_zero] at h0
      exact h0.of_le (by exact_mod_cast hj)
    rw [iteratedFDeriv_apply_self hfx v, smul_sum]
    refine sum_congr rfl fun α hα ↦ ?_
    have hdeg : α.degree = j := mem_degreeEqFinset_iff.mp hα
    have hdvd : α.factorial ∣ j.factorial := hdeg ▸ factorial_dvd_degree_factorial α
    have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hαf : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_pos α).ne'
    rw [smul_smul, smul_smul, Nat.cast_div hdvd hαf]
    congr 1
    field_simp
  have hsum_split : (∑ j ∈ range (n + 1),
      ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x fun _ ↦ v)) =
      f x + ∑ j ∈ Ico 1 (n + 1),
        ∑ α ∈ degreeEqFinset d j,
          ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x := by
    rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) (f := fun j ↦
      ((j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j f x fun _ ↦ v))]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]
    congr 1
    refine sum_congr rfl fun j hj ↦ hpoly j ((mem_Ico.mp hj).2.le.trans le_rfl)
  have hrem_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v) =
        ∑ α ∈ degreeEqFinset d (n + 1),
          ((1 - t) ^ n * (((n + 1).factorial / α.factorial : ℕ) : ℝ) * monomial v.ofLp α) •
            partialDerivAlpha α f (x + t • v) := by
    intro t ht
    rw [iteratedFDeriv_apply_self (hf t ht) v, smul_sum]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have hint_t : ∀ α ∈ degreeEqFinset d (n + 1),
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n • partialDerivAlpha α f (x + t • v))
        MeasureTheory.volume 0 1 := by
    intro α hα
    have hdeg : α.degree = n + 1 := mem_degreeEqFinset_iff.mp hα
    have hcont : ContinuousOn
        (fun t : ℝ ↦ (1 - t) ^ n • partialDerivAlpha α f (x + t • v)) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hct := ContDiffAt.partialDerivAlpha (hf t ht) α (by rw [hdeg, zero_add])
      have hcomp : ContinuousAt (fun u : ℝ ↦ partialDerivAlpha α f (x + u • v)) t := by
        have hline : ContinuousAt (fun u : ℝ ↦ x + u • v) t :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        exact ContinuousAt.comp (g := partialDerivAlpha α f) hct.continuousAt hline
      have hpow : ContinuousAt (fun u : ℝ ↦ (1 - u) ^ n) t :=
        ((continuousAt_const.sub continuousAt_id).pow n)
      exact (hpow.smul hcomp).continuousWithinAt
    exact hcont.intervalIntegrable
  have hint_c : ∀ α : MultiIndex d,
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n • partialDerivAlpha α f x)
        MeasureTheory.volume 0 1 := fun α ↦
    (((continuous_const.sub continuous_id).pow n).smul continuous_const).intervalIntegrable 0 1
  have hint_full : (n.factorial : ℝ)⁻¹ •
      (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)) =
      (∑ α ∈ degreeEqFinset d (n + 1),
        ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x) +
      ∑ α ∈ degreeEqFinset d (n + 1),
        (((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial v.ofLp α) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
            (partialDerivAlpha α f (x + t • v) - partialDerivAlpha α f x) := by
    have hcongr : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • v) (fun _ ↦ v)) =
        ∫ t in (0 : ℝ)..1, ∑ α ∈ degreeEqFinset d (n + 1),
          ((((n + 1).factorial / α.factorial : ℕ) : ℝ) * monomial v.ofLp α) •
            ((1 - t) ^ n • partialDerivAlpha α f (x + t • v)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hrem_pt t ht]
      refine sum_congr rfl fun α _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    have hswap := intervalIntegral_finset_sum (degreeEqFinset d (n + 1))
      (f := fun α t ↦ ((((n + 1).factorial / α.factorial : ℕ) : ℝ) * monomial v.ofLp α) •
        ((1 - t) ^ n • partialDerivAlpha α f (x + t • v)))
      fun α hα ↦ (hint_t α hα).smul _
    rw [hcongr, hswap, smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun α hα ↦ ?_
    have hdeg : α.degree = n + 1 := mem_degreeEqFinset_iff.mp hα
    have hdvd : α.factorial ∣ (n + 1).factorial := hdeg ▸ factorial_dvd_degree_factorial α
    have hαf : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (factorial_pos α).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcoeff : (n.factorial : ℝ)⁻¹ *
        (((n + 1).factorial / α.factorial : ℕ) : ℝ) * monomial v.ofLp α =
        ((n + 1 : ℕ) : ℝ) * (α.factorial : ℝ)⁻¹ * monomial v.ofLp α := by
      rw [Nat.cast_div hdvd hαf, Nat.factorial_succ, Nat.cast_mul]
      field_simp
    have hint_diff : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ n •
          (partialDerivAlpha α f (x + t • v) - partialDerivAlpha α f x))
        MeasureTheory.volume 0 1 := by
      simp_rw [smul_sub]
      exact (hint_t α hα).sub (hint_c α)
    have hsplit_int :
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n • partialDerivAlpha α f (x + t • v)) =
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n •
          (partialDerivAlpha α f (x + t • v) - partialDerivAlpha α f x)) +
        (∫ t in (0 : ℝ)..1, (1 - t) ^ n • partialDerivAlpha α f x) := by
      conv_rhs =>
        rw [← intervalIntegral.integral_add hint_diff (hint_c α)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [smul_sub]
      abel
    have hconst_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ n • partialDerivAlpha α f x) =
        (((n + 1 : ℕ) : ℝ)⁻¹) • partialDerivAlpha α f x := by
      rw [intervalIntegral.integral_smul_const, intervalIntegral_one_sub_pow n]
    rw [intervalIntegral.integral_smul, smul_smul, ← mul_assoc, hcoeff, hsplit_int,
      smul_add, hconst_int, smul_smul, add_comm]
    congr 1
    congr 1
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp
  have hfilter : ((degreeLeFinset d (n + 1)).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree)) =
      (Ico 1 (n + 1 + 1)).biUnion (degreeEqFinset d) := by
    ext α
    simp only [mem_filter, mem_degreeLeFinset_iff, mem_biUnion, mem_Ico, mem_degreeEqFinset_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨α.degree, ⟨h2, Nat.lt_succ_of_le h1⟩, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, hdeg⟩ ↦ ⟨hdeg ▸ Nat.lt_succ_iff.mp h2, hdeg ▸ h1⟩⟩
  have hpoly_sum : ∑ α ∈ (degreeLeFinset d (n + 1)).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x =
      (∑ j ∈ Ico 1 (n + 1), ∑ α ∈ degreeEqFinset d j,
        ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x) +
      ∑ α ∈ degreeEqFinset d (n + 1),
        ((α.factorial : ℝ)⁻¹ * monomial v.ofLp α) • partialDerivAlpha α f x := by
    rw [hfilter, sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦
      pairwiseDisjoint_degreeEqFinset d trivial trivial hne), sum_Ico_succ_top (by omega)]
  rw [htay, hsum_split, hint_full, Nat.succ_sub_one, add_assoc (f x), add_sub_cancel_left,
    hpoly_sum, add_assoc]

/-- Scalar specialization of `MultiIndex.taylor_integral_multiIndex` for real-valued functions. -/
theorem taylor_integral_multiIndex_real {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ k) (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (k : ℕ) f (x + t • v)) :
    f (x + v) - f x =
      (∑ α ∈ (degreeLeFinset d k).filter (fun α : MultiIndex d ↦ 1 ≤ α.degree),
        (α.factorial : ℝ)⁻¹ * monomial v.ofLp α * partialDerivAlpha α f x) +
      ∑ α ∈ degreeEqFinset d k,
        (k : ℝ) * (α.factorial : ℝ)⁻¹ * monomial v.ofLp α *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (k - 1) *
            (partialDerivAlpha α f (x + t • v) - partialDerivAlpha α f x) := by
  simpa only [smul_eq_mul] using taylor_integral_multiIndex hk hf

private lemma hasFDerivAt_quadWitness (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + y 0 * y 1)
      ((2 * x 0 + x 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        (x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x := by
    simpa [Nat.cast_ofNat, pow_one, mul_comm] using h0.pow 2
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
      (x 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 +
        x 1 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
    h0.mul h1
  convert hsq.add hmul using 1
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` for $f(x_0, x_1) = x_0^2 + x_0 x_1$:
`partialDerivAlpha ![1, 1] f x = 1` and `partialDerivAlpha ![2, 0] f x = 2` for every $x$. -/
theorem partialDerivAlpha_quadratic_two_witness (x : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + y 0 * y 1
    partialDerivAlpha ![1, 1] f x = 1 ∧ partialDerivAlpha ![2, 0] f x = 2 := by
  intro f
  have hpd0 : PaperLib.Analysis.PDE.partialDeriv 0 f = fun y ↦ 2 * y 0 + y 1 := by
    ext y
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_quadWitness y).fderiv]
    simp [EuclideanSpace.single]
  have hpd1 : PaperLib.Analysis.PDE.partialDeriv 1 f = fun y ↦ y 0 := by
    ext y
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hasFDerivAt_quadWitness y).fderiv]
    simp [EuclideanSpace.single]
  have hpd00 :
      PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 0 f) x = 2 := by
    rw [hpd0, PaperLib.Analysis.PDE.partialDeriv_apply]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * y 0 + y 1)
        ((2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_mul 2).add
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    rw [hd.fderiv]
    simp [EuclideanSpace.single]
  have hpd01 :
      PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1 f) x = 1 := by
    rw [hpd1, PaperLib.Analysis.PDE.partialDeriv_apply]
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    rw [h0.fderiv]
    simp [EuclideanSpace.single]
  have h11 : partialDerivAlpha ![1, 1] f x =
      PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 1 f) x := by
    rw [partialDerivAlpha_def, List.finRange_succ, List.foldr_cons]
    simp [List.finRange_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h20 : partialDerivAlpha ![2, 0] f x =
      PaperLib.Analysis.PDE.partialDeriv 0 (PaperLib.Analysis.PDE.partialDeriv 0 f) x := by
    rw [partialDerivAlpha_def, List.finRange_succ, List.foldr_cons]
    simp [List.finRange_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨h11.trans hpd01, h20.trans hpd00⟩

end TaylorIntegralMultiIndex

end MultiIndex
