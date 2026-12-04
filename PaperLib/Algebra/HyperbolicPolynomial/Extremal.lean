module

public import PaperLib.Algebra.HyperbolicPolynomial.LinearFormPow

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Gurvits's Extremal Uniqueness Theorem and Null-Space Characterization

This module proves **Gurvits's Extremal Uniqueness Theorem**: an H-stable homogeneous polynomial
$p \in \mathrm{Hom}_+(\iota, |\iota|)$ on a nonempty finite set $\iota$ with $\mathrm{Cap}(p) > 0$
achieves equality $[\prod_i x_i] p = \mathrm{vdw}(|\iota|)\,\mathrm{Cap}(p)$ if and only if
$p(x) = (\sum_{i \in \iota} a_i x_i)^{|\iota|}$ for strictly positive reals $a_i > 0$, and
characterizes extremality by the lineality dimension
$\dim_{\mathbb{R}} \mathrm{Null}_p = |\iota| - 1$.

## Main declarations

- `MvPolynomial.isGurvitsExtremal_iff_eq_linearFormPow`: Gurvits's extremal uniqueness theorem
  characterizing `IsGurvitsExtremal` as positive linear-form powers.
- `MvPolynomial.isGurvitsExtremal_iff_finrank_hyperbolicNullSubspace`: equivalence between
  `IsGurvitsExtremal` and `Module.finrank ℝ Null_p = Fintype.card ι - 1` on `Hom_{+}(ι, |ι|)` with
  positive capacity.
-/

public section

noncomputable section

open Finset
open scoped Matrix

namespace MvPolynomial

/-! ### 4. Gurvits's Extremal Uniqueness Theorem -/

private lemma eval_zero_derivative_aeval_linear {ι : Type*} [Fintype ι]
    (q : MvPolynomial ι ℝ) (x w : ι → ℝ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (w i) * Polynomial.X)
      q).derivative.eval 0 = ∑ i : ι, w i * eval x (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg =>
    rw [map_add, Polynomial.derivative_add, Polynomial.eval_add, ihf, ihg]
    simp [mul_add, sum_add_distrib]
  | mul_X f j ihf =>
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, ihf]
    have hev0 : ∀ h : MvPolynomial ι ℝ,
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (w i) * Polynomial.X)
          h).eval 0 = eval x h := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C a => simp
      | add h₁ h₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ih₁, ih₂, map_add]
      | mul_X h₁ k ih₁ =>
        rw [map_mul, aeval_X, Polynomial.eval_mul, ih₁, map_mul, eval_X]; simp
    rw [hev0 f]
    have hlin_der : (Polynomial.C (x j) + Polynomial.C (w j) * Polynomial.X).derivative =
        Polynomial.C (w j) := by simp
    rw [hlin_der]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      mul_zero, add_zero, Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, mul_add,
      sum_add_distrib]
    have hxj : ∑ i : ι, w i * (eval x f * eval x (pderiv i (X j))) = w j * eval x f := by
      rw [sum_eq_single j]
      · simp
      · intro i _ hij; rw [pderiv_X_of_ne hij.symm]; simp
      · simp
    rw [hxj]
    have hsum_mul : (∑ i : ι, w i * eval x (pderiv i f)) * x j =
        ∑ i : ι, w i * (x j * eval x (pderiv i f)) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
    rw [hsum_mul]; ring

private lemma nullSubspace_sum_eq_zero_of_isDoublyStochasticHomog {ι : Type*} [Fintype ι]
    {q : MvPolynomial ι ℝ} (hq_ds : q.IsDoublyStochasticHomog) {w : ι → ℝ}
    (hw : w ∈ (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace) :
    ∑ i : ι, w i = 0 := by
  classical
  rw [isDoublyStochasticHomog_def] at hq_ds
  set R_poly : Polynomial ℝ :=
    MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) + Polynomial.C (w i) * Polynomial.X) q
  have hR_ev : ∀ t : ℝ, R_poly.eval t = eval (fun _ ↦ 1) q := fun t ↦ by
    have hev_lin_all : ∀ f : MvPolynomial ι ℝ,
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (1 : ℝ) + Polynomial.C (w i) * Polynomial.X)
          f).eval t = eval (fun i ↦ 1 + t * w i) f := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ ihf ihg => rw [map_add, Polynomial.eval_add, ihf, ihg, map_add]
      | mul_X f₁ j ihf =>
        rw [map_mul, aeval_X, Polynomial.eval_mul, ihf, map_mul, eval_X, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        ring
    rw [show R_poly.eval t = eval (fun i ↦ 1 + t * w i) q from hev_lin_all q]
    have htw : t • w ∈ (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace :=
      (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace.smul_mem t hw
    have hc := mem_hyperbolicNullSubspace_iff_eval_real_add.mp htw (fun _ ↦ 1)
    have hmap_ev : ∀ (u : ι → ℝ) (f : MvPolynomial ι ℝ),
        eval (fun i ↦ (u i : ℂ)) (f.map (algebraMap ℝ ℂ)) = (eval u f : ℂ) := fun u f ↦ by
      induction f using MvPolynomial.induction_on with
      | C a => simp
      | add f₁ f₂ ihf ihg => simp [ihf, ihg]
      | mul_X f₁ j ihf => simp [ihf]
    rw [hmap_ev, hmap_ev] at hc
    exact Complex.ofReal_injective hc
  have hR_const : R_poly = Polynomial.C (eval (fun _ ↦ 1) q) :=
    Polynomial.funext fun t ↦ by rw [hR_ev t, Polynomial.eval_C]
  have hd0 : R_poly.derivative.eval 0 = 0 := by rw [hR_const]; simp
  dsimp [R_poly] at hd0
  rw [eval_zero_derivative_aeval_linear] at hd0
  simpa [hq_ds.2] using hd0

private lemma basis_mem_hyperbolicPosCone_of_isStronglyHStable {ι : Type*} [Finite ι]
    [DecidableEq ι] {q : MvPolynomial ι ℝ} {n : ℕ} (hq_hom : q.IsHomogeneous n)
    (hq_ss : (q.map (algebraMap ℝ ℂ)).IsStronglyHStable) [Nonempty ι] (k : ι) :
    (q.map (algebraMap ℝ ℂ)).IsHyperbolicIn n (fun _ ↦ 1) ∧
      (fun i : ι ↦ if i = k then (1 : ℝ) else 0) ∈
        hyperbolicPosCone (q.map (algebraMap ℝ ℂ)) (fun _ ↦ 1) := by
  obtain ⟨hhyp, _⟩ := (hq_hom.map (algebraMap ℝ ℂ)).isHStable_iff_isHyperbolicIn_one.mp
    hq_ss.isHStable
  refine ⟨hhyp, mem_hyperbolicPosCone_iff.mpr fun r hr ↦ ?_⟩
  have hev0 : (hyperbolicLinePoly (q.map (algebraMap ℝ ℂ)) (fun _ ↦ 1)
      (fun i ↦ if i = k then (1 : ℝ) else 0)).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  have him0 : r.im = 0 := hhyp.im_eq_zero_of_eval_eq_zero _ hev0
  by_contra hle
  have hr_le : r.re ≤ 0 := not_lt.mp hle
  rw [eval_hyperbolicLinePoly] at hev0
  refine (isStronglyHStable_iff.mp hq_ss).2
    (fun i ↦ (((if i = k then (1 : ℝ) else 0 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * r))
    (fun i ↦ ?_) ⟨k, ?_⟩ hev0
  · by_cases hik : i = k
    · simp [hik]; linarith
    · simp [hik]; linarith
  · simp; linarith

private lemma slice_poly_extremal_props {ι : Type*} [DecidableEq ι]
    (q : MvPolynomial ι ℝ) (k : ι) (y : {i : ι // i ≠ k} → ℝ) :
    let Q : Polynomial ℝ := MvPolynomial.aeval
      (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) q
    (∀ t : ℝ, Q.eval t = eval (fun i ↦ if hi : i = k then t else y ⟨i, hi⟩) q) ∧
      Q.coeff 1 = eval y (pderivZeroAt k q) ∧
      ((∀ s, 0 ≤ q.coeff s) → (∀ j, 0 < y j) → ∀ m, 0 ≤ Q.coeff m) := by
  set Q : Polynomial ℝ := MvPolynomial.aeval
    (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) q
  have hQ_ev : ∀ t : ℝ, Q.eval t = eval (fun i ↦ if hi : i = k then t else y ⟨i, hi⟩) q :=
    fun t ↦ by
      dsimp [Q]
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add f g ihf ihg => rw [map_add, Polynomial.eval_add, ihf, ihg, map_add]
      | mul_X f i ihf =>
        rw [map_mul, aeval_X, Polynomial.eval_mul, ihf, map_mul, eval_X]
        congr 1; by_cases hi : i = k <;> simp [hi]
  have hQ_c1 : Q.coeff 1 = eval y (pderivZeroAt k q) := by
    have hc1_eq : Q.coeff 1 = Q.derivative.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero Q.derivative, Polynomial.coeff_derivative]
      simp
    rw [hc1_eq, pderivZeroAt_def, eval_specializeZeroAt]
    dsimp [Q]
    have hall : ∀ h : MvPolynomial ι ℝ,
        (MvPolynomial.aeval (fun i ↦ if hi : i = k then Polynomial.X
          else Polynomial.C (y ⟨i, hi⟩)) h).derivative.eval 0 =
          eval (fun i ↦ if hi : i = k then 0 else y ⟨i, hi⟩) (pderiv k h) := fun h ↦ by
      induction h using MvPolynomial.induction_on with
      | C a => simp
      | add f g ihf ihg =>
        rw [map_add, Polynomial.derivative_add, Polynomial.eval_add, ihf, ihg, map_add, map_add]
      | mul_X f i ihf =>
        rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_mul, ihf, Derivation.leibniz, smul_eq_mul,
          smul_eq_mul, map_add, map_mul, map_mul, eval_X]
        have hev0_all : ∀ g : MvPolynomial ι ℝ, (MvPolynomial.aeval
            (fun j ↦ if hj : j = k then Polynomial.X else Polynomial.C (y ⟨j, hj⟩)) g).eval 0 =
            eval (fun j ↦ if hj : j = k then 0 else y ⟨j, hj⟩) g := fun g ↦ by
          induction g using MvPolynomial.induction_on with
          | C a => simp
          | add f₁ f₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, ih₁, ih₂, map_add]
          | mul_X f₁ j ih₁ =>
            rw [map_mul, aeval_X, Polynomial.eval_mul, ih₁, map_mul, eval_X]
            congr 1; by_cases hj : j = k <;> simp [hj]
        rw [hev0_all f]
        by_cases hi : i = k
        · subst i
          simp only [↓reduceDIte, pderiv_X_self, Polynomial.derivative_X, Polynomial.eval_one,
            Polynomial.eval_X, map_one]
          ring
        · simp only [hi, ↓reduceDIte, pderiv_X_of_ne hi, Polynomial.derivative_C,
            Polynomial.eval_zero, Polynomial.eval_C, map_zero, mul_zero, add_zero]
          ring
    exact hall q
  refine ⟨hQ_ev, hQ_c1, fun hq_nn hy m ↦ ?_⟩
  dsimp [Q]; conv_rhs => rw [q.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine sum_nonneg fun s _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  refine mul_nonneg (hq_nn s) ?_
  rw [Finsupp.prod]
  by_cases hk_mem : k ∈ s.support
  · rw [← insert_erase hk_mem, prod_insert (notMem_erase _ _)]
    have hrest : ∏ i ∈ s.support.erase k,
        (if hi : i = k then (Polynomial.X : Polynomial ℝ) else Polynomial.C (y ⟨i, hi⟩)) ^ s i =
        Polynomial.C (∏ i ∈ s.support.erase k,
          (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
      rw [map_prod Polynomial.C]
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := (mem_erase.mp hi).1
      simp [hik]
    rw [hrest, mul_comm, Polynomial.coeff_C_mul]
    simp only [↓reduceDIte, Polynomial.coeff_X_pow]
    refine mul_nonneg (prod_nonneg fun i hi ↦ pow_nonneg ?_ _) (by split_ifs <;> norm_num)
    have hik : i ≠ k := (mem_erase.mp hi).1
    simp [hik, (hy _).le]
  · have hall : ∏ i ∈ s.support,
        (if hi : i = k then (Polynomial.X : Polynomial ℝ) else Polynomial.C (y ⟨i, hi⟩)) ^ s i =
        Polynomial.C (∏ i ∈ s.support,
          (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
      rw [map_prod Polynomial.C]
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hk_mem (h ▸ hi)
      simp [hik]
    rw [hall, Polynomial.coeff_C]
    split_ifs
    · exact prod_nonneg fun i hi ↦ pow_nonneg
        (by have hik : i ≠ k := fun h ↦ hk_mem (h ▸ hi); simp [hik, (hy _).le]) _
    · exact le_rfl

private lemma pderivZeroAt_isGurvitsExtremal_of_doublyStochastic {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) {q : MvPolynomial ι ℝ}
    (hq_ds : q.IsDoublyStochasticHomog) (hq_ext : q.IsGurvitsExtremal) (k : ι) :
    (pderivZeroAt k q).homogCapacity = Real.gurvitsFactor (Fintype.card ι) ∧
      (pderivZeroAt k q).IsGurvitsExtremal := by
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hq_ss := hq_ext.isStronglyHStable
  have hdeg_k : q.degreeOf k = Fintype.card ι := by
    obtain ⟨hq_hom_p, hq_pos_c⟩ := (hasPosHomogCoeffs_def _ q).mp hq_ext.hasPosHomogCoeffs
    apply le_antisymm (hq_hom_p.degreeOf_le k)
    have hkn_pos : 0 < q.coeff (Finsupp.single k (Fintype.card ι)) :=
      hq_pos_c (Finsupp.single k (Fintype.card ι)) (Finsupp.sum_single_index rfl)
    rw [degreeOf_eq_sup]
    simpa using Finset.le_sup (f := fun s : ι →₀ ℕ ↦ s k) (mem_support_iff.mpr hkn_pos.ne')
  have hq_cap1 : q.homogCapacity = 1 := hq_ds.homogCapacity_eq_one
  rw [isGurvitsExtremal_def] at hq_ext
  obtain ⟨hq_hnn, hq_stab, _, hq_eq⟩ := hq_ext
  rw [hasNonnegHomogCoeffs_def] at hq_hnn
  obtain ⟨hq_hom, hq_nn⟩ := hq_hnn
  set n : ℕ := Fintype.card ι
  set m : ℕ := n - 1
  have hmn : m + 1 = n := by omega
  have hcard_sub : Fintype.card {i : ι // i ≠ k} = m := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe k)
    rw [Fintype.card_option] at this; omega
  have hne_sub : Nonempty {i : ι // i ≠ k} := Fintype.card_pos_iff.mp (by omega)
  set qk := pderivZeroAt k q
  have hqk_hom : qk.IsHomogeneous m := (hmn ▸ hq_hom).pderivZeroAt k
  have hqk_nn : ∀ s', 0 ≤ qk.coeff s' := fun s' ↦ by rw [coeff_pderivZeroAt]; exact hq_nn _
  have hqk_hnn : qk.HasNonnegHomogCoeffs (Fintype.card {i : ι // i ≠ k}) := by
    rw [hasNonnegHomogCoeffs_def, hcard_sub]; exact ⟨hqk_hom, hqk_nn⟩
  have hqk_ss : (qk.map (algebraMap ℝ ℂ)).IsStronglyHStable :=
    (hmn ▸ hq_hom).pderivZeroAt_isStronglyHStable hcard hq_ss k
  have hqk_stab : (qk.map (algebraMap ℝ ℂ)).IsHStable := hqk_ss.isHStable
  -- Lower bound on qk.homogCapacity from one-step capacity inequality:
  have hcap_ge : Real.gurvitsFactor n ≤ qk.homogCapacity := by
    have hstep := homogCapacity_pderivZeroAt_ge_gurvitsFactor_mul
      (by rw [hasNonnegHomogCoeffs_def]; exact ⟨hq_hom, hq_nn⟩) hq_stab k
    rwa [hdeg_k, hq_cap1, mul_one] at hstep
  -- Upper bound on qk.homogCapacity via Van der Waerden bound on Fin m:
  have hqk_ones : qk.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) = Real.vdwConst n := by
    rw [coeff_pderivZeroAt]
    have hones_eq : ((Finsupp.equivFunOnFinite.symm fun _ : {i : ι // i ≠ k} ↦ 1).mapDomain
        Subtype.val + Finsupp.single k 1) = (Finsupp.equivFunOnFinite.symm fun _ : ι ↦ 1) := by
      apply Finsupp.ext; intro i
      by_cases hik : i = k
      · subst i
        have h0 : ((Finsupp.equivFunOnFinite.symm fun _ : {j : ι // j ≠ k} ↦ 1).mapDomain
            Subtype.val) k = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨u, hu⟩; exact u.2 hu
        rw [Finsupp.add_apply, h0]; simp
      · let u : {j : ι // j ≠ k} := ⟨i, hik⟩
        have hval := Finsupp.mapDomain_apply_of_injective Subtype.val_injective
          (Finsupp.equivFunOnFinite.symm fun _ : {j : ι // j ≠ k} ↦ 1) u
        change (Finsupp.mapDomain Subtype.val _) u.1 + _ = 1
        rw [hval]; simp [u, hik]
    rw [hones_eq, hq_eq, hq_cap1, mul_one]
  let eFin : {i : ι // i ≠ k} ≃ Fin m := (Fintype.equivFin _).trans (finCongr hcard_sub)
  set qkF : MvPolynomial (Fin m) ℝ := rename eFin qk
  have hqkF_coeff : ∀ s : Fin m →₀ ℕ, qkF.coeff s = qk.coeff (s.mapDomain eFin.symm) := fun s ↦ by
    have hs_eq : (s.mapDomain eFin.symm).mapDomain eFin = s := by
      rw [← Finsupp.mapDomain_comp, eFin.self_comp_symm, Finsupp.mapDomain_id]
    conv_lhs => dsimp [qkF]; rw [← hs_eq, coeff_rename_mapDomain eFin eFin.injective]
  have hqkF_hnn : qkF.HasNonnegHomogCoeffs m := by
    rw [hasNonnegHomogCoeffs_def]
    exact ⟨MvPolynomial.IsHomogeneous.rename_isHomogeneous (R := ℝ) (f := eFin) hqk_hom,
      fun s ↦ by rw [hqkF_coeff]; exact hqk_nn _⟩
  have hqkF_stab : (qkF.map (algebraMap ℝ ℂ)).IsHStable := by
    dsimp [qkF]; rw [map_rename, isHStable_rename_equiv_iff]; exact hqk_stab
  have hvdw_qk := coeff_ones_ge_vdwConst_mul_polyCapacity hqkF_hnn hqkF_stab
  have hqkF_cap : qkF.polyCapacity = qk.homogCapacity := by
    rw [← homogCapacity_fin_eq_polyCapacity]; exact homogCapacity_rename_equiv eFin qk
  have hqkF_ones : qkF.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) =
      qk.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ 1) := by
    rw [hqkF_coeff]; congr 1; apply Finsupp.ext; intro u
    rw [← eFin.symm_apply_apply u, Finsupp.mapDomain_apply_of_injective eFin.symm.injective]
    simp
  rw [hqkF_cap, hqkF_ones, hqk_ones] at hvdw_qk
  have hg_div := Real.gurvitsFactor_eq_vdwConst_div (k := n) (by omega)
  have hm_eq : n - 1 = m := rfl
  rw [hm_eq] at hg_div
  have hvdw_m_pos : 0 < Real.vdwConst m := Real.vdwConst_pos m
  have hcap_le : qk.homogCapacity ≤ Real.gurvitsFactor n := by
    rw [hg_div, le_div_iff₀ hvdw_m_pos, mul_comm]
    exact hvdw_qk
  have hcap_eq : qk.homogCapacity = Real.gurvitsFactor n := le_antisymm hcap_le hcap_ge
  refine ⟨hcap_eq, ?_⟩
  rw [isGurvitsExtremal_def]
  refine ⟨hqk_hnn, hqk_stab, by rw [hcap_eq]; exact Real.gurvitsFactor_pos n, ?_⟩
  rw [hcard_sub, hqk_ones, hcap_eq, hg_div, mul_div_cancel₀ _ hvdw_m_pos.ne']

private lemma slice_poly_natDegree_eq {ι : Type*} [DecidableEq ι]
    {q : MvPolynomial ι ℝ} {n : ℕ} (hn_pos : 1 ≤ n)
    (hq_pos : q.IsHomogeneous n ∧ ∀ s : ι →₀ ℕ, (s.sum fun _ k ↦ k) = n → 0 < q.coeff s)
    (hq_nn : ∀ s, 0 ≤ q.coeff s) (k : ι) {y : {i : ι // i ≠ k} → ℝ} (hy_pos : ∀ j, 0 < y j) :
    (MvPolynomial.aeval (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩))
      q).natDegree = n := by
  set Q : Polynomial ℝ := MvPolynomial.aeval
    (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) q
  refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero ?_)
  · dsimp [Q]; conv_lhs => rw [q.as_sum]
    rw [map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Finsupp.prod]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have htot : ∑ i ∈ s.support, s i = n := (hq_pos.1.degree_eq_sum_deg_support hs).symm
    rw [← htot]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = k <;> simp [hi]
  · have hkn_pos : 0 < q.coeff (Finsupp.single k n) :=
      hq_pos.2 (Finsupp.single k n) (Finsupp.sum_single_index rfl)
    have hge : q.coeff (Finsupp.single k n) ≤ Q.coeff n := by
      dsimp [Q]; conv_rhs => rw [q.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      have hmem_kn : Finsupp.single k n ∈ q.support := mem_support_iff.mpr hkn_pos.ne'
      have hterm_kn : (MvPolynomial.aeval
          (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩))
          (monomial (Finsupp.single k n) (q.coeff (Finsupp.single k n)))).coeff n =
          q.coeff (Finsupp.single k n) := by
        rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
          Finsupp.prod]
        have hsup : (Finsupp.single k n).support = {k} := by ext j; simp [(show n ≠ 0 by omega)]
        rw [hsup, Finset.prod_singleton]; simp
      rw [← hterm_kn]
      refine single_le_sum (f := fun b ↦ (MvPolynomial.aeval
          (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩))
          (monomial b (q.coeff b))).coeff n) (fun s _ ↦ ?_) hmem_kn
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
      refine mul_nonneg (hq_nn s) ?_
      rw [Finsupp.prod]
      by_cases hk_mem : k ∈ s.support
      · rw [← insert_erase hk_mem, prod_insert (notMem_erase _ _)]
        have hrest : ∏ i ∈ s.support.erase k,
            (if hi : i = k then (Polynomial.X : Polynomial ℝ) else Polynomial.C (y ⟨i, hi⟩))
              ^ s i =
            Polynomial.C (∏ i ∈ s.support.erase k,
              (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
          rw [map_prod Polynomial.C]
          refine prod_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := (mem_erase.mp hi).1
          simp [hik]
        rw [hrest, mul_comm, Polynomial.coeff_C_mul]
        simp only [↓reduceDIte, Polynomial.coeff_X_pow]
        refine mul_nonneg (prod_nonneg fun i hi ↦ pow_nonneg ?_ _) (by split_ifs <;> norm_num)
        have hik : i ≠ k := (mem_erase.mp hi).1
        simp [hik, (hy_pos _).le]
      · have hall : ∏ i ∈ s.support,
            (if hi : i = k then (Polynomial.X : Polynomial ℝ) else Polynomial.C (y ⟨i, hi⟩))
              ^ s i =
            Polynomial.C (∏ i ∈ s.support,
              (if hi : i = k then (1 : ℝ) else y ⟨i, hi⟩) ^ s i) := by
          rw [map_prod Polynomial.C]
          refine prod_congr rfl fun i hi ↦ ?_
          have hik : i ≠ k := fun h ↦ hk_mem (h ▸ hi)
          simp [hik]
        rw [hall, Polynomial.coeff_C]
        split_ifs
        · exact prod_nonneg fun i hi ↦ pow_nonneg
            (by have hik : i ≠ k := fun h ↦ hk_mem (h ▸ hi); simp [hik, (hy_pos _).le]) _
        · exact le_rfl
    linarith

private lemma doublyStochastic_extremal_null_vector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {q : MvPolynomial ι ℝ}
    (hq_ds : q.IsDoublyStochasticHomog) (hq_ext : q.IsGurvitsExtremal) (k : ι) :
    ∃ (a : ℝ) (y : {i : ι // i ≠ k} → ℝ), 0 < a ∧ (∀ j, 0 < y j) ∧
      (fun i : ι ↦ if hi : i = k then -a else y ⟨i, hi⟩) ∈
        (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace := by
  have hne_ι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hq_pos := (hasPosHomogCoeffs_def _ q).mp hq_ext.hasPosHomogCoeffs
  have hq_ss := hq_ext.isStronglyHStable
  obtain ⟨hqk_cap, hqk_ext⟩ := pderivZeroAt_isGurvitsExtremal_of_doublyStochastic hcard hq_ds
    hq_ext k
  set n : ℕ := Fintype.card ι
  have hne_sub : Nonempty {i : ι // i ≠ k} := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe k)
    rw [Fintype.card_option] at this
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨_, y, hy_pos, hy_prod1, hy_ev⟩ :=
    hqk_ext.hasPosHomogCoeffs.exists_pos_minimizer_homogCapacity
  rw [hqk_cap] at hy_ev
  obtain ⟨hQ_ev, hQ_c1, hQ_nn_fn⟩ := slice_poly_extremal_props q k y
  set Q : Polynomial ℝ := MvPolynomial.aeval
    (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) q
  have hq_nn : ∀ s, 0 ≤ q.coeff s :=
    (hasNonnegHomogCoeffs_def n q ▸ (isGurvitsExtremal_def q ▸ hq_ext).1).2
  have hQ_nn : ∀ m, 0 ≤ Q.coeff m := hQ_nn_fn hq_nn hy_pos
  have hQ_deg : Q.natDegree = n :=
    slice_poly_natDegree_eq (by omega) hq_pos hq_nn k hy_pos
  -- Show all complex roots of Q are real and ≤ 0:
  have hQ_roots : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0 ∧ z.re ≤ 0 := by
    intro z hz
    have hev_z0 : (Q.map (algebraMap ℝ ℂ)).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    have hmap_ev_all : ∀ f : MvPolynomial ι ℝ,
        ((MvPolynomial.aeval
          (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) f).map
          (algebraMap ℝ ℂ)).eval z =
          eval (fun i ↦ if hi : i = k then z else (y ⟨i, hi⟩ : ℂ)) (f.map (algebraMap ℝ ℂ)) :=
      fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C a => simp
        | add f₁ f₂ ihf ihg =>
          rw [map_add, Polynomial.map_add, Polynomial.eval_add, ihf, ihg, map_add, map_add]
        | mul_X f₁ i ihf =>
          rw [map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul, ihf, map_mul, map_X,
            map_mul, eval_X]
          congr 1; by_cases hi : i = k <;> simp [hi]
    have hmap_ev : (Q.map (algebraMap ℝ ℂ)).eval z =
        eval (fun i ↦ if hi : i = k then z else (y ⟨i, hi⟩ : ℂ)) (q.map (algebraMap ℝ ℂ)) :=
      hmap_ev_all q
    rw [hmap_ev] at hev_z0
    -- Real part ≤ 0 from IsStronglyHStable, imaginary part = 0 from hyperbolicity in direction e_k:
    obtain ⟨hhyp1, hek_cone⟩ := basis_mem_hyperbolicPosCone_of_isStronglyHStable hq_pos.1 hq_ss k
    have hhyp_ek := hhyp1.of_mem_hyperbolicPosCone hek_cone
    have hhlp0 : (hyperbolicLinePoly (q.map (algebraMap ℝ ℂ))
        (fun i ↦ if i = k then (1 : ℝ) else 0)
        (fun i ↦ if hi : i = k then (0 : ℝ) else y ⟨i, hi⟩)).eval (-z) = 0 := by
      rw [eval_hyperbolicLinePoly]
      have hpt : (fun i : ι ↦ (((if hi : i = k then (0 : ℝ) else y ⟨i, hi⟩) : ℝ) : ℂ) -
          (((if i = k then (1 : ℝ) else 0) : ℝ) : ℂ) * (-z)) =
          fun i : ι ↦ if hi : i = k then z else (y ⟨i, hi⟩ : ℂ) := by
        ext i; by_cases hi : i = k <;> simp [hi]
      rw [hpt]; exact hev_z0
    have him0 : z.im = 0 := by simpa using hhyp_ek.im_eq_zero_of_eval_eq_zero _ hhlp0
    refine ⟨him0, ?_⟩
    by_contra hre_pos
    refine (isStronglyHStable_iff.mp hq_ss).2
      (fun i ↦ if hi : i = k then z else (y ⟨i, hi⟩ : ℂ)) (fun i ↦ ?_)
      ⟨k, by simp [not_le.mp hre_pos]⟩ hev_z0
    by_cases hi : i = k
    · simp [hi, (not_le.mp hre_pos).le]
    · simp [hi, (hy_pos _).le]
  -- Show Q.posRaySlopeInf = 1 and apply equality characterization in Hurwitz.lean:
  have hslope_ge1 : 1 ≤ PaperLib.Polynomial.posRaySlopeInf Q := by
    rw [PaperLib.Polynomial.posRaySlopeInf_def]
    refine le_csInf ⟨Q.eval 1 / 1, 1, Set.mem_Ioi.mpr one_pos, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    replace ht : 0 < t := ht
    dsimp only
    rw [hQ_ev]
    have hxt_pos : ∀ i : ι, 0 < (if hi : i = k then t else y ⟨i, hi⟩) := fun i ↦ by
      by_cases hi : i = k
      · simp [hi, ht]
      · simp only [hi, ↓reduceDIte]; exact hy_pos ⟨i, hi⟩
    have hcap_le := homogCapacity_le hq_nn hxt_pos
    have hprod_t : (∏ i : ι, (if hi : i = k then t else y ⟨i, hi⟩)) = t := by
      calc (∏ i : ι, if hi : i = k then t else y ⟨i, hi⟩)
          = t * ∏ j : {i : ι // i ≠ k}, y j := by
            rw [← Equiv.prod_comp (Equiv.optionSubtypeNe k), Fintype.prod_option]
            simp only [Equiv.optionSubtypeNe_none, ↓reduceDIte, Equiv.optionSubtypeNe_some]
            congr 1
            exact prod_congr rfl fun j _ ↦ by simp [j.2]
        _ = t := by rw [hy_prod1, mul_one]
    rwa [hq_ds.homogCapacity_eq_one, hprod_t] at hcap_le
  have hgur_eq : (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) = Real.gurvitsFactor n :=
    (Real.gurvitsFactor_of_pos (by omega)).symm
  have hQ_c1_gur : Q.coeff 1 = (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) := by
    rw [hQ_c1, hy_ev, hgur_eq]
  have hreal_only : ∀ z ∈ (Q.map (algebraMap ℝ ℂ)).roots, z.im = 0 :=
    fun z hz ↦ (hQ_roots z hz).1
  have hslope_ub :=
    PaperLib.Polynomial.coeff_one_ge_pow_mul_posRaySlopeInf hcard hQ_deg hQ_nn hreal_only
  have hpow_pos : 0 < (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) := by
    rw [hgur_eq]; exact Real.gurvitsFactor_pos n
  have hslope_eq1 : PaperLib.Polynomial.posRaySlopeInf Q = 1 := by
    apply le_antisymm _ hslope_ge1
    exact le_of_mul_le_mul_left (by linarith [hslope_ub, hQ_c1_gur]) hpow_pos
  have heq_slope :
      Q.coeff 1 = (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) * PaperLib.Polynomial.posRaySlopeInf Q := by
    rw [hslope_eq1, mul_one, hQ_c1_gur]
  obtain ⟨a, ha_pos, b, _, hQ_pow⟩ :=
    (PaperLib.Polynomial.coeff_one_eq_pow_mul_posRaySlopeInf_iff_of_pos
      hcard hQ_deg hQ_nn hreal_only (by rw [hslope_eq1]; exact one_pos)).mp heq_slope
  refine ⟨a, y, ha_pos, hy_pos, ?_⟩
  -- Deduce null vector via sub_smul_mem_hyperbolicNullSubspace_of_eq_pow:
  obtain ⟨hhyp1, hek_cone⟩ := basis_mem_hyperbolicPosCone_of_isStronglyHStable hq_pos.1 hq_ss k
  set e_k : ι → ℝ := fun i ↦ if i = k then 1 else 0
  set y_neg : ι → ℝ := fun i ↦ if hi : i = k then 0 else -y ⟨i, hi⟩
  have hdir_eq : dirDiffPoly (q.map (algebraMap ℝ ℂ)) e_k y_neg =
      Polynomial.C (b : ℂ) * (Polynomial.X - Polynomial.C ((-a : ℝ) : ℂ)) ^ n := by
    apply Polynomial.funext; intro z
    rw [eval_dirDiffPoly]
    have hmap_Q_all : ∀ f : MvPolynomial ι ℝ,
        ((MvPolynomial.aeval
          (fun i ↦ if hi : i = k then Polynomial.X else Polynomial.C (y ⟨i, hi⟩)) f).map
          (algebraMap ℝ ℂ)).eval z =
          eval (fun i ↦ (e_k i : ℂ) * z - (y_neg i : ℂ)) (f.map (algebraMap ℝ ℂ)) := fun f ↦ by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f₁ f₂ ihf ihg =>
        rw [map_add, Polynomial.map_add, Polynomial.eval_add, ihf, ihg, map_add, map_add]
      | mul_X f₁ i ihf =>
        rw [map_mul, aeval_X, Polynomial.map_mul, Polynomial.eval_mul, ihf, map_mul, map_X,
          map_mul, eval_X]
        congr 1; by_cases hi : i = k <;> simp [hi, e_k, y_neg]
    have hmap_Q : (Q.map (algebraMap ℝ ℂ)).eval z =
        eval (fun i ↦ (e_k i : ℂ) * z - (y_neg i : ℂ)) (q.map (algebraMap ℝ ℂ)) := hmap_Q_all q
    rw [← hmap_Q, hQ_pow]
    simp [sub_eq_add_neg]
  have hmem_neg := hhyp1.sub_smul_mem_hyperbolicNullSubspace_of_eq_pow hek_cone hdir_eq
  have hneg_v := (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace.neg_mem hmem_neg
  convert hneg_v using 1
  ext i; by_cases hi : i = k <;> simp [hi, e_k, y_neg]

private lemma doublyStochastic_extremal_eq_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : MvPolynomial ι ℝ} (hq_ds : q.IsDoublyStochasticHomog) (hq_ext : q.IsGurvitsExtremal) :
    q = linearFormPow (fun _ ↦ 1 / (Fintype.card ι : ℝ)) (Fintype.card ι) := by
  classical
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_hom : q.IsHomogeneous n :=
    (hasNonnegHomogCoeffs_def n q ▸ (isDoublyStochasticHomog_def q ▸ hq_ds).1).1
  have hmap_ev : ∀ (u : ι → ℝ) (f : MvPolynomial ι ℝ),
      eval (fun i ↦ (u i : ℂ)) (f.map (algebraMap ℝ ℂ)) = (eval u f : ℂ) := fun u f ↦ by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f₁ f₂ ihf ihg => simp [ihf, ihg]
    | mul_X f₁ j ihf => simp [ihf]
  rcases eq_or_lt_of_le hn1 with hn_eq1 | hcard2
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hn_eq1.symm
    have hdiff0 : q - linearFormPow (fun _ ↦ 1 / (n : ℝ)) n = 0 := by
      refine eq_zero_of_eval_real_eq_zero fun x ↦ ?_
      rw [map_sub, eval_linearFormPow, sub_eq_zero]
      have hx_sc : x = (x i₀) • fun _ : ι ↦ (1 : ℝ) := by ext j; rw [hi₀ j]; simp
      have huniv : (univ : Finset ι) = {i₀} := by ext j; simp [hi₀ j]
      rw [hx_sc, eval_smul_of_isHomogeneous hq_hom, hq_ds.eval_ones_eq_one, mul_one, huniv,
        sum_singleton, ← hn_eq1]
      simp
    exact sub_eq_zero.mp hdiff0
  · let i₀ : ι := Classical.arbitrary ι
    let S := {i : ι // i ≠ i₀}
    have hchoice : ∀ u : S, ∃ (a : ℝ) (y : {i : ι // i ≠ u.1} → ℝ),
        0 < a ∧ (∀ j, 0 < y j) ∧
        (fun i : ι ↦ if hi : i = u.1 then -a else y ⟨i, hi⟩) ∈
          (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace :=
      fun u ↦ doublyStochastic_extremal_null_vector hcard2 hq_ds hq_ext u.1
    choose a_fn y_fn ha_pos hy_pos hv_mem using hchoice
    set v_fn : S → (ι → ℝ) := fun u i ↦ if hi : i = u.1 then -a_fn u else y_fn u ⟨i, hi⟩
    have hv_sum0 : ∀ u : S, ∑ i : ι, v_fn u i = 0 := fun u ↦
      nullSubspace_sum_eq_zero_of_isDoublyStochasticHomog hq_ds (hv_mem u)
    let M : Matrix S S ℝ := Matrix.of fun w u ↦ v_fn u w.1
    have hM_det : M.det ≠ 0 := by
      refine Matrix.det_ne_zero_of_strictColDiagDominant fun u ↦ ?_
      have hdiag : |M u u| = a_fn u := by simp [M, v_fn, abs_of_pos (ha_pos u)]
      have hoff_pos : ∀ w ∈ univ.erase u, 0 < M w u := fun w hw ↦ by
        have hwu : w.1 ≠ u.1 := fun h ↦ (mem_erase.mp hw).1 (Subtype.ext h)
        dsimp [M, v_fn]; simp only [hwu, ↓reduceDIte]; exact hy_pos u ⟨w.1, hwu⟩
      have hoff_abs : ∑ w ∈ univ.erase u, |M w u| = ∑ w ∈ univ.erase u, M w u :=
        sum_congr rfl fun w hw ↦ abs_of_pos (hoff_pos w hw)
      have hsplit_all : ∑ i : ι, v_fn u i = v_fn u i₀ + ∑ w : S, v_fn u w.1 := by
        rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i₀) (v_fn u), Fintype.sum_option]; rfl
      have hsplit_S : ∑ w : S, v_fn u w.1 = -a_fn u + ∑ w ∈ univ.erase u, M w u := by
        rw [← add_sum_erase univ (fun w : S ↦ v_fn u w.1) (mem_univ u)]
        congr 1; simp [v_fn]
      have hvi₀_pos : 0 < v_fn u i₀ := by
        dsimp [v_fn]; simp only [u.2.symm, ↓reduceDIte]; exact hy_pos u ⟨i₀, u.2.symm⟩
      have h0 := hv_sum0 u
      rw [hsplit_all, hsplit_S] at h0
      rw [hoff_abs, hdiag]; linarith
    have hzero_sum_null : ∀ w : ι → ℝ, ∑ i : ι, w i = 0 →
        w ∈ (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace := by
      intro w hw0
      let b : S → ℝ := fun u ↦ w u.1
      let c : S → ℝ := M⁻¹ *ᵥ b
      have hMc : M *ᵥ c = b := by
        dsimp [c]
        rw [Matrix.mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hM_det),
          Matrix.one_mulVec]
      set w' : ι → ℝ := ∑ u : S, c u • v_fn u
      have hw'_mem : w' ∈ (q.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace :=
        Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ (c u) (hv_mem u)
      have hw'_S : ∀ t : S, w' t.1 = w t.1 := fun t ↦ by
        have ht := congrFun hMc t
        dsimp [Matrix.mulVec, dotProduct, M, b] at ht
        have happ : w' t.1 = ∑ u : S, v_fn u t.1 * c u := by
          simp only [w', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        exact happ.trans ht
      have hw'_sum0 : ∑ i : ι, w' i = 0 :=
        nullSubspace_sum_eq_zero_of_isDoublyStochasticHomog hq_ds hw'_mem
      have hw_eq : w' = w := by
        ext i
        by_cases hi : i = i₀
        · subst i
          have hs1 : ∑ j : ι, w' j = w' i₀ + ∑ t : S, w' t.1 := by
            rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i₀), Fintype.sum_option]; rfl
          have hs2 : ∑ j : ι, w j = w i₀ + ∑ t : S, w t.1 := by
            rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i₀), Fintype.sum_option]; rfl
          have hS_eq : ∑ t : S, w' t.1 = ∑ t : S, w t.1 := sum_congr rfl fun t _ ↦ hw'_S t
          linarith
        · exact hw'_S ⟨i, hi⟩
      rwa [← hw_eq]
    have hdiff0 : q - linearFormPow (fun _ ↦ 1 / (n : ℝ)) n = 0 := by
      refine eq_zero_of_eval_real_eq_zero fun x ↦ ?_
      rw [map_sub, eval_linearFormPow, sub_eq_zero]
      set μ : ℝ := (∑ i : ι, x i) / (n : ℝ)
      set w : ι → ℝ := fun i ↦ x i - μ
      have hw0 : ∑ i : ι, w i = 0 := by
        dsimp [w, μ]
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne, sub_self]
      have hw_mem := hzero_sum_null w hw0
      have hc := mem_hyperbolicNullSubspace_iff_eval_real_add.mp hw_mem (fun _ ↦ μ)
      have hadd_eq : (fun i : ι ↦ ((μ + w i : ℝ) : ℂ)) = fun i ↦ (x i : ℂ) := by
        ext i; dsimp [w]; push_cast; ring
      rw [hadd_eq, hmap_ev, hmap_ev] at hc
      have hev_μ : eval x q = eval (fun _ ↦ μ) q := Complex.ofReal_injective hc
      have hμ_sc : (fun _ : ι ↦ μ) = μ • fun _ : ι ↦ (1 : ℝ) := by ext i; simp
      rw [hev_μ, hμ_sc, eval_smul_of_isHomogeneous hq_hom, hq_ds.eval_ones_eq_one, mul_one]
      congr 1; dsimp [μ]
      rw [div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
    exact sub_eq_zero.mp hdiff0

/-- **Gurvits's Extremal Uniqueness Theorem**: on a nonempty finite variable set `ι`, a polynomial
`p : MvPolynomial ι ℝ` is Gurvits-extremal (`IsGurvitsExtremal`) if and only if
`p = linearFormPow a (Fintype.card ι)` for a strictly positive vector `a : ι → ℝ`
(`∀ i, 0 < a i`). -/
theorem isGurvitsExtremal_iff_eq_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : MvPolynomial ι ℝ) :
    p.IsGurvitsExtremal ↔
      ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ p = linearFormPow a (Fintype.card ι) := by
  constructor
  · intro hp
    set n : ℕ := Fintype.card ι
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨hcap_pos, d, hd_pos, _, _, hq_ds, _⟩ :=
      hp.hasPosHomogCoeffs.exists_pos_scaling_isDoublyStochasticHomog
    set q : MvPolynomial ι ℝ := C p.homogCapacity⁻¹ * scaleVars d p
    have hq_ext : q.IsGurvitsExtremal := hp.C_mul_scaleVars (inv_pos.mpr hcap_pos) hd_pos
    have hq_lin : q = linearFormPow (fun _ ↦ 1 / (n : ℝ)) n :=
      doublyStochastic_extremal_eq_linearFormPow hq_ds hq_ext
    let c_root : ℝ := p.homogCapacity ^ ((1 : ℝ) / (n : ℝ))
    have hc_root_pos : 0 < c_root := Real.rpow_pos_of_pos hcap_pos _
    have hc_root_pow : c_root ^ n = p.homogCapacity := by
      dsimp [c_root]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcap_pos.le, one_div_mul_cancel hn_pos.ne',
        Real.rpow_one]
    let a : ι → ℝ := fun i ↦ c_root / ((n : ℝ) * d i)
    have ha_pos : ∀ i, 0 < a i := fun i ↦ div_pos hc_root_pos (mul_pos hn_pos (hd_pos i))
    refine ⟨a, ha_pos, ?_⟩
    have hdiff0 : p - linearFormPow a n = 0 := by
      refine eq_zero_of_eval_real_eq_zero fun x ↦ ?_
      rw [map_sub, eval_linearFormPow, sub_eq_zero]
      have hq_ev := congrArg (eval (fun i ↦ (d i)⁻¹ * x i)) hq_lin
      dsimp [q] at hq_ev
      rw [map_mul, eval_C, eval_scaleVars, eval_linearFormPow] at hq_ev
      have hd_cancel : (fun i ↦ d i * ((d i)⁻¹ * x i)) = x := by
        ext i; field_simp [(hd_pos i).ne']
      rw [hd_cancel] at hq_ev
      have hp_ev : eval x p = p.homogCapacity *
          (∑ i : ι, 1 / (n : ℝ) * ((d i)⁻¹ * x i)) ^ n := by
        calc eval x p = p.homogCapacity * (p.homogCapacity⁻¹ * eval x p) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcap_pos.ne', one_mul]
          _ = _ := by rw [hq_ev]
      rw [hp_ev, ← hc_root_pow, ← mul_pow]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [a]; field_simp [(hd_pos i).ne', hn_pos.ne']
    exact sub_eq_zero.mp hdiff0
  · rintro ⟨a, ha, rfl⟩
    exact isGurvitsExtremal_linearFormPow ha

private lemma weights_pos_of_eq_linearFormPow {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} {a : ι → ℝ} (hp_nn : ∀ s, 0 ≤ p.coeff s) (hcap : 0 < p.homogCapacity)
    (ha_sum_pos : 0 < ∑ i : ι, a i) (hp_eq_lin : p = linearFormPow a (Fintype.card ι)) :
    ∀ i : ι, 0 < a i := by
  classical
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have ha_nn : ∀ i : ι, 0 ≤ a i := fun i ↦ by
    have hpd_nn : 0 ≤ eval (fun _ ↦ 1) (pderiv i p) :=
      eval_nonneg_of_coeff_nonneg_fintype (fun s ↦ by
        rw [coeff_pderiv]; exact mul_nonneg (hp_nn _) (by positivity)) fun _ ↦ zero_le_one
    rcases n with _ | m
    · omega
    · rw [hp_eq_lin, pderiv_linearFormPow, map_mul, eval_C, eval_linearFormPow] at hpd_nn
      simp only [mul_one] at hpd_nn
      have hpos_fac : 0 < ((m + 1 : ℕ) : ℝ) * (∑ j : ι, a j) ^ m :=
        mul_pos (by positivity) (pow_pos ha_sum_pos m)
      nlinarith
  intro i₀
  refine lt_of_le_of_ne (ha_nn i₀) fun h0 ↦ ?_
  let M_val : ℝ := ((∑ j : ι, a j) ^ n + 1) / p.homogCapacity
  have hM_pos : 0 < M_val := div_pos (by positivity) hcap
  let x_M : ι → ℝ := fun j ↦ if j = i₀ then M_val else 1
  have hx_M_pos : ∀ j, 0 < x_M j := fun j ↦ by
    by_cases hji : j = i₀
    · simp [x_M, hji, hM_pos]
    · simp [x_M, hji]
  have hle := homogCapacity_le hp_nn hx_M_pos
  have hprod_M : ∏ j : ι, x_M j = M_val := by
    rw [← mul_prod_erase univ x_M (mem_univ i₀)]
    have h1 : ∏ j ∈ univ.erase i₀, x_M j = 1 :=
      prod_eq_one fun j hj ↦ by simp [x_M, (mem_erase.mp hj).1]
    simp [x_M, h1]
  have hev_M : eval x_M p = (∑ j : ι, a j) ^ n := by
    rw [hp_eq_lin, eval_linearFormPow]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i₀
    · subst j; simp [x_M, ← h0]
    · simp [x_M, hji]
  rw [hprod_M, hev_M, le_div_iff₀ hM_pos] at hle
  have hmul_eq : p.homogCapacity * M_val = (∑ j : ι, a j) ^ n + 1 :=
    mul_div_cancel₀ _ hcap.ne'
  linarith

private lemma eq_pos_linearFormPow_of_finrank_nullSubspace_eq_pred {ι : Type*} [Fintype ι]
    [Nonempty ι] {p : MvPolynomial ι ℝ} (hp : p.HasNonnegHomogCoeffs (Fintype.card ι))
    (hcap : 0 < p.homogCapacity)
    (hdim : Module.finrank ℝ (p.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace =
      Fintype.card ι - 1) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ p = linearFormPow a (Fintype.card ι) := by
  classical
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [hasNonnegHomogCoeffs_def] at hp
  obtain ⟨hp_hom, hp_nn⟩ := hp
  let eLp : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let K : Submodule ℝ (EuclideanSpace ℝ ι) :=
    (p.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace.map eLp.toLinearMap
  have hK_dim : Module.finrank ℝ K = n - 1 :=
    (LinearEquiv.finrank_map_eq eLp (p.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace).trans hdim
  have hsum_dim := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace, hK_dim] at hsum_dim
  have horth_dim : Module.finrank ℝ Kᗮ = 1 := by omega
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ne, hu₀_span⟩ := finrank_eq_one_iff'.mp horth_dim
  have hu₀_val_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_ne (Subtype.ext h0)
  have hnorm_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_val_ne)
  have hK_span : Kᗮ = Submodule.span ℝ {u₀} := by
    ext w; rw [Submodule.mem_span_singleton]
    refine ⟨fun hw ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ Kᗮ.smul_mem c hu₀_mem⟩
    obtain ⟨c, hc⟩ := hu₀_span ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  have hmap_ev : ∀ (y : ι → ℝ) (f : MvPolynomial ι ℝ),
      eval (fun i ↦ (y i : ℂ)) (f.map (algebraMap ℝ ℂ)) = (eval y f : ℂ) := fun y f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f₁ f₂ ihf ihg => simp [ihf, ihg]
    | mul_X f₁ i ihf => simp [ihf]
  -- Evaluate p via orthogonal projection onto span {u₀}:
  let L_fn : (ι → ℝ) → ℝ := fun x ↦ (inner ℝ u₀ (eLp x)) / ‖u₀‖ ^ 2
  have hL_sum : ∀ x : ι → ℝ, L_fn x = ∑ i : ι, (u₀.ofLp i / ‖u₀‖ ^ 2) * x i := fun x ↦ by
    dsimp [L_fn, eLp]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    change x i * u₀.ofLp i / ‖u₀‖ ^ 2 = (u₀.ofLp i / ‖u₀‖ ^ 2) * x i
    ring
  have hp_eval_L : ∀ x : ι → ℝ, eval x p = eval u₀.ofLp p * (L_fn x) ^ n := fun x ↦ by
    have hdiff_orth : eLp x - L_fn x • u₀ ∈ Kᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      rw [hK_span, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      dsimp [L_fn]
      rw [div_mul_cancel₀ _ hnorm_pos.ne', sub_self, mul_zero]
    have hdiff_K : eLp x - L_fn x • u₀ ∈ K := by
      rwa [Submodule.orthogonal_orthogonal] at hdiff_orth
    rcases hdiff_K with ⟨v, hv_null, hv_eq⟩
    have hv_val : v = x - L_fn x • u₀.ofLp := by
      apply eLp.injective
      change eLp v = _ at hv_eq
      rw [hv_eq, map_sub, map_smul]; rfl
    rw [hv_val] at hv_null
    have hc := mem_hyperbolicNullSubspace_iff_eval_real_add.mp hv_null (L_fn x • u₀.ofLp)
    have hsum_x : (fun i : ι ↦ ((L_fn x • u₀.ofLp) i + (x - L_fn x • u₀.ofLp) i : ℝ)) = x := by
      ext i; simp
    have hpt_c : (fun i : ι ↦ (((L_fn x • u₀.ofLp) i + (x - L_fn x • u₀.ofLp) i : ℝ) : ℂ)) =
        fun i : ι ↦ (x i : ℂ) := by
      ext i; simp
    rw [hpt_c, hmap_ev, hmap_ev] at hc
    have hreal_add : eval x p = eval (L_fn x • u₀.ofLp) p := Complex.ofReal_injective hc
    rw [hreal_add, eval_smul_of_isHomogeneous hp_hom, mul_comm]
  have hev1_pos : 0 < eval (fun _ ↦ 1) p := by
    have hle := homogCapacity_le hp_nn (x := fun _ ↦ 1) (fun _ ↦ one_pos)
    simpa using lt_of_lt_of_le hcap hle
  have hL1_ne : L_fn (fun _ ↦ 1) ≠ 0 := by
    intro h0
    have := hp_eval_L (fun _ ↦ 1)
    rw [h0, zero_pow (by omega : n ≠ 0), mul_zero] at this; linarith
  let sgn : ℝ := if 0 < L_fn (fun _ ↦ 1) then 1 else -1
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let b : ι → ℝ := fun i ↦ sgn * (u₀.ofLp i / ‖u₀‖ ^ 2)
  have hb_sum_pos : 0 < ∑ i : ι, b i := by
    have hsum_eq : ∑ i : ι, b i = sgn * L_fn (fun _ ↦ 1) := by
      rw [hL_sum, mul_sum]; exact sum_congr rfl fun i _ ↦ by simp [b]
    rw [hsum_eq]; dsimp [sgn]
    split_ifs with hpos
    · linarith
    · have hlt : L_fn (fun _ ↦ 1) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hL1_ne
      linarith
  let c₁ : ℝ := eval u₀.ofLp p * sgn ^ n
  have hp_eval_b : ∀ x : ι → ℝ, eval x p = c₁ * (∑ i : ι, b i * x i) ^ n := fun x ↦ by
    rw [hp_eval_L x]
    have hbx : ∑ i : ι, b i * x i = sgn * L_fn x := by
      rw [hL_sum, mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [b]; ring
    have hsgn2 : (sgn ^ n) * (sgn ^ n) = 1 := by
      rw [← mul_pow, hsgn_sq, one_pow]
    rw [hbx, mul_pow]; dsimp [c₁]
    calc eval u₀.ofLp p * L_fn x ^ n
        = eval u₀.ofLp p * ((sgn ^ n * sgn ^ n) * L_fn x ^ n) := by rw [hsgn2, one_mul]
      _ = eval u₀.ofLp p * sgn ^ n * (sgn ^ n * L_fn x ^ n) := by ring
  have hc₁_pos : 0 < c₁ := by
    have h1 := hp_eval_b (fun _ ↦ 1)
    simp only [mul_one] at h1
    exact pos_of_mul_pos_left (h1 ▸ hev1_pos) (pow_nonneg hb_sum_pos.le n)
  let c_root : ℝ := c₁ ^ ((1 : ℝ) / (n : ℝ))
  have hc_root_pos : 0 < c_root := Real.rpow_pos_of_pos hc₁_pos _
  have hc_root_pow : c_root ^ n = c₁ := by
    dsimp [c_root]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc₁_pos.le, one_div_mul_cancel hn_pos.ne',
      Real.rpow_one]
  let a : ι → ℝ := fun i ↦ c_root * b i
  have hp_eq_lin : p = linearFormPow a n := by
    apply sub_eq_zero.mp
    refine eq_zero_of_eval_real_eq_zero fun x ↦ ?_
    rw [map_sub, eval_linearFormPow, sub_eq_zero, hp_eval_b x, ← hc_root_pow, ← mul_pow]
    congr 1; rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [a]; ring
  have ha_sum_pos : 0 < ∑ i : ι, a i := by
    dsimp [a]; rw [← mul_sum]; exact mul_pos hc_root_pos hb_sum_pos
  exact ⟨a, weights_pos_of_eq_linearFormPow hp_nn hcap ha_sum_pos hp_eq_lin, hp_eq_lin⟩

/-- **Null-space dimension characterization of Gurvits extremality**: for an H-stable homogeneous
polynomial `p ∈ Hom_{+}(ι, |ι|)` on a nonempty finite set `ι` with `0 < p.homogCapacity`, `p` is
Gurvits-extremal if and only if `finrank ℝ Null_p = |ι| - 1`. -/
theorem isGurvitsExtremal_iff_finrank_hyperbolicNullSubspace {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : MvPolynomial ι ℝ} (hp : p.HasNonnegHomogCoeffs (Fintype.card ι))
    (hcap : 0 < p.homogCapacity) :
    p.IsGurvitsExtremal ↔
      Module.finrank ℝ (p.map (algebraMap ℝ ℂ)).hyperbolicNullSubspace = Fintype.card ι - 1 := by
  constructor
  · intro hext
    obtain ⟨a, ha, rfl⟩ := (isGurvitsExtremal_iff_eq_linearFormPow p).mp hext
    exact finrank_hyperbolicNullSubspace_linearFormPow ha Fintype.card_pos
  · intro hdim
    obtain ⟨a, ha, rfl⟩ := eq_pos_linearFormPow_of_finrank_nullSubspace_eq_pred hp hcap hdim
    exact isGurvitsExtremal_linearFormPow ha

end MvPolynomial

end

end
