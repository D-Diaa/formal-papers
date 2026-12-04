module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.TodaHankel
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuous Orthogonal Polynomials: Positivity, Real Simple Roots, and Localization

This module develops positivity, complete real splitting, simple roots, and support-interval
localization for continuous orthogonal polynomial systems on an arbitrary subset `s : Set ℝ` with
respect to a nonnegative weight `w : ℝ → ℝ` under standard Lean axioms:

1. **Positivity**: strict positivity of `∫ x in s, f.eval x * w x` for nonzero polynomials `f`
   nonnegative on `s` whenever `0 ≤ w` on `s`, all moments are integrable, and
   `0 < ∫ x in s, w x` (`Polynomial.integral_mul_pos_of_integral_pos`), together with
   `Polynomial.weightedPolyFunctional_sq_pos_of_pos` and
   `Polynomial.IsMonicOrthogonalOn.integral_sq_pos_of_ne_zero`.
2. **Real splitting, simple roots, and support localization**: complete real splitting with simple
   roots (`Polynomial.splits_and_nodup_of_continuous_orthogonal`) and strict interval localization
   (`Polynomial.roots_mem_Ioi_of_continuous_orthogonal`,
   `Polynomial.roots_mem_Iio_of_continuous_orthogonal`,
   `Polynomial.roots_mem_Ioo_of_continuous_orthogonal`), together with `IsMonicOrthogonalOn` APIs.

## Main declarations

* `Polynomial.integral_mul_pos_of_integral_pos`, `Polynomial.weightedPolyFunctional_sq_pos_of_pos`,
  `Polynomial.IsMonicOrthogonalOn.integral_sq_pos_of_ne_zero`,
  `Polynomial.IsMonicOrthogonalOn.integral_pos_zero`.
* `Polynomial.splits_and_nodup_of_continuous_orthogonal`,
  `Polynomial.roots_mem_Ioi_of_continuous_orthogonal`,
  `Polynomial.roots_mem_Iio_of_continuous_orthogonal`,
  `Polynomial.roots_mem_Ioo_of_continuous_orthogonal`.
* `Polynomial.IsMonicOrthogonalOn.splits_and_nodup`,
  `Polynomial.IsMonicOrthogonalOn.card_roots_eq`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_length`,
  `Polynomial.IsMonicOrthogonalOn.roots_sort_strictMono`,
  `Polynomial.IsMonicOrthogonalOn.roots_mem_Ioi`,
  `Polynomial.IsMonicOrthogonalOn.roots_mem_Iio`,
  `Polynomial.IsMonicOrthogonalOn.roots_mem_Ioo`.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### 1. Continuous Positive-Weight Positivity -/

section ContinuousPositivity

private lemma ae_nonneg_of_forall_mem_of_integrableOn {s : Set ℝ} {g : ℝ → ℝ}
    (hg_int : MeasureTheory.IntegrableOn g s) (hg_nonneg : ∀ x ∈ s, 0 ≤ g x) :
    ∀ᵐ x ∂(volume.restrict s), 0 ≤ g x := by
  let m : ℝ → ℝ := hg_int.aestronglyMeasurable.mk g
  have hgm : g =ᵐ[volume.restrict s] m := hg_int.aestronglyMeasurable.ae_eq_mk
  have hgm_imp : ∀ᵐ x ∂volume, x ∈ s → g x = m x := ae_imp_of_ae_restrict hgm
  let N : Set ℝ := {x : ℝ | m x < 0}
  have hN_meas : MeasurableSet N :=
    measurableSet_lt hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have hN_null : volume.restrict s N = 0 := by
    rw [Measure.restrict_apply hN_meas]
    refine measure_mono_null (fun x ⟨hxN, hxs⟩ ↦ ?_) (ae_iff.mp hgm_imp)
    intro himp
    have heq : g x = m x := himp hxs
    have hg0 : 0 ≤ g x := hg_nonneg x hxs
    have hm0 : m x < 0 := hxN
    linarith
  have hm_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ m x := by
    rw [ae_iff]
    convert hN_null using 2
    ext x
    simp [N]
  filter_upwards [hgm, hm_nonneg] with x hfx hmx
  exact hfx ▸ hmx

private lemma integrableOn_eval_mul_weight {s : Set ℝ} {w : ℝ → ℝ}
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s) (f : ℝ[X]) :
    MeasureTheory.IntegrableOn (fun x ↦ f.eval x * w x) s := by
  have hfun : (fun x ↦ f.eval x * w x) =
      fun x ↦ ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (x ^ k * w x) := by
    ext x
    rw [f.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hInt k).const_mul (f.coeff k)

private lemma ae_weight_eq_zero_of_integral_mul_eq_zero {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    {f : ℝ[X]} (hf : f ≠ 0) (hf_nonneg : ∀ x ∈ s, 0 ≤ f.eval x)
    (hzero : ∫ x in s, f.eval x * w x = 0) :
    (fun x ↦ w x) =ᵐ[volume.restrict s] 0 := by
  have hfInt := integrableOn_eval_mul_weight hInt f
  have hae_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f.eval x * w x :=
    ae_nonneg_of_forall_mem_of_integrableOn hfInt
      fun x hx ↦ mul_nonneg (hf_nonneg x hx) (hw_nonneg x hx)
  have hae_zero : (fun x ↦ f.eval x * w x) =ᵐ[volume.restrict s] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hae_nonneg hfInt).mp hzero
  have hroots_null : volume.restrict s (f.roots.toFinset : Set ℝ) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le s _).trans_eq
      (f.roots.toFinset.finite_toSet.measure_zero volume))
  have hae_not_root : ∀ᵐ x ∂(volume.restrict s), x ∉ (f.roots.toFinset : Set ℝ) := by
    rw [ae_iff]; convert hroots_null using 2; ext x; simp
  filter_upwards [hae_zero, hae_not_root] with x hx_prod hx_nr
  have hfx : f.eval x ≠ 0 := fun h0 ↦ hx_nr <|
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hf).mpr h0))
  exact mul_eq_zero.mp hx_prod |>.resolve_left hfx

/-- Strict positivity of `∫ x in s, f.eval x * w x` for any nonzero polynomial `f` that is
nonnegative on `s`, provided `w ≥ 0` on `s`, all moments are integrable, and `0 < ∫ x in s, w x`.
-/
theorem integral_mul_pos_of_integral_pos {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x)
    {f : ℝ[X]} (hf : f ≠ 0) (hf_nonneg : ∀ x ∈ s, 0 ≤ f.eval x) :
    0 < ∫ x in s, f.eval x * w x := by
  have hfInt := integrableOn_eval_mul_weight hInt f
  have hae_nonneg : ∀ᵐ x ∂(volume.restrict s), 0 ≤ f.eval x * w x :=
    ae_nonneg_of_forall_mem_of_integrableOn hfInt
      fun x hx ↦ mul_nonneg (hf_nonneg x hx) (hw_nonneg x hx)
  have hge : 0 ≤ ∫ x in s, f.eval x * w x := MeasureTheory.integral_nonneg_of_ae hae_nonneg
  rcases eq_or_lt_of_le hge with heq | hlt
  · have hw0 := ae_weight_eq_zero_of_integral_mul_eq_zero hw_nonneg hInt hf hf_nonneg heq.symm
    have hw_int0 : ∫ x in s, w x = 0 := by
      rw [MeasureTheory.integral_congr_ae hw0]; simp
    linarith
  · exact hlt

/-- Strict positive-definiteness of `weightedPolyFunctional s w hInt` from `w ≥ 0` on `s` and
`0 < ∫ x in s, w x`. -/
theorem weightedPolyFunctional_sq_pos_of_pos {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) (Q : ℝ[X]) (hQ : Q ≠ 0) :
    0 < weightedPolyFunctional s w hInt (Q ^ 2) := by
  rw [weightedPolyFunctional_apply]
  exact integral_mul_pos_of_integral_pos hw_nonneg hInt hw_pos (pow_ne_zero 2 hQ)
    fun x _ ↦ by rw [eval_pow]; exact sq_nonneg _

/-- Any monic orthogonal polynomial system `(P, h)` on `s` with respect to `w` is strictly
positive definite on nonzero polynomials `Q : ℝ[X]`. -/
theorem IsMonicOrthogonalOn.integral_sq_pos_of_ne_zero {s : Set ℝ} {w : ℝ → ℝ}
    {P : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : IsMonicOrthogonalOn s w P h)
    {Q : ℝ[X]} (hQ : Q ≠ 0) :
    0 < ∫ x in s, (Q.eval x) ^ 2 * w x := by
  obtain ⟨c, hc⟩ := hO.exists_sum_repr Q Q.natDegree le_rfl
  have hc_ne : ∃ j ∈ Finset.range (Q.natDegree + 1), c j ≠ 0 := by
    by_contra hnone; push Not at hnone
    apply hQ
    rw [hc]
    exact Finset.sum_eq_zero fun j hj ↦ by simp [hnone j hj]
  have hfun : (fun x ↦ (Q.eval x) ^ 2 * w x) =
      fun x ↦ ∑ i ∈ Finset.range (Q.natDegree + 1),
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          (c i * c j) * ((P i).eval x * (P j).eval x * w x) := by
    ext x
    conv_lhs => rw [hc, sq]
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hO.integrable i j).const_mul (c i * c j)]
  have hdiag : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ∫ x in s, ∑ j ∈ Finset.range (Q.natDegree + 1),
        (c i * c j) * ((P i).eval x * (P j).eval x * w x)) =
      ∑ i ∈ Finset.range (Q.natDegree + 1), c i ^ 2 * h i := by
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hO.integrable i j).const_mul (c i * c j)]
    simp_rw [MeasureTheory.integral_const_mul, hO.ortho]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hij; simp [hij.symm]
    · intro hi; exact absurd hi' hi
  rw [hdiag]
  obtain ⟨j₀, hj₀, hcj₀⟩ := hc_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hO.normSq_pos i).le)
    ⟨j₀, hj₀, mul_pos (sq_pos_of_ne_zero hcj₀) (hO.normSq_pos j₀)⟩

end ContinuousPositivity

/-! ### 2. Real Simple Roots, Support Localization, and `IsMonicOrthogonalOn` APIs -/

section ContinuousRoots

private lemma eval_sign_of_factor_odd_roots {P : ℝ[X]} (hP : P ≠ 0) :
    let S : Finset ℝ := P.roots.toFinset.filter (fun r ↦ Odd (P.rootMultiplicity r))
    let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
    (∀ x : ℝ, 0 ≤ P.eval x * Q.eval x) ∨ (∀ x : ℝ, P.eval x * Q.eval x ≤ 0) := by
  classical
  intro S Q
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r
  have hQ_mult : ∀ r : ℝ, Q.rootMultiplicity r = if r ∈ S then 1 else 0 := fun r ↦ by
    by_cases hr : r ∈ S
    · have hprod : Q = (X - C r) * ∏ s ∈ S.erase r, (X - C s) :=
        (Finset.mul_prod_erase S (fun s ↦ X - C s) hr).symm
      have hrest : (∏ s ∈ S.erase r, (X - C s)).eval r ≠ 0 := by
        rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun s hs ↦ by
          rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
      rw [ite_eq_left hr, hprod, rootMultiplicity_mul
          (mul_ne_zero (X_sub_C_ne_zero r) (fun h0 ↦ hrest (by simp [h0]))),
        rootMultiplicity_X_sub_C_self,
        rootMultiplicity_eq_zero_iff.mpr (fun hroot ↦ absurd hroot hrest), add_zero]
    · rw [ite_eq_right hr, rootMultiplicity_eq_zero_iff]
      intro hroot
      have hne : Q.eval r ≠ 0 := by
        rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun s hs ↦ by
          rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.mpr fun hEq ↦ hr (hEq ▸ hs)
      exact absurd hroot hne
  have heven : ∀ r : ℝ, Even ((P * Q).rootMultiplicity r) := fun r ↦ by
    rw [rootMultiplicity_mul (mul_ne_zero hP hQne), hQ_mult r]
    split_ifs with hr
    · exact (Finset.mem_filter.mp hr).2.add_one
    · by_cases hmem : r ∈ P.roots.toFinset
      · simpa using Nat.not_odd_iff_even.mp (fun ho ↦ hr (Finset.mem_filter.mpr ⟨hmem, ho⟩))
      · have h0 : P.rootMultiplicity r = 0 := rootMultiplicity_eq_zero_iff.mpr fun hroot ↦
          absurd (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hroot)) hmem
        simp [h0]
  let F : ℝ[X] := P * Q
  have hFne : F ≠ 0 := mul_ne_zero hP hQne
  let R : ℝ[X] := ∏ r ∈ F.roots.toFinset, (X - C r) ^ (F.rootMultiplicity r)
  obtain ⟨G, hFG⟩ : R ∣ F := Finset.prod_dvd_of_coprime
    (fun r _ s _ hrs ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit).pow)
    fun r _ ↦ pow_rootMultiplicity_dvd F r
  have hGne : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hFne)
  have hG_noroots : ∀ x : ℝ, G.eval x ≠ 0 := fun x hx ↦ by
    have hxF : x ∈ F.roots.toFinset := Multiset.mem_toFinset.mpr
      ((mem_roots hFne).mpr (by rw [IsRoot.def, hFG, eval_mul, hx, mul_zero]))
    have hRm : F.rootMultiplicity x ≤ R.rootMultiplicity x :=
      (le_rootMultiplicity_iff (left_ne_zero_of_mul (hFG ▸ hFne))).mpr
        (Finset.dvd_prod_of_mem (fun r ↦ (X - C r) ^ F.rootMultiplicity r) hxF)
    have hGm : 1 ≤ G.rootMultiplicity x :=
      Nat.one_le_iff_ne_zero.mpr ((rootMultiplicity_pos hGne).mpr hx).ne'
    have hadd : F.rootMultiplicity x = R.rootMultiplicity x + G.rootMultiplicity x := by
      rw [hFG, rootMultiplicity_mul (hFG ▸ hFne)]
    omega
  have hR_nonneg : ∀ x : ℝ, 0 ≤ R.eval x := fun x ↦ by
    rw [eval_prod]
    refine Finset.prod_nonneg fun r _ ↦ ?_
    rcases heven r with ⟨k, hk⟩
    rw [eval_pow, hk, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hG_sign : (∀ x : ℝ, 0 < G.eval x) ∨ (∀ x : ℝ, G.eval x < 0) := by
    rcases lt_or_gt_of_ne (hG_noroots 0) with hneg | hpos
    · right; intro x; by_contra hge; push Not at hge
      have hgt : 0 < G.eval x := lt_of_le_of_ne hge (hG_noroots x).symm
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x G.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hG_noroots c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 G.continuous.continuousOn ⟨hneg.le, hgt.le⟩
        exact hG_noroots c hc
    · left; intro x; by_contra hle; push Not at hle
      have hlt : G.eval x < 0 := lt_of_le_of_ne hle (hG_noroots x)
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x G.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hG_noroots c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 G.continuous.continuousOn ⟨hlt.le, hpos.le⟩
        exact hG_noroots c hc
  rcases hG_sign with hGpos | hGneg
  · left; intro x
    rw [← eval_mul, show P * Q = F from rfl, hFG, eval_mul]
    exact mul_nonneg (hR_nonneg x) (hGpos x).le
  · right; intro x
    rw [← eval_mul, show P * Q = F from rfl, hFG, eval_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hR_nonneg x) (hGneg x).le

/-- **Real splitting and simple roots** for an orthogonal polynomial with respect to a
nonnegative integrable weight `w` on `s : Set ℝ` satisfying `0 < ∫ x in s, w x`: if
`P.natDegree = n` and `P` is orthogonal to every polynomial of degree `< n`, then `P` splits
completely over `ℝ` and all of its roots are simple (`P.roots.Nodup`). -/
theorem splits_and_nodup_of_continuous_orthogonal {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → ∫ x in s, P.eval x * Q.eval x * w x = 0) :
    P.Splits ∧ P.roots.Nodup := by
  classical
  by_cases hP0 : P = 0
  · subst hP0; exact ⟨Splits.zero, by simp⟩
  let S : Finset ℝ := P.roots.toFinset.filter (fun r ↦ Odd (P.rootMultiplicity r))
  let Q : ℝ[X] := ∏ r ∈ S, (X - C r)
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ X_sub_C_ne_zero r
  have hQdeg : Q.natDegree = S.card := by
    rw [natDegree_prod _ _ (fun r _ ↦ X_sub_C_ne_zero r)]; simp
  have hS_le : S.card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' P))
  have hS_eq : S.card = n := by
    by_contra hne
    have hlt : Q.degree < n := by
      rw [degree_eq_natDegree hQne, hQdeg]; exact_mod_cast lt_of_le_of_ne hS_le hne
    have hzero : ∫ x in s, P.eval x * Q.eval x * w x = 0 := horth Q hlt
    rcases eval_sign_of_factor_odd_roots hP0 with hpos | hneg
    · have hpos' := integral_mul_pos_of_integral_pos hw_nonneg hInt hw_pos
        (mul_ne_zero hP0 hQne) fun t _ ↦ by rw [eval_mul]; exact hpos t
      have heq : (fun x ↦ (P * Q).eval x * w x) = fun x ↦ P.eval x * Q.eval x * w x := by
        ext x; simp only [eval_mul]
      rw [heq, hzero] at hpos'
      exact lt_irrefl 0 hpos'
    · have hpos' := integral_mul_pos_of_integral_pos hw_nonneg hInt hw_pos
        (neg_ne_zero.mpr (mul_ne_zero hP0 hQne))
        fun t _ ↦ by rw [eval_neg, eval_mul]; linarith [hneg t]
      have heq : (fun x ↦ (-(P * Q)).eval x * w x) =
          fun x ↦ -(P.eval x * Q.eval x * w x) := by
        ext x; simp only [eval_neg, eval_mul]; ring
      rw [heq, MeasureTheory.integral_neg, hzero, neg_zero] at hpos'
      exact lt_irrefl 0 hpos'
  have hcard_fin : P.roots.toFinset.card = n :=
    le_antisymm ((Multiset.toFinset_card_le _).trans (hdeg ▸ card_roots' P))
      (hS_eq ▸ Finset.card_le_card (Finset.filter_subset _ _))
  have hcard_roots : P.roots.card = n :=
    le_antisymm (hdeg ▸ card_roots' P) (hcard_fin ▸ Multiset.toFinset_card_le _)
  exact ⟨splits_iff_card_roots.mpr (hcard_roots.trans hdeg.symm),
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)⟩

/-- **Lower support localization**: if `s ⊆ Set.Ici a` and `w ≥ 0` on `s` with `0 < ∫_s w`, then
every root of a degree-`n` orthogonal polynomial satisfies `a < r`. -/
theorem roots_mem_Ioi_of_continuous_orthogonal {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) {a : ℝ} (hsupp : s ⊆ Set.Ici a)
    {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → ∫ x in s, P.eval x * Q.eval x * w x = 0)
    {r : ℝ} (hr : r ∈ P.roots) : a < r := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_roots hr
  obtain ⟨Q, hPQ⟩ : (X - C r) ∣ P := dvd_iff_isRoot.mpr ((mem_roots hP0).mp hr)
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
  have hQdeg : Q.degree < n := by
    have hnat : P.natDegree = (X - C r).natDegree + Q.natDegree := by
      rw [hPQ, natDegree_mul (X_sub_C_ne_zero r) hQ0]
    rw [natDegree_X_sub_C, hdeg] at hnat
    rw [degree_eq_natDegree hQ0]; exact_mod_cast (by omega : Q.natDegree < n)
  have horthQ : ∫ x in s, P.eval x * Q.eval x * w x = 0 := horth Q hQdeg
  have hPQ_eq : P * Q = (X - C r) * Q ^ 2 := by rw [hPQ]; ring
  have hne_prod : (X - C r) * Q ^ 2 ≠ 0 := mul_ne_zero (X_sub_C_ne_zero r) (pow_ne_zero 2 hQ0)
  by_contra hle; push Not at hle
  have hpos := integral_mul_pos_of_integral_pos hw_nonneg hInt hw_pos hne_prod fun x hx ↦ by
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
    exact mul_nonneg (sub_nonneg.mpr (le_trans hle (hsupp hx))) (sq_nonneg _)
  have heq : (fun x ↦ ((X - C r) * Q ^ 2).eval x * w x) =
      fun x ↦ P.eval x * Q.eval x * w x := by
    ext x; rw [← hPQ_eq, eval_mul]
  rw [heq, horthQ] at hpos
  exact lt_irrefl 0 hpos

/-- **Upper support localization**: if `s ⊆ Set.Iic b` and `w ≥ 0` on `s` with `0 < ∫_s w`, then
every root of a degree-`n` orthogonal polynomial satisfies `r < b`. -/
theorem roots_mem_Iio_of_continuous_orthogonal {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) {b : ℝ} (hsupp : s ⊆ Set.Iic b)
    {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → ∫ x in s, P.eval x * Q.eval x * w x = 0)
    {r : ℝ} (hr : r ∈ P.roots) : r < b := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_roots hr
  obtain ⟨Q, hPQ⟩ : (X - C r) ∣ P := dvd_iff_isRoot.mpr ((mem_roots hP0).mp hr)
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
  have hQdeg : Q.degree < n := by
    have hnat : P.natDegree = (X - C r).natDegree + Q.natDegree := by
      rw [hPQ, natDegree_mul (X_sub_C_ne_zero r) hQ0]
    rw [natDegree_X_sub_C, hdeg] at hnat
    rw [degree_eq_natDegree hQ0]; exact_mod_cast (by omega : Q.natDegree < n)
  have horthQ : ∫ x in s, P.eval x * Q.eval x * w x = 0 := horth Q hQdeg
  have hPQ_eq : -(P * Q) = (C r - X) * Q ^ 2 := by rw [hPQ]; ring
  have hne_prod : (C r - X) * Q ^ 2 ≠ 0 :=
    mul_ne_zero (by simpa [neg_sub] using neg_ne_zero.mpr (X_sub_C_ne_zero r)) (pow_ne_zero 2 hQ0)
  by_contra hge; push Not at hge
  have hpos := integral_mul_pos_of_integral_pos hw_nonneg hInt hw_pos hne_prod fun x hx ↦ by
    rw [eval_mul, eval_sub, eval_C, eval_X, eval_pow]
    exact mul_nonneg (sub_nonneg.mpr (le_trans (hsupp hx) hge)) (sq_nonneg _)
  have heq : (fun x ↦ ((C r - X) * Q ^ 2).eval x * w x) =
      fun x ↦ -(P.eval x * Q.eval x * w x) := by
    ext x; rw [← hPQ_eq, eval_neg, eval_mul]; ring
  rw [heq, MeasureTheory.integral_neg, horthQ, neg_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Bounded support localization**: if `s ⊆ Set.Icc a b` and `w ≥ 0` on `s` with `0 < ∫_s w`,
then every root of a degree-`n` orthogonal polynomial lies in `Set.Ioo a b`. -/
theorem roots_mem_Ioo_of_continuous_orthogonal {s : Set ℝ} {w : ℝ → ℝ}
    (hw_nonneg : ∀ x ∈ s, 0 ≤ w x)
    (hInt : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hw_pos : 0 < ∫ x in s, w x) {a b : ℝ} (hsupp : s ⊆ Set.Icc a b)
    {n : ℕ} {P : ℝ[X]} (hdeg : P.natDegree = n)
    (horth : ∀ Q : ℝ[X], Q.degree < n → ∫ x in s, P.eval x * Q.eval x * w x = 0)
    {r : ℝ} (hr : r ∈ P.roots) : r ∈ Set.Ioo a b :=
  ⟨roots_mem_Ioi_of_continuous_orthogonal hw_nonneg hInt hw_pos (fun _ hx ↦ (hsupp hx).1)
      hdeg horth hr,
    roots_mem_Iio_of_continuous_orthogonal hw_nonneg hInt hw_pos (fun _ hx ↦ (hsupp hx).2)
      hdeg horth hr⟩

namespace IsMonicOrthogonalOn

section Roots

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w P h)

include hO

/-- For any monic orthogonal polynomial system `(P, h)` on `s` with respect to `w`, the zeroth
moment `∫ x in s, w x` equals `h 0` and is strictly positive. -/
theorem integral_pos_zero : 0 < ∫ x in s, w x := by
  have h0 := hO.integral_sq_eq 0
  rw [hO.poly_zero_eq_one] at h0
  simp only [eval_one, one_pow, one_mul] at h0
  rw [h0]
  exact hO.normSq_pos 0

/-- Every polynomial `P n` in a nonnegative-weight monic orthogonal polynomial system splits
completely over `ℝ` with simple roots. -/
theorem splits_and_nodup (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    (P n).Splits ∧ (P n).roots.Nodup :=
  splits_and_nodup_of_continuous_orthogonal hw_nonneg hO.integrableOn_pow_mul_weight
    hO.integral_pos_zero (hO.natDegree n) fun Q hQ ↦ by
      have hcomm : (fun x ↦ (P n).eval x * Q.eval x * w x) =
          fun x ↦ Q.eval x * (P n).eval x * w x := by ext x; ring
      rw [hcomm]
      by_cases hQ0 : Q = 0
      · exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
      · rw [degree_eq_natDegree hQ0] at hQ
        exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))

/-- Every polynomial `P n` in a nonnegative-weight monic orthogonal polynomial system has exactly
`n` real roots counted with multiplicity, and `n` distinct roots. -/
theorem card_roots_eq (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    (P n).roots.card = n :=
  (hO.splits_and_nodup hw_nonneg n).1.natDegree_eq_card_roots.symm.trans (hO.natDegree n)

/-- The sorted list of real roots of `P n` has length `n`. -/
theorem roots_sort_length (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (n : ℕ) :
    ((P n).roots.sort (· ≤ ·)).length = n := by
  rw [Multiset.length_sort, hO.card_roots_eq hw_nonneg n]

/-- Strict monotonicity along the sorted root list of `P n`. -/
theorem roots_sort_strictMono (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) (n : ℕ)
    {i j : ℕ} (hi : i < ((P n).roots.sort (· ≤ ·)).length)
    (hj : j < ((P n).roots.sort (· ≤ ·)).length) (hij : i < j) :
    ((P n).roots.sort (· ≤ ·))[i]'hi < ((P n).roots.sort (· ≤ ·))[j]'hj := by
  have hnd : ((P n).roots.sort (· ≤ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact (hO.splits_and_nodup hw_nonneg n).2
  exact lt_of_le_of_ne
    (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort (P n).roots (· ≤ ·)) _ _ hi hj hij)
    fun heq ↦ hij.ne (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨_, hi⟩) (a₂ := ⟨_, hj⟩) heq))

/-- Lower support localization for `IsMonicOrthogonalOn` on `s ⊆ Set.Ici a`. -/
theorem roots_mem_Ioi (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) {a : ℝ} (hsupp : s ⊆ Set.Ici a)
    {n : ℕ} {r : ℝ} (hr : r ∈ (P n).roots) : a < r :=
  roots_mem_Ioi_of_continuous_orthogonal hw_nonneg hO.integrableOn_pow_mul_weight
    hO.integral_pos_zero hsupp (hO.natDegree n) (fun Q hQ ↦ by
      have hcomm : (fun x ↦ (P n).eval x * Q.eval x * w x) =
          fun x ↦ Q.eval x * (P n).eval x * w x := by ext x; ring
      rw [hcomm]
      by_cases hQ0 : Q = 0
      · exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
      · rw [degree_eq_natDegree hQ0] at hQ
        exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))) hr

/-- Upper support localization for `IsMonicOrthogonalOn` on `s ⊆ Set.Iic b`. -/
theorem roots_mem_Iio (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) {b : ℝ} (hsupp : s ⊆ Set.Iic b)
    {n : ℕ} {r : ℝ} (hr : r ∈ (P n).roots) : r < b :=
  roots_mem_Iio_of_continuous_orthogonal hw_nonneg hO.integrableOn_pow_mul_weight
    hO.integral_pos_zero hsupp (hO.natDegree n) (fun Q hQ ↦ by
      have hcomm : (fun x ↦ (P n).eval x * Q.eval x * w x) =
          fun x ↦ Q.eval x * (P n).eval x * w x := by ext x; ring
      rw [hcomm]
      by_cases hQ0 : Q = 0
      · exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inl hQ0)
      · rw [degree_eq_natDegree hQ0] at hQ
        exact hO.integral_eval_mul_eq_zero_of_natDegree_lt (Or.inr (WithBot.coe_lt_coe.mp hQ))) hr

/-- Bounded support localization for `IsMonicOrthogonalOn` on `s ⊆ Set.Icc a b`. -/
theorem roots_mem_Ioo (hw_nonneg : ∀ x ∈ s, 0 ≤ w x) {a b : ℝ} (hsupp : s ⊆ Set.Icc a b)
    {n : ℕ} {r : ℝ} (hr : r ∈ (P n).roots) : r ∈ Set.Ioo a b :=
  ⟨hO.roots_mem_Ioi hw_nonneg (fun _ hx ↦ (hsupp hx).1) hr,
    hO.roots_mem_Iio hw_nonneg (fun _ hx ↦ (hsupp hx).2) hr⟩

end Roots

end IsMonicOrthogonalOn

end ContinuousRoots

end Polynomial

end
