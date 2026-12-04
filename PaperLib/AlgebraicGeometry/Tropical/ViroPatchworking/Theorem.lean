module

public import PaperLib.AlgebraicGeometry.Tropical.ViroPatchworking.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate Binomial Viro Patchworking Theorem

Analytic perturbation, vertex dominance, and root-bijection theorems for univariate real-exponent
Viro polynomial families whose lower-hull facial subpolynomials are binomials:

1. **Local root continuation and vertex dominance**: quantitative remainder bounds on compact
   intervals, unique non-degenerate root lifting near each facial positive root, and corner
   monomial dominance eliminating positive roots outside rescaled facial windows.
2. **Univariate binomial Viro patchworking theorem**:
   `AlgebraicGeometry.ViroSubdivision.exists_nondegPosRootEquiv_of_hasBinomialFacials` and
   opposite-sign root-count corollaries
   `exists_nondegPosRootEquiv_fin_of_hasOppositeSignBinomialFacials`,
   `exists_ncard_nondegPosRoots_eq_of_hasOppositeSignBinomialFacials`, and
   `exists_ncard_posRoots_eq_of_hasOppositeSignBinomialFacials`.

## Main declarations

- `ViroSubdivision.exists_nondegPosRootEquiv_of_hasBinomialFacials`
- `ViroSubdivision.exists_nondegPosRootEquiv_fin_of_hasOppositeSignBinomialFacials`
- `ViroSubdivision.exists_ncard_nondegPosRoots_eq_of_hasOppositeSignBinomialFacials`
- `ViroSubdivision.exists_ncard_posRoots_eq_of_hasOppositeSignBinomialFacials`
-/

@[expose] public section

open scoped Polynomial

namespace AlgebraicGeometry

namespace ViroSubdivision

/-! ### Univariate Binomial Viro Patchworking Theorem -/

section Patchworking

variable {l : ℕ}

private lemma exists_inf_finset_pos {α : Type*} (s : Finset α) (f : ∀ a ∈ s, ℝ)
    (hf : ∀ a ha, 0 < f a ha) : ∃ t₀ > 0, ∀ a ha, t₀ ≤ f a ha := by
  by_cases hs : s = ∅
  · subst hs; exact ⟨1, zero_lt_one, fun a ha ↦ (Finset.notMem_empty a ha).elim⟩
  · have hne : s.attach.Nonempty := by
      rcases Finset.nonempty_iff_ne_empty.mpr hs with ⟨a, ha⟩
      exact ⟨⟨a, ha⟩, Finset.mem_attach _ _⟩
    exact ⟨s.attach.inf' hne (fun x ↦ f x.1 x.2),
      (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hf x.1 x.2,
      fun a ha ↦ Finset.inf'_le _ (Finset.mem_attach _ ⟨a, ha⟩)⟩

private lemma exists_rpow_lt_of_pos {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀, t ^ γ < c := by
  refine ⟨c ^ ((1 : ℝ) / γ), Real.rpow_pos_of_pos hc _, fun t ht ↦ ?_⟩
  have h1 := Real.rpow_lt_rpow ht.1.le ht.2 hγ
  rwa [← Real.rpow_mul hc.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at h1

private lemma binomial_facial_root_unique {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (hBin : S.HasBinomialFacials f) (i : Fin l) {u v : ℝ}
    (hu : IsNondegPosRoot (S.facialPoly f i) u) (hv : IsNondegPosRoot (S.facialPoly f i) v) :
    u = v := by
  have hneg : f.coeff (S.p i.castSucc, S.h i.castSucc) *
      f.coeff (S.p i.succ, S.h i.succ) < 0 := by
    rcases lt_trichotomy
        (f.coeff (S.p i.castSucc, S.h i.castSucc) * f.coeff (S.p i.succ, S.h i.succ)) 0 with
      h | h | h
    · exact h
    · exact (mul_ne_zero (hS.vertex_coeff_ne_zero i.castSucc)
        (hS.vertex_coeff_ne_zero i.succ) h).elim
    · exact (not_posRoot_of_sameSign_binomial h hu.1 (by rw [← hBin i]; exact hu.2.1)).elim
  obtain ⟨w, _, hw⟩ :=
    existsUnique_posRoot_of_oppositeSign_binomial (hS.1.p_castSucc_lt_succ i) hneg
  exact (hw u ⟨hu.1, by rw [← hBin i]; exact hu.2.1⟩).trans
    (hw v ⟨hv.1, by rw [← hBin i]; exact hv.2.1⟩).symm

private lemma exists_bound_remainder_on_Icc {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (i : Fin l) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ ε > 0, ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀, ∀ y ∈ Set.Icc a b,
      |S.remainderEval f i y t| < ε ∧ |S.remainderDerivEval f i y t| < ε := by
  classical
  intro ε hε
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  let remSet := f.coeff.support.filter (fun pq ↦
    ¬ (S.p i.castSucc ≤ pq.1 ∧ pq.1 ≤ S.p i.succ ∧ pq.2 = S.edgeHeight i pq.1))
  have hterm : ∀ pq ∈ remSet,
      ∃ t_pq > 0, ∀ t ∈ Set.Ioo 0 t_pq, ∀ y ∈ Set.Icc a b,
        |f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * y ^ pq.1| < ε / ((remSet.card : ℝ) + 1) ∧
          |f.coeff pq * t ^ (pq.2 - S.edgeHeight i pq.1) * (pq.1 : ℝ) * y ^ (pq.1 - 1)| <
            ε / ((remSet.card : ℝ) + 1) := by
    intro pq hpq
    have hgap := hS.strict_gap_of_not_on_edge i (Finset.mem_filter.mp hpq).1
      (Finset.mem_filter.mp hpq).2
    let B : ℝ := (|f.coeff pq| + 1) * (b ^ pq.1 + (pq.1 : ℝ) * b ^ (pq.1 - 1) + 1)
    have hB_pos : 0 < B := by positivity
    obtain ⟨t_pq, ht_pq_pos, ht_pq_spec⟩ :=
      exists_rpow_lt_of_pos hgap (show 0 < ε / (((remSet.card : ℝ) + 1) * B) by positivity)
    refine ⟨t_pq, ht_pq_pos, fun t ht y hy ↦ ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    have htr_pos : 0 < t ^ (pq.2 - S.edgeHeight i pq.1) := Real.rpow_pos_of_pos ht.1 _
    have hlt2 : t ^ (pq.2 - S.edgeHeight i pq.1) * B < ε / ((remSet.card : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_right (ht_pq_spec t ht) hB_pos
      rwa [div_mul_eq_div_div, div_mul_cancel₀ _ hB_pos.ne'] at this
    have hM1 : |f.coeff pq| * y ^ pq.1 < B := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_pos.le hy.2 pq.1)
        (abs_nonneg (f.coeff pq))
      dsimp [B]; nlinarith [abs_nonneg (f.coeff pq), pow_nonneg hb_pos.le pq.1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) pq.1) (pow_nonneg hb_pos.le (pq.1 - 1))]
    have hM2 : |f.coeff pq| * (pq.1 : ℝ) * y ^ (pq.1 - 1) < B := by
      have : |f.coeff pq| * (pq.1 : ℝ) * y ^ (pq.1 - 1) ≤
          |f.coeff pq| * ((pq.1 : ℝ) * b ^ (pq.1 - 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hy_pos.le hy.2 (pq.1 - 1)) (Nat.cast_nonneg _)) (abs_nonneg _)
      dsimp [B]; nlinarith [abs_nonneg (f.coeff pq), pow_nonneg hb_pos.le pq.1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) pq.1) (pow_nonneg hb_pos.le (pq.1 - 1))]
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos htr_pos, abs_of_pos (pow_pos hy_pos _)]; nlinarith
    · rw [abs_mul, abs_mul, abs_mul, abs_of_pos htr_pos,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) pq.1), abs_of_pos (pow_pos hy_pos _)]
      nlinarith
  choose t_pq ht_pq_pos ht_pq_bound using hterm
  obtain ⟨t₁, ht₁_pos, ht₁_le⟩ := exists_inf_finset_pos remSet t_pq ht_pq_pos
  refine ⟨t₁, ht₁_pos, fun t ht y hy ↦ ?_⟩
  have hsum_lt : ∀ g : ℕ × ℝ → ℝ, (∀ pq ∈ remSet, |g pq| < ε / ((remSet.card : ℝ) + 1)) →
      |∑ pq ∈ remSet, g pq| < ε := fun g hg ↦ by
    have h1 := (Finset.abs_sum_le_sum_abs g remSet).trans
      (Finset.sum_le_sum fun pq hpq ↦ (hg pq hpq).le)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (remSet.card : ℝ) * (ε / ((remSet.card : ℝ) + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (remSet.card : ℝ) + 1)]; nlinarith
    linarith
  rw [remainderEval_def, remainderDerivEval_def]
  exact ⟨by convert hsum_lt _ fun pq hpq ↦
      (ht_pq_bound pq hpq t ⟨ht.1, lt_of_lt_of_le ht.2 (ht₁_le pq hpq)⟩ y hy).1,
    by convert hsum_lt _ fun pq hpq ↦
      (ht_pq_bound pq hpq t ⟨ht.1, lt_of_lt_of_le ht.2 (ht₁_le pq hpq)⟩ y hy).2⟩

private lemma exists_unique_root_near_facial_root {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (i : Fin l) {r : ℝ} (hr : IsNondegPosRoot (S.facialPoly f i) r) :
    ∃ δ > 0, δ < r ∧ ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      (∃! y, y ∈ Set.Icc (r - δ) (r + δ) ∧ (viroPoly f t).eval (y * t ^ (-S.slope i)) = 0) ∧
      (∀ y ∈ Set.Icc (r - δ) (r + δ),
        (Polynomial.derivative (viroPoly f t)).eval (y * t ^ (-S.slope i)) ≠ 0) := by
  let P := S.facialPoly f i
  have hd_ne : (Polynomial.derivative P).eval r ≠ 0 := hr.2.2
  have hεd : 0 < |(Polynomial.derivative P).eval r| / 2 := div_pos (abs_pos.mpr hd_ne) two_pos
  obtain ⟨δ', hδ'_pos, hδ'_spec⟩ :=
    Metric.continuousAt_iff.mp P.derivative.continuous.continuousAt _ hεd
  let δ : ℝ := min (r / 2) (δ' / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr.1) (half_pos hδ'_pos)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr.1)
  have hderiv_near : ∀ y ∈ Set.Icc (r - δ) (r + δ),
      |(Polynomial.derivative P).eval y - (Polynomial.derivative P).eval r| <
        |(Polynomial.derivative P).eval r| / 2 := fun y hy ↦ by
    have hle : δ ≤ δ' / 2 := min_le_right _ _
    simpa [Real.dist_eq] using
      hδ'_spec (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hderiv_sign : ∀ y ∈ Set.Icc (r - δ) (r + δ),
      (0 < (Polynomial.derivative P).eval r →
          |(Polynomial.derivative P).eval r| / 2 < (Polynomial.derivative P).eval y) ∧
      ((Polynomial.derivative P).eval r < 0 →
          (Polynomial.derivative P).eval y < -(|(Polynomial.derivative P).eval r| / 2)) :=
    fun y hy ↦ let h := abs_lt.mp (hderiv_near y hy)
      ⟨fun hp ↦ by rw [abs_of_pos hp] at h ⊢; linarith,
        fun hn ↦ by rw [abs_of_neg hn] at h ⊢; linarith⟩
  have hP_end : 0 < |P.eval (r - δ)| ∧ 0 < |P.eval (r + δ)| ∧
      P.eval (r - δ) * P.eval (r + δ) < 0 := by
    have hr_m : r ∈ Set.Icc (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
    have hl_m : r - δ ∈ Set.Icc (r - δ) (r + δ) := ⟨le_rfl, by linarith⟩
    have hu_m : r + δ ∈ Set.Icc (r - δ) (r + δ) := ⟨by linarith, le_rfl⟩
    rcases lt_or_gt_of_ne hd_ne with hneg | hpos
    · have ha : StrictAntiOn (fun y ↦ P.eval y) (Set.Icc (r - δ) (r + δ)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _) P.continuous.continuousOn fun x hx ↦ by
          rw [P.deriv]; linarith [(hderiv_sign x (interior_subset hx)).2 hneg]
      have hl : 0 < P.eval (r - δ) := hr.2.1 ▸ ha hl_m hr_m (by linarith)
      have hu : P.eval (r + δ) < 0 := hr.2.1 ▸ ha hr_m hu_m (by linarith)
      exact ⟨abs_pos.mpr hl.ne', abs_pos.mpr hu.ne, mul_neg_of_pos_of_neg hl hu⟩
    · have hm : StrictMonoOn (fun y ↦ P.eval y) (Set.Icc (r - δ) (r + δ)) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _) P.continuous.continuousOn fun x hx ↦ by
          rw [P.deriv]; linarith [(hderiv_sign x (interior_subset hx)).1 hpos]
      have hl : P.eval (r - δ) < 0 := hr.2.1 ▸ hm hl_m hr_m (by linarith)
      have hu : 0 < P.eval (r + δ) := hr.2.1 ▸ hm hr_m hu_m (by linarith)
      exact ⟨abs_pos.mpr hl.ne, abs_pos.mpr hu.ne', mul_neg_of_neg_of_pos hl hu⟩
  let ε : ℝ := min (min |P.eval (r - δ)| |P.eval (r + δ)|) (|(Polynomial.derivative P).eval r| / 2)
  obtain ⟨t₀, ht₀_pos, ht₀_bound⟩ := exists_bound_remainder_on_Icc hS i (sub_pos.mpr hδ_lt_r)
    (by linarith : r - δ ≤ r + δ) ε (lt_min (lt_min hP_end.1 hP_end.2.1) hεd)
  refine ⟨δ, hδ_pos, hδ_lt_r, t₀, ht₀_pos, fun t ht ↦ ?_⟩
  let F : ℝ → ℝ := fun y ↦ (viroPoly f t).eval (y * t ^ (-S.slope i)) / t ^ S.intercept i
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      ((Polynomial.derivative P).eval y + S.remainderDerivEval f i y t) y := fun y ↦ by
    have h1 : HasDerivAt (fun z ↦ z * t ^ (-S.slope i)) (t ^ (-S.slope i)) y := by
      simpa using (hasDerivAt_id y).mul_const (t ^ (-S.slope i))
    have h2 : HasDerivAt (fun z ↦ (viroPoly f t).eval (z * t ^ (-S.slope i)))
        ((Polynomial.derivative (viroPoly f t)).eval (y * t ^ (-S.slope i)) * t ^ (-S.slope i))
        y := by
      simpa [Function.comp_def] using ((viroPoly f t).hasDerivAt (y * t ^ (-S.slope i))).comp y h1
    have h3 := h2.div_const (t ^ S.intercept i); rwa [S.viroRescaling_deriv_eq f i ht.1 y] at h3
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun y ↦ (hF_deriv y).continuousAt
  have hF_zero_iff : ∀ y : ℝ, F y = 0 ↔ (viroPoly f t).eval (y * t ^ (-S.slope i)) = 0 := fun y ↦ by
    simp [F, div_eq_zero_iff, (Real.rpow_pos_of_pos ht.1 _).ne']
  have hderiv_nondeg : ∀ y ∈ Set.Icc (r - δ) (r + δ),
      (Polynomial.derivative (viroPoly f t)).eval (y * t ^ (-S.slope i)) ≠ 0 := fun y hy hd0 ↦ by
    have h1 := abs_sub_abs_le_abs_sub ((Polynomial.derivative P).eval r)
      ((Polynomial.derivative P).eval y)
    have h2 := hderiv_near y hy; rw [abs_sub_comm] at h2
    have h3 : |S.remainderDerivEval f i y t| < |(Polynomial.derivative P).eval r| / 2 :=
      lt_of_lt_of_le (ht₀_bound t ht y hy).2 (min_le_right _ _)
    have h0 := S.viroRescaling_deriv_eq f i ht.1 y; rw [hd0, zero_mul, zero_div] at h0
    have : |(Polynomial.derivative P).eval y| = |S.remainderDerivEval f i y t| := by
      rw [show (Polynomial.derivative P).eval y = -S.remainderDerivEval f i y t by linarith,
        abs_neg]
    linarith
  have hF_mono_or_anti :
      StrictMonoOn F (Set.Icc (r - δ) (r + δ)) ∨ StrictAntiOn F (Set.Icc (r - δ) (r + δ)) := by
    rcases lt_or_gt_of_ne hd_ne with hneg | hpos
    · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hF_cont.continuousOn fun x hx ↦ by
        rw [(hF_deriv x).deriv]; have hx' := interior_subset hx
        linarith [(hderiv_sign x hx').2 hneg,
          abs_lt.mp (lt_of_lt_of_le (ht₀_bound t ht x hx').2 (min_le_right _ _))])
    · exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont.continuousOn fun x hx ↦ by
        rw [(hF_deriv x).deriv]; have hx' := interior_subset hx
        linarith [(hderiv_sign x hx').1 hpos,
          abs_lt.mp (lt_of_lt_of_le (ht₀_bound t ht x hx').2 (min_le_right _ _))])
  have hF_sign : ∀ z ∈ Set.Icc (r - δ) (r + δ), |S.remainderEval f i z t| < |P.eval z| →
      (P.eval z < 0 → F z < 0) ∧ (0 < P.eval z → 0 < F z) := fun z _ hrem ↦ by
    rw [show F z = P.eval z + S.remainderEval f i z t from S.viroRescaling_eq f i ht.1 z]
    have h := abs_lt.mp hrem
    exact ⟨fun hlt ↦ by rw [abs_of_neg hlt] at h; linarith,
      fun hgt ↦ by rw [abs_of_pos hgt] at h; linarith⟩
  have hFl_s := hF_sign (r - δ) ⟨le_rfl, by linarith⟩
    (lt_of_lt_of_le (ht₀_bound t ht (r - δ) ⟨le_rfl, by linarith⟩).1
      (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hFu_s := hF_sign (r + δ) ⟨by linarith, le_rfl⟩
    (lt_of_lt_of_le (ht₀_bound t ht (r + δ) ⟨by linarith, le_rfl⟩).1
      (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨y₀, hy₀_mem, hy₀_zero⟩ : ∃ y ∈ Set.Icc (r - δ) (r + δ), F y = 0 :=
    (mul_neg_iff.mp hP_end.2.2).elim
      (fun ⟨hl, hu⟩ ↦ intermediate_value_Icc' (by linarith) hF_cont.continuousOn
        ⟨(hFu_s.1 hu).le, (hFl_s.2 hl).le⟩)
      (fun ⟨hl, hu⟩ ↦ intermediate_value_Icc (by linarith) hF_cont.continuousOn
        ⟨(hFl_s.1 hl).le, (hFu_s.2 hu).le⟩)
  exact ⟨⟨y₀, ⟨hy₀_mem, (hF_zero_iff y₀).mp hy₀_zero⟩, fun y ⟨hy_mem, hy_eval⟩ ↦
    hF_mono_or_anti.elim
      (fun hm ↦ hm.injOn hy_mem hy₀_mem (((hF_zero_iff y).mpr hy_eval).trans hy₀_zero.symm))
      (fun ha ↦ ha.injOn hy_mem hy₀_mem (((hF_zero_iff y).mpr hy_eval).trans hy₀_zero.symm))⟩,
    hderiv_nondeg⟩

private lemma rpow_term_ratio_le_inv {p₁ p₂ : ℕ} {q₁ q₂ sl t x A : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (hx : 0 < x) (hA : 1 ≤ A) (hedge : q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)) ≤ q₁)
    (hdir : (p₁ < p₂ ∧ A ≤ x * t ^ sl) ∨ (p₂ < p₁ ∧ x * t ^ sl ≤ A⁻¹)) :
    t ^ q₁ * x ^ p₁ ≤ A⁻¹ * (t ^ q₂ * x ^ p₂) := by
  have hA_pos : 0 < A := by linarith
  have hxt_pos : 0 < x * t ^ sl := mul_pos hx (Real.rpow_pos_of_pos ht.1 _)
  rw [← div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos ht.1 _) (pow_pos hx _))]
  have ht1 : t ^ (q₁ - (q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)))) ≤ 1 :=
    Real.rpow_le_one ht.1.le ht.2.le (by linarith)
  have hth_ne : t ^ q₂ ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
  rcases hdir with ⟨hp_lt, hxA⟩ | ⟨hp_gt, hxA⟩
  · let d : ℕ := p₂ - p₁
    have h1 : t ^ q₁ / t ^ q₂ =
        t ^ (q₁ - (q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)))) * t ^ (-(sl * (d : ℝ))) := by
      rw [← Real.rpow_sub ht.1, ← Real.rpow_add ht.1]; congr 1; rw [Nat.cast_sub hp_lt.le]; ring
    have hratio : t ^ q₁ * x ^ p₁ / (t ^ q₂ * x ^ p₂) =
        t ^ (q₁ - (q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)))) * ((x * t ^ sl) ^ d)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ sl), ← Real.rpow_mul ht.1.le, mul_inv,
        ← Real.rpow_neg ht.1.le, show x ^ p₂ = x ^ p₁ * x ^ d by rw [← pow_add]; congr 1; omega]
      have := (pow_pos hx p₁).ne'; have := (pow_pos hx d).ne'
      calc
        t ^ q₁ * x ^ p₁ / (t ^ q₂ * (x ^ p₁ * x ^ d)) = (t ^ q₁ / t ^ q₂) * (x ^ d)⁻¹ := by
          field_simp
        _ = _ := by rw [h1]; ring
    rw [hratio]
    have hinv : ((x * t ^ sl) ^ d)⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos
      (le_trans (le_self_pow₀ hA (by omega)) (pow_le_pow_left₀ hA_pos.le hxA d))
    nlinarith [inv_nonneg.mpr (pow_nonneg hxt_pos.le d)]
  · let d : ℕ := p₁ - p₂
    have h1 : t ^ q₁ / t ^ q₂ =
        t ^ (q₁ - (q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)))) * t ^ (sl * (d : ℝ)) := by
      rw [← Real.rpow_sub ht.1, ← Real.rpow_add ht.1]; congr 1; rw [Nat.cast_sub hp_gt.le]; ring
    have hratio : t ^ q₁ * x ^ p₁ / (t ^ q₂ * x ^ p₂) =
        t ^ (q₁ - (q₂ + sl * ((p₁ : ℝ) - (p₂ : ℝ)))) * (x * t ^ sl) ^ d := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ sl), ← Real.rpow_mul ht.1.le,
        show x ^ p₁ = x ^ p₂ * x ^ d by rw [← pow_add]; congr 1; omega]
      have := (pow_pos hx p₂).ne'
      calc
        t ^ q₁ * (x ^ p₂ * x ^ d) / (t ^ q₂ * x ^ p₂) = (t ^ q₁ / t ^ q₂) * x ^ d := by field_simp
        _ = _ := by rw [h1]; ring
    rw [hratio]
    have hpow_le : (x * t ^ sl) ^ d ≤ A⁻¹ := (pow_le_pow_left₀ hxt_pos.le hxA d).trans
      (pow_le_of_le_one (inv_nonneg.mpr hA_pos.le) (inv_le_one_of_one_le₀ hA) (by omega))
    nlinarith [pow_nonneg hxt_pos.le d]

private lemma exists_vertex_dominance {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) :
    ∃ A ≥ (2 : ℝ), ∃ t_v > 0, ∀ t ∈ Set.Ioo 0 t_v, ∀ (k : Fin (l + 1)), ∀ x > 0,
      (∀ i : Fin l, i.succ = k → A ≤ x * t ^ S.slope i) →
      (∀ i : Fin l, i.castSucc = k → x * t ^ S.slope i ≤ A⁻¹) →
      (viroPoly f t).eval x ≠ 0 := by
  classical
  let cmin : ℝ := (Finset.univ : Finset (Fin (l + 1))).inf' Finset.univ_nonempty
    (fun k ↦ |f.coeff (S.p k, S.h k)|)
  have hcmin_pos : 0 < cmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ abs_pos.mpr (hS.vertex_coeff_ne_zero k)
  let cmax : ℝ := ∑ pq ∈ f.coeff.support, |f.coeff pq|
  have hcmax_nn : 0 ≤ cmax := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C : ℝ := max (1 / cmin) (cmax + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC_vert : ∀ k : Fin (l + 1), 1 / C ≤ |f.coeff (S.p k, S.h k)| := fun k ↦
    le_trans (div_le_iff₀ hC_pos |>.mpr <| by
      have := mul_le_mul_of_nonneg_left (le_max_left (1 / cmin) (cmax + 1)) hcmin_pos.le
      rwa [mul_one_div_cancel hcmin_pos.ne'] at this) (Finset.inf'_le _ (Finset.mem_univ k))
  have hC_supp : ∀ pq ∈ f.coeff.support, |f.coeff pq| ≤ C := fun pq hpq ↦
    le_trans (by linarith [Finset.single_le_sum (fun x _ ↦ abs_nonneg (f.coeff x)) hpq])
      (le_max_right _ _)
  let N : ℝ := (f.coeff.support.card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let A : ℝ := max 2 (4 * N * C ^ 2)
  have hA_ge : 2 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith
  have hCA_inv : ∀ k : Fin (l + 1), C * A⁻¹ < |f.coeff (S.p k, S.h k)| / N := fun k ↦
    lt_of_lt_of_le (by
      rw [mul_inv_lt_iff₀ hA_pos, div_div, one_div_mul_eq_div, lt_div_iff₀ (mul_pos hC_pos hN_pos)]
      have : 0 < 2 * N * C ^ 2 := by positivity
      nlinarith [le_max_right 2 (4 * N * C ^ 2)])
      (div_le_div_of_nonneg_right (hC_vert k) hN_pos.le)
  have hdom_k : ∀ k : Fin (l + 1), ∃ t_k > 0, ∀ t ∈ Set.Ioo 0 t_k, ∀ x > 0,
      (∀ i : Fin l, i.succ = k → A ≤ x * t ^ S.slope i) →
      (∀ i : Fin l, i.castSucc = k → x * t ^ S.slope i ≤ A⁻¹) → (viroPoly f t).eval x ≠ 0 := by
    intro k
    let S_er := f.coeff.support.erase (S.p k, S.h k)
    have hterm : ∀ pq ∈ S_er, ∃ t_pq > 0, ∀ t ∈ Set.Ioo 0 t_pq, ∀ x > 0,
        (∀ i : Fin l, i.succ = k → A ≤ x * t ^ S.slope i) →
        (∀ i : Fin l, i.castSucc = k → x * t ^ S.slope i ≤ A⁻¹) →
        |f.coeff pq * t ^ pq.2 * x ^ pq.1| <
          |f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| / N := by
      intro pq hpq
      have hmem := Finset.mem_of_mem_erase hpq
      have hne := Finset.ne_of_mem_erase hpq
      have hstep : ∀ {t x : ℝ} (ht : 0 < t) (hx : 0 < x),
          t ^ pq.2 * x ^ pq.1 ≤ A⁻¹ * (t ^ S.h k * x ^ S.p k) →
          |f.coeff pq * t ^ pq.2 * x ^ pq.1| <
            |f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| / N := fun {t x} ht hx hnum ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht pq.2),
          abs_of_pos (pow_pos hx pq.1), abs_of_pos (Real.rpow_pos_of_pos ht (S.h k)),
          abs_of_pos (pow_pos hx (S.p k))]
        have := mul_le_mul (hC_supp pq hmem) hnum
          (mul_nonneg (Real.rpow_nonneg ht.le _) (pow_nonneg hx.le _)) hC_pos.le
        have := mul_lt_mul_of_pos_right (hCA_inv k)
          (mul_pos (Real.rpow_pos_of_pos ht (S.h k)) (pow_pos hx (S.p k)))
        linarith [show |f.coeff pq| * t ^ pq.2 * x ^ pq.1 =
          |f.coeff pq| * (t ^ pq.2 * x ^ pq.1) by ring,
          show C * (A⁻¹ * (t ^ S.h k * x ^ S.p k)) = C * A⁻¹ * (t ^ S.h k * x ^ S.p k) by ring,
          show |f.coeff (S.p k, S.h k)| / N * (t ^ S.h k * x ^ S.p k) =
            |f.coeff (S.p k, S.h k)| * t ^ S.h k * x ^ S.p k / N by ring]
      rcases lt_trichotomy pq.1 (S.p k) with hp_lt | hp_eq | hp_gt
      · have hk_pos : 0 < k.1 := by_contra fun hk0 ↦ not_lt_of_ge (hS.2.1 pq hmem).1
          ((Fin.ext (by change k.1 = 0; omega) : k = 0) ▸ hp_lt)
        let i : Fin l := ⟨k.1 - 1, by omega⟩
        have his : i.succ = k := Fin.ext (by simp [i]; omega)
        have hedge := (hS.2.2.2.1 i pq hmem).1
        rw [edgeHeight_eq_sub_succ (hS.1.p_castSucc_lt_succ i), his] at hedge
        exact ⟨1, zero_lt_one, fun t ht x hx hleft _ ↦ hstep ht.1 hx
          (rpow_term_ratio_le_inv ht hx (by linarith) hedge (Or.inl ⟨hp_lt, hleft i his⟩))⟩
      · have hq_gt : S.h k < pq.2 := lt_of_le_of_ne (by
          rcases Nat.eq_zero_or_pos l with rfl | hl_pos
          · have hk0 : k = 0 := Fin.ext (by omega)
            rw [hk0] at hp_eq ⊢; exact hS.2.2.1 pq.2 (by rwa [← hp_eq])
          · by_cases hk_lt : k.1 < l
            · let i : Fin l := ⟨k.1, hk_lt⟩; have hic : i.castSucc = k := Fin.ext rfl
              have h := (hS.2.2.2.1 i pq hmem).1
              rw [hp_eq, ← hic, edgeHeight_castSucc] at h; rwa [hic] at h
            · let i : Fin l := ⟨l - 1, by omega⟩
              have his : i.succ = k := Fin.ext (by simp [i]; omega)
              have h := (hS.2.2.2.1 i pq hmem).1
              rw [hp_eq, ← his, edgeHeight_succ (hS.1.p_castSucc_lt_succ i)] at h; rwa [his] at h)
          fun hq ↦ hne (Prod.ext hp_eq hq.symm)
        obtain ⟨t_pq, ht_pq_pos, ht_pq_spec⟩ :=
          exists_rpow_lt_of_pos (sub_pos.mpr hq_gt) (inv_pos.mpr hA_pos)
        refine ⟨t_pq, ht_pq_pos, fun t ht x hx _ _ ↦ hstep ht.1 hx ?_⟩
        rw [hp_eq, show t ^ pq.2 = t ^ (pq.2 - S.h k) * t ^ S.h k by
          rw [← Real.rpow_add ht.1, sub_add_cancel], mul_assoc]
        exact mul_le_mul_of_nonneg_right (ht_pq_spec t ht).le
          (mul_nonneg (Real.rpow_nonneg ht.1.le _) (pow_nonneg hx.le _))
      · have hk_lt : k.1 < l := by_contra fun hge ↦ not_lt_of_ge (hS.2.1 pq hmem).2
          ((Fin.ext (by simp; omega) : k = Fin.last l) ▸ hp_gt)
        let i : Fin l := ⟨k.1, hk_lt⟩; have hic : i.castSucc = k := Fin.ext rfl
        have hedge := (hS.2.2.2.1 i pq hmem).1; rw [edgeHeight_eq_sub_castSucc, hic] at hedge
        exact ⟨1, zero_lt_one, fun t ht x hx _ hright ↦ hstep ht.1 hx
          (rpow_term_ratio_le_inv ht hx (by linarith) hedge (Or.inr ⟨hp_gt, hright i hic⟩))⟩
    choose t_pq ht_pq_pos ht_pq_bound using hterm
    obtain ⟨t_k, ht_k_pos, ht_k_le⟩ := exists_inf_finset_pos S_er t_pq ht_pq_pos
    refine ⟨t_k, ht_k_pos, fun t ht x hx hleft hright heval ↦ ?_⟩
    rw [eval_viroPoly, ← Finset.add_sum_erase _ _ (hS.2.2.2.2 k)] at heval
    have hv_pos : 0 < |f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| :=
      abs_pos.mpr (mul_ne_zero (mul_ne_zero (hS.vertex_coeff_ne_zero k)
        (Real.rpow_pos_of_pos ht.1 _).ne') (pow_pos hx _).ne')
    have hcard_lt : (S_er.card : ℝ) < N :=
      lt_of_le_of_lt (Nat.cast_le.mpr Finset.card_erase_le) (by linarith)
    have hdom := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun pq hpq ↦
      (ht_pq_bound pq hpq t ⟨ht.1, lt_of_lt_of_le ht.2 (ht_k_le pq hpq)⟩ x hx hleft hright).le)
    rw [Finset.sum_const, nsmul_eq_mul] at hdom
    have hlt : (S_er.card : ℝ) * (|f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| / N) <
        |f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| := by
      simpa [mul_div_cancel₀ _ hN_pos.ne'] using
        mul_lt_mul_of_pos_right hcard_lt (div_pos hv_pos hN_pos)
    have : |f.coeff (S.p k, S.h k) * t ^ S.h k * x ^ S.p k| =
        |∑ pq ∈ S_er, f.coeff pq * t ^ pq.2 * x ^ pq.1| := by
      rw [eq_neg_of_add_eq_zero_left heval, abs_neg]
    linarith
  choose t_k ht_k_pos ht_k_spec using hdom_k
  let t_v : ℝ := (Finset.univ : Finset (Fin (l + 1))).inf' Finset.univ_nonempty t_k
  exact ⟨A, hA_ge, t_v, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ ht_k_pos k,
    fun t ht k x hx h1 h2 ↦
      ht_k_spec k t ⟨ht.1, lt_of_lt_of_le ht.2 (Finset.inf'_le _ (Finset.mem_univ k))⟩ x hx h1 h2⟩

private lemma exists_slope_separation {S : ViroSubdivision l} (hconv : S.IsConvex)
    (u v : Fin l → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∃ t_sep > 0, ∀ t ∈ Set.Ioo 0 t_sep, ∀ (i j : Fin l), i < j →
      u i * t ^ (-S.slope i) < v j * t ^ (-S.slope j) := by
  classical
  let pairs := (Finset.univ : Finset (Fin l × Fin l)).filter (fun ij ↦ ij.1 < ij.2)
  have hpair : ∀ ij ∈ pairs, ∃ t_ij > 0, ∀ t ∈ Set.Ioo 0 t_ij,
      u ij.1 * t ^ (-S.slope ij.1) < v ij.2 * t ^ (-S.slope ij.2) := by
    intro ij hij
    obtain ⟨t_ij, ht_ij_pos, ht_ij_spec⟩ := exists_rpow_lt_of_pos
      (sub_pos.mpr (hconv.2 (Finset.mem_filter.mp hij).2)) (div_pos (hv ij.2) (hu ij.1))
    refine ⟨t_ij, ht_ij_pos, fun t ht ↦ ?_⟩
    have hmul := mul_lt_mul_of_pos_right ((lt_div_iff₀ (hu ij.1)).mp (ht_ij_spec t ht))
      (Real.rpow_pos_of_pos ht.1 (-S.slope ij.2))
    have hcomb : t ^ (S.slope ij.2 - S.slope ij.1) * t ^ (-S.slope ij.2) = t ^ (-S.slope ij.1) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    linarith [show u ij.1 * t ^ (-S.slope ij.1) =
      t ^ (S.slope ij.2 - S.slope ij.1) * u ij.1 * t ^ (-S.slope ij.2) by rw [← hcomb]; ring]
  choose t_ij ht_ij_pos ht_ij_spec using hpair
  obtain ⟨t_sep, ht_sep_pos, ht_sep_le⟩ := exists_inf_finset_pos pairs t_ij ht_ij_pos
  exact ⟨t_sep, ht_sep_pos, fun t ht i j hij ↦
    let hm : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    ht_ij_spec (i, j) hm t ⟨ht.1, lt_of_lt_of_le ht.2 (ht_sep_le (i, j) hm)⟩⟩

private lemma finset_card_filter_lt {n m : ℕ} (hm : m ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i ↦ i.1 < m)).card = m := by
  have h : ((Finset.univ : Finset (Fin n)).filter (fun i ↦ i.1 < m)).card =
      (Finset.range m).card :=
    Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
  rwa [Finset.card_range] at h

private lemma exists_no_root_outside_neighborhoods_of_binomial {S : ViroSubdivision l}
    {f : ViroFamily} (hS : S.IsLowerHull f) (hBin : S.HasBinomialFacials f)
    (δ : Fin l → ℝ) (hδ_pos : ∀ i, 0 < δ i) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀, ∀ x > 0, (viroPoly f t).eval x = 0 →
      ∃ i : Fin l, ∃ r : ℝ, IsNondegPosRoot (S.facialPoly f i) r ∧
        |x * t ^ S.slope i - r| ≤ δ i := by
  classical
  obtain ⟨A, hA_ge, t_v, ht_v_pos, ht_v_spec⟩ := exists_vertex_dominance hS
  have hA_pos : 0 < A := by linarith
  have hedge_dom : ∀ i : Fin l, ∃ t_i > 0, ∀ t ∈ Set.Ioo 0 t_i, ∀ y ∈ Set.Icc A⁻¹ A,
      (viroPoly f t).eval (y * t ^ (-S.slope i)) = 0 →
      ∃ r : ℝ, IsNondegPosRoot (S.facialPoly f i) r ∧ |y - r| ≤ δ i := by
    intro i
    let K : Set ℝ := Set.Icc A⁻¹ A ∩
      ⋂ (r : ℝ) (_ : IsNondegPosRoot (S.facialPoly f i) r), {y : ℝ | δ i ≤ |y - r|}
    have hK_compact : IsCompact K := isCompact_Icc.inter_right <| isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    by_cases hK_empty : K = ∅
    · refine ⟨1, zero_lt_one, fun _ _ y hy _ ↦ by_contra fun hnot ↦ ?_⟩
      push Not at hnot
      exact Set.notMem_empty y (hK_empty ▸ ⟨hy, Set.mem_iInter₂.mpr fun r hr ↦ (hnot r hr).le⟩)
    · obtain ⟨y_min, hy_min_mem, hy_min_le⟩ :=
        hK_compact.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hK_empty)
          (continuous_abs.comp (S.facialPoly f i).continuous).continuousOn
      have hP_ne : (S.facialPoly f i).eval y_min ≠ 0 := fun heval ↦ by
        have hnd : IsNondegPosRoot (S.facialPoly f i) y_min := by
          rw [hBin i] at heval ⊢
          exact isNondegPosRoot_of_binomial_eval_eq_zero (hS.1.p_castSucc_lt_succ i)
            (hS.vertex_coeff_ne_zero i.castSucc)
            (lt_of_lt_of_le (inv_pos.mpr hA_pos) hy_min_mem.1.1) heval
        have hle : δ i ≤ |y_min - y_min| := Set.mem_iInter₂.mp hy_min_mem.2 y_min hnd
        rw [sub_self, abs_zero] at hle; linarith [hδ_pos i]
      obtain ⟨t_i, ht_i_pos, ht_i_bound⟩ := exists_bound_remainder_on_Icc hS i (inv_pos.mpr hA_pos)
        (show A⁻¹ ≤ A from le_trans (inv_le_one_of_one_le₀ (by linarith)) (by linarith))
        |(S.facialPoly f i).eval y_min| (abs_pos.mpr hP_ne)
      refine ⟨t_i, ht_i_pos, fun t ht y hy heval ↦ by_contra fun hnot ↦ ?_⟩
      push Not at hnot
      have hres := S.viroRescaling_eq f i ht.1 y; rw [heval, zero_div] at hres
      have : |(S.facialPoly f i).eval y| = |S.remainderEval f i y t| := by
        rw [show (S.facialPoly f i).eval y = -S.remainderEval f i y t by linarith, abs_neg]
      have : |(S.facialPoly f i).eval y_min| ≤ |(S.facialPoly f i).eval y| :=
        hy_min_le ⟨hy, Set.mem_iInter₂.mpr fun r hr ↦ (hnot r hr).le⟩
      linarith [(ht_i_bound t ht y hy).1]
  choose t_edge ht_edge_pos ht_edge_spec using hedge_dom
  obtain ⟨t_sep, ht_sep_pos, ht_sep_spec⟩ := exists_slope_separation hS.1 (fun _ ↦ A) (fun _ ↦ A⁻¹)
    (fun _ ↦ hA_pos) (fun _ ↦ inv_pos.mpr hA_pos)
  obtain ⟨t_e, ht_e_pos, ht_e_le⟩ :=
    exists_inf_finset_pos (Finset.univ : Finset (Fin l)) (fun i _ ↦ t_edge i)
      (fun i _ ↦ ht_edge_pos i)
  refine ⟨min t_sep (min t_v t_e), lt_min ht_sep_pos (lt_min ht_v_pos ht_e_pos),
    fun t ht x hx heval ↦ ?_⟩
  by_cases hex : ∃ i : Fin l, x * t ^ S.slope i ∈ Set.Icc A⁻¹ A
  · obtain ⟨i, hi_mem⟩ := hex
    have hrew : (x * t ^ S.slope i) * t ^ (-S.slope i) = x := by
      rw [mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
    obtain ⟨r, hr, hdist⟩ := ht_edge_spec i t ⟨ht.1, lt_of_lt_of_le ht.2
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (ht_e_le i (Finset.mem_univ i))))⟩
      (x * t ^ S.slope i) hi_mem (by rwa [hrew])
    exact ⟨i, r, hr, hdist⟩
  · push Not at hex; exfalso
    let above := (Finset.univ : Finset (Fin l)).filter (fun i ↦ A < x * t ^ S.slope i)
    have hdown : ∀ {i j : Fin l}, i < j → A < x * t ^ S.slope j → A < x * t ^ S.slope i :=
      fun {i j} hij hj ↦ by
        have hsep_ij := ht_sep_spec t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩ i j hij
        have hx_gt : A * t ^ (-S.slope j) < x := by
          have := mul_lt_mul_of_pos_right hj (Real.rpow_pos_of_pos ht.1 (-S.slope j))
          rwa [mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one] at this
        have hAinv_lt : A⁻¹ < A :=
          lt_of_le_of_lt (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ A by linarith)) (by linarith)
        have := mul_lt_mul_of_pos_right (lt_trans hsep_ij (lt_trans
          (mul_lt_mul_of_pos_right hAinv_lt (Real.rpow_pos_of_pos ht.1 (-S.slope j))) hx_gt))
          (Real.rpow_pos_of_pos ht.1 (S.slope i))
        rwa [mul_assoc, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero, mul_one] at this
    have habove_eq : ∀ i : Fin l, i ∈ above ↔ i.1 < above.card := by
      have hcard_le : above.card ≤ l := by simpa using Finset.card_le_univ above
      have hbij : above = (Finset.univ : Finset (Fin l)).filter (fun i ↦ i.1 < above.card) :=
        by_contra fun hne ↦ by
          obtain ⟨j, hj_mem, hj_not⟩ := Finset.not_subset.mp fun hsub ↦
            hne (Finset.eq_of_subset_of_card_le hsub (finset_card_filter_lt hcard_le).le)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj_not
          have hsub : (Finset.univ : Finset (Fin l)).filter (fun i ↦ i.1 < j.1 + 1) ⊆ above := by
            intro i hi
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2) with heq | hlt
            · exact (Fin.ext heq).symm ▸ hj_mem
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hdown (Fin.mk_lt_mk.mpr hlt) (Finset.mem_filter.mp hj_mem).2⟩
          have hle := Finset.card_le_card hsub
          rw [finset_card_filter_lt (Nat.succ_le_of_lt j.2)] at hle; omega
      intro i; conv_lhs => rw [hbij]; simp
    let k : Fin (l + 1) :=
      ⟨above.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ above)⟩
    refine ht_v_spec t ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
      k x hx ?_ ?_ heval
    · intro i his
      have hi_lt : i.1 < above.card := by have := congrArg Fin.val his; dsimp [k] at this; omega
      exact (Finset.mem_filter.mp ((habove_eq i).mpr hi_lt)).2.le
    · intro i hic
      have hi_ge : ¬ i.1 < above.card := by have := congrArg Fin.val hic; dsimp [k] at this; omega
      have hi_not : ¬ A < x * t ^ S.slope i := fun hgt ↦
        hi_ge ((habove_eq i).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
      have h := hex i; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact (h.resolve_right hi_not).le

/-- **Main Univariate Binomial Viro Patchworking Theorem**: if `S.IsLowerHull f` and
`S.HasBinomialFacials f`, then there exists `t₀ > 0` such that for every `t ∈ Set.Ioo 0 t₀`,
every positive root of `viroPoly f t` is non-degenerate and the non-degenerate positive roots of
`viroPoly f t` are in bijection with the disjoint union of the non-degenerate positive roots of
the facial binomials `S.facialPoly f i`. -/
theorem exists_nondegPosRootEquiv_of_hasBinomialFacials {S : ViroSubdivision l} {f : ViroFamily}
    (hS : S.IsLowerHull f) (hBin : S.HasBinomialFacials f) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      (∀ y : ℝ, 0 < y → (viroPoly f t).eval y = 0 → IsNondegPosRoot (viroPoly f t) y) ∧
      Nonempty ({y : ℝ // IsNondegPosRoot (viroPoly f t) y} ≃
        Σ i : Fin l, {y : ℝ // IsNondegPosRoot (S.facialPoly f i) y}) := by
  classical
  have hface_data : ∀ i : Fin l, ∃ δ > 0, ∃ t_i > 0,
      ∀ r : ℝ, IsNondegPosRoot (S.facialPoly f i) r →
        δ < r ∧ ∀ t ∈ Set.Ioo 0 t_i,
          (∃! y, y ∈ Set.Icc (r - δ) (r + δ) ∧ (viroPoly f t).eval (y * t ^ (-S.slope i)) = 0) ∧
          (∀ y ∈ Set.Icc (r - δ) (r + δ),
            (Polynomial.derivative (viroPoly f t)).eval (y * t ^ (-S.slope i)) ≠ 0) := fun i ↦ by
    by_cases hex : ∃ r : ℝ, IsNondegPosRoot (S.facialPoly f i) r
    · obtain ⟨r₀, hr₀⟩ := hex
      obtain ⟨δ, hδ_pos, hδ_lt, t_i, ht_i_pos, hspec⟩ :=
        exists_unique_root_near_facial_root hS i hr₀
      exact ⟨δ, hδ_pos, t_i, ht_i_pos, fun r hr ↦ by
        rw [binomial_facial_root_unique hS hBin i hr hr₀]; exact ⟨hδ_lt, hspec⟩⟩
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun r hr ↦ (hex ⟨r, hr⟩).elim⟩
  choose δ hδ_pos t_face ht_face_pos hface_spec using hface_data
  obtain ⟨t_loc, ht_loc_pos, ht_loc_spec⟩ :=
    exists_no_root_outside_neighborhoods_of_binomial hS hBin δ hδ_pos
  let uB : Fin l → ℝ := fun i ↦
    if h : ∃ r, IsNondegPosRoot (S.facialPoly f i) r then h.choose + δ i else 1
  let vB : Fin l → ℝ := fun i ↦
    if h : ∃ r, IsNondegPosRoot (S.facialPoly f i) r then h.choose - δ i else 1
  obtain ⟨t_disj, ht_disj_pos, ht_disj_spec⟩ := exists_slope_separation hS.1 uB vB
    (fun i ↦ by
      dsimp only [uB]
      split_ifs with h
      · exact add_pos h.choose_spec.1 (hδ_pos i)
      · exact zero_lt_one)
    (fun i ↦ by
      dsimp only [vB]
      split_ifs with h
      · exact sub_pos.mpr (hface_spec i h.choose h.choose_spec).1
      · exact zero_lt_one)
  obtain ⟨t_f, ht_f_pos, ht_f_le⟩ := exists_inf_finset_pos (Finset.univ : Finset (Fin l))
    (fun i _ ↦ t_face i) (fun i _ ↦ ht_face_pos i)
  refine ⟨min t_loc (min t_disj t_f), lt_min ht_loc_pos (lt_min ht_disj_pos ht_f_pos),
    fun t ht ↦ ?_⟩
  have ht_loc : t < t_loc := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have ht_disj : t < t_disj := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_fi : ∀ i : Fin l, t < t_face i := fun i ↦
    lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (ht_f_le i (Finset.mem_univ i))))
  have hnondeg : ∀ x : ℝ, 0 < x → (viroPoly f t).eval x = 0 → IsNondegPosRoot (viroPoly f t) x := by
    intro x hx heval
    obtain ⟨i, r, hr, hdist⟩ := ht_loc_spec t ⟨ht.1, ht_loc⟩ x hx heval
    have hmem : x * t ^ S.slope i ∈ Set.Icc (r - δ i) (r + δ i) := by
      rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
    have hrew : (x * t ^ S.slope i) * t ^ (-S.slope i) = x := by
      rw [mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
    have hd := ((hface_spec i r hr).2 t ⟨ht.1, ht_fi i⟩).2 (x * t ^ S.slope i) hmem
    rw [hrew] at hd; exact ⟨hx, heval, hd⟩
  refine ⟨hnondeg, ⟨?_⟩⟩
  let toRoot : (Σ i : Fin l, {r : ℝ // IsNondegPosRoot (S.facialPoly f i) r}) →
      {x : ℝ // IsNondegPosRoot (viroPoly f t) x} := fun ir ↦
    let hspec := (hface_spec ir.1 ir.2.1 ir.2.2).2 t ⟨ht.1, ht_fi ir.1⟩
    let y₀ := hspec.1.choose
    have hy₀ := hspec.1.choose_spec.1
    ⟨y₀ * t ^ (-S.slope ir.1),
      ⟨mul_pos (lt_of_lt_of_le (sub_pos.mpr (hface_spec ir.1 ir.2.1 ir.2.2).1) hy₀.1.1)
        (Real.rpow_pos_of_pos ht.1 _), hy₀.2, hspec.2 y₀ hy₀.1⟩⟩
  have hbij : Function.Bijective toRoot := by
    refine ⟨fun ⟨i, ⟨r₁, hr₁⟩⟩ ⟨j, ⟨r₂, hr₂⟩⟩ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hval : (toRoot ⟨i, ⟨r₁, hr₁⟩⟩).1 = (toRoot ⟨j, ⟨r₂, hr₂⟩⟩).1 :=
        congrArg Subtype.val heq
      have hmem1 := ((hface_spec i r₁ hr₁).2 t ⟨ht.1, ht_fi i⟩).1.choose_spec.1.1
      have hmem2 := ((hface_spec j r₂ hr₂).2 t ⟨ht.1, ht_fi j⟩).1.choose_spec.1.1
      have hij : i = j := by_contra fun hne ↦ by
        have hdisj_lt : ∀ {a b : Fin l} {ra rb : ℝ} (hra : IsNondegPosRoot (S.facialPoly f a) ra)
            (hrb : IsNondegPosRoot (S.facialPoly f b) rb), a < b →
            (ra + δ a) * t ^ (-S.slope a) < (rb - δ b) * t ^ (-S.slope b) :=
          fun {a b ra rb} hra hrb hab ↦ by
            have hsep := ht_disj_spec t ⟨ht.1, ht_disj⟩ a b hab
            have ha_eq : uB a = ra + δ a := by
              dsimp only [uB]; split_ifs with ha
              · rw [binomial_facial_root_unique hS hBin a ha.choose_spec hra]
              · exact (ha ⟨ra, hra⟩).elim
            have hb_eq : vB b = rb - δ b := by
              dsimp only [vB]; split_ifs with hb
              · rw [binomial_facial_root_unique hS hBin b hb.choose_spec hrb]
              · exact (hb ⟨rb, hrb⟩).elim
            rwa [ha_eq, hb_eq] at hsep
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := mul_le_mul_of_nonneg_right hmem1.2 (Real.rpow_pos_of_pos ht.1 (-S.slope i)).le
          have := mul_le_mul_of_nonneg_right hmem2.1 (Real.rpow_pos_of_pos ht.1 (-S.slope j)).le
          have := hdisj_lt hr₁ hr₂ hlt; change _ = _ at hval; linarith
        · have := mul_le_mul_of_nonneg_right hmem2.2 (Real.rpow_pos_of_pos ht.1 (-S.slope j)).le
          have := mul_le_mul_of_nonneg_right hmem1.1 (Real.rpow_pos_of_pos ht.1 (-S.slope i)).le
          have := hdisj_lt hr₂ hr₁ hgt; change _ = _ at hval; linarith
      subst hij; have hr_eq := binomial_facial_root_unique hS hBin i hr₁ hr₂; subst hr_eq; rfl
    · obtain ⟨i, r, hr, hdist⟩ := ht_loc_spec t ⟨ht.1, ht_loc⟩ x hx.1 hx.2.1
      refine ⟨⟨i, ⟨r, hr⟩⟩, Subtype.ext ?_⟩
      have hmem : x * t ^ S.slope i ∈ Set.Icc (r - δ i) (r + δ i) := by
        rw [abs_le] at hdist; exact ⟨by linarith, by linarith⟩
      have hrew : (x * t ^ S.slope i) * t ^ (-S.slope i) = x := by
        rw [mul_assoc, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, mul_one]
      have hy_eq : x * t ^ S.slope i = ((hface_spec i r hr).2 t ⟨ht.1, ht_fi i⟩).1.choose :=
        ((hface_spec i r hr).2 t ⟨ht.1, ht_fi i⟩).1.choose_spec.2 (x * t ^ S.slope i)
          ⟨hmem, by rw [hrew]; exact hx.2.1⟩
      change ((hface_spec i r hr).2 t ⟨ht.1, ht_fi i⟩).1.choose * t ^ (-S.slope i) = x
      rw [← hy_eq, hrew]
  exact (Equiv.ofBijective toRoot hbij).symm

/-- Opposite-sign binomial corollary: non-degenerate positive roots are in bijection with `Fin l`
for all sufficiently small `t > 0`. -/
theorem exists_nondegPosRootEquiv_fin_of_hasOppositeSignBinomialFacials {S : ViroSubdivision l}
    {f : ViroFamily} (hS : S.IsLowerHull f) (hOpp : S.HasOppositeSignBinomialFacials f) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      (∀ y : ℝ, 0 < y → (viroPoly f t).eval y = 0 → IsNondegPosRoot (viroPoly f t) y) ∧
      Nonempty ({y : ℝ // IsNondegPosRoot (viroPoly f t) y} ≃ Fin l) := by
  obtain ⟨t₀, ht₀_pos, hspec⟩ := exists_nondegPosRootEquiv_of_hasBinomialFacials hS hOpp.1
  exact ⟨t₀, ht₀_pos, fun t ht ↦ let ⟨hnd, ⟨e⟩⟩ := hspec t ht
    ⟨hnd, ⟨e.trans (sigmaFacialNondegPosRootEquivFin hS hOpp)⟩⟩⟩

/-- Opposite-sign binomial root-count corollary (non-degenerate positive roots):
`{y : ℝ | IsNondegPosRoot (viroPoly f t) y}.ncard = l` for all sufficiently small `t > 0`. -/
theorem exists_ncard_nondegPosRoots_eq_of_hasOppositeSignBinomialFacials {S : ViroSubdivision l}
    {f : ViroFamily} (hS : S.IsLowerHull f) (hOpp : S.HasOppositeSignBinomialFacials f) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      {y : ℝ | IsNondegPosRoot (viroPoly f t) y}.ncard = l := by
  obtain ⟨t₀, ht₀_pos, hspec⟩ :=
    exists_nondegPosRootEquiv_fin_of_hasOppositeSignBinomialFacials hS hOpp
  exact ⟨t₀, ht₀_pos, fun t ht ↦ let ⟨_, ⟨e⟩⟩ := hspec t ht
    by rw [Set.ncard_congr' (e.trans (Equiv.Set.univ (Fin l)).symm), Set.ncard_univ, Nat.card_fin]⟩

/-- Opposite-sign binomial root-count corollary (all positive roots):
`{y : ℝ | 0 < y ∧ (viroPoly f t).eval y = 0}.ncard = l` for all sufficiently small `t > 0`. -/
theorem exists_ncard_posRoots_eq_of_hasOppositeSignBinomialFacials {S : ViroSubdivision l}
    {f : ViroFamily} (hS : S.IsLowerHull f) (hOpp : S.HasOppositeSignBinomialFacials f) :
    ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀,
      {y : ℝ | 0 < y ∧ (viroPoly f t).eval y = 0}.ncard = l := by
  obtain ⟨t₀, ht₀_pos, hspec⟩ :=
    exists_nondegPosRootEquiv_fin_of_hasOppositeSignBinomialFacials hS hOpp
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_⟩
  obtain ⟨hnd, ⟨e⟩⟩ := hspec t ht
  rw [show {y : ℝ | 0 < y ∧ (viroPoly f t).eval y = 0} =
      {y : ℝ | IsNondegPosRoot (viroPoly f t) y} from
        Set.ext fun y ↦ ⟨fun ⟨hy, he⟩ ↦ hnd y hy he, fun h ↦ ⟨h.1, h.2.1⟩⟩,
    Set.ncard_congr' (e.trans (Equiv.Set.univ (Fin l)).symm), Set.ncard_univ, Nat.card_fin]

end Patchworking

end ViroSubdivision

end AlgebraicGeometry
