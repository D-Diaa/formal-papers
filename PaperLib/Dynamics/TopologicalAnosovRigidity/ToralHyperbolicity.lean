module

public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralSpectrum

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Real Hyperbolic Splitting and Conjugacy Transfer

This module proves that any unimodular integer matrix `A` (`n ≥ 1`) with no complex eigenvalue of
modulus `1` satisfies `IsEuclideanHyperbolicMatrix A`, via irreducible real factorization,
Bézout complementarity, and telescoping contraction on complexified generalized eigenspaces. It
also transfers hyperbolicity from a power `B ^ m` back to a rationally conjugate matrix `A`
(`A * P = P * B`, `P.det ≠ 0`).
-/

@[expose] public section

namespace Dynamics

open Function Metric Set Topology Polynomial

/-! ### 4. Real hyperbolic splitting and transfer -/

section RealHyperbolicSplitting

private lemma map_ofReal_ne_zero {q : ℝ[X]} (hq : q ≠ 0) : q.map Complex.ofRealHom ≠ 0 :=
  fun h ↦ hq (Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    (h.trans (Polynomial.map_zero _).symm))

/-- Every irreducible real polynomial has all its complex roots on a single circle `‖z‖ = c`. -/
private lemma norm_eq_of_mem_roots_map_of_irreducible {q : ℝ[X]} (hq : Irreducible q)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ (q.map Complex.ofRealHom).roots)
    (hz₂ : z₂ ∈ (q.map Complex.ofRealHom).roots) : ‖z₁‖ = ‖z₂‖ := by
  have hq_ne : q ≠ 0 := hq.ne_zero
  have hqm_ne : q.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hq_ne
  have hev₁ : (q.map Complex.ofRealHom).eval z₁ = 0 :=
    (Polynomial.mem_roots hqm_ne).mp hz₁
  have hev₂ : (q.map Complex.ofRealHom).eval z₂ = 0 :=
    (Polynomial.mem_roots hqm_ne).mp hz₂
  by_cases him : z₁.im = 0
  · have hz₁_eq : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simp [him])
    have hev_re : q.eval z₁.re = 0 := by
      have h := hev₁
      rw [hz₁_eq, ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply] at h
      exact Complex.ofReal_injective (by simpa using h)
    have hdvd : X - C z₁.re ∣ q := Polynomial.dvd_iff_isRoot.mpr hev_re
    have hnotu : ¬ IsUnit (X - C z₁.re) := by
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at hdeg
    obtain ⟨u, hu⟩ := hdvd
    have hu_unit : IsUnit u := (hq.isUnit_or_isUnit hu).resolve_left hnotu
    obtain ⟨c, hc_ne, huc⟩ : ∃ c : ℝ, c ≠ 0 ∧ u = C c := by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      refine ⟨u.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
      intro h0
      have : u = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
      exact hu_unit.ne_zero this
    have hq_eq : q = (X - C z₁.re) * C c := by rw [hu, huc]
    rw [hq_eq, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, eval_mul, eval_sub, eval_X, eval_C, eval_C] at hev₂
    have hc_ne' : Complex.ofRealHom c ≠ 0 := by simpa using hc_ne
    have hz₂_eq : z₂ = z₁ := by
      rcases mul_eq_zero.mp hev₂ with h0 | h0
      · rw [hz₁_eq]; exact sub_eq_zero.mp h0
      · exact (hc_ne' h0).elim
    rw [hz₂_eq]
  · let r : ℝ[X] := X ^ 2 - C (2 * z₁.re) * X + C (‖z₁‖ ^ 2)
    have hr_monic : r.Monic := by
      dsimp only [r]
      have hdeg1 : (C (2 * z₁.re) * X).degree < (X ^ 2 : ℝ[X]).degree := by
        calc (C (2 * z₁.re) * X).degree
            ≤ (C (2 * z₁.re)).degree + X.degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
          _ < 2 := by norm_num
          _ = (X ^ 2 : ℝ[X]).degree := by simp
      have hdeg2 : (C (‖z₁‖ ^ 2) : ℝ[X]).degree < (X ^ 2 - C (2 * z₁.re) * X).degree := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
        exact Polynomial.degree_C_le.trans_lt (by simp)
      exact ((Polynomial.monic_X_pow 2).sub_of_left hdeg1).add_of_left hdeg2
    have hr_natDeg : r.natDegree = 2 := by
      dsimp only [r]
      have h1 : (X ^ 2 - C (2 * z₁.re) * X + C (‖z₁‖ ^ 2) : ℝ[X]).degree = 2 := by
        have hdeg1 : (C (2 * z₁.re) * X).degree < (X ^ 2 : ℝ[X]).degree := by
          calc (C (2 * z₁.re) * X).degree
              ≤ (C (2 * z₁.re)).degree + X.degree := Polynomial.degree_mul_le _ _
            _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
            _ < 2 := by norm_num
            _ = (X ^ 2 : ℝ[X]).degree := by simp
        have hdeg2 :
            (C (‖z₁‖ ^ 2) : ℝ[X]).degree < (X ^ 2 - C (2 * z₁.re) * X).degree := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
          exact Polynomial.degree_C_le.trans_lt (by simp)
        rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg2,
          Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
        simp
      exact Polynomial.natDegree_eq_of_degree_eq_some h1
    have hr_map : r.map Complex.ofRealHom =
        (X - C z₁) * (X - C (starRingEnd ℂ z₁)) := by
      have hadd : (z₁ + starRingEnd ℂ z₁ : ℂ) = ((2 * z₁.re : ℝ) : ℂ) := by
        rw [Complex.add_conj]
      have hmul : (z₁ * starRingEnd ℂ z₁ : ℂ) = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [r]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
      rw [← hadd, ← hmul]
      simp only [map_add, map_mul]
      ring
    have hr_dvd : r ∣ q := by
      have hdiv := Polynomial.modByMonic_add_div q r
      let rem := q %ₘ r
      have hrem_deg : rem.degree < r.degree := Polynomial.degree_modByMonic_lt q hr_monic
      have hrem_nat : rem.natDegree < 2 := by
        by_cases hrem0 : rem = 0
        · simp [hrem0]
        · have hr_deg2 : r.degree = (2 : ℕ) := by
            rw [Polynomial.degree_eq_natDegree hr_monic.ne_zero, hr_natDeg]
          have h1 : (rem.natDegree : WithBot ℕ) < (2 : ℕ) := by
            rw [← Polynomial.degree_eq_natDegree hrem0, ← hr_deg2]
            exact hrem_deg
          exact_mod_cast h1
      have hrem_form : rem = C (rem.coeff 1) * X + C (rem.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · have hk : rem.natDegree < k + 2 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      have hrem_ev : (rem.map Complex.ofRealHom).eval z₁ = 0 := by
        have h1 : (q.map Complex.ofRealHom).eval z₁ =
            (rem.map Complex.ofRealHom).eval z₁ +
              (r.map Complex.ofRealHom).eval z₁ *
                ((q /ₘ r).map Complex.ofRealHom).eval z₁ := by
          conv_lhs => rw [← hdiv]
          simp [rem]
        rw [hev₁, hr_map, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_mul,
          add_zero] at h1
        exact h1.symm
      rw [hrem_form] at hrem_ev
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        eval_add, eval_mul, eval_C, eval_X, Complex.ofRealHom_eq_coe] at hrem_ev
      have hc1 : rem.coeff 1 = 0 := by
        have h1 := congrArg Complex.im hrem_ev
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im, zero_mul, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right him
      have hc0 : rem.coeff 0 = 0 := by
        rw [hc1, Complex.ofReal_zero, zero_mul, zero_add] at hrem_ev
        exact Complex.ofReal_injective (by simpa using hrem_ev)
      have hrem0 : rem = 0 := by rw [hrem_form, hc1, hc0]; simp
      refine ⟨q /ₘ r, ?_⟩
      calc q = q %ₘ r + r * (q /ₘ r) := hdiv.symm
        _ = r * (q /ₘ r) := by rw [show q %ₘ r = 0 from hrem0, zero_add]
    have hnotu : ¬ IsUnit r := by
      intro hu
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨u, hu⟩ := hr_dvd
    have hu_unit : IsUnit u := (hq.isUnit_or_isUnit hu).resolve_left hnotu
    obtain ⟨c, hc_ne, huc⟩ : ∃ c : ℝ, c ≠ 0 ∧ u = C c := by
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
      refine ⟨u.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
      intro h0
      have : u = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
      exact hu_unit.ne_zero this
    have hq_eq : q = r * C c := by rw [hu, huc]
    rw [hq_eq, Polynomial.map_mul, hr_map, Polynomial.map_C, eval_mul, eval_mul,
      eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, eval_C] at hev₂
    have hc_ne' : Complex.ofRealHom c ≠ 0 := by simpa using hc_ne
    rcases mul_eq_zero.mp hev₂ with h12 | hc0
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rw [sub_eq_zero.mp h1]
      · rw [sub_eq_zero.mp h2, Complex.norm_conj]
    · exact (hc_ne' hc0).elim

/-- Telescoping exponential contraction on `ker ∏ (T - μ_j I)` when all `‖μ_j‖ < lam`. -/
private lemma exists_contraction_const_of_aeval_list_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) {lam : ℝ} (hlam : 0 < lam) :
    ∀ l : List ℂ, (∀ μ ∈ l, ‖μ‖ < lam) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ v : E,
        (Polynomial.aeval T.toLinearMap (l.map fun μ ↦ X - C μ).prod) v = 0 →
        ∀ k : ℕ, ‖(T ^ k) v‖ ≤ K * lam ^ k * ‖v‖ := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨1, le_rfl, fun v hv k ↦ ?_⟩
    simp only [List.map_nil, List.prod_nil, map_one, one_apply_eq_self] at hv
    rw [hv, map_zero, norm_zero, mul_zero]
  | cons μ l' ih =>
    intro hl
    have hμ_lt : ‖μ‖ < lam := hl μ (List.mem_cons_self ..)
    obtain ⟨K', hK'_ge, hK'⟩ := ih fun α hα ↦ hl α (List.mem_cons_of_mem μ hα)
    let K : ℝ := 1 + K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)
    have hK_ge : 1 ≤ K := by
      have : 0 ≤ K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖) := by
        have h1 : 0 < lam - ‖μ‖ := by linarith
        have h2 : 0 ≤ ‖T‖ + ‖μ‖ := by positivity
        positivity
      linarith
    refine ⟨K, hK_ge, fun v hv k ↦ ?_⟩
    let w : E := T v - μ • v
    have hw_ker : (Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod) w = 0 := by
      simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] at hv
      have hcomm : Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod *
          Polynomial.aeval T.toLinearMap (X - C μ) =
          Polynomial.aeval T.toLinearMap (X - C μ) *
          Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod := by
        rw [← map_mul, ← map_mul, mul_comm]
      have hv' : (Polynomial.aeval T.toLinearMap (l'.map fun α ↦ X - C α).prod)
          ((Polynomial.aeval T.toLinearMap (X - C μ)) v) = 0 := by
        have h1 := LinearMap.congr_fun hcomm v
        simp only [mul_apply_eq_comp] at h1
        rw [h1]
        exact hv
      have hw_eq : (Polynomial.aeval T.toLinearMap (X - C μ)) v = w := by
        simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply,
          LinearMap.smul_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe, w]
      rwa [hw_eq] at hv'
    have hw_norm : ‖w‖ ≤ (‖T‖ + ‖μ‖) * ‖v‖ := by
      dsimp only [w]
      calc ‖T v - μ • v‖ ≤ ‖T v‖ + ‖μ • v‖ := norm_sub_le _ _
        _ ≤ ‖T‖ * ‖v‖ + ‖μ‖ * ‖v‖ :=
            add_le_add (T.le_opNorm v) (by rw [norm_smul])
        _ = (‖T‖ + ‖μ‖) * ‖v‖ := by ring
    have htelescope : ∀ m : ℕ, (T ^ m) v =
        μ ^ m • v + ∑ j ∈ Finset.range m, μ ^ (m - 1 - j) • (T ^ j) w := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', mul_apply_eq_comp, ihm, map_add, map_smul, map_sum]
        have hTv : T v = μ • v + w := by dsimp only [w]; abel
        rw [hTv, smul_add, smul_smul, ← pow_succ]
        have hsum_shift :
            (∑ j ∈ Finset.range m, T (μ ^ (m - 1 - j) • (T ^ j) w)) =
              ∑ j ∈ Finset.range m, μ ^ (m - (j + 1)) • (T ^ (j + 1)) w := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, pow_succ', mul_apply_eq_comp, show m - 1 - j = m - (j + 1) by omega]
        rw [hsum_shift, Finset.sum_range_succ']
        have h0 : m - 0 = m := Nat.sub_zero m
        simp only [pow_zero, one_apply_eq_self, Nat.add_sub_cancel, h0]
        abel
    rw [htelescope k]
    have hterm1 : ‖μ ^ k • v‖ ≤ lam ^ k * ‖v‖ := by
      rw [norm_smul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg μ) hμ_lt.le k) (norm_nonneg v)
    have hterm2 : ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ ≤
        (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ k * ‖v‖ := by
      have hsum_le : ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ ≤
          ∑ j ∈ Finset.range k, ‖μ‖ ^ (k - 1 - j) * (K' * lam ^ j * ‖w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hK' w hw_ker j) (pow_nonneg (norm_nonneg μ) _)
      rcases k with _ | k'
      · simp only [Finset.range_zero, Finset.sum_empty, norm_zero, pow_zero, mul_one]
        have h1 : 0 < lam - ‖μ‖ := by linarith
        positivity
      · let ρ : ℝ := ‖μ‖ / lam
        have hρ_nn : 0 ≤ ρ := by positivity
        have hρ_lt : ρ < 1 := (div_lt_one hlam).mpr hμ_lt
        have hgeom : ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j ≤
            lam ^ (k' + 1) / (lam - ‖μ‖) := by
          have hfact : ∀ j ∈ Finset.range (k' + 1),
              ‖μ‖ ^ (k' - j) * lam ^ j = lam ^ k' * ρ ^ (k' - j) := fun j hj ↦ by
            have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            dsimp only [ρ]
            rw [div_pow, ← mul_div_assoc]
            have h1 : ‖μ‖ ^ (k' - j) * lam ^ j * lam ^ (k' - j) =
                lam ^ k' * ‖μ‖ ^ (k' - j) := by
              rw [mul_assoc, ← pow_add, show j + (k' - j) = k' by omega, mul_comm]
            rw [← h1, mul_div_cancel_right₀ _ (pow_ne_zero (k' - j) hlam.ne')]
          have hrev : ∑ j ∈ Finset.range (k' + 1), ρ ^ (k' - j) =
              ∑ i ∈ Finset.range (k' + 1), ρ ^ i := by
            simpa only [Nat.add_sub_cancel] using
              Finset.sum_range_reflect (fun i ↦ ρ ^ i) (k' + 1)
          have hgeom_le : ∑ i ∈ Finset.range (k' + 1), ρ ^ i ≤ (1 - ρ)⁻¹ := by
            rw [geom_sum_eq hρ_lt.ne]
            have h1 : 0 < 1 - ρ := by linarith
            have h2 : (ρ ^ (k' + 1) - 1) / (ρ - 1) = (1 - ρ ^ (k' + 1)) / (1 - ρ) := by
              rw [← neg_div_neg_eq, neg_sub, neg_sub]
            rw [h2, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_nn (k' + 1)]) h1.le
          calc ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j
              = ∑ j ∈ Finset.range (k' + 1), lam ^ k' * ρ ^ (k' - j) :=
                Finset.sum_congr rfl hfact
            _ = lam ^ k' * ∑ j ∈ Finset.range (k' + 1), ρ ^ (k' - j) :=
                (Finset.mul_sum _ _ _).symm
            _ = lam ^ k' * ∑ i ∈ Finset.range (k' + 1), ρ ^ i := by rw [hrev]
            _ ≤ lam ^ k' * (1 - ρ)⁻¹ :=
                mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hlam.le k')
            _ = lam ^ (k' + 1) / (lam - ‖μ‖) := by
                have h1 : 1 - ρ = (lam - ‖μ‖) / lam := by
                  dsimp only [ρ]; rw [sub_div, div_self hlam.ne']
                rw [h1, inv_div, mul_div_assoc', pow_succ]
        have hsum_eq : ∑ j ∈ Finset.range (k' + 1),
            ‖μ‖ ^ (k' + 1 - 1 - j) * (K' * lam ^ j * ‖w‖) =
            (K' * ‖w‖) * ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Nat.add_sub_cancel]
          ring
        calc ‖∑ j ∈ Finset.range (k' + 1), μ ^ (k' + 1 - 1 - j) • (T ^ j) w‖
            ≤ (K' * ‖w‖) * ∑ j ∈ Finset.range (k' + 1), ‖μ‖ ^ (k' - j) * lam ^ j :=
              hsum_le.trans_eq hsum_eq
          _ ≤ (K' * ‖w‖) * (lam ^ (k' + 1) / (lam - ‖μ‖)) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ ≤ (K' * ((‖T‖ + ‖μ‖) * ‖v‖)) * (lam ^ (k' + 1) / (lam - ‖μ‖)) := by
              have h1 : 0 < lam - ‖μ‖ := by linarith
              gcongr
          _ = (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ (k' + 1) * ‖v‖ := by ring
    calc ‖μ ^ k • v + ∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖
        ≤ ‖μ ^ k • v‖ +
            ‖∑ j ∈ Finset.range k, μ ^ (k - 1 - j) • (T ^ j) w‖ := norm_add_le _ _
      _ ≤ lam ^ k * ‖v‖ +
            (K' * (‖T‖ + ‖μ‖) / (lam - ‖μ‖)) * lam ^ k * ‖v‖ :=
          add_le_add hterm1 hterm2
      _ = K * lam ^ k * ‖v‖ := by dsimp only [K]; ring

/-- Complex linear operator on `EuclideanSpace ℂ (Fin n)` for an integer matrix `M`. -/
private noncomputable def complexMatrixCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℂ).symm.toLinearMap.comp
    ((M.map (Int.castRingHom ℂ)).toLin'.comp
      (EuclideanSpace.equiv (Fin n) ℂ).toLinearMap)).toContinuousLinearMap

private lemma complexMatrixCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (complexMatrixCLM M v) i = ∑ j : Fin n, (M i j : ℂ) * v j := by
  simp [complexMatrixCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma complexMatrixCLM_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    (complexMatrixCLM M).comp (complexMatrixCLM N) = complexMatrixCLM (M * N) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, complexMatrixCLM_apply, Matrix.mul_apply,
    Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma complexMatrixCLM_one {n : ℕ} :
    complexMatrixCLM (1 : Matrix (Fin n) (Fin n) ℤ) = ContinuousLinearMap.id ℂ _ := by
  ext v i
  simp [complexMatrixCLM_apply, Matrix.one_apply]

private lemma complexMatrixCLM_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    complexMatrixCLM (M ^ k) = (complexMatrixCLM M) ^ k := by
  induction k with
  | zero => exact complexMatrixCLM_one
  | succ k ih =>
    rw [pow_succ', pow_succ', ← ih, ← complexMatrixCLM_mul]; rfl

private lemma aeval_complexMatrixCLM_of_real_map {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (q : ℝ[X]) (v : EuclideanSpace ℝ (Fin n)) :
    let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ (x i : ℂ)
    (Polynomial.aeval (complexMatrixCLM A).toLinearMap (q.map Complex.ofRealHom)) (ι v) =
      ι ((Polynomial.aeval (euclideanMatrixCLM A).toLinearMap q) v) := by
  intro ι
  have hι_add : ∀ x y, ι (x + y) = ι x + ι y := fun x y ↦ by
    ext i; simp [ι]
  have hι_smul : ∀ (c : ℝ) x, ι (c • x) = (c : ℂ) • ι x := fun c x ↦ by
    ext i; simp [ι]
  have hι_A : ∀ x, complexMatrixCLM A (ι x) = ι (euclideanMatrixCLM A x) := fun x ↦ by
    ext i
    simp [complexMatrixCLM_apply, ι, euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct]
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, ih₁, ih₂, hι_add]
  | monomial k c =>
    have hpow : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        (((complexMatrixCLM A).toLinearMap) ^ m) (ι x) =
          ι ((((euclideanMatrixCLM A).toLinearMap) ^ m) x) := fun m ↦ by
      induction m with
      | zero => intro x; rfl
      | succ m ihm =>
        intro x
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihm]
        exact hι_A _
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Complex.ofRealHom_eq_coe,
      Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, hpow, hι_smul]

/-- Any unimodular integer matrix `A` (`n ≥ 1`) with no complex eigenvalue of modulus `1` is a
Euclidean hyperbolic integer matrix. -/
theorem isEuclideanHyperbolicMatrix_of_no_unit_circle_eigenvalue {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1)
    (hno : ∀ μ ∈ (A.map (Int.castRingHom ℂ)).charpoly.roots, ‖μ‖ ≠ 1) :
    IsEuclideanHyperbolicMatrix A := by
  classical
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ)
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  let p : ℝ[X] := AR.charpoly
  have hp_ne : p ≠ 0 := AR.charpoly_monic.ne_zero
  have hp_map : p.map Complex.ofRealHom = AC.charpoly := by
    have hAC : AC = AR.map Complex.ofRealHom := by
      ext i j; simp [AC, AR]
    rw [hAC, matrix_charpoly_map]
  let facs : Multiset ℝ[X] := UniqueFactorizationMonoid.factors p
  have hfacs_prod : Associated facs.prod p := UniqueFactorizationMonoid.factors_prod hp_ne
  let fs : Multiset ℝ[X] :=
    facs.filter (fun q ↦ ∃ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < 1)
  let fu : Multiset ℝ[X] :=
    facs.filter (fun q ↦ ¬ ∃ z ∈ (q.map Complex.ofRealHom).roots, ‖z‖ < 1)
  let ps : ℝ[X] := fs.prod
  let pu : ℝ[X] := fu.prod
  have hps_pu : Associated (ps * pu) p := by
    have hpart : fs + fu = facs := Multiset.filter_add_not _ facs
    have : ps * pu = facs.prod := by rw [← Multiset.prod_add, hpart]
    rwa [this]
  obtain ⟨u, hu_eq⟩ := hps_pu
  have hps_ne : ps ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hu_eq; exact hp_ne hu_eq.symm
  have hpu_ne : pu ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hu_eq; exact hp_ne hu_eq.symm
  have hps_roots : ∀ z ∈ (ps.map Complex.ofRealHom).roots, ‖z‖ < 1 := by
    intro z hz
    have hmap_prod :
        ps.map Complex.ofRealHom = (fs.map (Polynomial.map Complex.ofRealHom)).prod := by
      dsimp only [ps]
      rw [← Polynomial.coe_mapRingHom, map_multiset_prod]
    have hps_m_ne : ps.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hps_ne
    have hev0 : (ps.map Complex.ofRealHom).eval z = 0 := (Polynomial.mem_roots hps_m_ne).mp hz
    rw [hmap_prod, Polynomial.eval_multiset_prod] at hev0
    obtain ⟨qm, hqm_mem, hqm_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev0)
    obtain ⟨q, hq_fs, rfl⟩ := Multiset.mem_map.mp hqm_mem
    have hq_fac : q ∈ facs := (Multiset.mem_filter.mp hq_fs).1
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_fac
    obtain ⟨z₀, hz₀_mem, hz₀_lt⟩ := (Multiset.mem_filter.mp hq_fs).2
    have hq_m_ne : q.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hq_irr.ne_zero
    have hz_mem : z ∈ (q.map Complex.ofRealHom).roots := (Polynomial.mem_roots hq_m_ne).mpr hqm_ev
    rw [norm_eq_of_mem_roots_map_of_irreducible hq_irr hz_mem hz₀_mem]
    exact hz₀_lt
  have hpu_roots : ∀ z ∈ (pu.map Complex.ofRealHom).roots, 1 < ‖z‖ := by
    intro z hz
    have hmap_prod :
        pu.map Complex.ofRealHom = (fu.map (Polynomial.map Complex.ofRealHom)).prod := by
      dsimp only [pu]
      rw [← Polynomial.coe_mapRingHom, map_multiset_prod]
    have hpu_m_ne : pu.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hpu_ne
    have hev0 : (pu.map Complex.ofRealHom).eval z = 0 := (Polynomial.mem_roots hpu_m_ne).mp hz
    rw [hmap_prod, Polynomial.eval_multiset_prod] at hev0
    obtain ⟨qm, hqm_mem, hqm_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hev0)
    obtain ⟨q, hq_fu, rfl⟩ := Multiset.mem_map.mp hqm_mem
    have hq_fac : q ∈ facs := (Multiset.mem_filter.mp hq_fu).1
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_fac
    have hq_not_lt : ¬ ∃ w ∈ (q.map Complex.ofRealHom).roots, ‖w‖ < 1 :=
      (Multiset.mem_filter.mp hq_fu).2
    have hq_m_ne : q.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hq_irr.ne_zero
    have hz_mem : z ∈ (q.map Complex.ofRealHom).roots := (Polynomial.mem_roots hq_m_ne).mpr hqm_ev
    have hz_nlt : ¬ ‖z‖ < 1 := fun hlt ↦ hq_not_lt ⟨z, hz_mem, hlt⟩
    have hz_p : z ∈ AC.charpoly.roots := by
      rw [← hp_map, ← hu_eq, Polynomial.map_mul, Polynomial.map_mul]
      have hAC_ne : AC.charpoly ≠ 0 := AC.charpoly_monic.ne_zero
      rw [← hp_map, ← hu_eq, Polynomial.map_mul, Polynomial.map_mul] at hAC_ne
      refine (Polynomial.mem_roots hAC_ne).mpr ?_
      rw [Polynomial.IsRoot, eval_mul, eval_mul, (Polynomial.mem_roots hpu_m_ne).mp hz, mul_zero,
        zero_mul]
    have hz_ne1 : ‖z‖ ≠ 1 := hno z hz_p
    exact lt_of_le_of_ne (not_lt.mp hz_nlt) hz_ne1.symm
  have hcop : IsCoprime ps pu := by
    let r : ℝ[X] := EuclideanDomain.gcd ps pu
    have hr_ps : r ∣ ps := EuclideanDomain.gcd_dvd_left ps pu
    have hr_pu : r ∣ pu := EuclideanDomain.gcd_dvd_right ps pu
    have hr_ne : r ≠ 0 := fun h0 ↦ hps_ne (by rwa [h0, zero_dvd_iff] at hr_ps)
    have hr_deg0 : r.natDegree = 0 := by
      by_contra h0
      have hr_deg : 0 < r.natDegree := Nat.pos_of_ne_zero h0
      have hrm_deg : 0 < (r.map Complex.ofRealHom).natDegree := by
        rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
      have hrm_roots_ne : (r.map Complex.ofRealHom).roots ≠ 0 :=
        (IsAlgClosed.splits (r.map Complex.ofRealHom)).roots_ne_zero hrm_deg.ne'
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hrm_roots_ne
      have hrm_ne : r.map Complex.ofRealHom ≠ 0 := map_ofReal_ne_zero hr_ne
      have hrev : (r.map Complex.ofRealHom).eval z = 0 := (Polynomial.mem_roots hrm_ne).mp hz
      obtain ⟨a, ha⟩ := hr_ps
      obtain ⟨b, hb⟩ := hr_pu
      have hz_ps : z ∈ (ps.map Complex.ofRealHom).roots :=
        (Polynomial.mem_roots (map_ofReal_ne_zero hps_ne)).mpr
          (by rw [ha, Polynomial.map_mul, Polynomial.IsRoot, eval_mul, hrev, zero_mul])
      have hz_pu : z ∈ (pu.map Complex.ofRealHom).roots :=
        (Polynomial.mem_roots (map_ofReal_ne_zero hpu_ne)).mpr
          (by rw [hb, Polynomial.map_mul, Polynomial.IsRoot, eval_mul, hrev, zero_mul])
      linarith [hps_roots z hz_ps, hpu_roots z hz_pu]
    have hr_unit : IsUnit r := by
      have hrC : r = C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg0
      have hne0 : r.coeff 0 ≠ 0 := fun h ↦ hr_ne (by rw [hrC, h, map_zero])
      rw [hrC]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne0)
    obtain ⟨ur, hur⟩ := hr_unit
    have hbez : r = ps * EuclideanDomain.gcdA ps pu + pu * EuclideanDomain.gcdB ps pu :=
      EuclideanDomain.gcd_eq_gcd_ab ps pu
    have hinv : (↑(ur⁻¹) : ℝ[X]) * r = 1 := by
      rw [← hur]
      exact_mod_cast Units.inv_mul ur
    refine ⟨(↑(ur⁻¹) : ℝ[X]) * EuclideanDomain.gcdA ps pu,
      (↑(ur⁻¹) : ℝ[X]) * EuclideanDomain.gcdB ps pu, ?_⟩
    calc (↑(ur⁻¹) : ℝ[X]) * EuclideanDomain.gcdA ps pu * ps +
          (↑(ur⁻¹) : ℝ[X]) * EuclideanDomain.gcdB ps pu * pu
        = (↑(ur⁻¹) : ℝ[X]) * (ps * EuclideanDomain.gcdA ps pu +
            pu * EuclideanDomain.gcdB ps pu) := by ring
      _ = (↑(ur⁻¹) : ℝ[X]) * r := by rw [← hbez]
      _ = 1 := hinv
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (euclideanMatrixCLM A).toLinearMap
  let Linv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (euclideanMatrixCLM (unimodularInvMatrix A)).toLinearMap
  have hL_p : Polynomial.aeval L p = 0 := by
    have hself : Polynomial.aeval AR AR.charpoly = 0 := Matrix.aeval_self_charpoly AR
    let e := EuclideanSpace.equiv (Fin n) ℝ
    have hconj : ∀ q : ℝ[X], Polynomial.aeval L q =
        e.symm.toLinearMap.comp ((Polynomial.aeval AR q).toLin'.comp e.toLinearMap) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ ih₁ ih₂ =>
        ext v; simp [ih₁, ih₂]
      | monomial k c =>
        have hpow : ∀ m : ℕ, L ^ m =
            e.symm.toLinearMap.comp ((AR ^ m).toLin'.comp e.toLinearMap) := fun m ↦ by
          induction m with
          | zero => ext v i; simp [e]
          | succ m ihm =>
            ext v i
            rw [pow_succ', pow_succ', mul_apply_eq_comp, ihm]
            simp only [L, e, LinearMap.comp_apply, LinearEquiv.coe_coe,
              ContinuousLinearMap.coe_coe, euclideanMatrixCLM_apply, Matrix.toLin'_apply]
            change (Matrix.mulVec AR (Matrix.mulVec (AR ^ m) v.ofLp)) i =
              (Matrix.mulVec (AR * AR ^ m) v.ofLp) i
            rw [Matrix.mulVec_mulVec]
        ext v i
        simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
          LinearMap.smul_apply, one_apply_eq_self, hpow, LinearMap.comp_apply]
        simp only [LinearEquiv.coe_coe, Matrix.toLin'_apply, PiLp.smul_apply, smul_eq_mul]
        change c * (Matrix.mulVec (AR ^ k) v.ofLp) i =
          (Matrix.mulVec (c • (1 : Matrix (Fin n) (Fin n) ℝ) * AR ^ k) v.ofLp) i
        rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec]
        rfl
    rw [hconj p, hself]
    ext v i; simp
  have hps_pu_zero : Polynomial.aeval L (ps * pu) = 0 := by
    have hu_unit : IsUnit (Polynomial.aeval L (u : ℝ[X])) :=
      (u.map (Polynomial.aeval L).toRingHom.toMonoidHom).isUnit
    have h0 : Polynomial.aeval L (ps * pu) * Polynomial.aeval L (u : ℝ[X]) = 0 := by
      rw [← map_mul, hu_eq, hL_p]
    obtain ⟨v, hv⟩ := hu_unit
    have h1 := congrArg (· * (v⁻¹ : (Module.End ℝ (EuclideanSpace ℝ (Fin n)))ˣ).val) h0
    have hv_inv : v.val * (v⁻¹ : (Module.End ℝ (EuclideanSpace ℝ (Fin n)))ˣ).val = 1 :=
      Units.mul_inv v
    rw [← hv, mul_assoc, hv_inv, mul_one, zero_mul] at h1
    exact h1
  let Fs : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (Polynomial.aeval L ps)
  let Fu : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker (Polynomial.aeval L pu)
  have hcompl : IsCompl Fs Fu := by
    obtain ⟨a, b, hab⟩ := hcop
    have hbez : Polynomial.aeval L a * Polynomial.aeval L ps +
        Polynomial.aeval L b * Polynomial.aeval L pu = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
    constructor
    · rw [Submodule.disjoint_def]
      intro v hvs hvu
      have h1 := LinearMap.congr_fun hbez v
      simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self,
        LinearMap.mem_ker.mp hvs, LinearMap.mem_ker.mp hvu, map_zero, add_zero] at h1
      exact h1.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have h1 := LinearMap.congr_fun hbez v
      simp only [LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self] at h1
      rw [← h1, add_comm]
      refine Submodule.add_mem_sup ?_ ?_
      · exact LinearMap.mem_ker.mpr (by
          have : Polynomial.aeval L ps * (Polynomial.aeval L b * Polynomial.aeval L pu) = 0 := by
            rw [← map_mul, ← map_mul, show ps * (b * pu) = b * (ps * pu) by ring,
              map_mul, hps_pu_zero, mul_zero]
          simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun this v)
      · exact LinearMap.mem_ker.mpr (by
          have : Polynomial.aeval L pu * (Polynomial.aeval L a * Polynomial.aeval L ps) = 0 := by
            rw [← map_mul, ← map_mul, show pu * (a * ps) = a * (ps * pu) by ring,
              map_mul, hps_pu_zero, mul_zero]
          simpa only [mul_apply_eq_comp, LinearMap.zero_apply] using LinearMap.congr_fun this v)
  have hLLinv : L.comp Linv = LinearMap.id ∧ Linv.comp L = LinearMap.id := by
    constructor
    · refine LinearMap.ext fun v ↦ ?_
      change ((euclideanMatrixCLM A).comp (euclideanMatrixCLM (unimodularInvMatrix A))) v = v
      rw [← euclideanMatrixCLM_mul, mul_unimodularInvMatrix_of_abs_det_eq_one hA,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
    · refine LinearMap.ext fun v ↦ ?_
      change ((euclideanMatrixCLM (unimodularInvMatrix A)).comp (euclideanMatrixCLM A)) v = v
      rw [← euclideanMatrixCLM_mul, unimodularInvMatrix_mul_of_abs_det_eq_one hA,
        euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
  have hcomm_L : ∀ q : ℝ[X], L.comp (Polynomial.aeval L q) = (Polynomial.aeval L q).comp L :=
    fun q ↦ by
      have : Polynomial.aeval L (X * q) = Polynomial.aeval L (q * X) := by rw [mul_comm]
      exact (by simpa only [map_mul, aeval_X] using this :
        L * Polynomial.aeval L q = Polynomial.aeval L q * L)
  have hcomm_Linv : ∀ q : ℝ[X],
      Linv.comp (Polynomial.aeval L q) = (Polynomial.aeval L q).comp Linv := fun q ↦ by
    calc Linv.comp (Polynomial.aeval L q)
        = (Linv.comp (Polynomial.aeval L q)).comp (L.comp Linv) := by
            rw [hLLinv.1, LinearMap.comp_id]
      _ = Linv.comp (((Polynomial.aeval L q).comp L).comp Linv) := by rfl
      _ = Linv.comp ((L.comp (Polynomial.aeval L q)).comp Linv) := by rw [hcomm_L q]
      _ = (Linv.comp L).comp ((Polynomial.aeval L q).comp Linv) := by rfl
      _ = (Polynomial.aeval L q).comp Linv := by rw [hLLinv.2, LinearMap.id_comp]
  have hFs_inv : Submodule.map L Fs = Fs := by
    ext v
    simp only [Submodule.mem_map, Fs, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := LinearMap.congr_fun (hcomm_L ps) w
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hw, map_zero]
    · intro hv
      refine ⟨Linv v, ?_, by simpa using LinearMap.congr_fun hLLinv.1 v⟩
      have h1 := LinearMap.congr_fun (hcomm_Linv ps) v
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hv, map_zero]
  have hFu_inv : Submodule.map Linv Fu = Fu := by
    ext v
    simp only [Submodule.mem_map, Fu, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := LinearMap.congr_fun (hcomm_Linv pu) w
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hw, map_zero]
    · intro hv
      refine ⟨L v, ?_, by simpa using LinearMap.congr_fun hLLinv.2 v⟩
      have h1 := LinearMap.congr_fun (hcomm_L pu) v
      simp only [LinearMap.comp_apply] at h1
      rw [← h1, hv, map_zero]
  -- Choose a contraction rate `lam ∈ (0, 1)` strictly greater than all `‖μ‖` (for `ps`)
  -- and all `‖μ⁻¹‖` (for `pu`).
  let ls : List ℂ := (ps.map Complex.ofRealHom).roots.toList
  let lu : List ℂ := (pu.map Complex.ofRealHom).roots.toList
  let lu_inv : List ℂ := lu.map Inv.inv
  let all_r : List ℝ := (ls.map norm) ++ (lu_inv.map norm)
  let rmax : ℝ := all_r.foldr max (1 / 2)
  have hrmax_ge : 1 / 2 ≤ rmax := by
    dsimp only [rmax]
    induction all_r with
    | nil => exact le_rfl
    | cons a s ih => exact ih.trans (le_max_right a _)
  have hrmax_lt : rmax < 1 := by
    have hall_lt : ∀ x ∈ all_r, x < 1 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h1
        exact hps_roots z (Multiset.mem_toList.mp hz)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h2
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ (hpu_roots z (Multiset.mem_toList.mp hz))
    have hfold_lt : ∀ l : List ℝ, (∀ x ∈ l, x < 1) → l.foldr max (1 / 2) < 1 := by
      intro l
      induction l with
      | nil => intro _; norm_num
      | cons a s ih =>
        intro hl
        exact max_lt (hl a (List.mem_cons_self ..))
          (ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx))
    exact hfold_lt all_r hall_lt
  have hle_foldr : ∀ (l : List ℝ) (x : ℝ), x ∈ l → x ≤ l.foldr max (1 / 2) := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a s ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_max_left _ _
      · exact (ih hx').trans (le_max_right _ _)
  let lam : ℝ := (rmax + 1) / 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  have hls_lt : ∀ μ ∈ ls, ‖μ‖ < lam := fun μ hμ ↦ by
    have hle : ‖μ‖ ≤ rmax := hle_foldr all_r ‖μ‖
      (List.mem_append_left _ (List.mem_map_of_mem hμ))
    dsimp only [lam]; linarith
  have hlu_inv_lt : ∀ μ ∈ lu_inv, ‖μ‖ < lam := fun μ hμ ↦ by
    have hle : ‖μ‖ ≤ rmax := hle_foldr all_r ‖μ‖
      (List.mem_append_right _ (List.mem_map_of_mem hμ))
    dsimp only [lam]; linarith
  let TC := complexMatrixCLM A
  let TCinv := complexMatrixCLM (unimodularInvMatrix A)
  have hTC_mul : TC.comp TCinv = ContinuousLinearMap.id ℂ _ := by
    rw [complexMatrixCLM_mul, mul_unimodularInvMatrix_of_abs_det_eq_one hA, complexMatrixCLM_one]
  have hTC_mul' : TCinv.comp TC = ContinuousLinearMap.id ℂ _ := by
    rw [complexMatrixCLM_mul, unimodularInvMatrix_mul_of_abs_det_eq_one hA, complexMatrixCLM_one]
  obtain ⟨Cs, hCs_ge, hCs⟩ := exists_contraction_const_of_aeval_list_prod TC hlam_pos ls hls_lt
  obtain ⟨Cu, hCu_ge, hCu⟩ :=
    exists_contraction_const_of_aeval_list_prod TCinv hlam_pos lu_inv hlu_inv_lt
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ (x i : ℂ)
  have hι_norm : ∀ x, ‖ι x‖ = ‖x‖ := fun x ↦ by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ι]
  have hι_pow : ∀ (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ((complexMatrixCLM M) ^ k) (ι x) = ι (euclideanMatrixCLM (M ^ k) x) := fun M k x ↦ by
    rw [← complexMatrixCLM_pow]
    ext i
    simp only [complexMatrixCLM_apply, euclideanMatrixCLM_apply, Matrix.mulVec, dotProduct, ι,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Matrix.map_apply]
  have hFs_contract : ∀ k : ℕ, ∀ v ∈ Fs,
      ‖euclideanMatrixCLM (A ^ k) v‖ ≤ Cs * lam ^ k * ‖v‖ := by
    intro k v hv
    have hv_ker : (Polynomial.aeval TC.toLinearMap (ps.map Complex.ofRealHom)) (ι v) = 0 := by
      have h1 := aeval_complexMatrixCLM_of_real_map A ps v
      dsimp only at h1
      rw [h1, LinearMap.mem_ker.mp hv]
      ext i; simp
    have hsplit := (IsAlgClosed.splits (ps.map Complex.ofRealHom)).eq_prod_roots
    have hlc_ne : (ps.map Complex.ofRealHom).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (map_ofReal_ne_zero hps_ne)
    have hprod_eq : (ps.map Complex.ofRealHom) =
        C (ps.map Complex.ofRealHom).leadingCoeff * (ls.map fun μ ↦ X - C μ).prod := by
      conv_lhs => rw [hsplit]
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hprod_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self] at hv_ker
    have hv_list : (Polynomial.aeval TC.toLinearMap (ls.map fun μ ↦ X - C μ).prod) (ι v) = 0 :=
      (smul_eq_zero.mp hv_ker).resolve_left hlc_ne
    have hbound := hCs (ι v) hv_list k
    rw [hι_pow A k v, hι_norm, hι_norm] at hbound
    exact hbound
  have hFu_contract : ∀ k : ℕ, ∀ w ∈ Fu,
      ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) w‖ ≤ Cu * lam ^ k * ‖w‖ := by
    intro k w hw
    have hw_ker : (Polynomial.aeval TC.toLinearMap (pu.map Complex.ofRealHom)) (ι w) = 0 := by
      have h1 := aeval_complexMatrixCLM_of_real_map A pu w
      dsimp only at h1
      rw [h1, LinearMap.mem_ker.mp hw]
      ext i; simp
    have hsplit := (IsAlgClosed.splits (pu.map Complex.ofRealHom)).eq_prod_roots
    have hlc_ne : (pu.map Complex.ofRealHom).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (map_ofReal_ne_zero hpu_ne)
    have hprod_eq : (pu.map Complex.ofRealHom) =
        C (pu.map Complex.ofRealHom).leadingCoeff * (lu.map fun μ ↦ X - C μ).prod := by
      conv_lhs => rw [hsplit]
      congr 1
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [hprod_eq, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self] at hw_ker
    have hw_lu : (Polynomial.aeval TC.toLinearMap (lu.map fun μ ↦ X - C μ).prod) (ι w) = 0 :=
      (smul_eq_zero.mp hw_ker).resolve_left hlc_ne
    have hlu_ne : ∀ μ ∈ lu, μ ≠ 0 := fun μ hμ ↦
      norm_pos_iff.mp (zero_lt_one.trans (hpu_roots μ (Multiset.mem_toList.mp hμ)))
    -- Transfer `∏ (TC - μ I) z = 0` to `∏ (TCinv - μ⁻¹ I) z = 0`
    have htransfer : ∀ (l : List ℂ), (∀ μ ∈ l, μ ≠ 0) →
        ∀ z : EuclideanSpace ℂ (Fin n),
        (Polynomial.aeval TC.toLinearMap (l.map fun μ ↦ X - C μ).prod) z = 0 →
        (Polynomial.aeval TCinv.toLinearMap
          ((l.map Inv.inv).map fun μ ↦ X - C μ).prod) z = 0 := by
      intro l
      induction l with
      | nil => intro _ z hz; simpa using hz
      | cons μ l' ih =>
        intro hl' z hz
        have hμ_ne : μ ≠ 0 := hl' μ (List.mem_cons_self ..)
        have hfact : ∀ x,
            TC (TCinv x - μ⁻¹ • x) = (-μ⁻¹) • (TC x - μ • x) := fun x ↦ by
          rw [map_sub, map_smul, show TC (TCinv x) = x from DFunLike.congr_fun hTC_mul x,
            smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul]
          abel
        have hstep : Polynomial.aeval TC.toLinearMap
            ((X - C μ) * (l'.map fun α ↦ X - C α).prod) z = 0 := by simpa using hz
        have hstep' : (Polynomial.aeval TC.toLinearMap (l'.map fun α ↦ X - C α).prod)
            (TC z - μ • z) = 0 := by
          have hcomm : Polynomial.aeval TC.toLinearMap (l'.map fun α ↦ X - C α).prod *
              Polynomial.aeval TC.toLinearMap (X - C μ) =
              Polynomial.aeval TC.toLinearMap (X - C μ) *
              Polynomial.aeval TC.toLinearMap (l'.map fun α ↦ X - C α).prod := by
            rw [← map_mul, ← map_mul, mul_comm]
          have h1 := LinearMap.congr_fun hcomm z
          simp only [mul_apply_eq_comp] at h1
          have hlin : (Polynomial.aeval TC.toLinearMap (X - C μ)) z = TC z - μ • z := by
            simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
              LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
              ContinuousLinearMap.coe_coe]
          rw [← hlin, h1]
          simpa only [map_mul, mul_apply_eq_comp] using hstep
        have hTC_comm : ∀ q : ℂ[X], TC.toLinearMap.comp (Polynomial.aeval TC.toLinearMap q) =
            (Polynomial.aeval TC.toLinearMap q).comp TC.toLinearMap := fun q ↦ by
          have h : Polynomial.aeval TC.toLinearMap (X * q) =
              Polynomial.aeval TC.toLinearMap (q * X) := by rw [mul_comm]
          exact (by simpa only [map_mul, aeval_X] using h :
            TC.toLinearMap * Polynomial.aeval TC.toLinearMap q =
              Polynomial.aeval TC.toLinearMap q * TC.toLinearMap)
        have hTC_inj : Function.Injective TC := fun x y hxy ↦ by
          have := congrArg TCinv hxy
          simpa [show ∀ u, TCinv (TC u) = u from DFunLike.congr_fun hTC_mul'] using this
        have hker_inv : (Polynomial.aeval TC.toLinearMap (l'.map fun α ↦ X - C α).prod)
            (TCinv z - μ⁻¹ • z) = 0 := by
          apply hTC_inj
          rw [map_zero]
          have h1 := LinearMap.congr_fun (hTC_comm (l'.map fun α ↦ X - C α).prod)
            (TCinv z - μ⁻¹ • z)
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h1
          rw [h1, hfact z, map_smul, hstep', smul_zero]
        have hih := ih (fun α hα ↦ hl' α (List.mem_cons_of_mem μ hα))
          (TCinv z - μ⁻¹ • z) hker_inv
        have hcomm2 :
            Polynomial.aeval TCinv.toLinearMap
                ((l'.map Inv.inv).map fun α ↦ X - C α).prod *
              Polynomial.aeval TCinv.toLinearMap (X - C μ⁻¹) =
            Polynomial.aeval TCinv.toLinearMap (X - C μ⁻¹) *
              Polynomial.aeval TCinv.toLinearMap
                ((l'.map Inv.inv).map fun α ↦ X - C α).prod := by
          rw [← map_mul, ← map_mul, mul_comm]
        have h2 := LinearMap.congr_fun hcomm2 z
        simp only [mul_apply_eq_comp] at h2
        have hlin2 : (Polynomial.aeval TCinv.toLinearMap (X - C μ⁻¹)) z =
            TCinv z - μ⁻¹ • z := by
          simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
            LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
            ContinuousLinearMap.coe_coe]
        simp only [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp]
        rw [← h2, hlin2]
        exact hih
    have hw_inv := htransfer lu hlu_ne (ι w) hw_lu
    have hbound := hCu (ι w) hw_inv k
    rw [hι_pow (unimodularInvMatrix A) k w, hι_norm, hι_norm] at hbound
    exact hbound
  -- Show `Fs ≠ ⊥` and `Fu ≠ ⊥` using a nonzero lattice vector `e₀ ∈ ℤ^n \ {0}`
  let e₀ : EuclideanSpace ℝ (Fin n) := euclideanIntCastHom n (Pi.single ⟨0, hn⟩ 1)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrFun (congrArg WithLp.ofLp h0) ⟨0, hn⟩
    simp [e₀, euclideanIntCastHom_apply] at this
  have hFs_ne : Fs ≠ ⊥ := by
    intro hbot
    have hFu_top : Fu = ⊤ := by
      have := hcompl.sup_eq_top
      rwa [hbot, bot_sup_eq] at this
    have he₀_Fu : e₀ ∈ Fu := by rw [hFu_top]; trivial
    have hlim :
        Filter.Tendsto (fun k : ℕ ↦ Cu * lam ^ k * ‖e₀‖) Filter.atTop (𝓝 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ ↦ lam ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt
      simpa using ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim 1 one_pos).imp fun k hk ↦ hk k le_rfl
    have hle :
        ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) e₀‖ ≤ Cu * lam ^ k * ‖e₀‖ :=
      hFu_contract k e₀ he₀_Fu
    have hge : 1 ≤ ‖euclideanMatrixCLM (unimodularInvMatrix A ^ k) e₀‖ := by
      apply one_le_norm_of_mem_euclideanIntLattice_ne_zero
      · exact euclideanMatrixCLM_mem_euclideanIntLattice _
          (euclideanIntCastHom_mem_euclideanIntLattice n _)
      · intro h0
        have hmul_id : A ^ k * unimodularInvMatrix A ^ k = 1 := by
          rw [← Commute.mul_pow (by
            rw [Commute, SemiconjBy, mul_unimodularInvMatrix_of_abs_det_eq_one hA,
              unimodularInvMatrix_mul_of_abs_det_eq_one hA]),
            mul_unimodularInvMatrix_of_abs_det_eq_one hA, one_pow]
        have hback : euclideanMatrixCLM (A ^ k)
            (euclideanMatrixCLM (unimodularInvMatrix A ^ k) e₀) = e₀ := by
          rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, hmul_id,
            euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
        rw [h0, map_zero] at hback
        exact he₀_ne hback.symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    linarith
  have hFu_ne : Fu ≠ ⊥ := by
    intro hbot
    have hFs_top : Fs = ⊤ := by
      have := hcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at this
    have he₀_Fs : e₀ ∈ Fs := by rw [hFs_top]; trivial
    have hlim :
        Filter.Tendsto (fun k : ℕ ↦ Cs * lam ^ k * ‖e₀‖) Filter.atTop (𝓝 0) := by
      have hpow : Filter.Tendsto (fun k : ℕ ↦ lam ^ k) Filter.atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt
      simpa using ((tendsto_const_nhds.mul hpow).mul tendsto_const_nhds)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim 1 one_pos).imp fun k hk ↦ hk k le_rfl
    have hle : ‖euclideanMatrixCLM (A ^ k) e₀‖ ≤ Cs * lam ^ k * ‖e₀‖ :=
      hFs_contract k e₀ he₀_Fs
    have hge : 1 ≤ ‖euclideanMatrixCLM (A ^ k) e₀‖ := by
      apply one_le_norm_of_mem_euclideanIntLattice_ne_zero
      · exact euclideanMatrixCLM_mem_euclideanIntLattice _
          (euclideanIntCastHom_mem_euclideanIntLattice n _)
      · intro h0
        have hmul_id : unimodularInvMatrix A ^ k * A ^ k = 1 := by
          rw [← Commute.mul_pow (by
            rw [Commute, SemiconjBy, mul_unimodularInvMatrix_of_abs_det_eq_one hA,
              unimodularInvMatrix_mul_of_abs_det_eq_one hA]),
            unimodularInvMatrix_mul_of_abs_det_eq_one hA, one_pow]
        have hback : euclideanMatrixCLM (unimodularInvMatrix A ^ k)
            (euclideanMatrixCLM (A ^ k) e₀) = e₀ := by
          rw [← ContinuousLinearMap.comp_apply, ← euclideanMatrixCLM_mul, hmul_id,
            euclideanMatrixCLM_one, ContinuousLinearMap.id_apply]
        rw [h0, map_zero] at hback
        exact he₀_ne hback.symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    linarith
  let C : ℝ := max Cs Cu
  refine ⟨Fs, Fu, C, lam, hA, hCs_ge.trans (le_max_left _ _), hlam_pos, hlam_lt, hcompl,
    hFs_ne, hFu_ne, hFs_inv, hFu_inv, ?_, ?_⟩
  · intro k v hv
    exact (hFs_contract k v hv).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cs Cu) (pow_nonneg hlam_pos.le k)) (norm_nonneg v))
  · intro k w hw
    exact (hFu_contract k w hw).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right Cs Cu) (pow_nonneg hlam_pos.le k))
        (norm_nonneg w))

/-- Transfer of hyperbolicity: if `A * P = P * B` with `P.det ≠ 0`, `|A.det| = 1`, and `B ^ m`
has no unit-circle eigenvalues, then `IsEuclideanHyperbolicMatrix A`. -/
theorem isEuclideanHyperbolicMatrix_of_conj_pow {n : ℕ} (hn : 1 ≤ n)
    {A P B : Matrix (Fin n) (Fin n) ℤ} (hA : |A.det| = 1) (hP : P.det ≠ 0)
    (hAP : A * P = P * B) {m : ℕ}
    (hno : ∀ μ ∈ ((B ^ m).map (Int.castRingHom ℂ)).charpoly.roots, ‖μ‖ ≠ 1) :
    IsEuclideanHyperbolicMatrix A := by
  apply isEuclideanHyperbolicMatrix_of_no_unit_circle_eigenvalue hn hA
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (Int.castRingHom ℂ)
  let PC : Matrix (Fin n) (Fin n) ℂ := P.map (Int.castRingHom ℂ)
  let BC : Matrix (Fin n) (Fin n) ℂ := B.map (Int.castRingHom ℂ)
  have hPC_det : PC.det ≠ 0 := by
    have hmap := RingHom.map_det (Int.castRingHom ℂ) P
    change (P.det : ℂ) = PC.det at hmap
    rw [← hmap]
    exact_mod_cast hP
  have hAP_C : AC * PC = PC * BC := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix hAP
    rw [map_mul, map_mul] at h
    simpa [AC, PC, BC] using h
  have hchar_eq : AC.charpoly = BC.charpoly := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Matrix.eval_charpoly]
    have hmul : (Matrix.scalar (Fin n) t - AC) * PC = PC * (Matrix.scalar (Fin n) t - BC) := by
      rw [sub_mul, mul_sub, hAP_C]
      congr 1
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm PC.det] at hdet
    exact mul_right_cancel₀ hPC_det hdet
  intro μ hμ hnorm
  have hμB : μ ∈ BC.charpoly.roots := by rwa [← hchar_eq]
  have hevB : (Matrix.scalar (Fin n) μ - BC).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots BC.charpoly_monic.ne_zero).mp hμB
  have hfactor : Matrix.scalar (Fin n) (μ ^ m) - BC ^ m =
      (Matrix.scalar (Fin n) μ - BC) *
        ∑ j ∈ Finset.range m, Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC ^ j := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range m,
        Matrix.scalar (Fin n) μ * (Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC ^ j) =
        ∑ j ∈ Finset.range m, Matrix.scalar (Fin n) (μ ^ (m - j)) * BC ^ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < m := Finset.mem_range.mp hj
      rw [← mul_assoc, ← map_mul, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
    have h2 : ∑ j ∈ Finset.range m,
        BC * (Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC ^ j) =
        ∑ j ∈ Finset.range m, Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : BC * Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) =
          Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC := by
        ext i k; simp [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
      rw [← mul_assoc, hc, mul_assoc, ← pow_succ']
    rw [h1, h2]
    let f : ℕ → Matrix (Fin n) (Fin n) ℂ :=
      fun j ↦ Matrix.scalar (Fin n) (μ ^ (m - j)) * BC ^ j
    have hsub_sum : ∑ j ∈ Finset.range m, (f j - f (j + 1)) = f 0 - f m := by
      have := Finset.sum_range_sub' f m
      simpa using this
    have hlhs_eq : ∑ j ∈ Finset.range m, Matrix.scalar (Fin n) (μ ^ (m - j)) * BC ^ j -
        ∑ j ∈ Finset.range m, Matrix.scalar (Fin n) (μ ^ (m - 1 - j)) * BC ^ (j + 1) =
        ∑ j ∈ Finset.range m, (f j - f (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f]
      rw [show m - 1 - j = m - (j + 1) by omega]
    rw [hlhs_eq, hsub_sum]
    simp [f]
  have hBm_map : (B ^ m).map (Int.castRingHom ℂ) = BC ^ m := by
    have := RingHom.map_pow (Int.castRingHom ℂ).mapMatrix B m
    simpa [BC] using this
  have hμm_root : μ ^ m ∈ ((B ^ m).map (Int.castRingHom ℂ)).charpoly.roots := by
    rw [hBm_map]
    refine (Polynomial.mem_roots (BC ^ m).charpoly_monic.ne_zero).mpr ?_
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hfactor, Matrix.det_mul, hevB, zero_mul]
  have hnorm_m : ‖μ ^ m‖ = 1 := by rw [norm_pow, hnorm, one_pow]
  exact hno (μ ^ m) hμm_root hnorm_m

end RealHyperbolicSplitting

end Dynamics

