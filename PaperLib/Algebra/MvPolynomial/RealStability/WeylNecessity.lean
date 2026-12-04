/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.MvPolynomial.RealStability.WeylSufficiency
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Polynomial

/-!
# Analytic and Algebraic Necessity Helpers for the Borcea–Brändén Theorem

This module establishes the Hurwitz sphere-minimum convergence lemma, the positive-integer grid
nonvanishing lemma, and the complexified Bernoulli test-polynomial evaluation and upper-half-plane
nonvanishing lemmas used in the necessity direction (`⇒`) of Borcea–Brändén's characterization of
linear real-stability preservers, proved entirely under standard Lean axioms.

## Main results

* `PaperLib.Polynomial.hurwitz_seq_ball_eval`: uniform limit nonvanishing for analytic sequences on
  closed discs.
* `PaperLib.MvPolynomial.exists_pos_nat_aeval_div_ne_zero`: positive-integer grid nonvanishing for
  nonzero multivariate polynomials.
* `PaperLib.MvPolynomial.weylSeriesOp_map_complex`: commutation of scalar extension `ℝ → ℂ` with
  `PaperLib.MvPolynomial.weylSeriesOp`.
* `PaperLib.MvPolynomial.eval_weylSeriesOp_prod_one_sub_pow`: exact action of `weylSeriesOp` on
  factorized Bernoulli powers `∏ i, (1 - a_i X_i)^{k_i}`.
* `PaperLib.MvPolynomial.eval_weylSeriesOp_bernoulli_ne_zero`: upper-half-plane nonvanishing of
  `weylSeriesOp` on high-degree Bernoulli powers under a real-stability-preserving operator.

## References

* J. Borcea and P. Brändén, *The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving
  stability*, Inventiones Mathematicae 177 (2009), no. 3, 541--569,
  `doi:10.1007/s00222-009-0189-3`.
* D. G. Wagner, *Multivariate stable polynomials: theory and applications*, Bulletin of the
  American Mathematical Society 48 (2010), no. 1, 53--84, `doi:10.1090/s0273-0979-2010-01321-5`.
* Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002,
  `doi:10.1093/oso/9780198534938.001.0001`.
* M. Marden, *Geometry of Polynomials*, American Mathematical Society, 1949,
  `doi:10.1090/surv/003`.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Hurwitz's nonvanishing principle for a univariate complex polynomial `g ≠ 0` approximated
uniformly on a closed disc `Metric.closedBall z₀ r` (`r > 0`) by holomorphic functions `F m` with
no zeros on that closed disc: `g.eval z₀ ≠ 0`. -/
lemma hurwitz_seq_ball_eval {g : ℂ[X]} (hg : g ≠ 0) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {F : ℕ → ℂ → ℂ}
    (hconv : TendstoUniformlyOn F (fun z ↦ g.eval z) Filter.atTop (Metric.closedBall z₀ r))
    (hdiff : ∀ᶠ m in Filter.atTop, DifferentiableOn ℂ (F m) (Metric.closedBall z₀ r))
    (hne : ∀ᶠ m in Filter.atTop, ∀ z ∈ Metric.closedBall z₀ r, F m z ≠ 0) :
    g.eval z₀ ≠ 0 := by
  intro hz₀
  let S : Finset ℝ := (g.roots.toFinset.erase z₀).image fun w ↦ ‖w - z₀‖
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ ∀ w ∈ Metric.sphere z₀ ρ, g.eval w ≠ 0 := by
    by_cases hS : S.Nonempty
    · have hm_pos : 0 < S.min' hS := by
        rcases Finset.mem_image.mp (S.min'_mem hS) with ⟨u, hu, heq⟩
        rw [← heq]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hu).1)
      refine ⟨min r (S.min' hS / 2), lt_min hr (half_pos hm_pos), min_le_left _ _,
        fun w hw hgw ↦ ?_⟩
      have hdist : ‖w - z₀‖ = min r (S.min' hS / 2) := by
        simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hwne : w ≠ z₀ := fun h ↦ by
        rw [h, sub_self, norm_zero] at hdist; linarith [lt_min hr (half_pos hm_pos)]
      have hle := S.min'_le _ (Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩)
      linarith [min_le_right r (S.min' hS / 2)]
    · refine ⟨r, hr, le_rfl, fun w hw hgw ↦ ?_⟩
      have hwne : w ≠ z₀ := fun h ↦ by rw [h, Metric.mem_sphere, dist_self] at hw; linarith
      exact hS ⟨‖w - z₀‖, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr
        ⟨hwne, Multiset.mem_toFinset.mpr ((_root_.Polynomial.mem_roots hg).mpr hgw)⟩, rfl⟩⟩
  rcases hρ_ex with ⟨ρ, hρ_pos, hρ_le, hρ_ne⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := (isCompact_sphere z₀ ρ).exists_isMinOn
    ⟨z₀ + (ρ : ℂ), by simp [abs_of_pos hρ_pos]⟩ g.continuous.norm.continuousOn
  set M : ℝ := ‖g.eval w₀‖
  have hM_pos : 0 < M := norm_pos_iff.mpr (hρ_ne w₀ hw₀_mem)
  have hclose_ev := Metric.tendstoUniformlyOn_iff.mp hconv (M / 2) (half_pos hM_pos)
  obtain ⟨m, hm_close, hm_diff, hm_ne⟩ := (hclose_ev.and (hdiff.and hne)).exists
  have hclose : ∀ z ∈ Metric.closedBall z₀ ρ, ‖F m z - g.eval z‖ < M / 2 := fun z hz ↦ by
    have := hm_close z (Metric.closedBall_subset_closedBall hρ_le hz)
    rwa [dist_comm, dist_eq_norm] at this
  have hinv_diff : DiffContOnCl ℂ (fun z ↦ (F m z)⁻¹) (Metric.ball z₀ ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hρ_pos.ne']
    intro z hz
    have hz_r := Metric.closedBall_subset_closedBall hρ_le hz
    exact ((hm_diff z hz_r).inv (hm_ne z hz_r)).mono
      (Metric.closedBall_subset_closedBall hρ_le)
  have hbound : ∀ z ∈ frontier (Metric.ball z₀ ρ), ‖(F m z)⁻¹‖ ≤ (M / 2)⁻¹ := fun z hz ↦ by
    rw [frontier_ball z₀ hρ_pos.ne'] at hz
    have htri : ‖g.eval z‖ ≤ ‖F m z‖ + ‖F m z - g.eval z‖ := by
      calc ‖g.eval z‖ = ‖F m z - (F m z - g.eval z)‖ := by congr 1; ring
        _ ≤ ‖F m z‖ + ‖F m z - g.eval z‖ := norm_sub_le _ _
    have hw0_le : M ≤ ‖g.eval z‖ := isMinOn_iff.mp hw₀_min z hz
    have hFge : M / 2 < ‖F m z‖ := by
      linarith [hw0_le, hclose z (Metric.sphere_subset_closedBall hz)]
    rw [norm_inv]
    exact inv_anti₀ (half_pos hM_pos) hFge.le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hinv_diff
    hbound (subset_closure (Metric.mem_ball_self hρ_pos))
  have h0_lt : ‖F m z₀‖ < M / 2 := by
    simpa [hz₀] using hclose z₀ (Metric.mem_closedBall_self hρ_pos.le)
  have h0_pos : 0 < ‖F m z₀‖ :=
    norm_pos_iff.mpr (hm_ne z₀ (Metric.mem_closedBall_self hr.le))
  rw [norm_inv, inv_le_inv₀ h0_pos (half_pos hM_pos)] at hmax
  linarith

end PaperLib.Polynomial

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section NecessityHelpers

/-- Given a nonzero multivariate polynomial `P : MvPolynomial σ ℝ` on a finite variable type `σ`
and nonzero complex numbers `w : σ → ℂ`, there exist positive integers `r : σ → ℕ` (`1 ≤ r i`)
such that `P(r_i / w_i) ≠ 0`. -/
lemma exists_pos_nat_aeval_div_ne_zero {σ : Type*} [Finite σ]
    {P : _root_.MvPolynomial σ ℝ} (hP : P ≠ 0) {w : σ → ℂ} (hw : ∀ i, w i ≠ 0) :
    ∃ r : σ → ℕ, (∀ i, 1 ≤ r i) ∧ aeval (fun i ↦ (r i : ℂ) / w i) P ≠ 0 := by
  classical
  cases nonempty_fintype σ
  have hfin : ∀ (n : ℕ) (Q : _root_.MvPolynomial (Fin n) ℝ), Q ≠ 0 →
      ∀ u : Fin n → ℂ, (∀ i, u i ≠ 0) →
        ∃ r : Fin n → ℕ, (∀ i, 1 ≤ r i) ∧ aeval (fun i ↦ (r i : ℂ) / u i) Q ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro Q hQ u _
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      have hQ_const : ∀ R : _root_.MvPolynomial (Fin 0) ℝ, R = C (constantCoeff R) := fun R ↦ by
        induction R using _root_.MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => rw [map_add, map_add]; exact congrArg₂ (· + ·) hp hq
        | mul_X _ i _ => exact Fin.elim0 i
      have hc0 : constantCoeff Q ≠ 0 := fun hc ↦ hQ (by rw [hQ_const Q, hc, C_0])
      rw [hQ_const Q, aeval_C]
      simpa using hc0
    | succ n ih =>
      intro Q hQ u hu
      obtain ⟨s₀, hs₀⟩ := _root_.MvPolynomial.support_nonempty.mpr hQ
      let k₀ : ℕ := s₀ (Fin.last n)
      let Q_k0 : _root_.MvPolynomial (Fin n) ℝ :=
        ∑ t ∈ Q.support.filter (fun t ↦ t (Fin.last n) = k₀),
          monomial (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ t j.castSucc) (Q.coeff t)
      have hQk0_ne : Q_k0 ≠ 0 := by
        intro h0
        let t₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ s₀ j.castSucc
        have hcoeff0 : Q_k0.coeff t₀ = 0 := by simp [h0]
        rw [show Q_k0 = _ from rfl, coeff_sum, Finset.sum_eq_single s₀] at hcoeff0
        · rw [coeff_monomial] at hcoeff0
          split_ifs at hcoeff0 with htriv
          · exact (_root_.MvPolynomial.mem_support_iff.mp hs₀) hcoeff0
          · exact htriv rfl
        · intro t ht hne
          rw [coeff_monomial]
          split_ifs with heq
          · exfalso; apply hne; ext i
            cases i using Fin.lastCases with
            | last =>
              have ht_k0 := (Finset.mem_filter.mp ht).2
              dsimp only [k₀] at ht_k0
              omega
            | cast j =>
              have := DFunLike.congr_fun heq j
              simpa [t₀] using this
          · rfl
        · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨hs₀, rfl⟩)).elim
      obtain ⟨r', hr'1, hr'_ne⟩ := ih Q_k0 hQk0_ne (fun j ↦ u j.castSucc) (fun j ↦ hu j.castSucc)
      let z' : Fin n → ℂ := fun j ↦ (r' j : ℂ) / u j.castSucc
      let g : _root_.Polynomial ℂ :=
        aeval (Function.update (fun k ↦ _root_.Polynomial.C (Fin.snoc z' 0 k))
          (Fin.last n) _root_.Polynomial.X) Q
      have hg_eval : ∀ ζ : ℂ,
          g.eval ζ = aeval (Function.update (Fin.snoc z' 0) (Fin.last n) ζ) Q := fun ζ ↦ by
        have h : ((_root_.Polynomial.aeval ζ).restrictScalars ℝ).comp
            (aeval (Function.update (fun k ↦ _root_.Polynomial.C (Fin.snoc z' 0 k))
              (Fin.last n) _root_.Polynomial.X)) =
            aeval (Function.update (Fin.snoc z' 0) (Fin.last n) ζ) :=
          _root_.MvPolynomial.algHom_ext fun k ↦ by
            by_cases hk : k = Fin.last n
            · subst hk; simp
            · simp [hk]
        simpa [g] using AlgHom.congr_fun h Q
      have hg_coeff : g.coeff k₀ = aeval z' Q_k0 := by
        dsimp only [g, Q_k0]
        conv_lhs => rw [Q.as_sum, map_sum, _root_.Polynomial.finsetSum_coeff]
        rw [map_sum]
        have hsplit : ∑ x ∈ Q.support,
            (aeval (Function.update (fun k ↦ _root_.Polynomial.C (Fin.snoc z' 0 k))
              (Fin.last n) _root_.Polynomial.X) (monomial x (Q.coeff x))).coeff k₀ =
            ∑ x ∈ Q.support.filter (fun t ↦ t (Fin.last n) = k₀),
              (aeval (Function.update (fun k ↦ _root_.Polynomial.C (Fin.snoc z' 0 k))
                (Fin.last n) _root_.Polynomial.X) (monomial x (Q.coeff x))).coeff k₀ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
          have hxk : x (Fin.last n) ≠ k₀ := fun hk ↦ hnot (Finset.mem_filter.mpr ⟨hx, hk⟩)
          rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_castSucc]
          simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
            Fin.snoc_castSucc]
          have hCprod : (∏ i : Fin n, _root_.Polynomial.C (z' i) ^ x i.castSucc) =
              _root_.Polynomial.C (∏ i : Fin n, z' i ^ x i.castSucc) := by
            rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm
          have halg : (algebraMap ℝ (_root_.Polynomial ℂ)) (Q.coeff x) =
              _root_.Polynomial.C (Q.coeff x : ℂ) := rfl
          rw [halg, hCprod, ← mul_assoc, ← map_mul, _root_.Polynomial.coeff_C_mul_X_pow]
          split_ifs with heq
          · exact absurd heq.symm hxk
          · rfl
        rw [hsplit]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxk : x (Fin.last n) = k₀ := (Finset.mem_filter.mp hx).2
        rw [aeval_monomial, aeval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc]
        simp only [Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _),
          Fin.snoc_castSucc, Finsupp.coe_equivFunOnFinite_symm]
        have hCprod : (∏ i : Fin n, _root_.Polynomial.C (z' i) ^ x i.castSucc) =
            _root_.Polynomial.C (∏ i : Fin n, z' i ^ x i.castSucc) := by
          rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ (map_pow _ _ _).symm
        have halg : (algebraMap ℝ (_root_.Polynomial ℂ)) (Q.coeff x) =
            _root_.Polynomial.C (Q.coeff x : ℂ) := rfl
        rw [halg, hCprod, ← mul_assoc, ← map_mul, _root_.Polynomial.coeff_C_mul_X_pow, hxk]
        simp
      have hg_ne : g ≠ 0 := fun h0 ↦ hr'_ne (by rw [← hg_coeff, h0]; simp)
      let R_roots : ℝ := (g.roots.map norm).sum
      let m_last : ℕ := 1 + Nat.ceil (R_roots * ‖u (Fin.last n)‖)
      have hm_pos : 1 ≤ m_last := by omega
      have hval_gt : R_roots < ‖(m_last : ℂ) / u (Fin.last n)‖ := by
        rw [norm_div, Complex.norm_natCast]
        have hu_pos : 0 < ‖u (Fin.last n)‖ := norm_pos_iff.mpr (hu (Fin.last n))
        rw [lt_div_iff₀ hu_pos]
        have hceil := Nat.le_ceil (R_roots * ‖u (Fin.last n)‖)
        have hm_cast : (m_last : ℝ) = 1 + (Nat.ceil (R_roots * ‖u (Fin.last n)‖) : ℝ) := by
          dsimp [m_last]; push_cast; rfl
        linarith
      have hg_eval_ne : g.eval ((m_last : ℂ) / u (Fin.last n)) ≠ 0 := fun h0 ↦ by
        have hmem : (m_last : ℂ) / u (Fin.last n) ∈ g.roots :=
          (_root_.Polynomial.mem_roots hg_ne).mpr h0
        have hle : ‖(m_last : ℂ) / u (Fin.last n)‖ ≤ R_roots :=
          Multiset.single_le_sum
            (fun x hx ↦ by rcases Multiset.mem_map.mp hx with ⟨v, _, rfl⟩; exact norm_nonneg v)
            _ (Multiset.mem_map_of_mem norm hmem)
        linarith
      refine ⟨Fin.snoc r' m_last, fun i ↦ by
        cases i using Fin.lastCases with
        | last => simpa using hm_pos
        | cast j => simpa using hr'1 j, ?_⟩
      rw [hg_eval] at hg_eval_ne
      convert hg_eval_ne using 2
      ext i
      cases i using Fin.lastCases <;> simp [z']
  let e := Fintype.equivFin σ
  have hRe : _root_.MvPolynomial.rename e P ≠ 0 := fun h0 ↦
    hP (by simpa [rename_rename, e.symm_comp_self] using
      congrArg (_root_.MvPolynomial.rename e.symm) h0)
  obtain ⟨r_fin, hr1, hr_ne⟩ := hfin (Fintype.card σ) (_root_.MvPolynomial.rename e P) hRe
    (fun i ↦ w (e.symm i)) (fun i ↦ hw (e.symm i))
  refine ⟨fun s ↦ r_fin (e s), fun s ↦ hr1 (e s), ?_⟩
  rw [aeval_rename] at hr_ne
  convert hr_ne using 2
  ext s; simp

/-- Scalar extension from `ℝ` to `ℂ` commutes with `weylSeriesOp`. -/
lemma weylSeriesOp_map_complex {σ : Type*} [Finite σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) (p : _root_.MvPolynomial σ ℝ) :
    _root_.MvPolynomial.map (algebraMap ℝ ℂ) (weylSeriesOp c p) =
      weylSeriesOp (c.mapRange (algebraMap ℝ ℂ) (map_zero _))
        (_root_.MvPolynomial.map (algebraMap ℝ ℂ) p) := by
  classical
  cases nonempty_fintype σ
  have hpd : ∀ (β : σ →₀ ℕ) (q : _root_.MvPolynomial σ ℝ),
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) (weylPderivMonomial ℝ β q) =
        weylPderivMonomial ℂ β (_root_.MvPolynomial.map (algebraMap ℝ ℂ) q) := by
    intro β q
    induction q using _root_.MvPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
    | monomial γ a =>
      rw [map_monomial, weylPderivMonomial_monomial_fintype,
        weylPderivMonomial_monomial_fintype, map_monomial]
      congr 1; simp
  rw [weylSeriesOp_def, weylSeriesOp_def, Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.mulLeft_apply, map_mul, map_monomial, hpd]

private lemma weylPderivMonomial_mul_of_pderiv_eq_zero {σ : Type*}
    (β : σ →₀ ℕ) (r_p : _root_.MvPolynomial σ ℂ)
    (hr_ann : ∀ j ∈ β.support, _root_.MvPolynomial.pderiv j r_p = 0)
    (q_p : _root_.MvPolynomial σ ℂ) :
    weylPderivMonomial ℂ β (r_p * q_p) = r_p * weylPderivMonomial ℂ β q_p := by
  classical
  have hind_b : ∀ γ : σ →₀ ℕ, γ.support ⊆ β.support →
      ∀ q_p : _root_.MvPolynomial σ ℂ,
        weylPderivMonomial ℂ γ (r_p * q_p) = r_p * weylPderivMonomial ℂ γ q_p := by
    intro γ
    induction γ using Finsupp.induction with
    | zero => simp
    | single_add j e γ' hjγ' he0 ihγ =>
      intro hsub q_p
      have hj_mem : j ∈ β.support :=
        hsub (Finsupp.mem_support_iff.mpr (by simp [Finsupp.notMem_support_iff.mp hjγ', he0]))
      have hsub' : γ'.support ⊆ β.support := fun x hx ↦
        hsub (Finsupp.mem_support_iff.mpr fun h0 ↦ by
          by_cases hxj : x = j
          · subst hxj; exact hjγ' hx
          · simp [hxj, Finsupp.mem_support_iff.mp hx] at h0)
      rw [weylPderivMonomial_add, weylPderivMonomial_single, mul_apply_eq_comp,
        ihγ hsub', mul_apply_eq_comp]
      clear ihγ hsub hsub' he0
      induction e with
      | zero => simp
      | succ e' ihe =>
        rw [pow_succ', mul_apply_eq_comp, ihe, weylPderiv_apply,
          _root_.MvPolynomial.pderiv_mul, hr_ann j hj_mem, zero_mul, zero_add]
        conv_rhs => rw [mul_apply_eq_comp, weylPderiv_apply]
  exact hind_b β Finset.Subset.rfl q_p

private lemma weylPderiv_pow_one_sub_C_mul_X_pow {σ : Type*}
    (i₁ : σ) (a_val : ℂ) :
    ∀ (d m : ℕ), d ≤ m →
      (weylPderiv ℂ i₁ ^ d) ((1 - C a_val * X i₁ : _root_.MvPolynomial σ ℂ) ^ m) =
        C ((-a_val) ^ d * (m.descFactorial d : ℂ)) * (1 - C a_val * X i₁) ^ (m - d) := by
  classical
  intro d
  induction d with
  | zero => intro m _; simp
  | succ d ihd =>
    intro m hdm
    have hd_lt : d < m := Nat.lt_of_succ_le hdm
    rw [pow_succ', mul_apply_eq_comp, ihd m hd_lt.le, weylPderiv_apply,
      _root_.MvPolynomial.pderiv_C_mul]
    obtain ⟨r_m, hrm⟩ : ∃ r_m, m - d = r_m + 1 := ⟨m - d - 1, by omega⟩
    rw [hrm, _root_.MvPolynomial.pderiv_pow, Nat.add_sub_cancel, map_sub, pderiv_one,
      _root_.MvPolynomial.pderiv_C_mul, _root_.MvPolynomial.pderiv_X_self, mul_one, zero_sub]
    have hsub2 : m - (d + 1) = r_m := by omega
    rw [hsub2, Nat.descFactorial_succ, show m - d = r_m + 1 from hrm]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, map_pow,
      map_mul, map_neg, map_add, map_one, map_natCast]
    ring

private lemma pderiv_finset_prod_eq_zero {σ : Type*} (i₁ : σ)
    (S : Finset σ) (fn : σ → _root_.MvPolynomial σ ℂ)
    (hfn : ∀ x ∈ S, _root_.MvPolynomial.pderiv i₁ (fn x) = 0) :
    _root_.MvPolynomial.pderiv i₁ (∏ x ∈ S, fn x) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hxS ihS =>
    rw [Finset.prod_insert hxS, _root_.MvPolynomial.pderiv_mul,
      hfn x (Finset.mem_insert_self x S),
      ihS (fun y hy ↦ hfn y (Finset.mem_insert_of_mem hy)),
      zero_mul, mul_zero, add_zero]

private lemma weylPderiv_pow_mul_of_pderiv_eq_zero {σ : Type*} (i₁ : σ)
    {q_r : _root_.MvPolynomial σ ℂ} (hpd_qr : _root_.MvPolynomial.pderiv i₁ q_r = 0) :
    ∀ (d : ℕ) (f_i1 : _root_.MvPolynomial σ ℂ),
      (weylPderiv ℂ i₁ ^ d) (f_i1 * q_r) = ((weylPderiv ℂ i₁ ^ d) f_i1) * q_r := by
  classical
  intro d
  induction d with
  | zero => simp
  | succ d ihd =>
    intro f_i1
    rw [pow_succ', mul_apply_eq_comp, ihd, weylPderiv_apply, _root_.MvPolynomial.pderiv_mul,
      hpd_qr, mul_zero, add_zero]
    conv_rhs => rw [mul_apply_eq_comp, weylPderiv_apply]

/-- Explicit action of `weylSeriesOp` on a factorized complex polynomial
`∏ i, (1 - a_i X_i)^{k_i}` when every exponent `k_i` exceeds the differential order bound. -/
lemma eval_weylSeriesOp_prod_one_sub_pow {σ : Type*} [Fintype σ]
    (c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ) {B_max : ℕ}
    (hB : ∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max)
    {k : σ → ℕ} (hk : ∀ i, B_max < k i) (a z' : σ → ℂ) :
    _root_.MvPolynomial.eval z'
      (weylSeriesOp (c.mapRange (algebraMap ℝ ℂ) (map_zero _))
        (∏ i : σ, (1 - C (a i) * X i : _root_.MvPolynomial σ ℂ) ^ k i)) =
      c.sum fun ab coeff ↦
        (coeff : ℂ) * (∏ i : σ, z' i ^ ab.1 i) *
          ∏ i : σ, (-a i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ) *
            (1 - a i * z' i) ^ (k i - ab.2 i) := by
  classical
  have hpderiv_prod : ∀ β : σ →₀ ℕ, (∑ i : σ, β i) ≤ B_max →
      weylPderivMonomial ℂ β (∏ i : σ, (1 - C (a i) * X i : _root_.MvPolynomial σ ℂ) ^ k i) =
        ∏ i : σ, C ((-a i) ^ β i * ((k i).descFactorial (β i) : ℂ)) *
          (1 - C (a i) * X i) ^ (k i - β i) := by
    intro β hβ_le
    have hU : ∀ (U : Finset σ) (β' : σ →₀ ℕ),
        (∀ i, β' i ≤ k i) →
        weylPderivMonomial ℂ β' (∏ i ∈ U, (1 - C (a i) * X i : _root_.MvPolynomial σ ℂ) ^ k i) =
          (∏ i ∈ Finset.univ \ U, if β' i = 0 then (1 : _root_.MvPolynomial σ ℂ) else 0) *
          ∏ i ∈ U, C ((-a i) ^ β' i * ((k i).descFactorial (β' i) : ℂ)) *
            (1 - C (a i) * X i) ^ (k i - β' i) := by
      intro U
      induction U using Finset.induction_on with
      | empty =>
        intro β' _
        simp only [Finset.prod_empty, Finset.sdiff_empty, mul_one]
        by_cases hβ0 : β' = 0
        · subst hβ0; simp
        · have hex : ∃ i : σ, β' i ≠ 0 := by
            by_contra! hall; exact hβ0 (by ext i; exact hall i)
          rcases hex with ⟨i₁, hi₁⟩
          have hprod0 : (∏ i : σ, if β' i = 0 then (1 : _root_.MvPolynomial σ ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₁) (by simp [hi₁])
          rw [hprod0, show (1 : _root_.MvPolynomial σ ℂ) = monomial 0 1 from rfl,
            weylPderivMonomial_monomial_of_not_le]
          exact fun hle ↦ hi₁ (Nat.eq_zero_of_le_zero (hle i₁))
      | insert i₁ U hi₁U ihU =>
        intro β' hβ'k
        let β_rest : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦
          if j = i₁ then 0 else β' j
        have hβ_split : β' = Finsupp.single i₁ (β' i₁) + β_rest := by
          ext j; by_cases hj : j = i₁
          · subst hj; simp [β_rest]
          · simp [β_rest, hj]
        have hann_i1 : ∀ j ∈ β_rest.support,
            _root_.MvPolynomial.pderiv j
              ((1 - C (a i₁) * X i₁ : _root_.MvPolynomial σ ℂ) ^ k i₁) = 0 := by
          intro j hj
          have hji : i₁ ≠ j := by
            intro h; subst h; simp [β_rest] at hj
          cases k i₁ with
          | zero => simp
          | succ m' =>
            rw [_root_.MvPolynomial.pderiv_pow, map_sub, pderiv_one,
              _root_.MvPolynomial.pderiv_C_mul,
              _root_.MvPolynomial.pderiv_X_of_ne hji, mul_zero, sub_zero, mul_zero]
        let q_r : _root_.MvPolynomial σ ℂ :=
          (∏ i ∈ Finset.univ \ U, if β_rest i = 0 then (1 : _root_.MvPolynomial σ ℂ) else 0) *
            ∏ i ∈ U, C ((-a i) ^ β_rest i * ((k i).descFactorial (β_rest i) : ℂ)) *
              (1 - C (a i) * X i) ^ (k i - β_rest i)
        have hpd_qr : _root_.MvPolynomial.pderiv i₁ q_r = 0 := by
          dsimp only [q_r]
          rw [_root_.MvPolynomial.pderiv_mul,
            pderiv_finset_prod_eq_zero i₁ (Finset.univ \ U) _ (fun i _ ↦ by split_ifs <;> simp),
            pderiv_finset_prod_eq_zero i₁ U _ (fun j hjU ↦ by
              have hji : j ≠ i₁ := fun h ↦ hi₁U (h ▸ hjU)
              rw [_root_.MvPolynomial.pderiv_C_mul]
              cases k j - β_rest j with
              | zero => simp
              | succ m' =>
                rw [_root_.MvPolynomial.pderiv_pow, map_sub, pderiv_one,
                  _root_.MvPolynomial.pderiv_C_mul,
                  _root_.MvPolynomial.pderiv_X_of_ne hji, mul_zero, sub_zero, mul_zero, mul_zero]),
            zero_mul, mul_zero, add_zero]
        rw [Finset.prod_insert hi₁U, hβ_split, weylPderivMonomial_add, mul_apply_eq_comp,
          weylPderivMonomial_mul_of_pderiv_eq_zero β_rest _ hann_i1, weylPderivMonomial_single,
          ihU β_rest (fun j ↦ by
            dsimp [β_rest]; split_ifs with hj
            · simp
            · exact hβ'k j)]
        change (weylPderiv ℂ i₁ ^ β' i₁)
            ((1 - C (a i₁) * X i₁) ^ k i₁ * q_r) = _
        rw [weylPderiv_pow_mul_of_pderiv_eq_zero i₁ hpd_qr,
          weylPderiv_pow_one_sub_C_mul_X_pow i₁ (a i₁) (β' i₁) (k i₁) (hβ'k i₁)]
        dsimp only [q_r]
        have hsdiff_ins : Finset.univ \ U = insert i₁ (Finset.univ \ insert i₁ U) := by
          ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
          by_cases hj : j = i₁
          · subst hj; simp [hi₁U]
          · simp [hj]
        have hi₁_not_sdiff : i₁ ∉ Finset.univ \ insert i₁ U := by simp
        have hβrest_i1 : β_rest i₁ = 0 := by simp [β_rest]
        have hsdiff_prod : (∏ i ∈ Finset.univ \ U,
            if β_rest i = 0 then (1 : _root_.MvPolynomial σ ℂ) else 0) =
            ∏ i ∈ Finset.univ \ insert i₁ U,
              if (Finsupp.single i₁ (β' i₁) + β_rest) i = 0 then 1 else 0 := by
          rw [hsdiff_ins, Finset.prod_insert hi₁_not_sdiff]
          simp only [hβrest_i1, ↓reduceIte, one_mul]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i₁ := fun h ↦ by subst h; simp at hj
          simp [β_rest, hji]
        have hU_prod : (∏ i ∈ U,
            C ((-a i) ^ β_rest i * ((k i).descFactorial (β_rest i) : ℂ)) *
              (1 - C (a i) * X i : _root_.MvPolynomial σ ℂ) ^ (k i - β_rest i)) =
            ∏ i ∈ U,
              C ((-a i) ^ (Finsupp.single i₁ (β' i₁) + β_rest) i *
                ((k i).descFactorial ((Finsupp.single i₁ (β' i₁) + β_rest) i) : ℂ)) *
              (1 - C (a i) * X i) ^
                (k i - (Finsupp.single i₁ (β' i₁) + β_rest) i) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i₁ := fun h ↦ hi₁U (h ▸ hj)
          simp [β_rest, hji]
        rw [hsdiff_prod, hU_prod, Finset.prod_insert hi₁U]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hβrest_i1, add_zero]
        ring
    have hβk : ∀ i : σ, β i ≤ k i := fun i ↦
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hβ_le).trans
        (hk i).le
    simpa using hU Finset.univ β hβk
  rw [weylSeriesOp_def, Finsupp.sum_mapRange_index (by simp), Finsupp.sum,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [mul_apply_eq_comp, LinearMap.mulLeft_apply,
    hpderiv_prod ab.2 (hB ab hab), map_mul, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  have hprod_ev : (∏ x : σ, (_root_.MvPolynomial.eval z')
      (C ((-a x) ^ ab.2 x * ((k x).descFactorial (ab.2 x) : ℂ)) *
        (1 - C (a x) * X x) ^ (k x - ab.2 x))) =
      ∏ i : σ, (-a i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ) *
        (1 - a i * z' i) ^ (k i - ab.2 i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, map_sub, map_one, eval_C, eval_X]
  rw [hprod_ev, Complex.coe_algebraMap]

private noncomputable def mapComplexCoeff {σ : Type*} (fn : ℂ → ℝ) (_h0 : fn 0 = 0)
    (P : _root_.MvPolynomial σ ℂ) : _root_.MvPolynomial σ ℝ := by
  classical
  exact ∑ μ ∈ P.support, monomial μ (fn (P.coeff μ))

private lemma coeff_mapComplexCoeff {σ : Type*} (fn : ℂ → ℝ) (h0 : fn 0 = 0)
    (P : _root_.MvPolynomial σ ℂ) (μ : σ →₀ ℕ) :
    (mapComplexCoeff fn h0 P).coeff μ = fn (P.coeff μ) := by
  classical
  dsimp only [mapComplexCoeff]
  rw [coeff_sum]
  by_cases hμ : μ ∈ P.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hne
      rw [coeff_monomial]
      split_ifs with h
      · exact absurd h hne
      · rfl
    · exact fun h ↦ (h hμ).elim
  · rw [Finset.sum_eq_zero fun ν hν ↦ ?_, _root_.MvPolynomial.notMem_support_iff.mp hμ, h0]
    rw [coeff_monomial]
    split_ifs with h
    · subst h; exact (hμ hν).elim
    · rfl

private lemma weylSeriesOp_bernoulli_poly_ne_zero {σ : Type*} [Fintype σ]
    {c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ} {B_max : ℕ}
    (hB : ∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max)
    {β₀ : σ →₀ ℕ} (hβ₀_max : (∑ i : σ, β₀ i) = B_max)
    {k : σ → ℕ} (hk_gt : ∀ i, B_max < k i)
    {w : σ → ℂ} (hw_im : ∀ i, 0 < (w i).im)
    (hsum_ne : ∑ ab ∈ c.support.filter (fun ab ↦ ab.2 = β₀),
      (c ab : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ ab.1 i) ≠ 0) :
    weylSeriesOp (c.mapRange (algebraMap ℝ ℂ) (map_zero _))
      (∏ i : σ, (1 - C (w i / (k i : ℂ)) * X i : _root_.MvPolynomial σ ℂ) ^ k i) ≠ 0 := by
  classical
  let cC : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℂ := c.mapRange (algebraMap ℝ ℂ) (map_zero _)
  let a : σ → ℂ := fun i ↦ w i / (k i : ℂ)
  have hk_ne : ∀ i : σ, (k i : ℂ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hk_gt i; omega)).ne'
  have hw_ne : ∀ i : σ, w i ≠ 0 := fun i h0 ↦ by have := hw_im i; simp [h0] at this
  let g_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (a i) * X i) ^ k i
  let S_β₀ := c.support.filter fun ab ↦ ab.2 = β₀
  change weylSeriesOp cC g_poly ≠ 0
  let U_poly : _root_.MvPolynomial σ ℂ :=
    eval₂Hom C (fun i ↦ C ((k i : ℂ) / w i) * (1 - X i)) (weylSeriesOp cC g_poly)
  suffices hU_ne : U_poly ≠ 0 by
    intro h0; exact hU_ne (by simp [U_poly, h0])
  let γ_m : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ k i - β₀ i
  have hU_eq : U_poly =
      c.sum fun ab coeff ↦
        C ((coeff : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ ab.1 i) *
          (∏ i : σ, (-a i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ))) *
        (∏ i : σ, (1 - X i : _root_.MvPolynomial σ ℂ) ^ ab.1 i) *
        monomial (Finsupp.equivFunOnFinite.symm fun i ↦ k i - ab.2 i) 1 := by
    refine _root_.MvPolynomial.funext fun u ↦ ?_
    have heval_lhs : _root_.MvPolynomial.eval u U_poly =
        _root_.MvPolynomial.eval (fun i ↦ ((k i : ℂ) / w i) * (1 - u i))
          (weylSeriesOp cC g_poly) := by
      dsimp [U_poly]
      have h : (_root_.MvPolynomial.eval u).comp
          (eval₂Hom C (fun i : σ ↦ C ((k i : ℂ) / w i) * (1 - X i))) =
          _root_.MvPolynomial.eval (fun i ↦ ((k i : ℂ) / w i) * (1 - u i)) :=
        _root_.MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun i ↦ by simp)
      exact RingHom.congr_fun h _
    rw [heval_lhs, eval_weylSeriesOp_prod_one_sub_pow c hB hk_gt a,
      Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [map_mul, eval_C, map_prod, map_pow, map_sub, map_one, eval_X,
      eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.coe_equivFunOnFinite_symm, mul_pow, Finset.prod_mul_distrib]
    have ha_cancel : ∀ i : σ, 1 - a i * (((k i : ℂ) / w i) * (1 - u i)) = u i := by
      intro i; dsimp [a]; field_simp [hk_ne i, hw_ne i]; ring
    simp_rw [ha_cancel]; ring
  have hcoeff_γ : U_poly.coeff γ_m ≠ 0 := by
    rw [hU_eq, Finsupp.sum, coeff_sum]
    have hfilter_eq : ∑ x ∈ c.support,
        (C ((c x : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ x.1 i) *
          ∏ i : σ, (-a i) ^ x.2 i * ((k i).descFactorial (x.2 i) : ℂ)) *
          (∏ i : σ, (1 - X i : _root_.MvPolynomial σ ℂ) ^ x.1 i) *
          monomial (Finsupp.equivFunOnFinite.symm fun i ↦ k i - x.2 i) 1).coeff γ_m =
        ∑ x ∈ S_β₀,
          (C ((c x : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ x.1 i) *
            ∏ i : σ, (-a i) ^ x.2 i * ((k i).descFactorial (x.2 i) : ℂ)) *
            (∏ i : σ, (1 - X i : _root_.MvPolynomial σ ℂ) ^ x.1 i) *
            monomial (Finsupp.equivFunOnFinite.symm fun i ↦ k i - x.2 i) 1).coeff γ_m := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot ↦ ?_).symm
      have hne_β : ab.2 ≠ β₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hab, h⟩)
      rw [coeff_mul_monomial', mul_one]
      split_ifs with hle_m
      · exfalso; apply hne_β
        have hβ_le_B := hB ab hab
        have hpt_le : ∀ i : σ, β₀ i ≤ ab.2 i := fun i ↦ by
          have h1 := hle_m i
          simp only [γ_m, Finsupp.coe_equivFunOnFinite_symm] at h1
          have hk1 : β₀ i ≤ k i := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans (hβ₀_max.le.trans (hk_gt i).le)
          have hk2 : ab.2 i ≤ k i := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)).trans (hβ_le_B.trans (hk_gt i).le)
          omega
        have hsum_eq : ∑ i : σ, β₀ i = ∑ i : σ, ab.2 i :=
          le_antisymm (Finset.sum_le_sum fun i _ ↦ hpt_le i) (hβ_le_B.trans_eq hβ₀_max.symm)
        have hpt_eq := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hpt_le i).mp hsum_eq
        ext i; exact (hpt_eq i (Finset.mem_univ i)).symm
      · rfl
    rw [hfilter_eq]
    have hconst_1mX : ∀ α : σ →₀ ℕ,
        (∏ i : σ, (1 - X i : _root_.MvPolynomial σ ℂ) ^ α i).coeff 0 = 1 := fun α ↦ by
      rw [← constantCoeff_eq, map_prod]; simp
    have heach_S : ∀ ab ∈ S_β₀,
        (C ((c ab : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ ab.1 i) *
          ∏ i : σ, (-a i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ)) *
          (∏ i : σ, (1 - X i : _root_.MvPolynomial σ ℂ) ^ ab.1 i) *
          monomial (Finsupp.equivFunOnFinite.symm fun i ↦ k i - ab.2 i) 1).coeff γ_m =
        (∏ i : σ, (-a i) ^ β₀ i * ((k i).descFactorial (β₀ i) : ℂ)) *
          ((c ab : ℂ) * ∏ i : σ, ((k i : ℂ) / w i) ^ ab.1 i) := by
      intro ab hab
      rw [(Finset.mem_filter.mp hab).2]
      change (_ * monomial γ_m 1).coeff γ_m = _
      rw [coeff_mul_monomial']
      simp only [le_refl, ↓reduceIte, tsub_self, mul_one, coeff_C_mul, hconst_1mX]
      ring
    rw [Finset.sum_congr rfl heach_S, ← Finset.mul_sum]
    refine mul_ne_zero ?_ (by dsimp only [S_β₀]; convert hsum_ne)
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero ?_ ?_
    · exact pow_ne_zero _ (neg_ne_zero.mpr (div_ne_zero (hw_ne i) (hk_ne i)))
    · refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr ?_))
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans (hβ₀_max.le.trans (hk_gt i).le)
  intro hU0; exact hcoeff_γ (by simp [hU0])

private lemma norm_eval_bernoulli_conj_lt {σ : Type*} [Fintype σ] (j₀ : σ)
    {B_max : ℕ} {k : σ → ℕ} (hk_gt : ∀ i, B_max < k i)
    {w : σ → ℂ} (hw_im : ∀ i, 0 < (w i).im) :
    (∀ i : σ, 0 < ((k i : ℂ) / starRingEnd ℂ (w i)).im) ∧
    (∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) →
      ‖_root_.MvPolynomial.eval z'
        (∏ i : σ,
          (1 - C (starRingEnd ℂ (w i) / (k i : ℂ)) * X i : _root_.MvPolynomial σ ℂ) ^ k i)‖ <
      ‖_root_.MvPolynomial.eval z'
        (∏ i : σ, (1 - C (w i / (k i : ℂ)) * X i : _root_.MvPolynomial σ ℂ) ^ k i)‖) := by
  classical
  let a : σ → ℂ := fun i ↦ w i / (k i : ℂ)
  let abar : σ → ℂ := fun i ↦ starRingEnd ℂ (w i) / (k i : ℂ)
  have hk_ne : ∀ i : σ, (k i : ℂ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hk_gt i; omega)).ne'
  have hw_ne : ∀ i : σ, w i ≠ 0 := fun i h0 ↦ by have := hw_im i; simp [h0] at this
  let g_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (a i) * X i) ^ k i
  let gbar_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (abar i) * X i) ^ k i
  have hζ_im_aux : ∀ i : σ, 0 < ((k i : ℂ) / starRingEnd ℂ (w i)).im := fun i ↦ by
    have h1 : (k i : ℂ) / starRingEnd ℂ (w i) =
        ((k i : ℝ) / Complex.normSq (w i) : ℝ) * w i := by
      rw [_root_.div_eq_mul_inv, Complex.inv_def, Complex.normSq_conj, Complex.conj_conj]
      push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (div_pos (Nat.cast_pos.mpr (by have := hk_gt i; omega))
      (Complex.normSq_pos.mpr (hw_ne i))) (hw_im i)
  have hnorm_prod : ∀ (U : Finset σ) (fn : σ → ℂ),
      ‖∏ i ∈ U, fn i‖ = ∏ i ∈ U, ‖fn i‖ := fun U fn ↦ by
    induction U using Finset.induction_on with
    | empty => simp
    | insert x U hxU ih => rw [Finset.prod_insert hxU, Finset.prod_insert hxU, norm_mul, ih]
  have hnorm_dom : ∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) →
      ‖_root_.MvPolynomial.eval z' gbar_poly‖ < ‖_root_.MvPolynomial.eval z' g_poly‖ := by
    intro z' hz'
    have hev_g : ‖_root_.MvPolynomial.eval z' g_poly‖ = ∏ i : σ, ‖1 - a i * z' i‖ ^ k i := by
      dsimp only [g_poly]
      rw [map_prod, hnorm_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [map_pow, map_sub, map_one, map_mul, eval_C, eval_X, norm_pow]
    have hev_gbar : ‖_root_.MvPolynomial.eval z' gbar_poly‖ =
        ∏ i : σ, ‖1 - abar i * z' i‖ ^ k i := by
      dsimp only [gbar_poly]
      rw [map_prod, hnorm_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [map_pow, map_sub, map_one, map_mul, eval_C, eval_X, norm_pow]
    rw [hev_gbar, hev_g]
    have hfactor : ∀ i : σ,
        0 ≤ ‖1 - abar i * z' i‖ ^ k i ∧
          ‖1 - abar i * z' i‖ ^ k i < ‖1 - a i * z' i‖ ^ k i := fun i ↦ by
      refine ⟨by positivity, pow_lt_pow_left₀ ?_ (norm_nonneg _)
        (Nat.pos_of_ne_zero (by have := hk_gt i; omega)).ne'⟩
      have hid1 : 1 - a i * z' i =
          -(w i / (k i : ℂ)) * (z' i - (k i : ℂ) / w i) := by
        dsimp [a]; field_simp [hk_ne i, hw_ne i]; ring
      have hid2 : 1 - abar i * z' i =
          -(starRingEnd ℂ (w i) / (k i : ℂ)) *
            (z' i - (k i : ℂ) / starRingEnd ℂ (w i)) := by
        have hwb_ne : starRingEnd ℂ (w i) ≠ 0 :=
          fun h ↦ hw_ne i (by simpa using congrArg (starRingEnd ℂ) h)
        dsimp [abar]; field_simp [hk_ne i, hwb_ne]; ring
      rw [hid1, hid2, norm_mul, norm_mul, norm_neg, norm_neg, norm_div, norm_div,
        Complex.norm_conj]
      refine mul_lt_mul_of_pos_left ?_
        (div_pos (norm_pos_iff.mpr (hw_ne i)) (norm_pos_iff.mpr (hk_ne i)))
      let ζ : ℂ := (k i : ℂ) / starRingEnd ℂ (w i)
      have hζ_conj : (k i : ℂ) / w i = starRingEnd ℂ ζ := by
        dsimp only [ζ]
        rw [map_div₀, map_natCast, starRingEnd_self_apply]
      rw [hζ_conj]
      have hsq : ‖z' i - ζ‖ ^ 2 < ‖z' i - starRingEnd ℂ ζ‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        nlinarith [hz' i, hζ_im_aux i]
      by_contra hge; push Not at hge
      linarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hge]
    have hprod_strict : ∀ (U : Finset σ), U.Nonempty →
        ∏ i ∈ U, ‖1 - abar i * z' i‖ ^ k i < ∏ i ∈ U, ‖1 - a i * z' i‖ ^ k i := by
      intro U hUne
      induction U using Finset.induction_on with
      | empty => simp at hUne
      | insert i₁ U hi₁U ih =>
        rw [Finset.prod_insert hi₁U, Finset.prod_insert hi₁U]
        by_cases hU : U.Nonempty
        · have ih' := ih hU
          have hf1 := hfactor i₁
          have hpos_r : 0 < ∏ i ∈ U, ‖1 - a i * z' i‖ ^ k i :=
            lt_of_le_of_lt (Finset.prod_nonneg fun i _ ↦ (hfactor i).1) ih'
          calc ‖1 - abar i₁ * z' i₁‖ ^ k i₁ * ∏ i ∈ U, ‖1 - abar i * z' i‖ ^ k i
              ≤ ‖1 - abar i₁ * z' i₁‖ ^ k i₁ * ∏ i ∈ U, ‖1 - a i * z' i‖ ^ k i :=
                mul_le_mul_of_nonneg_left ih'.le hf1.1
            _ < ‖1 - a i₁ * z' i₁‖ ^ k i₁ * ∏ i ∈ U, ‖1 - a i * z' i‖ ^ k i :=
                mul_lt_mul_of_pos_right hf1.2 hpos_r
        · rw [Finset.not_nonempty_iff_eq_empty.mp hU, Finset.prod_empty, Finset.prod_empty,
            mul_one, mul_one]
          exact (hfactor i₁).2
    exact hprod_strict Finset.univ ⟨j₀, Finset.mem_univ j₀⟩
  exact ⟨hζ_im_aux, hnorm_dom⟩

private lemma isRealStable_re_im_comb_of_norm_lt {σ : Type*}
    {g_poly gbar_poly : _root_.MvPolynomial σ ℂ} {P_R Q_R : _root_.MvPolynomial σ ℝ}
    (hg_split : g_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) P_R +
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R)
    (hgbar_split : gbar_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) P_R -
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R)
    (hnorm_dom : ∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) →
      ‖_root_.MvPolynomial.eval z' gbar_poly‖ < ‖_root_.MvPolynomial.eval z' g_poly‖)
    (α_r β_r : ℝ) :
    (α_r • P_R + β_r • Q_R).IsRealStable := by
  by_cases hab0 : α_r = 0 ∧ β_r = 0
  · simp [hab0.1, hab0.2]
  · refine Or.inr fun z' hz' h0 ↦ ?_
    have heval_map : ∀ R_p : _root_.MvPolynomial σ ℝ,
        _root_.MvPolynomial.eval z' (_root_.MvPolynomial.map (algebraMap ℝ ℂ) R_p) =
          aeval z' R_p := by
      intro R_p; rw [_root_.MvPolynomial.eval_map]; rfl
    have hg_ev : _root_.MvPolynomial.eval z' g_poly = aeval z' P_R + Complex.I * aeval z' Q_R := by
      rw [hg_split, map_add, map_mul, eval_C, heval_map P_R, heval_map Q_R]
    have hgbar_ev : _root_.MvPolynomial.eval z' gbar_poly =
        aeval z' P_R - Complex.I * aeval z' Q_R := by
      rw [hgbar_split, map_sub, map_mul, eval_C, heval_map P_R, heval_map Q_R]
    have hlin : (α_r : ℂ) * aeval z' P_R + (β_r : ℂ) * aeval z' Q_R = 0 := by
      simpa [Algebra.smul_def, algebraMap_eq] using h0
    have hnorm_eq : ‖_root_.MvPolynomial.eval z' gbar_poly‖ =
        ‖_root_.MvPolynomial.eval z' g_poly‖ := by
      rw [hg_ev, hgbar_ev]
      by_cases hα0 : α_r = 0
      · have hβ_ne : (β_r : ℂ) ≠ 0 := by
          simp only [hα0, true_and] at hab0
          exact Complex.ofReal_ne_zero.mpr hab0
        have hQ0 : aeval z' Q_R = 0 := by
          rw [hα0, Complex.ofReal_zero, zero_mul, zero_add] at hlin
          exact (mul_eq_zero.mp hlin).resolve_left hβ_ne
        simp [hQ0]
      · have hαC : (α_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0
        let t : ℝ := -β_r / α_r
        have hP_eq : aeval z' P_R = (t : ℂ) * aeval z' Q_R := by
          dsimp [t]; push_cast
          apply mul_left_cancel₀ hαC
          calc (α_r : ℂ) * aeval z' P_R
              = -(β_r : ℂ) * aeval z' Q_R := by linear_combination hlin
            _ = (α_r : ℂ) * (-(β_r : ℂ) / (α_r : ℂ) * aeval z' Q_R) := by
              field_simp [hαC]
        rw [hP_eq, show (t : ℂ) * aeval z' Q_R - Complex.I * aeval z' Q_R =
            ((t : ℂ) - Complex.I) * aeval z' Q_R by ring,
          show (t : ℂ) * aeval z' Q_R + Complex.I * aeval z' Q_R =
            ((t : ℂ) + Complex.I) * aeval z' Q_R by ring, norm_mul, norm_mul]
        congr 1
        have hconj_t : starRingEnd ℂ ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
          simp [sub_eq_add_neg]
        rw [← hconj_t, Complex.norm_conj]
    exact (hnorm_dom z' hz').ne hnorm_eq

private lemma eval_bernoulli_ne_zero_of_indep {σ : Type*}
    {g_poly gbar_poly : _root_.MvPolynomial σ ℂ} {TP TQ : _root_.MvPolynomial σ ℝ}
    {cC : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℂ}
    (hT_comb : ∀ α_r β_r : ℝ, (α_r • TP + β_r • TQ).IsRealStable)
    (hTP_nz : ∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) → aeval z' TP ≠ 0)
    (hTQ_nz : ∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) → aeval z' TQ ≠ 0)
    (hex_dep : ∀ t : ℝ, TP + t • TQ ≠ 0)
    (hTg_decomp : weylSeriesOp cC g_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) TP +
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) TQ)
    (hTgbar_decomp : weylSeriesOp cC gbar_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) TP -
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) TQ)
    {z z_star : σ → ℂ} (hz_im : ∀ i, 0 < (z i).im) (hz_star_im : ∀ i, 0 < (z_star i).im)
    (hgbar_zstar_0 : _root_.MvPolynomial.eval z_star (weylSeriesOp cC gbar_poly) = 0) :
    _root_.MvPolynomial.eval z (weylSeriesOp cC g_poly) ≠ 0 := by
  have hev_R : ∀ (z' : σ → ℂ) (R_p : _root_.MvPolynomial σ ℝ),
      _root_.MvPolynomial.eval z' (_root_.MvPolynomial.map (algebraMap ℝ ℂ) R_p) =
        aeval z' R_p := by
    intro z' R_p; rw [_root_.MvPolynomial.eval_map]; rfl
  have him_ne_zero : ∀ z' : σ → ℂ, (∀ i, 0 < (z' i).im) →
      (aeval z' TQ / aeval z' TP).im ≠ 0 := by
    intro z' hz' him0
    have hP_ne := hTP_nz z' hz'
    have hQ_ne := hTQ_nz z' hz'
    let r_ratio : ℝ := (aeval z' TQ / aeval z' TP).re
    have hratio_real : aeval z' TQ / aeval z' TP = (r_ratio : ℂ) :=
      Complex.ext rfl him0
    have hr_ne : r_ratio ≠ 0 := fun hr0 ↦ by
      rw [hr0, Complex.ofReal_zero] at hratio_real
      exact hQ_ne ((div_eq_zero_iff.mp hratio_real).resolve_right hP_ne)
    let t_bad : ℝ := -(1 / r_ratio)
    have h1t_rs : (TP + t_bad • TQ).IsRealStable := by
      simpa [one_smul] using hT_comb 1 t_bad
    have hbad_nz := h1t_rs.resolve_left (hex_dep t_bad)
    refine hbad_nz z' hz' ?_
    simp only [map_add, Algebra.smul_def, algebraMap_eq, map_mul, aeval_C,
      Complex.coe_algebraMap]
    have hQ_eq : aeval z' TQ = (r_ratio : ℂ) * aeval z' TP := by
      rw [← hratio_real, div_mul_cancel₀ _ hP_ne]
    rw [hQ_eq]; dsimp [t_bad]; push_cast
    have hrC : (r_ratio : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    field_simp [hrC]; ring
  have hzstar_im_neg : (aeval z_star TQ / aeval z_star TP).im = -1 := by
    rw [hTgbar_decomp, map_sub, map_mul, eval_C, hev_R z_star TP,
      hev_R z_star TQ] at hgbar_zstar_0
    have hP_ne := hTP_nz z_star hz_star_im
    have hdiv : aeval z_star TQ / aeval z_star TP = -Complex.I := by
      apply mul_right_cancel₀ hP_ne
      rw [div_mul_cancel₀ _ hP_ne]
      calc aeval z_star TQ
          = -Complex.I * (Complex.I * aeval z_star TQ) := by rw [← mul_assoc]; simp
        _ = -Complex.I * aeval z_star TP := by
            congr 1; exact (sub_eq_zero.mp hgbar_zstar_0).symm
    rw [hdiv]; simp
  intro hzs_0
  have hzs_im_pos : (aeval z TQ / aeval z TP).im = 1 := by
    rw [hTg_decomp, map_add, map_mul, eval_C, hev_R z TP, hev_R z TQ] at hzs_0
    have hP_ne := hTP_nz z hz_im
    have hdiv : aeval z TQ / aeval z TP = Complex.I := by
      apply mul_right_cancel₀ hP_ne
      rw [div_mul_cancel₀ _ hP_ne]
      calc aeval z TQ
          = -Complex.I * (Complex.I * aeval z TQ) := by rw [← mul_assoc]; simp
        _ = -Complex.I * (-aeval z TP) := by congr 1; linear_combination hzs_0
        _ = Complex.I * aeval z TP := by ring
    rw [hdiv]; simp
  let seg (θ : ℝ) (i : σ) : ℂ := ((1 - θ : ℝ) : ℂ) * z_star i + (θ : ℂ) * z i
  have hseg_im : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ i : σ, 0 < (seg θ i).im := by
    intro θ hθ i
    simp only [seg, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    by_cases hθ0 : θ = 0
    · subst hθ0; simpa using hz_star_im i
    · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
      have h1_nn : 0 ≤ 1 - θ := by linarith [hθ.2]
      nlinarith [hz_star_im i, hz_im i]
  let φ (θ : ℝ) : ℝ := (aeval (seg θ) TQ / aeval (seg θ) TP).im
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    have hpoly_cont : ∀ R_p : _root_.MvPolynomial σ ℝ,
        Continuous fun θ : ℝ ↦ aeval (seg θ) R_p := fun R_p ↦ by
      induction R_p using _root_.MvPolynomial.induction_on with
      | C a => simp [continuous_const]
      | add p q hp hq => simp only [map_add]; exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, aeval_X]; refine hp.mul ?_
        exact ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).mul continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    exact Complex.continuous_im.comp_continuousOn
      ((hpoly_cont TQ).continuousOn.div (hpoly_cont TP).continuousOn
        fun θ hθ ↦ hTP_nz (seg θ) (hseg_im θ hθ))
  have hφ0 : φ 0 = -1 := by
    have h0 : seg 0 = z_star := by ext i; simp [seg]
    simpa [φ, h0] using hzstar_im_neg
  have hφ1 : φ 1 = 1 := by
    have h1 : seg 1 = z := by ext i; simp [seg]
    simpa [φ, h1] using hzs_im_pos
  have hmem0 : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := by rw [hφ0, hφ1]; norm_num
  obtain ⟨θ₀, hθ₀, hφ_zero⟩ := intermediate_value_Icc zero_le_one hφ_cont hmem0
  exact him_ne_zero (seg θ₀) (hseg_im θ₀ hθ₀) hφ_zero

/-- Core complex-test-polynomial step for necessity: if `weylSeriesOp c` preserves real stability
on `MvPolynomial σ ℝ` (with `σ` nonempty), then for any `z, w ∈ ℋ^σ` and exponents `k : σ → ℕ`
exceeding `B_max` whose top-`β₀` slice sum `∑_{ab ∈ S_β₀} c ab * ∏ i, (k i / w i)^{ab.1 i}` is
nonzero, the complexified operator `T_ℂ` applied to `∏ i, (1 - (w_i / k_i) X_i)^{k_i}` is nonzero
at `z`. -/
lemma eval_weylSeriesOp_bernoulli_ne_zero {σ : Type*} [Fintype σ]
    (j₀ : σ) {c : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℝ}
    (hT : ∀ p : _root_.MvPolynomial σ ℝ, p.IsRealStable → (weylSeriesOp c p).IsRealStable)
    {B_max : ℕ} (hB : ∀ ab ∈ c.support, (∑ i : σ, ab.2 i) ≤ B_max)
    {β₀ : σ →₀ ℕ} (hβ₀_max : (∑ i : σ, β₀ i) = B_max)
    {k : σ → ℕ} (hk_gt : ∀ i, B_max < k i)
    {z w : σ → ℂ} (hz_im : ∀ i, 0 < (z i).im) (hw_im : ∀ i, 0 < (w i).im)
    (hsum_ne : ∑ ab ∈ c.support.filter (fun ab ↦ ab.2 = β₀),
      (c ab : ℂ) * (∏ i : σ, ((k i : ℂ) / w i) ^ ab.1 i) ≠ 0) :
    _root_.MvPolynomial.eval z
      (weylSeriesOp (c.mapRange (algebraMap ℝ ℂ) (map_zero _))
        (∏ i : σ, (1 - C (w i / (k i : ℂ)) * X i : _root_.MvPolynomial σ ℂ) ^ k i)) ≠ 0 := by
  classical
  let cC : (σ →₀ ℕ) × (σ →₀ ℕ) →₀ ℂ := c.mapRange (algebraMap ℝ ℂ) (map_zero _)
  let a : σ → ℂ := fun i ↦ w i / (k i : ℂ)
  let abar : σ → ℂ := fun i ↦ starRingEnd ℂ (w i) / (k i : ℂ)
  have hk_ne : ∀ i : σ, (k i : ℂ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by have := hk_gt i; omega)).ne'
  have hw_ne : ∀ i : σ, w i ≠ 0 := fun i h0 ↦ by have := hw_im i; simp [h0] at this
  let g_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (a i) * X i) ^ k i
  let gbar_poly : _root_.MvPolynomial σ ℂ := ∏ i : σ, (1 - C (abar i) * X i) ^ k i
  let S_β₀ := c.support.filter fun ab ↦ ab.2 = β₀
  have hTg_ne_zero : weylSeriesOp cC g_poly ≠ 0 :=
    weylSeriesOp_bernoulli_poly_ne_zero hB hβ₀_max hk_gt hw_im hsum_ne
  let P_R : _root_.MvPolynomial σ ℝ := mapComplexCoeff Complex.re Complex.zero_re g_poly
  let Q_R : _root_.MvPolynomial σ ℝ := mapComplexCoeff Complex.im Complex.zero_im g_poly
  have hg_split : g_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) P_R +
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R := by
    ext μ
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_map, coeff_C_mul, coeff_map,
      coeff_mapComplexCoeff, coeff_mapComplexCoeff]
    rw [← Complex.re_add_im (g_poly.coeff μ)]
    simp [mul_comm Complex.I]
  have hgbar_eq : gbar_poly = _root_.MvPolynomial.map (starRingEnd ℂ) g_poly := by
    dsimp [gbar_poly, g_poly, abar, a]
    simp only [map_prod, map_pow, map_sub, map_one, map_mul, map_C, map_X, map_div₀,
      map_natCast]
  have hgbar_split : gbar_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) P_R -
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R := by
    have hmap_real : ∀ R_p : _root_.MvPolynomial σ ℝ,
        _root_.MvPolynomial.map (starRingEnd ℂ) (_root_.MvPolynomial.map (algebraMap ℝ ℂ) R_p) =
          _root_.MvPolynomial.map (algebraMap ℝ ℂ) R_p := fun R_p ↦ by
      rw [_root_.MvPolynomial.map_map]
      have hid : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext r; simp
      rw [hid]
    rw [hgbar_eq, hg_split, map_add, map_mul, map_C, Complex.conj_I, map_neg, hmap_real, hmap_real,
      neg_mul, ← sub_eq_add_neg]
  obtain ⟨hζ_im_aux, hnorm_dom⟩ := norm_eval_bernoulli_conj_lt j₀ hk_gt hw_im
  have hcomb_rs : ∀ α_r β_r : ℝ, (α_r • P_R + β_r • Q_R).IsRealStable :=
    isRealStable_re_im_comb_of_norm_lt hg_split hgbar_split hnorm_dom
  let TP := weylSeriesOp c P_R
  let TQ := weylSeriesOp c Q_R
  have hT_comb : ∀ α_r β_r : ℝ, (α_r • TP + β_r • TQ).IsRealStable := fun α_r β_r ↦ by
    have : α_r • TP + β_r • TQ = weylSeriesOp c (α_r • P_R + β_r • Q_R) := by
      simp [TP, TQ, map_add, map_smul]
    rw [this]; exact hT _ (hcomb_rs α_r β_r)
  have hC_smul : weylSeriesOp cC (C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R) =
      C Complex.I * weylSeriesOp cC (_root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R) := by
    have : C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R =
        Complex.I • _root_.MvPolynomial.map (algebraMap ℝ ℂ) Q_R := by rw [Algebra.smul_def]; rfl
    rw [this, map_smul, Algebra.smul_def]; rfl
  have hTg_decomp : weylSeriesOp cC g_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) TP +
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) TQ := by
    rw [hg_split, map_add, hC_smul, ← weylSeriesOp_map_complex c P_R,
      ← weylSeriesOp_map_complex c Q_R]
  have hTgbar_decomp : weylSeriesOp cC gbar_poly =
      _root_.MvPolynomial.map (algebraMap ℝ ℂ) TP -
        C Complex.I * _root_.MvPolynomial.map (algebraMap ℝ ℂ) TQ := by
    rw [hgbar_split, map_sub, hC_smul, ← weylSeriesOp_map_complex c P_R,
      ← weylSeriesOp_map_complex c Q_R]
  let z_star : σ → ℂ := fun i ↦ (k i : ℂ) / starRingEnd ℂ (w i)
  have hz_star_im : ∀ i : σ, 0 < (z_star i).im := hζ_im_aux
  have hgbar_zstar_0 : _root_.MvPolynomial.eval z_star (weylSeriesOp cC gbar_poly) = 0 := by
    rw [eval_weylSeriesOp_prod_one_sub_pow c hB hk_gt abar z_star, Finsupp.sum]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have h0_j0 : 1 - abar j₀ * z_star j₀ = 0 := by
      dsimp [abar, z_star]
      have hwj0 : starRingEnd ℂ (w j₀) ≠ 0 :=
        fun h ↦ hw_ne j₀ (by simpa using congrArg (starRingEnd ℂ) h)
      field_simp [hk_ne j₀, hwj0]; ring
    have hpos_exp : k j₀ - ab.2 j₀ ≠ 0 := by
      have h1 : ab.2 j₀ ≤ ∑ i : σ, ab.2 i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      have h2 := hB ab hab
      have h3 := hk_gt j₀
      omega
    have hprod0 : (∏ i : σ, (-abar i) ^ ab.2 i * ((k i).descFactorial (ab.2 i) : ℂ) *
        (1 - abar i * z_star i) ^ (k i - ab.2 i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [h0_j0, zero_pow hpos_exp, mul_zero])
    rw [hprod0, mul_zero]
  have hev_R : ∀ (z' : σ → ℂ) (R_p : _root_.MvPolynomial σ ℝ),
      _root_.MvPolynomial.eval z' (_root_.MvPolynomial.map (algebraMap ℝ ℂ) R_p) =
        aeval z' R_p := by
    intro z' R_p; rw [_root_.MvPolynomial.eval_map]; rfl
  have hTQ_rs : TQ.IsRealStable := by simpa using hT_comb 0 1
  have hTP_rs : TP.IsRealStable := by simpa using hT_comb 1 0
  by_cases hTP0 : TP = 0
  · have hTQ_ne : TQ ≠ 0 := fun hTQ0 ↦ hTg_ne_zero (by simp [hTg_decomp, hTP0, hTQ0])
    have hTQ_nz := hTQ_rs.resolve_left hTQ_ne
    rw [hTg_decomp, hTP0, map_zero, zero_add, map_mul, eval_C, hev_R]
    exact mul_ne_zero Complex.I_ne_zero (hTQ_nz z hz_im)
  · by_cases hTQ0 : TQ = 0
    · have hTP_nz := hTP_rs.resolve_left hTP0
      rw [hTg_decomp, hTQ0, map_zero, mul_zero, add_zero, hev_R]
      exact hTP_nz z hz_im
    · have hTP_nz := hTP_rs.resolve_left hTP0
      have hTQ_nz := hTQ_rs.resolve_left hTQ0
      by_cases hex_dep : ∃ t : ℝ, TP + t • TQ = 0
      · rcases hex_dep with ⟨t, hdep⟩
        have hTP_eq : TP = (-t) • TQ :=
          (eq_neg_iff_add_eq_zero.mpr hdep).trans (neg_smul t TQ).symm
        rw [hTg_decomp, hTP_eq, Algebra.smul_def, algebraMap_eq, map_mul, map_C, map_add,
          map_mul, map_mul, eval_C, eval_C, hev_R]
        have hfac : ((-t : ℝ) : ℂ) * aeval z TQ + Complex.I * aeval z TQ =
            (((-t : ℝ) : ℂ) + Complex.I) * aeval z TQ := by ring
        rw [Complex.coe_algebraMap, hfac]
        refine mul_ne_zero ?_ (hTQ_nz z hz_im)
        intro h0; have := congrArg Complex.im h0; simp at this
      · push Not at hex_dep
        exact eval_bernoulli_ne_zero_of_indep hT_comb hTP_nz hTQ_nz hex_dep
          hTg_decomp hTgbar_decomp hz_im hz_star_im hgbar_zstar_0

end NecessityHelpers

end PaperLib.MvPolynomial
