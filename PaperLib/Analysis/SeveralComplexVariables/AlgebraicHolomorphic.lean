module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Radical.Basic
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.RingTheory.MvPolynomial.LineRestriction
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Algebraic Functions That Are Continuous Are Holomorphic

This module proves Gunning–Rossi Lemma 3.B.13: a continuous function on an open subset of
`ℂ` or `σ → ℂ` (for finite `σ : Type*`) satisfying a nontrivial polynomial equation
`P(z, f(z)) = 0` throughout `U` is complex analytic on `U` (`AnalyticOnNhd ℂ f U`).

## Main declarations

* `Complex.analyticOnNhd_of_continuousOn_of_univariate_polynomial_relation`: one-variable
  algebraic continuity implies holomorphy on open subsets of `ℂ`.
* `Complex.analyticOnNhd_of_continuousOn_of_polynomial_relation`: several-variable algebraic
  continuity implies holomorphy on open subsets of `σ → ℂ` for finite `σ : Type*`.
* `Complex.analyticOnNhd_cpow_half_re_pos`: nontrivial positive witness showing that
  `z ↦ z ^ (1/2)` is analytic on the right half-plane `{z : ℂ | 0 < z.re}` via the algebraic
  relation `w^2 - z = 0`.
* `Complex.not_exists_polynomial_relation_conj`: sharpness counterexample showing that the
  coordinatewise conjugate `z ↦ star (z i₀)` admits no nontrivial polynomial relation on any
  nonempty open subset of `σ → ℂ`.
-/

public section

open Filter Metric Polynomial Set Topology
open scoped ComplexConjugate Polynomial

namespace Complex

/-! ### Univariate reduction to squarefree polynomial relation and implicit root theorem -/

private lemma exists_squarefree_factor_relation {P : (ℂ[X])[X]} (hP : P ≠ 0)
    (hdeg : 0 < P.natDegree) :
    ∃ (Q A : (ℂ[X])[X]) (d₁ : ℂ[X]) (m : ℕ),
      0 < Q.natDegree ∧
      Q.leadingCoeff ≠ 0 ∧
      Q.resultant Q.derivative Q.natDegree (Q.natDegree - 1) ≠ 0 ∧
      d₁ ≠ 0 ∧
      C d₁ * Q ^ m = A * P := by
  let K := FractionRing (ℂ[X])
  let φ : ℂ[X] →+* K := algebraMap ℂ[X] K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective ℂ[X] K
  have : CharZero K := charZero_of_injective_algebraMap hφ_inj
  let PK : K[X] := P.map φ
  have hPK_ne : PK ≠ 0 := (Polynomial.map_ne_zero_iff hφ_inj).mpr hP
  have hPK_deg : 0 < PK.natDegree := by
    simpa only [PK, Polynomial.natDegree_map_eq_of_injective hφ_inj] using hdeg
  let q : K[X] := UniqueFactorizationMonoid.radical PK
  have hq_sqfree : Squarefree q := UniqueFactorizationMonoid.squarefree_radical
  have hq_sep : q.Separable := PerfectField.separable_iff_squarefree.mpr hq_sqfree
  have hq_ne : q ≠ 0 := hq_sqfree.ne_zero
  have hq_deg : 0 < q.natDegree := by
    obtain ⟨m₀, hm₀⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hPK_ne
    by_contra hq0
    have hq_le : q.natDegree = 0 := Nat.eq_zero_of_not_pos hq0
    have hpow_le : (q ^ m₀).natDegree = 0 := by
      have := Polynomial.natDegree_pow_le (p := q) (n := m₀)
      rw [hq_le, mul_zero] at this
      exact Nat.eq_zero_of_le_zero this
    have hPK_le : PK.natDegree ≤ (q ^ m₀).natDegree :=
      Polynomial.natDegree_le_of_dvd hm₀ (pow_ne_zero m₀ hq_ne)
    omega
  have hq_res_ne : q.resultant q.derivative q.natDegree (q.natDegree - 1) ≠ 0 := by
    rw [Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hq_deg)]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_) ?_
    · exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    · exact (Polynomial.discr_ne_zero_iff hq_ne).mpr hq_sep
  let Q : (ℂ[X])[X] := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) q
  obtain ⟨d₀, hd₀_mem, hd₀_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) q
  have hd₀_ne : d₀ ≠ 0 := nonZeroDivisors.ne_zero hd₀_mem
  have hφd₀_ne : φ d₀ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr hd₀_ne
  have hQ_map : Q.map φ = C (φ d₀) * q := by
    change Q.map (algebraMap ℂ[X] K) = C (algebraMap ℂ[X] K d₀) * q
    rw [hd₀_eq, ← IsScalarTower.algebraMap_smul K d₀ q, Polynomial.smul_eq_C_mul]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hQ_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hφd₀_ne) hq_ne hQ_map.symm
  have hQ_deg : Q.natDegree = q.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hφ_inj (p := Q), hQ_map,
      Polynomial.natDegree_C_mul hφd₀_ne]
  have hQ_deg_pos : 0 < Q.natDegree := hQ_deg ▸ hq_deg
  have hQ_lc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hQ_res_ne : Q.resultant Q.derivative Q.natDegree (Q.natDegree - 1) ≠ 0 := by
    intro hres0
    have hmap_res :
        φ (Q.resultant Q.derivative Q.natDegree (Q.natDegree - 1)) =
          (C (φ d₀) * q).resultant (C (φ d₀) * q.derivative)
            q.natDegree (q.natDegree - 1) := by
      rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hQ_map, hQ_deg,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [hres0, map_zero, Polynomial.resultant_C_mul_left,
      Polynomial.resultant_C_mul_right] at hmap_res
    have hpow1 : φ d₀ ^ (q.natDegree - 1) ≠ 0 := pow_ne_zero _ hφd₀_ne
    have hpow2 : φ d₀ ^ q.natDegree ≠ 0 := pow_ne_zero _ hφd₀_ne
    exact absurd hmap_res.symm (mul_ne_zero hpow1 (mul_ne_zero hpow2 hq_res_ne))
  obtain ⟨m, hm_dvd⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hPK_ne
  rcases hm_dvd with ⟨AK, hAK⟩
  have hqm_dvd_Q : (q ^ m) ∣ (Q.map φ) ^ m := by
    rw [hQ_map, mul_pow]
    exact dvd_mul_left _ _
  obtain ⟨BK, hBK⟩ := hqm_dvd_Q
  have hAK_mul : (AK * BK) * PK = (Q.map φ) ^ m := by
    calc
      (AK * BK) * PK = BK * (PK * AK) := by ring
      _ = BK * (q ^ m) := by rw [← hAK]
      _ = (q ^ m) * BK := by rw [mul_comm]
      _ = (Q.map φ) ^ m := hBK.symm
  let A : (ℂ[X])[X] := IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) (AK * BK)
  obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) (AK * BK)
  have hd₁_ne : d₁ ≠ 0 := nonZeroDivisors.ne_zero hd₁_mem
  have hA_map : A.map φ = C (φ d₁) * (AK * BK) := by
    change A.map (algebraMap ℂ[X] K) = C (algebraMap ℂ[X] K d₁) * (AK * BK)
    rw [hd₁_eq, ← IsScalarTower.algebraMap_smul K d₁ (AK * BK), Polynomial.smul_eq_C_mul]
  have h_map_eq : (C d₁ * Q ^ m).map φ = (A * P).map φ := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_mul,
      hA_map, mul_assoc, hAK_mul]
  refine ⟨Q, A, d₁, m, hQ_deg_pos, hQ_lc, hQ_res_ne, hd₁_ne, ?_⟩
  exact Polynomial.map_injective φ hφ_inj h_map_eq

private lemma analyticAt_eval_polynomial_coeff {Q : (ℂ[X])[X]} (z₀ w₀ : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (Q.map (Polynomial.evalRingHom p.1)).eval p.2) (z₀, w₀) := by
  have hsum :
      AnalyticAt ℂ
        (fun p : ℂ × ℂ ↦
          ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).eval p.1 * p.2 ^ i)
        (z₀, w₀) :=
    Finset.analyticAt_fun_sum _ fun i _ ↦
      (((AnalyticOnNhd.eval_polynomial (Q.coeff i) z₀ (Set.mem_univ _)).comp
        (analyticAt_fst (p := (z₀, w₀)))).fun_mul (analyticAt_snd.fun_pow i))
  refine hsum.congr ?_
  filter_upwards with p
  have hdeg : (Q.map (Polynomial.evalRingHom p.1)).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]

/-- **Gunning–Rossi Lemma 3.B.13 (one-variable case)**: a continuous function on an open subset
`U ⊆ ℂ` satisfying a nontrivial polynomial relation `P(z, f(z)) = 0` throughout `U` is complex
analytic on `U`. -/
theorem analyticOnNhd_of_continuousOn_of_univariate_polynomial_relation
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContinuousOn f U)
    {P : Polynomial (Polynomial ℂ)} (hP : P ≠ 0)
    (hrel : ∀ z ∈ U, (P.map (Polynomial.evalRingHom z)).eval (f z) = 0) :
    AnalyticOnNhd ℂ f U := by
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  by_cases hdeg : P.natDegree = 0
  · obtain ⟨p₀, hp₀_eq⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have hp₀_ne : p₀ ≠ 0 := by
      intro hp0
      apply hP
      rw [← hp₀_eq, hp0, C_0]
    have hroots_inf : Set.Infinite {z : ℂ | p₀.IsRoot z} := by
      have hsub : Metric.ball z₀ r ⊆ {z : ℂ | p₀.IsRoot z} := by
        intro z hz
        have hrel_z := hrel z (hr_sub hz)
        rw [← hp₀_eq, Polynomial.map_C, Polynomial.eval_C,
          Polynomial.coe_evalRingHom] at hrel_z
        exact hrel_z
      exact (infinite_of_mem_nhds z₀ (Metric.ball_mem_nhds z₀ hr_pos)).mono hsub
    exact absurd hroots_inf (Polynomial.finite_setOfPred_isRoot hp₀_ne).not_infinite
  · have hdeg_pos : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg
    obtain ⟨Q, A, d₁, m, hQ_deg, hQ_lc, hQ_res, hd₁_ne, hpoly_eq⟩ :=
      exists_squarefree_factor_relation hP hdeg_pos
    have hQ_eval_zero_on_ball :
        ∀ z ∈ Metric.ball z₀ r, (Q.map (Polynomial.evalRingHom z)).eval (f z) = 0 := by
      have hd₁_fin : Set.Finite {z : ℂ | d₁.IsRoot z} :=
        Polynomial.finite_setOfPred_isRoot hd₁_ne
      have hd₁_dense : Dense {z : ℂ | d₁.eval z ≠ 0} := by
        have hcompl : (Set.univ \ {z : ℂ | d₁.IsRoot z}) = {z : ℂ | d₁.eval z ≠ 0} := by
          ext z
          simp [Polynomial.IsRoot]
        rw [← hcompl]
        exact dense_univ.sdiff_finite hd₁_fin
      have hQ_cont :
          ContinuousOn (fun z ↦ (Q.map (Polynomial.evalRingHom z)).eval (f z))
            (Metric.ball z₀ r) := by
        intro z hz
        let g : ℂ × ℂ → ℂ := fun p ↦ (Q.map (Polynomial.evalRingHom p.1)).eval p.2
        have hcomp_cont : ContinuousAt g (z, f z) :=
          (analyticAt_eval_polynomial_coeff z (f z)).continuousAt
        have hf_at : ContinuousWithinAt f (Metric.ball z₀ r) z :=
          (hf z (hr_sub hz)).mono hr_sub
        have hpair : ContinuousWithinAt (fun w ↦ (w, f w)) (Metric.ball z₀ r) z :=
          continuousWithinAt_id.prodMk hf_at
        exact hcomp_cont.continuousWithinAt.comp_of_eq hpair (Set.mapsTo_univ _ _) rfl
      have hQ_zero_dense :
          ∀ z ∈ Metric.ball z₀ r ∩ {w : ℂ | d₁.eval w ≠ 0},
            (Q.map (Polynomial.evalRingHom z)).eval (f z) = 0 := by
        intro z ⟨hz_ball, hzd₁⟩
        have h_eval_eq :=
          congrArg (fun R : (ℂ[X])[X] ↦ (R.map (Polynomial.evalRingHom z)).eval (f z)) hpoly_eq
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.coe_evalRingHom] at h_eval_eq
        have hP_z : (P.map (Polynomial.evalRingHom z)).eval (f z) = 0 := hrel z (hr_sub hz_ball)
        rw [hP_z, mul_zero, mul_eq_zero, or_iff_right hzd₁, pow_eq_zero_iff] at h_eval_eq
        · exact h_eval_eq
        · intro hm_zero
          rw [hm_zero, pow_zero, mul_one] at hpoly_eq
          have hrel_0 :=
            congrArg (fun R : (ℂ[X])[X] ↦ (R.map (Polynomial.evalRingHom z)).eval (f z)) hpoly_eq
          simp only [Polynomial.map_C, Polynomial.eval_C, Polynomial.map_mul,
            Polynomial.eval_mul, Polynomial.coe_evalRingHom, hP_z, mul_zero] at hrel_0
          exact hzd₁ hrel_0
      have hclosure_sub :
          Metric.ball z₀ r ⊆ closure (Metric.ball z₀ r ∩ {w : ℂ | d₁.eval w ≠ 0}) :=
        fun z hz ↦ hd₁_dense.open_subset_closure_inter isOpen_ball hz
      intro z hz
      have hct : ContinuousWithinAt (fun w ↦ (Q.map (Polynomial.evalRingHom w)).eval (f w))
          (Metric.ball z₀ r ∩ {w : ℂ | d₁.eval w ≠ 0}) z :=
        (hQ_cont z hz).mono Set.inter_subset_left
      exact hct.eq_const_of_mem_closure (hclosure_sub hz) hQ_zero_dense
    let R := Q.resultant Q.derivative Q.natDegree (Q.natDegree - 1)
    let bad := {z : ℂ | (R * Q.leadingCoeff).IsRoot z}
    have hbad_fin : Set.Finite bad :=
      Polynomial.finite_setOfPred_isRoot (mul_ne_zero hQ_res hQ_lc)
    have hnhds_punct : (bad \ {z₀})ᶜ ∈ 𝓝 z₀ := by
      have hclosed : IsClosed (bad \ {z₀}) := (hbad_fin.subset Set.sdiff_subset).isClosed
      exact hclosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (inter_mem (Metric.ball_mem_nhds z₀ hr_pos) hnhds_punct)
    have hdiff_punct : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z := by
      have hmem : Metric.ball z₀ ρ \ {z₀} ∈ 𝓝[≠] z₀ := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Metric.ball z₀ ρ, Metric.ball_mem_nhds z₀ hρ_pos, fun x hx ↦ hx⟩
      filter_upwards [hmem] with z₁ ⟨hz₁_ball, hz₁_ne⟩
      have hz₁_r : z₁ ∈ Metric.ball z₀ r := (hρ_sub hz₁_ball).1
      have hz₁_good : z₁ ∉ bad \ {z₀} := (hρ_sub hz₁_ball).2
      have hz₁_not_bad : z₁ ∉ bad := fun h ↦ hz₁_good ⟨h, hz₁_ne⟩
      have hmul_ne : (R * Q.leadingCoeff).eval z₁ ≠ 0 := hz₁_not_bad
      rw [Polynomial.eval_mul, mul_ne_zero_iff] at hmul_ne
      have hR_z₁ : R.eval z₁ ≠ 0 := hmul_ne.1
      have hlc_z₁ : Q.leadingCoeff.eval z₁ ≠ 0 := hmul_ne.2
      let Q₁ : ℂ[X] := Q.map (Polynomial.evalRingHom z₁)
      have hQ₁_deg : Q₁.natDegree = Q.natDegree :=
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z₁) hlc_z₁
      have hQ₁_res_ne : Q₁.resultant Q₁.derivative Q₁.natDegree (Q₁.natDegree - 1) ≠ 0 := by
        have hderiv : Q₁.derivative = Q.derivative.map (Polynomial.evalRingHom z₁) :=
          Polynomial.derivative_map Q (Polynomial.evalRingHom z₁)
        rw [hQ₁_deg, hderiv]
        change (Q.map (Polynomial.evalRingHom z₁)).resultant
          (Q.derivative.map (Polynomial.evalRingHom z₁)) Q.natDegree (Q.natDegree - 1) ≠ 0
        rw [Polynomial.resultant_map_map]
        exact hR_z₁
      have hQ₁_deriv_ne : Q₁.derivative.eval (f z₁) ≠ 0 := by
        intro hderiv0
        have hQ₁_root : Q₁.eval (f z₁) = 0 := hQ_eval_zero_on_ball z₁ hz₁_r
        have hnot_coprime : ¬ IsCoprime Q₁ Q₁.derivative := by
          intro hcop
          rcases hcop with ⟨u, v, huv⟩
          have hev := congrArg (Polynomial.eval (f z₁)) huv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
            hQ₁_root, hderiv0, mul_zero, add_zero] at hev
          exact one_ne_zero hev.symm
        have hQ₁_ne : Q₁ ≠ 0 := by
          intro h0
          have := congrArg Polynomial.natDegree h0
          rw [hQ₁_deg, Polynomial.natDegree_zero] at this
          omega
        have hres0 : Q₁.resultant Q₁.derivative Q₁.natDegree (Q₁.natDegree - 1) = 0 := by
          have : Q₁.resultant Q₁.derivative = 0 :=
            Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hQ₁_ne, hnot_coprime⟩
          rw [Polynomial.resultant, Polynomial.natDegree_derivative] at this
          exact this
        exact hQ₁_res_ne hres0
      let F : ℂ × ℂ → ℂ := fun p ↦ (Q.map (Polynomial.evalRingHom p.1)).eval p.2
      have hF_an : AnalyticAt ℂ F (z₁, f z₁) := analyticAt_eval_polynomial_coeff z₁ (f z₁)
      have hF_zero : F (z₁, f z₁) = 0 := hQ_eval_zero_on_ball z₁ hz₁_r
      have hF_deriv : deriv (fun w ↦ F (z₁, w)) (f z₁) ≠ 0 := by
        have hfun : (fun w ↦ F (z₁, w)) = Q₁.eval := rfl
        rw [hfun, Polynomial.deriv]
        exact hQ₁_deriv_ne
      obtain ⟨g, hg_an, _, _, hg_iff⟩ :=
        hF_an.exists_analyticAt_eventually_eq_zero_iff hF_zero hF_deriv
      have hf_at : ContinuousAt f z₁ := hf.continuousAt (hU.mem_nhds (hr_sub hz₁_r))
      have hpair_nhds : Filter.Tendsto (fun w ↦ (w, f w)) (𝓝 z₁) (𝓝 (z₁, f z₁)) :=
        continuousAt_id.prodMk hf_at
      have hF_ev : ∀ᶠ w in 𝓝 z₁, F (w, f w) = 0 := by
        filter_upwards
          [Metric.ball_mem_nhds z₁ (sub_pos.mpr (Metric.mem_ball.mp hz₁_r))] with w hw
        have hw_ball : w ∈ Metric.ball z₀ r := by
          rw [Metric.mem_ball] at hw ⊢
          linarith [hw, dist_triangle w z₁ z₀]
        exact hQ_eval_zero_on_ball w hw_ball
      have hfg_ev : g =ᶠ[𝓝 z₁] f := by
        filter_upwards [hpair_nhds.eventually hg_iff, hF_ev] with w hw1 hw2
        exact hw1.mp hw2
      exact (hg_an.congr hfg_ev).differentiableAt
    exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_punct (hf.continuousAt (hU.mem_nhds hz₀))

/-! ### Multivariate case via nonvanishing homogeneous change of coordinates and Osgood's lemma -/

private lemma exists_good_coord_equiv {σ : Type*} [Finite σ] [DecidableEq σ]
    (cTop : MvPolynomial σ ℂ) (hcTop : cTop ≠ 0) :
    ∃ L : (σ → ℂ) ≃L[ℂ] (σ → ℂ),
      ∀ i : σ, MvPolynomial.eval (L (Pi.single i 1)) cTop ≠ 0 := by
  have := Fintype.ofFinite σ
  have hcont : Continuous fun v : σ → (σ → ℂ) ↦ (Matrix.of fun j i ↦ v i j).det := by
    refine Continuous.matrix_det (continuous_matrixOf.mpr ?_)
    exact continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_apply j).comp (continuous_apply i)
  let e : σ → (σ → ℂ) := fun i ↦ Pi.single i (1 : ℂ)
  have hdet1 : (Matrix.of fun j i ↦ e i j).det ≠ 0 := by
    have hmat : (Matrix.of fun j i ↦ e i j) = (1 : Matrix σ σ ℂ) := by
      ext j i
      simp [e, Matrix.one_apply, Pi.single_apply]
    rw [hmat, Matrix.det_one]
    exact one_ne_zero
  have hopen : IsOpen {v : σ → (σ → ℂ) | (Matrix.of fun j i ↦ v i j).det ≠ 0} :=
    isOpen_compl_singleton.preimage hcont
  obtain ⟨U, hU, hU_sub⟩ := isOpen_pi_iff'.mp hopen e hdet1
  have hdense := MvPolynomial.dense_setOf_eval_ne_zero cTop hcTop
  have hv_ex : ∀ i : σ, ∃ w : σ → ℂ, w ∈ U i ∧ MvPolynomial.eval w cTop ≠ 0 := fun i ↦ by
    obtain ⟨w, hw_ne, hwU⟩ := hdense.exists_mem_open (hU i).1 ⟨e i, (hU i).2⟩
    exact ⟨w, hwU, hw_ne⟩
  choose v hvU hv_ne using hv_ex
  let M : Matrix σ σ ℂ := Matrix.of fun j i ↦ v i j
  have hM_det : M.det ≠ 0 := hU_sub fun i _ ↦ hvU i
  let f : (σ → ℂ) →ₗ[ℂ] (σ → ℂ) := Matrix.toLin' M
  have hf_det : LinearMap.det f ≠ 0 := by
    simpa only [f, LinearMap.det_toLin'] using hM_det
  let L : (σ → ℂ) ≃L[ℂ] (σ → ℂ) :=
    (f.equivOfIsUnitDet (IsUnit.mk0 _ hf_det)).toContinuousLinearEquiv
  refine ⟨L, fun i ↦ ?_⟩
  have hL_single : L (Pi.single i 1) = v i := by
    change
      (f.equivOfIsUnitDet (IsUnit.mk0 _ hf_det)).toContinuousLinearEquiv (Pi.single i 1) = v i
    rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearMap.equivOfIsUnitDet_apply]
    simp only [f, Matrix.toLin'_apply, Matrix.mulVec_single_one]
    ext j
    simp [Matrix.col_apply, M]
  rw [hL_single]
  exact hv_ne i

private lemma analyticAt_eval_slice_poly {σ : Type*} [DecidableEq σ]
    {P : (MvPolynomial σ ℂ)[X]} {k : ℕ}
    (L : (σ → ℂ) ≃L[ℂ] (σ → ℂ))
    (hL : ∀ i : σ, MvPolynomial.eval (L (Pi.single i 1))
      (MvPolynomial.homogeneousComponent (P.coeff k).totalDegree (P.coeff k)) ≠ 0)
    (y : σ → ℂ) (i : σ) :
    ∃ Q : (ℂ[X])[X], Q ≠ 0 ∧ ∀ t : ℂ,
      Q.map (Polynomial.evalRingHom t) =
        P.map (MvPolynomial.eval (L (Function.update y i t))) := by
  let g : σ → ℂ[X] := fun j ↦
    Polynomial.C (L (Function.update y i 0) j) +
      Polynomial.C (L (Pi.single i 1) j) * Polynomial.X
  let φ : MvPolynomial σ ℂ →+* ℂ[X] := (MvPolynomial.aeval g : MvPolynomial σ ℂ →ₐ[ℂ] ℂ[X])
  let Q : (ℂ[X])[X] := P.map φ
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hcoeff0 : Q.coeff k = 0 := by rw [hQ0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map] at hcoeff0
    have hdeg_coeff : (φ (P.coeff k)).coeff (P.coeff k).totalDegree =
        MvPolynomial.eval (L (Pi.single i 1))
          (MvPolynomial.homogeneousComponent (P.coeff k).totalDegree (P.coeff k)) := by
      change (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id ℂ)) g (P.coeff k)).coeff
          (P.coeff k).totalDegree = _
      rw [MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (P.coeff k) (RingHom.id ℂ)
        _ _ le_rfl]
      rfl
    have h0' : (φ (P.coeff k)).coeff (P.coeff k).totalDegree = 0 := by
      rw [hcoeff0, Polynomial.coeff_zero]
    exact hL i (hdeg_coeff.symm.trans h0')
  refine ⟨Q, hQ_ne, fun t ↦ ?_⟩
  ext n
  simp only [Q, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  change (MvPolynomial.aeval g (P.coeff n)).eval t =
    MvPolynomial.eval (L (Function.update y i t)) (P.coeff n)
  rw [MvPolynomial.eval_aeval_C_add_C_mul_X]
  have hlin : L (Function.update y i 0) + t • L (Pi.single i 1) = L (Function.update y i t) := by
    rw [← map_smul, ← map_add]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      simp [Function.update_self, Pi.single_eq_same]
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [hlin]

/-- **Gunning–Rossi Lemma 3.B.13 (several-variable case)**: a continuous function on an open
subset `U ⊆ (σ → ℂ)` (with `σ : Type*` finite) satisfying a nontrivial polynomial relation
`P(z, f(z)) = 0` throughout `U` is complex analytic on `U`. -/
theorem analyticOnNhd_of_continuousOn_of_polynomial_relation
    {σ : Type*} [Fintype σ] {U : Set (σ → ℂ)} (hU : IsOpen U)
    {f : (σ → ℂ) → ℂ} (hf : ContinuousOn f U)
    {P : Polynomial (MvPolynomial σ ℂ)} (hP : P ≠ 0)
    (hrel : ∀ z ∈ U, (P.map (MvPolynomial.eval z)).eval (f z) = 0) :
    AnalyticOnNhd ℂ f U := by
  by_cases hσ : IsEmpty σ
  · have : IsEmpty σ := hσ
    intro z₀ _
    refine (analyticAt_const (𝕜 := ℂ) (v := f z₀) (x := z₀)).congr ?_
    filter_upwards with y
    exact congrArg f (Subsingleton.elim _ _)
  · rw [not_isEmpty_iff] at hσ
    classical
    obtain ⟨k, hk⟩ : ∃ k : ℕ, P.coeff k ≠ 0 :=
      ⟨P.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hP⟩
    let c : MvPolynomial σ ℂ := P.coeff k
    let cTop : MvPolynomial σ ℂ := MvPolynomial.homogeneousComponent c.totalDegree c
    have hcTop : cTop ≠ 0 := by
      obtain ⟨m, hm_supp, hm_deg⟩ :=
        Finset.exists_mem_eq_sup c.support (MvPolynomial.support_nonempty.mpr hk)
          (fun d : σ →₀ ℕ ↦ Multiset.card (Finsupp.toMultiset d))
      have hm_deg' : m.degree = c.totalDegree := by
        have hsum : m.degree = m.sum fun _ ↦ id := by
          rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
          simp [Finsupp.sum]
        rw [hsum, ← Finsupp.card_toMultiset, MvPolynomial.totalDegree_eq, hm_deg]
      intro h0
      have hcoeff0 : cTop.coeff m = 0 := by rw [h0]; rfl
      rw [MvPolynomial.coeff_homogeneousComponent] at hcoeff0
      split_ifs at hcoeff0 with h
      · exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff0
      · exact h hm_deg'
    obtain ⟨L, hL⟩ := exists_good_coord_equiv cTop hcTop
    let V : Set (σ → ℂ) := L ⁻¹' U
    have hV : IsOpen V := hU.preimage L.continuous
    have hfL_cont : ContinuousOn (f ∘ L) V :=
      hf.comp L.continuous.continuousOn (fun _ hx ↦ hx)
    have hfL_diff : ∀ y ∈ V, ∀ i : σ,
        DifferentiableAt ℂ (fun t : ℂ ↦ (f ∘ L) (Function.update y i t)) (y i) := by
      intro y hy i
      let U_i : Set ℂ := {t : ℂ | L (Function.update y i t) ∈ U}
      have hupd_cont : Continuous fun t : ℂ ↦ Function.update y i t := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self]
          exact continuous_id
        · simp only [Function.update_of_ne hj]
          exact continuous_const
      have hslice_cont : Continuous fun t : ℂ ↦ L (Function.update y i t) :=
        L.continuous.comp hupd_cont
      have hU_i : IsOpen U_i := hU.preimage hslice_cont
      have hfi_cont : ContinuousOn (fun t : ℂ ↦ f (L (Function.update y i t))) U_i :=
        hf.comp hslice_cont.continuousOn (fun _ hx ↦ hx)
      obtain ⟨Q, hQ_ne, hQ_eq⟩ := analyticAt_eval_slice_poly L hL y i
      have hfi_rel : ∀ t ∈ U_i,
          (Q.map (Polynomial.evalRingHom t)).eval (f (L (Function.update y i t))) = 0 := by
        intro t ht
        rw [hQ_eq t]
        exact hrel (L (Function.update y i t)) ht
      have hfi_an : AnalyticOnNhd ℂ (fun t : ℂ ↦ f (L (Function.update y i t))) U_i :=
        analyticOnNhd_of_continuousOn_of_univariate_polynomial_relation
          hU_i hfi_cont hQ_ne hfi_rel
      have hyi : y i ∈ U_i := by
        change L (Function.update y i (y i)) ∈ U
        rwa [Function.update_eq_self]
      exact (hfi_an (y i) hyi).differentiableAt
    have hfL_an : AnalyticOnNhd ℂ (f ∘ L) V :=
      fun y hy ↦ hfL_cont.analyticAt_of_differentiableAt_update (hV.mem_nhds hy) hfL_diff
    have hcomp : AnalyticOnNhd ℂ ((f ∘ L) ∘ L.symm) U :=
      hfL_an.comp (L.symm.analyticOnNhd U) (fun z hz ↦ by simpa [V] using hz)
    refine hcomp.congr hU ?_
    intro z _
    simp [Function.comp_apply]

/-! ### Positive witness and sharpness counterexample -/

/-- Positive witness for `analyticOnNhd_of_continuousOn_of_univariate_polynomial_relation`:
the principal square root `z ↦ z ^ ((1 / 2 : ℂ))` is continuous on `{z : ℂ | 0 < z.re}` and
satisfies `w^2 - z = 0`, hence is complex analytic on `{z : ℂ | 0 < z.re}`. -/
theorem analyticOnNhd_cpow_half_re_pos :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ ((1 : ℂ) / 2)) {z : ℂ | 0 < z.re} := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := Complex.isOpen_re_gt 0
  have hf : ContinuousOn (fun z : ℂ ↦ z ^ ((1 : ℂ) / 2)) U :=
    continuousOn_id.cpow_const fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inl hz)
  let P : (ℂ[X])[X] := Polynomial.X ^ 2 - Polynomial.C Polynomial.X
  have hP : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : (ℂ[X])[X] ↦ p.coeff 2) h0
    simp [P] at hcoeff
  have hrel : ∀ z ∈ U,
      (P.map (Polynomial.evalRingHom z)).eval (z ^ ((1 : ℂ) / 2)) = 0 := by
    intro z _
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.coe_evalRingHom]
    have hpow : (z ^ ((1 : ℂ) / 2)) ^ (2 : ℕ) = z := by
      have hhalf : ((1 : ℂ) / 2) = (2⁻¹ : ℂ) := by norm_num
      rw [hhalf]
      exact Complex.cpow_nat_inv_pow z two_ne_zero
    rw [hpow, sub_self]
  exact analyticOnNhd_of_continuousOn_of_univariate_polynomial_relation hU hf hP hrel

/-- Sharpness counterexample for `Complex.analyticOnNhd_of_continuousOn_of_polynomial_relation`:
the coordinatewise complex conjugate `z ↦ star (z i₀)` admits no nontrivial polynomial relation
on any nonempty open subset `U ⊆ (σ → ℂ)`. -/
theorem not_exists_polynomial_relation_conj
    {σ : Type*} [Finite σ] {U : Set (σ → ℂ)} (hU : IsOpen U) (hUne : U.Nonempty)
    (i₀ : σ) :
    ¬ ∃ P : Polynomial (MvPolynomial σ ℂ), P ≠ 0 ∧
      ∀ z ∈ U, (P.map (MvPolynomial.eval z)).eval (star (z i₀)) = 0 := by
  classical
  have := Fintype.ofFinite σ
  rintro ⟨P, hP, hrel⟩
  have hcont : ContinuousOn (fun z : σ → ℂ ↦ star (z i₀)) U :=
    (continuous_star.comp (continuous_apply i₀)).continuousOn
  have han : AnalyticOnNhd ℂ (fun z : σ → ℂ ↦ star (z i₀)) U :=
    analyticOnNhd_of_continuousOn_of_polynomial_relation hU hcont hP hrel
  obtain ⟨z₀, hz₀⟩ := hUne
  have hdiff : DifferentiableAt ℂ (fun z : σ → ℂ ↦ star (z i₀)) z₀ :=
    (han z₀ hz₀).differentiableAt
  have hupd_diff :
      DifferentiableAt ℂ (fun w : ℂ ↦ Function.update z₀ i₀ w) (z₀ i₀) := by
    let g : ℂ → (σ → ℂ) := fun w ↦
      Function.update z₀ i₀ 0 + ContinuousLinearMap.single ℂ (fun _ : σ ↦ ℂ) i₀ w
    have hg : DifferentiableAt ℂ g (z₀ i₀) :=
      (differentiableAt_const _).add
        (ContinuousLinearMap.single ℂ (fun _ : σ ↦ ℂ) i₀).differentiableAt
    have hge : g = Function.update z₀ i₀ := by
      ext w j
      by_cases hj : j = i₀
      · subst hj
        simp [g, Function.update_self, ContinuousLinearMap.single_apply, Pi.single_eq_same]
      · simp [g, Function.update_of_ne hj, ContinuousLinearMap.single_apply,
          Pi.single_eq_of_ne hj]
    rwa [hge] at hg
  have hdiff_coord : DifferentiableAt ℂ (fun w : ℂ ↦ conj w) (z₀ i₀) := by
    have hdiff' : DifferentiableAt ℂ (fun z : σ → ℂ ↦ star (z i₀))
        (Function.update z₀ i₀ (z₀ i₀)) := by
      rwa [Function.update_eq_self]
    have hcomp := hdiff'.comp (z₀ i₀) hupd_diff
    simpa only [Function.comp_def, Function.update_self, Complex.star_def] using hcomp
  exact Complex.not_differentiableAt_conj (z₀ i₀) hdiff_coord

end Complex

