module

public import PaperLib.Probability.RandomMatrixUniversality.AiryOperatorLower

import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Stochastic Airy Operator Eigenvalue Limit for GOE

Completes the Ramirez--Rider--Virág (2011) tridiagonal operator limit for the `β = 1` GOE top
eigenvalues:

* `ProbabilityTheory.tendsto_prob_coupledAiryEigenvalue_gt_add`: upper bound in probability via
  grid sampling of countable rational test subspaces.
* `ProbabilityTheory.tendsto_prob_abs_coupledAiryEigenvalue_sub_gt`: convergence in probability of
  every coupled tridiagonal eigenvalue to `airyPathEigenvalue (airyWienerPath p.1) r`.
* `ProbabilityTheory.tendsto_coupledAiryEigenvalue_joint_prob` and
  `ProbabilityTheory.tendsto_goe_joint_edge_prob`: joint `k`-point GOE Airy edge CDF convergence
  to `goeEdgeLimitCdf k s`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Section 4: Eigenvalue Upper Bound in Probability -/

/-- Support ceiling `max_i ((idx i).1 + 1)` of a tuple of rational step functions. -/
private def ratTupleSupp {r : ℕ} (idx : Fin (r + 1) → RatAiryIdx) : ℕ :=
  Finset.univ.sup fun i : Fin (r + 1) ↦ (idx i).1 + 1

private lemma ratTupleSupp_pos {r : ℕ} (idx : Fin (r + 1) → RatAiryIdx) :
    1 ≤ ratTupleSupp idx := by
  have h0 : (idx ⟨0, Nat.succ_pos r⟩).1 + 1 ≤ ratTupleSupp idx :=
    Finset.le_sup (f := fun i : Fin (r + 1) ↦ (idx i).1 + 1) (Finset.mem_univ _)
  omega

/-- Linear combinations of `ratAiryElem (idx i)` vanish on `[ratTupleSupp idx, ∞)` together with
their derivatives a.e. -/
private lemma airyForm_eq_compact_ratTuple {r : ℕ} (idx : Fin (r + 1) → RatAiryIdx)
    {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C) (a : Fin (r + 1) → ℝ) :
    airyForm B hB (∑ i, a i • ratAiryElem (idx i)) (∑ i, a i • ratAiryElem (idx i)) =
      airyFormCompact (ratTupleSupp idx : ℝ) B (∑ i, a i • ratAiryElem (idx i)) := by
  set ψ : AiryFormSpace := ∑ i, a i • ratAiryElem (idx i)
  have hL_nn : (0 : ℝ) ≤ (ratTupleSupp idx : ℝ) := Nat.cast_nonneg _
  have hzero : ∀ x ≥ (ratTupleSupp idx : ℝ), airyEval ψ x = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := hL_nn.trans hx
    have hsum : airyEval ψ x = ∑ i, a i * airyEval (ratAiryElem (idx i)) x := by
      have h := map_sum (airyEvalCLM hx0) (fun i ↦ a i • ratAiryElem (idx i)) Finset.univ
      rw [airyEvalCLM_apply hx0] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, airyEvalCLM_apply hx0, smul_eq_mul]
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ((idx i).1 + 1 : ℕ) ≤ ratTupleSupp idx :=
      Finset.le_sup (f := fun j : Fin (r + 1) ↦ (idx j).1 + 1) (Finset.mem_univ i)
    have hge : (((idx i).1 + 1 : ℕ) : ℝ) ≤ x := ((Nat.cast_le (α := ℝ)).mpr hi).trans hx
    rw [ratAiryElem_eval_zero_of_ge (idx i) hge, mul_zero]
  have hderiv : (airyDeriv ψ : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (ratTupleSupp idx : ℝ))] 0 := by
    have hd_sum : airyDeriv ψ = ∑ i, a i • airyDeriv (ratAiryElem (idx i)) := by
      have h := map_sum airyDerivCLM (fun i ↦ a i • ratAiryElem (idx i)) Finset.univ
      rw [airyDerivCLM_apply] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, airyDerivCLM_apply]
    have hae_fin : ∀ i : Fin (r + 1),
        (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioi (ratTupleSupp idx : ℝ))] 0 :=
      fun i ↦ ratAiryElem_deriv_ae_zero_tail (idx i) (by
        exact_mod_cast Finset.le_sup (f := fun j : Fin (r + 1) ↦ (idx j).1 + 1) (Finset.mem_univ i))
    have hae_all : ∀ᵐ x ∂volume.restrict (Ioi (ratTupleSupp idx : ℝ)),
        ∀ i : Fin (r + 1), (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) x = 0 :=
      ae_all_iff.mpr hae_fin
    have hsub : Ioi (ratTupleSupp idx : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hL_nn
    have hae_smul : ∀ᵐ x ∂volume.restrict (Ioi (ratTupleSupp idx : ℝ)),
        ∀ i : Fin (r + 1), ((a i • airyDeriv (ratAiryElem (idx i)) : AiryL2) : ℝ → ℝ) x =
          a i * (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) x :=
      ae_all_iff.mpr fun i ↦ ae_restrict_of_airyMeasure hsub (Lp.coeFn_smul _ _)
    filter_upwards [ae_restrict_of_airyMeasure hsub
        (hd_sum ▸ Lp.coeFn_fun_finsetSum Finset.univ
          (fun i ↦ a i • airyDeriv (ratAiryElem (idx i)))),
      hae_smul, hae_all] with x h1 h2 h3
    change (airyDeriv ψ : ℝ → ℝ) x = 0
    rw [h1]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h2 i, h3 i, mul_zero]
  rw [airyForm_compactSupport_eq B hB hL_nn ψ ψ hzero hzero hderiv hderiv, airyFormCompact_def]

/-- Countable upper-bound witness event for `(m, idx)`. -/
private def IsAiryUpperWitness (r : ℕ) (ε : ℝ) (m : ℕ) (idx : Fin (r + 1) → RatAiryIdx)
    (p : AiryCouplingSpace) : Prop :=
  IsAdmissibleNoise (airyWienerPath p.1) (m : ℝ) ∧
  |airyPathEigenvalue (airyWienerPath p.1) r| ≤ (m : ℝ) ∧
  (∀ a : Fin (r + 1) → ℚ,
    (1 / 2 : ℝ) * (∑ i, ((a i : ℝ) ^ 2)) ≤
      ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2 ∧
    airyFormCompact (ratTupleSupp idx : ℝ) (airyWienerPath p.1)
        (∑ i, (a i : ℝ) • ratAiryElem (idx i)) ≤
      (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) *
        ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2)

private lemma measurableSet_isAiryUpperWitness (r : ℕ) (ε : ℝ) (m : ℕ)
    (idx : Fin (r + 1) → RatAiryIdx) :
    MeasurableSet {p : AiryCouplingSpace | IsAiryUpperWitness r ε m idx p} := by
  have h1 : MeasurableSet {p : AiryCouplingSpace |
      IsAdmissibleNoise (airyWienerPath p.1) (m : ℝ)} :=
    (measurableSet_isAdmissibleNoise_nat m).preimage measurable_fst
  have h2 : MeasurableSet {p : AiryCouplingSpace |
      |airyPathEigenvalue (airyWienerPath p.1) r| ≤ (m : ℝ)} :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_airyPathEigenvalue r).comp measurable_fst))
      measurable_const
  have h3 : MeasurableSet {p : AiryCouplingSpace | ∀ a : Fin (r + 1) → ℚ,
      (1 / 2 : ℝ) * (∑ i, ((a i : ℝ) ^ 2)) ≤
        ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2 ∧
      airyFormCompact (ratTupleSupp idx : ℝ) (airyWienerPath p.1)
          (∑ i, (a i : ℝ) • ratAiryElem (idx i)) ≤
        (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) *
          ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2} := by
    have heq : {p : AiryCouplingSpace | ∀ a : Fin (r + 1) → ℚ,
          (1 / 2 : ℝ) * (∑ i, ((a i : ℝ) ^ 2)) ≤
            ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2 ∧
          airyFormCompact (ratTupleSupp idx : ℝ) (airyWienerPath p.1)
              (∑ i, (a i : ℝ) • ratAiryElem (idx i)) ≤
            (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) *
              ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2} =
        ⋂ a : Fin (r + 1) → ℚ,
          ({p : AiryCouplingSpace | (1 / 2 : ℝ) * (∑ i, ((a i : ℝ) ^ 2)) ≤
              ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2} ∩
            {p : AiryCouplingSpace | airyFormCompact (ratTupleSupp idx : ℝ) (airyWienerPath p.1)
                (∑ i, (a i : ℝ) • ratAiryElem (idx i)) ≤
              (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) *
                ‖airyFormInclusion (∑ i, (a i : ℝ) • ratAiryElem (idx i))‖ ^ 2}) := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.inter (MeasurableSet.const _) ?_
    have hcont_c : Continuous (fun w : ℕ → C(unitInterval, ℝ) ↦
        airyFormCompact (ratTupleSupp idx : ℝ) (airyWienerPath w)
          (∑ i, (a i : ℝ) • ratAiryElem (idx i))) := by
      have h0 := (continuous_airyFormCompact_add_ramp (ratTupleSupp idx)
        (∑ i, (a i : ℝ) • ratAiryElem (idx i))).comp
        (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
      convert h0 using 1
      ext w
      congr 1
      ext x
      simp
    exact measurableSet_le (hcont_c.measurable.comp measurable_fst)
      ((((measurable_airyPathEigenvalue r).comp measurable_fst).add measurable_const).mul
        measurable_const)
  exact h1.inter (h2.inter h3)

/-- Every admissible Brownian path satisfies `IsAiryUpperWitness r ε m idx p` for some
`(m, idx)`. -/
private lemma exists_upperWitness_of_admissible {r : ℕ} {ε : ℝ} (hε : 0 < ε)
    {p : AiryCouplingSpace} {C : ℝ} (hB : IsAdmissibleNoise (airyWienerPath p.1) C) :
    ∃ (m : ℕ) (idx : Fin (r + 1) → RatAiryIdx), IsAiryUpperWitness r ε m idx p := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max C |airyPathEigenvalue (airyWienerPath p.1) r|)
  have hBm : IsAdmissibleNoise (airyWienerPath p.1) (m : ℝ) :=
    ⟨hB.continuousOn, Nat.cast_nonneg m, fun x hx y hy ↦ (hB.osc_le x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hm) (by positivity))⟩
  have hlam_m : |airyPathEigenvalue (airyWienerPath p.1) r| ≤ (m : ℝ) :=
    (le_max_right _ _).trans hm
  obtain ⟨S⟩ := exists_airyEigenbasis (airyWienerPath p.1) hBm
  have hSr : S.ev r = airyPathEigenvalue (airyWienerPath p.1) r := by
    rw [airyPathEigenvalue_of_admissible hBm r, airyEigenvalue_eq_of_basis S r]
  -- Bound `‖∑ a_i • S.ef i‖ ≤ U₀` for unit `a`.
  set U₀ : ℝ := Real.sqrt (2 * ((m : ℝ) + airyGardingShift (m : ℝ) + 1))
  have hU0_pos : 0 < U₀ := by
    have : 0 ≤ airyGardingShift (m : ℝ) := by rw [airyGardingShift_def]; positivity
    exact Real.sqrt_pos.mpr (by positivity)
  set D : ℝ := (2 + 6 * (m : ℝ)) * (2 * U₀ + 1) + ((m : ℝ) + ε / 2) * 3
  have hD_pos : 0 < D := by positivity
  set η : ℝ := min (1 / (4 * Real.sqrt (r + 1 : ℕ)))
    (ε / (4 * D * Real.sqrt (r + 1 : ℕ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hex_i : ∀ i : Fin (r + 1), ∃ idx : RatAiryIdx, ‖ratAiryElem idx - S.ef i.val‖ < η :=
    fun i ↦ exists_ratAiryElem_approx (S.ef i.val) hη_pos
  let idx : Fin (r + 1) → RatAiryIdx := fun i ↦ (hex_i i).choose
  have hidx_bd : ∀ i : Fin (r + 1), ‖ratAiryElem (idx i) - S.ef i.val‖ < η :=
    fun i ↦ (hex_i i).choose_spec
  refine ⟨m, idx, hBm, hlam_m, fun q ↦ ?_⟩
  set a : Fin (r + 1) → ℝ := fun i ↦ (q i : ℝ)
  set ψ : AiryFormSpace := ∑ i, a i • ratAiryElem (idx i)
  rw [← airyForm_eq_compact_ratTuple idx hBm a]
  by_cases ha0 : a = 0
  · have hq0 : ∀ i, (q i : ℝ) = 0 := fun i ↦ congrFun ha0 i
    have hψ0 : ψ = 0 := by simp [ψ, a, hq0]
    simp [ha0, hq0, hψ0]
  · obtain ⟨s, hs_pos, hb1⟩ := exists_unit_norm_scale ha0
    set b : Fin (r + 1) → ℝ := fun i ↦ s⁻¹ * a i
    have hs_sq : s ^ 2 = ∑ i, (a i) ^ 2 := by
      have h1 : (s⁻¹) ^ 2 * ∑ i, (a i) ^ 2 = 1 := by
        simpa [b, mul_pow, ← Finset.mul_sum] using hb1
      have h2 := congrArg (fun x ↦ s ^ 2 * x) h1
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_pos.ne', one_pow, one_mul, mul_one] at h2
      exact h2.symm
    have hpos : 0 < ∑ i, (a i) ^ 2 := by rw [← hs_sq]; exact sq_pos_of_pos hs_pos
    set u_e : AiryFormSpace := ∑ i, b i • S.ef i.val
    set ψ_b : AiryFormSpace := ∑ i, b i • ratAiryElem (idx i)
    -- Orthonormality of `J(S.ef i)` gives `‖J u_e‖ = 1` and `Q_B(u_e, u_e) ≤ S.ev r`.
    have hJue_sq : ‖airyFormInclusion u_e‖ ^ 2 = 1 := by
      have hmap : airyFormInclusion u_e =
          ∑ i : Fin (r + 1), b i • airyFormInclusion (S.ef i.val) := by
        dsimp only [u_e]; rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hmap, ← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ i : Fin (r + 1),
          ⟪b i • airyFormInclusion (S.ef i.val),
            ∑ j : Fin (r + 1), b j • airyFormInclusion (S.ef j.val)⟫_ℝ = (b i) ^ 2 := fun i ↦ by
        rw [inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            S.norm_ef i.val, one_pow, mul_one, sq]
        · intro j _ hji
          rw [real_inner_smul_left, real_inner_smul_right,
            S.orthonormal.2 (Fin.val_ne_of_ne hji.symm), mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      exact hb1
    have hQue_le : airyForm (airyWienerPath p.1) hBm u_e u_e ≤
        airyPathEigenvalue (airyWienerPath p.1) r := by
      have hbil : airyForm (airyWienerPath p.1) hBm u_e u_e =
          ∑ i : Fin (r + 1), S.ev i.val * (b i) ^ 2 := by
        dsimp only [u_e]
        rw [map_sum (airyForm (airyWienerPath p.1) hBm), sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul, S.eigen_eq, map_sum, inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, S.norm_ef i.val,
            one_pow, mul_one]; ring
        · intro j _ hji
          rw [map_smul, real_inner_smul_right, S.orthonormal.2 (Fin.val_ne_of_ne hji.symm),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hbil, ← hSr]
      calc ∑ i : Fin (r + 1), S.ev i.val * (b i) ^ 2
          ≤ ∑ i : Fin (r + 1), S.ev r * (b i) ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (S.mono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
        _ = S.ev r := by rw [← Finset.mul_sum, hb1, mul_one]
    have hue_norm : ‖u_e‖ ≤ U₀ := by
      have hg := airyForm_garding (airyWienerPath p.1) hBm u_e
      rw [hJue_sq, mul_one] at hg
      have hnn : 0 ≤ 2 * ((m : ℝ) + airyGardingShift (m : ℝ) + 1) := by
        rw [airyGardingShift_def]; positivity
      have hsq : ‖u_e‖ ^ 2 ≤ U₀ ^ 2 := by
        dsimp only [U₀]; rw [Real.sq_sqrt hnn]
        linarith only [hg, hQue_le, (le_abs_self _).trans hlam_m]
      nlinarith only [hsq, norm_nonneg u_e, hU0_pos]
    have hdiff_le : ‖ψ_b - u_e‖ ≤ Real.sqrt (r + 1 : ℕ) * η := by
      have hrew : ψ_b - u_e = ∑ i : Fin (r + 1), b i • (ratAiryElem (idx i) - S.ef i.val) := by
        dsimp only [ψ_b, u_e]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      rw [hrew]
      have hcs : ∑ i : Fin (r + 1), |b i| ≤ Real.sqrt (r + 1 : ℕ) := by
        have hb1' : ∑ i : Fin (r + 1), (b i) ^ 2 = 1 := hb1
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin (r + 1) ↦ |b i|)
          (fun _ ↦ (1 : ℝ))
        simp only [mul_one, sq_abs, hb1', one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Real.sqrt_one, one_mul] at h1
        exact h1
      calc ‖∑ i : Fin (r + 1), b i • (ratAiryElem (idx i) - S.ef i.val)‖
          ≤ ∑ i : Fin (r + 1), ‖b i • (ratAiryElem (idx i) - S.ef i.val)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (r + 1), |b i| * η := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hidx_bd i).le (abs_nonneg _)
        _ = (∑ i : Fin (r + 1), |b i|) * η := (Finset.sum_mul _ _ _).symm
        _ ≤ Real.sqrt (r + 1 : ℕ) * η := mul_le_mul_of_nonneg_right hcs hη_pos.le
    have hrn_pos : 0 < Real.sqrt (r + 1 : ℕ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos r))
    have hdiff_q : ‖ψ_b - u_e‖ ≤ 1 / 4 := by
      have hle := min_le_left (1 / (4 * Real.sqrt (r + 1 : ℕ)))
        (ε / (4 * D * Real.sqrt (r + 1 : ℕ)))
      have h1 := mul_le_mul_of_nonneg_left hle hrn_pos.le
      have hcancel : Real.sqrt (r + 1 : ℕ) * (1 / (4 * Real.sqrt (r + 1 : ℕ))) = 1 / 4 := by
        field_simp [hrn_pos.ne']
      linarith only [hdiff_le, h1, hcancel]
    have hdiff_eps : D * ‖ψ_b - u_e‖ ≤ ε / 4 := by
      have hle := min_le_right (1 / (4 * Real.sqrt (r + 1 : ℕ)))
        (ε / (4 * D * Real.sqrt (r + 1 : ℕ)))
      have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hD_pos.le hrn_pos.le)
      have hcancel : D * Real.sqrt (r + 1 : ℕ) * (ε / (4 * D * Real.sqrt (r + 1 : ℕ))) = ε / 4 := by
        field_simp [hD_pos.ne', hrn_pos.ne']
      nlinarith only [hdiff_le, h1, hcancel, hD_pos]
    have hJue_n : ‖airyFormInclusion u_e‖ = 1 := by
      nlinarith only [hJue_sq, norm_nonneg (airyFormInclusion u_e)]
    have hJ_diff : |‖airyFormInclusion ψ_b‖ - 1| ≤ ‖ψ_b - u_e‖ := by
      rw [← hJue_n]
      exact (abs_norm_sub_norm_le _ _).trans
        (by rw [← map_sub]; exact norm_airyFormInclusion_le _)
    have hJ_lo : 3 / 4 ≤ ‖airyFormInclusion ψ_b‖ := by
      linarith only [(abs_le.mp hJ_diff).1, hdiff_q]
    have hJ_hi : ‖airyFormInclusion ψ_b‖ ≤ 5 / 4 := by
      linarith only [(abs_le.mp hJ_diff).2, hdiff_q]
    have hJ_half : (1 / 2 : ℝ) ≤ ‖airyFormInclusion ψ_b‖ ^ 2 := by nlinarith only [hJ_lo]
    have hJ_sq_diff : |‖airyFormInclusion ψ_b‖ ^ 2 - 1| ≤ 3 * ‖ψ_b - u_e‖ := by
      rw [show ‖airyFormInclusion ψ_b‖ ^ 2 - 1 =
        (‖airyFormInclusion ψ_b‖ - 1) * (‖airyFormInclusion ψ_b‖ + 1) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ ‖airyFormInclusion ψ_b‖ + 1 by positivity)]
      nlinarith only [hJ_diff, hJ_hi, norm_nonneg (ψ_b - u_e),
        abs_nonneg (‖airyFormInclusion ψ_b‖ - 1)]
    have hQ_diff : |airyForm (airyWienerPath p.1) hBm ψ_b ψ_b -
        airyForm (airyWienerPath p.1) hBm u_e u_e| ≤
        (2 + 6 * (m : ℝ)) * (2 * U₀ + 1) * ‖ψ_b - u_e‖ := by
      have hψn : ‖ψ_b‖ ≤ U₀ + 1 := by
        have := norm_sub_norm_le ψ_b u_e; linarith only [this, hue_norm, hdiff_q]
      have h1 := abs_airyForm_quad_sub_le hBm ψ_b u_e
      have h2 := mul_le_mul_of_nonneg_left
        (show ‖ψ_b‖ + ‖u_e‖ ≤ 2 * U₀ + 1 by linarith only [hψn, hue_norm])
        (by positivity : 0 ≤ (2 + 6 * (m : ℝ)) * ‖ψ_b - u_e‖)
      linarith only [h1, h2]
    have hQ_unit : airyForm (airyWienerPath p.1) hBm ψ_b ψ_b ≤
        (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) * ‖airyFormInclusion ψ_b‖ ^ 2 := by
      set Λ := airyPathEigenvalue (airyWienerPath p.1) r
      have h1 := (abs_le.mp hQ_diff).2
      have h2 : (Λ + ε / 2) * (1 - ‖airyFormInclusion ψ_b‖ ^ 2) ≤
          ((m : ℝ) + ε / 2) * (3 * ‖ψ_b - u_e‖) := by
        have habs : |(Λ + ε / 2) * (1 - ‖airyFormInclusion ψ_b‖ ^ 2)| ≤
            ((m : ℝ) + ε / 2) * (3 * ‖ψ_b - u_e‖) := by
          rw [abs_mul, abs_sub_comm]
          have hlam_add : |Λ + ε / 2| ≤ (m : ℝ) + ε / 2 :=
            (abs_add_le _ _).trans (by rw [abs_of_pos (half_pos hε)]; linarith only [hlam_m])
          exact mul_le_mul hlam_add hJ_sq_diff (abs_nonneg _) (by positivity)
        exact (le_abs_self _).trans habs
      have h3 : airyForm (airyWienerPath p.1) hBm ψ_b ψ_b ≤
          (Λ + ε / 2) * ‖airyFormInclusion ψ_b‖ ^ 2 + D * ‖ψ_b - u_e‖ - ε / 2 := by
        dsimp only [D]; linarith only [h1, hQue_le, h2]
      linarith only [h3, hdiff_eps, hε]
    -- Scale back by `s = √(∑ a_i²)`.
    have hscale : ψ = s • ψ_b := by
      dsimp only [ψ, ψ_b, b]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    have hJ_scale : ‖airyFormInclusion ψ‖ ^ 2 = (∑ i, (a i) ^ 2) * ‖airyFormInclusion ψ_b‖ ^ 2 := by
      rw [hscale, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq]
    refine ⟨?_, ?_⟩
    · rw [hJ_scale]; nlinarith only [hJ_half, hpos]
    · change airyForm (airyWienerPath p.1) hBm ψ ψ ≤
          (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) * ‖airyFormInclusion ψ‖ ^ 2
      rw [hJ_scale, hscale, map_smul, map_smul (airyForm (airyWienerPath p.1) hBm), smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hss : s * (s * airyForm (airyWienerPath p.1) hBm ψ_b ψ_b) =
          (∑ i, (a i) ^ 2) * airyForm (airyWienerPath p.1) hBm ψ_b ψ_b := by
        rw [← mul_assoc, ← sq, hs_sq]
      rw [hss]
      nlinarith only [hQ_unit, hpos]

/-- Extend `IsAiryUpperWitness` from rational `a : Fin (r + 1) → ℚ` to all real
`a : Fin (r + 1) → ℝ`. -/
private lemma upperWitness_real {r : ℕ} {ε : ℝ} {m : ℕ} {idx : Fin (r + 1) → RatAiryIdx}
    {p : AiryCouplingSpace} (hw : IsAiryUpperWitness r ε m idx p) (a : Fin (r + 1) → ℝ) :
    (1 / 2 : ℝ) * (∑ i, (a i) ^ 2) ≤
      ‖airyFormInclusion (∑ i, a i • ratAiryElem (idx i))‖ ^ 2 ∧
    airyForm (airyWienerPath p.1) hw.1 (∑ i, a i • ratAiryElem (idx i))
        (∑ i, a i • ratAiryElem (idx i)) ≤
      (airyPathEigenvalue (airyWienerPath p.1) r + ε / 2) *
        ‖airyFormInclusion (∑ i, a i • ratAiryElem (idx i))‖ ^ 2 := by
  have hex : ∀ (n : ℕ) (i : Fin (r + 1)),
      ∃ q : ℚ, |(q : ℝ) - a i| < 1 / ((n + 1 : ℕ) : ℝ) := fun n i ↦ by
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show a i - 1 / ((n + 1 : ℕ) : ℝ) <
      a i + 1 / ((n + 1 : ℕ) : ℝ) by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let q : ℕ → Fin (r + 1) → ℚ := fun n i ↦ (hex n i).choose
  have hq_lim : Tendsto (fun n : ℕ ↦ fun i : Fin (r + 1) ↦ (q n i : ℝ)) atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hbd := (hex n i).choose_spec
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n))]
      have h2 := (div_lt_iff₀ hδ).mp hn₀
      have h3 : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith only [h2, h3, hδ]
    exact hbd.trans h1
  let f : (Fin (r + 1) → ℝ) → AiryFormSpace := fun b ↦ ∑ i, b i • ratAiryElem (idx i)
  have hf_cont : Continuous f := by fun_prop
  have hJ_cont : Continuous (fun b : Fin (r + 1) → ℝ ↦ ‖airyFormInclusion (f b)‖ ^ 2) :=
    ((airyFormInclusion.continuous.comp hf_cont).norm).pow 2
  have hS_cont : Continuous (fun b : Fin (r + 1) → ℝ ↦ (1 / 2 : ℝ) * ∑ i, (b i) ^ 2) := by
    fun_prop
  have hQ_cont : Continuous (fun b : Fin (r + 1) → ℝ ↦
      airyForm (airyWienerPath p.1) hw.1 (f b) (f b)) := by
    have hbil : Continuous (fun z : AiryFormSpace × AiryFormSpace ↦
        airyForm (airyWienerPath p.1) hw.1 z.1 z.2) :=
      (airyForm (airyWienerPath p.1) hw.1).isBoundedBilinearMap.continuous
    exact hbil.comp (hf_cont.prodMk hf_cont)
  refine ⟨le_of_tendsto_of_tendsto (hS_cont.continuousAt.tendsto.comp hq_lim)
      (hJ_cont.continuousAt.tendsto.comp hq_lim)
      (Eventually.of_forall fun n ↦ (hw.2.2 (q n)).1),
    le_of_tendsto_of_tendsto (hQ_cont.continuousAt.tendsto.comp hq_lim)
      ((continuous_const.mul hJ_cont).continuousAt.tendsto.comp hq_lim)
      (Eventually.of_forall fun n ↦ ?_)⟩
  have hspec := (hw.2.2 (q n)).2
  rwa [← airyForm_eq_compact_ratTuple idx hw.1 (fun i ↦ (q n i : ℝ))] at hspec

/-- For a single fixed witness `(m, idx)`, there exist deterministic `c, ω > 0` and `N₀ ≥ 64` such
that for all `N ≥ N₀`, on `IsAiryUpperWitness r ε m idx p ∧ IsAiryGoodEvent N c p ∧
IsAiryGoodMod (ratTupleSupp idx + 2) (airyMesh N) ω p`, we have
`coupledAiryEigenvalue N p r ≤ airyPathEigenvalue (airyWienerPath p.1) r + ε`. -/
private lemma exists_params_upperWitness {r : ℕ} {ε : ℝ} (hε : 0 < ε) (m : ℕ)
    (idx : Fin (r + 1) → RatAiryIdx) :
    ∃ (c ω : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < ω ∧ 64 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ p : AiryCouplingSpace,
        IsAiryUpperWitness r ε m idx p →
        IsAiryGoodEvent N c p →
        IsAiryGoodMod (ratTupleSupp idx + 2) (airyMesh N) ω p →
        coupledAiryEigenvalue N p r ≤ airyPathEigenvalue (airyWienerPath p.1) r + ε := by
  set Lmax : ℕ := ratTupleSupp idx
  set R : ℝ := ((Lmax + 2 : ℕ) : ℝ)
  have hLmax_pos : 1 ≤ Lmax := ratTupleSupp_pos idx
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  -- Extract uniform step-coefficient bound `M_c` across `i : Fin (r + 1)`.
  have hc_ex : ∀ i : Fin (r + 1), ∃ (M_i : ℝ), 0 ≤ M_i ∧
      ∃ c : Fin (((idx i).1 + 1) * ((idx i).2.1 + 1)) → ℝ,
        (∀ k, |c k| ≤ M_i) ∧
        (airyDeriv (ratAiryElem (idx i)) : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦
          ∑ k : Fin (((idx i).1 + 1) * ((idx i).2.1 + 1)), c k *
            Set.indicator (Ioc ((k.val : ℝ) / ((idx i).2.1 + 1 : ℕ))
              (((k.val + 1 : ℕ) : ℝ) / ((idx i).2.1 + 1 : ℕ))) (fun _ ↦ 1) x := by
    intro i
    obtain ⟨c, hc⟩ := ratAiryElem_deriv_ae (idx i)
    refine ⟨∑ k, |c k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, c, fun k ↦
      Finset.single_le_sum (f := fun j ↦ |c j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k), hc⟩
  let M_c : ℝ := ∑ i : Fin (r + 1), (hc_ex i).choose
  have hMc_nn : 0 ≤ M_c := Finset.sum_nonneg fun i _ ↦ (hc_ex i).choose_spec.1
  let Kmax : ℕ := Finset.univ.sup fun i : Fin (r + 1) ↦ ((idx i).1 + 1) * ((idx i).2.1 + 1)
  -- Uniform bound `‖φ_i - ψ_i‖ ≤ C_samp * √h` for each `i`.
  set C_samp : ℝ := Real.sqrt (r + 1 : ℕ) *
    Real.sqrt ((1 + R ^ 2 * (1 + R)) * ((Kmax + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2)
  have hCsamp_nn : 0 ≤ C_samp := by positivity
  set U_idx : ℝ := Real.sqrt (r + 1 : ℕ) * (∑ i : Fin (r + 1), ‖ratAiryElem (idx i)‖) + 1
  have hU_pos : 0 < U_idx := by
    have : 0 ≤ ∑ i : Fin (r + 1), ‖ratAiryElem (idx i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [U_idx]; positivity
  set E_idx : ℝ := (U_idx + 1) ^ 2 + 2 * R * (U_idx + 1) ^ 2
  have hE_pos : 0 < E_idx := by dsimp only [E_idx]; positivity
  set M_tot : ℝ := (U_idx + 1) ^ 2
  have hMtot_pos : 0 < M_tot := by positivity
  -- Pick `c > 0` and `ω > 0` small enough for the `ε / 8` budget.
  let c : ℝ := ε / (32 * (5 * E_idx + 8 * M_tot + 1))
  let ω : ℝ := ε / (32 * (2 * E_idx + 2 * M_tot + 1))
  have hc_pos : 0 < c := by positivity
  have hω_pos : 0 < ω := by positivity
  -- Pick `N₀ ≥ 64` so all `h`- and `√h`-terms are tiny.
  have hN_pow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
  have hsqrt_mesh : Tendsto (fun N : ℕ ↦ Real.sqrt (airyMesh N)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_airyMesh
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  set B_err : ℝ := (2 + 6 * (m : ℝ)) * (2 * U_idx + 1) +
    ((m : ℝ) + ε / 2) * (2 * U_idx + 1)
  have hBerr_pos : 0 < B_err := by positivity
  set H_err : ℝ := 5 * M_tot + (2 * R * E_idx + R ^ 2 * M_tot) +
    ((m : ℝ) + ε / 2) * (U_idx + 1) ^ 2 / 6
  have hHerr_pos : 0 < H_err := by positivity
  have hev : ∀ᶠ N in atTop,
      64 ≤ N ∧ r < N ∧ Lmax + 1 ≤ coupledCutoffBlocks N ∧
      airyMesh N ≤ 1 ∧
      C_samp * Real.sqrt (airyMesh N) ≤ min 1 (min (1 / (8 * U_idx + 4)) (ε / (32 * B_err))) ∧
      H_err * airyMesh N ≤ ε / 32 := by
    have hC_lim : Tendsto (fun N : ℕ ↦ C_samp * Real.sqrt (airyMesh N)) atTop (𝓝 0) := by
      simpa using hsqrt_mesh.const_mul C_samp
    filter_upwards [eventually_ge_atTop (max 64 (r + 1)),
      hN_pow.eventually_ge_atTop (3 * ((Lmax + 2 : ℕ) : ℝ)),
      tendsto_airyMesh.eventually (Iic_mem_nhds (lt_min zero_lt_one
        (by positivity : (0 : ℝ) < ε / (32 * H_err)))),
      hC_lim.eventually (Iic_mem_nhds (lt_min zero_lt_one
        (lt_min (by positivity : (0 : ℝ) < 1 / (8 * U_idx + 4))
          (by positivity : (0 : ℝ) < ε / (32 * B_err)))))]
      with N hN1 hN2 hhm hhs
    refine ⟨(le_max_left _ _).trans hN1, Nat.lt_of_succ_le ((le_max_right _ _).trans hN1), ?_,
      hhm.trans (min_le_left _ _), hhs, ?_⟩
    · rw [coupledCutoffBlocks_def]; refine Nat.le_floor ?_; push_cast at hN2 ⊢; linarith only [hN2]
    · have hle := hhm.trans (min_le_right _ _)
      have hm := mul_le_mul_of_nonneg_left hle hHerr_pos.le
      have hcancel : H_err * (ε / (32 * H_err)) = ε / 32 := by field_simp [hHerr_pos.ne']
      linarith only [hm, hcancel]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨c, ω, max N₀ 64, hc_pos, hω_pos, le_max_right _ _, fun N hN p hw hgood hmod ↦ ?_⟩
  obtain ⟨hN64, hrN, hLcut, hh1, hhs, hhm_err⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hh := airyMesh_pos hN1
  set M : ℕ := coupledBlockStart N (Lmax + 1)
  have hM_cut : M ≤ coupledCutoffIdx N := by
    rw [coupledCutoffIdx_def]; exact coupledBlockStart_mono N hLcut
  have hM_pred : M ≤ N - 1 := hM_cut.trans (coupledCutoffIdx_le_pred hN64)
  have hR_ge : ((M + 1 : ℕ) : ℝ) * airyMesh N ≤ R := by
    have h1 := coupledBlockStart_mul_mesh_le hN1 (Lmax + 1)
    have h2 := airyMesh_le_quarter hN64
    dsimp only [R, M]; push_cast at h1 ⊢; linarith only [h1, h2]
  have hLM_all : (Lmax : ℝ) ≤ (M : ℝ) * airyMesh N := by
    have h1 := lt_coupledBlockStart_add_one_mul_mesh hN1 (Lmax + 1)
    have h2 := airyMesh_le_quarter hN64
    dsimp only [M]; push_cast at h1 ⊢; linarith only [h1, h2]
  have hosc := isAiryGoodMod_imp_osc (Nat.succ_pos _) hh hmod
  -- Define grid-sampled vectors `u_i = airyGridSample N M (ratAiryElem (idx i))`.
  let u : Fin (r + 1) → (Fin N → ℝ) := fun i ↦ airyGridSample N M (ratAiryElem (idx i))
  have hu_sum : ∀ a : Fin (r + 1) → ℝ,
      ∑ i, a i • u i = airyGridSample N M (∑ i, a i • ratAiryElem (idx i)) := fun a ↦ by
    have hlin : ∀ (s : Finset (Fin (r + 1))),
        ∑ i ∈ s, a i • airyGridSample N M (ratAiryElem (idx i)) =
          airyGridSample N M (∑ i ∈ s, a i • ratAiryElem (idx i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, airyGridSample_add, airyGridSample_smul, ih]
    exact hlin Finset.univ
  -- Core unit-sphere bound for `a` with `∑ a_i² = 1`.
  have hunit : ∀ a : Fin (r + 1) → ℝ, ∑ i, (a i) ^ 2 = 1 →
      (1 / 4 : ℝ) ≤ ∑ j : Fin N, (∑ i, a i • u i) j ^ 2 ∧
      airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) (∑ i, a i • u i) ≤
        (airyPathEigenvalue (airyWienerPath p.1) r + ε) *
          (∑ j : Fin N, (∑ i, a i • u i) j ^ 2) := by
    intro a ha1
    set ψ : AiryFormSpace := ∑ i, a i • ratAiryElem (idx i)
    set ua : Fin N → ℝ := ∑ i, a i • u i
    set φ : AiryFormSpace := airyDiscreteEmbed N hN1 M ua
    have hua_eq : ua = airyGridSample N M ψ := hu_sum a
    have hua_zero : ∀ j : Fin N, M ≤ j.val → ua j = 0 := fun j hj ↦ by
      rw [hua_eq]; exact airyGridSample_of_ge ψ hj
    have hψ_norm : ‖ψ‖ ≤ U_idx := by
      have hcs : ∀ i : Fin (r + 1), |a i| ≤ 1 := fun i ↦ by
        have hsq : (a i) ^ 2 ≤ 1 := by
          rw [← ha1]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        rw [← sq_abs] at hsq; nlinarith only [hsq, abs_nonneg (a i)]
      have hsum : ‖ψ‖ ≤ ∑ i : Fin (r + 1), ‖ratAiryElem (idx i)‖ := by
        calc ‖ψ‖ ≤ ∑ i : Fin (r + 1), ‖a i • ratAiryElem (idx i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin (r + 1), ‖ratAiryElem (idx i)‖ := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              nlinarith only [hcs i, norm_nonneg (ratAiryElem (idx i))]
      have h1 : (1 : ℝ) ≤ Real.sqrt (r + 1 : ℕ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos r
      have hsnn : 0 ≤ ∑ i : Fin (r + 1), ‖ratAiryElem (idx i)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp only [U_idx]; nlinarith only [hsum, h1, hsnn]
    have hdiff_le : ‖φ - ψ‖ ≤ C_samp * Real.sqrt (airyMesh N) := by
      have hφ_sum : φ = ∑ i, a i • airyDiscreteEmbed N hN1 M (u i) := by
        dsimp only [φ, ua]; rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hφ_sum]
      have hrew : (∑ i, a i • airyDiscreteEmbed N hN1 M (u i)) - ψ =
          ∑ i, a i • (airyDiscreteEmbed N hN1 M (u i) - ratAiryElem (idx i)) := by
        dsimp only [ψ]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      rw [hrew]
      have hterm_i : ∀ i : Fin (r + 1),
          ‖airyDiscreteEmbed N hN1 M (u i) - ratAiryElem (idx i)‖ ≤
            Real.sqrt ((1 + R ^ 2 * (1 + R)) * ((Kmax + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2) *
              Real.sqrt (airyMesh N) := by
        intro i
        rcases (hc_ex i).choose_spec with ⟨_, c_i, hc_i, hderiv_i⟩
        have hLi_nat : (idx i).1 + 1 ≤ Lmax :=
          Finset.le_sup (f := fun j : Fin (r + 1) ↦ (idx j).1 + 1) (Finset.mem_univ i)
        have hLi_le : (((idx i).1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) * airyMesh N :=
          ((Nat.cast_le (α := ℝ)).mpr hLi_nat).trans hLM_all
        have hsq := norm_airyDiscreteEmbed_sample_sub_le hN1 (Nat.succ_pos _) hM_pred hLi_le
          hR_ge hMc_nn (fun k ↦ (hc_i k).trans (Finset.single_le_sum
            (fun j _ ↦ (hc_ex j).choose_spec.1) (Finset.mem_univ i)))
          (fun x hx ↦ ratAiryElem_eval_zero_of_ge (idx i) hx) hderiv_i
        have hK_le : (((idx i).1 + 1) * ((idx i).2.1 + 1) + 1 : ℕ) ≤ Kmax + 1 :=
          Nat.succ_le_succ (Finset.le_sup
            (f := fun j : Fin (r + 1) ↦ ((idx j).1 + 1) * ((idx j).2.1 + 1)) (Finset.mem_univ i))
        have hsq2 : ‖airyDiscreteEmbed N hN1 M (u i) - ratAiryElem (idx i)‖ ^ 2 ≤
            ((1 + R ^ 2 * (1 + R)) * ((Kmax + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2) * airyMesh N := by
          refine hsq.trans (mul_le_mul_of_nonneg_right ?_ hh.le)
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK_le) (by positivity)
        have hroot := Real.sqrt_le_sqrt hsq2
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hroot
      have hcs : ∑ i : Fin (r + 1), |a i| ≤ Real.sqrt (r + 1 : ℕ) := by
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin (r + 1) ↦ |a i|)
          (fun _ ↦ (1 : ℝ))
        simp only [mul_one, sq_abs, ha1, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Real.sqrt_one, one_mul] at h1
        exact h1
      calc ‖∑ i, a i • (airyDiscreteEmbed N hN1 M (u i) - ratAiryElem (idx i))‖
          ≤ ∑ i, ‖a i • (airyDiscreteEmbed N hN1 M (u i) - ratAiryElem (idx i))‖ := norm_sum_le _ _
        _ ≤ ∑ i, |a i| * (Real.sqrt ((1 + R ^ 2 * (1 + R)) * ((Kmax + 1 : ℕ) : ℝ) * (2 * M_c) ^ 2) *
              Real.sqrt (airyMesh N)) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hterm_i i) (abs_nonneg _)
        _ = (∑ i, |a i|) * _ := (Finset.sum_mul _ _ _).symm
        _ ≤ C_samp * Real.sqrt (airyMesh N) := by
            dsimp only [C_samp]; rw [mul_assoc (Real.sqrt _)]
            exact mul_le_mul_of_nonneg_right hcs (by positivity)
    have hdiff_le1 : ‖φ - ψ‖ ≤ 1 := hdiff_le.trans (hhs.trans (min_le_left _ _))
    have hφ_norm : ‖φ‖ ≤ U_idx + 1 := by
      have := norm_sub_norm_le φ ψ; linarith only [this, hψ_norm, hdiff_le1]
    have hw_real := upperWitness_real hw a
    rw [ha1, mul_one] at hw_real
    have hJ_diff : |‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2| ≤
        (2 * U_idx + 1) * ‖φ - ψ‖ := by
      have h1 : |‖airyFormInclusion φ‖ - ‖airyFormInclusion ψ‖| ≤ ‖φ - ψ‖ :=
        (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact norm_airyFormInclusion_le _)
      have h2 : ‖airyFormInclusion φ‖ + ‖airyFormInclusion ψ‖ ≤ 2 * U_idx + 1 := by
        linarith only [hφ_norm, hψ_norm, norm_airyFormInclusion_le φ, norm_airyFormInclusion_le ψ]
      rw [show ‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2 =
        (‖airyFormInclusion φ‖ - ‖airyFormInclusion ψ‖) *
          (‖airyFormInclusion φ‖ + ‖airyFormInclusion ψ‖) by ring,
        abs_mul, abs_of_nonneg (show 0 ≤ ‖airyFormInclusion φ‖ + ‖airyFormInclusion ψ‖ by
          positivity), mul_comm (2 * U_idx + 1)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hJ_φ_lo : (1 / 4 : ℝ) ≤ ‖airyFormInclusion φ‖ ^ 2 := by
      have hle := hdiff_le.trans ((hhs.trans (min_le_right _ _)).trans (min_le_left _ _))
      have h1 : (2 * U_idx + 1) * ‖φ - ψ‖ ≤ 1 / 4 := by
        have hpos : 0 < 8 * U_idx + 4 := by positivity
        have hm := mul_le_mul_of_nonneg_left hle hpos.le
        rw [mul_one_div_cancel hpos.ne'] at hm
        linarith only [hm]
      linarith only [(abs_le.mp hJ_diff).1, hw_real.1, h1]
    have hJ_sq := norm_airyFormInclusion_airyDiscreteEmbed_sq hN1 hM_pred hua_zero
    have hua_sq_lo : (1 / 4 : ℝ) ≤ ∑ j : Fin N, (ua j) ^ 2 := by
      nlinarith only [hJ_sq, hJ_φ_lo, sq_nonneg (airyMesh N), sq_nonneg ‖airyDeriv φ‖]
    have hua_sq_le : ∑ j : Fin N, (ua j) ^ 2 ≤ M_tot := by
      have hφ_sq : ‖φ‖ ^ 2 ≤ (U_idx + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφ_norm 2
      have h16 : (airyMesh N) ^ 2 / 6 ≤ 1 / 6 := by nlinarith only [hh.le, hh1]
      -- `‖J φ‖² + h²/6 ‖φ'‖² ≤ ‖airyWeight φ‖² + ‖airyDeriv φ‖² = ‖φ‖²`.
      have hJw : ‖airyFormInclusion φ‖ ^ 2 ≤ ‖airyWeight φ‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_airyFormInclusion_le_weight φ) 2
      have hsp := airyFormSpace_norm_sq_eq φ
      dsimp only [M_tot]
      nlinarith only [hJ_sq, hJw, hsp, hφ_sq, h16, sq_nonneg ‖airyDeriv φ‖]
    have hua_tail : ∑ j : Fin N with coupledCutoffIdx N ≤ j.val, (ua j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hua_zero j (hM_cut.trans (Finset.mem_filter.mp hj).2), zero_pow two_ne_zero]
    have hEua_le : airyDiscreteEnergy N hN1 (coupledCutoffIdx N) ua ≤ E_idx := by
      rw [airyDiscreteEnergy_def]
      have hgrad_eq : (airyMesh N)⁻¹ ^ 2 * (ua ⟨0, hN1⟩) ^ 2 +
            (airyMesh N)⁻¹ ^ 2 * ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
              (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
                ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 = ‖airyDeriv φ‖ ^ 2 := by
        rw [norm_airyDeriv_airyDiscreteEmbed_sq hN1 hM_pred hua_zero, mul_add]
        congr 1; congr 1
        symm
        refine Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hM_cut⟩) fun i hi hnot ↦ ?_
        have hge : M ≤ i.val := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        rw [hua_zero ⟨i.val + 1, _⟩ (by dsimp only; omega), hua_zero ⟨i.val, _⟩ hge,
          sub_self, zero_pow two_ne_zero]
      have hpot_le : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
            (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
              ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
          2 * R * (∑ j : Fin N, (ua j) ^ 2) := by
        have hcut_eq : ∑ i : Fin (N - 1) with i.val < coupledCutoffIdx N,
              (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
                ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                  (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) =
            ∑ i : Fin (N - 1) with i.val < M,
              (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
                ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                  (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
          symm
          refine Finset.sum_subset (fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans_le hM_cut⟩) fun i hi hnot ↦ ?_
          have hge : M ≤ i.val := by
            by_contra hlt; push Not at hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          rw [hua_zero ⟨i.val, _⟩ hge, hua_zero ⟨i.val + 1, _⟩ (by dsimp only; omega),
            zero_pow two_ne_zero, add_zero, mul_zero]
        rw [hcut_eq]
        have h1 : ∑ i : Fin (N - 1) with i.val < M,
              (((i.val + 1 : ℕ) : ℝ) * airyMesh N) *
                ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                  (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
            R * ∑ i : Fin (N - 1) with i.val < M,
              ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hiM : i.val + 1 ≤ M + 1 := Nat.succ_le_succ (Finset.mem_filter.mp hi).2.le
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hiM) hh.le).trans hR_ge
        have h2 : ∑ i : Fin (N - 1) with i.val < M,
              ((ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 +
                (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2) ≤
            2 * ∑ j : Fin N, (ua j) ^ 2 := by
          rw [Finset.sum_add_distrib]
          have hs0 : ∑ i : Fin (N - 1) with i.val < M, (ua ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) ^ 2 ≤
              ∑ j : Fin N, (ua j) ^ 2 := by
            have hinj : Function.Injective (fun i : Fin (N - 1) ↦
                (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin N)) :=
              fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
            rw [← Finset.sum_image (f := fun j : Fin N ↦ (ua j) ^ 2) (fun a _ b _ h ↦ hinj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ sq_nonneg _)
          have hs1 : ∑ i : Fin (N - 1) with i.val < M,
                (ua ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ 2 ≤
              ∑ j : Fin N, (ua j) ^ 2 := by
            have hinj : Function.Injective (fun i : Fin (N - 1) ↦
                (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin N)) :=
              fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
            rw [← Finset.sum_image (f := fun j : Fin N ↦ (ua j) ^ 2) (fun a _ b _ h ↦ hinj h)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ sq_nonneg _)
          linarith only [hs0, hs1]
        nlinarith only [h1, h2, hR_pos]
      have hd_sq : ‖airyDeriv φ‖ ^ 2 ≤ (U_idx + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_airyDeriv_le φ).trans hφ_norm) 2
      dsimp only [E_idx, M_tot] at hua_sq_le ⊢
      nlinarith only [hgrad_eq, hpot_le, hd_sq, hua_sq_le, hR_pos]
    -- Chain: `Q_N(ua) ≤ Q_det(ua) + W(ua) + ... ≤ Q_B(φ, φ) + ... ≤ Q_B(ψ, ψ) + ...`.
    have hcoup := (abs_le.mp (abs_airyTridiagForm_sub_det_wiener_le hN64 hc_pos.le hgood ua)).2
    rw [hua_tail, mul_zero, add_zero] at hcoup
    have hemb := (abs_le.mp (abs_airyForm_discreteEmbed_sub_det_wiener_le
      hN64 hM_cut hw.1 hR_ge hω_pos.le hosc hua_zero)).1
    have hQdiff := (abs_le.mp (abs_airyForm_quad_sub_le hw.1 φ ψ)).2
    have hB_le : (2 + 6 * (m : ℝ)) * ‖φ - ψ‖ * (‖φ‖ + ‖ψ‖) +
        ((m : ℝ) + ε / 2) * |‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2| ≤
        B_err * ‖φ - ψ‖ := by
      have h1 : ‖φ‖ + ‖ψ‖ ≤ 2 * U_idx + 1 := by linarith only [hφ_norm, hψ_norm]
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 + 6 * (m : ℝ)) * ‖φ - ψ‖)
      have hm2 := mul_le_mul_of_nonneg_left hJ_diff (by positivity : 0 ≤ (m : ℝ) + ε / 2)
      dsimp only [B_err]; linarith only [hm1, hm2]
    set Λ := airyPathEigenvalue (airyWienerPath p.1) r
    have hlam_diff : (Λ + ε / 2) * (‖airyFormInclusion ψ‖ ^ 2 - ∑ j : Fin N, (ua j) ^ 2) ≤
        ((m : ℝ) + ε / 2) * (|‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2| +
          (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2) := by
      have habs : |Λ + ε / 2| ≤ (m : ℝ) + ε / 2 :=
        (abs_add_le _ _).trans (by rw [abs_of_pos (half_pos hε)]; linarith only [hw.2.1])
      have hsub_abs : |‖airyFormInclusion ψ‖ ^ 2 - ∑ j : Fin N, (ua j) ^ 2| ≤
          |‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2| +
            (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2 := by
        rw [show ‖airyFormInclusion ψ‖ ^ 2 - ∑ j : Fin N, (ua j) ^ 2 =
          -(‖airyFormInclusion φ‖ ^ 2 - ‖airyFormInclusion ψ‖ ^ 2) -
            (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2 by linarith only [hJ_sq]]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (show 0 ≤ (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2 by
          positivity)]
      exact (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul habs hsub_abs (abs_nonneg _) (by positivity))
    have hB_err_bd : B_err * ‖φ - ψ‖ ≤ ε / 32 := by
      have hle := hdiff_le.trans ((hhs.trans (min_le_right _ _)).trans (min_le_right _ _))
      have hm := mul_le_mul_of_nonneg_left hle hBerr_pos.le
      have hcancel : B_err * (ε / (32 * B_err)) = ε / 32 := by field_simp [hBerr_pos.ne']
      linarith only [hm, hcancel]
    have hc_bd : c * (5 * E_idx + 8 * M_tot) ≤ ε / 32 := by
      have hpos : 0 < 5 * E_idx + 8 * M_tot + 1 := by positivity
      dsimp only [c]
      have h1 : ε / (32 * (5 * E_idx + 8 * M_tot + 1)) * (5 * E_idx + 8 * M_tot) ≤
          ε / (32 * (5 * E_idx + 8 * M_tot + 1)) * (5 * E_idx + 8 * M_tot + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcancel : ε / (32 * (5 * E_idx + 8 * M_tot + 1)) * (5 * E_idx + 8 * M_tot + 1) =
          ε / 32 := by field_simp [hpos.ne']
      linarith only [h1, hcancel]
    have hω_bd : ω * (2 * E_idx + 2 * M_tot) ≤ ε / 32 := by
      have hpos : 0 < 2 * E_idx + 2 * M_tot + 1 := by positivity
      dsimp only [ω]
      have h1 : ε / (32 * (2 * E_idx + 2 * M_tot + 1)) * (2 * E_idx + 2 * M_tot) ≤
          ε / (32 * (2 * E_idx + 2 * M_tot + 1)) * (2 * E_idx + 2 * M_tot + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcancel : ε / (32 * (2 * E_idx + 2 * M_tot + 1)) * (2 * E_idx + 2 * M_tot + 1) =
          ε / 32 := by field_simp [hpos.ne']
      linarith only [h1, hcancel]
    have hsq_le : (airyMesh N) ^ 2 ≤ airyMesh N := by nlinarith only [hh.le, hh1]
    have hd_sq : ‖airyDeriv φ‖ ^ 2 ≤ (U_idx + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_airyDeriv_le φ).trans hφ_norm) 2
    have hEua_nn : 0 ≤ airyDiscreteEnergy N hN1 (coupledCutoffIdx N) ua :=
      airyDiscreteEnergy_nonneg _ _ _ _
    have hua_nn : 0 ≤ ∑ j : Fin N, (ua j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQN_le : airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) ua ≤
        (Λ + ε / 2) * (∑ j : Fin N, (ua j) ^ 2) + ε / 8 := by
      have hm_c1 : (5 * c) * airyDiscreteEnergy N hN1 (coupledCutoffIdx N) ua ≤ 5 * c * E_idx :=
        mul_le_mul_of_nonneg_left hEua_le (by positivity)
      have hm_c2 : (8 * c + 4 * airyMesh N) * (∑ j : Fin N, (ua j) ^ 2) ≤
          (8 * c + 4 * airyMesh N) * M_tot :=
        mul_le_mul_of_nonneg_left hua_sq_le (by positivity)
      have hm_e1 : (2 * ω + 2 * R * (airyMesh N) ^ 2) *
            airyDiscreteEnergy N hN1 (coupledCutoffIdx N) ua ≤
          (2 * ω + 2 * R * airyMesh N) * E_idx :=
        mul_le_mul (by nlinarith only [hsq_le, hR_pos]) hEua_le hEua_nn (by positivity)
      have hm_e2 : (2 * ω + airyMesh N + R ^ 2 * (airyMesh N) ^ 2) * (∑ j : Fin N, (ua j) ^ 2) ≤
          (2 * ω + airyMesh N + R ^ 2 * airyMesh N) * M_tot :=
        mul_le_mul (by nlinarith only [hsq_le, sq_nonneg R]) hua_sq_le hua_nn (by positivity)
      have hm_d : ((m : ℝ) + ε / 2) * ((airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2) ≤
          ((m : ℝ) + ε / 2) * (U_idx + 1) ^ 2 / 6 * airyMesh N := by
        have h1 : (airyMesh N) ^ 2 / 6 * ‖airyDeriv φ‖ ^ 2 ≤ (U_idx + 1) ^ 2 / 6 * airyMesh N := by
          nlinarith only [hsq_le, hd_sq, hh.le]
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m : ℝ) + ε / 2)
        linarith only [hm]
      dsimp only [H_err] at hhm_err
      linarith only [hcoup, hemb, hQdiff, hw_real.2, hlam_diff, hB_le, hB_err_bd,
        hc_bd, hω_bd, hhm_err, hm_c1, hm_c2, hm_e1, hm_e2, hm_d]
    refine ⟨hua_sq_lo, ?_⟩
    nlinarith only [hQN_le, hua_sq_lo, hε]
  -- Deduce linear independence of `u` and apply discrete Courant--Fischer!
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    obtain ⟨s, _, ha'⟩ := exists_unit_norm_scale (fun h ↦ hne (fun i ↦ congrFun h i))
    have h0 : ∑ i, (s⁻¹ * a i) • u i = 0 := by
      have : ∑ i, (s⁻¹ * a i) • u i = s⁻¹ • (∑ i, a i • u i) := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
      rw [this, ha, smul_zero]
    have hq := (hunit (fun i ↦ s⁻¹ * a i) ha').1
    have hq0 : ∀ j : Fin N, (∑ i, (s⁻¹ * a i) • u i) j = 0 := fun j ↦ congrFun h0 j
    simp only [hq0, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at hq
    linarith only [hq]
  rw [coupledAiryEigenvalue_def]
  refine airyTridiagEigenvalue_le_of_span hrN (coupledDiag N p) (coupledSubdiag N p) u hli
    fun a ↦ ?_
  by_cases ha0 : a = 0
  · subst ha0; simp [airyTridiagForm_def]
  · obtain ⟨s, hs_pos, ha'⟩ := exists_unit_norm_scale ha0
    have hscale : ∑ i, a i • u i = s • ∑ i, (s⁻¹ * a i) • u i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    have hQ_scale : airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p) (∑ i, a i • u i) =
        s ^ 2 * airyTridiagForm N (coupledDiag N p) (coupledSubdiag N p)
          (∑ i, (s⁻¹ * a i) • u i) := by
      rw [hscale, airyTridiagForm_def, airyTridiagForm_def]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, Matrix.mulVec_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hN_scale : ∑ k : Fin N, (∑ i, a i • u i) k ^ 2 =
        s ^ 2 * ∑ k : Fin N, (∑ i, (s⁻¹ * a i) • u i) k ^ 2 := by
      rw [hscale]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hQ_scale, hN_scale]
    nlinarith only [(hunit (fun i ↦ s⁻¹ * a i) ha').2, sq_nonneg s]

/-- **Upper bound in probability**: for every `r : ℕ` and `ε > 0`,
`P(airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r) → 0`. -/
theorem tendsto_prob_coupledAiryEigenvalue_gt_add (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real
      {p | airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Enumerate the countable witness index `ℕ × (Fin (r + 1) → RatAiryIdx)`.
  let W : ℕ × (Fin (r + 1) → RatAiryIdx) → Set AiryCouplingSpace :=
    fun t ↦ {p | IsAiryUpperWitness r ε t.1 t.2 p}
  have hW_meas : ∀ t, MeasurableSet (W t) := fun t ↦ measurableSet_isAiryUpperWitness r ε t.1 t.2
  have hnonempty : Nonempty (ℕ × (Fin (r + 1) → RatAiryIdx)) :=
    ⟨(0, fun _ ↦ ⟨0, 0, fun _ ↦ 0⟩)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ × (Fin (r + 1) → RatAiryIdx))
  let U : ℕ → Set AiryCouplingSpace := fun K ↦ ⋃ k ∈ Finset.range K, W (enum k)
  have hU_meas : ∀ K, MeasurableSet (U K) := fun K ↦
    Finset.measurableSet_biUnion _ fun k _ ↦ hW_meas (enum k)
  have hU_mono : Monotone U := fun K₁ K₂ hK p hp ↦ by
    simp only [U, mem_iUnion] at hp ⊢
    obtain ⟨k, hk, hpk⟩ := hp
    exact ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hK), hpk⟩
  have hU_full : airyCouplingMeasure (⋃ K, U K) = 1 := by
    have hsup : {p : AiryCouplingSpace | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath p.1) C} ⊆
        ⋃ K, U K := by
      intro p ⟨C, hC⟩
      obtain ⟨m, idx, hw⟩ := exists_upperWitness_of_admissible (r := r) hε hC
      obtain ⟨k, hk⟩ := henum (m, idx)
      refine mem_iUnion.mpr ⟨k + 1, mem_iUnion.mpr ⟨k, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩⟩⟩
      simpa [W, hk] using hw
    have hadm1 : airyCouplingMeasure
        {p : AiryCouplingSpace | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath p.1) C} = 1 := by
      have hprod : {p : AiryCouplingSpace | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath p.1) C} =
          {w | ∃ C : ℝ, IsAdmissibleNoise (airyWienerPath w) C} ×ˢ Set.univ := by
        ext ⟨w, x⟩; simp
      rw [hprod, airyCouplingMeasure_def, Measure.prod_prod, measure_univ, mul_one]
      exact stdWienerInfinitePi_admissible_eq_one
    exact le_antisymm (prob_le_one) (hadm1 ▸ measure_mono hsup)
  have hU_lim : Tendsto (fun K ↦ airyCouplingMeasure.real (U K)) atTop (𝓝 1) := by
    have ht := tendsto_measure_iUnion_atTop (μ := airyCouplingMeasure) hU_mono
    rw [hU_full] at ht
    have hcomp := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp ht
    simpa only [Measure.real_def, Function.comp_def, ENNReal.toReal_one] using hcomp
  obtain ⟨K, hK_prob⟩ : ∃ K : ℕ, 1 - min (δ / 3) (1 / 2) < airyCouplingMeasure.real (U K) := by
    have hpos_m : 0 < min (δ / 3) (1 / 2) := lt_min (by positivity) (by norm_num)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hU_lim.eventually (Ioi_mem_nhds (by linarith : 1 - min (δ / 3) (1 / 2) < 1)))
    exact ⟨K, hK K le_rfl⟩
  -- Pick uniform `(c, ω, R_max, N₀)` across all `k ∈ Finset.range K`.
  have hparam : ∀ k : ℕ, ∃ (c ω : ℝ) (N₀ : ℕ), 0 < c ∧ 0 < ω ∧ 64 ≤ N₀ ∧
      ∀ N ≥ N₀, ∀ p : AiryCouplingSpace,
        IsAiryUpperWitness r ε (enum k).1 (enum k).2 p →
        IsAiryGoodEvent N c p →
        IsAiryGoodMod (ratTupleSupp (enum k).2 + 2) (airyMesh N) ω p →
        coupledAiryEigenvalue N p r ≤ airyPathEigenvalue (airyWienerPath p.1) r + ε :=
    fun k ↦ exists_params_upperWitness hε (enum k).1 (enum k).2
  let c_k : ℕ → ℝ := fun k ↦ (hparam k).choose
  let ω_k : ℕ → ℝ := fun k ↦ (hparam k).choose_spec.choose
  let N_k : ℕ → ℕ := fun k ↦ (hparam k).choose_spec.choose_spec.choose
  have hc_pos_k : ∀ k, 0 < c_k k := fun k ↦ (hparam k).choose_spec.choose_spec.choose_spec.1
  have hω_pos_k : ∀ k, 0 < ω_k k := fun k ↦ (hparam k).choose_spec.choose_spec.choose_spec.2.1
  have hspec_k : ∀ k N, N_k k ≤ N → ∀ p, IsAiryUpperWitness r ε (enum k).1 (enum k).2 p →
      IsAiryGoodEvent N (c_k k) p →
      IsAiryGoodMod (ratTupleSupp (enum k).2 + 2) (airyMesh N) (ω_k k) p →
      coupledAiryEigenvalue N p r ≤ airyPathEigenvalue (airyWienerPath p.1) r + ε :=
    fun k ↦ (hparam k).choose_spec.choose_spec.choose_spec.2.2.2
  have hK_ne : (Finset.range K).Nonempty := by
    rcases Nat.eq_zero_or_pos K with rfl | hKp
    · exfalso
      have hU0 : U 0 = ∅ := by simp [U]
      rw [hU0, measureReal_empty] at hK_prob
      have hm : min (δ / 3) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith only [hK_prob, hm]
    · exact Finset.nonempty_range_iff.mpr hKp.ne'
  let c : ℝ := (Finset.range K).inf' hK_ne c_k
  let ω : ℝ := (Finset.range K).inf' hK_ne ω_k
  let Rmax : ℕ := (Finset.range K).sup (fun k ↦ ratTupleSupp (enum k).2 + 2)
  let Nmax : ℕ := (Finset.range K).sup N_k
  have hc_pos : 0 < c := (Finset.lt_inf'_iff hK_ne).mpr fun k _ ↦ hc_pos_k k
  have hω_pos : 0 < ω := (Finset.lt_inf'_iff hK_ne).mpr fun k _ ↦ hω_pos_k k
  have hev_good := (tendsto_prob_not_isAiryGoodEvent hc_pos).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
  have hev_mod := (tendsto_prob_not_isAiryGoodMod Rmax hω_pos).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 3))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_good.and (hev_mod.and (eventually_ge_atTop Nmax)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hpg, hpm, hNmax⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {p | airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r} ⊆
      (U K)ᶜ ∪ ({p | ¬ IsAiryGoodEvent N c p} ∪ {p | ¬ IsAiryGoodMod Rmax (airyMesh N) ω p}) := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hnot
    obtain ⟨hpU, hgood, hmod⟩ := hnot
    simp only [U, mem_iUnion] at hpU
    obtain ⟨k, hk, hpk⟩ := hpU
    have hc_le : c ≤ c_k k := Finset.inf'_le c_k hk
    have hω_le : ω ≤ ω_k k := Finset.inf'_le ω_k hk
    have hR_le : ratTupleSupp (enum k).2 + 2 ≤ Rmax :=
      Finset.le_sup (f := fun j ↦ ratTupleSupp (enum j).2 + 2) hk
    have hNk_le : N_k k ≤ N := (Finset.le_sup (f := N_k) hk).trans hNmax
    have hmod_k : IsAiryGoodMod (ratTupleSupp (enum k).2 + 2) (airyMesh N) (ω_k k) p := by
      rw [isAiryGoodMod_def] at hmod ⊢
      exact fun q₁ q₂ h1 h2 h12 ↦ (hmod q₁ q₂ ⟨h1.1, h1.2.trans (by exact_mod_cast hR_le)⟩
        ⟨h2.1, h2.2.trans (by exact_mod_cast hR_le)⟩ h12).trans hω_le
    have hup := hspec_k k N hNk_le p hpk (hgood.mono hc_le) hmod_k
    have hlt : airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r := hp
    linarith only [hup, hlt]
  have hUc : airyCouplingMeasure.real (U K)ᶜ < δ / 3 := by
    rw [measureReal_compl (hU_meas K), Measure.real_def, measure_univ, ENNReal.toReal_one]
    have hm : min (δ / 3) (1 / 2) ≤ δ / 3 := min_le_left _ _
    linarith only [hK_prob, hm]
  calc airyCouplingMeasure.real
        {p | airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r}
      ≤ airyCouplingMeasure.real
          ((U K)ᶜ ∪ ({p | ¬ IsAiryGoodEvent N c p} ∪
            {p | ¬ IsAiryGoodMod Rmax (airyMesh N) ω p})) := measureReal_mono hsub
    _ ≤ airyCouplingMeasure.real (U K)ᶜ +
          airyCouplingMeasure.real ({p | ¬ IsAiryGoodEvent N c p} ∪
            {p | ¬ IsAiryGoodMod Rmax (airyMesh N) ω p}) := measureReal_union_le _ _
    _ ≤ airyCouplingMeasure.real (U K)ᶜ +
          (airyCouplingMeasure.real {p | ¬ IsAiryGoodEvent N c p} +
            airyCouplingMeasure.real {p | ¬ IsAiryGoodMod Rmax (airyMesh N) ω p}) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ < δ / 3 + (δ / 3 + δ / 3) := add_lt_add hUc (add_lt_add hpg hpm)
    _ = δ := by ring

/-! ### Section 5: Joint Convergence in Probability and GOE Edge CDF Limit -/

/-- **Stochastic Airy eigenvalue convergence in probability**: for every `r : ℕ` and `ε > 0`,
`P(|coupledAiryEigenvalue N p r - airyPathEigenvalue (airyWienerPath p.1) r| > ε) → 0`. -/
theorem tendsto_prob_abs_coupledAiryEigenvalue_sub_gt (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real
      {p | ε < |coupledAiryEigenvalue N p r - airyPathEigenvalue (airyWienerPath p.1) r|})
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun N : ℕ ↦
      airyCouplingMeasure.real
        {p | coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε} +
      airyCouplingMeasure.real
        {p | airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r})
      atTop (𝓝 0) := by
    simpa using (tendsto_prob_coupledAiryEigenvalue_lt_sub r hε).add
      (tendsto_prob_coupledAiryEigenvalue_gt_add r hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum
  have hsub : {p | ε < |coupledAiryEigenvalue N p r - airyPathEigenvalue (airyWienerPath p.1) r|} ⊆
      {p | coupledAiryEigenvalue N p r < airyPathEigenvalue (airyWienerPath p.1) r - ε} ∪
      {p | airyPathEigenvalue (airyWienerPath p.1) r + ε < coupledAiryEigenvalue N p r} := by
    intro p hp
    have hp' : ε < |coupledAiryEigenvalue N p r - airyPathEigenvalue (airyWienerPath p.1) r| := hp
    simp only [mem_union, mem_ofPred_eq]
    rcases lt_abs.mp hp' with h1 | h2
    · exact Or.inr (by linarith only [h1])
    · exact Or.inl (by linarith only [h2])
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Coupled joint edge probability convergence**: for every `k : ℕ` and `s : Fin k → ℝ`, the
joint event `{∀ r, -s r ≤ coupledAiryEigenvalue N p r}` converges in probability to
`goeEdgeLimitCdf k s`. -/
theorem tendsto_coupledAiryEigenvalue_joint_prob {k : ℕ} (s : Fin k → ℝ) :
    Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real
      {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val})
      atTop (𝓝 (goeEdgeLimitCdf k s)) := by
  have hlim_eq (t : Fin k → ℝ) :
      airyCouplingMeasure.real
        {p : AiryCouplingSpace |
          ∀ r : Fin k, -t r ≤ airyPathEigenvalue (airyWienerPath p.1) r.val} =
      goeEdgeLimitCdf k t := by
    have hprod : {p : AiryCouplingSpace |
          ∀ r : Fin k, -t r ≤ airyPathEigenvalue (airyWienerPath p.1) r.val} =
        {w | ∀ r : Fin k, -t r ≤ airyPathEigenvalue (airyWienerPath w) r.val} ×ˢ Set.univ := by
      ext ⟨w, x⟩; simp
    rw [hprod, goeEdgeLimitCdf_def, Measure.real_def, Measure.real_def, airyCouplingMeasure_def,
      Measure.prod_prod, measure_univ, mul_one]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hcont := continuous_goeEdgeLimitCdf k
  obtain ⟨η, hη_pos, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := s))
    (δ / 2) (half_pos hδ)
  set ε : ℝ := η / 2
  have hε_pos : 0 < ε := half_pos hη_pos
  have hdist_sub : dist (fun r : Fin k ↦ s r - ε) s < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro r
    rw [Real.dist_eq, show s r - ε - s r = -ε by ring, abs_neg, abs_of_pos hε_pos]
    dsimp only [ε]; linarith only [hη_pos]
  have hdist_add : dist (fun r : Fin k ↦ s r + ε) s < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro r
    rw [Real.dist_eq, show s r + ε - s r = ε by ring, abs_of_pos hε_pos]
    dsimp only [ε]; linarith only [hη_pos]
  have hcdf_sub := hball hdist_sub
  have hcdf_add := hball hdist_add
  rw [Real.dist_eq] at hcdf_sub hcdf_add
  -- Union bound over `r : Fin k` for the joint deviation event `E_N`.
  let E : ℕ → Set AiryCouplingSpace := fun N ↦
    ⋃ r : Fin k, {p | ε < |coupledAiryEigenvalue N p r.val -
      airyPathEigenvalue (airyWienerPath p.1) r.val|}
  have hE_lim : Tendsto (fun N : ℕ ↦ airyCouplingMeasure.real (E N)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ ↦ ∑ r : Fin k, airyCouplingMeasure.real
        {p | ε < |coupledAiryEigenvalue N p r.val -
          airyPathEigenvalue (airyWienerPath p.1) r.val|}) atTop (𝓝 0) := by
      have hind : ∀ (t : Finset (Fin k)), Tendsto (fun N : ℕ ↦ ∑ r ∈ t, airyCouplingMeasure.real
          {p | ε < |coupledAiryEigenvalue N p r.val -
            airyPathEigenvalue (airyWienerPath p.1) r.val|}) atTop (𝓝 0) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa only [add_zero] using
            (tendsto_prob_abs_coupledAiryEigenvalue_sub_gt a.val hε_pos).add ih
      exact hind Finset.univ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum
    have hEq : E N = ⋃ r ∈ (Finset.univ : Finset (Fin k)),
        {p | ε < |coupledAiryEigenvalue N p r.val -
          airyPathEigenvalue (airyWienerPath p.1) r.val|} := by simp [E]
    rw [hEq]
    exact measureReal_biUnion_finset_le _ _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hE_lim.eventually (Iio_mem_nhds (half_pos hδ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hEN : airyCouplingMeasure.real (E N) < δ / 2 := hN₀ N hN
  have hlo_sub : {p | ∀ r : Fin k, -(s r - ε) ≤ airyPathEigenvalue (airyWienerPath p.1) r.val} ⊆
      {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val} ∪ E N := by
    intro p hp
    by_cases hE : p ∈ E N
    · exact Or.inr hE
    · refine Or.inl fun r ↦ ?_
      have hnot : ¬ (ε < |coupledAiryEigenvalue N p r.val -
          airyPathEigenvalue (airyWienerPath p.1) r.val|) := fun h ↦
        hE (mem_iUnion.mpr ⟨r, h⟩)
      push Not at hnot
      linarith only [hp r, (abs_le.mp hnot).1]
  have hhi_sub : {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val} ⊆
      {p | ∀ r : Fin k, -(s r + ε) ≤ airyPathEigenvalue (airyWienerPath p.1) r.val} ∪ E N := by
    intro p hp
    by_cases hE : p ∈ E N
    · exact Or.inr hE
    · refine Or.inl fun r ↦ ?_
      have hnot : ¬ (ε < |coupledAiryEigenvalue N p r.val -
          airyPathEigenvalue (airyWienerPath p.1) r.val|) := fun h ↦
        hE (mem_iUnion.mpr ⟨r, h⟩)
      push Not at hnot
      linarith only [hp r, (abs_le.mp hnot).2]
  have hlo_ineq : goeEdgeLimitCdf k (fun r ↦ s r - ε) ≤
      airyCouplingMeasure.real {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val} +
        airyCouplingMeasure.real (E N) := by
    rw [← hlim_eq (fun r ↦ s r - ε)]
    exact (measureReal_mono hlo_sub).trans (measureReal_union_le _ _)
  have hhi_ineq :
      airyCouplingMeasure.real {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val} ≤
      goeEdgeLimitCdf k (fun r ↦ s r + ε) + airyCouplingMeasure.real (E N) := by
    rw [← hlim_eq (fun r ↦ s r + ε)]
    exact (measureReal_mono hhi_sub).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlo_ineq, (abs_lt.mp hcdf_sub).1, hEN],
    by linarith only [hhi_ineq, (abs_lt.mp hcdf_add).2, hEN]⟩

private lemma measurable_goe_eigenvalues₀ (N : ℕ) (hN : 0 < N) :
    Measurable (fun g : Fin N × Fin N → ℝ ↦
      (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) := by
  have hmat : Measurable (fun g : Fin N × Fin N → ℝ ↦
      (⟨gaussianEnsemble 1 N g, isHermitian_gaussianEnsemble 1 N g⟩ :
        {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    Measurable.subtype_mk (Matrix.measurable_iff.mpr fun i j ↦
      ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
        (isAsymptoticWignerMatrix_gaussianEnsemble_one N hN)).2.2.2.2.1 i j)
  exact (Matrix.measurable_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp hmat

private lemma measurable_tridiag_eigenvalues₀ (N : ℕ) :
    Measurable (fun q : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
      (isHermitian_tridiagMatrixScaled N q.1 q.2).eigenvalues₀) := by
  have hmat : Measurable (fun q : (Fin N → ℝ) × (Fin (N - 1) → ℝ) ↦
      (⟨tridiagMatrixScaled N q.1 q.2, isHermitian_tridiagMatrixScaled N q.1 q.2⟩ :
        {A : Matrix (Fin N) (Fin N) ℝ // A.IsHermitian})) :=
    Measurable.subtype_mk (measurable_tridiagMatrixScaled_pair N)
  exact (Matrix.measurable_eigenvalues₀ (n := Fin N) (𝕜 := ℝ)).comp hmat

/-- **GOE joint `k`-point Airy edge convergence (Ramirez--Rider--Virág)**: for every `k : ℕ` and
`s : Fin k → ℝ`, the joint `k`-point Airy-rescaled upper-edge probability of `GOE(n + 1)` converges
to `goeEdgeLimitCdf k s`. -/
theorem tendsto_goe_joint_edge_prob {k : ℕ} (s : Fin k → ℝ) :
    Tendsto (fun n : ℕ ↦
      (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
            (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨r.val, by simpa using hr⟩
          else 0) - 2) ≤ s r})
      atTop (𝓝 (goeEdgeLimitCdf k s)) := by
  have heq : ∀ n : ℕ,
      (gaussianMatrixMeasure (n + 1)).real {g | ∀ r : Fin k,
        ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
          ((if hr : r.val < n + 1 then
            (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨r.val, by simpa using hr⟩
          else 0) - 2) ≤ s r} =
      airyCouplingMeasure.real {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue (n + 1) p r.val} := by
    intro n
    set N : ℕ := n + 1
    have hN : 0 < N := Nat.succ_pos n
    let S_set : Set (Fin (Fintype.card (Fin N)) → ℝ) :=
      {v | ∀ r : Fin k, (N : ℝ) ^ ((2 : ℝ) / 3) *
        ((if hr : r.val < N then v ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤ s r}
    have hS_meas : MeasurableSet S_set := by
      have heqS : S_set = ⋂ r : Fin k,
          {v : Fin (Fintype.card (Fin N)) → ℝ | (N : ℝ) ^ ((2 : ℝ) / 3) *
            ((if hr : r.val < N then v ⟨r.val, by simpa using hr⟩ else 0) - 2) ≤ s r} := by
        ext v; simp [S_set]
      rw [heqS]
      refine MeasurableSet.iInter fun r ↦ ?_
      by_cases hr : r.val < N
      · simp only [hr, ↓reduceDIte]
        exact measurableSet_le
          (measurable_const.mul
            ((measurable_pi_apply (⟨r.val, by simpa using hr⟩ : Fin (Fintype.card (Fin N)))).sub
              measurable_const)) measurable_const
      · simp only [hr, ↓reduceDIte]
        exact MeasurableSet.const _
    have hmeas_goe := measurable_goe_eigenvalues₀ N hN
    have hmeas_tri := measurable_tridiag_eigenvalues₀ N
    have hmap1 := goe_eigenvalues₀_map_eq_dumitriuEdelman N
    have hlaw := hasLaw_coupledTridiag (N := N) hN
    have hmap2 : (dumitriuEdelmanMeasure N).map
          (fun q ↦ (isHermitian_tridiagMatrixScaled N q.1 q.2).eigenvalues₀) =
        airyCouplingMeasure.map
          (fun p ↦ (isHermitian_tridiagMatrixScaled N (coupledDiag N p)
            (coupledSubdiag N p)).eigenvalues₀) := by
      rw [← hlaw.map_eq, Measure.map_map hmeas_tri
        ((measurable_coupledDiag N).prodMk (measurable_coupledSubdiag N))]
      rfl
    have hmeas_coup : Measurable (fun p : AiryCouplingSpace ↦
        (isHermitian_tridiagMatrixScaled N (coupledDiag N p) (coupledSubdiag N p)).eigenvalues₀) :=
      hmeas_tri.comp ((measurable_coupledDiag N).prodMk (measurable_coupledSubdiag N))
    have hmeas_eq : (gaussianMatrixMeasure N)
          ((fun g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) ⁻¹' S_set) =
        airyCouplingMeasure
          ((fun p ↦ (isHermitian_tridiagMatrixScaled N (coupledDiag N p)
            (coupledSubdiag N p)).eigenvalues₀) ⁻¹' S_set) := by
      rw [← Measure.map_apply hmeas_goe hS_meas, hmap1, hmap2,
        Measure.map_apply hmeas_coup hS_meas]
    have hpre_eq : (fun p : AiryCouplingSpace ↦
          (isHermitian_tridiagMatrixScaled N (coupledDiag N p)
            (coupledSubdiag N p)).eigenvalues₀) ⁻¹' S_set =
        {p | ∀ r : Fin k, -s r ≤ coupledAiryEigenvalue N p r.val} := by
      ext p
      simp only [mem_preimage, mem_ofPred_eq, S_set, coupledAiryEigenvalue_def,
        airyTridiagEigenvalue_def]
      refine forall_congr' fun r ↦ ?_
      constructor <;> intro h <;> linarith only [h]
    have hpre_goe : {g : Fin (n + 1) × Fin (n + 1) → ℝ | ∀ r : Fin k,
          ((n + 1 : ℝ) ^ ((2 : ℝ) / 3)) *
            ((if hr : r.val < n + 1 then
              (isHermitian_gaussianEnsemble 1 (n + 1) g).eigenvalues₀ ⟨r.val, by simpa using hr⟩
            else 0) - 2) ≤ s r} =
        (fun g ↦ (isHermitian_gaussianEnsemble 1 N g).eigenvalues₀) ⁻¹' S_set := by
      ext g
      simp [S_set, N]
    rw [hpre_goe, Measure.real_def, Measure.real_def, hmeas_eq, hpre_eq]
  simp_rw [heq]
  exact (tendsto_coupledAiryEigenvalue_joint_prob s).comp (tendsto_add_atTop_nat 1)

end ProbabilityTheory

end
end
