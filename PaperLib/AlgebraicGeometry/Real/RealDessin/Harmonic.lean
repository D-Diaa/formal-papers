module

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Topology.ConnectedComponents

/-!
# Split Real Rational Maps: Open Mapping, Complement Components, and Harmonic Polar Form

Open mapping property of $\widehat{\varphi} : \mathbb{CP}^1 \to \mathbb{CP}^1$ for regular split
real rational maps with $|\iota| \ge 2$, complement-component surjectivity onto $\mathbb{H}$ or
$\mathbb{H}_-$, the frontier cycle rule $\widehat{\varphi}(\partial U) = \mathbb{RP}^1$ (with
zeros, poles, and $1$-points on every component frontier), the harmonic polar decomposition
$\exp(\Lambda + i \Theta) = \varphi$ with level-set dessin characterization and boundary limits
along $\mathbb{R}$ from $\mathbb{H}$, and non-vacuity / non-tautology witnesses.

## Main declarations

* `RealDessin.SplitRatMap.isOpenMap_evalProj`
* `RealDessin.SplitRatMap.image_evalProj_connectedComponentIn_eq_upper_or_lower`
* `RealDessin.SplitRatMap.image_evalProj_frontier_connectedComponentIn`
* `RealDessin.SplitRatMap.exists_zero_mem_frontier_connectedComponentIn`,
  `RealDessin.SplitRatMap.exists_pole_mem_frontier_connectedComponentIn`,
  `RealDessin.SplitRatMap.exists_one_mem_frontier_connectedComponentIn`
* `RealDessin.SplitRatMap.leadArg`, `RealDessin.SplitRatMap.harmonicArg`,
  `RealDessin.SplitRatMap.logModulus`, `RealDessin.SplitRatMap.factorBoundaryArg`,
  `RealDessin.SplitRatMap.boundaryArg`
* `RealDessin.SplitRatMap.exp_logModulus_add_I_mul_harmonicArg`
* `RealDessin.SplitRatMap.mem_dessinSet_coe_iff_exists_harmonicArg_eq_int_mul_pi`
* `RealDessin.SplitRatMap.evalComplex_eq_of_harmonicArg_eq_int_mul_pi`
* `RealDessin.SplitRatMap.tendsto_harmonicArg_nhdsWithin_upperHalfSet`
* `RealDessin.instNontrivialSplitRatMap`, `RealDessin.exists_isRegular_splitRatMap`,
  `RealDessin.exists_not_isRegular_splitRatMap`, `RealDessin.exists_isNonSpecialCritPoint`,
  `RealDessin.exists_not_isNonSpecialCritPoint`, `RealDessin.exists_isOnePoint`,
  `RealDessin.exists_not_isOnePoint`
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial

namespace RealDessin

/-! ### Open mapping, complement components, and frontier cycle rule -/

section OpenMappingAndComponents

variable {ι : Type*} [Fintype ι]

/-- Open mapping theorem for regular split real rational maps with $|\iota| \ge 2$. -/
theorem SplitRatMap.isOpenMap_evalProj {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) : IsOpenMap φ.evalProj := by
  have hnhds_fin : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ z₀ : ℂ,
      ψ.evalProj (z₀ : OnePoint ℂ) ≠ ∞ →
      𝓝 (ψ.evalProj (z₀ : OnePoint ℂ)) ≤ Filter.map ψ.evalProj (𝓝 (z₀ : OnePoint ℂ)) := by
    intro ψ hψ z₀ hne
    obtain ⟨g, hg, hev⟩ := exists_analyticAt_evalProj_of_ne_infty hψ hne
    have hnot_const : ¬ ∀ᶠ z in 𝓝 z₀, g z = g z₀ := fun hconst ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hev.and hconst)
      have hfin_spec : ({z : ℂ | ∃ k : ι, ψ.factorEval k z = 0}).Finite := by
        rw [show {z : ℂ | ∃ k : ι, ψ.factorEval k z = 0} =
          ⋃ k : ι, {z : ℂ | ψ.factorEval k z = 0} by ext; simp]
        refine Set.finite_iUnion fun k ↦ ?_
        by_cases hb : ψ.linCoeff k = 0
        · exact Set.finite_empty.subset fun z hz ↦
            (hψ.factor_nontrivial k).resolve_right (not_not.mpr hb)
              (by simpa [factorEval_def, hb] using hz)
        · exact (Set.finite_singleton ((-ψ.constCoeff k / ψ.linCoeff k : ℝ) : ℂ)).subset
            fun z hz ↦ by
              have h1 := (factorEval_eq_zero_iff (hψ.factor_nontrivial k) z).mp hz
              rwa [projRoot_of_linCoeff_ne_zero hb, embedRealProj_coe, OnePoint.coe_eq_coe] at h1
      have hball_inf : (Metric.ball z₀ ε).Infinite :=
        ((Set.Ioo_infinite hε).image (f := fun t : ℝ ↦ z₀ + (t : ℂ)) fun a _ b _ h ↦
          Complex.ofReal_injective (add_left_cancel h)).mono (by
            rintro _ ⟨t, ⟨ht0, htε⟩, rfl⟩
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
              Real.norm_of_nonneg ht0.le]; exact htε)
      have hsub : Metric.ball z₀ ε \ {z : ℂ | ∃ k : ι, ψ.factorEval k z = 0} ⊆
          {z : ℂ | ψ.IsNonSpecialCritPoint z} := fun z ⟨hzb, hzns⟩ ↦ by
        simp only [Set.mem_ofPred_eq, not_exists] at hzns
        rw [Set.mem_ofPred_eq, SplitRatMap.isNonSpecialCritPoint_iff]
        refine ⟨hzns, ?_⟩
        have heq_const : ψ.evalComplex =ᶠ[𝓝 z] fun _ ↦ g z₀ := by
          filter_upwards [((Metric.isOpen_ball (x := z₀) (ε := ε)).sdiff
            hfin_spec.isClosed).mem_nhds ⟨hzb, by simpa using hzns⟩] with w ⟨hwb, hwns⟩
          simp only [Set.mem_ofPred_eq, not_exists] at hwns
          have h1 := (hball hwb).1
          rwa [evalProj_coe_of_forall_ne_zero ψ hwns, (hball hwb).2, OnePoint.coe_eq_coe] at h1
        rw [heq_const.deriv_eq, deriv_const]
      exact (hball_inf.sdiff hfin_spec) ((finite_nonSpecialCritPoint hψ hm).subset hsub)
    have hmap_g := hg.eventually_constant_or_nhds_le_map_nhds.resolve_left hnot_const
    rw [hev.self_of_nhds, OnePoint.nhds_coe_eq, OnePoint.nhds_coe_eq, Filter.map_map]
    change Filter.map OnePoint.some (𝓝 (g z₀)) ≤
      Filter.map (fun z : ℂ ↦ ψ.evalProj (z : OnePoint ℂ)) (𝓝 z₀)
    rw [Filter.map_congr hev]
    have h := Filter.map_mono (m := (OnePoint.some : ℂ → OnePoint ℂ)) hmap_g
    rwa [Filter.map_map] at h
  have hnhds_coe : ∀ (ψ : SplitRatMap ι), ψ.IsRegular → ∀ z₀ : ℂ,
      𝓝 (ψ.evalProj (z₀ : OnePoint ℂ)) ≤ Filter.map ψ.evalProj (𝓝 (z₀ : OnePoint ℂ)) :=
    fun ψ hψ z₀ ↦ by
      by_cases hinf : ψ.evalProj (z₀ : OnePoint ℂ) = ∞
      · rw [evalProj_eq_inv_comp_inv hψ, Function.comp_apply, ← Filter.map_map,
          ← invProjComplexHomeomorph.map_nhds_eq]
        exact Filter.map_mono (hnhds_fin ψ.inv hψ.inv z₀ <| by
          rw [evalProj_inv hψ, hinf, invProjComplex_infty]; exact OnePoint.coe_ne_infty 0)
      · exact hnhds_fin ψ hψ z₀ hinf
  rw [isOpenMap_iff_nhds_le]; intro p; induction p using OnePoint.rec with
  | coe z₀ => exact hnhds_coe φ hφ z₀
  | infty =>
    rw [evalProj_eq_swap_comp_inv hφ, Function.comp_apply, ← Filter.map_map,
      invProjComplexHomeomorph.map_nhds_eq, invProjComplexHomeomorph_apply, invProjComplex_infty]
    exact hnhds_coe _ (hφ.mobiusPullback (swapMatrix ℝ)) 0

/-- Every connected component $U$ of $\mathbb{CP}^1 \setminus \Gamma$ maps onto $\mathbb{H}$ or
$\mathbb{H}_-$. -/
theorem SplitRatMap.image_evalProj_connectedComponentIn_eq_upper_or_lower {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    φ.evalProj '' connectedComponentIn φ.dessinSetᶜ p₀ = upperHalfProj ∨
      φ.evalProj '' connectedComponentIn φ.dessinSetᶜ p₀ = lowerHalfProj := by
  let _ := locallyConnectedSpace_onePointComplex
  let U := connectedComponentIn φ.dessinSetᶜ p₀
  have hU_open : IsOpen U := (isOpen_compl_dessinSet hφ).connectedComponentIn
  have hImg_open : IsOpen (φ.evalProj '' U) := isOpenMap_evalProj hφ hm U hU_open
  have hImg_conn : IsConnected (φ.evalProj '' U) :=
    IsConnected.image ⟨⟨p₀, mem_connectedComponentIn hp₀⟩, isPreconnected_connectedComponentIn⟩
      φ.evalProj (continuous_evalProj hφ).continuousOn
  have hImg_sub : φ.evalProj '' U ⊆ upperHalfProj ∪ lowerHalfProj := by
    rw [← compl_realProjLine_eq]; rintro _ ⟨q, hq, rfl⟩
    exact (mem_dessinSet_iff φ q).not.mp (connectedComponentIn_subset φ.dessinSetᶜ p₀ hq)
  have hImg_eq : ∀ {H : Set (OnePoint ℂ)}, H ⊆ realProjLineᶜ → φ.evalProj '' U ⊆ H →
      IsConnected H → φ.evalProj '' U = H := fun {H} hH_compl hsub hH_conn ↦ by
    have hfr_sub : frontier U ⊆ φ.dessinSet := by
      simpa using TauCeti.frontier_connectedComponentIn_subset_compl (isOpen_compl_dessinSet hφ) p₀
    have hinter : (φ.evalProj '' closure U) ∩ H = φ.evalProj '' U :=
      subset_antisymm (fun y ⟨⟨q, hq_cl, hqy⟩, hyH⟩ ↦ by
        by_cases hqU : q ∈ U
        · exact ⟨q, hqU, hqy⟩
        · exact (hH_compl hyH (hqy ▸
            (mem_dessinSet_iff φ q).mp (hfr_sub ⟨hq_cl, by rwa [hU_open.interior_eq]⟩))).elim)
        (subset_inter (image_mono subset_closure) hsub)
    have hclopen : IsClopen ((Subtype.val : H → OnePoint ℂ) ⁻¹' (φ.evalProj '' U)) := by
      refine ⟨?_, hImg_open.preimage continuous_subtype_val⟩
      rw [show (Subtype.val : H → OnePoint ℂ) ⁻¹' (φ.evalProj '' U) =
        (Subtype.val : H → OnePoint ℂ) ⁻¹' (φ.evalProj '' closure U) by
          ext ⟨y, hy⟩; simp [← hinter]]
      exact (isClosed_closure.isCompact.image (continuous_evalProj hφ)).isClosed.preimage
        continuous_subtype_val
    have _ : ConnectedSpace H := isConnected_iff_connectedSpace.mp hH_conn
    obtain ⟨y₀, hy₀⟩ := hImg_conn.nonempty
    have huniv := (isClopen_iff.mp hclopen).resolve_left
      (Set.Nonempty.ne_empty ⟨⟨y₀, hsub hy₀⟩, hy₀⟩)
    refine subset_antisymm hsub fun y hyH ↦ ?_
    have : (⟨y, hyH⟩ : H) ∈ (Subtype.val : H → OnePoint ℂ) ⁻¹' (φ.evalProj '' U) := by
      rw [huniv]; trivial
    exact this
  by_cases hhit : (φ.evalProj '' U ∩ upperHalfProj).Nonempty
  · exact Or.inl (hImg_eq (by rw [compl_realProjLine_eq]; exact subset_union_left)
      (hImg_conn.isPreconnected.subset_left_of_subset_union isOpen_upperHalfProj
        isOpen_lowerHalfProj disjoint_upperHalfProj_lowerHalfProj hImg_sub hhit)
      isConnected_upperHalfProj)
  · refine Or.inr (hImg_eq (by rw [compl_realProjLine_eq]; exact subset_union_right)
      (hImg_conn.isPreconnected.subset_right_of_subset_union isOpen_upperHalfProj
        isOpen_lowerHalfProj disjoint_upperHalfProj_lowerHalfProj hImg_sub ?_)
      isConnected_lowerHalfProj)
    obtain ⟨y, hy⟩ := hImg_conn.nonempty
    exact (hImg_sub hy).elim (fun hyU ↦ (hhit ⟨y, hy, hyU⟩).elim) (fun hyL ↦ ⟨y, hy, hyL⟩)

/-- Cycle rule on complement components: $\widehat{\varphi}(\partial U) = \mathbb{RP}^1$. -/
theorem SplitRatMap.image_evalProj_frontier_connectedComponentIn {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    φ.evalProj '' frontier (connectedComponentIn φ.dessinSetᶜ p₀) = realProjLine := by
  let _ := locallyConnectedSpace_onePointComplex
  let U := connectedComponentIn φ.dessinSetᶜ p₀
  have hU_open : IsOpen U := (isOpen_compl_dessinSet hφ).connectedComponentIn
  have hfr_sub : frontier U ⊆ φ.dessinSet := by
    simpa using TauCeti.frontier_connectedComponentIn_subset_compl (isOpen_compl_dessinSet hφ) p₀
  refine subset_antisymm (fun _ ⟨q, hq, hEq⟩ ↦ hEq ▸ (mem_dessinSet_iff φ q).mp (hfr_sub hq))
    fun y hy ↦ ?_
  have hfr_eq : frontier (φ.evalProj '' U) = realProjLine :=
    (image_evalProj_connectedComponentIn_eq_upper_or_lower hφ hm hp₀).elim
      (fun h ↦ by rw [h, frontier_upperHalfProj]) (fun h ↦ by rw [h, frontier_lowerHalfProj])
  have hy_fr : y ∈ frontier (φ.evalProj '' U) := hfr_eq.symm ▸ hy
  have hcl_eq : closure (φ.evalProj '' U) = φ.evalProj '' closure U :=
    subset_antisymm
      ((isClosed_closure.isCompact.image (continuous_evalProj hφ)).isClosed.closure_subset_iff.mpr
        (image_mono subset_closure)) (image_closure_subset_closure_image (continuous_evalProj hφ))
  rcases hcl_eq ▸ hy_fr.1 with ⟨q, hq_cl, rfl⟩
  have hq_not_int : q ∉ interior U := by
    rw [hU_open.interior_eq]
    exact fun hqU ↦ hy_fr.2 <| by
      rw [(isOpenMap_evalProj hφ hm U hU_open).interior_eq]; exact ⟨q, hqU, rfl⟩
  exact ⟨q, ⟨hq_cl, hq_not_int⟩, rfl⟩

/-- Every complement component frontier contains a zero of $\widehat{\varphi}$. -/
theorem SplitRatMap.exists_zero_mem_frontier_connectedComponentIn {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    ∃ q ∈ frontier (connectedComponentIn φ.dessinSetᶜ p₀), φ.IsZeroPoint q := by
  have h0 : ((0 : ℂ) : OnePoint ℂ) ∈ realProjLine := by simp
  rw [← image_evalProj_frontier_connectedComponentIn hφ hm hp₀] at h0
  rcases h0 with ⟨q, hq, hEq⟩; exact ⟨q, hq, (isZeroPoint_iff φ q).mpr hEq⟩

/-- Every complement component frontier contains a pole of $\widehat{\varphi}$. -/
theorem SplitRatMap.exists_pole_mem_frontier_connectedComponentIn {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    ∃ q ∈ frontier (connectedComponentIn φ.dessinSetᶜ p₀), φ.IsPolePoint q := by
  have hinf : (∞ : OnePoint ℂ) ∈ realProjLine := infty_mem_realProjLine
  rw [← image_evalProj_frontier_connectedComponentIn hφ hm hp₀] at hinf
  rcases hinf with ⟨q, hq, hEq⟩; exact ⟨q, hq, (isPolePoint_iff φ q).mpr hEq⟩

/-- Every complement component frontier contains a $1$-point of $\widehat{\varphi}$. -/
theorem SplitRatMap.exists_one_mem_frontier_connectedComponentIn {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    ∃ q ∈ frontier (connectedComponentIn φ.dessinSetᶜ p₀), φ.IsOnePoint q := by
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ realProjLine := by simp
  rw [← image_evalProj_frontier_connectedComponentIn hφ hm hp₀] at h1
  rcases h1 with ⟨q, hq, hEq⟩; exact ⟨q, hq, (isOnePoint_iff φ q).mpr hEq⟩

end OpenMappingAndComponents

/-! ### Harmonic argument, logarithmic modulus, level sets, and boundary limits -/

section HarmonicPolar

variable {ι : Type*}

/-- Constant phase offset $\theta_0 \in \{0, \pi\}$ of the leading real constant $c$. -/
noncomputable def SplitRatMap.leadArg (φ : SplitRatMap ι) : ℝ :=
  let _ := Classical.propDecidable; if 0 < φ.leadConst then 0 else Real.pi

lemma SplitRatMap.leadArg_of_pos {φ : SplitRatMap ι} (hc : 0 < φ.leadConst) :
    φ.leadArg = 0 := ite_eq_left hc

lemma SplitRatMap.leadArg_of_neg {φ : SplitRatMap ι} (hc : φ.leadConst < 0) :
    φ.leadArg = Real.pi := ite_eq_right (not_lt.mpr hc.le)

@[simp, grind =] lemma SplitRatMap.leadArg_inv (φ : SplitRatMap ι) :
    φ.inv.leadArg = φ.leadArg := by
  simp only [leadArg, inv_leadConst, inv_pos]

/-- Harmonic argument $\Theta(z) = \theta_0 + \sum_{k \in \iota} \lambda_k \arg(a_k + b_k z)$. -/
noncomputable def SplitRatMap.harmonicArg [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) : ℝ :=
  φ.leadArg + ∑ k : ι, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z)

lemma SplitRatMap.harmonicArg_def [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) :
    φ.harmonicArg z = φ.leadArg + ∑ k : ι, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z) := (rfl)

/-- Logarithmic modulus
$\Lambda(z) = \log |c| + \sum_{k \in \iota} \lambda_k \log |a_k + b_k z|$. -/
noncomputable def SplitRatMap.logModulus [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) : ℝ :=
  Real.log |φ.leadConst| + ∑ k : ι, (φ.mult k : ℝ) * Real.log ‖φ.factorEval k z‖

lemma SplitRatMap.logModulus_def [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) :
    φ.logModulus z =
      Real.log |φ.leadConst| + ∑ k : ι, (φ.mult k : ℝ) * Real.log ‖φ.factorEval k z‖ := (rfl)

@[simp, grind =] lemma SplitRatMap.logModulus_conj [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) :
    φ.logModulus (conj z) = φ.logModulus z := by
  simp [logModulus_def]

@[simp, grind =] lemma SplitRatMap.logModulus_inv [Fintype ι] (φ : SplitRatMap ι) (z : ℂ) :
    φ.inv.logModulus z = -φ.logModulus z := by
  simp [logModulus_def, abs_inv, Real.log_inv, Finset.sum_neg_distrib]; ring

/-- Polar decomposition $\exp(\Lambda(z) + i \Theta(z)) = \varphi(z)$ at any finite non-special
point $z \in \mathbb{C}$. -/
theorem SplitRatMap.exp_logModulus_add_I_mul_harmonicArg [Fintype ι] {φ : SplitRatMap ι}
    (hc : φ.leadConst ≠ 0) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) :
    Complex.exp ((φ.logModulus z : ℂ) + Complex.I * (φ.harmonicArg z : ℂ)) = φ.evalComplex z := by
  have hlead : Complex.exp ((Real.log |φ.leadConst| : ℂ) + Complex.I * (φ.leadArg : ℂ)) =
      (φ.leadConst : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (abs_pos.mpr hc)]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [leadArg_of_neg hneg, abs_of_neg hneg, mul_comm Complex.I, Complex.exp_pi_mul_I]; simp
    · rw [leadArg_of_pos hpos, abs_of_pos hpos]; simp
  rw [logModulus_def, harmonicArg_def, evalComplex_def, Complex.ofReal_add, Complex.ofReal_add,
    mul_add,
    show ((Real.log |φ.leadConst| : ℂ) +
          ↑(∑ k : ι, (φ.mult k : ℝ) * Real.log ‖φ.factorEval k z‖)) +
        (Complex.I * (φ.leadArg : ℂ) +
          Complex.I * ↑(∑ k : ι, (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z))) =
      ((Real.log |φ.leadConst| : ℂ) + Complex.I * (φ.leadArg : ℂ)) +
        ∑ k : ι, (((φ.mult k : ℝ) * Real.log ‖φ.factorEval k z‖ : ℂ) +
          Complex.I * ((φ.mult k : ℝ) * Complex.arg (φ.factorEval k z) : ℂ)) by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]; ring,
    Complex.exp_add, hlead, Complex.exp_sum]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [show ((φ.mult k : ℝ) * Real.log ‖φ.factorEval k z‖ : ℂ) +
        Complex.I * ((φ.mult k : ℝ) * Complex.arg (φ.factorEval k z) : ℂ) =
      (φ.mult k : ℂ) * ((Real.log ‖φ.factorEval k z‖ : ℂ) +
        (Complex.arg (φ.factorEval k z) : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr (hz k)), Complex.norm_mul_exp_arg_mul_I]

/-- Level-set characterization of the dessin at finite non-special points:
$z \in \Gamma \iff \exists m \in \mathbb{Z},\; \Theta(z) = m \pi$. -/
theorem SplitRatMap.mem_dessinSet_coe_iff_exists_harmonicArg_eq_int_mul_pi [Fintype ι]
    {φ : SplitRatMap ι} (hc : φ.leadConst ≠ 0) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) :
    (z : OnePoint ℂ) ∈ φ.dessinSet ↔ ∃ m : ℤ, φ.harmonicArg z = m * Real.pi := by
  rw [mem_dessinSet_iff, evalProj_coe_of_forall_ne_zero φ hz, coe_mem_realProjLine_iff,
    ← exp_logModulus_add_I_mul_harmonicArg hc hz, Complex.exp_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne', Real.sin_eq_zero_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Real value and sign of $\varphi(z)$ on level sets $\Theta(z) = m \pi$. -/
theorem SplitRatMap.evalComplex_eq_of_harmonicArg_eq_int_mul_pi [Fintype ι] {φ : SplitRatMap ι}
    (hc : φ.leadConst ≠ 0) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) {m : ℤ}
    (hm : φ.harmonicArg z = m * Real.pi) :
    φ.evalComplex z = ((((-1 : ℝ) ^ m) * Real.exp (φ.logModulus z) : ℝ) : ℂ) := by
  rw [← exp_logModulus_add_I_mul_harmonicArg hc hz, hm, Complex.exp_add, ← Complex.ofReal_exp,
    show Complex.I * ((m * Real.pi : ℝ) : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]; push_cast; rfl

/-- On an even level set $\Theta(z) = m \pi$ ($m$ even), $\mathrm{Re}\,\varphi(z) > 0$. -/
theorem SplitRatMap.evalComplex_re_pos_of_harmonicArg_eq_even_mul_pi [Fintype ι] {φ : SplitRatMap ι}
    (hc : φ.leadConst ≠ 0) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) {m : ℤ}
    (hm : φ.harmonicArg z = m * Real.pi) (heven : Even m) : 0 < (φ.evalComplex z).re := by
  rw [evalComplex_eq_of_harmonicArg_eq_int_mul_pi hc hz hm, Complex.ofReal_re,
    heven.neg_one_zpow, one_mul]; exact Real.exp_pos _

/-- On an odd level set $\Theta(z) = m \pi$ ($m$ odd), $\mathrm{Re}\,\varphi(z) < 0$. -/
theorem SplitRatMap.evalComplex_re_neg_of_harmonicArg_eq_odd_mul_pi [Fintype ι] {φ : SplitRatMap ι}
    (hc : φ.leadConst ≠ 0) {z : ℂ} (hz : ∀ k : ι, φ.factorEval k z ≠ 0) {m : ℤ}
    (hm : φ.harmonicArg z = m * Real.pi) (hodd : Odd m) : (φ.evalComplex z).re < 0 := by
  rw [evalComplex_eq_of_harmonicArg_eq_int_mul_pi hc hz hm, Complex.ofReal_re,
    hodd.neg_one_zpow, neg_one_mul]; exact neg_lt_zero.mpr (Real.exp_pos _)

/-- Piecewise constant factor boundary phase $\vartheta_k(x) \in \{0, \pi, -\pi\}$
approached from $\mathbb{H}$. -/
noncomputable def SplitRatMap.factorBoundaryArg (φ : SplitRatMap ι) (k : ι) (x : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if 0 < φ.constCoeff k + φ.linCoeff k * x then 0
  else if 0 ≤ φ.linCoeff k then Real.pi else -Real.pi

/-- Piecewise constant boundary value of $\Theta$ along $\mathbb{R}$ approached from
$\mathbb{H}$. -/
noncomputable def SplitRatMap.boundaryArg [Fintype ι] (φ : SplitRatMap ι) (x : ℝ) : ℝ :=
  φ.leadArg + ∑ k : ι, (φ.mult k : ℝ) * φ.factorBoundaryArg k x

lemma SplitRatMap.boundaryArg_def [Fintype ι] (φ : SplitRatMap ι) (x : ℝ) :
    φ.boundaryArg x = φ.leadArg + ∑ k : ι, (φ.mult k : ℝ) * φ.factorBoundaryArg k x := (rfl)

private lemma tendsto_arg_linear_nhdsWithin_upperHalfSet (a b x : ℝ) (hne : a + b * x ≠ 0) :
    Tendsto (fun z : ℂ ↦ Complex.arg ((a : ℂ) + (b : ℂ) * z)) (𝓝[upperHalfSet] (x : ℂ))
      (𝓝 (let _ := Classical.propDecidable
          if 0 < a + b * x then 0 else if 0 ≤ b then Real.pi else -Real.pi)) := by
  let f : ℂ → ℂ := fun z ↦ (a : ℂ) + (b : ℂ) * z
  have hf_cont : Continuous f := continuous_const.add (continuous_const.mul continuous_id)
  have hfx : f (x : ℂ) = ((a + b * x : ℝ) : ℂ) := by simp [f]
  have harcsin : Tendsto (fun z ↦ Real.arcsin ((-f z).im / ‖f z‖))
      (𝓝[upperHalfSet] (x : ℂ)) (𝓝 0) := by
    have hdiv : Tendsto (fun z ↦ (-f z).im / ‖f z‖) (𝓝 (x : ℂ))
        (𝓝 ((-f (x : ℂ)).im / ‖f (x : ℂ)‖)) :=
      (Complex.continuous_im.comp hf_cont.neg).continuousAt.tendsto.div
        (continuous_norm.comp hf_cont).continuousAt.tendsto
        (norm_ne_zero_iff.mpr (by rw [hfx]; exact Complex.ofReal_ne_zero.mpr hne))
    rw [show (-f (x : ℂ)).im = 0 by simp [hfx], zero_div] at hdiv
    exact Real.arcsin_zero ▸
      (Real.continuous_arcsin.tendsto 0).comp (hdiv.mono_left nhdsWithin_le_nhds)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [ite_eq_right (not_lt.mpr hneg.le)]
    have hre_ev : ∀ᶠ z in 𝓝 (x : ℂ), (f z).re < 0 :=
      (Complex.continuous_re.comp hf_cont).continuousAt.eventually
        (Iio_mem_nhds (show (f (x : ℂ)).re < 0 by rw [hfx, Complex.ofReal_re]; exact hneg))
    rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
    · rw [ite_eq_right (not_le.mpr hb_neg)]
      refine (zero_sub Real.pi ▸ harcsin.sub tendsto_const_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hre_ev, self_mem_nhdsWithin] with z hre hz_up
      rw [Complex.arg, ite_eq_right (not_le.mpr hre),
        ite_eq_right (not_le.mpr (by
          simpa [f] using mul_neg_of_neg_of_pos hb_neg ((mem_upperHalfSet_iff z).mp hz_up)))]
    · rw [ite_eq_left le_rfl, show (fun z : ℂ ↦ Complex.arg (f z)) = fun _ ↦ Real.pi from
        funext fun z ↦ by simp only [f, Complex.ofReal_zero, zero_mul, add_zero]; exact
          Complex.arg_ofReal_of_neg (by simpa using hneg)]
      exact tendsto_const_nhds
    · rw [ite_eq_left hb_pos.le]
      refine (zero_add Real.pi ▸ harcsin.add tendsto_const_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hre_ev, self_mem_nhdsWithin] with z hre hz_up
      rw [Complex.arg, ite_eq_right (not_le.mpr hre),
        ite_eq_left (by simpa [f] using (mul_pos hb_pos ((mem_upperHalfSet_iff z).mp hz_up)).le)]
  · rw [ite_eq_left hpos]
    have hcont := (Complex.continuousAt_arg
      (Or.inl (by rw [hfx, Complex.ofReal_re]; exact hpos))).comp hf_cont.continuousAt
    have hval : (Complex.arg ∘ f) (x : ℂ) = 0 := by
      rw [Function.comp_apply, hfx]; exact Complex.arg_ofReal_of_nonneg hpos.le
    exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Boundary limit of $\Theta(z)$ as $z \to x \in \mathbb{R}$ within $\mathbb{H}$ away from finite
special points. -/
theorem SplitRatMap.tendsto_harmonicArg_nhdsWithin_upperHalfSet [Fintype ι] {φ : SplitRatMap ι}
    {x : ℝ} (hx : ∀ k : ι, φ.constCoeff k + φ.linCoeff k * x ≠ 0) :
    Tendsto φ.harmonicArg (𝓝[upperHalfSet] (x : ℂ)) (𝓝 (φ.boundaryArg x)) := by
  have hterm : ∀ k : ι, Tendsto (fun z : ℂ ↦ (φ.mult k : ℝ) * Complex.arg (φ.factorEval k z))
      (𝓝[upperHalfSet] (x : ℂ)) (𝓝 ((φ.mult k : ℝ) * φ.factorBoundaryArg k x)) := fun k ↦ by
    simpa only [SplitRatMap.factorEval_def, SplitRatMap.factorBoundaryArg] using
      tendsto_const_nhds.mul
        (tendsto_arg_linear_nhdsWithin_upperHalfSet (φ.constCoeff k) (φ.linCoeff k) x (hx k))
  exact tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun k _ ↦ hterm k)

end HarmonicPolar

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- `SplitRatMap ι` is nontrivial for every index type `ι`. -/
instance instNontrivialSplitRatMap (ι : Type*) : Nontrivial (SplitRatMap ι) :=
  ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, fun h ↦ by
    have h1 := congr_arg SplitRatMap.leadConst h; norm_num at h1⟩

private noncomputable def witnessSplitRatMap : SplitRatMap (Fin 3) :=
  ⟨9, ![0, 1, 1], ![-1, -1, 1], ![1, -2, 1]⟩

private lemma witnessSplitRatMap_projRoot (k : Fin 3) :
    witnessSplitRatMap.projRoot k =
      ((-witnessSplitRatMap.constCoeff k / witnessSplitRatMap.linCoeff k : ℝ) : OnePoint ℝ) :=
  SplitRatMap.projRoot_of_linCoeff_ne_zero (by fin_cases k <;> norm_num [witnessSplitRatMap])

private lemma isRegular_witnessSplitRatMap : witnessSplitRatMap.IsRegular := by
  rw [SplitRatMap.isRegular_iff]
  refine ⟨by norm_num [witnessSplitRatMap], fun k ↦ by fin_cases k <;> simp [witnessSplitRatMap],
    fun k ↦ by fin_cases k <;> simp [witnessSplitRatMap], by decide, fun k₁ k₂ h ↦ ?_⟩
  rw [witnessSplitRatMap_projRoot k₁, witnessSplitRatMap_projRoot k₂, OnePoint.coe_eq_coe] at h
  fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (norm_num [witnessSplitRatMap] at h)

/-- Positive witness for `SplitRatMap.IsRegular` on `SplitRatMap (Fin 3)`. -/
theorem exists_isRegular_splitRatMap : ∃ φ : SplitRatMap (Fin 3), φ.IsRegular :=
  ⟨witnessSplitRatMap, isRegular_witnessSplitRatMap⟩

/-- Negative witness for `SplitRatMap.IsRegular`. -/
theorem exists_not_isRegular_splitRatMap : ∃ φ : SplitRatMap (Fin 3), ¬ φ.IsRegular :=
  ⟨⟨0, 0, 0, 0⟩, fun h ↦ h.leadConst_ne_zero rfl⟩

/-- Active positive witness for `SplitRatMap.IsNonSpecialCritPoint` ($z = -1/3$). -/
theorem exists_isNonSpecialCritPoint :
    ∃ (φ : SplitRatMap (Fin 3)) (z : ℂ), φ.IsRegular ∧ φ.IsNonSpecialCritPoint z := by
  refine ⟨witnessSplitRatMap, ((-1 / 3 : ℝ) : ℂ), isRegular_witnessSplitRatMap, ?_⟩
  rw [SplitRatMap.isNonSpecialCritPoint_iff_aeval_eq_zero isRegular_witnessSplitRatMap,
    SplitRatMap.aeval_logDerivNumPoly,
    show witnessSplitRatMap.finFactorSet = Finset.univ by
      ext k; rw [SplitRatMap.mem_finFactorSet_iff]; fin_cases k <;> simp [witnessSplitRatMap],
    Fin.sum_univ_three,
    show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by ext k; fin_cases k <;> simp,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by ext k; fin_cases k <;> simp,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by ext k; fin_cases k <;> simp,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num [witnessSplitRatMap, SplitRatMap.factorEval_def]

/-- Negative witness for `SplitRatMap.IsNonSpecialCritPoint` ($z = 0$ is special). -/
theorem exists_not_isNonSpecialCritPoint :
    ∃ (φ : SplitRatMap (Fin 3)) (z : ℂ), ¬ φ.IsNonSpecialCritPoint z :=
  ⟨witnessSplitRatMap, 0, fun h ↦ ((SplitRatMap.isNonSpecialCritPoint_iff _ _).mp h).1 0
    (by simp [witnessSplitRatMap, SplitRatMap.factorEval_def])⟩

/-- Active positive witness for `SplitRatMap.IsOnePoint` ($z = -1/2$). -/
theorem exists_isOnePoint :
    ∃ (φ : SplitRatMap (Fin 3)) (p : OnePoint ℂ), φ.IsOnePoint p := by
  refine ⟨witnessSplitRatMap, (((-1 / 2 : ℝ) : ℂ) : OnePoint ℂ), ?_⟩
  have hfac : ∀ k : Fin 3, witnessSplitRatMap.factorEval k ((-1 / 2 : ℝ) : ℂ) ≠ 0 := fun k ↦ by
    rw [SplitRatMap.factorEval_ofReal, ne_eq, Complex.ofReal_eq_zero]
    fin_cases k <;> norm_num [witnessSplitRatMap]
  rw [SplitRatMap.isOnePoint_iff, SplitRatMap.evalProj_coe_of_forall_ne_zero _ hfac,
    OnePoint.coe_eq_coe, SplitRatMap.evalComplex_ofReal, ← Complex.ofReal_one, Complex.ofReal_inj,
    SplitRatMap.evalReal_def, Fin.prod_univ_three]
  norm_num [witnessSplitRatMap]

/-- Negative witness for `SplitRatMap.IsOnePoint`. -/
theorem exists_not_isOnePoint :
    ∃ (φ : SplitRatMap (Fin 3)) (p : OnePoint ℂ), ¬ φ.IsOnePoint p := by
  refine ⟨witnessSplitRatMap, ((0 : ℂ) : OnePoint ℂ), ?_⟩
  have h0 : witnessSplitRatMap.evalProj ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    (show embedRealProj (witnessSplitRatMap.projRoot 0) = ((0 : ℂ) : OnePoint ℂ) by
      rw [witnessSplitRatMap_projRoot 0, embedRealProj_coe]; simp [witnessSplitRatMap]) ▸
      SplitRatMap.evalProj_projRoot_of_pos isRegular_witnessSplitRatMap (k := (0 : Fin 3))
        (by simp [witnessSplitRatMap])
  rw [SplitRatMap.isOnePoint_iff, h0]
  intro h; have := OnePoint.coe_injective h; norm_num at this

end Witnesses

end RealDessin
