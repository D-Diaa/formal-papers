module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeCMAP
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.WeakCompactness
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.InjectiveCriterion
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.SubgroupSolidity

/-!
# Ozawa–Popa Strong Solidity of Free Group Factors

This module completes the pure-proof under standard Lean axioms of Ozawa–Popa's strong solidity
theorem for free group
factors (Ozawa–Popa 2010, *Ann. of Math.* 172(1), 713–749, Theorem I):

- Given a diffuse injective subalgebra $Q \le L(\mathbb{F}_2)$, we push the weakly compact
  approximating vectors $\eta$ of `FreeCMAP.exists_weaklyCompact_approx` through the malleable
  deformation $U_t$ (`MalleableDeformation`) and project onto the coarse bimodule
  $L^2(L(\widetilde{G}) \ominus L(\mathbb{F}_2))$ (`CoarseBimodule`).
- Using the diffuse-compactness tail bound (`WeakCompactness.exists_deform_tail_params`), a first
  ultrafilter limit produces states $\omega_t$ on $\mathcal{B}(\ell^2(\mathbb{F}_2))$ whose trace
  and $\mathcal{N}_{L(\mathbb{F}_2)}(Q)$-commutation defects are controlled by
  $\|\alpha_{-t}(x) - x\|_2$.
- A second ultrafilter limit as $t \to 0^+$ yields a global $\mathcal{N}_{L(\mathbb{F}_2)}(Q)$-
  central state $\Phi$ extending $\tau_{\mathbb{F}_2}$.
- Kaplansky density (`TensorSpace.kaplansky_sot_approx`) upgrades $\Phi$-centrality to all of
  $P = \mathcal{N}_{L(\mathbb{F}_2)}(Q)''$, and `InjectiveCriterion.isInjective_of_centralState`
  concludes that $P$ is injective.
- Finally, `FreeTree.exists_injective_hom_freeGroupBool` and
  `SubgroupSolidity.isStronglySolid_of_injective_hom` transfer strong solidity from
  $L(\mathbb{F}_2)$ to $L(\mathbb{F}_\alpha)$ for every countable type `α`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal

namespace VonNeumannAlgebra

open PaperLib.VonNeumannAlgebra

section FreeGroupSolidity

private abbrev Hbig : Type := lp (fun _ : (F2 × CoarseAnc Bool Bool) × F2 ↦ ℂ) 2

/-! ### Coarse-Bimodule Left Representation and Vector States -/

private noncomputable def coarseRep (T : H2 →L[ℂ] H2) : Hbig →L[ℂ] Hbig :=
  tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T)

private lemma coarseRep_add (T₁ T₂ : H2 →L[ℂ] H2) :
    coarseRep (T₁ + T₂) = coarseRep T₁ + coarseRep T₂ := by
  simp only [coarseRep, tensorLeftOp_add]

private lemma coarseRep_smul (c : ℂ) (T : H2 →L[ℂ] H2) :
    coarseRep (c • T) = c • coarseRep T := by
  simp only [coarseRep, tensorLeftOp_smul]

private lemma coarseRep_one : coarseRep 1 = 1 := by
  simp only [coarseRep, tensorLeftOp_one]

private lemma coarseRep_mul (T₁ T₂ : H2 →L[ℂ] H2) :
    coarseRep (T₁ * T₂) = coarseRep T₁ * coarseRep T₂ := by
  simp only [coarseRep, tensorLeftOp_mul]

private lemma coarseRep_star (T : H2 →L[ℂ] H2) :
    coarseRep (star T) = star (coarseRep T) := by
  simp only [coarseRep, tensorLeftOp_star]

private lemma norm_coarseRep_le (T : H2 →L[ℂ] H2) : ‖coarseRep T‖ ≤ ‖T‖ :=
  (norm_tensorLeftOp_le F2 _).trans (norm_tensorLeftOp_le (CoarseAnc Bool Bool) T)

private lemma coarseRep_nonneg {T : H2 →L[ℂ] H2} (hT : 0 ≤ T) : 0 ≤ coarseRep T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  rw [coarseRep_mul, coarseRep_star]
  exact star_mul_self_nonneg (coarseRep S)

private noncomputable def coarseState (ξ : Hbig) : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ where
  toFun T := ⟪ξ, coarseRep T ξ⟫_ℂ
  map_add' T₁ T₂ := by
    rw [coarseRep_add, add_apply, inner_add_right]
  map_smul' c T := by
    rw [coarseRep_smul, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul]

private lemma coarseState_nonneg (ξ : Hbig) {T : H2 →L[ℂ] H2} (hT : 0 ≤ T) :
    0 ≤ coarseState ξ T := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (coarseRep_nonneg hT)
  change 0 ≤ ⟪ξ, coarseRep T ξ⟫_ℂ
  rw [hS, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  have hsq : ⟪S ξ, S ξ⟫_ℂ = ((‖S ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_pow]
  rw [hsq]
  exact Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; exact sq_nonneg _,
    by rw [Complex.ofReal_im]⟩

private lemma coarseState_norm_le (ξ : Hbig) (T : H2 →L[ℂ] H2) :
    ‖coarseState ξ T‖ ≤ ‖ξ‖ ^ 2 * ‖T‖ := by
  change ‖⟪ξ, coarseRep T ξ⟫_ℂ‖ ≤ ‖ξ‖ ^ 2 * ‖T‖
  calc ‖⟪ξ, coarseRep T ξ⟫_ℂ‖
      ≤ ‖ξ‖ * ‖coarseRep T ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖coarseRep T‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left ((coarseRep T).le_opNorm ξ) (norm_nonneg ξ)
    _ ≤ ‖ξ‖ * (‖T‖ * ‖ξ‖) := by
        gcongr; exact norm_coarseRep_le T
    _ = ‖ξ‖ ^ 2 * ‖T‖ := by ring

private lemma re_groupTrace_star_mul_self {G : Type*} [Group G]
    (z : groupVonNeumannAlgebra G) :
    (groupTrace G (star z * z)).re = ‖z.1 (groupDelta (1 : G))‖ ^ 2 := by
  have h1 : groupTrace G (star z * z) =
      ⟪z.1 (groupDelta (1 : G)), z.1 (groupDelta (1 : G))⟫_ℂ := by
    rw [groupTrace_apply]
    change ⟪groupDelta (1 : G), (star z.1 * z.1) (groupDelta (1 : G))⟫_ℂ = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
    congrArg Complex.re h1

/-! ### Left and Right $L^2$ Control for `tensorLeftCLM F2 (embLIso Bool Bool) η` -/

private lemma norm_sq_tensorLeft_embLIso_left (η : H2x2)
    (z : groupVonNeumannAlgebra (Gtilde Bool Bool)) :
    ‖tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ^ 2 =
      (⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ).re := by
  have hinner :
      ⟪tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η),
        tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η)⟫_ℂ =
      ⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, tensorLeftOp_star, ← tensorLeftOp_mul,
      ← ContinuousLinearMap.adjoint_inner_right, tensorLeftCLM_adjoint,
      ← tensorLeftCLM_eq_tensorLeftOp, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, tensorLeftCLM_comp, tensorLeftCLM_comp]
    have hce : (embLIso Bool Bool).adjoint.comp ((star z.1 * z.1).comp (embLIso Bool Bool)) =
        (condExpToM (star z * z)).1 := by
      simpa using embLIso_adjoint_comp_mul_embLIso (star z * z)
    rw [ContinuousLinearMap.comp_assoc, hce, tensorLeftCLM_eq_tensorLeftOp]
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
    congrArg Complex.re hinner

private lemma norm_tensorLeft_embLIso_left_le (η : H2x2)
    (z : groupVonNeumannAlgebra (Gtilde Bool Bool)) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ‖⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ -
      groupTrace F2 (condExpToM (star z * z))‖ < ε) :
    ‖tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε := by
  have hre_diff :
      (⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ).re -
        (groupTrace F2 (condExpToM (star z * z))).re ≤ ε := by
    have h1 := Complex.abs_re_le_norm
      (⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ -
        groupTrace F2 (condExpToM (star z * z)))
    rw [Complex.sub_re] at h1
    linarith [le_abs_self ((⟪η, tensorLeftOp F2 (condExpToM (star z * z)).1 η⟫_ℂ).re -
      (groupTrace F2 (condExpToM (star z * z))).re)]
  have htr : (groupTrace F2 (condExpToM (star z * z))).re =
      ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ ^ 2 := by
    rw [groupTrace_condExpToM, re_groupTrace_star_mul_self]
  have hsq : ‖tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ^ 2 ≤
      (‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε) ^ 2 := by
    rw [norm_sq_tensorLeft_embLIso_left]
    have h1 : (‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε) ^ 2 =
        ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ ^ 2 +
          2 * ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ * Real.sqrt ε + ε := by
      rw [add_sq, Real.sq_sqrt hε]
    have h2 : 0 ≤ 2 * ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ * Real.sqrt ε := by positivity
    linarith
  nlinarith [norm_nonneg (tensorLeftOp F2 z.1 (tensorLeftCLM F2 (embLIso Bool Bool) η)),
    norm_nonneg (z.1 (groupDelta (1 : Gtilde Bool Bool))), Real.sqrt_nonneg ε]

private lemma norm_tensorLeft_embLIso_right_le (η : H2x2)
    (z : groupVonNeumannAlgebra (Gtilde Bool Bool)) (s : groupVonNeumannAlgebra F2)
    (hs_L2 : ‖s.1 (groupDelta (1 : F2))‖ = ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖)
    (hs_R : ∀ y : H2, ‖rightMulOp z (embLIso Bool Bool y)‖ = ‖rightMulOp s y‖)
    (hη_R : ‖tensorLeftOp F2 (rightMulOp s) η‖ ^ 2 =
      (⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ).re)
    {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ‖⟪η, tensorLeftOp F2 (s * star s).1 η⟫_ℂ -
      groupTrace F2 (s * star s)‖ < ε) :
    ‖tensorLeftOp F2 (rightMulOp z) (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε := by
  have hnorm_eq :
      ‖tensorLeftOp F2 (rightMulOp z) (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ^ 2 =
        ‖tensorLeftOp F2 (rightMulOp s) η‖ ^ 2 := by
    rw [← tensorLeftCLM_eq_tensorLeftOp, ← ContinuousLinearMap.comp_apply,
      tensorLeftCLM_comp, norm_sq_tensorLeftCLM_eq_tsum,
      ← tensorLeftCLM_eq_tensorLeftOp, norm_sq_tensorLeftCLM_eq_tsum]
    refine tsum_congr fun b ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hs_R]
  have htr : (groupTrace F2 (s * star s)).re =
      ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ ^ 2 := by
    rw [(isTracialState_groupTrace F2).2 s (star s), re_groupTrace_star_mul_self, hs_L2]
  have hre_diff :
      (⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ).re - (groupTrace F2 (s * star s)).re ≤ ε := by
    have hs_coe : (s * star s).1 = s.1 * star s.1 := rfl
    rw [hs_coe] at happrox
    have h1 := Complex.abs_re_le_norm
      (⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ - groupTrace F2 (s * star s))
    rw [Complex.sub_re] at h1
    linarith [le_abs_self ((⟪η, tensorLeftOp F2 (s.1 * star s.1) η⟫_ℂ).re -
      (groupTrace F2 (s * star s)).re)]
  have hsq :
      ‖tensorLeftOp F2 (rightMulOp z) (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ^ 2 ≤
        (‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε) ^ 2 := by
    rw [hnorm_eq, hη_R]
    have h1 : (‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε) ^ 2 =
        ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ ^ 2 +
          2 * ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ * Real.sqrt ε + ε := by
      rw [add_sq, Real.sq_sqrt hε]
    have h2 : 0 ≤ 2 * ‖z.1 (groupDelta (1 : Gtilde Bool Bool))‖ * Real.sqrt ε := by positivity
    linarith
  nlinarith
    [norm_nonneg (tensorLeftOp F2 (rightMulOp z) (tensorLeftCLM F2 (embLIso Bool Bool) η)),
    norm_nonneg (z.1 (groupDelta (1 : Gtilde Bool Bool))), Real.sqrt_nonneg ε]

/-! ### Single-Vector Trace and Normalizer Estimates on the Coarse Bimodule -/

private lemma coarseIso_xi_eq_sub (t : ℝ) (η : H2x2) :
    let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU t).toLinearIsometry.toContinuousLinearMap
    tensorLeftCLM F2 (coarseIso Bool Bool)
        (tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η) =
      tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)) η -
        tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η := by
  intro U_t
  have hone :
      (1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool).comp (U_t.comp (embLIso Bool Bool)) =
        U_t.comp (embLIso Bool Bool) := by
    ext1 v; rfl
  rw [← ContinuousLinearMap.comp_apply, tensorLeftCLM_comp, ← ContinuousLinearMap.comp_assoc,
    coarseIso_comp_coarseProj, ContinuousLinearMap.sub_comp, hone,
    tensorLeftCLM_sub, sub_apply]

private lemma norm_sq_xi_add_zetaM (t : ℝ) (η : H2x2) :
    let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU t).toLinearIsometry.toContinuousLinearMap
    ‖tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η‖ ^ 2 +
      ‖tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η‖ ^ 2 =
        ‖η‖ ^ 2 := by
  intro U_t
  have h1 :
      ‖tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η‖ ^ 2 +
        ‖tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η‖ ^ 2 =
      ‖tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)) η‖ ^ 2 := by
    rw [norm_sq_tensorLeftCLM_eq_tsum, norm_sq_tensorLeftCLM_eq_tsum,
      norm_sq_tensorLeftCLM_eq_tsum]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hs1 : Summable (fun b : F2 ↦
        ‖((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool)))
          ((lpProdEquivLeft F2 F2).symm η b)‖ ^ 2) := by
      have hs := (lp.memℓp ((lpProdEquivLeft (F2 × CoarseAnc Bool Bool) F2).symm
        (tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η))).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hs
      exact hs.congr fun b ↦ by rw [tensorLeftCLM_col, Real.rpow_two]
    have hs2 : Summable (fun b : F2 ↦
        ‖((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool)))
          ((lpProdEquivLeft F2 F2).symm η b)‖ ^ 2) := by
      have hs := (lp.memℓp ((lpProdEquivLeft (Gtilde Bool Bool) F2).symm
        (tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η))).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hs
      exact hs.congr fun b ↦ by rw [tensorLeftCLM_col, Real.rpow_two]
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun b ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]
    exact norm_sq_coarseProj_add_embLProj (α := Bool) (β := Bool) _
  rw [h1, norm_tensorLeftCLM_of_isometry (fun v ↦ by
    simp only [U_t, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (deformU t).norm_map, norm_embLIso_apply])]

private lemma coarseState_trace_estimate (t : ℝ) (η : H2x2)
    (x : groupVonNeumannAlgebra F2) {δ ε' : ℝ} (hδ : 0 ≤ δ) (_hε' : 0 ≤ ε')
    (hη2 : ‖η‖ ^ 2 ≤ 2)
    (hζM : ‖tensorLeftCLM F2
      ((embLProj Bool Bool).comp
        ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool))) η‖ < δ)
    (hx_tr : ‖⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x‖ < ε')
    (hx_L2 : ‖tensorLeftOp F2 (deformAut (-t) (embLM Bool x) - embLM Bool x).1
      (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1 (groupDelta (1 : Gtilde Bool Bool))‖ +
        Real.sqrt ε') :
    let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU t).toLinearIsometry.toContinuousLinearMap
    let ξ : Hbig :=
      tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
    ‖coarseState ξ x.1 - groupTrace F2 x‖ ≤
      4 * ‖x.1‖ * δ +
        2 * ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
          (groupDelta (1 : Gtilde Bool Bool))‖ +
        2 * Real.sqrt ε' + ε' := by
  intro U_t ξ
  let w₀ : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 (embLIso Bool Bool) η
  let ζ : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)) η
  let ζ_M : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
  let A : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftOp F2 (embLM Bool x).1
  have hη_le : ‖η‖ ≤ 2 := by nlinarith [norm_nonneg η]
  have hζ_norm : ‖ζ‖ = ‖η‖ := norm_tensorLeftCLM_of_isometry (fun v ↦ by
    simp only [U_t, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (deformU t).norm_map, norm_embLIso_apply]) η
  have hw₀_norm : ‖w₀‖ = ‖η‖ := norm_tensorLeftCLM_of_isometry norm_embLIso_apply η
  have hξ_le : ‖ξ‖ ≤ ‖η‖ := by
    have hsum := norm_sq_xi_add_zetaM t η
    nlinarith [sq_nonneg ‖ζ_M‖, norm_nonneg ξ, norm_nonneg η]
  have hA_le : ‖A‖ ≤ ‖x.1‖ := by
    dsimp only [A]
    rw [embLM_coe]
    exact (norm_tensorLeftOp_le F2 _).trans (norm_embLOp_le (β := Bool) x.1)
  -- Step 1: rewrite `coarseState ξ x.1` on `Htilde Bool Bool × F2`
  have hstate_eq : coarseState ξ x.1 = ⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ := by
    change ⟪ξ, coarseRep x.1 ξ⟫_ℂ = ⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ
    rw [← inner_tensorLeftCLM_of_adjoint_comp (B := F2) coarseIso_adjoint_comp_self]
    have hcomm : (tensorLeftCLM F2 (coarseIso Bool Bool)) (coarseRep x.1 ξ) =
        A (tensorLeftCLM F2 (coarseIso Bool Bool) ξ) := by
      dsimp only [coarseRep, A]
      have h1 : (tensorLeftCLM F2 (coarseIso Bool Bool)).comp
            (tensorLeftCLM F2 (tensorLeftOp (CoarseAnc Bool Bool) x.1)) =
          (tensorLeftCLM F2 (embLOp Bool x.1)).comp (tensorLeftCLM F2 (coarseIso Bool Bool)) := by
        rw [tensorLeftCLM_comp, tensorLeftCLM_comp, embLOp_comp_coarseIso]
      simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp, embLM_coe] using
        DFunLike.congr_fun h1 ξ
    rw [hcomm, coarseIso_xi_eq_sub t η]
  -- Step 2: drop `ζ_M`
  have hstep1 : ‖⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - ⟪ζ, A ζ⟫_ℂ‖ ≤ 4 * ‖x.1‖ * δ := by
    have halg : ⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - ⟪ζ, A ζ⟫_ℂ =
        -⟪ζ_M, A ζ⟫_ℂ - ⟪ζ - ζ_M, A ζ_M⟫_ℂ := by
      rw [map_sub, inner_sub_right, inner_sub_left]; ring
    have hsub_norm : ‖ζ - ζ_M‖ = ‖ξ‖ := by
      rw [← coarseIso_xi_eq_sub t η]
      have hci : ∀ v : Hcoarse Bool Bool, ‖coarseIso Bool Bool v‖ = ‖v‖ := fun v ↦ by
        have h : ⟪coarseIso Bool Bool v, coarseIso Bool Bool v⟫_ℂ = ⟪v, v⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
            coarseIso_adjoint_comp_self, one_apply_eq_self]
        have hsq : ‖coarseIso Bool Bool v‖ ^ 2 = ‖v‖ ^ 2 := by
          simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
            congrArg Complex.re h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact norm_tensorLeftCLM_of_isometry hci ξ
    rw [halg]
    have ht1 : ‖⟪ζ_M, A ζ⟫_ℂ‖ ≤ 2 * ‖x.1‖ * δ := by
      calc ‖⟪ζ_M, A ζ⟫_ℂ‖
          ≤ ‖ζ_M‖ * ‖A ζ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ζ_M‖ * (‖A‖ * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm ζ) (norm_nonneg ζ_M)
        _ ≤ δ * (‖x.1‖ * 2) := by
            rw [hζ_norm]
            gcongr
        _ = 2 * ‖x.1‖ * δ := by ring
    have ht2 : ‖⟪ζ - ζ_M, A ζ_M⟫_ℂ‖ ≤ 2 * ‖x.1‖ * δ := by
      calc ‖⟪ζ - ζ_M, A ζ_M⟫_ℂ‖
          ≤ ‖ζ - ζ_M‖ * ‖A ζ_M‖ := norm_inner_le_norm _ _
        _ ≤ ‖ζ - ζ_M‖ * (‖A‖ * ‖ζ_M‖) :=
            mul_le_mul_of_nonneg_left (A.le_opNorm ζ_M) (norm_nonneg _)
        _ ≤ 2 * (‖x.1‖ * δ) := by
            rw [hsub_norm]
            gcongr
            exact hξ_le.trans hη_le
        _ = 2 * ‖x.1‖ * δ := by ring
    calc ‖-⟪ζ_M, A ζ⟫_ℂ - ⟪ζ - ζ_M, A ζ_M⟫_ℂ‖
        ≤ ‖-⟪ζ_M, A ζ⟫_ℂ‖ + ‖⟪ζ - ζ_M, A ζ_M⟫_ℂ‖ := norm_sub_le _ _
      _ = ‖⟪ζ_M, A ζ⟫_ℂ‖ + ‖⟪ζ - ζ_M, A ζ_M⟫_ℂ‖ := by rw [norm_neg]
      _ ≤ 4 * ‖x.1‖ * δ := by linarith
  -- Step 3: pull back `U_t` and compare `deformAut (-t) (embLM Bool x)` with `embLM Bool x`
  have hstep2 : ‖⟪ζ, A ζ⟫_ℂ - ⟪η, tensorLeftOp F2 x.1 η⟫_ℂ‖ ≤
      2 * (‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
        (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε') := by
    let U_neg : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU (-t)).toLinearIsometry.toContinuousLinearMap
    have hUneg_adj : U_neg.adjoint.comp U_neg = 1 := by
      ext1 v; apply ext_inner_left ℂ; intro u
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        one_apply_eq_self]
      exact (deformU (-t)).inner_map_map u v
    have hUneg_ζ : tensorLeftCLM F2 U_neg ζ = w₀ := by
      dsimp only [ζ, w₀]
      rw [← ContinuousLinearMap.comp_apply, tensorLeftCLM_comp]
      have h1 : U_neg.comp (U_t.comp (embLIso Bool Bool)) = embLIso Bool Bool := by
        ext1 v
        simp only [U_neg, U_t, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
          ← deformU_symm, (deformU t).symm_apply_apply]
      rw [h1]
    have hUneg_Aζ : tensorLeftCLM F2 U_neg (A ζ) =
        tensorLeftOp F2 (deformAut (-t) (embLM Bool x)).1 w₀ := by
      dsimp only [A, ζ, w₀]
      have hclm : U_neg.comp ((embLM Bool x).1.comp (U_t.comp (embLIso Bool Bool))) =
          (deformAut (-t) (embLM Bool x)).1.comp (embLIso Bool Bool) := by
        ext1 v
        simp only [U_neg, U_t, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        rw [deformAut_apply_left (-t), ← deformU_symm, (deformU t).symm_apply_apply]
      have h1 : (tensorLeftCLM F2 U_neg).comp
            ((tensorLeftCLM F2 (embLM Bool x).1).comp
              (tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)))) =
          (tensorLeftCLM F2 (deformAut (-t) (embLM Bool x)).1).comp
            (tensorLeftCLM F2 (embLIso Bool Bool)) := by
        rw [tensorLeftCLM_comp, tensorLeftCLM_comp, tensorLeftCLM_comp, hclm]
      simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
        DFunLike.congr_fun h1 η
    have hζ_inner :
        ⟪ζ, A ζ⟫_ℂ = ⟪w₀, tensorLeftOp F2 (deformAut (-t) (embLM Bool x)).1 w₀⟫_ℂ := by
      rw [← inner_tensorLeftCLM_of_adjoint_comp (B := F2) hUneg_adj, hUneg_ζ, hUneg_Aζ]
    have hη_inner :
        ⟪η, tensorLeftOp F2 x.1 η⟫_ℂ = ⟪w₀, tensorLeftOp F2 (embLM Bool x).1 w₀⟫_ℂ := by
      rw [← inner_tensorLeftCLM_of_adjoint_comp (B := F2)
        (embLIso_adjoint_comp_self (α := Bool) (β := Bool))]
      dsimp only [w₀]
      congr 1
      rw [← tensorLeftCLM_eq_tensorLeftOp, ← tensorLeftCLM_eq_tensorLeftOp,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        tensorLeftCLM_comp, tensorLeftCLM_comp, embLM_coe, embLOp_comp_embLIso]
    rw [hζ_inner, hη_inner, ← inner_sub_right]
    have hsub : tensorLeftOp F2 (deformAut (-t) (embLM Bool x)).1 w₀ -
        tensorLeftOp F2 (embLM Bool x).1 w₀ =
        tensorLeftOp F2 (deformAut (-t) (embLM Bool x) - embLM Bool x).1 w₀ := by
      rw [← tensorLeftCLM_eq_tensorLeftOp, ← tensorLeftCLM_eq_tensorLeftOp,
        ← tensorLeftCLM_eq_tensorLeftOp, ← sub_apply, ← tensorLeftCLM_sub]
      rfl
    rw [hsub]
    calc ‖⟪w₀, tensorLeftOp F2 (deformAut (-t) (embLM Bool x) - embLM Bool x).1 w₀⟫_ℂ‖
        ≤ ‖w₀‖ * ‖tensorLeftOp F2 (deformAut (-t) (embLM Bool x) - embLM Bool x).1 w₀‖ :=
          norm_inner_le_norm _ _
      _ ≤ 2 * (‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
              (groupDelta (1 : Gtilde Bool Bool))‖ +
            Real.sqrt ε') := by
          rw [hw₀_norm]
          exact mul_le_mul hη_le hx_L2 (norm_nonneg _) (by norm_num)
  -- Combine Steps 1–3 with `hx_tr`
  rw [hstate_eq]
  have hsplit : ⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - groupTrace F2 x =
      (⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - ⟪ζ, A ζ⟫_ℂ) +
        (⟪ζ, A ζ⟫_ℂ - ⟪η, tensorLeftOp F2 x.1 η⟫_ℂ) +
        (⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x) := by ring
  rw [hsplit]
  have htri : ‖(⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - ⟪ζ, A ζ⟫_ℂ) +
      (⟪ζ, A ζ⟫_ℂ - ⟪η, tensorLeftOp F2 x.1 η⟫_ℂ) +
      (⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x)‖ ≤
      ‖⟪ζ - ζ_M, A (ζ - ζ_M)⟫_ℂ - ⟪ζ, A ζ⟫_ℂ‖ +
        ‖⟪ζ, A ζ⟫_ℂ - ⟪η, tensorLeftOp F2 x.1 η⟫_ℂ‖ +
        ‖⟪η, tensorLeftOp F2 x.1 η⟫_ℂ - groupTrace F2 x‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma coarseRep_vec_diff_le (t : ℝ) (η : H2x2)
    (uM : groupVonNeumannAlgebra F2) (hu_unit : uM.1 ∈ unitary (H2 →L[ℂ] H2))
    {ε' : ℝ}
    (hweak : ‖tensorLeftOp F2 uM.1 η -
      (tensorLeftOp F2 (rightMulOp uM) *
        tensorRightOp F2 (star uM.1 * rightMulOp uM)) η‖ < ε')
    (hL : ‖tensorLeftOp F2 (embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
      (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε')
    (hR : ‖tensorLeftOp F2 (rightMulOp (embLM Bool uM - deformAut (-t) (embLM Bool uM)))
      (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε') :
    let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU t).toLinearIsometry.toContinuousLinearMap
    let ξ : Hbig :=
      tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
    let v : H2 →L[ℂ] H2 := star uM.1 * rightMulOp uM
    let W : Hbig →L[ℂ] Hbig :=
      tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
        tensorRightOp (F2 × CoarseAnc Bool Bool) v
    ‖coarseRep uM.1 ξ - W ξ‖ ≤
      2 * ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ +
        2 * Real.sqrt ε' + ε' := by
  intro U_t ξ v W
  let w₀ : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 (embLIso Bool Bool) η
  let ζ : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)) η
  let U_neg : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
    (deformU (-t)).toLinearIsometry.toContinuousLinearMap
  have hv_unit : v ∈ unitary (H2 →L[ℂ] H2) :=
    Submonoid.mul_mem _ (Unitary.star_mem hu_unit) (rightMulOp_unitary hu_unit)
  have hπu_ξ : coarseRep uM.1 ξ =
      tensorLeftCLM F2 (coarseProj Bool Bool) (tensorLeftOp F2 (embLM Bool uM).1 ζ) := by
    dsimp only [coarseRep, ξ, ζ]
    have h1 : (tensorLeftCLM F2 (tensorLeftOp (CoarseAnc Bool Bool) uM.1)).comp
          (tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool)))) =
        (tensorLeftCLM F2 (coarseProj Bool Bool)).comp
          ((tensorLeftCLM F2 (embLM Bool uM).1).comp
            (tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)))) := by
      rw [tensorLeftCLM_comp, tensorLeftCLM_comp, tensorLeftCLM_comp]
      congr 1
      rw [embLM_coe, ← ContinuousLinearMap.comp_assoc (tensorLeftOp (CoarseAnc Bool Bool) uM.1),
        ← ContinuousLinearMap.comp_assoc (coarseProj Bool Bool), coarseProj_comp_embLOp]
    simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
      DFunLike.congr_fun h1 η
  have hW_ξ : W ξ =
      tensorLeftCLM F2 (coarseProj Bool Bool)
        (tensorLeftOp F2 (rightMulOp (embLM Bool uM))
          (tensorRightOp (Gtilde Bool Bool) v ζ)) := by
    dsimp only [W, ξ, ζ]
    rw [mul_apply_eq_comp]
    have hcomm_cp := DFunLike.congr_fun
      (tensorLeftCLM_comm_tensorRightOp
        ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) v) η
    have hcomm_U := DFunLike.congr_fun
      (tensorLeftCLM_comm_tensorRightOp (U_t.comp (embLIso Bool Bool)) v) η
    simp only [ContinuousLinearMap.comp_apply] at hcomm_cp hcomm_U
    have h1 : (tensorLeftCLM F2 (coarseRightOp Bool (rightMulOp uM))).comp
          (tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool)))) =
        (tensorLeftCLM F2 (coarseProj Bool Bool)).comp
          ((tensorLeftCLM F2 (rightMulOp (embLM Bool uM))).comp
            (tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)))) := by
      rw [tensorLeftCLM_comp, tensorLeftCLM_comp, tensorLeftCLM_comp]
      congr 1
      rw [← ContinuousLinearMap.comp_assoc (coarseRightOp Bool (rightMulOp uM)),
        ← ContinuousLinearMap.comp_assoc (coarseProj Bool Bool), coarseProj_comp_rightMulOp_embLM]
    rw [← hcomm_cp, ← hcomm_U]
    simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
      DFunLike.congr_fun h1 (tensorRightOp F2 v η)
  have hcp_le : ‖coarseRep uM.1 ξ - W ξ‖ ≤
      ‖tensorLeftOp F2 (embLM Bool uM).1 ζ -
        tensorLeftOp F2 (rightMulOp (embLM Bool uM))
          (tensorRightOp (Gtilde Bool Bool) v ζ)‖ := by
    rw [hπu_ξ, hW_ξ, ← map_sub]
    calc ‖tensorLeftCLM F2 (coarseProj Bool Bool) _‖
        ≤ ‖tensorLeftCLM F2 (coarseProj Bool Bool)‖ * ‖_‖ :=
          (tensorLeftCLM F2 (coarseProj Bool Bool)).le_opNorm _
      _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right
          ((norm_tensorLeftCLM_le (coarseProj Bool Bool)).trans norm_coarseProj_le) (norm_nonneg _)
      _ = _ := one_mul _
  have hUneg_iso : ∀ y : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2,
      ‖tensorLeftCLM F2 U_neg y‖ = ‖y‖ :=
    norm_tensorLeftCLM_of_isometry fun z ↦ (deformU (-t)).norm_map z
  have hUneg_L : tensorLeftCLM F2 U_neg (tensorLeftOp F2 (embLM Bool uM).1 ζ) =
      tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ := by
    dsimp only [ζ, w₀]
    have hclm : U_neg.comp ((embLM Bool uM).1.comp (U_t.comp (embLIso Bool Bool))) =
        (deformAut (-t) (embLM Bool uM)).1.comp (embLIso Bool Bool) := by
      ext1 y
      simp only [U_neg, U_t, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [deformAut_apply_left (-t), ← deformU_symm, (deformU t).symm_apply_apply]
    have h1 : (tensorLeftCLM F2 U_neg).comp
          ((tensorLeftCLM F2 (embLM Bool uM).1).comp
            (tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)))) =
        (tensorLeftCLM F2 (deformAut (-t) (embLM Bool uM)).1).comp
          (tensorLeftCLM F2 (embLIso Bool Bool)) := by
      rw [tensorLeftCLM_comp, tensorLeftCLM_comp, tensorLeftCLM_comp, hclm]
    simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
      DFunLike.congr_fun h1 η
  have hUneg_R :
      tensorLeftCLM F2 U_neg
          (tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v ζ)) =
        tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
          (tensorRightOp (Gtilde Bool Bool) v w₀) := by
    have hcomm1 := DFunLike.congr_fun
      (tensorLeftCLM_comm_tensorRightOp (U_t.comp (embLIso Bool Bool)) v) η
    have hcomm2 := DFunLike.congr_fun
      (tensorLeftCLM_comm_tensorRightOp (embLIso Bool Bool) v) η
    simp only [ContinuousLinearMap.comp_apply] at hcomm1 hcomm2
    dsimp only [ζ, w₀]
    have hclm : U_neg.comp ((rightMulOp (embLM Bool uM)).comp (U_t.comp (embLIso Bool Bool))) =
        (rightMulOp (deformAut (-t) (embLM Bool uM))).comp (embLIso Bool Bool) := by
      ext1 y
      simp only [U_neg, U_t, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [deformU_apply_right (-t), ← deformU_symm, (deformU t).symm_apply_apply]
    have h1 : (tensorLeftCLM F2 U_neg).comp
          ((tensorLeftCLM F2 (rightMulOp (embLM Bool uM))).comp
            (tensorLeftCLM F2 (U_t.comp (embLIso Bool Bool)))) =
        (tensorLeftCLM F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))).comp
          (tensorLeftCLM F2 (embLIso Bool Bool)) := by
      rw [tensorLeftCLM_comp, tensorLeftCLM_comp, tensorLeftCLM_comp, hclm]
    rw [← hcomm1, ← hcomm2]
    simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
      DFunLike.congr_fun h1 (tensorRightOp F2 v η)
  have hUneg_diff :
      ‖tensorLeftOp F2 (embLM Bool uM).1 ζ -
        tensorLeftOp F2 (rightMulOp (embLM Bool uM)) (tensorRightOp (Gtilde Bool Bool) v ζ)‖ =
      ‖tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
        tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
          (tensorRightOp (Gtilde Bool Bool) v w₀)‖ := by
    rw [← hUneg_iso, map_sub, hUneg_L, hUneg_R]
  let z_u : groupVonNeumannAlgebra (Gtilde Bool Bool) :=
    embLM Bool uM - deformAut (-t) (embLM Bool uM)
  have hterm1 :
      ‖tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
        tensorLeftOp F2 (embLM Bool uM).1 w₀‖ ≤
      ‖z_u.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε' := by
    have heq : tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
        tensorLeftOp F2 (embLM Bool uM).1 w₀ = -(tensorLeftOp F2 z_u.1 w₀) := by
      rw [← tensorLeftCLM_eq_tensorLeftOp, ← tensorLeftCLM_eq_tensorLeftOp,
        ← tensorLeftCLM_eq_tensorLeftOp, ← neg_sub, ← sub_apply, ← tensorLeftCLM_sub]
      rfl
    rw [heq, norm_neg]
    exact hL
  have hterm2 :
      ‖tensorLeftOp F2 (embLM Bool uM).1 w₀ -
        tensorLeftOp F2 (rightMulOp (embLM Bool uM))
          (tensorRightOp (Gtilde Bool Bool) v w₀)‖ < ε' := by
    have h1 : tensorLeftOp F2 (embLM Bool uM).1 w₀ =
        tensorLeftCLM F2 (embLIso Bool Bool) (tensorLeftOp F2 uM.1 η) := by
      dsimp only [w₀]
      rw [← tensorLeftCLM_eq_tensorLeftOp, ← tensorLeftCLM_eq_tensorLeftOp,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
        tensorLeftCLM_comp, tensorLeftCLM_comp, embLM_coe, embLOp_comp_embLIso]
    have h2 : tensorLeftOp F2 (rightMulOp (embLM Bool uM))
          (tensorRightOp (Gtilde Bool Bool) v w₀) =
        tensorLeftCLM F2 (embLIso Bool Bool)
          ((tensorLeftOp F2 (rightMulOp uM) * tensorRightOp F2 v) η) := by
      dsimp only [w₀]
      have hcomm :=
        DFunLike.congr_fun (tensorLeftCLM_comm_tensorRightOp (embLIso Bool Bool) v) η
      simp only [ContinuousLinearMap.comp_apply] at hcomm
      have hop :
          (tensorLeftCLM F2 (rightMulOp (embLM Bool uM))).comp
              (tensorLeftCLM F2 (embLIso Bool Bool)) =
            (tensorLeftCLM F2 (embLIso Bool Bool)).comp (tensorLeftCLM F2 (rightMulOp uM)) := by
        rw [tensorLeftCLM_comp, tensorLeftCLM_comp, rightMulOp_embLM_comp_embLIso]
      rw [← hcomm, mul_apply_eq_comp]
      simpa [ContinuousLinearMap.comp_apply, tensorLeftCLM_eq_tensorLeftOp] using
        DFunLike.congr_fun hop (tensorRightOp F2 v η)
    rw [h1, h2, ← map_sub, norm_tensorLeftCLM_of_isometry norm_embLIso_apply]
    exact hweak
  have hterm3 :
      ‖tensorLeftOp F2 (rightMulOp (embLM Bool uM)) (tensorRightOp (Gtilde Bool Bool) v w₀) -
        tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
          (tensorRightOp (Gtilde Bool Bool) v w₀)‖ ≤
      ‖z_u.1 (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε' := by
    have heq :
        tensorLeftOp F2 (rightMulOp (embLM Bool uM)) (tensorRightOp (Gtilde Bool Bool) v w₀) -
          tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
            (tensorRightOp (Gtilde Bool Bool) v w₀) =
          tensorRightOp (Gtilde Bool Bool) v (tensorLeftOp F2 (rightMulOp z_u) w₀) := by
      rw [← tensorLeftCLM_eq_tensorLeftOp, ← tensorLeftCLM_eq_tensorLeftOp,
        ← sub_apply, ← tensorLeftCLM_sub, ← rightMulOp_sub, tensorLeftCLM_eq_tensorLeftOp,
        ← mul_apply_eq_comp, tensorLeftOp_comm_tensorRightOp, mul_apply_eq_comp]
    rw [heq, norm_unitary_apply (tensorRightOp_unitary (Gtilde Bool Bool) hv_unit)]
    exact hR
  have hsplit :
      tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
        tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
          (tensorRightOp (Gtilde Bool Bool) v w₀) =
      (tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
          tensorLeftOp F2 (embLM Bool uM).1 w₀) +
        (tensorLeftOp F2 (embLM Bool uM).1 w₀ -
          tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀)) +
        (tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀) -
          tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
            (tensorRightOp (Gtilde Bool Bool) v w₀)) := by abel
  rw [hUneg_diff, hsplit] at hcp_le
  have htri :
      ‖(tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
          tensorLeftOp F2 (embLM Bool uM).1 w₀) +
        (tensorLeftOp F2 (embLM Bool uM).1 w₀ -
          tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀)) +
        (tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀) -
          tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
            (tensorRightOp (Gtilde Bool Bool) v w₀))‖ ≤
      ‖tensorLeftOp F2 (deformAut (-t) (embLM Bool uM)).1 w₀ -
          tensorLeftOp F2 (embLM Bool uM).1 w₀‖ +
        ‖tensorLeftOp F2 (embLM Bool uM).1 w₀ -
          tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀)‖ +
        ‖tensorLeftOp F2 (rightMulOp (embLM Bool uM))
            (tensorRightOp (Gtilde Bool Bool) v w₀) -
          tensorLeftOp F2 (rightMulOp (deformAut (-t) (embLM Bool uM)))
            (tensorRightOp (Gtilde Bool Bool) v w₀)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

private lemma coarseState_normalizer_estimate (t : ℝ) (η : H2x2)
    (uM : groupVonNeumannAlgebra F2) (hu_unit : uM.1 ∈ unitary (H2 →L[ℂ] H2))
    {ε' : ℝ} (hη2 : ‖η‖ ^ 2 ≤ 2)
    (hweak : ‖tensorLeftOp F2 uM.1 η -
      (tensorLeftOp F2 (rightMulOp uM) *
        tensorRightOp F2 (star uM.1 * rightMulOp uM)) η‖ < ε')
    (hL : ‖tensorLeftOp F2 (embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
      (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε')
    (hR : ‖tensorLeftOp F2 (rightMulOp (embLM Bool uM - deformAut (-t) (embLM Bool uM)))
      (tensorLeftCLM F2 (embLIso Bool Bool) η)‖ ≤
      ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ + Real.sqrt ε')
    (T : H2 →L[ℂ] H2) :
    let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
      (deformU t).toLinearIsometry.toContinuousLinearMap
    let ξ : Hbig :=
      tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
    ‖coarseState ξ (star uM.1 * T * uM.1) - coarseState ξ T‖ ≤
      4 * ‖T‖ * (2 * ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
        (groupDelta (1 : Gtilde Bool Bool))‖ +
        2 * Real.sqrt ε' + ε') := by
  intro U_t ξ
  let v : H2 →L[ℂ] H2 := star uM.1 * rightMulOp uM
  have hv_unit : v ∈ unitary (H2 →L[ℂ] H2) :=
    Submonoid.mul_mem _ (Unitary.star_mem hu_unit) (rightMulOp_unitary hu_unit)
  let W : Hbig →L[ℂ] Hbig :=
    tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
      tensorRightOp (F2 × CoarseAnc Bool Bool) v
  have hW_unit : W ∈ unitary (Hbig →L[ℂ] Hbig) :=
    Submonoid.mul_mem _
      (tensorLeftOp_unitary (coarseRightOp_unitary (rightMulOp_unitary hu_unit)))
      (tensorRightOp_unitary (F2 × CoarseAnc Bool Bool) hv_unit)
  have hW_comm : W * coarseRep T = coarseRep T * W := by
    dsimp only [W, coarseRep]
    calc (tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
            tensorRightOp (F2 × CoarseAnc Bool Bool) v) *
          tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T)
        = tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
            (tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T) *
              tensorRightOp (F2 × CoarseAnc Bool Bool) v) := by
          rw [mul_assoc, ← tensorLeftOp_comm_tensorRightOp]
      _ = (tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
            tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T)) *
            tensorRightOp (F2 × CoarseAnc Bool Bool) v := by
          rw [mul_assoc]
      _ = (tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T) *
            tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM))) *
            tensorRightOp (F2 × CoarseAnc Bool Bool) v := by
          rw [← tensorLeftOp_mul, coarseRightOp_comm_tensorLeftOp, tensorLeftOp_mul]
      _ = tensorLeftOp F2 (tensorLeftOp (CoarseAnc Bool Bool) T) *
            (tensorLeftOp F2 (coarseRightOp Bool (rightMulOp uM)) *
              tensorRightOp (F2 × CoarseAnc Bool Bool) v) := by
          rw [mul_assoc]
  have hπu_unit : coarseRep uM.1 ∈ unitary (Hbig →L[ℂ] Hbig) :=
    tensorLeftOp_unitary (tensorLeftOp_unitary hu_unit)
  have hstate_u : coarseState ξ (star uM.1 * T * uM.1) =
      ⟪coarseRep uM.1 ξ, coarseRep T (coarseRep uM.1 ξ)⟫_ℂ := by
    change ⟪ξ, coarseRep (star uM.1 * T * uM.1) ξ⟫_ℂ = _
    rw [coarseRep_mul, coarseRep_mul, coarseRep_star, mul_assoc, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      mul_apply_eq_comp]
  have hstate_W : coarseState ξ T = ⟪W ξ, coarseRep T (W ξ)⟫_ℂ := by
    change ⟪ξ, coarseRep T ξ⟫_ℂ = ⟪W ξ, coarseRep T (W ξ)⟫_ℂ
    symm
    have hstep : coarseRep T (W ξ) = W (coarseRep T ξ) := by
      have h := DFunLike.congr_fun hW_comm.symm ξ
      simpa [mul_apply_eq_comp] using h
    rw [hstep, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, (Unitary.mem_iff.mp hW_unit).1, one_apply_eq_self]
  have hξ_le : ‖ξ‖ ≤ 2 := by
    let ζ_M : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
      tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
    have hsum : ‖ξ‖ ^ 2 + ‖ζ_M‖ ^ 2 = ‖η‖ ^ 2 := norm_sq_xi_add_zetaM t η
    have hsq : ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [sq_nonneg ‖ζ_M‖]
    nlinarith [norm_nonneg ξ]
  have hdiff_state : ‖coarseState ξ (star uM.1 * T * uM.1) - coarseState ξ T‖ ≤
      4 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := by
    rw [hstate_u, hstate_W]
    have halg : ⟪coarseRep uM.1 ξ, coarseRep T (coarseRep uM.1 ξ)⟫_ℂ -
        ⟪W ξ, coarseRep T (W ξ)⟫_ℂ =
        ⟪coarseRep uM.1 ξ - W ξ, coarseRep T (coarseRep uM.1 ξ)⟫_ℂ +
          ⟪W ξ, coarseRep T (coarseRep uM.1 ξ - W ξ)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [halg]
    have ht1 : ‖⟪coarseRep uM.1 ξ - W ξ, coarseRep T (coarseRep uM.1 ξ)⟫_ℂ‖ ≤
        2 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := by
      calc ‖⟪coarseRep uM.1 ξ - W ξ, coarseRep T (coarseRep uM.1 ξ)⟫_ℂ‖
          ≤ ‖coarseRep uM.1 ξ - W ξ‖ * ‖coarseRep T (coarseRep uM.1 ξ)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖coarseRep uM.1 ξ - W ξ‖ * (‖coarseRep T‖ * ‖coarseRep uM.1 ξ‖) :=
            mul_le_mul_of_nonneg_left ((coarseRep T).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖coarseRep uM.1 ξ - W ξ‖ * (‖T‖ * 2) := by
            rw [norm_unitary_apply hπu_unit]
            gcongr; exact norm_coarseRep_le T
        _ = 2 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := by ring
    have ht2 : ‖⟪W ξ, coarseRep T (coarseRep uM.1 ξ - W ξ)⟫_ℂ‖ ≤
        2 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := by
      calc ‖⟪W ξ, coarseRep T (coarseRep uM.1 ξ - W ξ)⟫_ℂ‖
          ≤ ‖W ξ‖ * ‖coarseRep T (coarseRep uM.1 ξ - W ξ)‖ := norm_inner_le_norm _ _
        _ ≤ ‖W ξ‖ * (‖coarseRep T‖ * ‖coarseRep uM.1 ξ - W ξ‖) :=
            mul_le_mul_of_nonneg_left ((coarseRep T).le_opNorm _) (norm_nonneg _)
        _ ≤ 2 * (‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖) := by
            rw [norm_unitary_apply hW_unit]
            gcongr; exact norm_coarseRep_le T
        _ = 2 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hvec_bound := coarseRep_vec_diff_le t η uM hu_unit hweak hL hR
  calc ‖coarseState ξ (star uM.1 * T * uM.1) - coarseState ξ T‖
      ≤ 4 * ‖T‖ * ‖coarseRep uM.1 ξ - W ξ‖ := hdiff_state
    _ ≤ 4 * ‖T‖ *
          (2 * ‖(embLM Bool uM - deformAut (-t) (embLM Bool uM)).1
              (groupDelta (1 : Gtilde Bool Bool))‖ +
            2 * Real.sqrt ε' + ε') :=
        mul_le_mul_of_nonneg_left hvec_bound (by positivity)

/-! ### Step B: Finite-Stage States and Double Ultrafilter Limit -/

private lemma exists_finite_coarse_state
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    (hQdiff : StarProjection.IsDiffuse Q) (hQinj : Q.IsInjective)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (FM : Finset (groupVonNeumannAlgebra F2))
    (FN : Finset {u : H2 →L[ℂ] H2 // u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ,
      (∀ T, 0 ≤ T → 0 ≤ φ T) ∧
      (∀ T, ‖φ T‖ ≤ 2 * ‖T‖) ∧
      ‖φ 1 - 1‖ ≤ 2 * δ ∧
      (∀ x ∈ FM, ‖φ x.1 - groupTrace F2 x‖ ≤
        2 * ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
          (groupDelta (1 : Gtilde Bool Bool))‖ +
          (4 * ‖x.1‖ + 3) * δ) ∧
      (∀ u ∈ FN, ∀ T : H2 →L[ℂ] H2,
        ‖φ (star u.1 * T * u.1) - φ T‖ ≤
          8 * ‖T‖ *
            ‖(embLM Bool ⟨u.1, u.2.1⟩ - deformAut (-t) (embLM Bool ⟨u.1, u.2.1⟩)).1
              (groupDelta (1 : Gtilde Bool Bool))‖ +
          12 * ‖T‖ * δ) := by
  classical
  obtain ⟨uSeq, hu_props, hu_orth⟩ := exists_orthonormal_unitary_seq_of_isDiffuse hQM hQdiff
  have hu_sa : ∀ k, star (uSeq k) = uSeq k := fun k ↦ (hu_props k).1
  have hu_sq : ∀ k, uSeq k * uSeq k = 1 := fun k ↦ (hu_props k).2
  obtain ⟨m, ε₀, hm_pos, hε₀_pos, htail⟩ :=
    exists_deform_tail_params hQM hu_sa hu_sq hu_orth ht0 ht1 (sq_pos_of_pos hδ0)
  choose s_of _hs_pos hs_L2 hs_R using fun
      u : {u : H2 →L[ℂ] H2 // u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q} ↦
    exists_sqrt_rightMulOp_embLIso_eq
      (embLM Bool ⟨u.1, u.2.1⟩ - deformAut (-t) (embLM Bool ⟨u.1, u.2.1⟩))
  let FM_x : Finset (groupVonNeumannAlgebra F2) :=
    FM.image fun x ↦ condExpToM (star (deformAut (-t) (embLM Bool x) - embLM Bool x) *
      (deformAut (-t) (embLM Bool x) - embLM Bool x))
  let FM_uL : Finset (groupVonNeumannAlgebra F2) :=
    FN.image fun u ↦ condExpToM
      (star (embLM Bool ⟨u.1, u.2.1⟩ - deformAut (-t) (embLM Bool ⟨u.1, u.2.1⟩)) *
        (embLM Bool ⟨u.1, u.2.1⟩ - deformAut (-t) (embLM Bool ⟨u.1, u.2.1⟩)))
  let FM_uR : Finset (groupVonNeumannAlgebra F2) :=
    FN.image fun u ↦ s_of u * star (s_of u)
  let FM' : Finset (groupVonNeumannAlgebra F2) :=
    insert (1 : groupVonNeumannAlgebra F2) (FM ∪ FM_x ∪ FM_uL ∪ FM_uR)
  let FQ : Finset Q := (Finset.range m).image uSeq
  have hFQ : ∀ q ∈ FQ, q.1 ∈ unitary (H2 →L[ℂ] H2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    rw [Unitary.mem_iff]
    have h1 : (uSeq k).1 * (uSeq k).1 = 1 := congrArg Subtype.val (hu_sq k)
    have h2 : star (uSeq k).1 = (uSeq k).1 := congrArg Subtype.val (hu_sa k)
    exact ⟨by rw [h2, h1], by rw [h2, h1]⟩
  let FN_ops : Finset (H2 →L[ℂ] H2) := FN.image Subtype.val
  have hFN_ops : ∀ u ∈ FN_ops, u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u', _, rfl⟩
    exact u'.2
  let ε' : ℝ := min ε₀ (min (δ / 4) (δ ^ 2 / 4))
  have hε'_pos : 0 < ε' := lt_min hε₀_pos (lt_min (by positivity) (by positivity))
  have hε'_le_ε₀ : ε' ≤ ε₀ := min_le_left _ _
  have hε'_le_d : ε' ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε'_le_d2 : ε' ≤ δ ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_ε' : Real.sqrt ε' ≤ δ / 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ δ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  obtain ⟨η, hη2, hη_M, hη_Q, hη_N, hη_R⟩ :=
    exists_weaklyCompact_approx hQM hQinj FM' FQ hFQ FN_ops hFN_ops hε'_pos
  let U_t : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
    (deformU t).toLinearIsometry.toContinuousLinearMap
  let ζ_M : lp (fun _ : Gtilde Bool Bool × F2 ↦ ℂ) 2 :=
    tensorLeftCLM F2 ((embLProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
  let ξ : Hbig :=
    tensorLeftCLM F2 ((coarseProj Bool Bool).comp (U_t.comp (embLIso Bool Bool))) η
  have hζM_sq : ‖ζ_M‖ ^ 2 < δ ^ 2 := by
    refine htail η hη2 fun k hk ↦ ?_
    have hmem : uSeq k ∈ FQ := Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    exact (le_of_lt (hη_Q (uSeq k) hmem)).trans hε'_le_ε₀
  have hζM_lt : ‖ζ_M‖ < δ := by nlinarith [norm_nonneg ζ_M]
  have hξ_sq_eq : ‖ξ‖ ^ 2 + ‖ζ_M‖ ^ 2 = ‖η‖ ^ 2 := norm_sq_xi_add_zetaM t η
  have hξ_sq_le : ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [sq_nonneg ‖ζ_M‖]
  refine ⟨coarseState ξ, fun T hT ↦ coarseState_nonneg ξ hT, fun T ↦ ?_, ?_, ?_, ?_⟩
  · calc ‖coarseState ξ T‖ ≤ ‖ξ‖ ^ 2 * ‖T‖ := coarseState_norm_le ξ T
      _ ≤ 2 * ‖T‖ := mul_le_mul_of_nonneg_right hξ_sq_le (norm_nonneg T)
  · have h1_mem : (1 : groupVonNeumannAlgebra F2) ∈ FM' := Finset.mem_insert_self _ _
    have h1_approx := hη_M 1 h1_mem
    have hη_inner : ⟪η, tensorLeftOp F2 (1 : groupVonNeumannAlgebra F2).1 η⟫_ℂ =
        ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪η, tensorLeftOp F2 (1 : H2 →L[ℂ] H2) η⟫_ℂ = _
      rw [tensorLeftOp_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    have htr1 : groupTrace F2 1 = 1 := (isTracialState_groupTrace F2).map_one
    rw [hη_inner, htr1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h1_approx
    have hφ1 : coarseState ξ 1 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪ξ, coarseRep 1 ξ⟫_ℂ = _
      rw [coarseRep_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    rw [hφ1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hd2 : δ ^ 2 ≤ δ := by nlinarith
    rw [abs_lt] at h1_approx
    rw [abs_le]
    constructor <;> linarith [sq_nonneg ‖ζ_M‖]
  · intro x hx
    have hx_mem : x ∈ FM' := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    have hx_ce_mem :
        condExpToM (star (deformAut (-t) (embLM Bool x) - embLM Bool x) *
          (deformAut (-t) (embLM Bool x) - embLM Bool x)) ∈ FM' :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))))
    have hx_L2 := norm_tensorLeft_embLIso_left_le η (deformAut (-t) (embLM Bool x) - embLM Bool x)
      (le_of_lt hε'_pos) (hη_M _ hx_ce_mem)
    have hest := coarseState_trace_estimate t η x (le_of_lt hδ0) (le_of_lt hε'_pos) hη2
      hζM_lt (hη_M x hx_mem) hx_L2
    linarith
  · intro u hu T
    let uM : groupVonNeumannAlgebra F2 := ⟨u.1, u.2.1⟩
    let z_u : groupVonNeumannAlgebra (Gtilde Bool Bool) :=
      embLM Bool uM - deformAut (-t) (embLM Bool uM)
    have hu_ops : u.1 ∈ FN_ops := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    have hu_weak := hη_N u.1 hu_ops
    have hu_L_mem : condExpToM (star z_u * z_u) ∈ FM' :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)))
    have hu_R_mem : s_of u * star (s_of u) ∈ FM' :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
    have hu_L := norm_tensorLeft_embLIso_left_le η z_u (le_of_lt hε'_pos) (hη_M _ hu_L_mem)
    have hu_R := norm_tensorLeft_embLIso_right_le η z_u (s_of u)
      (hs_L2 u) (hs_R u) (hη_R (s_of u)) (le_of_lt hε'_pos) (hη_M _ hu_R_mem)
    have hest := coarseState_normalizer_estimate t η uM u.2.2.1 hη2 hu_weak hu_L hu_R T
    have hnormT : 0 ≤ ‖T‖ := norm_nonneg T
    nlinarith

private lemma exists_deform_state
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    (hQdiff : StarProjection.IsDiffuse Q) (hQinj : Q.IsInjective)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    ∃ ω : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ,
      (∀ T, 0 ≤ T → 0 ≤ ω T) ∧
      (∀ T, ‖ω T‖ ≤ 2 * ‖T‖) ∧
      ω 1 = 1 ∧
      (∀ x : groupVonNeumannAlgebra F2,
        ‖ω x.1 - groupTrace F2 x‖ ≤
          2 * ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
            (groupDelta (1 : Gtilde Bool Bool))‖) ∧
      (∀ u, (hu : u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q) →
        ∀ T : H2 →L[ℂ] H2,
          ‖ω (star u * T * u) - ω T‖ ≤
            8 * ‖T‖ *
              ‖(embLM Bool ⟨u, hu.1⟩ - deformAut (-t) (embLM Bool ⟨u, hu.1⟩)).1
                (groupDelta (1 : Gtilde Bool Bool))‖) := by
  classical
  let NSub := {u : H2 →L[ℂ] H2 // u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q}
  let ι := Finset (groupVonNeumannAlgebra F2) × Finset NSub × ℕ
  have hchoose : ∀ i : ι,
      ∃ φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ,
        (∀ T, 0 ≤ T → 0 ≤ φ T) ∧
        (∀ T, ‖φ T‖ ≤ 2 * ‖T‖) ∧
        ‖φ 1 - 1‖ ≤ 2 * (1 / ((i.2.2 : ℝ) + 1)) ∧
        (∀ x ∈ i.1, ‖φ x.1 - groupTrace F2 x‖ ≤
          2 * ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1
            (groupDelta (1 : Gtilde Bool Bool))‖ +
            (4 * ‖x.1‖ + 3) * (1 / ((i.2.2 : ℝ) + 1))) ∧
        (∀ u ∈ i.2.1, ∀ T : H2 →L[ℂ] H2,
          ‖φ (star u.1 * T * u.1) - φ T‖ ≤
            8 * ‖T‖ *
              ‖(embLM Bool ⟨u.1, u.2.1⟩ - deformAut (-t) (embLM Bool ⟨u.1, u.2.1⟩)).1
                (groupDelta (1 : Gtilde Bool Bool))‖ +
            12 * ‖T‖ * (1 / ((i.2.2 : ℝ) + 1))) := fun i ↦ by
    have hδ0 : (0 : ℝ) < 1 / ((i.2.2 : ℝ) + 1) := by positivity
    have hδ1 : (1 : ℝ) / ((i.2.2 : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i.2.2]
    exact exists_finite_coarse_state hQM hQdiff hQinj ht0 ht1 i.1 i.2.1 hδ0 hδ1
  choose φ hφ_pos hφ_bd hφ_one hφ_tr hφ_norm using hchoose
  obtain ⟨U, ω, hUF, hU_tend, hω_pos, hω_bd⟩ :=
    exists_ultrafilter_limit_state (Filter.atTop : Filter ι) φ (by norm_num : (0 : ℝ) ≤ 2)
      hφ_pos hφ_bd
  refine ⟨ω, hω_pos, hω_bd, ?_, ?_, ?_⟩
  · -- `ω 1 = 1`
    have hnorm0 : ‖ω 1 - 1‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun r hr ↦ ?_
      rw [zero_add]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
      have hev : ∀ᶠ i : ι in U, ‖φ i 1 - 1‖ ≤ r := by
        refine hUF (Filter.eventually_atTop.mpr ⟨(∅, ∅, N), fun i hi ↦ ?_⟩)
        have hN_le : (N : ℝ) ≤ (i.2.2 : ℝ) := Nat.cast_le.mpr hi.2.2
        have h1 : 2 / r < (i.2.2 : ℝ) + 1 := by linarith
        have h2 : 2 * (1 / ((i.2.2 : ℝ) + 1)) ≤ r := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          have h3 := (div_lt_iff₀ hr).mp h1
          linarith
        exact (hφ_one i).trans h2
      exact le_of_tendsto ((hU_tend 1).sub_const 1).norm hev
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  · -- Trace defect
    intro x
    let M : ℝ :=
      2 * ‖(deformAut (-t) (embLM Bool x) - embLM Bool x).1 (groupDelta (1 : Gtilde Bool Bool))‖
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 * ‖x.1‖ + 3) / r)
    have hev : ∀ᶠ i : ι in U, ‖φ i x.1 - groupTrace F2 x‖ ≤ M + r := by
      refine hUF (Filter.eventually_atTop.mpr ⟨({x}, ∅, N), fun i hi ↦ ?_⟩)
      have hx_in : x ∈ i.1 := hi.1 (Finset.mem_singleton_self x)
      have hN_le : (N : ℝ) ≤ (i.2.2 : ℝ) := Nat.cast_le.mpr hi.2.2
      have h1 : (4 * ‖x.1‖ + 3) / r < (i.2.2 : ℝ) + 1 := by linarith
      have h2 : (4 * ‖x.1‖ + 3) * (1 / ((i.2.2 : ℝ) + 1)) ≤ r := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hr).mp h1
        linarith
      exact (hφ_tr i x hx_in).trans (by linarith)
    exact le_of_tendsto ((hU_tend x.1).sub_const (groupTrace F2 x)).norm hev
  · -- Normalizer defect
    intro u hu T
    let uSub : NSub := ⟨u, hu⟩
    let M : ℝ := 8 * ‖T‖ *
      ‖(embLM Bool ⟨u, hu.1⟩ - deformAut (-t) (embLM Bool ⟨u, hu.1⟩)).1
        (groupDelta (1 : Gtilde Bool Bool))‖
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((12 * ‖T‖ + 1) / r)
    have hev : ∀ᶠ i : ι in U, ‖φ i (star u * T * u) - φ i T‖ ≤ M + r := by
      refine hUF (Filter.eventually_atTop.mpr ⟨(∅, {uSub}, N), fun i hi ↦ ?_⟩)
      have hu_in : uSub ∈ i.2.1 := hi.2.1 (Finset.mem_singleton_self uSub)
      have hN_le : (N : ℝ) ≤ (i.2.2 : ℝ) := Nat.cast_le.mpr hi.2.2
      have h1 : (12 * ‖T‖ + 1) / r < (i.2.2 : ℝ) + 1 := by linarith
      have h2 : 12 * ‖T‖ * (1 / ((i.2.2 : ℝ) + 1)) ≤ r := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hr).mp h1
        have h4 : 12 * ‖T‖ ≤ 12 * ‖T‖ + 1 := by linarith
        linarith
      exact (hφ_norm i uSub hu_in T).trans (by linarith)
    exact le_of_tendsto ((hU_tend (star u * T * u)).sub (hU_tend T)).norm hev

private lemma exists_normalizer_centralState
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2)
    (hQdiff : StarProjection.IsDiffuse Q) (hQinj : Q.IsInjective) :
    ∃ Φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ,
      (∀ T, 0 ≤ T → 0 ≤ Φ T) ∧
      Φ 1 = 1 ∧
      (∀ x : groupVonNeumannAlgebra F2, Φ x.1 = groupTrace F2 x) ∧
      (∀ u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q, ∀ T : H2 →L[ℂ] H2,
        Φ (u * T) = Φ (T * u)) := by
  let tseq : ℕ → ℝ := fun k ↦ 1 / (4 * ((k : ℝ) + 1))
  have ht0 : ∀ k, 0 < tseq k := fun k ↦ by dsimp only [tseq]; positivity
  have ht1 : ∀ k, tseq k ≤ 1 / 4 := fun k ↦ by
    dsimp only [tseq]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  choose ω hω_pos hω_bd hω_one hω_tr hω_norm using
    fun k ↦ exists_deform_state hQM hQdiff hQinj (ht0 k) (ht1 k)
  obtain ⟨U, Φ, hUF, hU_tend, hΦ_pos, _⟩ :=
    exists_ultrafilter_limit_state (Filter.atTop : Filter ℕ) ω (by norm_num : (0 : ℝ) ≤ 2)
      hω_pos hω_bd
  refine ⟨Φ, hΦ_pos, ?_, ?_, ?_⟩
  · have h1 := hU_tend 1
    have hconst : (fun k ↦ ω k 1) = fun _ ↦ (1 : ℂ) := funext hω_one
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · intro x
    have h0 : ‖Φ x.1 - groupTrace F2 x‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun r hr ↦ ?_
      rw [zero_add]
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        deformAut_L2_tendsto_zero (embLM Bool x) (by positivity : 0 < r / 2)
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (4 * δ))
      have hev : ∀ᶠ k : ℕ in U, ‖ω k x.1 - groupTrace F2 x‖ ≤ r := by
        refine hUF (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
        have ht_lt : |-(tseq k)| < δ := by
          rw [abs_neg, abs_of_pos (ht0 k)]
          dsimp only [tseq]
          rw [div_lt_iff₀ (by positivity)]
          have hk_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp hK
          nlinarith
        have hlt := hδ (-(tseq k)) ht_lt
        exact (hω_tr k x).trans (by linarith)
      exact le_of_tendsto ((hU_tend x.1).sub_const (groupTrace F2 x)).norm hev
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  · intro u hu T
    have hconj : Φ (star u * (u * T) * u) = Φ (u * T) := by
      have h0 : ‖Φ (star u * (u * T) * u) - Φ (u * T)‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun r hr ↦ ?_
        rw [zero_add]
        let uM : groupVonNeumannAlgebra F2 := ⟨u, hu.1⟩
        let M_T : ℝ := 8 * ‖u * T‖ + 1
        have hMT_pos : 0 < M_T := by positivity
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          deformAut_L2_tendsto_zero (embLM Bool uM) (div_pos hr hMT_pos)
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / (4 * δ))
        have hev : ∀ᶠ k : ℕ in U, ‖ω k (star u * (u * T) * u) - ω k (u * T)‖ ≤ r := by
          refine hUF (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
          have ht_lt : |-(tseq k)| < δ := by
            rw [abs_neg, abs_of_pos (ht0 k)]
            dsimp only [tseq]
            rw [div_lt_iff₀ (by positivity)]
            have hk_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * δ)).mp hK
            nlinarith
          have hlt := hδ (-(tseq k)) ht_lt
          have hflip :
              ‖(embLM Bool uM - deformAut (-(tseq k)) (embLM Bool uM)).1
                (groupDelta (1 : Gtilde Bool Bool))‖ =
              ‖(deformAut (-(tseq k)) (embLM Bool uM) - embLM Bool uM).1
                (groupDelta (1 : Gtilde Bool Bool))‖ := by
            have h1 :
                (embLM Bool uM - deformAut (-(tseq k)) (embLM Bool uM)).1
                    (groupDelta (1 : Gtilde Bool Bool)) =
                  -((deformAut (-(tseq k)) (embLM Bool uM) - embLM Bool uM).1
                    (groupDelta (1 : Gtilde Bool Bool))) := by
              change ((embLM Bool uM).1 - (deformAut (-(tseq k)) (embLM Bool uM)).1)
                  (groupDelta (1 : Gtilde Bool Bool)) =
                -(((deformAut (-(tseq k)) (embLM Bool uM)).1 - (embLM Bool uM).1)
                  (groupDelta (1 : Gtilde Bool Bool)))
              rw [sub_apply, sub_apply, neg_sub]
            rw [h1, norm_neg]
          have hbd := hω_norm k u hu (u * T)
          rw [hflip] at hbd
          have hmul : 8 * ‖u * T‖ * (r / M_T) ≤ r := by
            rw [mul_div_assoc', div_le_iff₀ hMT_pos]
            nlinarith
          have hstep : 8 * ‖u * T‖ *
              ‖(deformAut (-(tseq k)) (embLM Bool uM) - embLM Bool uM).1
                (groupDelta (1 : Gtilde Bool Bool))‖ ≤
              8 * ‖u * T‖ * (r / M_T) :=
            mul_le_mul_of_nonneg_left (le_of_lt hlt) (by positivity)
          exact hbd.trans (hstep.trans hmul)
        exact le_of_tendsto ((hU_tend (star u * (u * T) * u)).sub (hU_tend (u * T))).norm hev
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hsimp : star u * (u * T) * u = T * u := by
      rw [← mul_assoc (star u) u T, (Unitary.mem_iff.mp hu.2.1).1, one_mul]
    rw [hsimp] at hconj
    exact hconj.symm

/-! ### Step C: Upgrade Centrality to `normalizerVonNeumannAlgebra` via Kaplansky Density -/

private lemma central_of_mem_normalizerVonNeumannAlgebra
    {Q : VonNeumannAlgebra H2}
    {Φ : (H2 →L[ℂ] H2) →ₗ[ℂ] ℂ}
    (hΦ_pos : ∀ T, 0 ≤ T → 0 ≤ Φ T)
    (hΦ_tr : ∀ x : groupVonNeumannAlgebra F2, Φ x.1 = groupTrace F2 x)
    (hΦ_norm : ∀ u ∈ unitaryNormalizer (groupVonNeumannAlgebra F2) Q, ∀ T : H2 →L[ℂ] H2,
      Φ (u * T) = Φ (T * u)) :
    ∀ a ∈ normalizerVonNeumannAlgebra (groupVonNeumannAlgebra F2) Q,
      ∀ T : H2 →L[ℂ] H2, Φ (a * T) = Φ (T * a) := by
  let M := groupVonNeumannAlgebra F2
  let Csub : StarSubalgebra ℂ (H2 →L[ℂ] H2) :=
    { carrier := {a | ∀ T : H2 →L[ℂ] H2, Φ (a * T) = Φ (T * a)}
      mul_mem' := fun {a b} ha hb T ↦ by
        rw [mul_assoc, ha, mul_assoc, hb, mul_assoc]
      one_mem' := fun T ↦ by rw [one_mul, mul_one]
      add_mem' := fun {a b} ha hb T ↦ by
        rw [add_mul, mul_add, map_add, map_add, ha T, hb T]
      zero_mem' := fun T ↦ by rw [zero_mul, mul_zero]
      algebraMap_mem' := fun c T ↦ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      star_mem' := fun {a} ha T ↦ by
        have h1 := posLinear_conj_symm hΦ_pos T a
        rw [← ha (star T)] at h1
        have h2 := posLinear_conj_symm hΦ_pos (star a) (star T)
        rw [star_star, star_star] at h2
        rw [h1, ← h2] }
  let S : StarSubalgebra ℂ (H2 →L[ℂ] H2) := StarAlgebra.adjoin ℂ (unitaryNormalizer M Q)
  have hS_le_C : S ≤ Csub := StarAlgebra.adjoin_le hΦ_norm
  have hS_le_M : S ≤ M.toStarSubalgebra :=
    StarAlgebra.adjoin_le fun u hu ↦ hu.1
  have hN_le_bic : (normalizerVonNeumannAlgebra M Q : Set (H2 →L[ℂ] H2)) ⊆
      (S : Set (H2 →L[ℂ] H2)).centralizer.centralizer := by
    intro a ha
    have hcomm_sub : (S : Set (H2 →L[ℂ] H2)).centralizer ⊆
        ((normalizerVonNeumannAlgebra M Q).commutant : Set (H2 →L[ℂ] H2)) := by
      intro X hX
      rw [SetLike.mem_coe, normalizerVonNeumannAlgebra_def, ← SetLike.mem_coe,
        coe_commutant_adjoin]
      rintro y (hy | hy)
      · exact hX y (StarAlgebra.subset_adjoin ℂ _ hy)
      · have hstar : star y ∈ unitaryNormalizer M Q := Set.mem_star.mp hy
        have hyS : y ∈ S := by
          rw [← star_star y]
          exact star_mem (StarAlgebra.subset_adjoin ℂ _ hstar)
        exact hX y hyS
    intro X hX
    have ha_bic : a ∈ (normalizerVonNeumannAlgebra M Q).commutant.commutant := by
      rwa [commutant_commutant]
    exact mem_commutant_iff.mp ha_bic X (hcomm_sub hX)
  have hcent_unitBall : ∀ a ∈ normalizerVonNeumannAlgebra M Q, ‖a‖ ≤ 1 →
      ∀ T : H2 →L[ℂ] H2, Φ (a * T) = Φ (T * a) := by
    intro a ha ha_norm T
    have haM : a ∈ M := normalizerVonNeumannAlgebra_le M Q ha
    let cT : ℝ := Real.sqrt (max (Φ (star T * T)).re 0) +
      Real.sqrt (max (Φ (T * star T)).re 0) + 1
    have hcT_pos : 0 < cT := by positivity
    have hdiff0 : ‖Φ (a * T) - Φ (T * a)‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun r hr ↦ ?_
      rw [zero_add]
      obtain ⟨b, hbS, _, hb_close⟩ := kaplansky_sot_approx S (hN_le_bic ha) ha_norm
        (fun _ : Fin 1 ↦ groupDelta (1 : F2)) (div_pos hr (by positivity : 0 < 2 * cT))
      have hbM : b ∈ M := hS_le_M hbS
      have hbC : Φ (b * T) = Φ (T * b) := hS_le_C hbS T
      let d : M := ⟨a - b, sub_mem haM hbM⟩
      have hd_lt : ‖d.1 (groupDelta (1 : F2))‖ < r / (2 * cT) := by
        have h1 := hb_close 0
        have h2 : d.1 (groupDelta (1 : F2)) =
            -(b (groupDelta (1 : F2)) - a (groupDelta (1 : F2))) := by
          change (a - b) (groupDelta (1 : F2)) = _
          rw [sub_apply, neg_sub]
        rw [h2, norm_neg]
        exact h1
      have hd_tr1 : (Φ (d.1 * star d.1)).re = ‖d.1 (groupDelta (1 : F2))‖ ^ 2 := by
        have h1 := hΦ_tr (d * star d)
        change Φ (d.1 * star d.1) = groupTrace F2 (d * star d) at h1
        rw [h1, (isTracialState_groupTrace F2).2 d (star d), re_groupTrace_star_mul_self]
      have hd_tr2 : (Φ (star d.1 * d.1)).re = ‖d.1 (groupDelta (1 : F2))‖ ^ 2 := by
        have h1 := hΦ_tr (star d * d)
        change Φ (star d.1 * d.1) = groupTrace F2 (star d * d) at h1
        rw [h1, re_groupTrace_star_mul_self]
      have hL : ‖Φ (d.1 * T)‖ ≤ ‖d.1 (groupDelta (1 : F2))‖ * cT := by
        have hcs := posLinear_cauchy_schwarz hΦ_pos (star d.1) T
        rw [star_star, hd_tr1] at hcs
        have hle1 : (Φ (star T * T)).re ≤ cT ^ 2 := by
          have h1 : Real.sqrt (max (Φ (star T * T)).re 0) ≤ cT := by
            dsimp only [cT]; linarith [Real.sqrt_nonneg (max (Φ (T * star T)).re 0)]
          have h2 : max (Φ (star T * T)).re 0 ≤ cT ^ 2 := by
            rw [← Real.sq_sqrt (le_max_right _ _)]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          exact (le_max_left _ _).trans h2
        have hsq : ‖Φ (d.1 * T)‖ ^ 2 ≤ (‖d.1 (groupDelta (1 : F2))‖ * cT) ^ 2 := by
          rw [mul_pow]
          exact hcs.trans (mul_le_mul_of_nonneg_left hle1 (sq_nonneg _))
        have hprod_nn : 0 ≤ ‖d.1 (groupDelta (1 : F2))‖ * cT :=
          mul_nonneg (norm_nonneg _) (le_of_lt hcT_pos)
        nlinarith [norm_nonneg (Φ (d.1 * T))]
      have hR : ‖Φ (T * d.1)‖ ≤ ‖d.1 (groupDelta (1 : F2))‖ * cT := by
        have hcs := posLinear_cauchy_schwarz hΦ_pos (star T) d.1
        rw [star_star, hd_tr2] at hcs
        have hle1 : (Φ (T * star T)).re ≤ cT ^ 2 := by
          have h1 : Real.sqrt (max (Φ (T * star T)).re 0) ≤ cT := by
            dsimp only [cT]; linarith [Real.sqrt_nonneg (max (Φ (star T * T)).re 0)]
          have h2 : max (Φ (T * star T)).re 0 ≤ cT ^ 2 := by
            rw [← Real.sq_sqrt (le_max_right _ _)]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          exact (le_max_left _ _).trans h2
        have hsq : ‖Φ (T * d.1)‖ ^ 2 ≤ (‖d.1 (groupDelta (1 : F2))‖ * cT) ^ 2 := by
          rw [mul_pow]
          exact hcs.trans (by nlinarith [sq_nonneg ‖d.1 (groupDelta (1 : F2))‖])
        have hprod_nn : 0 ≤ ‖d.1 (groupDelta (1 : F2))‖ * cT :=
          mul_nonneg (norm_nonneg _) (le_of_lt hcT_pos)
        nlinarith [norm_nonneg (Φ (T * d.1))]
      have halg : Φ (a * T) - Φ (T * a) = Φ (d.1 * T) - Φ (T * d.1) := by
        have h1 : a * T = d.1 * T + b * T := by
          change a * T = (a - b) * T + b * T; rw [sub_mul, sub_add_cancel]
        have h2 : T * a = T * d.1 + T * b := by
          change T * a = T * (a - b) + T * b; rw [mul_sub, sub_add_cancel]
        rw [h1, h2, map_add, map_add, hbC]; ring
      rw [halg]
      have hmul : ‖d.1 (groupDelta (1 : F2))‖ * cT ≤ r / 2 := by
        have h1 := mul_le_mul_of_nonneg_right (le_of_lt hd_lt) (le_of_lt hcT_pos)
        have h2 : r / (2 * cT) * cT = r / 2 := by field_simp [ne_of_gt hcT_pos]
        linarith
      exact (norm_sub_le _ _).trans (by linarith)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff0)
  intro a ha T
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul, mul_zero]
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    let c : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ)
    have ha1_mem : c • a ∈ normalizerVonNeumannAlgebra M Q :=
      (normalizerVonNeumannAlgebra M Q).smul_mem ha c
    have ha1_norm : ‖c • a‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
        inv_mul_cancel₀ (ne_of_gt hpos)]
    have h1 := hcent_unitBall (c • a) ha1_mem ha1_norm T
    rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul] at h1
    have hne : c ≠ 0 := by
      dsimp only [c]
      exact_mod_cast inv_ne_zero (ne_of_gt hpos)
    exact smul_right_injective ℂ hne h1

/-! ### Step D: Strong Solidity of $L(\mathbb{F}_2)$ and $L(\mathbb{F}_\alpha)$ -/

/-- **Ozawa–Popa strong solidity of $L(\mathbb{F}_2)$:** for every diffuse injective von Neumann
subalgebra $Q \le L(\mathbb{F}_2)$, the normalizer von Neumann algebra
$\mathcal{N}_{L(\mathbb{F}_2)}(Q)''$ is injective. -/
theorem isStronglySolid_groupVonNeumannAlgebra_freeGroupBool :
    (groupVonNeumannAlgebra (FreeGroup Bool)).IsStronglySolid := by
  intro Q hQM hQdiff hQinj
  obtain ⟨Φ, hΦ_pos, _, hΦ_tr, hΦ_norm⟩ := exists_normalizer_centralState hQM hQdiff hQinj
  have hΦ_cent := central_of_mem_normalizerVonNeumannAlgebra hΦ_pos hΦ_tr hΦ_norm
  let P := normalizerVonNeumannAlgebra (groupVonNeumannAlgebra F2) Q
  have hPM : P ≤ groupVonNeumannAlgebra F2 := normalizerVonNeumannAlgebra_le _ Q
  refine isInjective_of_centralState hPM fun z hzP _ hz_proj hzne ↦ ?_
  refine ⟨Φ, 1, zero_le_one, hΦ_pos, hΦ_cent, fun a _ ↦ ?_, ?_⟩
  · rw [one_mul, hΦ_tr ⟨a.1, hPM a.2⟩]
  · let zM : groupVonNeumannAlgebra F2 := ⟨z, hPM hzP⟩
    have hz_eq : zM = star zM * zM := Subtype.ext <| by
      change z = star z * z
      rw [hz_proj.isSelfAdjoint, hz_proj.isIdempotentElem.eq]
    have hre : (Φ z).re = ‖z (groupDelta (1 : F2))‖ ^ 2 := by
      have h1 : Φ z = groupTrace F2 zM := hΦ_tr zM
      rw [h1, hz_eq, re_groupTrace_star_mul_self]
    rw [hre]
    have hzd : z (groupDelta (1 : F2)) ≠ 0 := fun h0 ↦
      hzne (eq_zero_of_apply_groupDelta_one' zM.2 h0)
    exact sq_pos_of_pos (norm_pos_iff.mpr hzd)

/-- **Ozawa–Popa strong solidity of every countable free group factor $L(\mathbb{F}_\alpha)$:**
for any countable type `α` in any universe `u`, $L(\mathbb{F}_\alpha)$ is strongly solid. -/
theorem isStronglySolid_groupVonNeumannAlgebra_freeGroup.{u}
    {α : Type u} [Countable α] :
    (groupVonNeumannAlgebra (FreeGroup α)).IsStronglySolid := by
  obtain ⟨ι, hι⟩ := FreeTree.exists_injective_hom_freeGroupBool α
  exact isStronglySolid_of_injective_hom ι hι isStronglySolid_groupVonNeumannAlgebra_freeGroupBool

end FreeGroupSolidity

end VonNeumannAlgebra
