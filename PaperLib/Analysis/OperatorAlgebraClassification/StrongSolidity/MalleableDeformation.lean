module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.MalleableWord

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Unitary Implementation and Spectral Gap of Popa's Malleable Deformation

This module builds the trace-preserving $*$-automorphism $\alpha_t$ (`deformAut t`) and its
$L^2$-unitary implementation `deformU t : Htilde Bool Bool ≃ₗᵢ[ℂ] Htilde Bool Bool` on
$L(\mathbb{F}_2 * \mathbb{F}_2)$ from `deformHom` in `MalleableWord`, establishes $L^2$-continuity
as $t \to 0$ (`deformAut_L2_tendsto_zero`), and proves the exponential word-length spectral-gap
bound `norm_sq_embLProj_deformU_embLIso_le`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal BigOperators
open TauCeti

namespace VonNeumannAlgebra

open PaperLib.VonNeumannAlgebra

section MalleableDeformation

/-! ### Unitary Implementation `deformU` and Automorphism `deformAut` -/

private lemma orthonormal_deformHom_delta (t : ℝ) :
    Orthonormal ℂ
      (fun w : Gtilde Bool Bool ↦ ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool))) := by
  rw [orthonormal_iff_ite]
  intro w₁ w₂
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp]
  have hmul : star ((deformHom t w₁).1).1 * ((deformHom t w₂).1).1 =
      ((deformHom t (w₁⁻¹ * w₂)).1).1 := by
    rw [map_mul, map_inv]; rfl
  rw [hmul]
  by_cases h : w₁ = w₂
  · subst h
    rw [inv_mul_cancel, map_one]
    simp only [↓reduceIte]
    change ⟪groupDelta (1 : Gtilde Bool Bool),
      (1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool) (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ = 1
    rw [one_apply_eq_self, inner_groupDelta_left, groupDelta_eq_single]; simp
  · have hne : w₁⁻¹ * w₂ ≠ 1 := by
      intro heq
      apply h
      calc w₁ = w₁ * 1 := (mul_one w₁).symm
        _ = w₁ * (w₁⁻¹ * w₂) := by rw [heq]
        _ = w₂ := mul_inv_cancel_left w₁ w₂
    have h0 := groupTrace_deformHom_eq_zero t hne
    rw [groupTrace_apply] at h0
    simpa [h] using h0

lemma memℓp_deformAdj (t : ℝ) (ξ : Htilde Bool Bool) :
    Memℓp (fun w : Gtilde Bool Bool ↦ ⟪((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)),
      ξ⟫_ℂ) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  exact ((orthonormal_deformHom_delta t).inner_products_summable ξ).congr fun w ↦ by
    rw [Real.rpow_two]

/-- Adjoint $U_t^* : \ell^2(\widetilde{G}) \to \ell^2(\widetilde{G})$ of the deformation
isometry `deformIso t`. -/
noncomputable def deformAdj (t : ℝ) : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦
        ⟨fun w ↦ ⟪((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)), ξ⟫_ℂ,
          memℓp_deformAdj t ξ⟩
      map_add' := fun ξ η ↦ by
        ext w; simp only [lp.coeFn_add, Pi.add_apply]; exact inner_add_right _ _ _
      map_smul' := fun c ξ ↦ by
        ext w; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        exact inner_smul_right _ _ _ }
    1
    (fun ξ ↦ by
      let g : Htilde Bool Bool :=
        ⟨fun w ↦ ⟪((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)), ξ⟫_ℂ,
          memℓp_deformAdj t ξ⟩
      change ‖g‖ ≤ 1 * ‖ξ‖
      rw [one_mul]
      have hsq : ‖g‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum]
        exact (orthonormal_deformHom_delta t).tsum_inner_products_le ξ
      nlinarith [norm_nonneg ξ, norm_nonneg g])

/-- Isometry $U_t : \ell^2(\widetilde{G}) \to \ell^2(\widetilde{G})$ sending
$\delta_w \mapsto \mathrm{deformHom}(t)(w)\delta_1$. -/
noncomputable def deformIso (t : ℝ) : Htilde Bool Bool →L[ℂ] Htilde Bool Bool :=
  (deformAdj t).adjoint

private lemma deformIso_groupDelta (t : ℝ) (w : Gtilde Bool Bool) :
    deformIso t (groupDelta w) = ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)) := by
  apply ext_inner_right ℂ; intro η
  rw [deformIso, ContinuousLinearMap.adjoint_inner_left, inner_groupDelta_left]
  rfl

private lemma deformIso_comp_leftRegular (t : ℝ) (w : Gtilde Bool Bool) :
    (deformIso t).comp (leftRegularCLM (Gtilde Bool Bool) w) =
      ((deformHom t w).1).1.comp (deformIso t) := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, leftRegularCLM_groupDelta,
    deformIso_groupDelta, deformIso_groupDelta, map_mul]
  rfl

private lemma deformIso_comm_uExp (s t : ℝ) (b : Bool) :
    (deformIso s).comp (uExp t b) = (uExp t b).comp (deformIso s) := by
  have h1 := deformIso_comp_leftRegular s (hGen b)
  rw [deformHom_of_inr] at h1
  have h2 := deformIso_comp_leftRegular s (hGen b)⁻¹
  have hinv_r : ((deformHom s (hGen b)⁻¹).1).1 = leftRegularCLM (Gtilde Bool Bool) (hGen b)⁻¹ := by
    rw [map_inv]
    change star ((deformHom s (hGen b)).1).1 = _
    rw [deformHom_of_inr, star_leftRegularCLM]
  rw [hinv_r] at h2
  have hsk : (deformIso s).comp (((t : ℝ) : ℂ) • skewGen b) =
      (((t : ℝ) : ℂ) • skewGen b).comp (deformIso s) := by
    ext1 ξ
    simp only [skewGen_def, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, map_smul,
      map_sub]
    have h1' := DFunLike.congr_fun h1 ξ
    have h2' := DFunLike.congr_fun h2 ξ
    simp only [ContinuousLinearMap.comp_apply] at h1' h2'
    rw [h1', h2']
  have hpow : ∀ n : ℕ,
      (deformIso s).comp ((((t : ℝ) : ℂ) • skewGen b) ^ n) =
        ((((t : ℝ) : ℂ) • skewGen b) ^ n).comp (deformIso s) := by
    intro n
    induction n with
    | zero => ext1 ξ; simp
    | succ k ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
          ContinuousLinearMap.comp_assoc, hsk, ← ContinuousLinearMap.comp_assoc]
  ext1 ξ
  have hL := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((t : ℝ) : ℂ) • skewGen b)).map
    (ContinuousLinearMap.apply ℂ (Htilde Bool Bool) ξ)
      (ContinuousLinearMap.apply ℂ (Htilde Bool Bool) ξ).continuous).map
    (deformIso s).toLinearMap (deformIso s).continuous
  have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((t : ℝ) : ℂ) • skewGen b)).map
    (ContinuousLinearMap.apply ℂ (Htilde Bool Bool) (deformIso s ξ))
    (ContinuousLinearMap.apply ℂ (Htilde Bool Bool) (deformIso s ξ)).continuous
  refine (hL.congr_fun fun n ↦ ?_).unique hR
  change ((n.factorial⁻¹ : ℂ) • ((((t : ℝ) : ℂ) • skewGen b) ^ n)) (deformIso s ξ) =
    (deformIso s) (((n.factorial⁻¹ : ℂ) • ((((t : ℝ) : ℂ) • skewGen b) ^ n)) ξ)
  rw [smul_apply, smul_apply, map_smul]
  have hn := DFunLike.congr_fun (hpow n) ξ
  simp only [ContinuousLinearMap.comp_apply] at hn
  rw [hn]

private lemma deformIso_neg_comp_self (t : ℝ) :
    (deformIso (-t)).comp (deformIso t) = 1 := by
  have hdeform_mul : ∀ s (w : Gtilde Bool Bool), deformIso s * leftRegularCLM (Gtilde Bool Bool) w =
      ((deformHom s w).1).1 * deformIso s := deformIso_comp_leftRegular
  have hcomm_uExp : ∀ s r (b : Bool), deformIso s * uExp r b = uExp r b * deformIso s :=
    deformIso_comm_uExp
  let T : Htilde Bool Bool →L[ℂ] Htilde Bool Bool := deformIso (-t) * deformIso t
  have hcomm_of : ∀ x : Bool ⊕ Bool,
      T * leftRegularCLM (Gtilde Bool Bool) (FreeGroup.of x) =
        leftRegularCLM (Gtilde Bool Bool) (FreeGroup.of x) * T := by
    intro x
    cases x with
    | inl b =>
        change (deformIso (-t) * deformIso t) * leftRegularCLM (Gtilde Bool Bool) (gGen b) =
          leftRegularCLM (Gtilde Bool Bool) (gGen b) * (deformIso (-t) * deformIso t)
        calc (deformIso (-t) * deformIso t) * leftRegularCLM (Gtilde Bool Bool) (gGen b)
            = deformIso (-t) * (deformIso t * leftRegularCLM (Gtilde Bool Bool) (gGen b)) :=
              mul_assoc _ _ _
          _ = deformIso (-t) *
                ((leftRegularCLM (Gtilde Bool Bool) (gGen b) * uExp t b) * deformIso t) := by
              rw [hdeform_mul, deformHom_of_inl]
          _ = (deformIso (-t) * leftRegularCLM (Gtilde Bool Bool)
            (gGen b)) * (uExp t b * deformIso t) := by
              simp only [mul_assoc]
          _ = ((leftRegularCLM (Gtilde Bool Bool) (gGen b) * uExp (-t) b) * deformIso (-t)) *
                (uExp t b * deformIso t) := by
              rw [hdeform_mul, deformHom_of_inl]
          _ = leftRegularCLM (Gtilde Bool Bool) (gGen b) *
                (uExp (-t) b * ((deformIso (-t) * uExp t b) * deformIso t)) := by
              simp only [mul_assoc]
          _ = leftRegularCLM (Gtilde Bool Bool) (gGen b) *
                ((uExp (-t) b * uExp t b) * (deformIso (-t) * deformIso t)) := by
              rw [hcomm_uExp]; simp only [mul_assoc]
          _ = leftRegularCLM (Gtilde Bool Bool) (gGen b) * (deformIso (-t) * deformIso t) := by
              rw [← uExp_add, neg_add_cancel, uExp_zero, one_mul]
    | inr b =>
        change (deformIso (-t) * deformIso t) * leftRegularCLM (Gtilde Bool Bool) (hGen b) =
          leftRegularCLM (Gtilde Bool Bool) (hGen b) * (deformIso (-t) * deformIso t)
        calc (deformIso (-t) * deformIso t) * leftRegularCLM (Gtilde Bool Bool) (hGen b)
            = deformIso (-t) * (deformIso t * leftRegularCLM (Gtilde Bool Bool) (hGen b)) :=
              mul_assoc _ _ _
          _ = deformIso (-t) * (leftRegularCLM (Gtilde Bool Bool) (hGen b) * deformIso t) := by
              rw [hdeform_mul, deformHom_of_inr]
          _ = (deformIso (-t) * leftRegularCLM (Gtilde Bool Bool) (hGen b)) * deformIso t :=
              (mul_assoc _ _ _).symm
          _ = (leftRegularCLM (Gtilde Bool Bool) (hGen b) * deformIso (-t)) * deformIso t := by
              rw [hdeform_mul, deformHom_of_inr]
          _ = leftRegularCLM (Gtilde Bool Bool) (hGen b) * (deformIso (-t) * deformIso t) :=
            mul_assoc _ _ _
  have hcomm_gen : ∀ w : Gtilde Bool Bool,
      T * leftRegularCLM (Gtilde Bool Bool) w = leftRegularCLM (Gtilde Bool Bool) w * T := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => rw [leftRegularCLM_one, mul_one, one_mul]
    | of x => exact hcomm_of x
    | inv_of x =>
        let L := leftRegularCLM (Gtilde Bool Bool) (FreeGroup.of x)
        let Li := leftRegularCLM (Gtilde Bool Bool) (FreeGroup.of x)⁻¹
        have hpos : T * L = L * T := hcomm_of x
        have hL : Li * L = 1 := by rw [← leftRegularCLM_mul, inv_mul_cancel, leftRegularCLM_one]
        have hR : L * Li = 1 := by rw [← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
        calc T * Li = 1 * (T * Li) := (one_mul _).symm
          _ = (Li * L) * (T * Li) := by rw [hL]
          _ = Li * ((L * T) * Li) := by simp only [mul_assoc]
          _ = Li * ((T * L) * Li) := by rw [hpos]
          _ = Li * (T * (L * Li)) := by simp only [mul_assoc]
          _ = Li * T := by rw [hR, mul_one]
    | mul x y hx hy =>
        rw [leftRegularCLM_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [one_apply_eq_self]
  have hb : groupDelta b =
    leftRegularCLM (Gtilde Bool Bool) b (groupDelta (1 : Gtilde Bool Bool)) := by
    rw [leftRegularCLM_groupDelta, mul_one]
  have h1 := DFunLike.congr_fun (hcomm_gen b) (groupDelta (1 : Gtilde Bool Bool))
  simp only [mul_apply_eq_comp] at h1
  have hfix1 :
      T (groupDelta (1 : Gtilde Bool Bool)) = groupDelta (1 : Gtilde Bool Bool) := by
    change deformIso (-t) (deformIso t (groupDelta (1 : Gtilde Bool Bool))) =
      groupDelta (1 : Gtilde Bool Bool)
    rw [deformIso_groupDelta, map_one]
    change deformIso (-t)
      ((1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool) (groupDelta (1 : Gtilde Bool Bool))) = _
    rw [one_apply_eq_self, deformIso_groupDelta, map_one]
    exact one_apply_eq_self _
  change ⟪groupDelta a, T (groupDelta b)⟫_ℂ = ⟪groupDelta a, groupDelta b⟫_ℂ
  rw [hb, h1, hfix1]

private lemma deformIso_adjoint_comp_self (t : ℝ) :
    (deformIso t).adjoint.comp (deformIso t) = 1 := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    deformIso_groupDelta, deformIso_groupDelta, one_apply_eq_self]
  have h1 := orthonormal_iff_ite.mp (orthonormal_deformHom_delta t) a b
  rw [h1, inner_groupDelta_left, groupDelta_eq_single, lp.single_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Unitary operator $U_t : \ell^2(\widetilde{G}) \simeq \ell^2(\widetilde{G})$ implementing the
free malleable deformation $\alpha_t$. -/
noncomputable def deformU (t : ℝ) : Htilde Bool Bool ≃ₗᵢ[ℂ] Htilde Bool Bool :=
  { toLinearEquiv :=
      { toFun := deformIso t
        invFun := deformIso (-t)
        map_add' := map_add (deformIso t)
        map_smul' := map_smul (deformIso t)
        left_inv := fun ξ ↦ by
          simpa [ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (deformIso_neg_comp_self t) ξ
        right_inv := fun ξ ↦ by
          have h := deformIso_neg_comp_self (-t)
          rw [neg_neg] at h
          simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun h ξ }
    norm_map' := fun ξ ↦ by
      change ‖deformIso t ξ‖ = ‖ξ‖
      have h1 : ⟪deformIso t ξ, deformIso t ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          deformIso_adjoint_comp_self, one_apply_eq_self]
      have hre := congrArg Complex.re h1
      have hsq : ‖deformIso t ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
          Complex.ofReal_re] using hre
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

theorem deformU_symm (t : ℝ) : (deformU t).symm = deformU (-t) := by
  ext ξ; rfl

theorem deformU_groupDelta (t : ℝ) (w : Gtilde Bool Bool) :
    deformU t (groupDelta w) = ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)) :=
  deformIso_groupDelta t w

@[simp] theorem deformU_groupDelta_one (t : ℝ) :
    deformU t (groupDelta (1 : Gtilde Bool Bool)) = groupDelta (1 : Gtilde Bool Bool) := by
  rw [deformU_groupDelta, map_one]; exact one_apply_eq_self _

@[simp] theorem deformU_zero (ξ : Htilde Bool Bool) : deformU 0 ξ = ξ := by
  have heq : deformIso 0 = 1 := by
    refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
    rw [deformIso_groupDelta, deformHom_zero, leftRegularCLM_groupDelta, mul_one, one_apply_eq_self]
  exact DFunLike.congr_fun heq ξ

/-- Trace-preserving $*$-automorphism $\alpha_t$ of $L(\widetilde{G})$
implemented by `deformU t`. -/
noncomputable def deformAut (t : ℝ) (x : groupVonNeumannAlgebra (Gtilde Bool Bool)) :
    groupVonNeumannAlgebra (Gtilde Bool Bool) :=
  ⟨(deformU t).toLinearIsometry.toContinuousLinearMap.comp
      (x.1.comp (deformU t).symm.toLinearIsometry.toContinuousLinearMap), by
    have hmem :
        ((deformU t).toLinearIsometry.toContinuousLinearMap.comp
          (x.1.comp (deformU t).symm.toLinearIsometry.toContinuousLinearMap)) ∈
          (groupVonNeumannAlgebra (Gtilde Bool Bool)).commutant.commutant := by
      rw [mem_commutant_iff]
      intro Y hY
      have hY_conj :
          ((deformU (-t)).toLinearIsometry.toContinuousLinearMap.comp
            (Y.comp (deformU t).toLinearIsometry.toContinuousLinearMap)) ∈
            (groupVonNeumannAlgebra (Gtilde Bool Bool)).commutant := by
        rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
        have hcomm_w : ∀ w : Gtilde Bool Bool,
            leftRegularCLM (Gtilde Bool Bool) w *
              ((deformU (-t)).toLinearIsometry.toContinuousLinearMap.comp
                (Y.comp (deformU t).toLinearIsometry.toContinuousLinearMap)) =
            ((deformU (-t)).toLinearIsometry.toContinuousLinearMap.comp
              (Y.comp (deformU t).toLinearIsometry.toContinuousLinearMap)) *
              leftRegularCLM (Gtilde Bool Bool) w := by
          intro w
          have hYw := mem_commutant_iff.mp hY ((deformHom t w).1).1 ((deformHom t w).1).2
          ext1 ξ
          simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
            LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
          have hL := DFunLike.congr_fun (deformIso_comp_leftRegular t w) ξ
          have hL2 := DFunLike.congr_fun (deformIso_comp_leftRegular t w)
            (deformU (-t) (Y (deformU t ξ)))
          simp only [ContinuousLinearMap.comp_apply] at hL hL2
          have hYξ := DFunLike.congr_fun hYw (deformU t ξ)
          simp only [mul_apply_eq_comp] at hYξ
          apply (deformU t).injective
          change deformIso t
              (leftRegularCLM (Gtilde Bool Bool) w (deformU (-t) (Y (deformU t ξ)))) =
            deformIso t (deformU (-t) (Y (deformIso t (leftRegularCLM (Gtilde Bool Bool) w ξ))))
          rw [hL2, hL, show deformIso t (deformU (-t) (Y (deformU t ξ))) = Y (deformU t ξ)
            from (deformU t).apply_symm_apply _,
            show deformIso t (deformU (-t) (Y (((deformHom t w).1).1 (deformIso t ξ)))) =
              Y (((deformHom t w).1).1 (deformIso t ξ)) from (deformU t).apply_symm_apply _]
          exact hYξ
        rintro T (⟨w, rfl⟩ | hT)
        · exact hcomm_w w
        · obtain ⟨w, hw⟩ := Set.mem_star.mp hT
          have hTw : T = leftRegularCLM (Gtilde Bool Bool) w⁻¹ := by
            rw [← star_leftRegularCLM, hw, star_star]
          rw [hTw]; exact hcomm_w w⁻¹
      have hcomm := mem_commutant_iff.mp hY_conj x.1 x.2
      ext1 ξ
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      have hx := DFunLike.congr_fun hcomm (deformU (-t) ξ)
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] at hx
      have hx' := congrArg (deformU t) hx
      have hcancel : ∀ η : Htilde Bool Bool, deformU t (deformU (-t) η) = η := fun η ↦ by
        rw [← deformU_symm]; exact (deformU t).apply_symm_apply η
      rw [hcancel, hcancel] at hx'
      rw [deformU_symm]
      exact hx'.symm
    rwa [commutant_commutant] at hmem⟩

theorem deformAut_apply_left (t : ℝ) (x : groupVonNeumannAlgebra (Gtilde Bool Bool))
    (ξ : Htilde Bool Bool) :
    deformU t (x.1 ξ) = (deformAut t x).1 (deformU t ξ) := by
  change deformU t (x.1 ξ) = deformU t (x.1 ((deformU t).symm (deformU t ξ)))
  rw [(deformU t).symm_apply_apply]

theorem deformAut_mul (t : ℝ) (x y : groupVonNeumannAlgebra (Gtilde Bool Bool)) :
    deformAut t (x * y) = deformAut t x * deformAut t y := by
  apply Subtype.ext; ext1 ξ
  change deformU t ((x.1 * y.1) ((deformU t).symm ξ)) =
    deformU t (x.1 ((deformU t).symm (deformU t (y.1 ((deformU t).symm ξ)))))
  rw [(deformU t).symm_apply_apply, mul_apply_eq_comp]

theorem deformAut_leftRegularElem (t : ℝ) (w : Gtilde Bool Bool) :
    deformAut t (leftRegularElem (Gtilde Bool Bool) w) = (deformHom t w).1 := by
  apply Subtype.ext; ext1 ξ
  change deformIso t (leftRegularCLM (Gtilde Bool Bool) w ((deformU t).symm ξ)) =
    ((deformHom t w).1).1 ξ
  have h := DFunLike.congr_fun (deformIso_comp_leftRegular t w) ((deformU t).symm ξ)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h, show deformIso t ((deformU t).symm ξ) = ξ from (deformU t).apply_symm_apply ξ]

theorem deformU_apply_right (t : ℝ) (x : groupVonNeumannAlgebra (Gtilde Bool Bool))
    (ξ : Htilde Bool Bool) :
    deformU t (rightMulOp x ξ) = rightMulOp (deformAut t x) (deformU t ξ) := by
  have heq : (deformU t).toLinearIsometry.toContinuousLinearMap.comp (rightMulOp x) =
      (rightMulOp (deformAut t x)).comp (deformU t).toLinearIsometry.toContinuousLinearMap := by
    refine clm_eq_of_inner_groupDelta fun a w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    have hw : groupDelta w =
      (leftRegularElem (Gtilde Bool Bool) w).1 (groupDelta (1 : Gtilde Bool Bool)) := by
      change groupDelta w = leftRegularCLM (Gtilde Bool Bool) w (groupDelta (1 : Gtilde Bool Bool))
      rw [leftRegularCLM_groupDelta, mul_one]
    have hL : deformU t (rightMulOp x (groupDelta w)) =
        (deformAut t (leftRegularElem (Gtilde Bool Bool) w) * deformAut t x).1
          (groupDelta (1 : Gtilde Bool Bool)) := by
      rw [hw, rightMulOp_apply_delta]
      change deformU t
          ((leftRegularElem (Gtilde Bool Bool) w * x).1 (groupDelta (1 : Gtilde Bool Bool))) = _
      rw [deformAut_apply_left, deformAut_mul, deformU_groupDelta_one]
    have hR : rightMulOp (deformAut t x) (deformU t (groupDelta w)) =
        (deformAut t (leftRegularElem (Gtilde Bool Bool) w) * deformAut t x).1
          (groupDelta (1 : Gtilde Bool Bool)) := by
      rw [hw, deformAut_apply_left, deformU_groupDelta_one, rightMulOp_apply_delta]
      rfl
    rw [hL, hR]
  exact DFunLike.congr_fun heq ξ

theorem deformAut_neg_comp (t : ℝ) (x : groupVonNeumannAlgebra (Gtilde Bool Bool)) :
    deformAut (-t) (deformAut t x) = x := by
  apply Subtype.ext; ext1 ξ
  change deformU (-t) (deformU t (x.1 ((deformU t).symm ((deformU (-t)).symm ξ)))) = x.1 ξ
  rw [deformU_symm, deformU_symm, neg_neg, ← deformU_symm, (deformU t).symm_apply_apply,
    (deformU t).symm_apply_apply]

theorem deformAut_L2_tendsto_zero (x : groupVonNeumannAlgebra (Gtilde Bool Bool)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      ‖(deformAut t x - x).1 (groupDelta (1 : Gtilde Bool Bool))‖ < ε := by
  have hcont_w : ∀ w : Gtilde Bool Bool, Continuous (fun t : ℝ ↦ ((deformHom t w).1).1) := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => simp only [map_one]; exact continuous_const
    | of s =>
        cases s with
        | inl b =>
            have heq : (fun t : ℝ ↦ ((deformHom t (FreeGroup.of (Sum.inl b))).1).1) =
                fun t : ℝ ↦ leftRegularCLM (Gtilde Bool Bool) (gGen b) * uExp t b :=
              funext fun t ↦ deformHom_of_inl t b
            rw [heq]
            exact continuous_const.mul (uExp_continuous b)
        | inr b =>
            have heq : (fun t : ℝ ↦ ((deformHom t (FreeGroup.of (Sum.inr b))).1).1) =
                fun _ : ℝ ↦ leftRegularCLM (Gtilde Bool Bool) (hGen b) :=
              funext fun t ↦ deformHom_of_inr t b
            rw [heq]; exact continuous_const
    | inv_of s =>
        cases s with
        | inl b =>
            have heq : (fun t : ℝ ↦ ((deformHom t (FreeGroup.of (Sum.inl b))⁻¹).1).1) =
                fun t : ℝ ↦ uExp (-t) b * leftRegularCLM (Gtilde Bool Bool) (gGen b)⁻¹ :=
              funext fun t ↦ deformHom_of_inl_inv t b
            rw [heq]
            exact ((uExp_continuous b).comp continuous_neg).mul continuous_const
        | inr b =>
            have heq : (fun t : ℝ ↦ ((deformHom t (FreeGroup.of (Sum.inr b))⁻¹).1).1) =
                fun _ : ℝ ↦ leftRegularCLM (Gtilde Bool Bool) (hGen b)⁻¹ := by
              funext t
              change star ((deformHom t (hGen b)).1).1 = _
              rw [deformHom_of_inr, star_leftRegularCLM]
            rw [heq]; exact continuous_const
    | mul a b ha hb =>
        have heq : (fun t : ℝ ↦ ((deformHom t (a * b)).1).1) =
            fun t : ℝ ↦ ((deformHom t a).1).1 * ((deformHom t b).1).1 := by
          funext t; rw [map_mul]; rfl
        rw [heq]; exact ha.mul hb
  let ξ : Htilde Bool Bool := x.1 (groupDelta (1 : Gtilde Bool Bool))
  have hhasSum : Filter.Tendsto (fun s : Finset (Gtilde Bool Bool) ↦
      ∑ w ∈ s, lp.single (E := fun _ : Gtilde Bool Bool ↦ ℂ) 2 w (ξ w)) Filter.atTop (nhds ξ) :=
    lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ⊤) ξ
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hhasSum (ε / 3) (by positivity)
  have happrox : ‖(∑ w ∈ F, lp.single (E :=
    fun _ : Gtilde Bool Bool ↦ ℂ) 2 w (ξ w)) - ξ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hF F Finset.Subset.rfl
  let ξ_F : Htilde Bool Bool := ∑ w ∈ F, lp.single (E := fun _ : Gtilde Bool Bool ↦ ℂ) 2 w (ξ w)
  have hcont_F : Continuous (fun t : ℝ ↦ deformU t ξ_F - ξ_F) := by
    have hexp : ∀ t : ℝ, deformU t ξ_F =
        ∑ w ∈ F, ξ w • ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool)) := by
      intro t
      dsimp only [ξ_F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hsi : lp.single (E := fun _ : Gtilde Bool Bool ↦ ℂ) 2 w (ξ w) = ξ w • groupDelta w := by
        rw [groupDelta_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsi, map_smul, deformU_groupDelta]
    have hfun : (fun t : ℝ ↦ deformU t ξ_F - ξ_F) =
        fun t : ℝ ↦ (∑ w ∈ F, ξ w • ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool))) -
          ξ_F :=
      funext fun t ↦ by rw [hexp t]
    have hcont_sum : ∀ s : Finset (Gtilde Bool Bool), Continuous
        (fun t : ℝ ↦ ∑ w ∈ s, ξ w • ((deformHom t w).1).1 (groupDelta (1 : Gtilde Bool Bool))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((ContinuousLinearMap.apply ℂ (Htilde Bool Bool)
            (groupDelta (1 : Gtilde Bool Bool))).continuous.comp
            (hcont_w a)).const_smul (ξ a)).add ih
    rw [hfun]
    exact (hcont_sum F).sub continuous_const
  have hval0 : deformU 0 ξ_F - ξ_F = 0 := by rw [deformU_zero, sub_self]
  have htend := Metric.tendsto_nhds_nhds.mp (hcont_F.continuousAt (x := (0 : ℝ)))
    (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hclose⟩ := htend
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hF_close : ‖deformU t ξ_F - ξ_F‖ < ε / 3 := by
    have h := hclose (by simpa [Real.dist_eq] using ht)
    simpa [hval0, dist_eq_norm] using h
  have hstep : (deformAut t x - x).1 (groupDelta (1 : Gtilde Bool Bool)) = deformU t ξ - ξ := by
    change (deformAut t x).1 (groupDelta (1 : Gtilde Bool Bool)) -
      x.1 (groupDelta (1 : Gtilde Bool Bool)) = _
    have h1 : (deformAut t x).1 (groupDelta (1 : Gtilde Bool Bool)) = deformU t ξ := by
      rw [← deformU_groupDelta_one t, ← deformAut_apply_left]
    rw [h1]
  rw [hstep]
  have hsplit : deformU t ξ - ξ =
      deformU t (ξ - ξ_F) + (deformU t ξ_F - ξ_F) + (ξ_F - ξ) := by
    rw [map_sub]; abel
  rw [hsplit]
  have h1 : ‖deformU t (ξ - ξ_F)‖ = ‖ξ_F - ξ‖ := by
    rw [(deformU t).norm_map, norm_sub_rev]
  calc ‖deformU t (ξ - ξ_F) + (deformU t ξ_F - ξ_F) + (ξ_F - ξ)‖
      ≤ ‖deformU t (ξ - ξ_F) + (deformU t ξ_F - ξ_F)‖ + ‖ξ_F - ξ‖ := norm_add_le _ _
    _ ≤ ‖deformU t (ξ - ξ_F)‖ + ‖deformU t ξ_F - ξ_F‖ + ‖ξ_F - ξ‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = 2 * ‖ξ_F - ξ‖ + ‖deformU t ξ_F - ξ_F‖ := by rw [h1]; ring
    _ < 2 * (ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Spectral-Gap Decay on $e_M \circ U_t \circ \iota$ -/

/-- Diagonal eigenvalue of $e_M U_t \iota$ on $\delta_g$:
$c(t, g) = \prod_{(b, s) \in g.\mathrm{toWord}} \tau(u_b(\pm t))$. -/
noncomputable def deformDiag (t : ℝ) (g : FreeGroup Bool) : ℂ :=
  (g.toWord.map fun l ↦ uTau (if l.2 then t else -t) l.1).prod

private lemma parseDeform_mapInlWord (t : ℝ) (L : List (Bool × Bool)) (hL : FreeGroup.IsReduced L) :
    (parseDeform t (mapInlWord Bool L)).2.map Prod.fst = L ∧
    ⟪groupDelta (1 : Gtilde Bool Bool),
      (parseDeform t (mapInlWord Bool L)).1 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ *
      ((parseDeform t (mapInlWord Bool L)).2.map fun p ↦
        ⟪groupDelta (1 : Gtilde Bool Bool), p.2 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ).prod =
      (L.map fun l ↦ uTau (if l.2 then t else -t) l.1).prod := by
  have hδ1 : ⟪groupDelta (1 : Gtilde Bool Bool), groupDelta (1 : Gtilde Bool Bool)⟫_ℂ = 1 := by
    rw [inner_groupDelta_left, groupDelta_eq_single]; simp
  induction L with
  | nil =>
      refine ⟨rfl, ?_⟩
      simp only [mapInlWord_def, List.map_nil, parseDeform_nil, List.prod_nil, one_apply_eq_self,
        mul_one, hδ1]
  | cons hd tl ih =>
      obtain ⟨hmap_tl, hprod_tl⟩ := ih hL.tail
      rcases hd with ⟨b, s⟩
      cases s
      · -- (b, false) :: tl
        refine ⟨?_, ?_⟩
        · have hrec : mapInlWord Bool ((b, false) :: tl) =
          (Sum.inl b, false) :: mapInlWord Bool tl := rfl
          rw [hrec, parseDeform_cons_inl_false, List.map_cons, hmap_tl]
        change uTau (-t) b *
            (⟪groupDelta (1 : Gtilde Bool Bool),
                (parseDeform t (mapInlWord Bool tl)).1 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ *
              ((parseDeform t (mapInlWord Bool tl)).2.map fun p ↦
                ⟪groupDelta (1 : Gtilde Bool Bool),
                  p.2 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ).prod) =
          uTau (-t) b * (tl.map fun l ↦ uTau (if l.2 then t else -t) l.1).prod
        rw [hprod_tl]
      · -- (b, true) :: tl
        refine ⟨?_, ?_⟩
        · have hrec : mapInlWord Bool ((b, true) :: tl) = (Sum.inl b, true) :: mapInlWord Bool tl :=
          rfl
          rw [hrec, parseDeform_cons_inl_true, List.map_cons, hmap_tl]
        change ⟪groupDelta (1 : Gtilde Bool Bool),
          (1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool) (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ *
            (⟪groupDelta (1 : Gtilde Bool Bool),
                (uExp t b * (parseDeform t (mapInlWord Bool tl)).1)
                  (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ *
              ((parseDeform t (mapInlWord Bool tl)).2.map fun p ↦
                ⟪groupDelta (1 : Gtilde Bool Bool),
                  p.2 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ).prod) =
          uTau t b * (tl.map fun l ↦ uTau (if l.2 then t else -t) l.1).prod
        rw [one_apply_eq_self, hδ1, one_mul]
        have hfact :
            ⟪groupDelta (1 : Gtilde Bool Bool),
                (uExp t b * (parseDeform t (mapInlWord Bool tl)).1)
                  (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
            uTau t b *
              ⟪groupDelta (1 : Gtilde Bool Bool),
                (parseDeform t (mapInlWord Bool tl)).1 (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ := by
          cases tl with
          | nil =>
              change ⟪groupDelta (1 : Gtilde Bool Bool),
                (uExp t b * 1) (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
                uTau t b *
                  ⟪groupDelta (1 : Gtilde Bool Bool),
                    (1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool)
                      (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ
              rw [mul_one, one_apply_eq_self, hδ1, mul_one]; rfl
          | cons hd2 rest2 =>
              rcases hd2 with ⟨b', s'⟩
              cases s'
              · have hne : b ≠ b' := by
                  intro heq
                  exact Bool.false_ne_true ((List.isChain_cons_cons.mp hL).1 heq).symm
                change ⟪groupDelta (1 : Gtilde Bool Bool),
                    (uExp t b * uExp (-t) b') (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
                  uTau t b * uTau (-t) b'
                exact inner_uExp_mul_uExp_of_ne hne t (-t)
              · change ⟪groupDelta (1 : Gtilde Bool Bool),
                (uExp t b * 1) (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
                  uTau t b *
                    ⟪groupDelta (1 : Gtilde Bool Bool),
                      (1 : Htilde Bool Bool →L[ℂ] Htilde Bool Bool)
                        (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ
                rw [mul_one, one_apply_eq_self, hδ1, mul_one]; rfl
        rw [hfact, mul_assoc, hprod_tl]

theorem embLProj_deformU_embLIso_groupDelta (t : ℝ) (g : FreeGroup Bool) :
    embLProj Bool Bool (deformU t (embLIso Bool Bool (groupDelta g))) =
      deformDiag t g • groupDelta (embL Bool Bool g) := by
  rw [embLIso_groupDelta, deformU_groupDelta]
  have heval := parseDeform_eval t (mapInlWord Bool g.toWord)
  have hmk : FreeGroup.mk (mapInlWord Bool g.toWord) = embL Bool Bool g := by
    rw [← toWord_embL, FreeGroup.mk_toWord]
  rw [hmk] at heval
  rw [← heval, mul_apply_eq_comp]
  obtain ⟨hU_mem, hL_mem⟩ := parseDeform_mem_Hvna t (mapInlWord Bool g.toWord)
  obtain ⟨hmap_eq, hprod_eq⟩ := parseDeform_mapInlWord t g.toWord FreeGroup.isReduced_toWord
  have hred_L :
      FreeGroup.IsReduced ((parseDeform t (mapInlWord Bool g.toWord)).2.map Prod.fst) := by
    rw [hmap_eq]; exact FreeGroup.isReduced_toWord
  obtain ⟨η, hη_proj, hη_inr, _, hη_eq⟩ := embLProj_prodPairs_reduced _ hred_L hL_mem
  let U : Htilde Bool Bool →L[ℂ] Htilde Bool Bool := (parseDeform t (mapInlWord Bool g.toWord)).1
  let cU : ℂ := ⟪groupDelta (1 : Gtilde Bool Bool), U (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ
  let U₀ : Htilde Bool Bool →L[ℂ] Htilde Bool Bool := U - cU • 1
  have hU₀_mem : U₀ ∈ Hvna := sub_mem hU_mem (Hvna.smul_mem (one_mem Hvna) cU)
  have hU₀_tr : ⟪groupDelta (1 : Gtilde Bool Bool), U₀ (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
    0 := by
    have hδ1 : ⟪groupDelta (1 : Gtilde Bool Bool), groupDelta (1 : Gtilde Bool Bool)⟫_ℂ = 1 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]; simp
    change ⟪groupDelta (1 : Gtilde Bool Bool), (U - cU • 1) (groupDelta (1 : Gtilde Bool Bool))⟫_ℂ =
      0
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, hδ1,
      mul_one, sub_self]
  let v : Htilde Bool Bool :=
    prodPairs (parseDeform t (mapInlWord Bool g.toWord)).2 (groupDelta (1 : Gtilde Bool Bool))
  have hv_inr : ∀ w : Gtilde Bool Bool, startsInr w.toWord → v w = 0 := by
    intro w hw
    rw [show v = _ from hη_eq]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, hη_inr w hw, add_zero]
    rw [hmap_eq, FreeGroup.mk_toWord]
    have hne : w ≠ embL Bool Bool g := by
      intro heq; rw [heq, toWord_embL] at hw
      cases hgw : g.toWord <;> simp [mapInlWord_def, hgw] at hw
    have hdw : groupDelta (embL Bool Bool g) w = 0 := by
      rw [groupDelta_eq_single, lp.single_apply]; simp [hne]
    rw [hdw, smul_zero]
  have hU₀_inr : ∀ w : Gtilde Bool Bool, ¬ startsInr w.toWord → U₀ v w = 0 :=
    fun w hw ↦ traceless_Hvna_apply_eq_zero hU₀_mem hU₀_tr hv_inr hw
  have hU_split : U v = cU • v + U₀ v := by simp [U₀]
  change embLProj Bool Bool (U v) = _
  rw [hU_split, map_add, embLProj_eq_zero_of_subInr hU₀_inr, add_zero, map_smul,
    show v = _ from hη_eq, map_add, hη_proj, add_zero, map_smul, hmap_eq, FreeGroup.mk_toWord,
    embLProj_groupDelta_mem, smul_smul]
  rw [show cU * _ = deformDiag t g from hprod_eq]

private lemma norm_list_prod_eq (L : List ℂ) : ‖L.prod‖ = (L.map (‖·‖)).prod := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [ih]

theorem norm_deformDiag_le_one (t : ℝ) (g : FreeGroup Bool) :
    ‖deformDiag t g‖ ≤ 1 := by
  rw [deformDiag, norm_list_prod_eq, List.map_map]
  have hle : ∀ L : List (Bool × Bool),
      (L.map fun l ↦ ‖uTau (if l.2 then t else -t) l.1‖).prod ≤ 1 := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.map_cons, List.prod_cons]
        have hprod_nn : 0 ≤ (tl.map fun l ↦ ‖uTau (if l.2 then t else -t) l.1‖).prod :=
          List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact norm_nonneg _
        have hhd_le := norm_uTau_le_one (if hd.2 then t else -t) hd.1
        nlinarith [norm_nonneg (uTau (if hd.2 then t else -t) hd.1)]
  exact hle g.toWord

theorem norm_deformDiag_le {t : ℝ} (ht : |t| ≤ 1 / 4) (g : FreeGroup Bool) :
    ‖deformDiag t g‖ ≤ (1 - t ^ 2 / 8) ^ (FreeTree.wordLen g) := by
  rw [deformDiag, norm_list_prod_eq, List.map_map, FreeTree.wordLen_def]
  have hle : ∀ L : List (Bool × Bool),
      (L.map fun l ↦ ‖uTau (if l.2 then t else -t) l.1‖).prod ≤ (1 - t ^ 2 / 8) ^ L.length := by
    intro L
    induction L with
    | nil => simp
    | cons hd tl ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
        have hhd : ‖uTau (if hd.2 then t else -t) hd.1‖ ≤ 1 - t ^ 2 / 8 := by
          cases hd.2
          · simpa using norm_uTau_le_of_abs_le (t := -t) (by simpa using ht) hd.1
          · simpa using norm_uTau_le_of_abs_le (t := t) ht hd.1
        have hpos : 0 ≤ 1 - t ^ 2 / 8 := by
          have hsq : t ^ 2 ≤ (1 / 4) ^ 2 := by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg t]) ht
          linarith
        exact mul_le_mul hhd ih
          (List.prod_nonneg fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨l, _, rfl⟩; exact norm_nonneg _)
          hpos
  exact hle g.toWord

/-- **Spectral-gap decay inequality for $e_M \circ U_t \circ \iota$:**
for every $0 \le t \le 1/4$, every radius $N \in \mathbb{N}$, and every
$\xi \in \ell^2(\mathbb{F}_2)$,
$$\|e_M U_t (\iota \xi)\|^2 \le \sum_{|g| \le N} |\xi(g)|^2 +
  \left(1 - \frac{t^2}{8}\right)^{2(N+1)} \|\xi\|^2.$$ -/
theorem norm_sq_embLProj_deformU_embLIso_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (N : ℕ)
    (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    ‖embLProj Bool Bool (deformU t (embLIso Bool Bool ξ))‖ ^ 2 ≤
      (∑ g ∈ (FreeTree.finite_wordLen_le N).toFinset, ‖ξ g‖ ^ 2) +
        ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ‖ ^ 2 := by
  have ht_abs : |t| ≤ 1 / 4 := by rwa [abs_of_nonneg ht0]
  have hbase_nn : 0 ≤ 1 - t ^ 2 / 8 := by nlinarith
  have hbase_le : 1 - t ^ 2 / 8 ≤ 1 := by nlinarith
  let v : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
    (embLIso Bool Bool).adjoint (deformU t (embLIso Bool Bool ξ))
  have hv_norm : ‖embLProj Bool Bool (deformU t (embLIso Bool Bool ξ))‖ = ‖v‖ := by
    rw [embLProj_def, ContinuousLinearMap.comp_apply]
    have hsq : ‖embLIso Bool Bool v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ⟪embLIso Bool Bool v, embLIso Bool Bool v⟫_ℂ = ⟪v, v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          embLIso_adjoint_comp_self, one_apply_eq_self]
      have hre := congrArg Complex.re h1
      simpa [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hv_coord : ∀ g : FreeGroup Bool, v g = star (deformDiag (-t) g) * ξ g := by
    intro g
    rw [← inner_groupDelta_left]
    change ⟪groupDelta g, (embLIso Bool Bool).adjoint (deformU t (embLIso Bool Bool ξ))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, embLIso_groupDelta,
      ← (deformU (-t)).inner_map_map, ← deformU_symm, (deformU t).symm_apply_apply]
    have hproj : embLProj Bool Bool (embLIso Bool Bool ξ) = embLIso Bool Bool ξ := by
      rw [embLProj_def, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.comp_apply (embLIso Bool Bool).adjoint,
        embLIso_adjoint_comp_self, one_apply_eq_self]
    have hproj_sa : (embLProj Bool Bool).adjoint = embLProj Bool Bool := by
      rw [embLProj_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [← hproj, ← ContinuousLinearMap.adjoint_inner_left, hproj_sa, ← embLIso_groupDelta,
      deformU_symm, embLProj_deformU_embLIso_groupDelta, inner_smul_left, ← embLIso_groupDelta,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      embLIso_adjoint_comp_self, one_apply_eq_self, inner_groupDelta_left]
    rfl
  let B : Finset (FreeGroup Bool) := (FreeTree.finite_wordLen_le N).toFinset
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hξ_sum : Summable (fun g : FreeGroup Bool ↦ ‖ξ g‖ ^ 2) :=
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).congr fun g ↦ by
      rw [h2, Real.rpow_two]
  have hv_sum : Summable (fun g : FreeGroup Bool ↦ ‖v g‖ ^ 2) :=
    ((lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).congr fun g ↦ by
      rw [h2, Real.rpow_two]
  have hbound_pt : ∀ g : FreeGroup Bool,
      ‖v g‖ ^ 2 ≤ (if g ∈ B then ‖ξ g‖ ^ 2 else 0) +
        ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ g‖ ^ 2 := by
    intro g
    rw [hv_coord g, norm_mul, norm_star, mul_pow]
    by_cases hg : g ∈ B
    · simp only [hg, ↓reduceIte]
      have h1 : ‖deformDiag (-t) g‖ ^ 2 ≤ 1 := by
        have h := norm_deformDiag_le_one (-t) g
        nlinarith [norm_nonneg (deformDiag (-t) g)]
      have h2' : 0 ≤ ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ g‖ ^ 2 := by positivity
      nlinarith [sq_nonneg ‖ξ g‖]
    · simp only [hg, ↓reduceIte, zero_add]
      have hgt : N + 1 ≤ FreeTree.wordLen g := by
        have hnot : ¬ FreeTree.wordLen g ≤ N := by simpa [B] using hg
        omega
      have hd : ‖deformDiag (-t) g‖ ≤ (1 - t ^ 2 / 8) ^ (N + 1) := by
        calc ‖deformDiag (-t) g‖
            ≤ (1 - (-t) ^ 2 / 8) ^ (FreeTree.wordLen g) :=
              norm_deformDiag_le (by simpa using ht_abs) g
          _ = (1 - t ^ 2 / 8) ^ (FreeTree.wordLen g) := by ring_nf
          _ ≤ (1 - t ^ 2 / 8) ^ (N + 1) :=
              pow_le_pow_of_le_one hbase_nn hbase_le hgt
      have hdsq : ‖deformDiag (-t) g‖ ^ 2 ≤ ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      exact mul_le_mul_of_nonneg_right hdsq (sq_nonneg _)
  have hsum_fin : Summable (fun g : FreeGroup Bool ↦ if g ∈ B then ‖ξ g‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := B) fun g hg ↦ by simp [hg]
  have htsum_fin : (∑' g : FreeGroup Bool, if g ∈ B then ‖ξ g‖ ^ 2 else 0) =
      ∑ g ∈ B, ‖ξ g‖ ^ 2 := by
    rw [tsum_eq_sum (s := B) (fun g hg ↦ by simp [hg])]
    exact Finset.sum_congr rfl fun g hg ↦ by simp [hg]
  rw [hv_norm, lp_norm_sq_eq_tsum]
  calc ∑' g : FreeGroup Bool, ‖v g‖ ^ 2
      ≤ ∑' g : FreeGroup Bool, ((if g ∈ B then ‖ξ g‖ ^ 2 else 0) +
          ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ g‖ ^ 2) :=
        hv_sum.tsum_le_tsum hbound_pt (hsum_fin.add (hξ_sum.mul_left _))
    _ = (∑' g : FreeGroup Bool, if g ∈ B then ‖ξ g‖ ^ 2 else 0) +
          ∑' g : FreeGroup Bool, ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ g‖ ^ 2 :=
        hsum_fin.tsum_add (hξ_sum.mul_left _)
    _ = (∑ g ∈ B, ‖ξ g‖ ^ 2) + ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖ξ‖ ^ 2 := by
        rw [htsum_fin, tsum_mul_left, lp_norm_sq_eq_tsum]

end MalleableDeformation

end VonNeumannAlgebra
