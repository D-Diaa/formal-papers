module

public import PaperLib.Analysis.CompressibleNavierStokes.LocalCauchy

import Mathlib.Topology.MetricSpace.Contracting

/-!
# One-Step Coupled Parabolic Spatial Differentiation and All-Order Spatial Bootstrap

This module implements:
1. `differentiate_coupled_parabolic`: given a coupled linear parabolic-integral system
   `∂_t u - a ∂_x^2 u = R + d₀ v₁`, `v₁ = v₁_init + ∫ ∂_x^2 u` with contraction bounds at Hölder
   exponents `1/2` and `1/4`, constructs the next spatial derivative `(w, z)` via Banach
   contraction at exponent `1/2` and proves `w = ∂_x u`, `z = ∂_x v₁` via difference-quotient
   convergence at exponent `1/4`.
2. `allOrder_spatial_regularity_of_local_solution`: iterates `differentiate_coupled_parabolic` to
   all spatial orders `k : ℕ` for any local parabolic solution from smooth bounded initial data,
   producing sequences `U_seq : ℕ → ParabolicC2HolderSpace (1 / 2)` and `V_seq : ℕ → HolderSpace`
   with full spatial derivative chains and temporal integral identities.
-/

public section

noncomputable section

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

section DifferentiateCoupled

private lemma tendsto_mul_zero_of_bounded {α : ℝ≥0} {X : Type*} [MetricSpace X]
    {F : ℝ → HolderSpace α X ℝ} {G : ℝ → HolderSpace α X ℝ} {B : ℝ}
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 0)) (hG : ∀ h, ‖G h‖ ≤ B) :
    Tendsto (fun h ↦ F h * G h) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hF ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun h ↦ (norm_mul_le (F h) (G h)).trans
      (mul_le_mul_of_nonneg_left (hG h) (norm_nonneg _))) ?_
  simpa using hF.mul (tendsto_const_nhds (x := B))

private lemma tendsto_const_mul_zero {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (c : HolderSpace α X ℝ) {F : ℝ → HolderSpace α X ℝ}
    (hF : Tendsto F (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun h ↦ c * F h) (𝓝[≠] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hF ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun h ↦ norm_mul_le c (F h)) ?_
  simpa using (tendsto_const_nhds (x := ‖c‖)).mul hF

/-- **One-step spatial differentiation for the coupled linear parabolic-integral system**:
given `(u, v₁)` solving `∂_t u - a ∂_x^2 u = R + d₀ v₁` and `v₁ = v₁_init + ∫ ∂_x^2 u` with
spatially differentiable `a, d₀, R` and contraction bounds at exponents `1/2` and `1/4`, there
exist `(w, z)` solving the differentiated coupled system such that `w = ∂_x u` (for value, first,
second spatial derivatives, and time derivative) and `z = ∂_x v₁`. -/
theorem differentiate_coupled_parabolic
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {lam C_half C_qtr : ℝ}
    (hlam : 0 < lam) (hChalf_pos : 0 < C_half) (hCqtr_pos : 0 < C_qtr)
    (a a' d₀ d₀' R R' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (ha_low : ∀ p, lam ≤ a p)
    (ha' : HasSpatialDeriv a a') (hd₀' : HasSpatialDeriv d₀ d₀') (hR' : HasSpatialDeriv R R')
    (hC_half : ∀ f g,
      ‖(euclideanCauchyDataCLE ht one_half_pos one_half_lt_one (fun _ _ ↦ a) 0 0 hlam
        (uniformlyElliptic_oneD ha_low)).symm (f, g)‖ ≤ C_half * (‖f‖ + ‖g‖))
    (hcontr_half : C_half * ‖d₀‖ * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) ≤ 1 / 2)
    (hC_qtr : ∀ f g,
      ‖(euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
        (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0 hlam
        (uniformlyElliptic_oneD fun p ↦ by simpa using ha_low p)).symm (f, g)‖ ≤
        C_qtr * (‖f‖ + ‖g‖))
    (hcontr_qtr : C_qtr * ‖holderLowerL one_quarter_le_one_half d₀‖ *
      ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) ≤ 1 / 2)
    (u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht)
    (v₁ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (g₀ : ℝ → ℝ) (hg₀ : ContDiff ℝ 5 g₀) {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hbg : ∀ i ≤ 5, ∀ x, |iteratedDeriv i g₀ x| ≤ Mg)
    (v₁_init : ℝ → ℝ) (hv₁i : ContDiff ℝ 2 v₁_init) {Mv : ℝ} (hMv : 0 ≤ Mv)
    (hbv : ∀ i ≤ 2, ∀ x, |iteratedDeriv i v₁_init x| ≤ Mv)
    (hu_init : ∀ x, u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = g₀ (coord1 x))
    (hv₁_eq : ∀ p, v₁ p = v₁_init (coord1 (p : ParabolicSpaceTime E1).space) +
      timeIntL ht one_half_le_one (dx2L u) p)
    (hpde : euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a) 0 0 u = R + d₀ * v₁) :
    ∃ (w : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht)
      (z : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ),
      (∀ x, w.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = deriv g₀ (coord1 x)) ∧
      (∀ p, z p = deriv v₁_init (coord1 (p : ParabolicSpaceTime E1).space) +
        timeIntL ht one_half_le_one (dx2L w) p) ∧
      euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a) 0 0 w =
        (a' * dx2L u + R' + d₀' * v₁) + d₀ * z ∧
      HasSpatialDeriv (ParabolicC2HolderSpace.valueHolderL one_half_le_one u)
        (ParabolicC2HolderSpace.valueHolderL one_half_le_one w) ∧
      HasSpatialDeriv (dx1L one_half_le_one u) (dx1L one_half_le_one w) ∧
      HasSpatialDeriv (dx2L u) (dx2L w) ∧
      HasSpatialDeriv (timeDerivL u) (timeDerivL w) ∧
      HasSpatialDeriv v₁ z := by
  let v1i_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one v₁_init (hv₁i.of_le (by norm_num)) hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_zero] using hbv 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hbv 1 (by norm_num) x))
  let v1i'_s : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    slabLiftL (holderSpaceOfBoundedC1 one_half_le_one (deriv v₁_init) hv₁i.deriv' hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_one] using hbv 1 (by norm_num) x)
      (fun x ↦ by
        have h2 := hbv 2 le_rfl x
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2))
  have hv1i_sd : HasSpatialDeriv v1i_s v1i'_s :=
    HasSpatialDeriv.slabLiftL_of_boundedC2 one_half_le_one v₁_init hv₁i hMv hMv hMv
      (fun x ↦ by simpa [iteratedDeriv_zero] using hbv 0 (by norm_num) x)
      (fun x ↦ by simpa [iteratedDeriv_one] using hbv 1 (by norm_num) x)
      (fun x ↦ by
        have h2 := hbv 2 le_rfl x
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; exact h2)
  have hv₁_def : v₁ = v1i_s + timeIntL ht one_half_le_one (dx2L u) :=
    HolderSpace.ext fun p ↦ by simp [hv₁_eq p, v1i_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]
  let g0'_ck : CkHolderSpace 2 (1 / 2) E1 ℝ :=
    ckHolder2OfBoundedC3 one_half_le_one (deriv g₀) ((hg₀.of_le (by norm_num)).deriv') hMg
      fun i hi x ↦ by
        have h := hbg (i + 1) (by omega) x
        rwa [iteratedDeriv_succ'] at h
  let Φ_half := euclideanCauchyDataCLE ht one_half_pos one_half_lt_one (fun _ _ ↦ a) 0 0 hlam
    (uniformlyElliptic_oneD ha_low)
  let F₀ := a' * dx2L u + R' + d₀' * v₁ + d₀ * v1i'_s
  let Ψ : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht → ParabolicC2HolderSpace (1 / 2) E1 ℝ ht :=
    fun w ↦ Φ_half.symm (F₀ + d₀ * timeIntL ht one_half_le_one (dx2L w), g0'_ck)
  have hΨ_contr : ContractingWith (1 / 2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm_of_nacg, dist_eq_norm_of_nacg]
    have hsub : Ψ w₁ - Ψ w₂ =
        Φ_half.symm (d₀ * timeIntL ht one_half_le_one (dx2L (w₁ - w₂)), 0) := by
      dsimp only [Ψ]
      rw [← map_sub, Prod.mk_sub_mk, sub_self, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub,
        ← map_sub]
    rw [hsub]
    dsimp only [Φ_half]
    have h1 := hC_half (d₀ * timeIntL ht one_half_le_one (dx2L (w₁ - w₂))) 0
    rw [norm_zero, add_zero] at h1
    have h2 : ‖timeIntL ht one_half_le_one (dx2L (w₁ - w₂))‖ ≤
        ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) * ‖w₁ - w₂‖ := by
      have ht_op : ‖timeIntL (α := (1 / 2 : ℝ≥0)) ht one_half_le_one‖ ≤
          (t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ) := by
        convert norm_timeIntL_le (α := (1 / 2 : ℝ≥0)) ht one_half_le_one using 2
        norm_num
      exact ((timeIntL ht one_half_le_one).le_opNorm _).trans
        (mul_le_mul ht_op (norm_dx2L_le (w₁ - w₂)) (norm_nonneg _)
          (add_nonneg (sub_nonneg.2 ht.le) (by positivity)))
    have h3 : ‖d₀ * timeIntL ht one_half_le_one (dx2L (w₁ - w₂))‖ ≤
        ‖d₀‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) * ‖w₁ - w₂‖) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    refine h1.trans ?_
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    calc C_half * ‖d₀ * timeIntL ht one_half_le_one (dx2L (w₁ - w₂))‖
        ≤ C_half * (‖d₀‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) * ‖w₁ - w₂‖)) :=
          mul_le_mul_of_nonneg_left h3 hChalf_pos.le
      _ = (C_half * ‖d₀‖ * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ))) * ‖w₁ - w₂‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hcontr_half (norm_nonneg _)
  obtain ⟨w, hw_fix, -, -⟩ := hΨ_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  have ⟨hw_pde, hw_tr⟩ :=
    (euclideanCauchyDataCLE_symm_eq_iff ht one_half_pos one_half_lt_one (fun _ _ ↦ a) 0 0 hlam
      (uniformlyElliptic_oneD ha_low) (F₀ + d₀ * timeIntL ht one_half_le_one (dx2L w)) g0'_ck w).1
      hw_fix
  let z := v1i'_s + timeIntL ht one_half_le_one (dx2L w)
  have hw_pde_z : euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a) 0 0 w =
      (a' * dx2L u + R' + d₀' * v₁) + d₀ * z := by
    rw [hw_pde]
    dsimp only [F₀, z]
    rw [mul_add, add_assoc]
  let lowH := holderLowerL (X := slab (E := E1) t₀ t₁) (Y := ℝ) one_quarter_le_one_half
  let lowP := parabolicLowerL (E := E1) (F := ℝ) (ht := ht) one_quarter_le_one_half
  let uq := lowP u
  let wq := lowP w
  let aq := lowH a
  let a'q := lowH a'
  let dq := lowH d₀
  let d'q := lowH d₀'
  let Rq := lowH R
  let R'q := lowH R'
  let v1q := lowH v₁
  let zq := lowH z
  let v1iq := lowH v1i_s
  let v1i'q := lowH v1i'_s
  let Lq := euclideanParabolicOperatorL (ht := ht) one_quarter_le_one (fun _ _ ↦ aq) 0 0
  have hLq_u : Lq uq = Rq + dq * v1q := by
    refine HolderSpace.ext fun p ↦ ?_
    have hp := congrArg (fun F : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ ↦ F p) hpde
    simp only [Lq, uq, lowP, aq, Rq, dq, v1q, lowH, euclideanParabolicOperatorL_oneD_zero_apply,
      HolderSpace.add_apply, HolderSpace.mul_apply, holderLowerL_apply,
      timeDerivL_parabolicLowerL, dx2L_apply, spatialSecondFDerivL_parabolicLowerL] at hp ⊢
    exact hp
  have hLq_w : Lq wq = a'q * dx2L uq + R'q + d'q * v1q + dq * zq := by
    refine HolderSpace.ext fun p ↦ ?_
    have hp := congrArg (fun F : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ ↦ F p) hw_pde_z
    simp only [Lq, wq, uq, lowP, aq, a'q, R'q, d'q, dq, v1q, zq, lowH,
      euclideanParabolicOperatorL_oneD_zero_apply, HolderSpace.add_apply, HolderSpace.mul_apply,
      holderLowerL_apply, timeDerivL_parabolicLowerL, dx2L_apply,
      spatialSecondFDerivL_parabolicLowerL] at hp ⊢
    exact hp
  let Eh : ℝ → ParabolicC2HolderSpace (1 / 4) E1 ℝ ht := fun h ↦
    h⁻¹ • (parabolicShiftL (h • e0) uq - uq) - wq
  let dqH : ℝ → HolderSpace (1 / 4) (slab (E := E1) t₀ t₁) ℝ →
      HolderSpace (1 / 4) (slab (E := E1) t₀ t₁) ℝ := fun h f ↦
    h⁻¹ • (holderShiftL (h • e0) f - f)
  let Err : ℝ → HolderSpace (1 / 4) (slab (E := E1) t₀ t₁) ℝ := fun h ↦
    (dqH h aq - a'q) * holderShiftL (h • e0) (dx2L uq) +
    a'q * (holderShiftL (h • e0) (dx2L uq) - dx2L uq) +
    (dqH h Rq - R'q) +
    (dqH h dq - d'q) * holderShiftL (h • e0) v1q +
    d'q * (holderShiftL (h • e0) v1q - v1q) +
    dq * (dqH h v1iq - v1i'q)
  have hLq_Eh : ∀ h : ℝ, h ≠ 0 →
      Lq (Eh h) = dq * timeIntL ht one_quarter_le_one (dx2L (Eh h)) + Err h := by
    intro h _
    have hshift_u : Lq (parabolicShiftL (h • e0) uq) =
        (holderShiftL (h • e0) aq - aq) * holderShiftL (h • e0) (dx2L uq) +
        holderShiftL (h • e0) Rq + holderShiftL (h • e0) dq * holderShiftL (h • e0) v1q := by
      refine HolderSpace.ext fun p ↦ ?_
      have hp := congrArg (fun F : HolderSpace (1 / 4) (slab (E := E1) t₀ t₁) ℝ ↦
        F (slabSpatialShift (h • e0) p)) hLq_u
      simp only [Lq, euclideanParabolicOperatorL_oneD_zero_apply,
        timeDerivL_parabolicShiftL, dx2L_parabolicShiftL, HolderSpace.add_apply,
        HolderSpace.sub_apply, HolderSpace.mul_apply, holderShiftL_apply] at hp ⊢
      linarith
    have hv1q_eq : v1q = v1iq + timeIntL ht one_quarter_le_one (dx2L uq) := by
      rw [show v1q = lowH (v1i_s + timeIntL ht one_half_le_one (dx2L u)) by rw [← hv₁_def]]
      rw [map_add, holderLowerL_timeIntL ht one_half_le_one one_quarter_le_one_half,
        holderLowerL_dx2L one_quarter_le_one_half]
    have hzq_eq : zq = v1i'q + timeIntL ht one_quarter_le_one (dx2L wq) := by
      rw [show zq = lowH (v1i'_s + timeIntL ht one_half_le_one (dx2L w)) from rfl]
      rw [map_add, holderLowerL_timeIntL ht one_half_le_one one_quarter_le_one_half,
        holderLowerL_dx2L one_quarter_le_one_half]
    have hdv1 : dqH h v1q - zq =
        (dqH h v1iq - v1i'q) + timeIntL ht one_quarter_le_one (dx2L (Eh h)) := by
      have h1 : holderShiftL (h • e0) (timeIntL ht one_quarter_le_one (dx2L uq)) =
          timeIntL ht one_quarter_le_one (dx2L (parabolicShiftL (h • e0) uq)) := by
        rw [holderShiftL_timeIntL, dx2L_parabolicShiftL]
      refine HolderSpace.ext fun p ↦ ?_
      simp only [dqH, Eh, hv1q_eq, hzq_eq, map_add, map_sub, map_smul, h1,
        HolderSpace.add_apply, HolderSpace.sub_apply, HolderSpace.smul_apply, smul_eq_mul]
      ring
    have hL_diff : Lq (Eh h) = h⁻¹ • (Lq (parabolicShiftL (h • e0) uq) - Lq uq) - Lq wq := by
      simp only [Eh, map_sub, map_smul]
    rw [hL_diff, hshift_u, hLq_u, hLq_w]
    have hE_int : timeIntL ht one_quarter_le_one (dx2L (Eh h)) =
        (dqH h v1q - zq) - (dqH h v1iq - v1i'q) := by
      rw [hdv1]; abel
    rw [hE_int]
    refine HolderSpace.ext fun p ↦ ?_
    simp only [Err, dqH, HolderSpace.add_apply, HolderSpace.sub_apply, HolderSpace.mul_apply,
      HolderSpace.smul_apply, smul_eq_mul]
    ring
  have hErr_tendsto : Tendsto Err (𝓝[≠] 0) (𝓝 0) := by
    have hdq_eq : ∀ (f f' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ),
        HasSpatialDeriv f f' →
        Tendsto (fun h : ℝ ↦ dqH h (lowH f) - lowH f') (𝓝[≠] 0) (𝓝 0) := fun f f' hf ↦ by
      refine (tendsto_holderLowerL_diffQuot one_quarter_lt_one_half f f' hf).congr fun h ↦ ?_
      simp only [dqH, lowH, map_sub, map_smul, holderLowerL_holderShiftL]
    have hsh_eq : ∀ (f : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ),
        Tendsto (fun h : ℝ ↦ holderShiftL (h • e0) (lowH f) - lowH f) (𝓝[≠] 0) (𝓝 0) :=
      fun f ↦ by
        refine ((tendsto_holderLowerL_shift_sub one_quarter_lt_one_half f).mono_left
          nhdsWithin_le_nhds).congr fun h ↦ ?_
        simp only [lowH, map_sub, holderLowerL_holderShiftL]
    have ht1 : Tendsto (fun h : ℝ ↦ (dqH h aq - a'q) * holderShiftL (h • e0) (dx2L uq))
        (𝓝[≠] 0) (𝓝 0) :=
      tendsto_mul_zero_of_bounded (hdq_eq a a' ha') fun h ↦ by
        simpa using (holderShiftL (h • e0)).le_of_opNorm_le
          (norm_holderShiftL_le (h • e0)) (dx2L uq)
    have ht2 : Tendsto (fun h : ℝ ↦ a'q * (holderShiftL (h • e0) (dx2L uq) - dx2L uq))
        (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_mul_zero a'q ?_
      simpa [uq, lowP, lowH, holderLowerL_dx2L] using hsh_eq (dx2L u)
    have ht3 : Tendsto (fun h : ℝ ↦ dqH h Rq - R'q) (𝓝[≠] 0) (𝓝 0) := hdq_eq R R' hR'
    have ht4 : Tendsto (fun h : ℝ ↦ (dqH h dq - d'q) * holderShiftL (h • e0) v1q)
        (𝓝[≠] 0) (𝓝 0) :=
      tendsto_mul_zero_of_bounded (hdq_eq d₀ d₀' hd₀') fun h ↦ by
        simpa using (holderShiftL (h • e0)).le_of_opNorm_le (norm_holderShiftL_le (h • e0)) v1q
    have ht5 : Tendsto (fun h : ℝ ↦ d'q * (holderShiftL (h • e0) v1q - v1q)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_mul_zero d'q (hsh_eq v₁)
    have ht6 : Tendsto (fun h : ℝ ↦ dq * (dqH h v1iq - v1i'q)) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_mul_zero dq (hdq_eq v1i_s v1i'_s hv1i_sd)
    have hall := ((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6
    simpa [Err] using hall
  have hInit_tendsto : Tendsto (fun h : ℝ ↦ (Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
      (𝓝[≠] 0) (𝓝 0) := by
    have htr_lim := tendsto_ckHolder2_diffQuot one_quarter_le_one g₀ hg₀ hMg hbg
      (uq.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
      (fun x ↦ by
        rw [spatialTrace_apply, parabolicLowerL_apply]
        simpa [spatialTrace_apply] using hu_init x)
      (wq.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
      (fun x ↦ by
        rw [spatialTrace_apply, parabolicLowerL_apply]
        have h := congrArg (fun F : CkHolderSpace 2 (1 / 2) E1 ℝ ↦ F x) hw_tr
        simpa [spatialTrace_apply, g0'_ck] using h)
      (fun h ↦ (parabolicShiftL (h • e0) uq).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)
      (fun h x ↦ by
        rw [spatialTrace_apply, parabolicShiftL_apply, slabSpatialShift_slabMk,
          parabolicLowerL_apply]
        have hpt : x + h • e0 = coord1.symm (coord1 x + h) := by
          rw [map_add, coord1.symm_apply_apply, coord1_symm_apply]
        have hu0 := hu_init (x + h • e0)
        rw [spatialTrace_apply] at hu0
        rw [hu0, hpt, coord1.apply_symm_apply])
    refine htr_lim.congr fun h ↦ ?_
    simp only [Eh, spatialTrace_sub, spatialTrace_smul]
  have hEh_tendsto : Tendsto Eh (𝓝[≠] 0) (𝓝 0) := by
    have hbd : ∀ h : ℝ, h ≠ 0 →
        ‖Eh h‖ ≤ 2 * C_qtr * (‖Err h‖ + ‖(Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) := by
      intro h hh
      have hinv : (euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
          (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0 hlam
          (uniformlyElliptic_oneD fun p ↦ by simpa using ha_low p)).symm
          (dq * timeIntL ht one_quarter_le_one (dx2L (Eh h)) + Err h,
          (Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩) = Eh h :=
        (euclideanCauchyDataCLE_symm_eq_iff ht one_quarter_pos one_quarter_lt_one
          (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0 hlam _ _ _ (Eh h)).2
          ⟨hLq_Eh h hh, rfl⟩
      have h1 : ‖Eh h‖ ≤ C_qtr * (‖dq * timeIntL ht one_quarter_le_one (dx2L (Eh h)) + Err h‖ +
          ‖(Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖) :=
        (congrArg norm hinv.symm).le.trans (le_trans (le_of_eq (by congr 1))
          (hC_qtr (dq * timeIntL ht one_quarter_le_one (dx2L (Eh h)) + Err h)
            ((Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩)))
      have h2 : ‖timeIntL ht one_quarter_le_one (dx2L (Eh h))‖ ≤
          ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) * ‖Eh h‖ := by
        have ht_op : ‖timeIntL (α := (1 / 4 : ℝ≥0)) ht one_quarter_le_one‖ ≤
            (t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ) := by
          convert norm_timeIntL_le (α := (1 / 4 : ℝ≥0)) ht one_quarter_le_one using 2
          norm_num
        exact ((timeIntL ht one_quarter_le_one).le_opNorm _).trans
          (mul_le_mul ht_op (norm_dx2L_le (Eh h)) (norm_nonneg _)
            (add_nonneg (sub_nonneg.2 ht.le) (by positivity)))
      have h3 : ‖dq * timeIntL ht one_quarter_le_one (dx2L (Eh h))‖ ≤
          ‖dq‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) * ‖Eh h‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h4 : ‖dq * timeIntL ht one_quarter_le_one (dx2L (Eh h)) + Err h‖ ≤
          ‖dq‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) * ‖Eh h‖) + ‖Err h‖ :=
        (norm_add_le _ _).trans (add_le_add h3 le_rfl)
      have h5 : C_qtr * (‖dq‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) * ‖Eh h‖)) ≤
          (1 / 2 : ℝ) * ‖Eh h‖ := by
        calc C_qtr * (‖dq‖ * (((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) * ‖Eh h‖))
            = (C_qtr * ‖dq‖ * ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ))) * ‖Eh h‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖Eh h‖ := mul_le_mul_of_nonneg_right hcontr_qtr (norm_nonneg _)
      have h6 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) hCqtr_pos.le)
      linarith
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall hbd) ?_
    have hsum : Tendsto (fun h ↦ 2 * C_qtr *
        (‖Err h‖ + ‖(Eh h).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩‖)) (𝓝[≠] 0) (𝓝 0) := by
      have hE := tendsto_zero_iff_norm_tendsto_zero.1 hErr_tendsto
      have hI := tendsto_zero_iff_norm_tendsto_zero.1 hInit_tendsto
      simpa using (tendsto_const_nhds (x := 2 * C_qtr)).mul (hE.add hI)
    exact hsum
  obtain ⟨hsd_val, hsd_dx1, hsd_dx2, hsd_dt⟩ :=
    HasSpatialDeriv.of_tendsto_parabolic_diffQuot one_half_le_one one_quarter_le_one_half
      (hEh_tendsto.congr fun _ ↦ rfl)
  have hsd_v1 : HasSpatialDeriv v₁ z := by
    rw [hv₁_def]
    exact hv1i_sd.add (hsd_dx2.timeIntL one_half_le_one)
  refine ⟨w, z, ?_, ?_, hw_pde_z, hsd_val, hsd_dx1, hsd_dx2, hsd_dt, hsd_v1⟩
  · intro x; rw [hw_tr]; simp [g0'_ck]
  · intro p; simp [z, v1i'_s, slabLiftL_apply, holderSpaceOfBoundedC1_apply]

end DifferentiateCoupled

/-! ### All-Order Spatial Regularity Bootstrap -/

section AllOrderBootstrap

private lemma smoothUpTo_of_chain {t₀ t₁ : ℝ}
    {F : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ} {n : ℕ}
    (hchain : ∀ k < n, HasSpatialDeriv (F k) (F (k + 1))) :
    ∀ k ≤ n, SmoothUpTo (n - k) (F k) := by
  intro k hk
  generalize hm : n - k = m
  induction m generalizing k with
  | zero => trivial
  | succ m ih =>
    have hlt : k < n := by omega
    exact ⟨F (k + 1), hchain k hlt, ih (k + 1) (by omega) (by omega)⟩

private lemma smoothUpTo_deriv {t₀ t₁ : ℝ} {n : ℕ}
    {f f' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (h : HasSpatialDeriv f f') (hsm : SmoothUpTo (n + 1) f) : SmoothUpTo n f' := by
  rcases hsm with ⟨g, hfg, hgm⟩
  rwa [h.unique hfg]

private lemma contDiff_iteratedDeriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private lemma iteratedDeriv_iteratedDeriv_eq (f : ℝ → ℝ) (i k : ℕ) :
    iteratedDeriv i (iteratedDeriv k f) = iteratedDeriv (i + k) f := by
  induction i with
  | zero => simp [iteratedDeriv_zero]
  | succ i ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma exists_bound_iteratedDeriv_le {f : ℝ → ℝ}
    (hall : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k f x| ≤ M) (N : ℕ) :
    ∃ M ≥ 0, ∀ i ≤ N, ∀ x, |iteratedDeriv i f x| ≤ M := by
  induction N with
  | zero =>
    obtain ⟨M, hM, h0⟩ := hall 0
    exact ⟨M, hM, fun i hi x ↦ by rw [show i = 0 by omega]; exact h0 x⟩
  | succ N ih =>
    obtain ⟨M₁, hM₁, hle⟩ := ih
    obtain ⟨M₂, hM₂, hsucc⟩ := hall (N + 1)
    refine ⟨max M₁ M₂, hM₁.trans (le_max_left _ _), fun i hi x ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact (hle i (Nat.lt_succ_iff.1 hlt) x).trans (le_max_left _ _)
    · exact (hsucc x).trans (le_max_right _ _)

private structure SpatialIter {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (a a' d₀ d₀' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (v₀ u₀ : ℝ → ℝ) (n : ℕ) where
  U : ℕ → ParabolicC2HolderSpace (1 / 2) E1 ℝ ht
  V : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ
  R : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ
  R0 : R 0 = 0
  hU_init : ∀ k ≤ n, ∀ x,
    (U k).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = iteratedDeriv k u₀ (coord1 x)
  hV0_eq : ∀ p, V 0 p = v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
    timeIntL ht one_half_le_one (dx1L one_half_le_one (U 0)) p
  hV_eq : ∀ k ≤ n, ∀ p,
    V (k + 1) p = iteratedDeriv (k + 1) v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
      timeIntL ht one_half_le_one (dx2L (U k)) p
  hPDE : ∀ k ≤ n,
    euclideanParabolicOperatorL one_half_le_one (fun _ _ ↦ a) 0 0 (U k) =
      R k + d₀ * V (k + 1)
  hR_rec : ∀ k < n, ∃ R'_k, HasSpatialDeriv (R k) R'_k ∧
    R (k + 1) = a' * dx2L (U k) + R'_k + d₀' * V (k + 1)
  hV_sd : ∀ k ≤ n, HasSpatialDeriv (V k) (V (k + 1))
  hU_val_sd : ∀ k < n,
    HasSpatialDeriv (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U k))
      (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U (k + 1)))
  hU_dx1_sd : ∀ k < n,
    HasSpatialDeriv (dx1L one_half_le_one (U k)) (dx1L one_half_le_one (U (k + 1)))
  hU_dx2_sd : ∀ k < n, HasSpatialDeriv (dx2L (U k)) (dx2L (U (k + 1)))
  hU_dt_sd : ∀ k < n, HasSpatialDeriv (timeDerivL (U k)) (timeDerivL (U (k + 1)))

private lemma exists_spatialIter_succ {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {γ α c2 C2 lam C_half C_qtr : ℝ}
    (hc2 : 0 < c2) (hlam : 0 < lam) (hChalf_pos : 0 < C_half) (hCqtr_pos : 0 < C_qtr)
    {u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht}
    {v : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (hv_bd : ∀ p, c2 ≤ v p ∧ v p ≤ C2)
    {a a' d₀ d₀' : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ}
    (ha_def : a = γ • holderRpow (-α - 1) v hc2 hv_bd)
    (hd₀_def : d₀ = γ • holderRpow (-γ - 1) v hc2 hv_bd -
      (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_bd * dx1L one_half_le_one u))
    (ha_low : ∀ p, lam ≤ a p)
    (ha' : HasSpatialDeriv a a') (hd₀' : HasSpatialDeriv d₀ d₀')
    (hC_half : ∀ (h_ell : ∀ p (ξ : E1), lam * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun (_ _ : Fin 1) ↦ a p).toQuadraticForm' ξ) f g,
      ‖(euclideanCauchyDataCLE ht one_half_pos one_half_lt_one (fun _ _ ↦ a) 0 0 hlam
        h_ell).symm (f, g)‖ ≤ C_half * (‖f‖ + ‖g‖))
    (hcontr_half : C_half * ‖d₀‖ * ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) ≤ 1 / 2)
    (hC_qtr : ∀ (h_ell : ∀ p (ξ : E1), lam * ‖ξ‖ ^ 2 ≤
        (Matrix.of fun (_ _ : Fin 1) ↦ holderLowerL one_quarter_le_one_half a p).toQuadraticForm' ξ)
      f g,
      ‖(euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
        (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0 hlam h_ell).symm (f, g)‖ ≤
        C_qtr * (‖f‖ + ‖g‖))
    (hcontr_qtr : C_qtr * ‖holderLowerL one_quarter_le_one_half d₀‖ *
      ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) ≤ 1 / 2)
    {v₀ u₀ : ℝ → ℝ} (hv₀ : ContDiff ℝ ∞ v₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hv₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k v₀ x| ≤ M)
    (hu₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k u₀ x| ≤ M)
    {n : ℕ} (st : SpatialIter ht a a' d₀ d₀' v₀ u₀ n)
    (hU0 : st.U 0 = u) (hV0 : st.V 0 = v) :
    ∃ st' : SpatialIter ht a a' d₀ d₀' v₀ u₀ (n + 1),
      (∀ k ≤ n, st'.U k = st.U k) ∧ (∀ k ≤ n + 1, st'.V k = st.V k) := by
  have hV_chain : ∀ k ≤ n + 1, SmoothUpTo (n + 1 - k) (st.V k) :=
    smoothUpTo_of_chain (n := n + 1) fun k hk ↦ st.hV_sd k (Nat.lt_succ_iff.1 hk)
  have hV0_sm : SmoothUpTo (n + 1) v := by
    simpa [hV0] using hV_chain 0 (Nat.zero_le _)
  let F_dx1 : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ :=
    fun k ↦ if k ≤ n then dx1L one_half_le_one (st.U k) else dx2L (st.U n)
  have hF_dx1_chain : ∀ k < n + 1, HasSpatialDeriv (F_dx1 k) (F_dx1 (k + 1)) := fun k hk ↦ by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · simp only [F_dx1, hlt.le, Nat.succ_le_of_lt hlt, ↓reduceIte]
      exact st.hU_dx1_sd k hlt
    · simp only [F_dx1, le_rfl, Nat.not_succ_le_self, ↓reduceIte]
      exact HasSpatialDeriv.dx1L one_half_le_one (st.U k)
  have hdx1_sm : SmoothUpTo (n + 1) (dx1L one_half_le_one u) := by
    have h0 := smoothUpTo_of_chain hF_dx1_chain 0 (Nat.zero_le _)
    simpa [F_dx1, hU0] using h0
  have hdx2_chain : ∀ k ≤ n, SmoothUpTo (n - k) (dx2L (st.U k)) :=
    smoothUpTo_of_chain (F := fun k ↦ dx2L (st.U k)) st.hU_dx2_sd
  have ha_sm : SmoothUpTo (n + 1) a := by
    rw [ha_def]; exact (hV0_sm.holderRpow (-α - 1) hc2 hv_bd).smul γ
  have ha'_sm : SmoothUpTo n a' := smoothUpTo_deriv ha' ha_sm
  have hd₀_sm : SmoothUpTo (n + 1) d₀ := by
    rw [hd₀_def]
    exact ((hV0_sm.holderRpow (-γ - 1) hc2 hv_bd).smul γ).sub
      (((hV0_sm.holderRpow (-α - 2) hc2 hv_bd).mul hdx1_sm).smul (γ * (α + 1)))
  have hd₀'_sm : SmoothUpTo n d₀' := smoothUpTo_deriv hd₀' hd₀_sm
  have hR_sm : ∀ k ≤ n, SmoothUpTo (n + 1 - k) (st.R k) := by
    intro k hk
    induction k with
    | zero => rw [st.R0]; exact SmoothUpTo.zero _
    | succ k ih =>
      obtain ⟨R'_k, hRk, hRsucc⟩ := st.hR_rec k (by omega)
      have hprev : SmoothUpTo ((n - k) + 1) (st.R k) := by
        simpa [show n + 1 - k = (n - k) + 1 by omega] using ih (by omega)
      have hR'_sm : SmoothUpTo (n - k) R'_k := smoothUpTo_deriv hRk hprev
      have hV_k1 : SmoothUpTo (n - k) (st.V (k + 1)) := by
        simpa [show n + 1 - (k + 1) = n - k by omega] using hV_chain (k + 1) (by omega)
      rw [hRsucc, show n + 1 - (k + 1) = n - k by omega]
      exact (((ha'_sm.mono (by omega)).mul (hdx2_chain k (by omega))).add hR'_sm).add
        ((hd₀'_sm.mono (by omega)).mul hV_k1)
  have hRn_sm : SmoothUpTo 1 (st.R n) := by
    simpa [show n + 1 - n = 1 by omega] using hR_sm n le_rfl
  obtain ⟨Rn', hRn', _⟩ := hRn_sm
  obtain ⟨Mg, hMg, hbg_all⟩ := exists_bound_iteratedDeriv_le hu₀_all (n + 5)
  obtain ⟨Mv, hMv, hbv_all⟩ := exists_bound_iteratedDeriv_le hv₀_all (n + 3)
  have hbg : ∀ i ≤ 5, ∀ x, |iteratedDeriv i (iteratedDeriv n u₀) x| ≤ Mg := fun i hi x ↦ by
    rw [iteratedDeriv_iteratedDeriv_eq]
    exact hbg_all (i + n) (by omega) x
  have hbv : ∀ i ≤ 2, ∀ x, |iteratedDeriv i (iteratedDeriv (n + 1) v₀) x| ≤ Mv := fun i hi x ↦ by
    rw [iteratedDeriv_iteratedDeriv_eq]
    exact hbv_all (i + (n + 1)) (by omega) x
  obtain ⟨w, z, hw_init, hz_eq, hw_pde, hsd_val, hsd_dx1, hsd_dx2, hsd_dt, hsd_v1⟩ :=
    differentiate_coupled_parabolic ht hlam hChalf_pos hCqtr_pos a a' d₀ d₀' (st.R n) Rn' ha_low
      ha' hd₀' hRn' (hC_half _) hcontr_half (hC_qtr _) hcontr_qtr (st.U n) (st.V (n + 1))
      (iteratedDeriv n u₀) ((contDiff_iteratedDeriv_of_infty hu₀ n).of_le (by simp)) hMg hbg
      (iteratedDeriv (n + 1) v₀) ((contDiff_iteratedDeriv_of_infty hv₀ (n + 1)).of_le (by simp))
      hMv hbv (st.hU_init n le_rfl) (st.hV_eq n le_rfl) (st.hPDE n le_rfl)
  let U' := Function.update st.U (n + 1) w
  let V' := Function.update st.V (n + 2) z
  let R' := Function.update st.R (n + 1) (a' * dx2L (st.U n) + Rn' + d₀' * st.V (n + 1))
  have hU'_le : ∀ k ≤ n, U' k = st.U k := fun k hk ↦ by
    simp [U', show k ≠ n + 1 by omega]
  have hV'_le : ∀ k ≤ n + 1, V' k = st.V k := fun k hk ↦ by
    simp [V', show k ≠ n + 2 by omega]
  have hR'_le : ∀ k ≤ n, R' k = st.R k := fun k hk ↦ by
    simp [R', show k ≠ n + 1 by omega]
  have hU'_top : U' (n + 1) = w := Function.update_self (n + 1) w st.U
  have hV'_top : V' (n + 2) = z := Function.update_self (n + 2) z st.V
  have hR'_top : R' (n + 1) = a' * dx2L (st.U n) + Rn' + d₀' * st.V (n + 1) :=
    Function.update_self (n + 1) _ st.R
  refine ⟨⟨U', V', R', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hU'_le, hV'_le⟩
  · rw [hR'_le 0 (Nat.zero_le n), st.R0]
  · intro k hk x
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · rw [hU'_le k (Nat.lt_succ_iff.1 hlt)]; exact st.hU_init k (Nat.lt_succ_iff.1 hlt) x
    · rw [hU'_top, hw_init x, ← iteratedDeriv_succ]
  · intro p
    rw [hV'_le 0 (Nat.zero_le _), hU'_le 0 (Nat.zero_le _)]
    exact st.hV0_eq p
  · intro k hk p
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.1 hlt
      rw [hV'_le (k + 1) (by omega), hU'_le k hkn]
      exact st.hV_eq k hkn p
    · rw [hV'_top, hU'_top, hz_eq p, ← iteratedDeriv_succ]
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.1 hlt
      rw [hU'_le k hkn, hR'_le k hkn, hV'_le (k + 1) (by omega)]
      exact st.hPDE k hkn
    · rw [hU'_top, hR'_top, hV'_top]
      exact hw_pde
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · rw [hR'_le k hlt.le, hR'_le (k + 1) (Nat.succ_le_of_lt hlt), hU'_le k hlt.le,
        hV'_le (k + 1) (by omega)]
      exact st.hR_rec k hlt
    · rw [hR'_le k le_rfl, hR'_top, hU'_le k le_rfl, hV'_le (k + 1) le_rfl]
      exact ⟨Rn', hRn', rfl⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hkn : k ≤ n := Nat.lt_succ_iff.1 hlt
      rw [hV'_le k (by omega), hV'_le (k + 1) (by omega)]
      exact st.hV_sd k hkn
    · rw [hV'_le (n + 1) le_rfl, hV'_top]
      exact hsd_v1
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · rw [hU'_le k hlt.le, hU'_le (k + 1) (Nat.succ_le_of_lt hlt)]
      exact st.hU_val_sd k hlt
    · rw [hU'_le k le_rfl, hU'_top]; exact hsd_val
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · rw [hU'_le k hlt.le, hU'_le (k + 1) (Nat.succ_le_of_lt hlt)]
      exact st.hU_dx1_sd k hlt
    · rw [hU'_le k le_rfl, hU'_top]; exact hsd_dx1
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · rw [hU'_le k hlt.le, hU'_le (k + 1) (Nat.succ_le_of_lt hlt)]
      exact st.hU_dx2_sd k hlt
    · rw [hU'_le k le_rfl, hU'_top]; exact hsd_dx2
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · rw [hU'_le k hlt.le, hU'_le (k + 1) (Nat.succ_le_of_lt hlt)]
      exact st.hU_dt_sd k hlt
    · rw [hU'_le k le_rfl, hU'_top]; exact hsd_dt

/-- **All-order spatial regularity bootstrap**: given a local `ParabolicC2HolderSpace (1 / 2)`
solution `(u, v, v₁)` from `C^∞` initial data `(v₀, u₀)` with bounded derivatives of all orders,
constructs sequences `U_seq : ℕ → ParabolicC2HolderSpace (1 / 2) E1 ℝ ht` and
`V_seq : ℕ → HolderSpace (1 / 2) (slab t₀ t₁) ℝ` encoding all spatial derivatives `∂_x^k u` and
`∂_x^k v`, together with all spatial derivative chains, initial traces, and temporal integral
identities. -/
theorem allOrder_spatial_regularity_of_local_solution
    {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    {γ α c2 C2 lam C_half C_qtr : ℝ}
    (hc2 : 0 < c2) (hlam : 0 < lam) (hChalf_pos : 0 < C_half) (hCqtr_pos : 0 < C_qtr)
    (u : ParabolicC2HolderSpace (1 / 2) E1 ℝ ht)
    (v v₁ : HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ)
    (hv_bd : ∀ p, c2 ≤ v p ∧ v p ≤ C2)
    (v₀ u₀ : ℝ → ℝ) (hv₀ : ContDiff ℝ ∞ v₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hv₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k v₀ x| ≤ M)
    (hu₀_all : ∀ k : ℕ, ∃ M ≥ 0, ∀ x, |iteratedDeriv k u₀ x| ≤ M)
    (hu_init : ∀ x, u.spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = u₀ (coord1 x))
    (hv_eq : ∀ p, v p = v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
      timeIntL ht one_half_le_one (dx1L one_half_le_one u) p)
    (hv₁_eq : ∀ p, v₁ p = deriv v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
      timeIntL ht one_half_le_one (dx2L u) p)
    (hvv₁ : HasSpatialDeriv v v₁)
    (ha_low : ∀ p, lam ≤ (γ • holderRpow (-α - 1) v hc2 hv_bd) p)
    (hpde : euclideanParabolicOperatorL one_half_le_one
        (fun _ _ ↦ γ • holderRpow (-α - 1) v hc2 hv_bd) 0 0 u =
      (γ • holderRpow (-γ - 1) v hc2 hv_bd -
        (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_bd * dx1L one_half_le_one u)) * v₁)
    (hC_half : ∀ f g,
      ‖(euclideanCauchyDataCLE ht one_half_pos one_half_lt_one
        (fun _ _ ↦ γ • holderRpow (-α - 1) v hc2 hv_bd) 0 0 hlam
        (uniformlyElliptic_oneD ha_low)).symm (f, g)‖ ≤ C_half * (‖f‖ + ‖g‖))
    (hcontr_half : C_half * ‖γ • holderRpow (-γ - 1) v hc2 hv_bd -
      (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_bd * dx1L one_half_le_one u)‖ *
      ((t₁ - t₀) + (t₁ - t₀) ^ (3 / 4 : ℝ)) ≤ 1 / 2)
    (hC_qtr : ∀ f g,
      ‖(euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
        (fun _ _ ↦ holderLowerL one_quarter_le_one_half (γ • holderRpow (-α - 1) v hc2 hv_bd))
        0 0 hlam (uniformlyElliptic_oneD fun p ↦ by simpa using ha_low p)).symm (f, g)‖ ≤
        C_qtr * (‖f‖ + ‖g‖))
    (hcontr_qtr : C_qtr * ‖holderLowerL one_quarter_le_one_half
      (γ • holderRpow (-γ - 1) v hc2 hv_bd -
        (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_bd * dx1L one_half_le_one u))‖ *
      ((t₁ - t₀) + (t₁ - t₀) ^ (7 / 8 : ℝ)) ≤ 1 / 2) :
    ∃ (U_seq : ℕ → ParabolicC2HolderSpace (1 / 2) E1 ℝ ht)
      (V_seq : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ),
      U_seq 0 = u ∧
      V_seq 0 = v ∧
      V_seq 1 = v₁ ∧
      (∀ k x, (U_seq k).spatialTrace ⟨t₀, left_mem_Icc.2 ht.le⟩ x = iteratedDeriv k u₀ (coord1 x)) ∧
      (∀ k p, V_seq k p = iteratedDeriv k v₀ (coord1 (p : ParabolicSpaceTime E1).space) +
        timeIntL ht one_half_le_one (dx1L one_half_le_one (U_seq k)) p) ∧
      (∀ k, HasSpatialDeriv (V_seq k) (V_seq (k + 1))) ∧
      (∀ k, HasSpatialDeriv (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k))
        (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq (k + 1)))) ∧
      (∀ k, HasSpatialDeriv (dx1L one_half_le_one (U_seq k))
        (dx1L one_half_le_one (U_seq (k + 1)))) ∧
      (∀ k, HasSpatialDeriv (dx2L (U_seq k)) (dx2L (U_seq (k + 1)))) ∧
      (∀ k, HasSpatialDeriv (timeDerivL (U_seq k)) (timeDerivL (U_seq (k + 1)))) ∧
      (∀ k, ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq (k + 1)) =
        dx1L one_half_le_one (U_seq k)) ∧
      (∀ k, dx1L one_half_le_one (U_seq (k + 1)) = dx2L (U_seq k)) := by
  let a := γ • holderRpow (-α - 1) v hc2 hv_bd
  let d₀ := γ • holderRpow (-γ - 1) v hc2 hv_bd -
    (γ * (α + 1)) • (holderRpow (-α - 2) v hc2 hv_bd * dx1L one_half_le_one u)
  let a' := γ • ((-α - 1) • (holderRpow (-α - 1 - 1) v hc2 hv_bd * v₁))
  let d₀' := γ • ((-γ - 1) • (holderRpow (-γ - 1 - 1) v hc2 hv_bd * v₁)) -
    (γ * (α + 1)) • (((-α - 2) • (holderRpow (-α - 2 - 1) v hc2 hv_bd * v₁)) *
      dx1L one_half_le_one u + holderRpow (-α - 2) v hc2 hv_bd * dx2L u)
  have ha' : HasSpatialDeriv a a' := (hvv₁.holderRpow (-α - 1) hc2 hv_bd).smul γ
  have hd₀' : HasSpatialDeriv d₀ d₀' :=
    ((hvv₁.holderRpow (-γ - 1) hc2 hv_bd).smul γ).sub
      (((hvv₁.holderRpow (-α - 2) hc2 hv_bd).mul
        (HasSpatialDeriv.dx1L one_half_le_one u)).smul (γ * (α + 1)))
  have hC_half' : ∀ (h_ell : ∀ p (ξ : E1), lam * ‖ξ‖ ^ 2 ≤
      (Matrix.of fun (_ _ : Fin 1) ↦ a p).toQuadraticForm' ξ) f g,
      ‖(euclideanCauchyDataCLE ht one_half_pos one_half_lt_one (fun _ _ ↦ a) 0 0 hlam
        h_ell).symm (f, g)‖ ≤ C_half * (‖f‖ + ‖g‖) :=
    fun _ f g ↦ le_trans (le_of_eq (by congr 1)) (hC_half f g)
  have hC_qtr' : ∀ (h_ell : ∀ p (ξ : E1), lam * ‖ξ‖ ^ 2 ≤
      (Matrix.of fun (_ _ : Fin 1) ↦ holderLowerL one_quarter_le_one_half a p).toQuadraticForm' ξ)
      f g,
      ‖(euclideanCauchyDataCLE ht one_quarter_pos one_quarter_lt_one
        (fun _ _ ↦ holderLowerL one_quarter_le_one_half a) 0 0 hlam h_ell).symm (f, g)‖ ≤
        C_qtr * (‖f‖ + ‖g‖) :=
    fun _ f g ↦ le_trans (le_of_eq (by congr 1)) (hC_qtr f g)
  have ha_low' : ∀ p, lam ≤ a p := ha_low
  let base : {st : SpatialIter ht a a' d₀ d₀' v₀ u₀ 0 // st.U 0 = u ∧ st.V 0 = v} :=
    ⟨⟨fun _ ↦ u, fun k ↦ if k = 0 then v else v₁, fun _ ↦ 0, rfl,
      fun k hk x ↦ by
        rw [show k = 0 by omega]; simpa [iteratedDeriv_zero] using hu_init x,
      fun p ↦ by simpa using hv_eq p,
      fun k hk p ↦ by
        rw [show k = 0 by omega]; simpa [iteratedDeriv_one] using hv₁_eq p,
      fun k hk ↦ by
        rw [show k = 0 by omega]; simpa [a, d₀] using hpde,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun k hk ↦ by
        rw [show k = 0 by omega]; simpa using hvv₁,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  let step : ∀ n, {st : SpatialIter ht a a' d₀ d₀' v₀ u₀ n // st.U 0 = u ∧ st.V 0 = v} →
      {st' : SpatialIter ht a a' d₀ d₀' v₀ u₀ (n + 1) // st'.U 0 = u ∧ st'.V 0 = v} :=
    fun n ⟨st, hU0, hV0⟩ ↦
      let hex := exists_spatialIter_succ (a := a) (d₀ := d₀) ht hc2 hlam hChalf_pos hCqtr_pos
        hv_bd rfl rfl ha_low' ha' hd₀' hC_half' hcontr_half hC_qtr' hcontr_qtr
        hv₀ hu₀ hv₀_all hu₀_all st hU0 hV0
      let st' := Classical.choose hex
      let hsp := Classical.choose_spec hex
      ⟨st', (hsp.1 0 (Nat.zero_le n)).trans hU0, (hsp.2 0 (Nat.zero_le _)).trans hV0⟩
  let chain : ∀ n, {st : SpatialIter ht a a' d₀ d₀' v₀ u₀ n // st.U 0 = u ∧ st.V 0 = v} :=
    Nat.rec base step
  have hstep_U : ∀ n k, k ≤ n → (chain (n + 1)).1.U k = (chain n).1.U k := fun n k hk ↦
    (Classical.choose_spec (exists_spatialIter_succ (a := a) (d₀ := d₀) ht hc2 hlam hChalf_pos
      hCqtr_pos hv_bd rfl rfl ha_low' ha' hd₀' hC_half' hcontr_half hC_qtr' hcontr_qtr
      hv₀ hu₀ hv₀_all hu₀_all (chain n).1 (chain n).2.1 (chain n).2.2)).1 k hk
  have hstep_V : ∀ n k, k ≤ n + 1 → (chain (n + 1)).1.V k = (chain n).1.V k := fun n k hk ↦
    (Classical.choose_spec (exists_spatialIter_succ (a := a) (d₀ := d₀) ht hc2 hlam hChalf_pos
      hCqtr_pos hv_bd rfl rfl ha_low' ha' hd₀' hC_half' hcontr_half hC_qtr' hcontr_qtr
      hv₀ hu₀ hv₀_all hu₀_all (chain n).1 (chain n).2.1 (chain n).2.2)).2 k hk
  let U_seq : ℕ → ParabolicC2HolderSpace (1 / 2) E1 ℝ ht := fun k ↦ (chain k).1.U k
  let V_seq : ℕ → HolderSpace (1 / 2) (slab (E := E1) t₀ t₁) ℝ := fun k ↦ (chain k).1.V k
  have hval_sd : ∀ k, HasSpatialDeriv
      (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq k))
      (ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq (k + 1))) := fun k ↦ by
    have h := (chain (k + 1)).1.hU_val_sd k (Nat.lt_succ_self k)
    rwa [hstep_U k k le_rfl] at h
  have hdx1_sd : ∀ k, HasSpatialDeriv (dx1L one_half_le_one (U_seq k))
      (dx1L one_half_le_one (U_seq (k + 1))) := fun k ↦ by
    have h := (chain (k + 1)).1.hU_dx1_sd k (Nat.lt_succ_self k)
    rwa [hstep_U k k le_rfl] at h
  have hval_eq : ∀ k, ParabolicC2HolderSpace.valueHolderL one_half_le_one (U_seq (k + 1)) =
      dx1L one_half_le_one (U_seq k) := fun k ↦
    (hval_sd k).unique (HasSpatialDeriv.valueHolderL one_half_le_one (U_seq k))
  have hdx1_eq : ∀ k, dx1L one_half_le_one (U_seq (k + 1)) = dx2L (U_seq k) := fun k ↦
    (hdx1_sd k).unique (HasSpatialDeriv.dx1L one_half_le_one (U_seq k))
  refine ⟨U_seq, V_seq, rfl, rfl, ?_, ?_, ?_, ?_, hval_sd, hdx1_sd, ?_, ?_, hval_eq, hdx1_eq⟩
  · exact (hstep_V 0 1 le_rfl).trans rfl
  · exact fun k x ↦ (chain k).1.hU_init k le_rfl x
  · intro k p
    cases k with
    | zero => simpa [U_seq, V_seq, iteratedDeriv_zero] using (chain 0).1.hV0_eq p
    | succ k =>
      have h := (chain k).1.hV_eq k le_rfl p
      rw [← hstep_V k (k + 1) le_rfl] at h
      rw [hdx1_eq k]
      exact h
  · intro k
    have h := (chain k).1.hV_sd k le_rfl
    rwa [← hstep_V k (k + 1) le_rfl] at h
  · intro k
    have h := (chain (k + 1)).1.hU_dx2_sd k (Nat.lt_succ_self k)
    rwa [hstep_U k k le_rfl] at h
  · intro k
    have h := (chain (k + 1)).1.hU_dt_sd k (Nat.lt_succ_self k)
    rwa [hstep_U k k le_rfl] at h

end AllOrderBootstrap

end CompressibleNavierStokes

end
