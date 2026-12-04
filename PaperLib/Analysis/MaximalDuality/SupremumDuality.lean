module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.Duality

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Exact $L^p$ Duality for Suprema, $r$-Variations, and Jump Counts

Exact $L^p$ duality for finite suprema, $r$-variational seminorms (`eRVariation`, reusing
`ePVariationOn`), and linearly-ordered $\lambda$-jump counts (`eJumpCount`,
`IsAdmissibleJumpWeight`).

## Main declarations

- `MeasureTheory.eLpNorm_iSup_eq_iSup_sum_integral`,
  `MeasureTheory.eLpNorm_iSup_op_le_of_sum_adjoint_le`,
  `MeasureTheory.eLpNorm_iSup_op_le_of_sum_adjoint_two_le`,
  `MeasureTheory.iSup_eLpNorm_iSup_op_eq_iSup_sum_adjoint`.
- `MeasureTheory.eRVariation`, `MeasureTheory.StrictChain`,
  `MeasureTheory.eRVariation_eq_iSup_strictChain`, `MeasureTheory.aemeasurable_eRVariation`,
  `MeasureTheory.eLpNorm_eRVariation_eq_iSup_sum_integral`,
  `MeasureTheory.eLpNorm_eRVariation_op_le_of_sum_adjoint_le`,
  `MeasureTheory.eLpNorm_eRVariation_op_le_of_sum_adjoint_two_le`,
  `MeasureTheory.iSup_eLpNorm_eRVariation_op_eq_iSup_sum_adjoint`.
- `MeasureTheory.IsOrderedJumpChain`, `MeasureTheory.eJumpCount`, `MeasureTheory.JumpChain`,
  `MeasureTheory.jumpChainSet`, `MeasureTheory.IsAdmissibleJumpWeight`,
  `MeasureTheory.eLpNorm_eJumpCount_rpow_half_eq_iSup_weight`,
  `MeasureTheory.eLpNorm_mul_eJumpCount_rpow_half_eq_mul_iSup_weight`,
  `MeasureTheory.eLpNorm_eJumpCount_op_le_iff_weight_le`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Topology

namespace MeasureTheory

/-! ### Private analytic helpers and unified mixed-norm duality engine -/

private lemma enorm_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal x := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hx]

private lemma enorm_conj_complex (z : ℂ) : ‖conj z‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]

private lemma ofReal_mul_inv_cancel_left {s : ℝ} (hs : 0 < s) (a : ℝ≥0∞) :
    ENNReal.ofReal s * (ENNReal.ofReal s⁻¹ * a) = a := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

private lemma ellr_const_mul {m : ℕ} {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) (f : Fin m → ℝ≥0∞) :
    (∑ j : Fin m, (c * f j) ^ q) ^ (1 / q) = c * (∑ j : Fin m, f j ^ q) ^ (1 / q) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← Finset.mul_sum,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one]

private lemma sum_sum_integral {α κ : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype κ]
    {m : κ → ℕ} {f : (k : κ) → Fin (m k) → α → ℂ} (hf : ∀ k j, Integrable (f k j) μ) :
    ∑ k : κ, ∑ j : Fin (m k), ∫ x, f k j x ∂μ = ∫ x, ∑ k : κ, ∑ j : Fin (m k), f k j x ∂μ := by
  simp_rw [← integral_finsetSum _ fun j _ ↦ hf _ j]
  exact (integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hf k j).symm

private lemma exists_measurable_argmax_partition {α : Type*} [MeasurableSpace α] {n : ℕ}
    (hn : 0 < n) (v : Fin n → α → ℝ) (hv : ∀ k, Measurable (v k)) :
    ∃ A : Fin n → Set α, (∀ k, MeasurableSet (A k)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      (∀ x, ∃ k, x ∈ A k) ∧ (∀ k x, x ∈ A k → ∀ j, v j x ≤ v k x) := by
  let A : Fin n → Set α := fun k ↦
    (⋂ j : Fin n, {x | v j x ≤ v k x}) ∩ ⋂ j : Fin n, ⋂ (_ : j < k), {x | v j x < v k x}
  refine ⟨A, fun k ↦ (MeasurableSet.iInter fun j ↦ measurableSet_le (hv j) (hv k)).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hv j) (hv k)),
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, fun x ↦ ?_,
    fun k x hx j ↦ Set.mem_iInter.mp hx.1 j⟩
  · simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx₁ hx₂
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ (hx₂.2 k₁ h).not_ge (hx₁.1 k₂))
      (fun h ↦ (hx₁.2 k₂ h).not_ge (hx₂.1 k₁))
  · obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v j x) ⟨⟨0, hn⟩, by simp⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ ∀ j, v j x ≤ v k x
    have hS : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨by simp, fun j ↦ hm j (by simp)⟩⟩
    have hmin := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    exact ⟨S.min' hS, Set.mem_iInter.mpr hmin, Set.mem_iInter.mpr fun j ↦
      Set.mem_iInter.mpr fun hj ↦ lt_of_le_of_ne (hmin j) fun heq ↦ hj.not_ge (Finset.min'_le S j
        (Finset.mem_filter.mpr ⟨by simp, fun i ↦ (hmin i).trans_eq heq.symm⟩))⟩

private lemma lintegral_mul_le_eLpNorm_mul_eLpNorm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p p' : ℝ≥0∞} [p.HolderConjugate p'] (u v : α → ℝ≥0∞) :
    ∫⁻ x, u x * v x ∂μ ≤ eLpNorm u p μ * eLpNorm v p' μ := by
  refine le_trans ?_
    (eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (p := p) (q := p') (r := 1) zero_lt_one)
  simpa only [eNorm_eq_self, Pi.mul_apply] using
    lintegral_eNorm_le_eLpNorm_one (f := u * v) (μ := μ)

private lemma eLpNorm_le_of_enorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {f : α → ℂ} {g : α → ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ g x) : eLpNorm f p μ ≤ eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · exact eLpNorm_mono_eNorm_ae hf (hfg.mono fun _ hx ↦ by simpa only [eNorm_eq_self] using hx)
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]; exact le_top

private lemma le_mul_of_unit_bound {X : Type*} [SMul ℂ X] {N M : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hN_top : ∀ x, N x ≠ ∞) (hN_zero : ∀ x, N x = 0 → M x = 0)
    (hN_smul : ∀ (t : ℝ), 0 < t → ∀ x, N ((t : ℂ) • x) = ENNReal.ofReal t * N x)
    (hM_smul : ∀ (t : ℝ), 0 < t → ∀ x, M ((t : ℂ) • x) = ENNReal.ofReal t * M x)
    (hunit : ∀ x, N x ≤ 1 → M x ≤ C) (x : X) : M x ≤ C * N x := by
  rcases eq_or_ne (N x) 0 with h0 | h0; · rw [hN_zero x h0]; exact zero_le
  set t : ℝ := (N x).toReal; have ht : 0 < t := ENNReal.toReal_pos h0 (hN_top x)
  have hteq : ENNReal.ofReal t = N x := ENNReal.ofReal_toReal (hN_top x)
  have hC := hunit (((t⁻¹ : ℝ) : ℂ) • x) (by
    rw [hN_smul _ (inv_pos.mpr ht), ← hteq, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
      inv_mul_cancel₀ ht.ne', ENNReal.ofReal_one])
  rw [hM_smul _ (inv_pos.mpr ht)] at hC
  exact (ofReal_mul_inv_cancel_left ht (M x)).symm.le.trans
    ((mul_le_mul_right hC _).trans_eq (by rw [hteq, mul_comm]))

private lemma rpow_sum_rpow_le_sum {κ : Type*} (s : Finset κ) {q : ℝ} (hq : 1 ≤ q)
    (a : κ → ℝ≥0∞) : (∑ j ∈ s, a j ^ q) ^ (1 / q) ≤ ∑ j ∈ s, a j := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hpow : ∀ b : ℝ≥0∞, b ^ q = b * b ^ (q - 1) := fun b ↦ by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hq), ENNReal.rpow_one]
  refine (ENNReal.rpow_le_rpow (show ∑ j ∈ s, a j ^ q ≤ (∑ j ∈ s, a j) ^ q by
    simp_rw [hpow, Finset.sum_mul]; exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_right
      (ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ ↦ zero_le) hj) (sub_nonneg.mpr hq)) _)
    (one_div_nonneg.mpr hq0.le)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one])

private noncomputable def conjAdjointCLM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ star (ContinuousLinearMap.adjoint T (star g))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    ‖ContinuousLinearMap.adjoint T‖ fun g ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_star] using
        (ContinuousLinearMap.adjoint T).le_opNorm (star g)

private lemma conjAdjointCLM_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (g : Lp ℂ 2 μ) :
    (conjAdjointCLM T g : α → ℂ) =ᵐ[μ] fun x ↦ conj (ContinuousLinearMap.adjoint T (star g) x) :=
  Lp.coeFn_star (ContinuousLinearMap.adjoint T (star g))

private lemma integral_mul_conjAdjointCLM {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f g : Lp ℂ 2 μ) :
    ∫ x, T f x * g x ∂μ = ∫ x, f x * conjAdjointCLM T g x ∂μ := by
  have h1 : ∫ x, T f x * g x ∂μ = ∫ x, ⟪star g x, T f x⟫_ℂ ∂μ :=
    integral_congr_ae ((Lp.coeFn_star g).mono fun _ hx ↦ by
      simp only [RCLike.inner_apply, hx, Pi.star_apply, RCLike.star_def, Complex.conj_conj])
  rw [h1, ← L2.inner_def, ← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  exact integral_congr_ae ((conjAdjointCLM_coeFn T g).mono fun _ hx ↦ by
    simp only [RCLike.inner_apply, hx])

private lemma enorm_le_ellr_weight {α κ : Type*} [Fintype κ] {m : κ → ℕ} {r' : ℝ}
    (hr'_pos : 0 < r') (g : (k : κ) → Fin (m k) → α → ℂ) (k : κ) (j : Fin (m k)) (x : α) :
    ‖g k j x‖ₑ ≤ ∑ k' : κ, (∑ j' : Fin (m k'), ‖g k' j' x‖ₑ ^ r') ^ (1 / r') := by
  rw [show ‖g k j x‖ₑ = (‖g k j x‖ₑ ^ r') ^ (1 / r') by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr'_pos.ne', ENNReal.rpow_one]]
  exact (ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j' : Fin (m k) ↦ ‖g k j' x‖ₑ ^ r')
    (fun _ _ ↦ zero_le) (Finset.mem_univ j)) (one_div_nonneg.mpr hr'_pos.le)).trans
    (Finset.single_le_sum (f := fun k' : κ ↦ (∑ j' : Fin (m k'), ‖g k' j' x‖ₑ ^ r') ^ (1 / r'))
      (fun _ _ ↦ zero_le) (Finset.mem_univ k))

private lemma aestronglyMeasurable_ellr_sum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype κ] {m : κ → ℕ} {r' : ℝ} {g : (k : κ) → Fin (m k) → α → ℂ}
    (hg : ∀ k j, AEStronglyMeasurable (g k j) μ) :
    AEStronglyMeasurable
      (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) μ :=
  (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
    (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (hg k j).eNorm.pow_const r').pow_const (1 / r')).aestronglyMeasurable

private lemma memLp_of_ellr_le_one {α κ : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype κ]
    {p' : ℝ≥0∞} {m : κ → ℕ} {r' : ℝ} (hr'_pos : 0 < r') {g : (k : κ) → Fin (m k) → α → ℂ}
    (hg_meas : ∀ k j, AEStronglyMeasurable (g k j) μ)
    (hg_norm : eLpNorm (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1)
    (k : κ) (j : Fin (m k)) : MemLp (g k j) p' μ :=
  (eLpNorm_le_of_enorm_le (hg_meas k j) (ae_of_all _ (enorm_le_ellr_weight hr'_pos g k j))).trans_lt
    (hg_norm.trans_lt ENNReal.one_lt_top)

private noncomputable def ellrDualVec {n : ℕ} (r : ℝ) (z : Fin n → ℂ) (j : Fin n) : ℂ :=
  let V := (∑ i : Fin n, ‖z i‖ ^ r) ^ (1 / r)
  if V = 0 ∨ z j = 0 then 0 else ((‖z j‖ ^ (r - 2) / V ^ (r - 1) : ℝ) : ℂ) * conj (z j)

private lemma ellrDualVec_spec {n : ℕ} {r r' : ℝ} (hr : r.HolderConjugate r') (z : Fin n → ℂ) :
    (∑ j : Fin n, z j * ellrDualVec r z j = (((∑ i : Fin n, ‖z i‖ ^ r) ^ (1 / r) : ℝ) : ℂ)) ∧
      (∑ j : Fin n, ‖ellrDualVec r z j‖ₑ ^ r') ^ (1 / r') ≤ 1 := by
  set V : ℝ := (∑ i : Fin n, ‖z i‖ ^ r) ^ (1 / r)
  have hr_pos : 0 < r := hr.pos; have hr'_pos : 0 < r' := hr.symm.pos
  have hV_rpow : V ^ r = ∑ i : Fin n, ‖z i‖ ^ r := by
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  by_cases hv0 : V = 0
  · have hsr0 : ∑ i : Fin n, ‖z i‖ ^ r = 0 := by rw [← hV_rpow, hv0, Real.zero_rpow hr_pos.ne']
    have hz0 : ∀ j, z j = 0 := fun j ↦ norm_eq_zero.mp <|
      (Real.rpow_eq_zero (norm_nonneg _) hr_pos.ne').mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hsr0 j (Finset.mem_univ j)
    have hu0 : ∀ j, ellrDualVec r z j = 0 := fun j ↦ by simp [ellrDualVec, hz0 j]
    exact ⟨by simp [hv0, hz0], by simp [hu0, ENNReal.zero_rpow_of_pos hr'_pos, inv_pos.mpr hr'_pos]⟩
  · have hv_pos : 0 < V := lt_of_le_of_ne
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _) (Ne.symm hv0)
    have hrr' : (r - 1) * r' = r := by
      have h1 := hr.inv_add_inv_eq_one; have := hr_pos.ne'; have := hr'_pos.ne'
      field_simp at h1 ⊢; linarith
    refine ⟨?_, ?_⟩
    · simp_rw [show ∀ j, z j * ellrDualVec r z j = (((‖z j‖ ^ r / V ^ (r - 1)) : ℝ) : ℂ) from
        fun j ↦ by
          dsimp only [ellrDualVec]; split_ifs with h0
          · exact h0.elim (absurd · hv0) fun h ↦ by simp [h, Real.zero_rpow hr_pos.ne']
          · push Not at h0; have hd : 0 < ‖z j‖ := norm_pos_iff.mpr h0.2
            rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
            congr 1; rw [← Real.rpow_two, div_mul_eq_mul_div, ← Real.rpow_add hd, sub_add_cancel]]
      rw [← Complex.ofReal_sum, ← Finset.sum_div, ← hV_rpow,
        show V ^ r = V ^ (r - 1) * V by rw [← Real.rpow_add_one hv_pos.ne', sub_add_cancel]]
      exact congrArg Complex.ofReal (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hv_pos _).ne')
    · rw [show ∑ j : Fin n, ‖ellrDualVec r z j‖ₑ ^ r' = 1 by
        rw [show ∑ j : Fin n, ‖ellrDualVec r z j‖ₑ ^ r' =
            ENNReal.ofReal (∑ j : Fin n, ‖ellrDualVec r z j‖ ^ r') by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le]]
        simp_rw [show ∀ j, ‖ellrDualVec r z j‖ ^ r' = ‖z j‖ ^ r / V ^ r from fun j ↦ by
          dsimp only [ellrDualVec]; split_ifs with h0
          · exact h0.elim (absurd · hv0) fun h ↦ by
              simp [h, Real.zero_rpow hr'_pos.ne', Real.zero_rpow hr_pos.ne']
          · push Not at h0; have hd : 0 < ‖z j‖ := norm_pos_iff.mpr h0.2
            rw [show ‖((‖z j‖ ^ (r - 2) / V ^ (r - 1) : ℝ) : ℂ) * conj (z j)‖ =
                ‖z j‖ ^ (r - 1) / V ^ (r - 1) by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                Complex.norm_conj, div_mul_eq_mul_div, ← Real.rpow_add_one hd.ne']; ring_nf,
              Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _),
              ← Real.rpow_mul hv_pos.le, hrr']]
        rw [← Finset.sum_div, ← hV_rpow, div_self (Real.rpow_pos_of_pos hv_pos _).ne',
          ENNReal.ofReal_one], ENNReal.one_rpow]

private lemma eLpNorm_iSup_ellr_eq_iSup_sum_integral {α κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Fintype κ] {p p' : ℝ≥0∞} [hp : p.HolderConjugate p']
    {r r' : ℝ} (hr : r.HolderConjugate r') {m : κ → ℕ} (D : (k : κ) → Fin (m k) → α → ℂ)
    (hD : ∀ k j, MemLp (D k j) p μ) :
    eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖D k j x‖ₑ ^ r) ^ (1 / r)) p μ =
      ⨆ (g : (k : κ) → Fin (m k) → α → ℂ) (_ : ∀ k j, AEStronglyMeasurable (g k j) μ)
        (_ : eLpNorm (fun x ↦ ∑ k : κ,
          (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
        ‖∑ k : κ, ∑ j : Fin (m k), ∫ x, D k j x * g k j x ∂μ‖ₑ := by
  classical
  have hr_pos : 0 < r := hr.pos; have hr'_pos : 0 < r' := hr.symm.pos
  set RHS := ⨆ (g : (k : κ) → Fin (m k) → α → ℂ) (_ : ∀ k j, AEStronglyMeasurable (g k j) μ)
    (_ : eLpNorm (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
    ‖∑ k : κ, ∑ j : Fin (m k), ∫ x, D k j x * g k j x ∂μ‖ₑ
  refine le_antisymm ?_ (iSup_le fun g ↦ iSup_le fun hg_meas ↦ iSup_le fun hg_norm ↦ ?_)
  · rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
    let D' : (k : κ) → Fin (m k) → α → ℂ := fun k j ↦ (hD k j).aestronglyMeasurable.mk (D k j)
    have hD'm : ∀ k j, StronglyMeasurable (D' k j) := fun k j ↦
      (hD k j).aestronglyMeasurable.stronglyMeasurable_mk
    have hDD' : ∀ k j, D k j =ᵐ[μ] D' k j := fun k j ↦ (hD k j).aestronglyMeasurable.ae_eq_mk
    let n := Fintype.card κ; let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
    let V : κ → α → ℝ := fun k x ↦ (∑ j : Fin (m k), ‖D' k j x‖ ^ r) ^ (1 / r)
    have hV_ofReal : ∀ k x, ENNReal.ofReal (V k x) =
        (∑ j : Fin (m k), ‖D' k j x‖ₑ ^ r) ^ (1 / r) := fun k x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact congrArg (· ^ (1 / r)) (Finset.sum_congr rfl fun j _ ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le])
    have hVm : ∀ k, Measurable (V k) := fun k ↦ (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (hD'm k j).norm.measurable.pow_const r).pow_const (1 / r)
    obtain ⟨A, hAm, hAdisj, hAcov, hAmax⟩ :=
      exists_measurable_argmax_partition Fintype.card_pos (fun i x ↦ V (e i) x) (fun i ↦ hVm (e i))
    let H : α → ℂ := fun x ↦ ((∑ i : Fin n, (A i).indicator (V (e i)) x : ℝ) : ℂ)
    have hH_at : ∀ x i₀, x ∈ A i₀ → H x = ((V (e i₀) x : ℝ) : ℂ) := fun x i₀ hi₀ ↦
      congrArg Complex.ofReal <| by
        rw [Finset.sum_eq_single i₀ (fun _ _ hne ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hAdisj hne.symm) hi₀) _) (by simp), Set.indicator_of_mem hi₀]
    have hH_enorm : ∀ x, ‖H x‖ₑ = ⨆ k : κ, (∑ j : Fin (m k), ‖D' k j x‖ₑ ^ r) ^ (1 / r) :=
      fun x ↦ by
        obtain ⟨i₀, hi₀⟩ := hAcov x
        rw [hH_at x i₀ hi₀, enorm_ofReal_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)]
        refine le_antisymm (hV_ofReal (e i₀) x ▸ le_iSup (fun k : κ ↦
            (∑ j : Fin (m k), ‖D' k j x‖ₑ ^ r) ^ (1 / r)) (e i₀)) (iSup_le fun k ↦ by
          rw [← hV_ofReal]; refine ENNReal.ofReal_le_ofReal ?_
          simpa only [Equiv.apply_symm_apply] using hAmax i₀ x hi₀ (e.symm k))
    have hHm : StronglyMeasurable H := Complex.continuous_ofReal.comp_stronglyMeasurable <|
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hVm (e i)).stronglyMeasurable.indicator (hAm i)
    have hH_mem : MemLp H p μ := (eLpNorm_le_of_enorm_le hHm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [hH_enorm]; exact iSup_le fun k ↦ (rpow_sum_rpow_le_sum Finset.univ hr.lt.le _).trans
          (Finset.single_le_sum (f := fun k' : κ ↦ ∑ j : Fin (m k'), ‖D' k' j x‖ₑ)
            (fun _ _ ↦ zero_le) (Finset.mem_univ k)))).trans_lt
      (memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ by
        rw [memLp_iff, eLpNorm_eNorm _ (hD'm k j).aestronglyMeasurable]
        exact (hD k j).ae_eq (hDD' k j))
    have hH_ae : (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖D k j x‖ₑ ^ r) ^ (1 / r)) =ᵐ[μ]
        fun x ↦ ‖H x‖ₑ := (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hDD' k)).mono fun x hx ↦ by
      dsimp only; rw [hH_enorm]; exact iSup_congr fun k ↦ congrArg (· ^ (1 / r))
        (Finset.sum_congr rfl fun j _ ↦ by rw [hx k j])
    rw [eLpNorm_congr_ae hH_ae, eLpNorm_eNorm H hHm.aestronglyMeasurable]
    refine hH_mem.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := p') fun φ hφ ↦ ?_
    rcases eq_or_ne (eLpNorm φ p' μ) 0 with hφ0 | hφ0
    · rw [integral_congr_ae (((eLpNorm_eq_zero_iff hp.symm.ne_zero).mp hφ0).mono
        fun x hx ↦ by rw [show φ x = 0 from hx, mul_zero]), integral_zero]; simp
    have hφtop : eLpNorm φ p' μ ≠ ∞ := hφ.eLpNorm_lt_top.ne
    set s : ℝ := (eLpNorm φ p' μ).toReal
    have hs_pos : 0 < s := ENNReal.toReal_pos hφ0 hφtop
    have hs_eq : ENNReal.ofReal s = eLpNorm φ p' μ := ENNReal.ofReal_toReal hφtop
    let u : (k : κ) → Fin (m k) → α → ℂ := fun k j x ↦ ellrDualVec r (fun i ↦ D' k i x) j
    let g : (k : κ) → Fin (m k) → α → ℂ := fun k j x ↦
      ((s⁻¹ : ℝ) : ℂ) * (A (e.symm k)).indicator (fun y ↦ u k j y * φ y) x
    have hg_meas : ∀ k j, AEStronglyMeasurable (g k j) μ := fun k j ↦ (stronglyMeasurable_const.mul
      (((StronglyMeasurable.ite ((measurableSet_eq_fun (hVm k) measurable_const).union
          (measurableSet_eq_fun (hD'm k j).measurable measurable_const)) stronglyMeasurable_const
        ((Complex.continuous_ofReal.comp_stronglyMeasurable (((hD'm k j).norm.measurable.pow_const
            (r - 2)).div ((hVm k).pow_const (r - 1))).stronglyMeasurable).mul
          (Complex.continuous_conj.comp_stronglyMeasurable (hD'm k j)))).mul
        φ.stronglyMeasurable).indicator (hAm (e.symm k)))).aestronglyMeasurable
    have hg_norm : eLpNorm (fun x ↦ ∑ k : κ,
        (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1 := by
      refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_ellr_sum hg_meas) (ae_of_all _ fun x ↦ ?_)
        : _ ≤ eLpNorm (fun x ↦ ENNReal.ofReal s⁻¹ * ‖φ x‖ₑ) p' μ).trans_eq ?_
      · rw [eNorm_eq_self]; obtain ⟨i₀, hi₀⟩ := hAcov x; rw [← e.sum_comp, Finset.sum_eq_single i₀]
        · have hge : ∀ j, ‖g (e i₀) j x‖ₑ = ENNReal.ofReal s⁻¹ * ‖φ x‖ₑ * ‖u (e i₀) j x‖ₑ :=
            fun j ↦ by
              simp only [g, Equiv.symm_apply_apply, Set.indicator_of_mem hi₀, eNorm_mul,
                enorm_ofReal_nonneg (inv_nonneg.mpr hs_pos.le)]
              rw [mul_comm (‖u _ _ _‖ₑ), mul_assoc]
          simp_rw [hge, ellr_const_mul hr'_pos]
          exact (mul_le_mul_right (ellrDualVec_spec hr (fun j ↦ D' (e i₀) j x)).2 _).trans_eq
            (mul_one _)
        · intro i _ hne
          have h0 : ∀ j : Fin (m (e i)), g (e i) j x = 0 := fun j ↦ by
            simp [g, Set.indicator_of_notMem (Set.disjoint_left.mp (hAdisj hne.symm) hi₀)]
          simp [h0, ENNReal.zero_rpow_of_pos hr'_pos, inv_pos.mpr hr'_pos]
        · simp
      · rw [eLpNorm_const_mul_ennreal φ.aestronglyMeasurable.eNorm.aestronglyMeasurable,
          eLpNorm_eNorm _ φ.aestronglyMeasurable, ← hs_eq,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne',
          ENNReal.ofReal_one]
    have hint_eq : ∑ k : κ, ∑ j : Fin (m k), ∫ x, D k j x * g k j x ∂μ =
        ((s⁻¹ : ℝ) : ℂ) * ∫ x, H x * φ x ∂μ := by
      calc ∑ k : κ, ∑ j : Fin (m k), ∫ x, D k j x * g k j x ∂μ
          = ∑ k : κ, ∑ j : Fin (m k), ∫ x, D' k j x * g k j x ∂μ :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
              integral_congr_ae ((hDD' k j).mono fun _ hx ↦ by dsimp only; rw [hx])
        _ = ∫ x, ∑ k : κ, ∑ j : Fin (m k), D' k j x * g k j x ∂μ := sum_sum_integral fun k j ↦
            ((hD k j).ae_eq (hDD' k j)).integrable_mul
              (memLp_of_ellr_le_one hr'_pos hg_meas hg_norm k j)
        _ = ∫ x, ((s⁻¹ : ℝ) : ℂ) * (H x * φ x) ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; obtain ⟨i₀, hi₀⟩ := hAcov x; rw [← e.sum_comp, Finset.sum_eq_single i₀]
            · simp only [g, hH_at x i₀ hi₀, Equiv.symm_apply_apply, Set.indicator_of_mem hi₀]
              rw [← (ellrDualVec_spec hr (fun j ↦ D' (e i₀) j x)).1, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · intro i _ hne; exact Finset.sum_eq_zero fun j _ ↦ by
                simp [g, Set.indicator_of_notMem (Set.disjoint_left.mp (hAdisj hne.symm) hi₀)]
            · simp)
        _ = ((s⁻¹ : ℝ) : ℂ) * ∫ x, H x * φ x ∂μ := integral_const_mul _ _
    have hsup_le : ‖∑ k : κ, ∑ j : Fin (m k), ∫ x, D k j x * g k j x ∂μ‖ₑ ≤ RHS :=
      le_iSup_of_le g (le_iSup_of_le hg_meas (le_iSup_of_le hg_norm le_rfl))
    rw [hint_eq, eNorm_mul, enorm_ofReal_nonneg (inv_nonneg.mpr hs_pos.le)] at hsup_le
    exact (ofReal_mul_inv_cancel_left hs_pos _).symm.le.trans
      ((mul_le_mul_right hsup_le _).trans_eq (by rw [hs_eq, mul_comm]))
  · rw [sum_sum_integral (f := fun k j x ↦ D k j x * g k j x) fun k j ↦
      (hD k j).integrable_mul (memLp_of_ellr_le_one hr'_pos hg_meas hg_norm k j)]
    calc ‖∫ x, ∑ k : κ, ∑ j : Fin (m k), D k j x * g k j x ∂μ‖ₑ
        ≤ ∫⁻ x, ‖∑ k : κ, ∑ j : Fin (m k), D k j x * g k j x‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, (⨆ k : κ, (∑ j : Fin (m k), ‖D k j x‖ₑ ^ r) ^ (1 / r)) *
            (∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) ∂μ :=
          lintegral_mono fun x ↦ by
            rw [Finset.mul_sum]; refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            refine (eNorm_sum_le Finset.univ _).trans ?_; simp_rw [eNorm_mul]
            exact (ENNReal.inner_le_Lp_mul_Lq Finset.univ _ _ hr).trans (mul_le_mul_left
              (le_iSup (fun k' : κ ↦ (∑ j : Fin (m k'), ‖D k' j x‖ₑ ^ r) ^ (1 / r)) k) _)
      _ ≤ _ * _ := lintegral_mul_le_eLpNorm_mul_eLpNorm _ _
      _ ≤ _ := (mul_le_mul_right hg_norm _).trans_eq (mul_one _)

private lemma sum_integral_adjoint {α κ : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype κ]
    {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] {m : κ → ℕ}
    (L : (k : κ) → Fin (m k) → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ))
    (L_adj : (k : κ) → Fin (m k) → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ k j f g, ∫ x, L k j f x * g x ∂μ = ∫ x, f x * L_adj k j g x ∂μ)
    (f : Lp ℂ p μ) (G : (k : κ) → Fin (m k) → Lp ℂ p' μ) :
    ∑ k : κ, ∑ j : Fin (m k), ∫ x, L k j f x * G k j x ∂μ =
      ∫ x, f x * ∑ k : κ, ∑ j : Fin (m k), L_adj k j (G k j) x ∂μ := by
  calc ∑ k : κ, ∑ j : Fin (m k), ∫ x, L k j f x * G k j x ∂μ
      = ∑ k : κ, ∑ j : Fin (m k), ∫ x, f x * L_adj k j (G k j) x ∂μ :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hadj k j f (G k j)
    _ = ∫ x, ∑ k : κ, ∑ j : Fin (m k), f x * L_adj k j (G k j) x ∂μ :=
        sum_sum_integral (f := fun k j x ↦ f x * L_adj k j (G k j) x)
          fun _ _ ↦ (Lp.memLp f).integrable_mul (Lp.memLp _)
    _ = ∫ x, f x * ∑ k : κ, ∑ j : Fin (m k), L_adj k j (G k j) x ∂μ :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by
          dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm)

private lemma eLpNorm_iSup_ellr_op_le_of_sum_adjoint_le {α κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Fintype κ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [p.HolderConjugate p'] {r r' : ℝ} (hr : r.HolderConjugate r') {m : κ → ℕ}
    (L : (k : κ) → Fin (m k) → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ))
    (L_adj : (k : κ) → Fin (m k) → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ k j f g, ∫ x, L k j f x * g x ∂μ = ∫ x, f x * L_adj k j g x ∂μ) {C : ℝ≥0∞}
    (hbound : ∀ g : (k : κ) → Fin (m k) → Lp ℂ p' μ,
      eLpNorm (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (g k j) x) p' μ ≤
      C * eLpNorm (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ)
    (f : Lp ℂ p μ) :
    eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) p μ ≤
      C * eLpNorm f p μ := by
  rw [eLpNorm_iSup_ellr_eq_iSup_sum_integral (p' := p') hr (fun k j x ↦ L k j f x)
    (fun k j ↦ Lp.memLp (L k j f))]
  refine iSup_le fun g ↦ iSup_le fun hg_meas ↦ iSup_le fun hg_norm ↦ ?_
  let G : (k : κ) → Fin (m k) → Lp ℂ p' μ :=
    fun k j ↦ (memLp_of_ellr_le_one hr.symm.pos hg_meas hg_norm k j).toLp (g k j)
  have hGg : ∀ k j, (G k j : α → ℂ) =ᵐ[μ] g k j :=
    fun k j ↦ (memLp_of_ellr_le_one hr.symm.pos hg_meas hg_norm k j).coeFn_toLp
  have hGsum : (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖G k j x‖ₑ ^ r') ^ (1 / r')) =ᵐ[μ]
      fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r') :=
    (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hGg k)).mono fun _ hx ↦
      Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ (1 / r'))
        (Finset.sum_congr rfl fun j _ ↦ by rw [hx k j])
  calc ‖∑ k : κ, ∑ j : Fin (m k), ∫ x, L k j f x * g k j x ∂μ‖ₑ
      = ‖∫ x, f x * ∑ k : κ, ∑ j : Fin (m k), L_adj k j (G k j) x ∂μ‖ₑ := congrArg eNorm <| by
          rw [← sum_integral_adjoint L L_adj hadj f G]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
            integral_congr_ae ((hGg k j).symm.mono fun _ hx ↦ by dsimp only; rw [hx])
    _ ≤ eLpNorm f p μ * eLpNorm (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (G k j) x) p' μ :=
        TauCeti.enorm_integral_mul_le
    _ ≤ eLpNorm f p μ * (C * eLpNorm (fun x ↦ ∑ k : κ,
          (∑ j : Fin (m k), ‖G k j x‖ₑ ^ r') ^ (1 / r')) p' μ) := by gcongr; exact hbound G
    _ = C * eLpNorm f p μ * eLpNorm (fun x ↦ ∑ k : κ,
          (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ := by
        rw [eLpNorm_congr_ae hGsum]; ring
    _ ≤ C * eLpNorm f p μ := (mul_le_mul_right hg_norm _).trans_eq (mul_one _)

private lemma eLpNorm_iSup_ellr_op_le_of_sum_adjoint_two_le {α κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Fintype κ] {r r' : ℝ} (hr : r.HolderConjugate r') {m : κ → ℕ}
    (L : (k : κ) → Fin (m k) → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) {C : ℝ≥0∞}
    (hbound : ∀ g : (k : κ) → Fin (m k) → Lp ℂ 2 μ,
      eLpNorm (fun x ↦ ∑ k : κ, ∑ j : Fin (m k),
        ContinuousLinearMap.adjoint (L k j) (g k j) x) 2 μ ≤
      C * eLpNorm (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) 2 μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) 2 μ ≤
      C * eLpNorm f 2 μ := by
  refine eLpNorm_iSup_ellr_op_le_of_sum_adjoint_le hr L (fun k j ↦ conjAdjointCLM (L k j))
    (fun k j ↦ integral_mul_conjAdjointCLM (L k j)) (fun g ↦ ?_) f
  have h1 : (fun x ↦ ‖∑ k : κ, ∑ j : Fin (m k), conjAdjointCLM (L k j) (g k j) x‖ₑ) =ᵐ[μ]
      fun x ↦ ‖∑ k : κ, ∑ j : Fin (m k), ContinuousLinearMap.adjoint (L k j) (star (g k j)) x‖ₑ :=
    (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ conjAdjointCLM_coeFn (L k j) (g k j)).mono
      fun x hx ↦ by
        dsimp only; rw [show ∑ k : κ, ∑ j : Fin (m k), conjAdjointCLM (L k j) (g k j) x =
          conj (∑ k : κ, ∑ j : Fin (m k), ContinuousLinearMap.adjoint (L k j) (star (g k j)) x) by
          simp_rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun j _ ↦ hx k j, enorm_conj_complex]
  have h2 : (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖star (g k j) x‖ₑ ^ r') ^ (1 / r')) =ᵐ[μ]
      fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r') :=
    (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ Lp.coeFn_star (g k j)).mono fun _ hx ↦
      Finset.sum_congr rfl fun k _ ↦ congrArg (· ^ (1 / r')) (Finset.sum_congr rfl fun j _ ↦ by
        rw [hx k j, Pi.star_apply, RCLike.star_def, enorm_conj_complex])
  have hm : ∀ T : (k : κ) → Fin (m k) → Lp ℂ 2 μ,
      AEStronglyMeasurable (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), T k j x) μ := fun _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun _ _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun _ _ ↦ Lp.aestronglyMeasurable _
  rw [← eLpNorm_eNorm _ (hm _), eLpNorm_congr_ae h1, eLpNorm_eNorm _ (hm _)]
  exact (hbound (fun k j ↦ star (g k j))).trans_eq (by rw [eLpNorm_congr_ae h2])

private lemma iSup_eLpNorm_iSup_ellr_op_eq_iSup_sum_adjoint {α κ : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] [Fintype κ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')]
    [hp : p.HolderConjugate p'] {r r' : ℝ} (hr : r.HolderConjugate r') {m : κ → ℕ}
    (L : (k : κ) → Fin (m k) → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ))
    (L_adj : (k : κ) → Fin (m k) → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ k j f g, ∫ x, L k j f x * g x ∂μ = ∫ x, f x * L_adj k j g x ∂μ) :
    (⨆ (f : Lp ℂ p μ) (_ : eLpNorm f p μ ≤ 1),
      eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) p μ) =
      ⨆ (g : (k : κ) → Fin (m k) → Lp ℂ p' μ)
        (_ : eLpNorm (fun x ↦ ∑ k : κ,
          (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
        eLpNorm (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (g k j) x) p' μ := by
  have hr_pos : 0 < r := hr.pos; have hr'_pos : 0 < r' := hr.symm.pos
  apply le_antisymm
  · set C := ⨆ (g : (k : κ) → Fin (m k) → Lp ℂ p' μ)
      (_ : eLpNorm (fun x ↦ ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
      eLpNorm (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (g k j) x) p' μ
    refine iSup_le fun f ↦ iSup_le fun hf ↦
      (eLpNorm_iSup_ellr_op_le_of_sum_adjoint_le hr L L_adj hadj
        (le_mul_of_unit_bound (fun g ↦ ?_) (fun g h0 ↦ ?_) (fun t ht g ↦ ?_) (fun t ht g ↦ ?_)
          fun g hg ↦ le_iSup_of_le g (le_iSup_of_le hg le_rfl)) f).trans
        ((mul_le_mul_right hf C).trans_eq (mul_one C))
    · exact ((eLpNorm_mono_eNorm_ae (g := fun x ↦ ∑ k : κ, ∑ j : Fin (m k), ‖g k j x‖ₑ)
          (aestronglyMeasurable_ellr_sum fun k j ↦ Lp.aestronglyMeasurable (g k j))
          (ae_of_all _ fun x ↦ by
            simpa only [eNorm_eq_self] using Finset.sum_le_sum fun k _ ↦
              rpow_sum_rpow_le_sum Finset.univ hr.symm.lt.le fun j ↦ ‖g k j x‖ₑ)).trans_lt
        (memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ by
          rw [memLp_iff, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]; exact Lp.memLp _)).ne
    · have hall : ∀ k j, (L_adj k j (g k j) : α → ℂ) =ᵐ[μ] 0 := fun k j ↦ by
        rw [show g k j = 0 from Lp.ext (by
          filter_upwards [(eLpNorm_eq_zero_iff hp.symm.ne_zero).mp h0,
            Lp.coeFn_zero ℂ p' μ] with x hx hz
          rw [hz, Pi.zero_apply]; exact eNorm_eq_zero.mp (nonpos_iff_eq_zero.mp <|
            (enorm_le_ellr_weight hr'_pos (fun k' j' y ↦ g k' j' y) k j x).trans_eq hx)),
          map_zero]; exact Lp.coeFn_zero ℂ p' μ
      rw [eLpNorm_congr_ae ((ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hall k)).mono fun _ hx ↦
        Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ hx k j),
        show (fun _ : α ↦ (0 : ℂ)) = 0 from rfl, eLpNorm_zero]
    · have hsum : (fun x ↦ ∑ k : κ,
          (∑ j : Fin (m k), ‖(((t : ℂ) • g) k j) x‖ₑ ^ r') ^ (1 / r')) =ᵐ[μ]
          fun x ↦ ENNReal.ofReal t * ∑ k : κ, (∑ j : Fin (m k), ‖g k j x‖ₑ ^ r') ^ (1 / r') :=
        (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (t : ℂ) (g k j)).mono
          fun _ hx ↦ by
            dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← ellr_const_mul hr'_pos]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Pi.smul_apply, Pi.smul_apply, hx k j, Pi.smul_apply, smul_eq_mul, eNorm_mul,
              enorm_ofReal_nonneg ht.le]
      rw [eLpNorm_congr_ae hsum, eLpNorm_const_mul_ennreal
        (aestronglyMeasurable_ellr_sum fun k j ↦ Lp.aestronglyMeasurable (g k j))]
    · have hall : ∀ k j, (L_adj k j (((t : ℂ) • g) k j) : α → ℂ) =ᵐ[μ]
          fun x ↦ (t : ℂ) * L_adj k j (g k j) x := fun k j ↦ by
        change (L_adj k j ((t : ℂ) • g k j) : α → ℂ) =ᵐ[μ] _
        rw [map_smul]; exact Lp.coeFn_smul (t : ℂ) _
      have hS : (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (((t : ℂ) • g) k j) x) =ᵐ[μ]
          (t : ℂ) • (fun x ↦ ∑ k : κ, ∑ j : Fin (m k), L_adj k j (g k j) x) :=
        (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hall k)).mono fun _ hx ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hx k j
      rw [eLpNorm_congr_ae hS, eLpNorm_const_smul, enorm_ofReal_nonneg ht.le]
  · set M := ⨆ (f : Lp ℂ p μ) (_ : eLpNorm f p μ ≤ 1),
      eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) p μ
    have hf_bound : ∀ f : Lp ℂ p μ,
        eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) p μ ≤
        M * eLpNorm f p μ := by
      refine le_mul_of_unit_bound (fun f ↦ (Lp.memLp f).eLpNorm_lt_top.ne) (fun f h0 ↦ ?_)
        (fun t ht f ↦ by
          rw [eLpNorm_congr_ae (Lp.coeFn_smul (t : ℂ) f), eLpNorm_const_smul,
            enorm_ofReal_nonneg ht.le])
        (fun t ht f ↦ ?_) (fun f hf ↦ le_iSup_of_le f (le_iSup_of_le hf le_rfl))
      · have hall : ∀ k j, (L k j f : α → ℂ) =ᵐ[μ] 0 := fun k j ↦ by
          rw [show f = 0 from Lp.ext (by
            filter_upwards [(eLpNorm_eq_zero_iff hp.ne_zero).mp h0,
              Lp.coeFn_zero ℂ p μ] with _ hx hz; rw [hx, hz]), map_zero]; exact Lp.coeFn_zero ℂ p μ
        rw [eLpNorm_congr_ae ((ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hall k)).mono fun x hx ↦
          ENNReal.iSup_eq_zero.mpr fun k ↦ by
            simp [show ∀ j, L k j f x = 0 from hx k, ENNReal.zero_rpow_of_pos hr_pos,
              inv_pos.mpr hr_pos]), show (fun _ : α ↦ (0 : ℝ≥0∞)) = 0 from rfl, eLpNorm_zero]
      · have hall : ∀ k j, (L k j ((t : ℂ) • f) : α → ℂ) =ᵐ[μ] fun x ↦ (t : ℂ) * L k j f x :=
          fun k j ↦ by rw [map_smul]; exact Lp.coeFn_smul (t : ℂ) (L k j f)
        have hS : (fun x ↦ ⨆ k : κ,
            (∑ j : Fin (m k), ‖L k j ((t : ℂ) • f) x‖ₑ ^ r) ^ (1 / r)) =ᵐ[μ]
            fun x ↦ ENNReal.ofReal t * ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r) :=
          (ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hall k)).mono fun _ hx ↦ by
            dsimp only; rw [ENNReal.mul_iSup]; refine iSup_congr fun k ↦ ?_
            rw [← ellr_const_mul hr_pos]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hx k j, eNorm_mul, enorm_ofReal_nonneg ht.le]
        rw [eLpNorm_congr_ae hS, eLpNorm_const_mul_ennreal (AEMeasurable.iSup fun k ↦
          (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
            (Lp.aestronglyMeasurable (L k j f)).eNorm.pow_const r).pow_const
            (1 / r)).aestronglyMeasurable]
    refine iSup_le fun g ↦ iSup_le fun hg_norm ↦
      (memLp_finsetSum Finset.univ fun _ _ ↦ memLp_finsetSum Finset.univ fun _ _ ↦
        Lp.memLp _).eLpNorm_le_of_forall_enorm_integral_mul_le (q' := p) fun φ hφ ↦ ?_
    let f : Lp ℂ p μ := hφ.toLp φ; have hfφ : (f : α → ℂ) =ᵐ[μ] φ := hφ.coeFn_toLp
    rw [show ∫ x, (∑ k : κ, ∑ j : Fin (m k), L_adj k j (g k j) x) * φ x ∂μ =
        ∑ k : κ, ∑ j : Fin (m k), ∫ x, L k j f x * g k j x ∂μ by
      rw [sum_integral_adjoint L L_adj hadj f g]
      exact integral_congr_ae (hfφ.symm.mono fun _ hx ↦ by dsimp only; rw [hx, mul_comm])]
    calc ‖∑ k : κ, ∑ j : Fin (m k), ∫ x, L k j f x * g k j x ∂μ‖ₑ
        ≤ eLpNorm (fun x ↦ ⨆ k : κ, (∑ j : Fin (m k), ‖L k j f x‖ₑ ^ r) ^ (1 / r)) p μ := by
          rw [eLpNorm_iSup_ellr_eq_iSup_sum_integral (p' := p') hr (fun k j x ↦ L k j f x)
            (fun k j ↦ Lp.memLp (L k j f))]
          exact le_iSup_of_le (fun k j x ↦ g k j x)
            (le_iSup_of_le (fun k j ↦ Lp.aestronglyMeasurable (g k j))
              (le_iSup_of_le hg_norm le_rfl))
      _ ≤ M * eLpNorm f p μ := hf_bound f
      _ = M * eLpNorm φ p μ := by rw [eLpNorm_congr_ae hfφ]

/-! ### Section 1: Exact $L^p$ duality for finite suprema -/

section FiniteSupremum

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]

private lemma rpow_two_one_div_two (a : ℝ≥0∞) : (a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

/-- **Exact $L^p$ duality for finite suprema**: on a $\sigma$-finite measure space with Hölder
conjugate `p, p'`, `‖⨆ i, ‖F i‖ₑ‖_p = ⨆_{‖∑ i, ‖g i‖ₑ‖_{p'} ≤ 1} ‖∑ i, ∫ F i * g i‖ₑ`. -/
theorem eLpNorm_iSup_eq_iSup_sum_integral [SigmaFinite μ] {p p' : ℝ≥0∞} [p.HolderConjugate p']
    (F : ι → α → ℂ) (hF : ∀ i, MemLp (F i) p μ) :
    eLpNorm (fun x ↦ ⨆ i : ι, ‖F i x‖ₑ) p μ =
      ⨆ (g : ι → α → ℂ) (_ : ∀ i, AEStronglyMeasurable (g i) μ)
        (_ : eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖ₑ) p' μ ≤ 1),
        ‖∑ i : ι, ∫ x, F i x * g i x ∂μ‖ₑ := by
  have h := eLpNorm_iSup_ellr_eq_iSup_sum_integral (p' := p') (m := fun _ : ι ↦ 1)
    Real.HolderConjugate.two_two (fun i _ ↦ F i) (fun i _ ↦ hF i)
  simp_rw [Fin.sum_univ_one, rpow_two_one_div_two] at h; rw [h]
  exact le_antisymm (iSup_le fun g ↦ iSup_le fun hgm ↦ iSup_le fun hgn ↦
      le_iSup_of_le (fun i ↦ g i 0) (le_iSup_of_le (fun i ↦ hgm i 0) (le_iSup_of_le hgn le_rfl)))
    (iSup_le fun g ↦ iSup_le fun hgm ↦ iSup_le fun hgn ↦
      le_iSup_of_le (fun i _ ↦ g i) (le_iSup_of_le (fun i _ ↦ hgm i) (le_iSup_of_le hgn le_rfl)))

/-- **Maximal bound from vector-valued adjoint bound**: a dual `L^{p'}` vector sum bound for
adjoints `S_adj i` implies `‖⨆ i, ‖S i f‖ₑ‖_p ≤ C ‖f‖_p`. -/
theorem eLpNorm_iSup_op_le_of_sum_adjoint_le [SigmaFinite μ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [p.HolderConjugate p']
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (S_adj : ι → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ (i : ι) (f : Lp ℂ p μ) (g : Lp ℂ p' μ),
      ∫ x, S i f x * g x ∂μ = ∫ x, f x * S_adj i g x ∂μ)
    {C : ℝ≥0∞}
    (hbound : ∀ g : ι → Lp ℂ p' μ,
      eLpNorm (fun x ↦ ∑ i : ι, S_adj i (g i) x) p' μ ≤
        C * eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖ₑ) p' μ)
    (f : Lp ℂ p μ) :
    eLpNorm (fun x ↦ ⨆ i : ι, ‖S i f x‖ₑ) p μ ≤ C * eLpNorm f p μ := by
  have h := eLpNorm_iSup_ellr_op_le_of_sum_adjoint_le (m := fun _ : ι ↦ 1)
    Real.HolderConjugate.two_two (fun i _ ↦ S i) (fun i _ ↦ S_adj i) (fun i _ ↦ hadj i)
    (fun g ↦ by simp only [Fin.sum_univ_one, rpow_two_one_div_two]; exact hbound (fun i ↦ g i 0)) f
  simpa only [Fin.sum_univ_one, rpow_two_one_div_two] using h

/-- **Hilbert-space maximal bound from adjoint sum bound (`p = 2`)** using
`ContinuousLinearMap.adjoint`. -/
theorem eLpNorm_iSup_op_le_of_sum_adjoint_two_le [SigmaFinite μ]
    (S : ι → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) {C : ℝ≥0∞}
    (hbound : ∀ g : ι → Lp ℂ 2 μ,
      eLpNorm (fun x ↦ ∑ i : ι, ContinuousLinearMap.adjoint (S i) (g i) x) 2 μ ≤
        C * eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖ₑ) 2 μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ ⨆ i : ι, ‖S i f x‖ₑ) 2 μ ≤ C * eLpNorm f 2 μ := by
  have h := eLpNorm_iSup_ellr_op_le_of_sum_adjoint_two_le (m := fun _ : ι ↦ 1)
    Real.HolderConjugate.two_two (fun i _ ↦ S i)
    (fun g ↦ by simp only [Fin.sum_univ_one, rpow_two_one_div_two]; exact hbound (fun i ↦ g i 0)) f
  simpa only [Fin.sum_univ_one, rpow_two_one_div_two] using h

/-- **Exact norm equality for finite maximal operators**: optimal $L^p$ maximal norm of `(S i)`
equals optimal $L^{p'}$ vector-valued adjoint sum norm of `(S_adj i)`. -/
theorem iSup_eLpNorm_iSup_op_eq_iSup_sum_adjoint [SigmaFinite μ] {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [p.HolderConjugate p']
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (S_adj : ι → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ (i : ι) (f : Lp ℂ p μ) (g : Lp ℂ p' μ),
      ∫ x, S i f x * g x ∂μ = ∫ x, f x * S_adj i g x ∂μ) :
    (⨆ (f : Lp ℂ p μ) (_ : eLpNorm f p μ ≤ 1), eLpNorm (fun x ↦ ⨆ i : ι, ‖S i f x‖ₑ) p μ) =
      ⨆ (g : ι → Lp ℂ p' μ) (_ : eLpNorm (fun x ↦ ∑ i : ι, ‖g i x‖ₑ) p' μ ≤ 1),
        eLpNorm (fun x ↦ ∑ i : ι, S_adj i (g i) x) p' μ := by
  have h := iSup_eLpNorm_iSup_ellr_op_eq_iSup_sum_adjoint (m := fun _ : ι ↦ 1)
    Real.HolderConjugate.two_two (fun i _ ↦ S i) (fun i _ ↦ S_adj i) (fun i _ ↦ hadj i)
  simp_rw [Fin.sum_univ_one, rpow_two_one_div_two] at h; rw [h]
  exact le_antisymm (iSup_le fun g ↦ iSup_le fun hgn ↦
      le_iSup_of_le (fun i ↦ g i 0) (le_iSup_of_le hgn le_rfl))
    (iSup_le fun g ↦ iSup_le fun hgn ↦ le_iSup_of_le (fun i _ ↦ g i) (le_iSup_of_le hgn le_rfl))

end FiniteSupremum

/-! ### Section 2: $r$-variational seminorm, strict chains, and exact $L^p$ duality -/

section RVariation

/-- Strictly increasing finite chains `σ₀ < σ₁ < ⋯ < σ_J` of positive length `J ≥ 1`. -/
structure StrictChain (ι : Type*) [LinearOrder ι] where
  /-- Number of steps `J ≥ 1`. -/
  length : ℕ
  /-- Positivity of `length`. -/
  length_pos : 0 < length
  /-- Strictly increasing nodes `σ₀ < ⋯ < σ_length`. -/
  nodes : Fin (length + 1) → ι
  /-- Strict monotonicity of `nodes`. -/
  strictMono : StrictMono nodes

variable {ι M : Type*} [LinearOrder ι] [PseudoEMetricSpace M]

/-- The extended $r$-variational seminorm `(ePVariationOn r a s)^{1/r}` in `ℝ≥0∞`. -/
noncomputable def eRVariation (s : Set ι) (r : ℝ) (a : ι → M) : ℝ≥0∞ :=
  (ePVariationOn r a s) ^ (1 / r)

/-- Explicit unfolding of `eRVariation`. -/
theorem eRVariation_def (s : Set ι) (r : ℝ) (a : ι → M) :
    eRVariation s r a = (ePVariationOn r a s) ^ (1 / r) := rfl

/-- Domain monotonicity of `eRVariation` for `0 ≤ r`. -/
theorem eRVariation_mono {s t : Set ι} (hst : s ⊆ t) {r : ℝ} (hr : 0 ≤ r) (a : ι → M) :
    eRVariation s r a ≤ eRVariation t r a :=
  ENNReal.rpow_le_rpow (ePVariationOn.mono a hst) (one_div_nonneg.mpr hr)

/-- `eRVariation` depends only on the values of `a` on `s`. -/
theorem eRVariation_congr {s : Set ι} {r : ℝ} {a b : ι → M} (h : EqOn a b s) :
    eRVariation s r a = eRVariation s r b := by
  rw [eRVariation_def, eRVariation_def, ePVariationOn.congr h]

/-- Extensionality for `StrictChain`. -/
theorem StrictChain.ext {σ τ : StrictChain ι} (hlen : σ.length = τ.length)
    (hnodes : ∀ j : Fin (σ.length + 1), σ.nodes j = τ.nodes (j.cast (congrArg (· + 1) hlen))) :
    σ = τ := by
  cases σ; cases τ; dsimp only at hlen hnodes; subst hlen; congr 1; funext j; exact hnodes j

/-- Every `StrictChain` in a finite type has `length < Fintype.card ι`. -/
theorem StrictChain.length_lt_card [Fintype ι] (σ : StrictChain ι) : σ.length < Fintype.card ι := by
  have hle := Fintype.card_le_of_injective σ.nodes σ.strictMono.injective
  simp only [Fintype.card_fin] at hle; omega

/-- Finite linearly ordered types have finitely many `StrictChain`s. -/
noncomputable instance instFintypeStrictChain [Fintype ι] : Fintype (StrictChain ι) := by
  classical
  refine Fintype.ofInjective (fun σ : StrictChain ι ↦
      (⟨⟨σ.length, σ.length_lt_card⟩, σ.nodes⟩ :
        (n : Fin (Fintype.card ι)) × (Fin (n.val + 1) → ι))) fun σ τ h ↦ ?_
  have hlen : σ.length = τ.length := by simpa using congrArg (fun p ↦ p.1.val) h
  refine StrictChain.ext hlen fun j ↦ ?_
  cases σ; cases τ; dsimp only at hlen; subst hlen
  exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) j

/-- Any finite linearly ordered type with `2 ≤ Fintype.card ι` admits a `StrictChain`. -/
theorem StrictChain.nonempty_of_two_le_card [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    Nonempty (StrictChain ι) := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have mk : ∀ x y : ι, x < y → Nonempty (StrictChain ι) := fun x y hxy ↦
    ⟨⟨1, Nat.one_pos, ![x, y], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hxy⟩⟩
  exact (lt_or_gt_of_ne hab).elim (mk a b) (mk b a)

private lemma ePVariationOn_eq_iSup_fin {r : ℝ} (hr : 0 < r) (a : ι → M) (s : Set ι) :
    ePVariationOn r a s =
      ⨆ q : (n : ℕ) × { u : Fin (n + 1) → s // StrictMono u },
        ∑ j : Fin q.1, edist (a (q.2.1 j.succ).1) (a (q.2.1 j.castSucc).1) ^ r := by
  rw [ePVariationOn_eq_strictMonoOn hr a s]
  refine le_antisymm (iSup_le fun ⟨n, u, hu, hus⟩ ↦ le_iSup_of_le
      ⟨n, ⟨fun j ↦ ⟨u j.val, hus j.val (Nat.le_of_lt_succ j.isLt)⟩,
        fun i j hij ↦ hu (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij⟩⟩
      (by dsimp only; rw [← Fin.sum_univ_eq_sum_range]; exact le_rfl))
    (iSup_le fun ⟨n, u, hu⟩ ↦ ?_)
  let v : ℕ → ι := fun k ↦ if h : k ≤ n then (u ⟨k, Nat.lt_succ_of_le h⟩).1
    else (u ⟨n, Nat.lt_succ_self n⟩).1
  refine le_iSup_of_le ⟨n, ⟨v, fun i hi j hj hij ↦ by
    simp only [Set.mem_Iic] at hi hj; simp only [v, hi, hj, ↓reduceDIte]
    exact hu (Fin.mk_lt_mk.mpr hij), fun k hk ↦ by
      simp only [Set.mem_Iic] at hk; simp only [v, hk, ↓reduceDIte]; exact (u _).2⟩⟩ ?_
  dsimp only; rw [← Fin.sum_univ_eq_sum_range]
  exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
    have h1 : j.val + 1 ≤ n := j.isLt; have h0 : j.val ≤ n := j.isLt.le
    simp only [v, h1, h0, ↓reduceDIte]; rfl)

/-- For `0 < r`, `eRVariation Set.univ r a` is the supremum over `StrictChain ι` of $\ell^r$
increment norms. -/
theorem eRVariation_eq_iSup_strictChain {r : ℝ} (hr : 0 < r) (a : ι → M) :
    eRVariation Set.univ r a =
      ⨆ σ : StrictChain ι,
        (∑ j : Fin σ.length, edist (a (σ.nodes j.succ)) (a (σ.nodes j.castSucc)) ^ r) ^
          (1 / r) := by
  have hpow : ePVariationOn r a Set.univ =
      ⨆ σ : StrictChain ι,
        ∑ j : Fin σ.length, edist (a (σ.nodes j.succ)) (a (σ.nodes j.castSucc)) ^ r := by
    rw [ePVariationOn_eq_iSup_fin hr a Set.univ]
    refine le_antisymm (iSup_le fun ⟨n, u, hu⟩ ↦ ?_) (iSup_le fun σ ↦
      le_iSup_of_le ⟨σ.length, ⟨fun j ↦ ⟨σ.nodes j, trivial⟩, fun _ _ h ↦ σ.strictMono h⟩⟩ le_rfl)
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    exact le_iSup_of_le (⟨n, hn, fun j ↦ (u j).1, fun _ _ h ↦ hu h⟩ : StrictChain ι) le_rfl
  rw [eRVariation_def, hpow]
  let φ : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := (· ^ (1 / r)), invFun := (· ^ r)
      left_inv := fun _ ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      right_inv := fun _ ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      map_rel_iff' := fun {_ _} ↦ ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr) }
  exact OrderIso.map_iSup φ _

private lemma eRVariation_eq_iSup_fin_enorm {α E : Type*} [NormedAddCommGroup E]
    {s : Set ι} {r : ℝ} (hr : 0 < r) (F : ι → α → E) :
    (fun x ↦ eRVariation s r (fun i ↦ F i x)) =
      fun x ↦ (⨆ q : (n : ℕ) × { u : Fin (n + 1) → s // StrictMono u },
        ∑ j : Fin q.1, ‖F (q.2.1 j.succ).1 x - F (q.2.1 j.castSucc).1 x‖ₑ ^ r) ^ (1 / r) := by
  funext x; rw [eRVariation_def, ePVariationOn_eq_iSup_fin hr (fun i ↦ F i x) s]
  simp_rw [eDist_eq_eNorm_sub]

/-- Measurability of `x ↦ eRVariation s r (fun i ↦ F i x)` for countable `s` and `0 < r`. -/
theorem measurable_eRVariation {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {s : Set ι} (hs : s.Countable) {r : ℝ} (hr : 0 < r) (F : ι → α → E)
    (hF : ∀ i ∈ s, StronglyMeasurable (F i)) :
    Measurable (fun x ↦ eRVariation s r (fun i ↦ F i x)) := by
  have : Countable s := hs.to_subtype; rw [eRVariation_eq_iSup_fin_enorm hr F]
  exact (Measurable.iSup fun q ↦ Finset.measurable_fun_sum Finset.univ fun j _ ↦
    (((hF _ (q.2.1 j.succ).2).sub (hF _ (q.2.1 j.castSucc).2)).eNorm).pow_const r).pow_const (1 / r)

/-- `AEMeasurable` version of `measurable_eRVariation` for countable `s` and `0 < r`. -/
theorem aemeasurable_eRVariation {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Set ι} (hs : s.Countable) {r : ℝ} (hr : 0 < r) (F : ι → α → E)
    (hF : ∀ i ∈ s, AEStronglyMeasurable (F i) μ) :
    AEMeasurable (fun x ↦ eRVariation s r (fun i ↦ F i x)) μ := by
  have : Countable s := hs.to_subtype; rw [eRVariation_eq_iSup_fin_enorm hr F]
  exact (AEMeasurable.iSup fun q ↦ Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
    (((hF _ (q.2.1 j.succ).2).sub (hF _ (q.2.1 j.castSucc).2)).eNorm).pow_const r).pow_const (1 / r)

private lemma diff_op_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (f : Lp ℂ p μ)
    (σ : StrictChain ι) (j : Fin σ.length) :
    ((S (σ.nodes j.succ) - S (σ.nodes j.castSucc)) f : α → ℂ) =ᵐ[μ]
      fun x ↦ S (σ.nodes j.succ) f x - S (σ.nodes j.castSucc) f x :=
  Lp.coeFn_sub (S (σ.nodes j.succ) f) (S (σ.nodes j.castSucc) f)

private lemma diff_op_adj {α : Type*} [MeasurableSpace α] {μ : Measure α} {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p']
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (S_adj : ι → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ (i : ι) (f : Lp ℂ p μ) (g : Lp ℂ p' μ),
      ∫ x, S i f x * g x ∂μ = ∫ x, f x * S_adj i g x ∂μ)
    (σ : StrictChain ι) (j : Fin σ.length) (f : Lp ℂ p μ) (g : Lp ℂ p' μ) :
    ∫ x, (S (σ.nodes j.succ) - S (σ.nodes j.castSucc)) f x * g x ∂μ =
      ∫ x, f x * (S_adj (σ.nodes j.succ) - S_adj (σ.nodes j.castSucc)) g x ∂μ := by
  have hiL : ∀ i, Integrable (fun x ↦ S i f x * g x) μ :=
    fun _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp g)
  have hiR : ∀ i, Integrable (fun x ↦ f x * S_adj i g x) μ :=
    fun _ ↦ (Lp.memLp f).integrable_mul (Lp.memLp _)
  calc ∫ x, (S (σ.nodes j.succ) - S (σ.nodes j.castSucc)) f x * g x ∂μ
      = ∫ x, S (σ.nodes j.succ) f x * g x ∂μ - ∫ x, S (σ.nodes j.castSucc) f x * g x ∂μ := by
        rw [← integral_sub (hiL _) (hiL _)]
        exact integral_congr_ae ((diff_op_ae_eq S f σ j).mono fun _ hx ↦ by
          dsimp only; rw [hx, sub_mul])
    _ = ∫ x, f x * S_adj (σ.nodes j.succ) g x ∂μ -
          ∫ x, f x * S_adj (σ.nodes j.castSucc) g x ∂μ := by rw [hadj _ f g, hadj _ f g]
    _ = ∫ x, f x * (S_adj (σ.nodes j.succ) - S_adj (σ.nodes j.castSucc)) g x ∂μ := by
        rw [← integral_sub (hiR _) (hiR _)]
        exact (integral_congr_ae ((diff_op_ae_eq S_adj g σ j).mono fun _ hx ↦ by
          rw [hx, mul_sub])).symm

private lemma eRVariation_diff_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [Finite ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ} (hr : 0 < r)
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (f : Lp ℂ p μ) :
    (fun x ↦ eRVariation Set.univ r (fun i ↦ S i f x)) =ᵐ[μ]
      fun x ↦ ⨆ σ : StrictChain ι,
        (∑ j : Fin σ.length, ‖(S (σ.nodes j.succ) - S (σ.nodes j.castSucc)) f x‖ₑ ^ r) ^
          (1 / r) := by
  have : Fintype ι := Fintype.ofFinite ι
  filter_upwards [ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr (diff_op_ae_eq S f σ)] with x hx
  rw [eRVariation_eq_iSup_strictChain hr]; simp_rw [eDist_eq_eNorm_sub, ← hx]

section VariationDuality

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]

private lemma sum_diff_op_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (g : (σ : StrictChain ι) → Fin σ.length → Lp ℂ p μ) :
    (fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        (T (σ.nodes j.succ) - T (σ.nodes j.castSucc)) (g σ j) x) =ᵐ[μ]
      fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        (T (σ.nodes j.succ) (g σ j) x - T (σ.nodes j.castSucc) (g σ j) x) :=
  (ae_all_iff.mpr fun σ ↦ ae_all_iff.mpr fun j ↦ diff_op_ae_eq T (g σ j) σ j).mono fun _ hx ↦
    Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun j _ ↦ hx σ j

/-- **Exact $L^p$ duality for $r$-variational seminorms** for finite `ι`, conjugate `p, p'`, and
conjugate `r, r' ∈ (1, ∞)`. -/
theorem eLpNorm_eRVariation_eq_iSup_sum_integral [SigmaFinite μ] {p p' : ℝ≥0∞}
    [p.HolderConjugate p'] {r r' : ℝ} (hr : r.HolderConjugate r')
    (F : ι → α → ℂ) (hF : ∀ i, MemLp (F i) p μ) :
    eLpNorm (fun x ↦ eRVariation Set.univ r (fun i ↦ F i x)) p μ =
      ⨆ (g : (σ : StrictChain ι) → Fin σ.length → α → ℂ)
        (_ : ∀ σ j, AEStronglyMeasurable (g σ j) μ)
        (_ : eLpNorm (fun x ↦ ∑ σ : StrictChain ι,
          (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
        ‖∑ σ : StrictChain ι, ∑ j : Fin σ.length,
          ∫ x, (F (σ.nodes j.succ) x - F (σ.nodes j.castSucc) x) * g σ j x ∂μ‖ₑ := by
  rw [show (fun x ↦ eRVariation Set.univ r (fun i ↦ F i x)) =
      fun x ↦ ⨆ σ : StrictChain ι,
        (∑ j : Fin σ.length, ‖F (σ.nodes j.succ) x - F (σ.nodes j.castSucc) x‖ₑ ^ r) ^ (1 / r) by
    funext x; rw [eRVariation_eq_iSup_strictChain hr.pos]; simp_rw [eDist_eq_eNorm_sub]]
  exact eLpNorm_iSup_ellr_eq_iSup_sum_integral (p' := p') (m := StrictChain.length) hr
    (fun σ j x ↦ F (σ.nodes j.succ) x - F (σ.nodes j.castSucc) x) (fun _ _ ↦ (hF _).sub (hF _))

/-- **Variational bound from vector-valued adjoint bound**: dual variational bound for `(S_adj i)`
on `L^{p'}(μ)` implies `‖V^r(S f)‖_p ≤ C ‖f‖_p`. -/
theorem eLpNorm_eRVariation_op_le_of_sum_adjoint_le [SigmaFinite μ] {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] {r r' : ℝ} (hr : r.HolderConjugate r')
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (S_adj : ι → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ (i : ι) (f : Lp ℂ p μ) (g : Lp ℂ p' μ),
      ∫ x, S i f x * g x ∂μ = ∫ x, f x * S_adj i g x ∂μ)
    {C : ℝ≥0∞}
    (hbound : ∀ g : (σ : StrictChain ι) → Fin σ.length → Lp ℂ p' μ,
      eLpNorm (fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        (S_adj (σ.nodes j.succ) (g σ j) x - S_adj (σ.nodes j.castSucc) (g σ j) x)) p' μ ≤
      C * eLpNorm (fun x ↦ ∑ σ : StrictChain ι,
        (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) p' μ)
    (f : Lp ℂ p μ) :
    eLpNorm (fun x ↦ eRVariation Set.univ r (fun i ↦ S i f x)) p μ ≤ C * eLpNorm f p μ := by
  rw [eLpNorm_congr_ae (eRVariation_diff_ae hr.pos S f)]
  refine eLpNorm_iSup_ellr_op_le_of_sum_adjoint_le (m := StrictChain.length) hr
    (fun σ j ↦ S (σ.nodes j.succ) - S (σ.nodes j.castSucc))
    (fun σ j ↦ S_adj (σ.nodes j.succ) - S_adj (σ.nodes j.castSucc)) (diff_op_adj S S_adj hadj)
    (fun g ↦ by rw [eLpNorm_congr_ae (sum_diff_op_ae S_adj g)]; exact hbound g) f

/-- **Hilbert-space variational bound from adjoint sum bound (`p = 2`)** using
`ContinuousLinearMap.adjoint`. -/
theorem eLpNorm_eRVariation_op_le_of_sum_adjoint_two_le [SigmaFinite μ] {r r' : ℝ}
    (hr : r.HolderConjugate r') (S : ι → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) {C : ℝ≥0∞}
    (hbound : ∀ g : (σ : StrictChain ι) → Fin σ.length → Lp ℂ 2 μ,
      eLpNorm (fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
        (ContinuousLinearMap.adjoint (S (σ.nodes j.succ)) (g σ j) x -
          ContinuousLinearMap.adjoint (S (σ.nodes j.castSucc)) (g σ j) x)) 2 μ ≤
      C * eLpNorm (fun x ↦ ∑ σ : StrictChain ι,
        (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) 2 μ)
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ eRVariation Set.univ r (fun i ↦ S i f x)) 2 μ ≤ C * eLpNorm f 2 μ := by
  rw [eLpNorm_congr_ae (eRVariation_diff_ae hr.pos S f)]
  refine eLpNorm_iSup_ellr_op_le_of_sum_adjoint_two_le (m := StrictChain.length) hr
    (fun σ j ↦ S (σ.nodes j.succ) - S (σ.nodes j.castSucc)) (fun g ↦ by
      simp_rw [map_sub]
      rw [eLpNorm_congr_ae (sum_diff_op_ae (fun i ↦ ContinuousLinearMap.adjoint (S i)) g)]
      exact hbound g) f

/-- **Exact norm equality for $r$-variational operators**: optimal $L^p$ $r$-variational operator
norm of `(S i)` equals optimal $L^{p'}$ dualized variational adjoint norm of `(S_adj i)`. -/
theorem iSup_eLpNorm_eRVariation_op_eq_iSup_sum_adjoint [SigmaFinite μ] {p p' : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [p.HolderConjugate p'] {r r' : ℝ} (hr : r.HolderConjugate r')
    (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (S_adj : ι → (Lp ℂ p' μ →L[ℂ] Lp ℂ p' μ))
    (hadj : ∀ (i : ι) (f : Lp ℂ p μ) (g : Lp ℂ p' μ),
      ∫ x, S i f x * g x ∂μ = ∫ x, f x * S_adj i g x ∂μ) :
    (⨆ (f : Lp ℂ p μ) (_ : eLpNorm f p μ ≤ 1),
      eLpNorm (fun x ↦ eRVariation Set.univ r (fun i ↦ S i f x)) p μ) =
      ⨆ (g : (σ : StrictChain ι) → Fin σ.length → Lp ℂ p' μ)
        (_ : eLpNorm (fun x ↦ ∑ σ : StrictChain ι,
          (∑ j : Fin σ.length, ‖g σ j x‖ₑ ^ r') ^ (1 / r')) p' μ ≤ 1),
        eLpNorm (fun x ↦ ∑ σ : StrictChain ι, ∑ j : Fin σ.length,
          (S_adj (σ.nodes j.succ) (g σ j) x - S_adj (σ.nodes j.castSucc) (g σ j) x)) p' μ := by
  have h := iSup_eLpNorm_iSup_ellr_op_eq_iSup_sum_adjoint (m := StrictChain.length) hr
    (fun σ j ↦ S (σ.nodes j.succ) - S (σ.nodes j.castSucc))
    (fun σ j ↦ S_adj (σ.nodes j.succ) - S_adj (σ.nodes j.castSucc)) (diff_op_adj S S_adj hadj)
  simp_rw [eLpNorm_congr_ae (eRVariation_diff_ae hr.pos S _),
    ← eLpNorm_congr_ae (sum_diff_op_ae S_adj _)]; exact h

end VariationDuality

end RVariation

/-! ### Section 3: Linearly-ordered $\lambda$-jump counting and exact $L^p$ duality -/

section JumpCounting

/-- Ordered jump chain `σ₀ < τ₀ ≤ σ₁ < τ₁ ≤ ⋯ ≤ σ_{J-1} < τ_{J-1}` of length `J ≥ 1`. -/
structure JumpChain (ι : Type*) [LinearOrder ι] where
  /-- Number of jumps `J ≥ 1`. -/
  length : ℕ
  /-- Positivity of `length`. -/
  length_pos : 0 < length
  /-- Left endpoints `σ_j`. -/
  lo : Fin length → ι
  /-- Right endpoints `τ_j`. -/
  hi : Fin length → ι
  /-- Strict forward progress `σ_j < τ_j`. -/
  lo_lt_hi : ∀ j : Fin length, lo j < hi j
  /-- Ordering `τ_j ≤ σ_k` for `j < k`. -/
  hi_le_lo : ∀ j k : Fin length, j < k → hi j ≤ lo k

variable {ι M : Type*} [LinearOrder ι] [PseudoEMetricSpace M]

/-- Ordered chain of `J` jumps exceeding `lam` for `a : ι → M` inside `s : Set ι`. -/
def IsOrderedJumpChain (s : Set ι) (lam : ℝ) (a : ι → M) (J : ℕ) (lo hi : Fin J → ι) : Prop :=
  (∀ j : Fin J, lo j ∈ s ∧ hi j ∈ s) ∧ (∀ j : Fin J, lo j < hi j) ∧
  (∀ j k : Fin J, j < k → hi j ≤ lo k) ∧
  (∀ j : Fin J, ENNReal.ofReal lam < edist (a (hi j)) (a (lo j)))

/-- Explicit unfolding of `IsOrderedJumpChain`. -/
theorem isOrderedJumpChain_def (s : Set ι) (lam : ℝ) (a : ι → M) (J : ℕ) (lo hi : Fin J → ι) :
    IsOrderedJumpChain s lam a J lo hi =
      ((∀ j : Fin J, lo j ∈ s ∧ hi j ∈ s) ∧ (∀ j : Fin J, lo j < hi j) ∧
       (∀ j k : Fin J, j < k → hi j ≤ lo k) ∧
       (∀ j : Fin J, ENNReal.ofReal lam < edist (a (hi j)) (a (lo j)))) := rfl

/-- Characterization of `IsOrderedJumpChain`. -/
@[simp, grind =]
theorem isOrderedJumpChain_iff (s : Set ι) (lam : ℝ) (a : ι → M) (J : ℕ) (lo hi : Fin J → ι) :
    IsOrderedJumpChain s lam a J lo hi ↔
      (∀ j : Fin J, lo j ∈ s ∧ hi j ∈ s) ∧ (∀ j : Fin J, lo j < hi j) ∧
      (∀ j k : Fin J, j < k → hi j ≤ lo k) ∧
      (∀ j : Fin J, ENNReal.ofReal lam < edist (a (hi j)) (a (lo j))) := Iff.rfl

/-- Extended $\lambda$-jump counting function `N_λ(a_i : i ∈ s)` in `ℝ≥0∞`. -/
noncomputable def eJumpCount (s : Set ι) (lam : ℝ) (a : ι → M) : ℝ≥0∞ :=
  ⨆ (J : ℕ) (_ : ∃ lo hi : Fin J → ι, IsOrderedJumpChain s lam a J lo hi), (J : ℝ≥0∞)

/-- Explicit unfolding of `eJumpCount`. -/
theorem eJumpCount_def (s : Set ι) (lam : ℝ) (a : ι → M) :
    eJumpCount s lam a =
      ⨆ (J : ℕ) (_ : ∃ lo hi : Fin J → ι, IsOrderedJumpChain s lam a J lo hi), (J : ℝ≥0∞) := rfl

/-- Domain monotonicity of `eJumpCount`. -/
theorem eJumpCount_mono {s t : Set ι} (hst : s ⊆ t) (lam : ℝ) (a : ι → M) :
    eJumpCount s lam a ≤ eJumpCount t lam a :=
  iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ le_iSup_of_le J (le_iSup_of_le
    ⟨lo, hi, ⟨fun j ↦ ⟨hst (h.1 j).1, hst (h.1 j).2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩ le_rfl)

/-- Antitonicity of `eJumpCount` in the jump threshold `lam`. -/
theorem eJumpCount_anti (s : Set ι) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (a : ι → M) :
    eJumpCount s lam₂ a ≤ eJumpCount s lam₁ a :=
  iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ le_iSup_of_le J (le_iSup_of_le
    ⟨lo, hi, ⟨h.1, h.2.1, h.2.2.1, fun j ↦ (ENNReal.ofReal_le_ofReal hlam).trans_lt (h.2.2.2 j)⟩⟩
    le_rfl)

/-- `eJumpCount` depends only on the values of `a` on `s`. -/
theorem eJumpCount_congr {s : Set ι} {lam : ℝ} {a b : ι → M} (hab : EqOn a b s) :
    eJumpCount s lam a = eJumpCount s lam b := by
  have hiff : ∀ J lo hi, IsOrderedJumpChain s lam a J lo hi ↔ IsOrderedJumpChain s lam b J lo hi :=
    fun _ _ _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, h2, h3, fun j ↦ by rw [← hab (h1 j).2, ← hab (h1 j).1]; exact h4 j⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦
      ⟨h1, h2, h3, fun j ↦ by rw [hab (h1 j).2, hab (h1 j).1]; exact h4 j⟩⟩
  simp only [eJumpCount_def, hiff]

/-- Exhaustion of `eJumpCount s lam a` by finite subsets `t ⊆ s`. -/
theorem eJumpCount_eq_iSup_finset (s : Set ι) (lam : ℝ) (a : ι → M) :
    eJumpCount s lam a =
      ⨆ (t : Finset ι) (_ : (t : Set ι) ⊆ s), eJumpCount (t : Set ι) lam a := by
  classical
  refine le_antisymm (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ ?_)
    (iSup_le fun _ ↦ iSup_le fun hts ↦ eJumpCount_mono hts lam a)
  let t : Finset ι := Finset.univ.image lo ∪ Finset.univ.image hi
  refine le_iSup_of_le t (le_iSup_of_le (fun i hi' ↦ ?_) (le_iSup_of_le J (le_iSup_of_le ⟨lo, hi,
    ⟨fun j ↦ ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))),
     Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))⟩,
    h.2.1, h.2.2.1, h.2.2.2⟩⟩ le_rfl)))
  simp only [t, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
    Set.mem_range] at hi'
  exact hi'.elim (fun ⟨j, hj⟩ ↦ hj ▸ (h.1 j).1) (fun ⟨j, hj⟩ ↦ hj ▸ (h.1 j).2)

/-- Exhaustion of `eJumpCount Set.univ lam a` on `ℤ` by symmetric intervals `[-N, N]`. -/
theorem eJumpCount_univ_int_eq_iSup_Icc (lam : ℝ) (a : ℤ → M) :
    eJumpCount (Set.univ : Set ℤ) lam a =
      ⨆ N : ℕ, eJumpCount (Set.Icc (-(N : ℤ)) (N : ℤ)) lam a := by
  refine le_antisymm (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ ?_)
    (iSup_le fun _ ↦ eJumpCount_mono (Set.subset_univ _) lam a)
  let N : ℕ := (Finset.univ.image (fun j ↦ (lo j).natAbs) ∪
    Finset.univ.image (fun j ↦ (hi j).natAbs)).sup id
  refine le_iSup_of_le N (le_iSup_of_le J (le_iSup_of_le ⟨lo, hi, ⟨fun j ↦ ⟨abs_le.mp <| by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (Finset.le_sup (f := id)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))),
    abs_le.mp <| by
      rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr (Finset.le_sup (f := id)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))⟩,
    h.2.1, h.2.2.1, h.2.2.2⟩⟩ le_rfl))

private lemma eJumpCount_eq_iSup_sigma (s : Set ι) (lam : ℝ) (a : ι → M) :
    eJumpCount s lam a =
      ⨆ q : (J : ℕ) × { p : (Fin J → s) × (Fin J → s) //
          (∀ j, p.1 j < p.2 j) ∧ (∀ j k, j < k → p.2 j ≤ p.1 k) },
        if (∀ j : Fin q.1, ENNReal.ofReal lam < edist (a (q.2.1.2 j).1) (a (q.2.1.1 j).1))
        then (q.1 : ℝ≥0∞) else 0 := by
  refine le_antisymm (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ le_iSup_of_le
      ⟨J, ⟨(fun j ↦ ⟨lo j, (h.1 j).1⟩, fun j ↦ ⟨hi j, (h.1 j).2⟩), h.2.1, h.2.2.1⟩⟩
      (by simp [h.2.2.2])) (iSup_le fun ⟨J, ⟨⟨lo', hi'⟩, h1, h2⟩⟩ ↦ ?_)
  split_ifs with h3
  · exact le_iSup_of_le J (le_iSup_of_le ⟨fun j ↦ (lo' j).1, fun j ↦ (hi' j).1,
      ⟨fun j ↦ ⟨(lo' j).2, (hi' j).2⟩, h1, h2, h3⟩⟩ le_rfl)
  · exact zero_le

/-- Measurability of `x ↦ eJumpCount s lam (fun i ↦ F i x)` for countable `s`. -/
theorem measurable_eJumpCount {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {s : Set ι} (hs : s.Countable) (lam : ℝ) (F : ι → α → E)
    (hF : ∀ i ∈ s, StronglyMeasurable (F i)) :
    Measurable (fun x ↦ eJumpCount s lam (fun i ↦ F i x)) := by
  have : Countable s := hs.to_subtype
  rw [show (fun x ↦ eJumpCount s lam (fun i ↦ F i x)) =
      fun x ↦ ⨆ q : (J : ℕ) × { p : (Fin J → s) × (Fin J → s) //
          (∀ j, p.1 j < p.2 j) ∧ (∀ j k, j < k → p.2 j ≤ p.1 k) },
        if (∀ j : Fin q.1, ENNReal.ofReal lam < ‖F (q.2.1.2 j).1 x - F (q.2.1.1 j).1 x‖ₑ)
        then (q.1 : ℝ≥0∞) else 0 by
    funext x; rw [eJumpCount_eq_iSup_sigma]; simp_rw [eDist_eq_eNorm_sub]]
  refine Measurable.iSup fun q ↦ Measurable.ite ?_ measurable_const measurable_const
  rw [show {a | ∀ j : Fin q.1, ENNReal.ofReal lam < ‖F (q.2.1.2 j).1 a - F (q.2.1.1 j).1 a‖ₑ} =
      ⋂ j : Fin q.1, {a | ENNReal.ofReal lam < ‖F (q.2.1.2 j).1 a - F (q.2.1.1 j).1 a‖ₑ} by
    ext a; simp]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt measurable_const (((hF _ (q.2.1.2 j).2).sub (hF _ (q.2.1.1 j).2)).eNorm)

/-- `AEMeasurable` version of `measurable_eJumpCount` for countable `s`. -/
theorem aemeasurable_eJumpCount {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Set ι} (hs : s.Countable) (lam : ℝ) (F : ι → α → E)
    (hF : ∀ i ∈ s, AEStronglyMeasurable (F i) μ) :
    AEMeasurable (fun x ↦ eJumpCount s lam (fun i ↦ F i x)) μ := by
  classical
  let F' : ι → α → E := fun i ↦ if hi : i ∈ s then (hF i hi).mk (F i) else 0
  have hF'ae : ∀ i : s, F i.1 =ᵐ[μ] F' i.1 := fun i ↦ by
    simp only [F', i.2, ↓reduceDIte]; exact (hF i.1 i.2).ae_eq_mk
  have : Countable s := hs.to_subtype
  exact (measurable_eJumpCount hs lam F' fun i hi ↦ by
      simp only [F', hi, ↓reduceDIte]; exact (hF i hi).stronglyMeasurable_mk).aemeasurable.congr
    ((ae_all_iff.mpr hF'ae).mono fun _ hx ↦ (eJumpCount_congr fun i hi ↦ hx ⟨i, hi⟩).symm)

/-- Positive non-vacuity witness for `IsOrderedJumpChain` and `eJumpCount` on `ℤ → ℝ`. -/
theorem exists_isOrderedJumpChain_int :
    ∃ (a : ℤ → ℝ) (lo hi : Fin 1 → ℤ),
      IsOrderedJumpChain Set.univ (1 / 2) a 1 lo hi ∧ 1 ≤ eJumpCount Set.univ (1 / 2) a := by
  have hc : IsOrderedJumpChain Set.univ (1 / 2) (fun n : ℤ ↦ (n : ℝ)) 1 (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ zero_lt_one, fun _ _ _ ↦ by omega, fun _ ↦ by
      simp [edist_dist]⟩
  exact ⟨fun n ↦ (n : ℝ), fun _ ↦ 0, fun _ ↦ 1, hc,
    le_iSup_of_le 1 (le_iSup_of_le ⟨fun _ ↦ 0, fun _ ↦ 1, hc⟩ (by simp))⟩

/-- Negative non-tautology witness for `IsOrderedJumpChain` and `eJumpCount` on `ℤ → ℝ`. -/
theorem exists_not_isOrderedJumpChain_int :
    ∃ (a : ℤ → ℝ) (lo hi : Fin 1 → ℤ),
      ¬ IsOrderedJumpChain Set.univ 1 a 1 lo hi ∧ eJumpCount Set.univ 1 a = 0 := by
  refine ⟨fun _ ↦ (0 : ℝ), fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using h.2.2.2 0, ?_⟩
  rw [eJumpCount_def, ENNReal.iSup_eq_zero]; intro J; rw [ENNReal.iSup_eq_zero]
  rintro ⟨_, _, h⟩; rcases Nat.eq_zero_or_pos J with rfl | hJ; · simp
  exfalso; simpa using h.2.2.2 ⟨0, hJ⟩

/-- Extensionality for `JumpChain`. -/
theorem JumpChain.ext {π₁ π₂ : JumpChain ι} (hlen : π₁.length = π₂.length)
    (hlo : ∀ j : Fin π₁.length, π₁.lo j = π₂.lo (j.cast hlen))
    (hhi : ∀ j : Fin π₁.length, π₁.hi j = π₂.hi (j.cast hlen)) : π₁ = π₂ := by
  cases π₁; cases π₂; dsimp only at hlen hlo hhi; subst hlen
  congr 1; · exact funext hlo
  · exact funext hhi

/-- Every `JumpChain` in a finite type has `length < Fintype.card ι`. -/
theorem JumpChain.length_lt_card [Fintype ι] (π : JumpChain ι) : π.length < Fintype.card ι := by
  let f : Fin (π.length + 1) → ι := fun j ↦
    if h : j.val < π.length then π.lo ⟨j.val, h⟩
    else π.hi ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩
  have hf : StrictMono f := fun i j hij ↦ by
    dsimp only [f]; have hi : i.val < π.length := by omega
    simp only [hi, ↓reduceDIte]; split_ifs with hj
    · exact (π.lo_lt_hi ⟨i.val, hi⟩).trans_le (π.hi_le_lo ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij)
    · rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
      · rw [show (⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ : Fin π.length) =
            ⟨i.val, hi⟩ from Fin.ext heq.symm]; exact π.lo_lt_hi ⟨i.val, hi⟩
      · exact (π.lo_lt_hi ⟨i.val, hi⟩).trans_le
          ((π.hi_le_lo ⟨i.val, hi⟩ ⟨π.length - 1, Nat.sub_lt π.length_pos Nat.one_pos⟩ hlt).trans
            (π.lo_lt_hi _).le)
  have hle := Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hle; omega

/-- Finite linearly ordered types have finitely many `JumpChain`s. -/
noncomputable instance instFintypeJumpChain [Fintype ι] : Fintype (JumpChain ι) := by
  classical
  refine Fintype.ofInjective (fun π : JumpChain ι ↦
      (⟨⟨π.length, π.length_lt_card⟩, fun j ↦ (π.lo j, π.hi j)⟩ :
        (n : Fin (Fintype.card ι)) × (Fin n.val → ι × ι))) fun π₁ π₂ h ↦ ?_
  have hlen : π₁.length = π₂.length := by simpa using congrArg (fun p ↦ p.1.val) h
  refine JumpChain.ext hlen (fun j ↦ ?_) (fun j ↦ ?_)
  · cases π₁; cases π₂; dsimp only at hlen; subst hlen
    exact congrArg Prod.fst (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) j)
  · cases π₁; cases π₂; dsimp only at hlen; subst hlen
    exact congrArg Prod.snd (congrFun (eq_of_heq (Sigma.mk.inj_iff.mp h).2) j)

/-- Any finite linearly ordered type with `2 ≤ Fintype.card ι` admits a `JumpChain`. -/
theorem JumpChain.nonempty_of_two_le_card [Fintype ι] (h : 2 ≤ Fintype.card ι) :
    Nonempty (JumpChain ι) := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  exact (lt_or_gt_of_ne hab).elim
    (fun h1 ↦ ⟨⟨1, Nat.one_pos, fun _ ↦ a, fun _ ↦ b, fun _ ↦ h1, fun _ _ _ ↦ by omega⟩⟩)
    (fun h1 ↦ ⟨⟨1, Nat.one_pos, fun _ ↦ b, fun _ ↦ a, fun _ ↦ h1, fun _ _ _ ↦ by omega⟩⟩)

/-- Jump event `E_π(F, λ) = ⋂_j {x | λ < edist (F (π.hi j) x) (F (π.lo j) x)}`. -/
def jumpChainSet {α : Type*} (F : ι → α → M) (lam : ℝ) (π : JumpChain ι) : Set α :=
  {x | ∀ j : Fin π.length, ENNReal.ofReal lam < edist (F (π.hi j) x) (F (π.lo j) x)}

/-- Explicit unfolding of `jumpChainSet`. -/
theorem jumpChainSet_def {α : Type*} (F : ι → α → M) (lam : ℝ) (π : JumpChain ι) :
    jumpChainSet F lam π =
      {x | ∀ j : Fin π.length, ENNReal.ofReal lam < edist (F (π.hi j) x) (F (π.lo j) x)} := rfl

/-- Membership characterization for `jumpChainSet`. -/
@[simp, grind =]
theorem mem_jumpChainSet_iff {α : Type*} (F : ι → α → M) (lam : ℝ) (π : JumpChain ι) (x : α) :
    x ∈ jumpChainSet F lam π ↔
      ∀ j : Fin π.length, ENNReal.ofReal lam < edist (F (π.hi j) x) (F (π.lo j) x) := Iff.rfl

/-- Measurability of `jumpChainSet` for strongly measurable functions into a normed group. -/
theorem measurableSet_jumpChainSet {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (F : ι → α → E) (hF : ∀ i, StronglyMeasurable (F i)) (lam : ℝ) (π : JumpChain ι) :
    MeasurableSet (jumpChainSet F lam π) := by
  rw [show jumpChainSet F lam π =
      ⋂ j : Fin π.length, {x | ENNReal.ofReal lam < ‖F (π.hi j) x - F (π.lo j) x‖ₑ} by
    ext x; simp [eDist_eq_eNorm_sub]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt measurable_const ((hF (π.hi j)).sub (hF (π.lo j))).eNorm

/-- `eJumpCount Set.univ lam (fun i ↦ F i x)` equals the supremum over `π : JumpChain ι` of
`π.length * 1_{E_π(F, lam)}(x)`. -/
theorem eJumpCount_eq_iSup_jumpChain {α : Type*} (F : ι → α → M) (lam : ℝ) (x : α) :
    eJumpCount Set.univ lam (fun i ↦ F i x) =
      ⨆ π : JumpChain ι, (jumpChainSet F lam π).indicator (fun _ ↦ (π.length : ℝ≥0∞)) x := by
  refine le_antisymm (iSup_le fun J ↦ iSup_le fun ⟨lo, hi, h⟩ ↦ ?_) (iSup_le fun π ↦ ?_)
  · rcases Nat.eq_zero_or_pos J with rfl | hJ; · simp
    exact le_iSup_of_le (⟨J, hJ, lo, hi, h.2.1, h.2.2.1⟩ : JumpChain ι)
      (by rw [Set.indicator_of_mem h.2.2.2])
  · by_cases hx : x ∈ jumpChainSet F lam π
    · rw [Set.indicator_of_mem hx, eJumpCount_def]
      exact le_iSup_of_le π.length (le_iSup_of_le
        ⟨π.lo, π.hi, ⟨fun _ ↦ ⟨trivial, trivial⟩, π.lo_lt_hi, π.hi_le_lo, hx⟩⟩ le_rfl)
    · rw [Set.indicator_of_notMem hx]; exact zero_le

/-- Admissible measurable weight families `w ∈ 𝒲_λ(F)` for jump dualization. -/
def IsAdmissibleJumpWeight {α : Type*} [MeasurableSpace α] [Fintype ι]
    (F : ι → α → M) (lam : ℝ) (w : JumpChain ι → α → ℝ) : Prop :=
  (∀ π, Measurable (w π)) ∧ (∀ π x, 0 ≤ w π x) ∧
  (∀ π x, x ∉ jumpChainSet F lam π → w π x = 0) ∧ (∀ x, ∑ π : JumpChain ι, w π x ≤ 1)

/-- Explicit unfolding of `IsAdmissibleJumpWeight`. -/
theorem isAdmissibleJumpWeight_def {α : Type*} [MeasurableSpace α] [Fintype ι]
    (F : ι → α → M) (lam : ℝ) (w : JumpChain ι → α → ℝ) :
    IsAdmissibleJumpWeight F lam w =
      ((∀ π, Measurable (w π)) ∧ (∀ π x, 0 ≤ w π x) ∧
       (∀ π x, x ∉ jumpChainSet F lam π → w π x = 0) ∧
       (∀ x, ∑ π : JumpChain ι, w π x ≤ 1)) := rfl

/-- Characterization of `IsAdmissibleJumpWeight`. -/
@[simp, grind =]
theorem isAdmissibleJumpWeight_iff {α : Type*} [MeasurableSpace α] [Fintype ι]
    (F : ι → α → M) (lam : ℝ) (w : JumpChain ι → α → ℝ) :
    IsAdmissibleJumpWeight F lam w ↔
      (∀ π, Measurable (w π)) ∧ (∀ π x, 0 ≤ w π x) ∧
      (∀ π x, x ∉ jumpChainSet F lam π → w π x = 0) ∧
      (∀ x, ∑ π : JumpChain ι, w π x ≤ 1) := Iff.rfl

/-- The zero weight family is always admissible. -/
theorem isAdmissibleJumpWeight_zero {α : Type*} [MeasurableSpace α] [Fintype ι]
    (F : ι → α → M) (lam : ℝ) : IsAdmissibleJumpWeight F lam (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ measurable_const, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Positive non-vacuity witness for `IsAdmissibleJumpWeight` on nontrivial `Fin 2` and `ℝ`. -/
theorem exists_isAdmissibleJumpWeight_nontrivial :
    ∃ (F : Fin 2 → ℝ → ℝ) (w : JumpChain (Fin 2) → ℝ → ℝ),
      IsAdmissibleJumpWeight F (1 / 2) w ∧ ∃ π x, 0 < w π x := by
  let π₀ : JumpChain (Fin 2) := ⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by decide,
    fun _ _ _ ↦ by omega⟩
  have huniq : ∀ π : JumpChain (Fin 2), π = π₀ := fun π ↦ by
    have hlt : π.length < 2 := by simpa using π.length_lt_card
    have hlen : π.length = 1 := by have := π.length_pos; omega
    refine JumpChain.ext hlen (fun j ↦ Fin.ext ?_) (fun j ↦ Fin.ext ?_)
    · have := π.lo_lt_hi j; have := (π.hi j).isLt; change (π.lo j).val = 0; omega
    · have := π.lo_lt_hi j; have := (π.hi j).isLt; change (π.hi j).val = 1; omega
  refine ⟨fun i _ ↦ (i.val : ℝ), fun _ _ ↦ 1, ⟨fun _ ↦ measurable_const, fun _ _ ↦ zero_le_one,
    fun π x hnot ↦ ?_, fun _ ↦ by
      rw [show (Finset.univ : Finset (JumpChain (Fin 2))) = {π₀} by ext π; simp [huniq π]]; simp⟩,
    π₀, 0, zero_lt_one⟩
  exfalso; apply hnot; rw [huniq π, mem_jumpChainSet_iff]; intro _
  simp [π₀, edist_dist]

/-- Negative non-tautology witness for `IsAdmissibleJumpWeight` on nontrivial `Fin 2` and `ℝ`. -/
theorem exists_not_isAdmissibleJumpWeight_nontrivial :
    ∃ (F : Fin 2 → ℝ → ℝ) (w : JumpChain (Fin 2) → ℝ → ℝ),
      ¬ IsAdmissibleJumpWeight F (1 / 2) w := by
  let π₀ : JumpChain (Fin 2) := ⟨1, Nat.one_pos, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ by decide,
    fun _ _ _ ↦ by omega⟩
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 2, fun h ↦ ?_⟩
  have h2 := h.2.2.1 π₀ 0 (fun hmem ↦ by simpa using hmem 0); norm_num at h2

private noncomputable def softmaxJumpWeight {α : Type*} [Fintype ι] (F : ι → α → M) (lam : ℝ)
    (n : ℕ) (π : JumpChain ι) (x : α) : ℝ :=
  ((jumpChainSet F lam π).indicator (fun _ ↦ Real.exp ((n : ℝ) * (π.length : ℝ))) x) /
    (1 + ∑ σ : JumpChain ι, (jumpChainSet F lam σ).indicator
      (fun _ ↦ Real.exp ((n : ℝ) * (σ.length : ℝ))) x)

private lemma tendsto_softmax_jump_sum {α : Type*} [Fintype ι] (F : ι → α → M) (lam : ℝ) (x : α) :
    Tendsto (fun n : ℕ ↦ ∑ π : JumpChain ι, (π.length : ℝ) * softmaxJumpWeight F lam n π x)
      atTop (𝓝 (eJumpCount Set.univ lam (fun i ↦ F i x)).toReal) := by
  classical
  let S : Finset (JumpChain ι) := Finset.univ.filter fun π ↦ x ∈ jumpChainSet F lam π
  simp_rw [show ∀ n : ℕ, ∑ π : JumpChain ι, (π.length : ℝ) * softmaxJumpWeight F lam n π x =
      (∑ π ∈ S, (π.length : ℝ) * Real.exp ((n : ℝ) * (π.length : ℝ))) /
        (1 + ∑ σ ∈ S, Real.exp ((n : ℝ) * (σ.length : ℝ))) from fun n ↦ by
    simp only [softmaxJumpWeight, Set.indicator_apply, ite_div, zero_div, mul_ite, mul_zero,
      ← Finset.sum_filter, S, Finset.sum_div, mul_div_assoc]]
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · have hN0 : eJumpCount Set.univ lam (fun i ↦ F i x) = 0 := by
      rw [eJumpCount_eq_iSup_jumpChain, ENNReal.iSup_eq_zero]
      exact fun π ↦ Set.indicator_of_notMem (fun hx ↦
        Finset.notMem_empty π (hSempty ▸ Finset.mem_filter.mpr ⟨by simp, hx⟩)) _
    simp [hSempty, hN0]
  · obtain ⟨π₀, hπ₀S, hπ₀max⟩ := Finset.exists_max_image S (fun π ↦ π.length) hSne
    set K : ℕ := π₀.length
    have hN_eq : eJumpCount Set.univ lam (fun i ↦ F i x) = (K : ℝ≥0∞) := by
      rw [eJumpCount_eq_iSup_jumpChain]
      refine le_antisymm (iSup_le fun π ↦ ?_)
        (le_iSup_of_le π₀ (by rw [Set.indicator_of_mem (Finset.mem_filter.mp hπ₀S).2]))
      by_cases hx : x ∈ jumpChainSet F lam π
      · rw [Set.indicator_of_mem hx]
        exact Nat.cast_le.mpr (hπ₀max π (Finset.mem_filter.mpr ⟨by simp, hx⟩))
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    rw [hN_eq, ENNReal.toReal_natCast]
    let S_top : Finset (JumpChain ι) := S.filter fun π ↦ π.length = K
    have hc_pos : (0 : ℝ) < (S_top.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨π₀, Finset.mem_filter.mpr ⟨hπ₀S, rfl⟩⟩)
    simp_rw [show ∀ n : ℕ,
        (∑ π ∈ S, (π.length : ℝ) * Real.exp ((n : ℝ) * (π.length : ℝ))) /
          (1 + ∑ σ ∈ S, Real.exp ((n : ℝ) * (σ.length : ℝ))) =
        (∑ π ∈ S, (π.length : ℝ) * Real.exp (-((n : ℝ) * ((K : ℝ) - (π.length : ℝ))))) /
          (Real.exp (-((n : ℝ) * (K : ℝ))) +
            ∑ σ ∈ S, Real.exp (-((n : ℝ) * ((K : ℝ) - (σ.length : ℝ))))) from fun n ↦ by
      rw [← mul_div_mul_right _ _ (Real.exp_pos (-((n : ℝ) * (K : ℝ)))).ne']; congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      · rw [add_mul, one_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring]
    have hterm : ∀ π ∈ S, Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * ((K : ℝ) - (π.length : ℝ)))))
        atTop (𝓝 (if π.length = K then (1 : ℝ) else 0)) := fun π hπ ↦ by
      split_ifs with heq; · simp [heq]
      exact Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        Tendsto.atTop_mul_const (sub_pos.mpr (Nat.cast_lt.mpr
          (lt_of_le_of_ne (hπ₀max π hπ) heq))) tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦ ∑ π ∈ S, (π.length : ℝ) *
        Real.exp (-((n : ℝ) * ((K : ℝ) - (π.length : ℝ))))) atTop
        (𝓝 ((S_top.card : ℝ) * (K : ℝ))) := by
      have hsum := tendsto_finsetSum S fun π hπ ↦ (hterm π hπ).const_mul (π.length : ℝ)
      rwa [show ∑ π ∈ S, (π.length : ℝ) * (if π.length = K then (1 : ℝ) else 0) =
          (S_top.card : ℝ) * (K : ℝ) by
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2],
          Finset.sum_const, nsmul_eq_mul]] at hsum
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (K : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        Tendsto.atTop_mul_const (Nat.cast_pos.mpr π₀.length_pos) tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * (K : ℝ))) +
        ∑ σ ∈ S, Real.exp (-((n : ℝ) * ((K : ℝ) - (σ.length : ℝ))))) atTop
        (𝓝 (S_top.card : ℝ)) := by
      have hsum := hexp0.add (tendsto_finsetSum S hterm)
      rwa [zero_add, Finset.sum_boole] at hsum
    simpa only [Pi.div_def, mul_div_cancel_left₀ (K : ℝ) hc_pos.ne'] using hnum.div hden hc_pos.ne'

/-- **Exact $L^p$ duality for the $\lambda$-jump counting function** (unscaled form): for finite
`ι` and any `p : ℝ≥0∞`, `‖N_λ(F)^{1/2}‖_p = ⨆_{w ∈ 𝒲_λ(F)} ‖(∑_π J_π w_π)^{1/2}‖_p`. -/
theorem eLpNorm_eJumpCount_rpow_half_eq_iSup_weight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [Fintype ι] {p : ℝ≥0∞} (F : ι → α → M) (lam : ℝ)
    (hE : ∀ π : JumpChain ι, MeasurableSet (jumpChainSet F lam π)) :
    eLpNorm (fun x ↦ eJumpCount Set.univ lam (fun i ↦ F i x) ^ (1 / 2 : ℝ)) p μ =
      ⨆ (w : JumpChain ι → α → ℝ) (_ : IsAdmissibleJumpWeight F lam w),
        eLpNorm (fun x ↦ Real.sqrt (∑ π : JumpChain ι, (π.length : ℝ) * w π x)) p μ := by
  let N : α → ℝ≥0∞ := fun x ↦ eJumpCount Set.univ lam (fun i ↦ F i x)
  have hfin : ∀ x, N x ≠ ∞ := fun x ↦ ne_of_lt (lt_of_le_of_lt (by
    rw [show N x = _ from eJumpCount_eq_iSup_jumpChain F lam x]; refine iSup_le fun π ↦ ?_
    by_cases hx : x ∈ jumpChainSet F lam π
    · rw [Set.indicator_of_mem hx]; exact Nat.cast_le.mpr π.length_lt_card.le
    · rw [Set.indicator_of_notMem hx]; exact zero_le) (ENNReal.natCast_lt_top (Fintype.card ι)))
  have hsqrt_enorm : ∀ x, ‖Real.sqrt (N x).toReal‖ₑ = N x ^ (1 / 2 : ℝ) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal (hfin x)]
  have hN_meas : Measurable N := by
    rw [show N = fun x ↦ ⨆ π : JumpChain ι,
      (jumpChainSet F lam π).indicator (fun _ ↦ (π.length : ℝ≥0∞)) x
      from funext (eJumpCount_eq_iSup_jumpChain F lam)]
    exact Measurable.iSup fun π ↦ measurable_const.indicator (hE π)
  have htarget : AEStronglyMeasurable (fun x ↦ Real.sqrt (N x).toReal) μ :=
    (Real.continuous_sqrt.measurable.comp hN_meas.ennreal_toReal).aestronglyMeasurable
  apply le_antisymm
  · have hw_adm : ∀ n, IsAdmissibleJumpWeight F lam (softmaxJumpWeight F lam n) := fun n ↦ by
      have hden : ∀ x, 0 < 1 + ∑ σ : JumpChain ι,
          (jumpChainSet F lam σ).indicator (fun _ ↦ Real.exp ((n : ℝ) * (σ.length : ℝ))) x :=
        fun x ↦ add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun σ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)
      refine ⟨fun π ↦ (measurable_const.indicator (hE π)).div (measurable_const.add
        (Finset.measurable_fun_sum Finset.univ fun σ _ ↦ measurable_const.indicator (hE σ))),
        fun π x ↦ div_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x) (hden x).le,
        fun π x hnot ↦ by simp [softmaxJumpWeight, Set.indicator_of_notMem hnot], fun x ↦ by
          simp only [softmaxJumpWeight, ← Finset.sum_div]
          exact (div_le_one (hden x)).mpr (le_add_of_nonneg_left zero_le_one)⟩
    rw [show eLpNorm (fun x ↦ N x ^ (1 / 2 : ℝ)) p μ = eLpNorm (fun x ↦ Real.sqrt (N x).toReal) p μ
      by simp_rw [← hsqrt_enorm]; exact eLpNorm_eNorm _ htarget]
    exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦
        le_iSup_of_le (softmaxJumpWeight F lam n) (le_iSup_of_le (hw_adm n) le_rfl))
      (fun n ↦ (Real.continuous_sqrt.measurable.comp <| Finset.measurable_fun_sum Finset.univ
        fun π _ ↦ measurable_const.mul ((hw_adm n).1 π)).aestronglyMeasurable)
      htarget (ae_of_all _ fun x ↦ (Real.continuous_sqrt.tendsto _).comp
        (tendsto_softmax_jump_sum F lam x))
  · refine iSup_le fun w ↦ iSup_le fun hw ↦ eLpNorm_mono_eNorm_ae
      ((Real.continuous_sqrt.measurable.comp <| Finset.measurable_fun_sum Finset.univ fun π _ ↦
        measurable_const.mul (hw.1 π)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [eNorm_eq_self, ← hsqrt_enorm, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
      Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    calc ∑ π : JumpChain ι, (π.length : ℝ) * w π x
        ≤ ∑ π : JumpChain ι, (N x).toReal * w π x := Finset.sum_le_sum fun π _ ↦ by
            by_cases hx : x ∈ jumpChainSet F lam π
            · refine mul_le_mul_of_nonneg_right ?_ (hw.2.1 π x)
              simpa using ENNReal.toReal_mono (hfin x) (show (π.length : ℝ≥0∞) ≤ N x by
                rw [show N x = _ from eJumpCount_eq_iSup_jumpChain F lam x]
                exact le_iSup_of_le π (by rw [Set.indicator_of_mem hx]))
            · rw [hw.2.2.1 π x hx, mul_zero, mul_zero]
      _ = (N x).toReal * ∑ π : JumpChain ι, w π x := (Finset.mul_sum _ _ _).symm
      _ ≤ (N x).toReal :=
          (mul_le_mul_of_nonneg_left (hw.2.2.2 x) ENNReal.toReal_nonneg).trans_eq (mul_one _)

/-- **Exact $L^p$ duality for the $\lambda$-jump counting function** (scaled form):
`‖λ N_λ(F)^{1/2}‖_p = λ · ⨆_{w ∈ 𝒲_λ(F)} ‖(∑_π J_π w_π)^{1/2}‖_p`. -/
theorem eLpNorm_mul_eJumpCount_rpow_half_eq_mul_iSup_weight {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [Fintype ι] {p : ℝ≥0∞} (F : ι → α → M) (lam : ℝ)
    (hE : ∀ π : JumpChain ι, MeasurableSet (jumpChainSet F lam π)) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
        eJumpCount Set.univ lam (fun i ↦ F i x) ^ (1 / 2 : ℝ)) p μ =
      ENNReal.ofReal lam *
        ⨆ (w : JumpChain ι → α → ℝ) (_ : IsAdmissibleJumpWeight F lam w),
          eLpNorm (fun x ↦ Real.sqrt (∑ π : JumpChain ι, (π.length : ℝ) * w π x)) p μ := by
  have hN : Measurable (fun x ↦ eJumpCount Set.univ lam (fun i ↦ F i x)) := by
    rw [show (fun x ↦ eJumpCount Set.univ lam (fun i ↦ F i x)) =
      fun x ↦ ⨆ π : JumpChain ι, (jumpChainSet F lam π).indicator (fun _ ↦ (π.length : ℝ≥0∞)) x
      from funext (eJumpCount_eq_iSup_jumpChain F lam)]
    exact Measurable.iSup fun π ↦ measurable_const.indicator (hE π)
  rw [eLpNorm_const_mul_ennreal (hN.pow_const (1 / 2 : ℝ)).aestronglyMeasurable,
    eLpNorm_eJumpCount_rpow_half_eq_iSup_weight F lam hE]

/-- **Equivalence of jump operator bounds and weighted jump bounds** for finite operator families
on `L^p(μ)`. -/
theorem eLpNorm_eJumpCount_op_le_iff_weight_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : ι → (Lp ℂ p μ →L[ℂ] Lp ℂ p μ)) (C : ℝ≥0∞) :
    (∀ f : Lp ℂ p μ,
      (⨆ (lam : ℝ) (_ : 0 < lam),
        eLpNorm (fun x ↦ ENNReal.ofReal lam *
          eJumpCount Set.univ lam (fun i ↦ S i f x) ^ (1 / 2 : ℝ)) p μ) ≤
        C * eLpNorm f p μ) ↔
    (∀ (f : Lp ℂ p μ) (lam : ℝ), 0 < lam →
      ∀ w : JumpChain ι → α → ℝ, IsAdmissibleJumpWeight (fun i x ↦ S i f x) lam w →
        ENNReal.ofReal lam *
          eLpNorm (fun x ↦ Real.sqrt (∑ π : JumpChain ι, (π.length : ℝ) * w π x)) p μ ≤
          C * eLpNorm f p μ) := by
  have hE : ∀ (f : Lp ℂ p μ) (lam : ℝ) (π : JumpChain ι),
      MeasurableSet (jumpChainSet (fun i x ↦ S i f x) lam π) := fun f lam π ↦
    measurableSet_jumpChainSet (fun i x ↦ S i f x) (fun i ↦ Lp.stronglyMeasurable (S i f)) lam π
  refine ⟨fun h f lam hlam w hw ↦ ?_, fun h f ↦ iSup_le fun lam ↦ iSup_le fun hlam ↦ ?_⟩
  · have h1 := (le_iSup_of_le lam (le_iSup_of_le hlam le_rfl)).trans (h f)
    rw [eLpNorm_mul_eJumpCount_rpow_half_eq_mul_iSup_weight _ lam (hE f lam)] at h1
    exact (mul_le_mul_right (le_iSup_of_le w (le_iSup_of_le hw le_rfl) :
      _ ≤ ⨆ (w' : JumpChain ι → α → ℝ) (_ : IsAdmissibleJumpWeight (fun i x ↦ S i f x) lam w'),
        eLpNorm (fun x ↦ Real.sqrt (∑ π : JumpChain ι, (π.length : ℝ) * w' π x)) p μ) _).trans h1
  · rw [eLpNorm_mul_eJumpCount_rpow_half_eq_mul_iSup_weight _ lam (hE f lam), ENNReal.mul_iSup]
    refine iSup_le fun w ↦ ?_; rw [ENNReal.mul_iSup]; exact iSup_le fun hw ↦ h f lam hlam w hw

end JumpCounting

end MeasureTheory
