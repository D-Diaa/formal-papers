module

public import PaperLib.Optimization.BurerMonteiro.MinimalIntersection

/-!
# Waldspurger–Waters Rank Optimality and Six-Dimensional Elliptope Realization
Sharpness of the smooth Burer–Monteiro rank threshold under minimal intersection and an explicit
six-dimensional MaxCut / PhaseCut elliptope realization (`n = m = 6, p = 2, r₀ = 1`).

## Main declarations
- `Optimization.waldspurger_waters_rank_optimality`,
  `Optimization.elliptope_fin_six_waldspurger_waters_witness`.
-/

@[expose] public section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Matrix.Norms.Frobenius

namespace Optimization

/-- Local Frobenius-norm topological space instance on finite real matrices. -/
noncomputable local instance (priority := 2000) instTopologicalSpaceMatrixFrobeniusRankOpt
    (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  frobeniusMatrixTopology m n

private noncomputable def rankOptEntryCLM (m n : Type*) [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact norm_apply_le_frobenius_norm M i j

private lemma continuous_finsetSum {ι X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_matrix_mul {X m n p : Type*} [TopologicalSpace X]
    [Fintype m] [Fintype n] [Fintype p] {f : X → Matrix m n ℝ} {g : X → Matrix n p ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y ↦ f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private lemma split_horizontal_vertical {ι : Type*} [Fintype ι] {p : ℕ}
    {V : Matrix ι (Fin p) ℝ} (hV_pd : (Vᵀ * V).PosDef) (W : Matrix ι (Fin p) ℝ) :
    ∃ (W_hor : Matrix ι (Fin p) ℝ) (Ω : Matrix (Fin p) (Fin p) ℝ),
      (Vᵀ * W_hor).IsSymm ∧ Ωᵀ = -Ω ∧ W = W_hor + V * Ω := by
  classical
  let E_V := bmGaugeSlice V
  let Skew_p := skewSymmSubmodule p
  let vert_V : Skew_p →ₗ[ℝ] Matrix ι (Fin p) ℝ :=
    { toFun := fun u ↦ V * u.1
      map_add' := fun u₁ u₂ ↦ Matrix.mul_add _ u₁.1 u₂.1
      map_smul' := fun c u ↦ Matrix.mul_smul _ c u.1 }
  let ψ_V : E_V × Skew_p →ₗ[ℝ] Matrix ι (Fin p) ℝ := LinearMap.coprod E_V.subtype vert_V
  have hψ_inj : Function.Injective ψ_V := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, u⟩ hker
    have hzu : z.1 + V * u.1 = 0 := hker
    have hz_eq : z.1 = -(V * u.1) := eq_neg_of_add_eq_zero_left hzu
    have hGO_symm : ((Vᵀ * V) * u.1).IsSymm := by
      have h1 : (Vᵀ * V) * u.1 = -(Vᵀ * z.1) := by
        rw [hz_eq, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [Matrix.IsSymm, h1, transpose_neg, z.2.eq]
    have hu0 : u.1 = 0 := eq_zero_of_posDef_mul_skewSymm hV_pd u.2 hGO_symm
    have hz0 : z.1 = 0 := by rw [hz_eq, hu0, Matrix.mul_zero, neg_zero]
    exact Prod.ext (Subtype.ext hz0) (Subtype.ext hu0)
  let L_sk : Matrix ι (Fin p) ℝ →ₗ[ℝ] Skew_p :=
    { toFun := fun M ↦ ⟨Vᵀ * M - (Vᵀ * M)ᵀ, by
        change (Vᵀ * M - (Vᵀ * M)ᵀ)ᵀ = -(Vᵀ * M - (Vᵀ * M)ᵀ)
        rw [transpose_sub, transpose_transpose, neg_sub]⟩
      map_add' := fun M₁ M₂ ↦ Subtype.ext (by
        change Vᵀ * (M₁ + M₂) - (Vᵀ * (M₁ + M₂))ᵀ =
          (Vᵀ * M₁ - (Vᵀ * M₁)ᵀ) + (Vᵀ * M₂ - (Vᵀ * M₂)ᵀ)
        rw [Matrix.mul_add, transpose_add]; abel)
      map_smul' := fun c M ↦ Subtype.ext (by
        change Vᵀ * (c • M) - (Vᵀ * (c • M))ᵀ = c • (Vᵀ * M - (Vᵀ * M)ᵀ)
        rw [Matrix.mul_smul, transpose_smul, smul_sub]) }
  have hker_L : LinearMap.ker L_sk = E_V := by
    ext M
    simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, L_sk,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  have hfin_add := L_sk.finrank_range_add_finrank_ker
  rw [hker_L] at hfin_add
  have hrange_le : Module.finrank ℝ (LinearMap.range L_sk) ≤ Module.finrank ℝ Skew_p :=
    Submodule.finrank_le _
  have hdom_ge : Module.finrank ℝ (Matrix ι (Fin p) ℝ) ≤ Module.finrank ℝ (E_V × Skew_p) := by
    rw [Module.finrank_prod]; omega
  have hdom_le : Module.finrank ℝ (E_V × Skew_p) ≤ Module.finrank ℝ (Matrix ι (Fin p) ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hψ_surj : Function.Surjective ψ_V :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm hdom_le hdom_ge)).mp hψ_inj
  obtain ⟨⟨⟨W_hor, hW_hor_mem⟩, ⟨Ω, hΩ_skew⟩⟩, hW_sum⟩ := hψ_surj W
  exact ⟨W_hor, Ω, hW_hor_mem, hΩ_skew, hW_sum.symm⟩

private lemma eventually_bmLinearizedTangent_trace_nonneg_of_coercive
    {ι κ : Type*} [Fintype ι] [Finite κ]
    {A : κ → Matrix ι ι ℝ} {p : ℕ}
    {C₀_symm : Matrix.SymmFrobenius ι} {C₀ : Matrix ι ι ℝ} {V : Matrix ι (Fin p) ℝ}
    {V_fn : Matrix.SymmFrobenius ι → Matrix ι (Fin p) ℝ}
    {C₂_fn : Matrix.SymmFrobenius ι → Matrix ι ι ℝ}
    (hV_pd : (Vᵀ * V).PosDef)
    (hcoercive : ∀ W ∈ bmLinearizedTangent A V ⊓ bmGaugeSlice V,
      ‖W‖ ^ 2 ≤ (Wᵀ * (C₀ * W)).trace)
    (hV_pt : V_fn C₀_symm = V) (hV_cont : ContinuousAt V_fn C₀_symm)
    (hC₂_pt : C₂_fn C₀_symm = C₀) (hC₂_cont : ContinuousAt C₂_fn C₀_symm)
    (hev_kkt : ∀ᶠ C' in 𝓝 C₀_symm, (C₂_fn C').IsSymm ∧ C₂_fn C' * V_fn C' = 0) :
    ∀ᶠ C' in 𝓝 C₀_symm,
      ∀ W ∈ bmLinearizedTangent A (V_fn C'), 0 ≤ (C₂_fn C' * (W * Wᵀ)).trace := by
  classical
  cases nonempty_fintype κ
  let H_V : Submodule ℝ (Matrix ι (Fin p) ℝ) := bmLinearizedTangent A V ⊓ bmGaugeSlice V
  let pen0 : Matrix ι (Fin p) ℝ → ℝ := fun Z ↦
    (∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2) + ‖Vᵀ * Z - Zᵀ * V‖ ^ 2
  have hpen_zero_iff0 : ∀ Z : Matrix ι (Fin p) ℝ, pen0 Z = 0 → Z ∈ H_V := fun Z h0 ↦ by
    have h1_nn : 0 ≤ ∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2_nn : 0 ≤ ‖Vᵀ * Z - Zᵀ * V‖ ^ 2 := sq_nonneg _
    change (∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2) + ‖Vᵀ * Z - Zᵀ * V‖ ^ 2 = 0 at h0
    have hs0 : ∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2 = 0 :=
      le_antisymm (by linarith) h1_nn
    have hn0 : ‖Vᵀ * Z - Zᵀ * V‖ ^ 2 = 0 := le_antisymm (by linarith) h2_nn
    refine ⟨?_, ?_⟩
    · ext k
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hs0 k (Finset.mem_univ k))
    · have hsub0 : Vᵀ * Z - Zᵀ * V = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)
      change (Vᵀ * Z)ᵀ = Vᵀ * Z
      rw [transpose_mul, transpose_transpose, sub_eq_zero.mp hsub0]
  let S_mat : Set (Matrix ι (Fin p) ℝ) := Metric.sphere 0 1
  by_cases hS_ne : S_mat.Nonempty
  · let K_bad : Set (Matrix ι (Fin p) ℝ) := S_mat ∩ {Z | (Zᵀ * (C₀ * Z)).trace ≤ 1 / 2}
    have hK_comp : IsCompact K_bad := (isCompact_sphere 0 1).inter_right <|
      isClosed_le (Continuous.matrix_trace ((Continuous.matrix_transpose continuous_id).matrix_mul
        (continuous_const.matrix_mul continuous_id))) continuous_const
    have hpen0_cont : Continuous pen0 := by
      refine Continuous.add (continuous_finsetSum _ fun k _ ↦ ?_) ?_
      · refine Continuous.pow ?_ 2
        simp only [sdpLinearMap_apply]
        exact Continuous.matrix_trace (continuous_const.matrix_mul
          ((continuous_id.matrix_mul continuous_const).add
            (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_id))))
      · exact Continuous.pow (Continuous.norm
          ((continuous_const.matrix_mul continuous_id).sub
            ((Continuous.matrix_transpose continuous_id).matrix_mul continuous_const))) 2
    have hex_Mpen : ∃ M_pen : ℝ, 0 ≤ M_pen ∧
        ∀ Z ∈ S_mat, 1 / 2 ≤ (Zᵀ * (C₀ * Z)).trace + M_pen * pen0 Z := by
      by_cases hK_ne : K_bad.Nonempty
      · obtain ⟨Z₀, hZ₀_K, hZ₀_min⟩ := hK_comp.exists_isMinOn hK_ne hpen0_cont.continuousOn
        have hpen_pos : 0 < pen0 Z₀ := by
          have hnn : 0 ≤ pen0 Z₀ := by dsimp [pen0]; positivity
          refine lt_of_le_of_ne hnn fun h0 ↦ ?_
          have hZ₀_HV : Z₀ ∈ H_V := hpen_zero_iff0 Z₀ h0.symm
          have hZ₀_norm : ‖Z₀‖ = 1 := by simpa [S_mat] using hZ₀_K.1
          have hge1 := hcoercive Z₀ hZ₀_HV
          rw [hZ₀_norm, one_pow] at hge1
          have hle_half : (Z₀ᵀ * (C₀ * Z₀)).trace ≤ 1 / 2 := hZ₀_K.2
          linarith
        let M_pen : ℝ := (‖C₀‖ + 1) / pen0 Z₀
        refine ⟨M_pen, div_nonneg (by linarith [norm_nonneg C₀]) hpen_pos.le, fun Z hZ_S ↦ ?_⟩
        by_cases hZ_in_K : (Zᵀ * (C₀ * Z)).trace ≤ 1 / 2
        · have hpen_ge : pen0 Z₀ ≤ pen0 Z := hZ₀_min ⟨hZ_S, hZ_in_K⟩
          have hZ_norm : ‖Z‖ = 1 := by simpa [S_mat] using hZ_S
          have hC₀_lb : -‖C₀‖ ≤ (Zᵀ * (C₀ * Z)).trace := by
            have hin : (Zᵀ * (C₀ * Z)).trace = ⟪Z, C₀ * Z⟫_ℝ := by
              rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
                conjTranspose_eq_transpose_of_trivial]
            have habs : |(Zᵀ * (C₀ * Z)).trace| ≤ ‖C₀‖ := by
              rw [hin]
              exact (abs_real_inner_le_norm Z (C₀ * Z)).trans
                ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul C₀ Z)
                  (norm_nonneg Z)).trans_eq (by rw [hZ_norm]; ring))
            exact (abs_le.mp habs).1
          have hM_mul : ‖C₀‖ + 1 ≤ M_pen * pen0 Z := by
            calc ‖C₀‖ + 1 = M_pen * pen0 Z₀ := (div_mul_cancel₀ _ hpen_pos.ne').symm
              _ ≤ M_pen * pen0 Z :=
                mul_le_mul_of_nonneg_left hpen_ge (div_nonneg (by linarith [norm_nonneg C₀])
                  hpen_pos.le)
          linarith
        · have hpen_nn : 0 ≤ M_pen * pen0 Z :=
            mul_nonneg (div_nonneg (by linarith [norm_nonneg C₀]) hpen_pos.le)
              (by dsimp [pen0]; positivity)
          linarith
      · refine ⟨0, le_rfl, fun Z hZ_S ↦ ?_⟩
        rw [zero_mul, add_zero]
        by_contra hlt
        exact hK_ne ⟨Z, hZ_S, le_of_not_ge hlt⟩
    obtain ⟨M_pen, hM_nn, hM_lb⟩ := hex_Mpen
    let K_A : ℝ := ∑ k : κ, ‖A k‖
    have hKA_nn : 0 ≤ K_A := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k)
    have hev_close : ∀ᶠ C' in 𝓝 C₀_symm,
        ‖C₂_fn C' - C₀‖ < 1 / 6 ∧
        M_pen * (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ < 1 / 6 ∧
        ‖V_fn C' - V‖ < 1 := by
      have h1 : ∀ᶠ C' in 𝓝 C₀_symm, ‖C₂_fn C' - C₀‖ < 1 / 6 := by
        have ht := hC₂_cont.tendsto; rw [hC₂_pt] at ht
        exact ht.eventually (Metric.ball_mem_nhds _ (by norm_num))
      let fac : ℝ := M_pen * (4 * K_A ^ 2 + 4) + 1
      have hfac_pos : 0 < fac := by positivity
      have h2 : ∀ᶠ C' in 𝓝 C₀_symm, ‖V_fn C' - V‖ < min 1 ((1 / 6) / fac) := by
        have ht := hV_cont.tendsto; rw [hV_pt] at ht
        exact ht.eventually (Metric.ball_mem_nhds _
          (lt_min zero_lt_one (div_pos (by norm_num) hfac_pos)))
      filter_upwards [h1, h2] with C' hc1 hc2
      refine ⟨hc1, ?_, (lt_min_iff.mp hc2).1⟩
      have hm := mul_lt_mul_of_pos_left (lt_min_iff.mp hc2).2 hfac_pos
      rw [mul_div_cancel₀ _ hfac_pos.ne'] at hm
      have hle_fac : M_pen * (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ ≤ fac * ‖V_fn C' - V‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [fac]; linarith) (norm_nonneg _)
      linarith
    obtain ⟨δ_Vpd, hδ_Vpd, hVpd_ball⟩ := exists_posDef_nhds hV_pd
    have hev_V_pd : ∀ᶠ C' in 𝓝 C₀_symm, ((V_fn C')ᵀ * V_fn C').PosDef := by
      have hcont : ContinuousAt (fun C' ↦ (V_fn C')ᵀ * V_fn C') C₀_symm :=
        continuousAt_matrix_mul
          ((Continuous.matrix_transpose continuous_id).continuousAt.comp hV_cont) hV_cont
      have hmem : ∀ᶠ C' in 𝓝 C₀_symm, ‖(V_fn C')ᵀ * V_fn C' - Vᵀ * V‖ < δ_Vpd := by
        have ht := hcont.tendsto; rw [hV_pt] at ht
        exact ht.eventually (Metric.ball_mem_nhds _ hδ_Vpd)
      filter_upwards [hmem] with C' hC'
      have hsym : ((V_fn C')ᵀ * V_fn C').IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
      exact hVpd_ball _ hsym hC'
    filter_upwards [hev_kkt, hev_V_pd, hev_close] with C' ⟨hC₂_symm', hC₂_V'_eq⟩ hV'_pd
      ⟨hdC₂, hdV_pen, hdV1⟩ W hW_tan
    obtain ⟨W_hor, Ω, hW_hor_mem, hΩ_skew, hW_split⟩ := split_horizontal_vertical hV'_pd W
    have hvert_tan : V_fn C' * Ω ∈ bmLinearizedTangent A (V_fn C') := by
      change sdpLinearMap A ((V_fn C' * Ω) * (V_fn C')ᵀ + V_fn C' * (V_fn C' * Ω)ᵀ) = 0
      have h0 : (V_fn C' * Ω) * (V_fn C')ᵀ + V_fn C' * (V_fn C' * Ω)ᵀ = 0 := by
        rw [transpose_mul, hΩ_skew, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
          add_neg_cancel]
      rw [h0, sdpLinearMap_zero]
    have hW_hor_tan : W_hor ∈ bmLinearizedTangent A (V_fn C') := by
      have hsub_tan := (bmLinearizedTangent A (V_fn C')).sub_mem hW_tan hvert_tan
      rwa [hW_split, add_sub_cancel_right] at hsub_tan
    have htr_red : (C₂_fn C' * (W * Wᵀ)).trace = (W_horᵀ * (C₂_fn C' * W_hor)).trace := by
      have h1 : C₂_fn C' * (V_fn C' * Ω) = 0 := by
        rw [← Matrix.mul_assoc, hC₂_V'_eq, Matrix.zero_mul]
      have h2 : (V_fn C' * Ω)ᵀ * C₂_fn C' = 0 := by
        have ht : ((V_fn C' * Ω)ᵀ * C₂_fn C')ᵀ = 0 := by
          rw [transpose_mul, transpose_transpose, hC₂_symm'.eq, h1]
        simpa using congr_arg Matrix.transpose ht
      have h3 : W_horᵀ * C₂_fn C' * (V_fn C' * Ω) = 0 := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_zero]
      rw [trace_mul_comm _ (W * Wᵀ), Matrix.mul_assoc, trace_mul_comm W, ← Matrix.mul_assoc,
        hW_split, transpose_add, Matrix.add_mul, h2, add_zero, Matrix.mul_add, Matrix.mul_assoc,
        h3, add_zero]
    rw [htr_red]
    by_cases hWh0 : W_hor = 0
    · simp [hWh0]
    · have hWh_pos : 0 < ‖W_hor‖ := norm_pos_iff.mpr hWh0
      let Z : Matrix ι (Fin p) ℝ := ‖W_hor‖⁻¹ • W_hor
      have hZ_norm : ‖Z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWh_pos),
          inv_mul_cancel₀ hWh_pos.ne']
      have hZ_S : Z ∈ S_mat := mem_sphere_zero_iff_norm.mpr hZ_norm
      have hZ_tan : Z ∈ bmLinearizedTangent A (V_fn C') :=
        (bmLinearizedTangent A (V_fn C')).smul_mem _ hW_hor_tan
      have hZ_hor : ((V_fn C')ᵀ * Z).IsSymm := (bmGaugeSlice (V_fn C')).smul_mem _ hW_hor_mem
      have htan0 : sdpLinearMap A (Z * (V_fn C')ᵀ + V_fn C' * Zᵀ) = 0 := hZ_tan
      have hhor0 : (V_fn C')ᵀ * Z - Zᵀ * V_fn C' = 0 := by
        have hs : ((V_fn C')ᵀ * Z)ᵀ = (V_fn C')ᵀ * Z := hZ_hor
        rw [transpose_mul, transpose_transpose] at hs
        exact sub_eq_zero.mpr hs.symm
      have hpen0_le : pen0 Z ≤ (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ ^ 2 := by
        have h1_le : (∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2) ≤
            4 * K_A ^ 2 * ‖V_fn C' - V‖ ^ 2 := by
          have hdiff_sdp : sdpLinearMap A (Z * Vᵀ + V * Zᵀ) =
              -(sdpLinearMap A (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ)) := by
            apply eq_neg_of_add_eq_zero_left
            rw [← sdpLinearMap_add]
            have heq : (Z * Vᵀ + V * Zᵀ) + (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ) =
                Z * (V_fn C')ᵀ + V_fn C' * Zᵀ := by
              simp only [transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
            rw [heq, htan0]
          rw [hdiff_sdp]
          calc ∑ k : κ, (-(sdpLinearMap A (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ)) k) ^ 2
              ≤ ∑ _k : κ, (2 * ‖A _k‖ * ‖V_fn C' - V‖) ^ 2 := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                change (-(sdpLinearMap A (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ) k)) ^ 2 ≤ _
                rw [neg_sq, sdpLinearMap_apply]
                have hM : ‖Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ‖ ≤ 2 * ‖V_fn C' - V‖ := by
                  have hm1 := (Matrix.frobenius_norm_mul Z (V_fn C' - V)ᵀ).trans_eq
                    (by rw [frobenius_norm_transpose, hZ_norm, one_mul])
                  have hm2 := (Matrix.frobenius_norm_mul (V_fn C' - V) Zᵀ).trans_eq
                    (by rw [frobenius_norm_transpose, hZ_norm, mul_one])
                  linarith [norm_add_le (Z * (V_fn C' - V)ᵀ) ((V_fn C' - V) * Zᵀ)]
                have htr : |(A k * (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ)).trace| ≤
                    2 * ‖A k‖ * ‖V_fn C' - V‖ := by
                  have hin : (A k * (Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ)).trace =
                      ⟪(A k)ᵀ, Z * (V_fn C' - V)ᵀ + (V_fn C' - V) * Zᵀ⟫_ℝ := by
                    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
                      conjTranspose_eq_transpose_of_trivial, transpose_transpose]
                  rw [hin]
                  exact ((abs_real_inner_le_norm _ _).trans_eq
                    (by rw [frobenius_norm_transpose])).trans
                    ((mul_le_mul_of_nonneg_left hM (norm_nonneg (A k))).trans_eq (by ring))
                exact sq_le_sq.mpr (htr.trans_eq (abs_of_nonneg (by positivity)).symm)
            _ ≤ 4 * K_A ^ 2 * ‖V_fn C' - V‖ ^ 2 := by
                have hsum_sq : ∑ k : κ, ‖A k‖ ^ 2 ≤ K_A ^ 2 :=
                  Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg (A k)
                calc ∑ k : κ, (2 * ‖A k‖ * ‖V_fn C' - V‖) ^ 2
                    = 4 * (∑ k : κ, ‖A k‖ ^ 2) * ‖V_fn C' - V‖ ^ 2 := by
                      simp only [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]; ring
                  _ ≤ 4 * K_A ^ 2 * ‖V_fn C' - V‖ ^ 2 :=
                      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h2_le : ‖Vᵀ * Z - Zᵀ * V‖ ^ 2 ≤ 4 * ‖V_fn C' - V‖ ^ 2 := by
          have heq : Vᵀ * Z - Zᵀ * V = -((V_fn C' - V)ᵀ * Z - Zᵀ * (V_fn C' - V)) := by
            have hs : ((V_fn C' - V)ᵀ * Z - Zᵀ * (V_fn C' - V)) + (Vᵀ * Z - Zᵀ * V) =
                (V_fn C')ᵀ * Z - Zᵀ * V_fn C' := by
              simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
            rw [hhor0] at hs
            exact eq_neg_of_add_eq_zero_right hs
          have hn : ‖Vᵀ * Z - Zᵀ * V‖ ≤ 2 * ‖V_fn C' - V‖ := by
            rw [heq, norm_neg]
            have hm1 := (Matrix.frobenius_norm_mul (V_fn C' - V)ᵀ Z).trans_eq
              (by rw [frobenius_norm_transpose, hZ_norm, mul_one])
            have hm2 := (Matrix.frobenius_norm_mul Zᵀ (V_fn C' - V)).trans_eq
              (by rw [frobenius_norm_transpose, hZ_norm, one_mul])
            linarith [norm_sub_le ((V_fn C' - V)ᵀ * Z) (Zᵀ * (V_fn C' - V))]
          exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
        change (∑ k : κ, (sdpLinearMap A (Z * Vᵀ + V * Zᵀ) k) ^ 2) + ‖Vᵀ * Z - Zᵀ * V‖ ^ 2 ≤ _
        linarith
      have hM_pen0_le : M_pen * pen0 Z < 1 / 6 := by
        have h1 : M_pen * pen0 Z ≤ M_pen * (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ ^ 2 := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpen0_le hM_nn
        have hsq_le : ‖V_fn C' - V‖ ^ 2 ≤ ‖V_fn C' - V‖ := by
          nlinarith [norm_nonneg (V_fn C' - V), hdV1]
        have h2 : M_pen * (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ ^ 2 ≤
            M_pen * (4 * K_A ^ 2 + 4) * ‖V_fn C' - V‖ :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith
      have hC₂_diff : |(Zᵀ * (C₂_fn C' * Z)).trace - (Zᵀ * (C₀ * Z)).trace| < 1 / 6 := by
        have hsub : (Zᵀ * (C₂_fn C' * Z)).trace - (Zᵀ * (C₀ * Z)).trace =
            ⟪Z, (C₂_fn C' - C₀) * Z⟫_ℝ := by
          rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
            conjTranspose_eq_transpose_of_trivial, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
        rw [hsub]
        exact ((abs_real_inner_le_norm Z ((C₂_fn C' - C₀) * Z)).trans
          ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul (C₂_fn C' - C₀) Z)
            (norm_nonneg Z)).trans_eq (by rw [hZ_norm]; ring))).trans_lt hdC₂
      have hZ_pos : 0 < (Zᵀ * (C₂_fn C' * Z)).trace := by
        have hlb := hM_lb Z hZ_S
        linarith [(abs_lt.mp hC₂_diff).1]
      have hscale : (W_horᵀ * (C₂_fn C' * W_hor)).trace =
          ‖W_hor‖ ^ 2 * (Zᵀ * (C₂_fn C' * Z)).trace := by
        have hW_eq : W_hor = ‖W_hor‖ • Z := by
          dsimp [Z]; rw [smul_smul, mul_inv_cancel₀ hWh_pos.ne', one_smul]
        conv_lhs => rw [hW_eq]
        rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
          trace_smul, smul_eq_mul, ← sq]
      rw [hscale]
      positivity
  · filter_upwards with C' W _
    have hW0 : W = 0 := by
      by_contra hne
      have hp : 0 < ‖W‖ := norm_pos_iff.mpr hne
      refine hS_ne ⟨‖W‖⁻¹ • W, mem_sphere_zero_iff_norm.mpr ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    simp [hW0]

/-! ### 1. Waldspurger–Waters Rank Optimality Theorem -/
section WaldspurgerWatersRankOptimality

/-- **Waldspurger–Waters rank optimality theorem**: under symmetric $A_k$, $1 \le |\kappa|$,
`IsRegularBMManifold A b (Fin p)`, and `HasBMMinimalIntersection A b p`, we have
$p(p + 1) / 2 + p \cdot r_0 \le |\kappa|$ ($r_0 = \mathrm{sdpMinRank}\;A\;b$) and a nonempty open
set $\mathcal{C} \subseteq \mathrm{SymmFrobenius}\;\iota$ with $0 < \mathrm{volume}(\mathcal{C})$ on
which every $C \in \mathcal{C}$ admits both a unique rank-$r_0$ global SDP minimizer $X_s$ and a
second-order critical point $V_\star \in \mathcal{M}_p$ with strict suboptimality
$\mathrm{sdpObj}\;C.\mathrm{toMatrix}\;X_s < \mathrm{bmObj}\;C.\mathrm{toMatrix}\;V_\star$. -/
theorem waldspurger_waters_rank_optimality {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {p : ℕ}
    (hA : ∀ k, (A k).IsSymm) (hm : 1 ≤ Fintype.card κ)
    (hreg : IsRegularBMManifold A b (Fin p)) (hmin : HasBMMinimalIntersection A b p) :
    p * (p + 1) / 2 + p * sdpMinRank A b ≤ Fintype.card κ ∧
    ∃ 𝒞 : Set (Matrix.SymmFrobenius ι),
      IsOpen 𝒞 ∧
      MeasurableSet 𝒞 ∧
      0 < MeasureTheory.volume 𝒞 ∧
      ∀ C ∈ 𝒞,
        (∃ X_s ∈ sdpFeasible A b,
          X_s.rank = sdpMinRank A b ∧
          IsMinOn (sdpObj C.toMatrix) (sdpFeasible A b) X_s ∧
          ∀ X ∈ sdpFeasible A b, sdpObj C.toMatrix X ≤ sdpObj C.toMatrix X_s → X = X_s) ∧
        (∃ V_star ∈ bmManifold A b (Fin p),
          IsSecondOrderCritical A b C.toMatrix V_star ∧
          ¬ IsMinOn (bmObj C.toMatrix) (bmManifold A b (Fin p)) V_star ∧
          ∀ X_s ∈ sdpFeasible A b,
            IsMinOn (sdpObj C.toMatrix) (sdpFeasible A b) X_s →
              sdpObj C.toMatrix X_s < bmObj C.toMatrix V_star) := by
  classical
  have hcard_ge := card_ge_of_hasBMMinimalIntersection hA hmin
  refine ⟨hcard_ge, ?_⟩
  obtain ⟨X₀, V, hX₀, hX₀_min, hV_bm, hV_rk, hdisj, hmin_tan⟩ := hmin
  let r₀ := sdpMinRank A b
  have hr₀_eq : X₀.rank = r₀ := eq_sdpMinRank_of_forall_rank_le hX₀ hX₀_min
  have hVV_feas := (mul_transpose_mem_sdpFeasible hV_bm).1
  have hr₀_le_p : r₀ ≤ p := by
    have h1 := hX₀_min (V * Vᵀ) hVV_feas
    have h2 : (V * Vᵀ).rank ≤ p := (rank_mul_le_left V Vᵀ).trans_eq hV_rk
    omega
  have hp_pos : 1 ≤ p := by
    by_contra hp0
    have h0 : p = 0 := by omega
    subst h0
    have : Nonempty κ := Fintype.card_pos_iff.mp hm
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    have hli : LinearIndependent ℝ (fun k : κ ↦ A k * V) := hreg V hV_bm
    exact hli.ne_zero k₀ (Subsingleton.elim _ _)
  obtain ⟨U₀, L₀, hU₀_UT, hLU₀, hU₀_pd, hU₀_range⟩ :=
    exists_fullColRank_factor_of_posSemidef hX₀.1 hr₀_eq
  obtain ⟨hV_pd, L_V, hLV⟩ := posDef_gram_and_leftInv_of_rank_eq hV_rk
  have hU₀_bm : U₀ ∈ bmManifold A b (Fin r₀) := by rw [mem_bmManifold_iff, hU₀_UT]; exact hX₀.2
  have hU₀_reg : IsRegularBMPoint A U₀ := by
    let U_pad : Matrix ι (Fin p) ℝ :=
      Matrix.of fun i j ↦ if h : j.1 < r₀ then U₀ i ⟨j.1, h⟩ else 0
    have hpad_UT : U_pad * U_padᵀ = U₀ * U₀ᵀ := by
      ext i₁ i₂
      simp only [Matrix.mul_apply, transpose_apply, U_pad, of_apply]
      let emb_q : Fin r₀ ↪ Fin p := ⟨Fin.castLE hr₀_le_p, Fin.castLE_injective hr₀_le_p⟩
      have hsub : (∑ j : Fin p, (if h : j.1 < r₀ then U₀ i₁ ⟨j.1, h⟩ else 0) *
            (if h : j.1 < r₀ then U₀ i₂ ⟨j.1, h⟩ else 0)) =
          ∑ j ∈ Finset.univ.map emb_q,
            (if h : j.1 < r₀ then U₀ i₁ ⟨j.1, h⟩ else 0) *
              (if h : j.1 < r₀ then U₀ i₂ ⟨j.1, h⟩ else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hnot : ¬ j.1 < r₀ := fun hlt ↦ hj <| Finset.mem_map.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [emb_q]
    have hpad_bm : U_pad ∈ bmManifold A b (Fin p) := by
      rw [mem_bmManifold_iff, hpad_UT, hU₀_UT]; exact hX₀.2
    exact (isRegularBMPoint_iff_of_mul_transpose_eq A hpad_UT).mp (hreg U_pad hpad_bm)
  obtain ⟨_, hΦ_surj⟩ :=
    psi_adj_injective_and_phi_surjective hA hLU₀ hU₀_range hLV hdisj hmin_tan
  obtain ⟨g₁, hg₁_12, hg₁_22⟩ := hΦ_surj 0 (-1) isSymm_one.neg
  have hdisj_U₀ : Disjoint (LinearMap.range U₀.mulVecLin) (LinearMap.range V.mulVecLin) := by
    rwa [hU₀_range]
  obtain ⟨k, P, P_inv, hdim_sum, hP_inv_P, hP_P_inv, hP_inl, hP_mid⟩ :=
    exists_three_block_basis_matrix hLU₀ hLV hdisj_U₀
  let A_blk : κ → Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ :=
    fun m ↦ Pᵀ * A m * P
  have hA_blk_symm : ∀ m, (A_blk m).IsSymm := fun m ↦ by
    dsimp [A_blk]
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, (hA m).eq,
      Matrix.mul_assoc]
  have hadj_blk : sdpAdjoint A_blk g₁ = Pᵀ * sdpAdjoint A g₁ * P := by
    simp only [sdpAdjoint_def, A_blk, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  let X₀_blk : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0 0
  let V_blk : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin p) ℝ :=
    Matrix.of fun idx j ↦ match idx with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl j') => if j' = j then 1 else 0
      | Sum.inr (Sum.inr _) => 0
  have hPX₀_blk : P * X₀_blk * Pᵀ = X₀ := by
    rw [← hU₀_UT]
    ext i₁ i₂
    simp [Matrix.mul_apply, Fintype.sum_sum_type, X₀_blk, hP_inl, Matrix.one_apply]
  have hPV_blk : P * V_blk = V := by
    ext i j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, V_blk, of_apply, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hP_mid]
  have hrangeX₀_blk : ∀ v : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ,
      v ∈ LinearMap.range X₀_blk.mulVecLin ↔ ∀ x : Fin p ⊕ Fin k, v (Sum.inr x) = 0 := by
    intro v; refine ⟨?_, fun hv ↦ ⟨v, ?_⟩⟩
    · rintro ⟨u, rfl⟩ x
      rw [show u = Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) by ext (_ | _) <;> rfl]
      dsimp [X₀_blk]; rw [fromBlocks_mulVec]; simp
    · ext (q | x)
      · rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext (_ | _) <;> rfl]
        dsimp [X₀_blk]; rw [fromBlocks_mulVec]; simp
      · rw [show v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) by ext (_ | _) <;> rfl]
        dsimp [X₀_blk]; rw [fromBlocks_mulVec]; simp [hv x]
  have hrangeV_blk : ∀ v : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ,
      v ∈ LinearMap.range V_blk.mulVecLin ↔
        (∀ i : Fin r₀, v (Sum.inl i) = 0) ∧ (∀ s : Fin k, v (Sum.inr (Sum.inr s)) = 0) := by
    intro v; refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ v (Sum.inr (Sum.inl j)), ?_⟩⟩
    · rintro ⟨u, rfl⟩
      refine ⟨fun i ↦ by simp [V_blk, mulVec, dotProduct],
        fun s ↦ by simp [V_blk, mulVec, dotProduct]⟩
    · ext (i | (j | s))
      · simp [V_blk, mulVec, dotProduct, h1 i]
      · simp [V_blk, mulVec, dotProduct]
      · simp [V_blk, mulVec, dotProduct, h2 s]
  have hsub12 : (sdpAdjoint A_blk g₁).submatrix Sum.inl (Sum.inr ∘ Sum.inl) = 0 := by
    rw [hadj_blk, ← hg₁_12]
    ext q j
    simp only [submatrix_apply, Function.comp_apply, Matrix.mul_apply, transpose_apply,
      hP_inl, hP_mid]
  have hsub22 : (sdpAdjoint A_blk g₁).submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) = -1 := by
    rw [hadj_blk, ← hg₁_22]
    ext j₁ j₂
    simp only [submatrix_apply, Function.comp_apply, Matrix.mul_apply, transpose_apply, hP_mid]
  have hpd22 :
      (-(sdpAdjoint A_blk g₁).submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl)).PosDef := by
    rw [hsub22, neg_neg]; exact PosDef.one
  obtain ⟨C₁_blk, C₂_blk, hC₁b_symm, hC₂b_symm, hsum_blk, hC₁b_X₀, hC₁b_psd, hC₁b_rk, hC₂b_V⟩ :=
    (exists_dualSlack_pair_iff_block_negDef hA_blk_symm hrangeX₀_blk hrangeV_blk g₁).mpr
      ⟨hsub12, hpd22⟩
  let P₃_blk : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ :=
    Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0 1)
  have hP₃_symm : P₃_blk.IsSymm := by
    dsimp [P₃_blk]
    rw [Matrix.IsSymm, fromBlocks_transpose, fromBlocks_transpose]
    simp only [transpose_zero, transpose_one]
  have hP₃_psd : P₃_blk.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hP₃_symm) fun z ↦ ?_
    rw [star_trivial]
    have hquad : z ⬝ᵥ (P₃_blk *ᵥ z) = ∑ s : Fin k, z (Sum.inr (Sum.inr s)) ^ 2 := by
      rw [show z = Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr ∘ Sum.inl) (z ∘ Sum.inr ∘ Sum.inr))
        by ext (_ | (_ | _)) <;> rfl]
      dsimp [P₃_blk]
      rw [fromBlocks_mulVec, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type, sq]
    rw [hquad]
    exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _
  let C₁_base : Matrix ι ι ℝ := P_invᵀ * C₁_blk * P_inv
  let C₂_base : Matrix ι ι ℝ := P_invᵀ * C₂_blk * P_inv
  let Q₃ : Matrix ι ι ℝ := P_invᵀ * P₃_blk * P_inv
  have hQ₃_symm : Q₃.IsSymm := by
    dsimp [Q₃]; rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hP₃_symm.eq, Matrix.mul_assoc]
  have hQ₃_psd : Q₃.PosSemidef := by
    dsimp [Q₃]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hP₃_psd.mul_mul_conjTranspose_same P_invᵀ
  have hC₂_base_symm : C₂_base.IsSymm := by
    dsimp [C₂_base]; rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      hC₂b_symm.eq, Matrix.mul_assoc]
  -- Coercivity on the horizontal tangent space H_V = bmLinearizedTangent A V ⊓ bmGaugeSlice V
  let H_V : Submodule ℝ (Matrix ι (Fin p) ℝ) := bmLinearizedTangent A V ⊓ bmGaugeSlice V
  have hQ₃_pos_on_HV : ∀ W ∈ H_V, W ≠ 0 → 0 < (Wᵀ * (Q₃ * W)).trace := by
    intro W ⟨hW_tan, hW_hor⟩ hW_ne
    have hnn : 0 ≤ (Wᵀ * (Q₃ * W)).trace := by
      have hWW : (Wᵀ * (Q₃ * W)).PosSemidef := by
        rw [← Matrix.mul_assoc]
        simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
          hQ₃_psd.mul_mul_conjTranspose_same Wᵀ
      exact hWW.trace_nonneg
    refine lt_of_le_of_ne hnn fun h0 ↦ hW_ne ?_
    let M_c : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin p) ℝ := P_inv * W
    have htr_eq : (Wᵀ * (Q₃ * W)).trace =
        ∑ j : Fin p, ∑ s : Fin k, M_c (Sum.inr (Sum.inr s)) j ^ 2 := by
      dsimp [Q₃]
      have h1 : Wᵀ * (P_invᵀ * P₃_blk * P_inv * W) = M_cᵀ * (P₃_blk * M_c) := by
        dsimp [M_c]
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set z : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ := fun idx ↦ M_c idx j
      have hcol : z ⬝ᵥ (P₃_blk *ᵥ z) = ∑ s : Fin k, M_c (Sum.inr (Sum.inr s)) j ^ 2 := by
        rw [show z = Sum.elim (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr ∘ Sum.inl)
          (z ∘ Sum.inr ∘ Sum.inr)) by ext (_ | (_ | _)) <;> rfl]
        dsimp [P₃_blk]; rw [fromBlocks_mulVec, fromBlocks_mulVec]
        simp [dotProduct, Fintype.sum_sum_type, sq, z]
      simpa only [dotProduct, mulVec, z] using hcol
    rw [htr_eq] at h0
    have hMc3_zero : ∀ (j : Fin p) (s : Fin k), M_c (Sum.inr (Sum.inr s)) j = 0 := fun j s ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun s' _ ↦ sq_nonneg _).mp h0.symm j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ sq_nonneg _).mp
        hj0 s (Finset.mem_univ s))
    have hW_eq_PMc : W = P * M_c := by
      dsimp [M_c]; rw [← Matrix.mul_assoc, hP_P_inv, Matrix.one_mul]
    have hW_decomp : W = U₀ * (M_c.submatrix Sum.inl id) +
        V * (M_c.submatrix (Sum.inr ∘ Sum.inl) id) := by
      conv_lhs => rw [hW_eq_PMc]
      ext i j
      simp only [Matrix.mul_apply, Matrix.add_apply, Fintype.sum_sum_type, submatrix_apply,
        Function.comp_apply, id_eq, hMc3_zero j, mul_zero, Finset.sum_const_zero, add_zero,
        hP_inl, hP_mid]
    have hW_range : LinearMap.range W.mulVecLin ≤
        LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin := by
      rw [← hU₀_range, hW_decomp]
      rintro _ ⟨x, rfl⟩
      change (U₀ * _ + V * _) *ᵥ x ∈ _
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
    obtain ⟨Ω, hΩ_skew, hW_vert⟩ := hmin_tan W hW_tan hW_range
    have hVTV_Ω_symm : ((Vᵀ * V) * Ω).IsSymm := by
      rw [Matrix.mul_assoc, ← hW_vert]; exact hW_hor
    have hΩ0 : Ω = 0 := eq_zero_of_posDef_mul_skewSymm hV_pd hΩ_skew hVTV_Ω_symm
    rw [hW_vert, hΩ0, Matrix.mul_zero]
  -- Choose t_pos ≥ 0 so C₂₀ = C₂_base + t_pos • Q₃ satisfies (Wᵀ * (C₂₀ * W)).trace ≥ ‖W‖² on H_V
  have hex_t : ∃ t_pos : ℝ, 0 ≤ t_pos ∧
      ∀ W ∈ H_V, ‖W‖ ^ 2 ≤ (Wᵀ * ((C₂_base + t_pos • Q₃) * W)).trace := by
    let K_HV : Set (Matrix ι (Fin p) ℝ) := (H_V : Set (Matrix ι (Fin p) ℝ)) ∩ Metric.sphere 0 1
    have hHV_closed : IsClosed (H_V : Set (Matrix ι (Fin p) ℝ)) := by
      have h1 : IsClosed (bmLinearizedTangent A V : Set (Matrix ι (Fin p) ℝ)) := by
        have heq : (bmLinearizedTangent A V : Set (Matrix ι (Fin p) ℝ)) =
            {W | sdpLinearMap A (W * Vᵀ + V * Wᵀ) = 0} := rfl
        rw [heq]
        refine isClosed_eq (continuous_pi fun m ↦ ?_) continuous_const
        simp only [sdpLinearMap_apply]
        exact Continuous.matrix_trace (continuous_const.matrix_mul
          ((continuous_id.matrix_mul continuous_const).add
            (continuous_const.matrix_mul (Continuous.matrix_transpose continuous_id))))
      have h2 : IsClosed (bmGaugeSlice V : Set (Matrix ι (Fin p) ℝ)) := by
        have heq : (bmGaugeSlice V : Set (Matrix ι (Fin p) ℝ)) =
            {W | (Vᵀ * W)ᵀ = Vᵀ * W} := rfl
        rw [heq]
        exact isClosed_eq
          (Continuous.matrix_transpose (continuous_const.matrix_mul continuous_id))
          (continuous_const.matrix_mul continuous_id)
      exact h1.inter h2
    have hK_HV_comp : IsCompact K_HV := (isCompact_sphere 0 1).inter_left hHV_closed
    by_cases hne_S : K_HV.Nonempty
    · have hq3_cont : Continuous (fun W : Matrix ι (Fin p) ℝ ↦ (Wᵀ * (Q₃ * W)).trace) :=
        Continuous.matrix_trace ((Continuous.matrix_transpose continuous_id).matrix_mul
          (continuous_const.matrix_mul continuous_id))
      obtain ⟨w₀, ⟨hw₀_HV, hw₀_S⟩, hw₀_min⟩ :=
        hK_HV_comp.exists_isMinOn hne_S hq3_cont.continuousOn
      have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_S
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hw₀_norm, h0, norm_zero])
      let μ_Q : ℝ := (w₀ᵀ * (Q₃ * w₀)).trace
      have hμ_pos : 0 < μ_Q := hQ₃_pos_on_HV w₀ hw₀_HV hw₀_ne
      let t_pos : ℝ := (‖C₂_base‖ + 1) / μ_Q
      refine ⟨t_pos, div_nonneg (by linarith [norm_nonneg C₂_base]) hμ_pos.le, fun W hW ↦ ?_⟩
      by_cases hW0 : W = 0
      · simp [hW0]
      · have hWn_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW0
        let w_unit : Matrix ι (Fin p) ℝ := ‖W‖⁻¹ • W
        have hw_mem : w_unit ∈ K_HV :=
          ⟨H_V.smul_mem _ hW, mem_sphere_zero_iff_norm.mpr <| by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWn_pos),
              inv_mul_cancel₀ hWn_pos.ne']⟩
        have hmin_w : μ_Q ≤ (w_unitᵀ * (Q₃ * w_unit)).trace := hw₀_min hw_mem
        have hscale_Q : (w_unitᵀ * (Q₃ * w_unit)).trace =
            (‖W‖ ^ 2)⁻¹ * (Wᵀ * (Q₃ * W)).trace := by
          change ((‖W‖⁻¹ • W)ᵀ * (Q₃ * (‖W‖⁻¹ • W))).trace = _
          rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
            trace_smul, smul_eq_mul, ← sq, ← inv_pow]
        rw [hscale_Q] at hmin_w
        have hQ_lb : μ_Q * ‖W‖ ^ 2 ≤ (Wᵀ * (Q₃ * W)).trace := by
          have hm := mul_le_mul_of_nonneg_right hmin_w (sq_nonneg ‖W‖)
          rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hWn_pos.ne'), one_mul] at hm
        have hC₂_abs : |(Wᵀ * (C₂_base * W)).trace| ≤ ‖C₂_base‖ * ‖W‖ ^ 2 := by
          have hin : (Wᵀ * (C₂_base * W)).trace = ⟪W, C₂_base * W⟫_ℝ := by
            rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
              conjTranspose_eq_transpose_of_trivial]
          rw [hin]
          exact (abs_real_inner_le_norm W (C₂_base * W)).trans
            ((mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul C₂_base W)
              (norm_nonneg W)).trans_eq (by ring))
        have htμ : t_pos * μ_Q = ‖C₂_base‖ + 1 := div_mul_cancel₀ _ hμ_pos.ne'
        have hlin : (Wᵀ * ((C₂_base + t_pos • Q₃) * W)).trace =
            (Wᵀ * (C₂_base * W)).trace + t_pos * (Wᵀ * (Q₃ * W)).trace := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
            trace_smul, smul_eq_mul]
        rw [hlin]
        have htQ : (‖C₂_base‖ + 1) * ‖W‖ ^ 2 ≤ t_pos * (Wᵀ * (Q₃ * W)).trace := by
          calc (‖C₂_base‖ + 1) * ‖W‖ ^ 2 = t_pos * (μ_Q * ‖W‖ ^ 2) := by rw [← mul_assoc, htμ]
            _ ≤ t_pos * (Wᵀ * (Q₃ * W)).trace :=
              mul_le_mul_of_nonneg_left hQ_lb
                (div_nonneg (by linarith [norm_nonneg C₂_base]) hμ_pos.le)
        linarith [(abs_le.mp hC₂_abs).1]
    · refine ⟨0, le_rfl, fun W hW ↦ ?_⟩
      have hW0 : W = 0 := by
        by_contra hne
        have hpos : 0 < ‖W‖ := norm_pos_iff.mpr hne
        refine hne_S ⟨‖W‖⁻¹ • W, H_V.smul_mem _ hW, mem_sphere_zero_iff_norm.mpr ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      simp [hW0]
  obtain ⟨t_pos, ht_nn, hcoercive⟩ := hex_t
  let C₁₀ : Matrix ι ι ℝ := C₁_base + t_pos • Q₃
  let C₀ : Matrix ι ι ℝ := C₂_base + t_pos • Q₃
  have hC₀_symm_mat : C₀.IsSymm := hC₂_base_symm.add (hQ₃_symm.smul t_pos)
  let C₀_symm : Matrix.SymmFrobenius ι := SymmFrobenius.ofIsSymm C₀ hC₀_symm_mat
  have hC₀_toMat : C₀_symm.toMatrix = C₀ := SymmFrobenius.toMatrix_ofIsSymm C₀ hC₀_symm_mat
  have hC₀_decomp : sdpAdjoint A g₁ + C₁₀ = C₀ := by
    have hbase : sdpAdjoint A g₁ + C₁_base = C₂_base := by
      have hcongr := congr_arg (fun M ↦ P_invᵀ * M * P_inv) hsum_blk
      rw [Matrix.mul_add, Matrix.add_mul, hadj_blk] at hcongr
      have hcancel : P_invᵀ * (Pᵀ * sdpAdjoint A g₁ * P) * P_inv = sdpAdjoint A g₁ := by
        have hPT : P_invᵀ * Pᵀ = 1 := by rw [← transpose_mul, hP_P_inv, transpose_one]
        have hPI : P * P_inv = 1 := hP_P_inv
        calc P_invᵀ * (Pᵀ * sdpAdjoint A g₁ * P) * P_inv
            = (P_invᵀ * Pᵀ) * sdpAdjoint A g₁ * (P * P_inv) := by simp only [Matrix.mul_assoc]
          _ = sdpAdjoint A g₁ := by rw [hPT, hPI, Matrix.one_mul, Matrix.mul_one]
      rwa [hcancel] at hcongr
    dsimp [C₁₀, C₀]; rw [← add_assoc, hbase]
  have hC₁₀_symm : C₁₀.IsSymm := by
    have hC₁b : C₁_base.IsSymm := by
      dsimp [C₁_base]; rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hC₁b_symm.eq, Matrix.mul_assoc]
    exact hC₁b.add (hQ₃_symm.smul t_pos)
  have hC₁_blk_t_psd : (C₁_blk + t_pos • P₃_blk).PosSemidef :=
    hC₁b_psd.add (hP₃_psd.smul ht_nn)
  have hC₁₀_eq_congr : C₁₀ = P_invᵀ * (C₁_blk + t_pos • P₃_blk) * P_inv := by
    dsimp [C₁₀, C₁_base, Q₃]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hC₁₀_psd : C₁₀.PosSemidef := by
    rw [hC₁₀_eq_congr]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hC₁_blk_t_psd.mul_mul_conjTranspose_same P_invᵀ
  have hP₃_X₀ : P₃_blk * X₀_blk = 0 := by
    dsimp [P₃_blk, X₀_blk]; rw [fromBlocks_multiply]; simp
  have hC₁₀_X₀ : C₁₀ * X₀ = 0 := by
    rw [hC₁₀_eq_congr, ← hPX₀_blk]
    have hP_id : P_inv * P = 1 := hP_inv_P
    calc P_invᵀ * (C₁_blk + t_pos • P₃_blk) * P_inv * (P * X₀_blk * Pᵀ)
        = P_invᵀ * ((C₁_blk + t_pos • P₃_blk) * ((P_inv * P) * X₀_blk)) * Pᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P_invᵀ * (C₁_blk * X₀_blk + t_pos • (P₃_blk * X₀_blk)) * Pᵀ := by
          rw [hP_id, Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul]
      _ = 0 := by rw [hC₁b_X₀, hP₃_X₀, smul_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hC₁₀_U₀ : C₁₀ * U₀ = 0 := by
    have h1 : C₁₀ * (U₀ * U₀ᵀ) * L₀ᵀ = 0 := by rw [hU₀_UT, hC₁₀_X₀, Matrix.zero_mul]
    have hUT_L : U₀ᵀ * L₀ᵀ = 1 := by rw [← transpose_mul, hLU₀, transpose_one]
    have h2 : C₁₀ * (U₀ * U₀ᵀ) * L₀ᵀ = C₁₀ * U₀ := by
      calc C₁₀ * (U₀ * U₀ᵀ) * L₀ᵀ = C₁₀ * U₀ * (U₀ᵀ * L₀ᵀ) := by simp only [Matrix.mul_assoc]
        _ = C₁₀ * U₀ := by rw [hUT_L, Matrix.mul_one]
    exact h2.symm.trans h1
  have hPT_PinvT : Pᵀ * P_invᵀ = 1 := by rw [← transpose_mul, hP_inv_P, transpose_one]
  have hPinvT_PT : P_invᵀ * Pᵀ = 1 := by rw [← transpose_mul, hP_P_inv, transpose_one]
  have hC₁₀_rk : C₁₀.rank = p + k := by
    rw [hC₁₀_eq_congr, rank_congr_of_mul_eq_one hPT_PinvT hP_inv_P]
    have hle1 : (C₁_blk + t_pos • P₃_blk).rank ≤ p + k := by
      have hker_inl : ∀ i : Fin r₀, (C₁_blk + t_pos • P₃_blk) *ᵥ Pi.single (Sum.inl i) 1 = 0 := by
        intro i
        have h1 : X₀_blk *ᵥ Pi.single (Sum.inl i) 1 = Pi.single (Sum.inl i) 1 := by
          have heq_p : (Pi.single (Sum.inl i) (1 : ℝ) : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ) =
              Sum.elim (Pi.single i 1) 0 := by ext (_ | _) <;> simp [Pi.single_apply]
          conv_lhs => rw [heq_p]
          dsimp [X₀_blk]; rw [fromBlocks_mulVec]
          ext (_ | _) <;> simp [Pi.single_apply]
        rw [← h1, mulVec_mulVec, Matrix.add_mul, Matrix.smul_mul, hC₁b_X₀, hP₃_X₀, smul_zero,
          add_zero, zero_mulVec]
      let emb_inl : (Fin r₀ → ℝ) →ₗ[ℝ] LinearMap.ker (C₁_blk + t_pos • P₃_blk).mulVecLin :=
        { toFun := fun u ↦ ⟨Sum.elim u 0, by
            rw [LinearMap.mem_ker, mulVecLin_apply]
            have hsum_u : (Sum.elim u (0 : Fin p ⊕ Fin k → ℝ)) =
                ∑ i : Fin r₀, u i • Pi.single (Sum.inl i) 1 := by
              ext (q | x) <;> simp [Finset.sum_apply, Pi.single_apply]
            rw [hsum_u, mulVec_sum]
            exact Finset.sum_eq_zero fun i _ ↦ by rw [mulVec_smul, hker_inl i, smul_zero]⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp) }
      have hemb_inj : Function.Injective emb_inl := fun u₁ u₂ h ↦ by
        ext i; exact congr_fun (congr_arg Subtype.val h) (Sum.inl i)
      have hker_ge := LinearMap.finrank_le_finrank_of_injective hemb_inj
      rw [Module.finrank_pi, Fintype.card_fin] at hker_ge
      have hadd := (C₁_blk + t_pos • P₃_blk).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at hadd
      have hrk_def : (C₁_blk + t_pos • P₃_blk).rank =
          Module.finrank ℝ (LinearMap.range (C₁_blk + t_pos • P₃_blk).mulVecLin) := rfl
      omega
    have hge1 : p + k ≤ (C₁_blk + t_pos • P₃_blk).rank := by
      have hker_le : LinearMap.ker (C₁_blk + t_pos • P₃_blk).mulVecLin ≤
          LinearMap.ker C₁_blk.mulVecLin := by
        intro z hz
        rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
        have hdot0 : z ⬝ᵥ ((C₁_blk + t_pos • P₃_blk) *ᵥ z) = 0 := by rw [hz, dotProduct_zero]
        rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot0
        have h1_nn : 0 ≤ z ⬝ᵥ (C₁_blk *ᵥ z) := by
          simpa using hC₁b_psd.dotProduct_mulVec_nonneg z
        have h2_nn : 0 ≤ t_pos * (z ⬝ᵥ (P₃_blk *ᵥ z)) :=
          mul_nonneg ht_nn (by simpa using hP₃_psd.dotProduct_mulVec_nonneg z)
        have h1_0 : z ⬝ᵥ (C₁_blk *ᵥ z) = 0 := le_antisymm (by linarith) h1_nn
        exact (hC₁b_psd.dotProduct_mulVec_zero_iff).mp (by simpa using h1_0)
      have hker_dim := Submodule.finrank_mono hker_le
      have hadd1 := C₁_blk.mulVecLin.finrank_range_add_finrank_ker
      have hadd2 := (C₁_blk + t_pos • P₃_blk).mulVecLin.finrank_range_add_finrank_ker
      have hrk1 : C₁_blk.rank = Module.finrank ℝ (LinearMap.range C₁_blk.mulVecLin) := rfl
      have hrk2 : (C₁_blk + t_pos • P₃_blk).rank =
          Module.finrank ℝ (LinearMap.range (C₁_blk + t_pos • P₃_blk).mulVecLin) := rfl
      omega
    omega
  have hC₀_sub_g₁ : C₀_symm.toMatrix - sdpAdjoint A g₁ = C₁₀ := by
    rw [hC₀_toMat, ← hC₀_decomp, add_sub_cancel_left]
  -- Apply KKT local branch theorem at (C₀_symm, U₀, g₁)
  have hquad0_U₀ : ∀ Z ∈ bmLinearizedTangent A U₀, (U₀ᵀ * Z).IsSymm →
      (Zᵀ * ((C₀_symm.toMatrix - sdpAdjoint A g₁) * Z)).trace = 0 → Z = 0 := by
    intro Z hZ_tan hZ_symm htr0
    rw [hC₀_sub_g₁] at htr0
    have hCZ0 : C₁₀ * Z = 0 := by
      ext i j
      have hsum0 : ∑ j' : Fin r₀, (fun i' ↦ Z i' j') ⬝ᵥ (C₁₀ *ᵥ fun i' ↦ Z i' j') = 0 := by
        simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
          dotProduct, mulVec] using htr0
      have hj0 : (fun i' ↦ Z i' j) ⬝ᵥ (C₁₀ *ᵥ fun i' ↦ Z i' j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          by simpa using hC₁₀_psd.dotProduct_mulVec_nonneg (fun i' ↦ Z i' j')).mp hsum0 j
          (Finset.mem_univ j)
      have hcol0 := (hC₁₀_psd.dotProduct_mulVec_zero_iff).mp (by simpa using hj0)
      rw [Matrix.zero_apply]
      simpa only [Matrix.mul_apply, mulVec, dotProduct, Pi.zero_apply] using congr_fun hcol0 i
    have hrange_U₀_ker : LinearMap.range U₀.mulVecLin = LinearMap.ker C₁₀.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨w, rfl⟩
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hC₁₀_U₀,
          zero_mulVec]
      · have hadd := C₁₀.mulVecLin.finrank_range_add_finrank_ker
        rw [Module.finrank_pi, ← hdim_sum] at hadd
        have h1 : C₁₀.rank = Module.finrank ℝ (LinearMap.range C₁₀.mulVecLin) := rfl
        have h2 : Module.finrank ℝ (LinearMap.range U₀.mulVecLin) = r₀ := by
          rw [hU₀_range]; exact hr₀_eq
        omega
    have hZ_eq_UB : Z = U₀ * (L₀ * Z) := by
      ext i j
      have hj : Z *ᵥ Pi.single j 1 ∈ LinearMap.range U₀.mulVecLin := by
        rw [hrange_U₀_ker, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hCZ0, zero_mulVec]
      obtain ⟨w, hw⟩ := hj
      have hw' : U₀ *ᵥ w = Z *ᵥ Pi.single j 1 := hw
      have h1 : (U₀ * (L₀ * Z)) *ᵥ Pi.single j 1 = Z *ᵥ Pi.single j 1 := by
        rw [← Matrix.mul_assoc, ← mulVec_mulVec, ← hw', mulVec_mulVec,
          Matrix.mul_assoc U₀ L₀ U₀, hLU₀, Matrix.mul_one]
      simpa [mulVec_single_one] using (congr_fun h1 i).symm
    let B : Matrix (Fin r₀) (Fin r₀) ℝ := L₀ * Z
    let Δ : Matrix (Fin r₀) (Fin r₀) ℝ := B + Bᵀ
    have hΔ_symm : Δ.IsSymm := by
      dsimp [Δ]; rw [Matrix.IsSymm, transpose_add, transpose_transpose, add_comm]
    have hUDU : U₀ * Δ * U₀ᵀ = Z * U₀ᵀ + U₀ * Zᵀ := by
      dsimp [Δ]
      rw [Matrix.mul_add, Matrix.add_mul, ← hZ_eq_UB]
      congr 1
      calc U₀ * Bᵀ * U₀ᵀ = U₀ * (U₀ * B)ᵀ := by
            rw [transpose_mul U₀ B, Matrix.mul_assoc]
        _ = U₀ * Zᵀ := by rw [← hZ_eq_UB]
    have hker_Δ : sdpLinearMap A (U₀ * Δ * U₀ᵀ) = 0 := by
      rw [hUDU]; exact hZ_tan
    have hΔ0 : Δ = 0 := by
      by_contra hΔ_ne
      obtain ⟨X₁, hX₁_feas, hX₁_lt⟩ :=
        exists_lower_rank_feasible_of_symm_ker hX₀ hU₀_UT hΔ_symm hΔ_ne hker_Δ
      exact not_lt_of_ge (hr₀_eq ▸ hX₀_min X₁ hX₁_feas) hX₁_lt
    have hB_skew : Bᵀ = -B := eq_neg_of_add_eq_zero_right hΔ0
    have hUB_symm : ((U₀ᵀ * U₀) * B).IsSymm := by
      rw [Matrix.mul_assoc, ← hZ_eq_UB]; exact hZ_symm
    have hB0 : B = 0 := eq_zero_of_posDef_mul_skewSymm hU₀_pd hB_skew hUB_symm
    rw [hZ_eq_UB, show L₀ * Z = B from rfl, hB0, Matrix.mul_zero]
  have hkkt_U₀ : (C₀_symm.toMatrix - sdpAdjoint A g₁) * U₀ = 0 := by
    rw [hC₀_sub_g₁]; exact hC₁₀_U₀
  obtain ⟨U_fn, g₁_fn, hU_pt, hg₁_pt, hU_cont, hg₁_cont, hev_U⟩ :=
    exists_local_kkt_branch hA hU₀_bm hU₀_reg hU₀_pd hkkt_U₀ hquad0_U₀
  -- Apply KKT local branch theorem at (C₀_symm, V, 0)
  have hC₀V : C₀ * V = 0 := by
    dsimp [C₀, C₂_base, Q₃]
    rw [Matrix.add_mul, Matrix.smul_mul]
    have hPinvV : P_inv * V = V_blk := by
      rw [← hPV_blk, ← Matrix.mul_assoc, hP_inv_P, Matrix.one_mul]
    have h1 : P_invᵀ * C₂_blk * P_inv * V = 0 := by
      rw [Matrix.mul_assoc (P_invᵀ * C₂_blk) P_inv V, hPinvV, Matrix.mul_assoc, hC₂b_V,
        Matrix.mul_zero]
    have hP₃V : P₃_blk * V_blk = 0 := by
      ext (q | (j₁ | s)) j₂ <;> simp [P₃_blk, V_blk, Matrix.mul_apply, Fintype.sum_sum_type]
    have h2 : P_invᵀ * P₃_blk * P_inv * V = 0 := by
      rw [Matrix.mul_assoc (P_invᵀ * P₃_blk) P_inv V, hPinvV, Matrix.mul_assoc, hP₃V,
        Matrix.mul_zero]
    rw [h1, h2, smul_zero, add_zero]
  have hkkt_V : (C₀_symm.toMatrix - sdpAdjoint A 0) * V = 0 := by
    rw [hC₀_toMat, sdpAdjoint_zero, sub_zero]; exact hC₀V
  have hquad0_V : ∀ Z ∈ bmLinearizedTangent A V, (Vᵀ * Z).IsSymm →
      (Zᵀ * ((C₀_symm.toMatrix - sdpAdjoint A 0) * Z)).trace = 0 → Z = 0 := by
    intro Z hZ_tan hZ_symm htr0
    rw [hC₀_toMat, sdpAdjoint_zero, sub_zero] at htr0
    have hle := hcoercive Z ⟨hZ_tan, hZ_symm⟩
    have hnorm0 : ‖Z‖ = 0 := by nlinarith [norm_nonneg Z]
    exact norm_eq_zero.mp hnorm0
  obtain ⟨V_fn, g₂_fn, hV_pt, hg₂_pt, hV_cont, hg₂_cont, hev_V⟩ :=
    exists_local_kkt_branch hA hV_bm (hreg V hV_bm) hV_pd hkkt_V hquad0_V
  -- Show C₁_fn C' = C'.toMatrix - sdpAdjoint A (g₁_fn C') stays PSD of rank p + k near C₀_symm
  let C₁_fn : Matrix.SymmFrobenius ι → Matrix ι ι ℝ :=
    fun C' ↦ C'.toMatrix - sdpAdjoint A (g₁_fn C')
  have hC₁_pt : C₁_fn C₀_symm = C₁₀ := by
    change C₀_symm.toMatrix - sdpAdjoint A (g₁_fn C₀_symm) = C₁₀
    rw [hg₁_pt]; exact hC₀_sub_g₁
  have htoMat_cont : Continuous (fun C' : Matrix.SymmFrobenius ι ↦ C'.toMatrix) := by
    have : FiniteDimensional ℝ (Matrix.SymmFrobenius ι) := inferInstance
    exact LinearMap.continuous_of_finiteDimensional Matrix.SymmFrobenius.toMatrix
  have hadj_cont : Continuous (sdpAdjoint A) := by
    rw [show sdpAdjoint A = fun g : κ → ℝ ↦ ∑ m : κ, g m • A m from funext (sdpAdjoint_def A)]
    exact continuous_finsetSum _ fun m _ ↦ (continuous_apply m).smul continuous_const
  have hC₁_cont : ContinuousAt C₁_fn C₀_symm :=
    htoMat_cont.continuousAt.sub (hadj_cont.continuousAt.comp hg₁_cont)
  -- Positive definiteness of the (p + k) × (p + k) bottom-right block of Pᵀ * C₁_fn C' * P
  let sub23 := fun M : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ ↦
    M.submatrix Sum.inr Sum.inr
  have hC₁₀_blk_eq : Pᵀ * C₁₀ * P = C₁_blk + t_pos • P₃_blk := by
    rw [hC₁₀_eq_congr]
    calc Pᵀ * (P_invᵀ * (C₁_blk + t_pos • P₃_blk) * P_inv) * P
        = (Pᵀ * P_invᵀ) * (C₁_blk + t_pos • P₃_blk) * (P_inv * P) := by simp only [Matrix.mul_assoc]
      _ = C₁_blk + t_pos • P₃_blk := by rw [hPT_PinvT, hP_inv_P, Matrix.one_mul, Matrix.mul_one]
  have hsub23_pd0 : (sub23 (Pᵀ * C₁₀ * P)).PosDef := by
    rw [hC₁₀_blk_eq]
    have hsym_tot : (C₁_blk + t_pos • P₃_blk).IsSymm := hC₁b_symm.add (hP₃_symm.smul t_pos)
    have hsym23 : (sub23 (C₁_blk + t_pos • P₃_blk)).IsSymm := by
      ext x₁ x₂; exact congr_fun (congr_fun hsym_tot (Sum.inr x₁)) (Sum.inr x₂)
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym23) fun y hy ↦ ?_
    rw [star_trivial]
    let z : Fin r₀ ⊕ (Fin p ⊕ Fin k) → ℝ := Sum.elim 0 y
    have hquad_eq : y ⬝ᵥ (sub23 (C₁_blk + t_pos • P₃_blk) *ᵥ y) =
        z ⬝ᵥ ((C₁_blk + t_pos • P₃_blk) *ᵥ z) := by
      simp [sub23, z, dotProduct, mulVec, Fintype.sum_sum_type]
    rw [hquad_eq]
    have hnn : 0 ≤ z ⬝ᵥ ((C₁_blk + t_pos • P₃_blk) *ᵥ z) := by
      simpa using hC₁_blk_t_psd.dotProduct_mulVec_nonneg z
    refine lt_of_le_of_ne hnn fun h0 ↦ hy ?_
    have hz_ker : (C₁_blk + t_pos • P₃_blk) *ᵥ z = 0 :=
      (hC₁_blk_t_psd.dotProduct_mulVec_zero_iff).mp (by simpa using h0.symm)
    have hker_inl_eq : LinearMap.ker (C₁_blk + t_pos • P₃_blk).mulVecLin =
        LinearMap.range (X₀_blk.mulVecLin) := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rintro _ ⟨u, rfl⟩
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.add_mul,
          Matrix.smul_mul, hC₁b_X₀, hP₃_X₀, smul_zero, add_zero, zero_mulVec]
      · have hadd := (C₁_blk + t_pos • P₃_blk).mulVecLin.finrank_range_add_finrank_ker
        rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin] at hadd
        have hrk_blk : (C₁_blk + t_pos • P₃_blk).rank = p + k := by
          rw [← hC₁₀_blk_eq, rank_congr_of_mul_eq_one hPinvT_PT hP_P_inv]
          exact hC₁₀_rk
        have hrk_def : (C₁_blk + t_pos • P₃_blk).rank =
            Module.finrank ℝ (LinearMap.range (C₁_blk + t_pos • P₃_blk).mulVecLin) := rfl
        have hX₀b_rk : Module.finrank ℝ (LinearMap.range X₀_blk.mulVecLin) = r₀ := by
          change X₀_blk.rank = r₀
          have hrk_X₀ : X₀.rank = X₀_blk.rank := by
            rw [← hPX₀_blk]
            exact rank_congr_of_mul_eq_one hP_inv_P hPT_PinvT X₀_blk
          omega
        omega
    have hz_in : z ∈ LinearMap.range X₀_blk.mulVecLin := by
      rw [← hker_inl_eq]; exact hz_ker
    ext x
    exact (hrangeX₀_blk z).mp hz_in x
  -- Construct invertible change-of-basis P_fn C' = [U_fn C' | P_inr] near C₀_symm
  let P_fn : Matrix.SymmFrobenius ι → Matrix ι (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ℝ :=
    fun C' ↦ Matrix.of fun i idx ↦ match idx with
      | Sum.inl q => U_fn C' i q
      | Sum.inr x => P i (Sum.inr x)
  have hP_fn_pt : P_fn C₀_symm = P := by
    ext i (q | x)
    · simp [P_fn, hU_pt, hP_inl]
    · simp [P_fn]
  have hP_fn_cont : ContinuousAt P_fn C₀_symm := by
    refine continuousAt_frobeniusMatrix_of_entry fun i idx ↦ ?_
    cases idx with
    | inl q => exact (rankOptEntryCLM ι (Fin r₀) i q).continuous.continuousAt.comp hU_cont
    | inr x => exact continuousAt_const
  obtain ⟨δ_P, hδ_P, hP_pd_ball⟩ := exists_posDef_nhds (by
    have hH : (Pᵀ * P).IsHermitian :=
      isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose])
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hPx : P *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      calc x = (P_inv * P) *ᵥ x := by rw [hP_inv_P, one_mulVec]
        _ = P_inv *ᵥ (P *ᵥ x) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, mulVec_zero]
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hPx
    exact Finset.sum_pos' (fun b _ ↦ mul_self_nonneg _) ⟨a, Finset.mem_univ a, mul_self_pos.mpr ha⟩)
  have hcard_blk : Fintype.card ι = Fintype.card (Fin r₀ ⊕ (Fin p ⊕ Fin k)) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← hdim_sum, add_assoc]
  have hev_P_inv : ∀ᶠ C' in 𝓝 C₀_symm,
      ∃ P_inv_C : Matrix (Fin r₀ ⊕ (Fin p ⊕ Fin k)) ι ℝ,
        P_inv_C * P_fn C' = 1 ∧ P_fn C' * P_inv_C = 1 := by
    have hcont_PTP : ContinuousAt (fun C' ↦ (P_fn C')ᵀ * P_fn C') C₀_symm :=
      continuousAt_matrix_mul
        ((Continuous.matrix_transpose continuous_id).continuousAt.comp hP_fn_cont) hP_fn_cont
    have hmem : ∀ᶠ C' in 𝓝 C₀_symm, ‖(P_fn C')ᵀ * P_fn C' - Pᵀ * P‖ < δ_P := by
      have ht := hcont_PTP.tendsto
      rw [hP_fn_pt] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hδ_P)
    filter_upwards [hmem] with C' hC'
    have hsym : ((P_fn C')ᵀ * P_fn C').IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    exact exists_two_sided_inv_of_posDef_gram hcard_blk (hP_pd_ball _ hsym hC')
  obtain ⟨δ_23, hδ_23, h23_pd_ball⟩ := exists_posDef_nhds hsub23_pd0
  have hsub23_cont : ContinuousAt (fun C' ↦ sub23 ((P_fn C')ᵀ * C₁_fn C' * P_fn C')) C₀_symm := by
    have hprod_cont : ContinuousAt (fun C' ↦ (P_fn C')ᵀ * C₁_fn C' * P_fn C') C₀_symm :=
      continuousAt_matrix_mul
        (continuousAt_matrix_mul
          ((Continuous.matrix_transpose continuous_id).continuousAt.comp hP_fn_cont) hC₁_cont)
        hP_fn_cont
    exact continuousAt_frobeniusMatrix_of_entry fun x₁ x₂ ↦
      (rankOptEntryCLM _ _ (Sum.inr x₁) (Sum.inr x₂)).continuous.continuousAt.comp hprod_cont
  have hev_23_pd : ∀ᶠ C' in 𝓝 C₀_symm, (sub23 ((P_fn C')ᵀ * C₁_fn C' * P_fn C')).PosDef := by
    have hmem : ∀ᶠ C' in 𝓝 C₀_symm,
        ‖sub23 ((P_fn C')ᵀ * C₁_fn C' * P_fn C') - sub23 (Pᵀ * C₁₀ * P)‖ < δ_23 := by
      have ht := hsub23_cont.tendsto
      rw [hP_fn_pt, hC₁_pt] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hδ_23)
    filter_upwards [hmem] with C' hC'
    have hsym_C₁ : (C₁_fn C').IsSymm := C'.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA _)
    have hsym_23 : (sub23 ((P_fn C')ᵀ * C₁_fn C' * P_fn C')).IsSymm := by
      ext x₁ x₂
      have hs : ((P_fn C')ᵀ * C₁_fn C' * P_fn C').IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hsym_C₁.eq,
          Matrix.mul_assoc]
      exact congr_fun (congr_fun hs (Sum.inr x₁)) (Sum.inr x₂)
    exact h23_pd_ball _ hsym_23 hC'
  -- Also preserve full rank of U_fn C' near C₀_symm
  obtain ⟨δ_U, hδ_U, hU_pd_ball⟩ := exists_posDef_nhds hU₀_pd
  have hev_U_rk : ∀ᶠ C' in 𝓝 C₀_symm, (U_fn C' * (U_fn C')ᵀ).rank = r₀ := by
    have hcont_UTU : ContinuousAt (fun C' ↦ (U_fn C')ᵀ * U_fn C') C₀_symm :=
      continuousAt_matrix_mul
        ((Continuous.matrix_transpose continuous_id).continuousAt.comp hU_cont) hU_cont
    have hmem : ∀ᶠ C' in 𝓝 C₀_symm, ‖(U_fn C')ᵀ * U_fn C' - U₀ᵀ * U₀‖ < δ_U := by
      have ht := hcont_UTU.tendsto
      rw [hU_pt] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hδ_U)
    filter_upwards [hmem] with C' hC'
    have hsym : ((U_fn C')ᵀ * U_fn C').IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
    have hpd := hU_pd_ball _ hsym hC'
    have hker0 : LinearMap.ker (U_fn C').mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      have hp := hpd.dotProduct_mulVec_pos hne
      rw [star_trivial, ← mulVec_mulVec, show (U_fn C') *ᵥ x = 0 from hx, mulVec_zero,
        dotProduct_zero] at hp
      exact lt_irrefl 0 hp
    have hrk_U : (U_fn C').rank = r₀ := by
      have hadd := (U_fn C').mulVecLin.finrank_range_add_finrank_ker
      have hk0 : Module.finrank ℝ (LinearMap.ker (U_fn C').mulVecLin) = 0 :=
        Submodule.finrank_eq_zero.mpr hker0
      rw [hk0, add_zero, Module.finrank_pi, Fintype.card_fin] at hadd
      exact hadd
    rw [rank_self_mul_transpose, hrk_U]
  -- Second-order criticality of V_fn C' near C₀_symm via positive curvature on H_{V_fn C'}
  let C₂_fn : Matrix.SymmFrobenius ι → Matrix ι ι ℝ :=
    fun C' ↦ C'.toMatrix - sdpAdjoint A (g₂_fn C')
  have hC₂_pt : C₂_fn C₀_symm = C₀ := by
    dsimp [C₂_fn]; rw [hC₀_toMat, hg₂_pt, sdpAdjoint_zero, sub_zero]
  have hC₂_cont : ContinuousAt C₂_fn C₀_symm :=
    htoMat_cont.continuousAt.sub (hadj_cont.continuousAt.comp hg₂_cont)
  have hev_V_quad : ∀ᶠ C' in 𝓝 C₀_symm,
      ∀ W ∈ bmLinearizedTangent A (V_fn C'), 0 ≤ (C₂_fn C' * (W * Wᵀ)).trace :=
    eventually_bmLinearizedTangent_trace_nonneg_of_coercive hV_pd hcoercive hV_pt hV_cont hC₂_pt
      hC₂_cont (by
        filter_upwards [hev_V] with C' ⟨_, hC₂_V'⟩
        exact ⟨C'.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA _), hC₂_V'⟩)
  -- Also ensure U_fn C' * (U_fn C')ᵀ ≠ V_fn C' * (V_fn C')ᵀ near C₀_symm!
  have hUV_ne0 : U₀ * U₀ᵀ ≠ V * Vᵀ := by
    rw [hU₀_UT]
    intro heq
    have hV_ne0 : V ≠ 0 := by
      intro h0; rw [h0, rank_zero] at hV_rk; omega
    have hne_fn : ∃ i j, V i j ≠ 0 := by
      by_contra! hall
      exact hV_ne0 (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij⟩ := hne_fn
    let col_j₀ : ι → ℝ := V *ᵥ Pi.single j₀ 1
    have hcol_ne : col_j₀ ≠ 0 :=
      fun h0 ↦ hij (by simpa [col_j₀, mulVec_single_one] using congr_fun h0 i₀)
    have hmem_V : col_j₀ ∈ LinearMap.range V.mulVecLin := ⟨Pi.single j₀ 1, rfl⟩
    have hmem_VV : col_j₀ ∈ LinearMap.range (V * Vᵀ).mulVecLin := by
      have hr : LinearMap.range (V * Vᵀ).mulVecLin = LinearMap.range V.mulVecLin := by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩; exact ⟨Vᵀ *ᵥ z, mulVec_mulVec z V Vᵀ⟩
        · rintro _ ⟨w, rfl⟩
          refine ⟨L_Vᵀ *ᵥ w, ?_⟩
          have hVT_L : Vᵀ * L_Vᵀ = 1 := by rw [← transpose_mul, hLV, transpose_one]
          change (V * Vᵀ) *ᵥ (L_Vᵀ *ᵥ w) = V *ᵥ w
          rw [mulVec_mulVec, Matrix.mul_assoc, hVT_L, Matrix.mul_one]
      rwa [hr]
    rw [← heq] at hmem_VV
    exact hcol_ne (hdisj.le_bot ⟨hmem_VV, hmem_V⟩)
  have hev_UV_ne : ∀ᶠ C' in 𝓝 C₀_symm, U_fn C' * (U_fn C')ᵀ ≠ V_fn C' * (V_fn C')ᵀ := by
    have hdiff_cont : ContinuousAt
        (fun C' ↦ U_fn C' * (U_fn C')ᵀ - V_fn C' * (V_fn C')ᵀ) C₀_symm :=
      (continuousAt_matrix_mul hU_cont
        ((Continuous.matrix_transpose continuous_id).continuousAt.comp hU_cont)).sub
      (continuousAt_matrix_mul hV_cont
        ((Continuous.matrix_transpose continuous_id).continuousAt.comp hV_cont))
    have hd_pos : 0 < ‖U₀ * U₀ᵀ - V * Vᵀ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUV_ne0)
    have hmem : ∀ᶠ C' in 𝓝 C₀_symm,
        ‖(U_fn C' * (U_fn C')ᵀ - V_fn C' * (V_fn C')ᵀ) - (U₀ * U₀ᵀ - V * Vᵀ)‖ <
          ‖U₀ * U₀ᵀ - V * Vᵀ‖ := by
      have ht := hdiff_cont.tendsto
      rw [hU_pt, hV_pt] at ht
      exact ht.eventually (Metric.ball_mem_nhds _ hd_pos)
    filter_upwards [hmem] with C' hC' heq
    rw [heq, sub_self, zero_sub, norm_neg] at hC'
    exact lt_irrefl _ hC'
  -- Extract open ball 𝒞 = Metric.ball C₀_symm δ_all where all local properties hold
  have hev_all := hev_U.and (hev_V.and (hev_P_inv.and (hev_23_pd.and
    (hev_U_rk.and (hev_V_quad.and hev_UV_ne)))))
  obtain ⟨δ_all, hδ_all, hball_all⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  let 𝒞 : Set (Matrix.SymmFrobenius ι) := Metric.ball C₀_symm δ_all
  refine ⟨𝒞, Metric.isOpen_ball, Metric.isOpen_ball.measurableSet,
    IsOpen.measure_pos MeasureTheory.volume Metric.isOpen_ball
      ⟨C₀_symm, Metric.mem_ball_self hδ_all⟩,
    fun C hC_mem ↦ ?_⟩
  obtain ⟨⟨hU_bm_C, hC₁_U_C⟩, ⟨hV_bm_C, hC₂_V_C⟩, ⟨P_inv_C, hP_inv_C_L, hP_inv_C_R⟩,
      h23_pd_C, hU_rk_C, hV_quad_C, hUV_ne_C⟩ := hball_all C hC_mem
  let X_s : Matrix ι ι ℝ := U_fn C * (U_fn C)ᵀ
  have hXs_feas : X_s ∈ sdpFeasible A b := (mul_transpose_mem_sdpFeasible hU_bm_C).1
  have hXs_min_rk : ∀ X ∈ sdpFeasible A b, X_s.rank ≤ X.rank := fun X hX ↦ by
    rw [hU_rk_C, ← hr₀_eq]; exact hX₀_min X hX
  have hC₁_C_eq : C.toMatrix = sdpAdjoint A (g₁_fn C) + C₁_fn C := by
    dsimp [C₁_fn]; abel
  have hC₁_Xs : C₁_fn C * X_s = 0 := by
    dsimp [X_s, C₁_fn]
    rw [← Matrix.mul_assoc, hC₁_U_C, Matrix.zero_mul]
  have hC₁_symm_C : (C₁_fn C).IsSymm := C.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA _)
  have hcongr_C₁ : (P_fn C)ᵀ * C₁_fn C * P_fn C =
      Matrix.fromBlocks (0 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0
        (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C)) := by
    have hU_col : C₁_fn C * U_fn C = 0 := hC₁_U_C
    have hmul_inl : ∀ q : Fin r₀, (C₁_fn C * P_fn C) *ᵥ Pi.single (Sum.inl q) 1 = 0 := fun q ↦ by
      ext i
      have h1 : (P_fn C *ᵥ Pi.single (Sum.inl q) 1) = U_fn C *ᵥ Pi.single q 1 := by
        ext i'; simp [P_fn]
      rw [← mulVec_mulVec, h1, mulVec_mulVec, hU_col, zero_mulVec]
    have hentry_inl_right : ∀ (idx : Fin r₀ ⊕ (Fin p ⊕ Fin k)) (q : Fin r₀),
        ((P_fn C)ᵀ * C₁_fn C * P_fn C) idx (Sum.inl q) = 0 := fun idx q ↦ by
      have hc := hmul_inl q
      have hcol0 : ∀ i : ι, (C₁_fn C * P_fn C) i (Sum.inl q) = 0 := fun i ↦ by
        simpa [mulVec_single_one] using congr_fun hc i
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, hcol0]
    have hsym_prod : ((P_fn C)ᵀ * C₁_fn C * P_fn C).IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hC₁_symm_C.eq,
        Matrix.mul_assoc]
    ext (q₁ | x₁) (q₂ | x₂)
    · simp [hentry_inl_right (Sum.inl q₁) q₂]
    · have hs : ((P_fn C)ᵀ * C₁_fn C * P_fn C) (Sum.inl q₁) (Sum.inr x₂) =
          ((P_fn C)ᵀ * C₁_fn C * P_fn C) (Sum.inr x₂) (Sum.inl q₁) := by
        simpa only [transpose_apply] using
          congr_arg (fun M : Matrix _ _ ℝ ↦ M (Sum.inr x₂) (Sum.inl q₁)) hsym_prod
      rw [hs, hentry_inl_right (Sum.inr x₂) q₁]; simp
    · simp [hentry_inl_right (Sum.inr x₁) q₂]
    · rfl
  have hcongr_psd : ((P_fn C)ᵀ * C₁_fn C * P_fn C).PosSemidef := by
    rw [hcongr_C₁]
    have hsym_fb : (Matrix.fromBlocks (0 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0
        (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C))).IsSymm := by
      rw [← hcongr_C₁, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
        hC₁_symm_C.eq, Matrix.mul_assoc]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hsym_fb) fun z ↦ ?_
    rw [star_trivial]
    let z₁ := z ∘ Sum.inl
    let z₂ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim z₁ z₂ := by ext (_ | _) <;> rfl
    rw [hz_eq, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add]
    have hdot_eq : Sum.elim z₁ z₂ ⬝ᵥ
        Sum.elim (0 : Fin r₀ → ℝ) (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C) *ᵥ z₂) =
        z₂ ⬝ᵥ (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C) *ᵥ z₂) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot_eq]
    simpa using h23_pd_C.posSemidef.dotProduct_mulVec_nonneg z₂
  have hPT_PinvT_C : (P_fn C)ᵀ * P_inv_Cᵀ = 1 := by
    rw [← transpose_mul, hP_inv_C_L, transpose_one]
  have hPinvT_PT_C : P_inv_Cᵀ * (P_fn C)ᵀ = 1 := by
    rw [← transpose_mul, hP_inv_C_R, transpose_one]
  have hC₁_psd_C : (C₁_fn C).PosSemidef := by
    have heq : C₁_fn C = P_inv_Cᵀ * ((P_fn C)ᵀ * C₁_fn C * P_fn C) * P_inv_C := by
      calc C₁_fn C = 1 * C₁_fn C * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (P_inv_Cᵀ * (P_fn C)ᵀ) * C₁_fn C * (P_fn C * P_inv_C) := by
              rw [hPinvT_PT_C, hP_inv_C_R]
        _ = P_inv_Cᵀ * ((P_fn C)ᵀ * C₁_fn C * P_fn C) * P_inv_C := by
              simp only [Matrix.mul_assoc]
    rw [heq]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      hcongr_psd.mul_mul_conjTranspose_same P_inv_Cᵀ
  have hC₁_rk_C : (C₁_fn C).rank + X_s.rank = Fintype.card ι := by
    rw [hU_rk_C, ← hdim_sum]
    have hrk_eq : (C₁_fn C).rank = ((P_fn C)ᵀ * C₁_fn C * P_fn C).rank :=
      (rank_congr_of_mul_eq_one hPinvT_PT_C hP_inv_C_R (C₁_fn C)).symm
    let M_fb := Matrix.fromBlocks (0 : Matrix (Fin r₀) (Fin r₀) ℝ) 0 0
      (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C))
    have hM_fb_eq : ((P_fn C)ᵀ * C₁_fn C * P_fn C).rank = M_fb.rank := by rw [hcongr_C₁]
    rw [hrk_eq, hM_fb_eq]
    have hM_unit : IsUnit (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C)).det :=
      isUnit_iff_ne_zero.mpr h23_pd_C.det_pos.ne'
    have hmem_ker (u : Fin r₀ → ℝ) :
        Sum.elim u (0 : Fin p ⊕ Fin k → ℝ) ∈ LinearMap.ker M_fb.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      dsimp [M_fb]; rw [fromBlocks_mulVec]; simp
    let e_ker : (Fin r₀ → ℝ) ≃ₗ[ℝ] LinearMap.ker M_fb.mulVecLin :=
      LinearEquiv.ofBijective
        { toFun := fun u ↦ ⟨Sum.elim u (0 : Fin p ⊕ Fin k → ℝ), hmem_ker u⟩
          map_add' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp)
          map_smul' := fun _ _ ↦ Subtype.ext (by ext (_ | _) <;> simp) }
        ⟨fun u₁ u₂ h ↦ funext fun q ↦ congr_fun (congr_arg Subtype.val h) (Sum.inl q),
          fun ⟨z, hz⟩ ↦ by
            rw [LinearMap.mem_ker, mulVecLin_apply] at hz
            have hz' : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (_ | _) <;> rfl
            rw [hz'] at hz; dsimp [M_fb] at hz; rw [fromBlocks_mulVec] at hz
            simp only [Matrix.zero_mulVec, add_zero, zero_add] at hz
            have hinr0 : sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C) *ᵥ (z ∘ Sum.inr) = 0 :=
              funext fun x ↦ congr_fun hz (Sum.inr x)
            have hzinr0 : z ∘ Sum.inr = 0 := by
              calc z ∘ Sum.inr
                  = ((sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C))⁻¹ *
                      sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C)) *ᵥ (z ∘ Sum.inr) := by
                    rw [nonsing_inv_mul _ hM_unit, one_mulVec]
                _ = (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C))⁻¹ *ᵥ
                      (sub23 ((P_fn C)ᵀ * C₁_fn C * P_fn C) *ᵥ (z ∘ Sum.inr)) :=
                    (mulVec_mulVec _ _ _).symm
                _ = 0 := by rw [hinr0, mulVec_zero]
            refine ⟨z ∘ Sum.inl, Subtype.ext ?_⟩
            ext (q | x)
            · rfl
            · exact (congr_fun hzinr0 x).symm⟩
    have hker_dim : Module.finrank ℝ (LinearMap.ker M_fb.mulVecLin) = r₀ := by
      rw [← e_ker.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have hadd := M_fb.mulVecLin.finrank_range_add_finrank_ker
    rw [hker_dim, Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at hadd
    have hrk_def : M_fb.rank = Module.finrank ℝ (LinearMap.range M_fb.mulVecLin) := rfl
    omega
  obtain ⟨hXs_min, hXs_uniq⟩ :=
    isUniqueMinOn_sdpObj_of_minimal_rank_slack C.isSymm_toMatrix hXs_feas hXs_min_rk hC₁_C_eq
      hC₁_Xs hC₁_psd_C hC₁_rk_C
  refine ⟨⟨X_s, hXs_feas, hU_rk_C, hXs_min, hXs_uniq⟩, ?_⟩
  let V_star : Matrix ι (Fin p) ℝ := V_fn C
  have hV_socp : IsSecondOrderCritical A b C.toMatrix V_star := by
    refine (isSecondOrderCritical_iff_exists_dualSlack hA C.isSymm_toMatrix hV_bm_C
      (hreg V_star hV_bm_C)).mpr ⟨g₂_fn C, C₂_fn C, C.isSymm_toMatrix.sub (isSymm_sdpAdjoint hA _),
        by dsimp [C₂_fn]; abel, hC₂_V_C, hV_quad_C⟩
  have hstrict_gap : ∀ X_opt ∈ sdpFeasible A b,
      IsMinOn (sdpObj C.toMatrix) (sdpFeasible A b) X_opt →
        sdpObj C.toMatrix X_opt < bmObj C.toMatrix V_star := by
    intro X_opt hXo_feas hXo_min
    have hXo_eq : X_opt = X_s := hXs_uniq X_opt hXo_feas (hXo_min hXs_feas)
    rw [hXo_eq, bmObj_eq_sdpObj_mul_transpose C.isSymm_toMatrix]
    have hVV_feas_C : V_star * V_starᵀ ∈ sdpFeasible A b :=
      (mul_transpose_mem_sdpFeasible hV_bm_C).1
    have hle : sdpObj C.toMatrix X_s ≤ sdpObj C.toMatrix (V_star * V_starᵀ) := hXs_min hVV_feas_C
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    exact hUV_ne_C (hXs_uniq (V_star * V_starᵀ) hVV_feas_C heq.symm.le).symm
  have hnot_min : ¬ IsMinOn (bmObj C.toMatrix) (bmManifold A b (Fin p)) V_star := by
    intro hmin_bm
    let U_pad_C : Matrix ι (Fin p) ℝ :=
      Matrix.of fun i j ↦ if h : j.1 < r₀ then U_fn C i ⟨j.1, h⟩ else 0
    have hpad_UT : U_pad_C * U_pad_Cᵀ = X_s := by
      dsimp [X_s]
      ext i₁ i₂
      simp only [Matrix.mul_apply, transpose_apply, U_pad_C, of_apply]
      let emb_q : Fin r₀ ↪ Fin p := ⟨Fin.castLE hr₀_le_p, Fin.castLE_injective hr₀_le_p⟩
      have hsub : (∑ j : Fin p, (if h : j.1 < r₀ then U_fn C i₁ ⟨j.1, h⟩ else 0) *
            (if h : j.1 < r₀ then U_fn C i₂ ⟨j.1, h⟩ else 0)) =
          ∑ j ∈ Finset.univ.map emb_q,
            (if h : j.1 < r₀ then U_fn C i₁ ⟨j.1, h⟩ else 0) *
              (if h : j.1 < r₀ then U_fn C i₂ ⟨j.1, h⟩ else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hnot : ¬ j.1 < r₀ := fun hlt ↦ hj <| Finset.mem_map.mpr
          ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hnot]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [emb_q]
    have hpad_bm : U_pad_C ∈ bmManifold A b (Fin p) := by
      rw [mem_bmManifold_iff, hpad_UT]; exact hXs_feas.2
    have hle : bmObj C.toMatrix V_star ≤ bmObj C.toMatrix U_pad_C := hmin_bm hpad_bm
    rw [bmObj_eq_sdpObj_mul_transpose C.isSymm_toMatrix U_pad_C, hpad_UT] at hle
    exact (not_lt_of_ge hle) (hstrict_gap X_s hXs_feas hXs_min)
  exact ⟨V_star, hV_bm_C, hV_socp, hnot_min, hstrict_gap⟩

end WaldspurgerWatersRankOptimality

/-! ### 2. Six-Dimensional MaxCut / PhaseCut Elliptope Realization -/
section ElliptopeRealization

/-- **Six-dimensional MaxCut / PhaseCut elliptope witness** (`n = m = 6, p = 2, r_0 = 1`,
$2(2 + 1)/2 + 2 \cdot 1 = 5 \le 6$): the MaxCut / PhaseCut elliptope on `Fin 6` has `sdpMinRank = 1`
and `HasBMMinimalIntersection` at rank $p = 2$, yielding an open positive-measure set
$\mathcal{C} \subseteq \mathrm{SymmFrobenius}\;(\mathrm{Fin}\;6)$ on which every $C \in \mathcal{C}$
admits both a unique rank-$1$ SDP minimizer and a strictly suboptimal second-order critical point
on $\mathcal{M}_2$. -/
theorem elliptope_fin_six_waldspurger_waters_witness :
    sdpMinRank (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)) = 1 ∧
    HasBMMinimalIntersection (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)) 2 ∧
    ∃ 𝒞 : Set (Matrix.SymmFrobenius (Fin 6)),
      IsOpen 𝒞 ∧
      MeasurableSet 𝒞 ∧
      0 < MeasureTheory.volume 𝒞 ∧
      ∀ C ∈ 𝒞,
        (∃ X_s ∈ sdpFeasible (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)),
          X_s.rank = 1 ∧
          IsMinOn (sdpObj C.toMatrix)
            (sdpFeasible (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6))) X_s ∧
          ∀ X ∈ sdpFeasible (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)),
            sdpObj C.toMatrix X ≤ sdpObj C.toMatrix X_s → X = X_s) ∧
        (∃ V_star ∈ bmManifold (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)) (Fin 2),
          IsSecondOrderCritical (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6))
            C.toMatrix V_star ∧
          ¬ IsMinOn (bmObj C.toMatrix)
              (bmManifold (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)) (Fin 2)) V_star ∧
          ∀ X_s ∈ sdpFeasible (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6)),
            IsMinOn (sdpObj C.toMatrix)
              (sdpFeasible (elliptopeConstraint (Fin 6)) (elliptopeRhs (Fin 6))) X_s →
                sdpObj C.toMatrix X_s < bmObj C.toMatrix V_star) := by
  let A6 := elliptopeConstraint (Fin 6)
  let b6 := elliptopeRhs (Fin 6)
  let u1 : Matrix (Fin 6) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let X₀ : Matrix (Fin 6) (Fin 6) ℝ := u1 * u1ᵀ
  have hX₀_feas : X₀ ∈ sdpFeasible A6 b6 := by
    refine ⟨?_, ?_⟩
    · simpa only [X₀, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose u1
    · ext k
      change sdpLinearMap (elliptopeConstraint (Fin 6)) X₀ k = elliptopeRhs (Fin 6) k
      rw [sdpLinearMap_elliptopeConstraint, elliptopeRhs_apply]
      simp [X₀, u1, Matrix.mul_apply]
  have hX₀_rk : X₀.rank = 1 := by
    have hle : X₀.rank ≤ 1 :=
      (rank_mul_le_left u1 u1ᵀ).trans ((rank_le_width u1).trans_eq (Fintype.card_fin 1))
    have hne0 : X₀ ≠ 0 := fun h0 ↦ by
      have h00 := congr_fun (congr_fun h0 0) 0
      simp [X₀, u1, Matrix.mul_apply] at h00
    have hpos : 0 < X₀.rank := by
      by_contra hr0
      have hr : Module.finrank ℝ (LinearMap.range X₀.mulVecLin) = 0 := Nat.eq_zero_of_not_pos hr0
      have hbot : LinearMap.range X₀.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
      apply hne0; ext i j
      have hj : X₀ *ᵥ Pi.single j 1 = 0 :=
        (Submodule.mem_bot ℝ).mp (hbot ▸ ⟨Pi.single j 1, rfl⟩)
      simpa [mulVec_single_one] using congr_fun hj i
    omega
  have hX₀_min : ∀ X ∈ sdpFeasible A6 b6, X₀.rank ≤ X.rank := by
    intro X ⟨_, hX_eq⟩
    rw [hX₀_rk]
    have hne0 : X ≠ 0 := fun h0 ↦ by
      have h00 : sdpLinearMap (elliptopeConstraint (Fin 6)) X 0 = elliptopeRhs (Fin 6) 0 :=
        congr_fun hX_eq 0
      rw [h0, sdpLinearMap_elliptopeConstraint, elliptopeRhs_apply, Matrix.zero_apply] at h00
      exact zero_ne_one h00
    by_contra hr0
    have hr : Module.finrank ℝ (LinearMap.range X.mulVecLin) = 0 := Nat.eq_zero_of_not_pos hr0
    have hbot : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
    apply hne0; ext i j
    have hj : X *ᵥ Pi.single j 1 = 0 :=
      (Submodule.mem_bot ℝ).mp (hbot ▸ ⟨Pi.single j 1, rfl⟩)
    simpa [mulVec_single_one] using congr_fun hj i
  have hsdp_min : sdpMinRank A6 b6 = 1 :=
    (eq_sdpMinRank_of_forall_rank_le hX₀_feas hX₀_min).symm.trans hX₀_rk
  let V : Matrix (Fin 6) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => -1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 1
    | 3, 0 => 0 | 3, 1 => -1
    | 4, 0 => 3 / 5 | 4, 1 => 4 / 5
    | 5, 0 => -(3 / 5) | 5, 1 => -(4 / 5)
  have hV_bm : V ∈ bmManifold A6 b6 (Fin 2) := by
    ext k
    change sdpLinearMap (elliptopeConstraint (Fin 6)) (V * Vᵀ) k = elliptopeRhs (Fin 6) k
    rw [sdpLinearMap_elliptopeConstraint, elliptopeRhs_apply]
    fin_cases k <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hV_ker : LinearMap.ker V.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h2 := congr_fun hc 2
    simp [V, mulVec, dotProduct, Fin.sum_univ_two] at h0 h2
    ext j; fin_cases j <;> assumption
  have hV_rk : V.rank = 2 := by
    have hadd := V.mulVecLin.finrank_range_add_finrank_ker
    have hk0 : Module.finrank ℝ (LinearMap.ker V.mulVecLin) = 0 :=
      Submodule.finrank_eq_zero.mpr hV_ker
    rw [hk0, add_zero, Module.finrank_pi, Fintype.card_fin] at hadd
    exact hadd
  have hrange_X₀ : ∀ v : Fin 6 → ℝ, v ∈ LinearMap.range X₀.mulVecLin ↔ ∀ i : Fin 6, v i = v 0 := by
    intro v
    refine ⟨?_, fun hv ↦ ⟨fun i ↦ if i = 0 then v 0 else 0, ?_⟩⟩
    · rintro ⟨x, rfl⟩ i
      simp [X₀, u1, mulVec, dotProduct]
    · ext i
      change (X₀ *ᵥ fun i' ↦ if i' = 0 then v 0 else 0) i = v i
      rw [hv i]
      simp [X₀, u1, mulVec, dotProduct, Matrix.mul_apply]
  have hdisj : Disjoint (LinearMap.range X₀.mulVecLin) (LinearMap.range V.mulVecLin) := by
    rw [Submodule.disjoint_def]
    rintro v hvX ⟨c, rfl⟩
    have hconst := (hrange_X₀ (V *ᵥ c)).mp hvX
    have h1 := hconst 1
    have h2 := hconst 2
    have h3 := hconst 3
    simp [V, mulVec, dotProduct, Fin.sum_univ_two] at h1 h2 h3
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc_zero : c = 0 := by ext j; fin_cases j <;> assumption
    change V *ᵥ c = 0
    rw [hc_zero, mulVec_zero]
  have hmin_inter : HasBMMinimalIntersection A6 b6 2 := by
    refine ⟨X₀, V, hX₀_feas, hX₀_min, hV_bm, hV_rk, hdisj, fun W hW_tan hW_range ↦ ?_⟩
    have hcol : ∀ j : Fin 2, ∃ (α : ℝ) (m : Fin 2 → ℝ),
        (fun i ↦ W i j) = (fun _ ↦ α) + V *ᵥ m := fun j ↦ by
      have hj : W *ᵥ Pi.single j 1 ∈ LinearMap.range X₀.mulVecLin ⊔ LinearMap.range V.mulVecLin :=
        hW_range ⟨Pi.single j 1, rfl⟩
      obtain ⟨u, hu, w, ⟨m, rfl⟩, huw⟩ := Submodule.mem_sup.mp hj
      have hu_const := (hrange_X₀ u).mp hu
      refine ⟨u 0, m, ?_⟩
      ext i
      have hi := congr_fun huw i
      simp only [Pi.add_apply, mulVecLin_apply, mulVec_single_one, Matrix.col_apply] at hi ⊢
      rw [← hi, hu_const i]
    let α : Fin 2 → ℝ := fun j ↦ (hcol j).choose
    let m : Fin 2 → Fin 2 → ℝ := fun j ↦ (hcol j).choose_spec.choose
    have hW_entry : ∀ (i : Fin 6) (j : Fin 2), W i j = α j + (V *ᵥ m j) i := fun i j ↦
      congr_fun (hcol j).choose_spec.choose_spec i
    have htan_k : ∀ k : Fin 6, W k 0 * V k 0 + W k 1 * V k 1 = 0 := fun k ↦ by
      have hk : sdpLinearMap (elliptopeConstraint (Fin 6)) (W * Vᵀ + V * Wᵀ) k = 0 :=
        congr_fun hW_tan k
      rw [sdpLinearMap_elliptopeConstraint] at hk
      simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two] at hk
      linarith
    have ht0 := htan_k 0
    have ht1 := htan_k 1
    have ht2 := htan_k 2
    have ht3 := htan_k 3
    have ht4 := htan_k 4
    simp only [hW_entry, V, of_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
      at ht0 ht1 ht2 ht3 ht4
    have hα0 : α 0 = 0 := by linarith
    have hm00 : m 0 0 = 0 := by linarith
    have hα1 : α 1 = 0 := by linarith
    have hm11 : m 1 1 = 0 := by linarith
    have hskew_m : m 1 0 + m 0 1 = 0 := by linarith
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r j ↦ m j r
    refine ⟨Ω, ?_, ?_⟩
    · ext r j
      fin_cases r <;> fin_cases j <;> simp [Ω, hm00, hm11] <;> linarith
    · ext i j
      rw [hW_entry i j]
      have hαj : α j = 0 := by fin_cases j <;> assumption
      simp [hαj, Ω, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨_, 𝒞, hopen, hmeas, hvol, h𝒞⟩ := waldspurger_waters_rank_optimality
    (isSymm_elliptopeConstraint (Fin 6)) (by decide)
    (isRegularBMManifold_elliptope (Fin 6) (Fin 2)) hmin_inter
  rw [hsdp_min] at h𝒞
  exact ⟨hsdp_min, hmin_inter, 𝒞, hopen, hmeas, hvol, h𝒞⟩

end ElliptopeRealization

end Optimization
