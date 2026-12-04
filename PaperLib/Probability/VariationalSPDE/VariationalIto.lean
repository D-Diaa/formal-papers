module

public import PaperLib.Probability.VariationalSPDE.VariationalItoSubseq

/-!
# Krylov–Rozovskii Variational Itô Formula

Completes Steps E–G of the Krylov–Rozovskii variational Itô formula:

* `variational_ito_pathwise`: Steps E & F — purely deterministic construction of the continuous
  `H`-valued version `X` via Riesz representation, full-measure sequence extraction
  (`exists_seq_tendsto_mul_zero_of_integrableOn`), norm identification `‖X t‖^2 = Φ t`, strong
  convergence `X_k t → X t`, and continuity `ContinuousOn X (Iic T)`.
* `exists_variational_ito_solution`: Step G — assembles the continuous `H`-valued semimartingale
  modification `X` and scalar stochastic integral `M` satisfying the weak evolution equation, the
  pathwise Itô squared-norm identity, and the exponentially weighted expected energy identity.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Steps E & F: Purely deterministic Riesz construction and strong continuity -/

section StepsEF

private lemma sSup_norm_image_Iic_nonneg' {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (g : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖g t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma sSup_abs_image_Iic_nonneg {T : ℝ≥0} (g : ℝ≥0 → ℝ) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |g t|) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma weak_tendsto_of_dense_and_bdd {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {C : ℝ} (hC : 0 ≤ C)
    {x : ℕ → H} (hx_bdd : ∀ k, ‖x k‖ ≤ C) {L : V → ℝ}
    (hx_lim : ∀ v : V, Tendsto (fun k ↦ ⟪x k, ι v⟫_ℝ) atTop (𝓝 (L v))) :
    ∃ y : H, (∀ z : H, Tendsto (fun k ↦ ⟪x k, z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ)) ∧
      (∀ v : V, ⟪y, ι v⟫_ℝ = L v) ∧ ‖y‖ ≤ C := by
  have hcauchy (z : H) : CauchySeq (fun k ↦ ⟪x k, z⟫_ℝ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε / (4 * (C + 1)) := by positivity
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hι_dense z) _ hδ
    rw [dist_eq_norm] at hv
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hx_lim v).cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    have h1 : |⟪x k, z - ι v⟫_ℝ| ≤ C * ‖z - ι v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_bdd k) (norm_nonneg _))
    have h2 : |⟪x m, z - ι v⟫_ℝ| ≤ C * ‖z - ι v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_bdd m) (norm_nonneg _))
    have h3 : |⟪x k, ι v⟫_ℝ - ⟪x m, ι v⟫_ℝ| < ε / 2 := by
      simpa [Real.dist_eq] using hN k hk m hm
    have hC_lt : C * ‖z - ι v‖ < ε / 4 := by
      have hC1 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rcases hC.eq_or_lt with rfl | hC_pos
      · simp only [zero_mul]; positivity
      · exact (mul_lt_mul_of_pos_left hv hC_pos).trans_le hC1
    have hdecomp : ⟪x k, z⟫_ℝ - ⟪x m, z⟫_ℝ =
        ⟪x k, z - ι v⟫_ℝ + (⟪x k, ι v⟫_ℝ - ⟪x m, ι v⟫_ℝ) - ⟪x m, z - ι v⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; ring
    rw [Real.dist_eq, hdecomp]
    have ht1 := abs_sub (⟪x k, z - ι v⟫_ℝ + (⟪x k, ι v⟫_ℝ - ⟪x m, ι v⟫_ℝ)) ⟪x m, z - ι v⟫_ℝ
    have ht2 := abs_add_le ⟪x k, z - ι v⟫_ℝ (⟪x k, ι v⟫_ℝ - ⟪x m, ι v⟫_ℝ)
    linarith
  let φfun : H → ℝ := fun z ↦ limUnder atTop (fun k ↦ ⟪x k, z⟫_ℝ)
  have hφ_lim (z : H) : Tendsto (fun k ↦ ⟪x k, z⟫_ℝ) atTop (𝓝 (φfun z)) := by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcauchy z)
    rwa [show φfun z = a from ha.limUnder_eq]
  have hφ_add (z₁ z₂ : H) : φfun (z₁ + z₂) = φfun z₁ + φfun z₂ :=
    tendsto_nhds_unique (hφ_lim (z₁ + z₂))
      (by simpa only [inner_add_right] using (hφ_lim z₁).add (hφ_lim z₂))
  have hφ_smul (c : ℝ) (z : H) : φfun (c • z) = c * φfun z :=
    tendsto_nhds_unique (hφ_lim (c • z))
      (by simpa only [real_inner_smul_right] using (hφ_lim z).const_mul c)
  have hφ_bd (z : H) : ‖φfun z‖ ≤ C * ‖z‖ := by
    rw [Real.norm_eq_abs]
    refine le_of_tendsto (hφ_lim z).abs (Eventually.of_forall fun k ↦ ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hx_bdd k) (norm_nonneg _))
  let φ : StrongDual ℝ H :=
    LinearMap.mkContinuous { toFun := φfun, map_add' := hφ_add, map_smul' := hφ_smul } C hφ_bd
  let y : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hy_inner (z : H) : ⟪y, z⟫_ℝ = φfun z := by
    have h1 := (InnerProductSpace.toDual ℝ H).apply_symm_apply φ
    exact congrFun (congrArg DFunLike.coe h1) z
  refine ⟨y, fun z ↦ by simpa [hy_inner z] using hφ_lim z,
    fun v ↦ by rw [hy_inner]; exact tendsto_nhds_unique (hφ_lim (ι v)) (hx_lim v), ?_⟩
  have hny : ‖y‖ = ‖φ‖ := (InnerProductSpace.toDual ℝ H).symm.norm_map φ
  rw [hny]
  exact LinearMap.mkContinuous_norm_le _ hC hφ_bd

/-- **Steps E & F (purely deterministic)**: given a sequence `X_k : ℕ → ℝ≥0 → H` uniformly bounded
on `[0, T]` whose weak pairings converge to `⟪x₀, ι v⟫ + ∫_0^t η(v) + ⟪I t, ι v⟫`, whose squared
norms converge to a continuous function `Φ`, and which converges strongly to `ι ∘ u` for a.e.
`s ∈ [0, T]`, there exists a continuous path `X : ℝ≥0 → H` on `[0, T]` such that `X_k t → X t`
strongly for every `t ≤ T`, `‖X t‖^2 = Φ t`, `X` satisfies the weak equation everywhere on `[0, T]`,
and `X = ι ∘ u` a.e. on `[0, T]`. -/
theorem variational_ito_pathwise {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {T : ℝ≥0} (hT : 0 < (T : ℝ)) {p : ℝ} (hp : 1 < p)
    {x₀ : H} {u : ℝ≥0 → V} {η : ℝ≥0 → StrongDual ℝ V} {I : ℝ≥0 → H} {Φ : ℝ≥0 → ℝ}
    {X_k : ℕ → ℝ≥0 → H}
    (hu_p : IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal‖ ^ p) (Icc (0 : ℝ) T))
    (hη_q : IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int1 : IntegrableOn (fun s : ℝ ↦ η s.toNNReal) (Icc (0 : ℝ) T))
    (hI_cont : ContinuousOn I (Iic T))
    (hΦ_cont : ContinuousOn Φ (Iic T))
    (hXk_bdd : ∃ C : ℝ, ∀ k, ∀ t ≤ T, ‖X_k k t‖ ≤ C)
    (hXk_weak : ∀ t ≤ T, ∀ v : V, Tendsto (fun k ↦ ⟪X_k k t, ι v⟫_ℝ) atTop
      (𝓝 (⟪x₀, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal v) + ⟪I t, ι v⟫_ℝ)))
    (hXk_norm : ∀ t ≤ T, Tendsto (fun k ↦ ‖X_k k t‖ ^ 2) atTop (𝓝 (Φ t)))
    (hXk_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun k ↦ X_k k s.toNNReal) atTop (𝓝 (ι (u s.toNNReal)))) :
    ∃ X : ℝ≥0 → H,
      (∀ t ≤ T, Tendsto (fun k ↦ X_k k t) atTop (𝓝 (X t))) ∧
      ContinuousOn X (Iic T) ∧
      (∀ t ≤ T, ∀ v : V, ⟪X t, ι v⟫_ℝ = ⟪x₀, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) t, η r.toNNReal v) + ⟪I t, ι v⟫_ℝ) ∧
      (∀ t ≤ T, ‖X t‖ ^ 2 = Φ t) ∧
      (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), X s.toNNReal = ι (u s.toNNReal)) := by
  classical
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, _, hq_pos, hconj⟩ := holderConj_div_sub_one hp
  obtain ⟨C₀, hC₀⟩ := hXk_bdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hXk_C (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) : ‖X_k k t‖ ≤ C := (hC₀ k t ht).trans (le_max_left _ _)
  have hX_ex : ∀ t : ℝ≥0, t ≤ T → ∃ y : H,
      (∀ z : H, Tendsto (fun k ↦ ⟪X_k k t, z⟫_ℝ) atTop (𝓝 ⟪y, z⟫_ℝ)) ∧
      (∀ v : V, ⟪y, ι v⟫_ℝ = ⟪x₀, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal v) + ⟪I t, ι v⟫_ℝ) ∧
      ‖y‖ ≤ C := fun t ht ↦
    weak_tendsto_of_dense_and_bdd hι_dense hC_nn (fun k ↦ hXk_C k ht) (hXk_weak t ht)
  let X : ℝ≥0 → H := fun t ↦ if ht : t ≤ T then (hX_ex t ht).choose else 0
  have hX_weak {t : ℝ≥0} (ht : t ≤ T) (z : H) :
      Tendsto (fun k ↦ ⟪X_k k t, z⟫_ℝ) atTop (𝓝 ⟪X t, z⟫_ℝ) := by
    dsimp only [X]; simp only [ht, ↓reduceDIte]; exact (hX_ex t ht).choose_spec.1 z
  have hX_eq_v {t : ℝ≥0} (ht : t ≤ T) (v : V) :
      ⟪X t, ι v⟫_ℝ = ⟪x₀, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal v) + ⟪I t, ι v⟫_ℝ := by
    dsimp only [X]; simp only [ht, ↓reduceDIte]; exact (hX_ex t ht).choose_spec.2.1 v
  have hX_bd {t : ℝ≥0} (ht : t ≤ T) : ‖X t‖ ≤ C := by
    dsimp only [X]; simp only [ht, ↓reduceDIte]; exact (hX_ex t ht).choose_spec.2.2
  have hnorm_sub_lim {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun k ↦ ‖X_k k t - X t‖ ^ 2) atTop (𝓝 (Φ t - ‖X t‖ ^ 2)) := by
    have h1 : Tendsto (fun k ↦ ‖X_k k t‖ ^ 2 - 2 * ⟪X_k k t, X t⟫_ℝ + ‖X t‖ ^ 2) atTop
        (𝓝 (Φ t - 2 * ⟪X t, X t⟫_ℝ + ‖X t‖ ^ 2)) :=
      ((hXk_norm t ht).sub ((hX_weak ht (X t)).const_mul 2)).add tendsto_const_nhds
    have h2 : Φ t - 2 * ⟪X t, X t⟫_ℝ + ‖X t‖ ^ 2 = Φ t - ‖X t‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; ring
    rw [h2] at h1
    exact h1.congr fun k ↦ (norm_sub_sq_real (X_k k t) (X t)).symm
  have hX_le_Φ {t : ℝ≥0} (ht : t ≤ T) : ‖X t‖ ^ 2 ≤ Φ t := by
    have hnn : 0 ≤ Φ t - ‖X t‖ ^ 2 :=
      ge_of_tendsto' (hnorm_sub_lim ht) fun k ↦ sq_nonneg _
    linarith
  have hΦ_nn {t : ℝ≥0} (ht : t ≤ T) : 0 ≤ Φ t := (sq_nonneg _).trans (hX_le_Φ ht)
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) T |
    Tendsto (fun k ↦ X_k k s.toNNReal) atTop (𝓝 (ι (u s.toNNReal)))}
  have hS_sub : S ⊆ Icc (0 : ℝ) T := fun _ hs ↦ hs.1
  have hS_null : volume (Icc (0 : ℝ) T \ S) = 0 := by
    have h1 : volume.restrict (Icc (0 : ℝ) T) {s | ¬ Tendsto (fun k ↦ X_k k s.toNNReal) atTop
        (𝓝 (ι (u s.toNNReal)))} = 0 := ae_iff.mp hXk_ae
    rw [Measure.restrict_apply' measurableSet_Icc] at h1
    have heq : Icc (0 : ℝ) T \ S =
        {s | ¬ Tendsto (fun k ↦ X_k k s.toNNReal) atTop (𝓝 (ι (u s.toNNReal)))} ∩
          Icc (0 : ℝ) T := by
      ext s; simp only [S, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [heq]; exact h1
  have hX_on_S {s : ℝ} (hs : s ∈ S) :
      X s.toNNReal = ι (u s.toNNReal) ∧ ‖X s.toNNReal‖ ^ 2 = Φ s.toNNReal := by
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.1.2
    have hlim_z (z : H) : Tendsto (fun k ↦ ⟪X_k k s.toNNReal, z⟫_ℝ) atTop
        (𝓝 ⟪ι (u s.toNNReal), z⟫_ℝ) := by
      rw [real_inner_comm]
      exact (((innerSL ℝ z).continuous.tendsto _).comp hs.2).congr fun k ↦ real_inner_comm _ _
    have hinner (z : H) : ⟪X s.toNNReal, z⟫_ℝ = ⟪ι (u s.toNNReal), z⟫_ℝ :=
      tendsto_nhds_unique (hX_weak hsT z) (hlim_z z)
    have hEq : X s.toNNReal = ι (u s.toNNReal) := ext_inner_right ℝ hinner
    have hsq : ‖X s.toNNReal‖ ^ 2 = Φ s.toNNReal := by
      have hlim_sq : Tendsto (fun k ↦ ‖X_k k s.toNNReal‖ ^ 2) atTop (𝓝 (‖ι (u s.toNNReal)‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto _).comp hs.2
      rw [hEq]
      exact tendsto_nhds_unique hlim_sq (hXk_norm s.toNNReal hsT)
    exact ⟨hEq, hsq⟩
  have hX_norm_eq : ∀ t ≤ T, ‖X t‖ ^ 2 = Φ t := by
    intro t₀ ht₀
    obtain ⟨r, hr_S, hr_lim, hmul_lim⟩ := exists_seq_tendsto_mul_zero_of_integrableOn hT
      ⟨NNReal.coe_nonneg t₀, NNReal.coe_le_coe.mpr ht₀⟩ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hu_p hS_sub hS_null
    let tn : ℕ → ℝ≥0 := fun n ↦ (r n).toNNReal
    have htn_le (n : ℕ) : tn n ≤ T := Real.toNNReal_le_iff_le_coe.mpr (hr_S n).1.2
    have htn_coe (n : ℕ) : (tn n : ℝ) = r n := Real.coe_toNNReal (r n) (hr_S n).1.1
    have htn_lim : Tendsto tn atTop (𝓝 t₀) := by
      simpa only [Function.comp_def, Real.toNNReal_coe] using
        (continuous_real_toNNReal.tendsto (t₀ : ℝ)).comp hr_lim
    have hPhi_lim : Tendsto (fun n ↦ Φ (tn n)) atTop (𝓝 (Φ t₀)) :=
      (hΦ_cont t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        htn_lim (Eventually.of_forall htn_le))
    have hI_lim : Tendsto (fun n ↦ ‖I t₀ - I (tn n)‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ I (tn n)) atTop (𝓝 (I t₀)) :=
        (hI_cont t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          htn_lim (Eventually.of_forall htn_le))
      simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp h1
    have hFη_cont : ContinuousOn (fun x : ℝ ↦ ∫ s in Icc (0 : ℝ) x, ‖η s.toNNReal‖ ^ q)
        (Icc (0 : ℝ) T) := by
      have hInt_q : IntervalIntegrable (fun s : ℝ ↦ ‖η s.toNNReal‖ ^ q) volume (0 : ℝ) (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]; exact hη_q
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt_q left_mem_uIcc
      rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
      exact hprim.congr fun x hx ↦ by
        dsimp only
        rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
    have hη_tail_lim : Tendsto (fun n ↦
        |(∫ s in Icc (0 : ℝ) t₀, ‖η s.toNNReal‖ ^ q) -
          (∫ s in Icc (0 : ℝ) (r n), ‖η s.toNNReal‖ ^ q)|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ∫ s in Icc (0 : ℝ) (r n), ‖η s.toNNReal‖ ^ q) atTop
          (𝓝 (∫ s in Icc (0 : ℝ) t₀, ‖η s.toNNReal‖ ^ q)) :=
        (hFη_cont (t₀ : ℝ) ⟨NNReal.coe_nonneg t₀, NNReal.coe_le_coe.mpr ht₀⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
            (Eventually.of_forall fun n ↦ (hr_S n).1))
      simpa [Real.norm_eq_abs, abs_sub_comm] using tendsto_iff_norm_sub_tendsto_zero.mp h1
    have hinner_diff_lim : Tendsto (fun n ↦ ⟪X t₀ - X (tn n), X (tn n)⟫_ℝ) atTop (𝓝 0) := by
      have hrhs_lim : Tendsto (fun n ↦
          (|(t₀ : ℝ) - r n| * ‖u (tn n)‖ ^ p) / p +
          |(∫ s in Icc (0 : ℝ) t₀, ‖η s.toNNReal‖ ^ q) -
            (∫ s in Icc (0 : ℝ) (r n), ‖η s.toNNReal‖ ^ q)| / q +
          ‖I t₀ - I (tn n)‖ * C) atTop (𝓝 0) := by
        simpa using ((hmul_lim.div_const p).add (hη_tail_lim.div_const q)).add (hI_lim.mul_const C)
      refine squeeze_zero_norm (fun n ↦ ?_) hrhs_lim
      rw [Real.norm_eq_abs, inner_sub_left]
      have hXtn : X (tn n) = ι (u (tn n)) := (hX_on_S (hr_S n)).1
      have h1 : ⟪X t₀, X (tn n)⟫_ℝ = ⟪x₀, ι (u (tn n))⟫_ℝ +
          (∫ s in Icc (0 : ℝ) t₀, η s.toNNReal (u (tn n))) + ⟪I t₀, ι (u (tn n))⟫_ℝ := by
        rw [hXtn]; exact hX_eq_v ht₀ (u (tn n))
      have h2 : ⟪X (tn n), X (tn n)⟫_ℝ = ⟪x₀, ι (u (tn n))⟫_ℝ +
          (∫ s in Icc (0 : ℝ) (tn n), η s.toNNReal (u (tn n))) + ⟪I (tn n), ι (u (tn n))⟫_ℝ :=
        (congrArg (inner ℝ (X (tn n))) hXtn).trans (hX_eq_v (htn_le n) (u (tn n)))
      rw [h1, h2]
      have hrew : (⟪x₀, ι (u (tn n))⟫_ℝ + (∫ s in Icc (0 : ℝ) t₀, η s.toNNReal (u (tn n))) +
            ⟪I t₀, ι (u (tn n))⟫_ℝ) -
          (⟪x₀, ι (u (tn n))⟫_ℝ + (∫ s in Icc (0 : ℝ) (tn n), η s.toNNReal (u (tn n))) +
            ⟪I (tn n), ι (u (tn n))⟫_ℝ) =
          ((∫ s in Icc (0 : ℝ) t₀, η s.toNNReal (u (tn n))) -
            (∫ s in Icc (0 : ℝ) (r n), η s.toNNReal (u (tn n)))) +
          ⟪I t₀ - I (tn n), X (tn n)⟫_ℝ := by
        rw [htn_coe n, inner_sub_left, (hX_on_S (hr_S n)).1]; ring
      rw [hrew]
      have htermI : |⟪I t₀ - I (tn n), X (tn n)⟫_ℝ| ≤ ‖I t₀ - I (tn n)‖ * C :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hX_bd (htn_le n)) (norm_nonneg _))
      have htermη : |(∫ s in Icc (0 : ℝ) t₀, η s.toNNReal (u (tn n))) -
          (∫ s in Icc (0 : ℝ) (r n), η s.toNNReal (u (tn n)))| ≤
          (|(t₀ : ℝ) - r n| * ‖u (tn n)‖ ^ p) / p +
          |(∫ s in Icc (0 : ℝ) t₀, ‖η s.toNNReal‖ ^ q) -
            (∫ s in Icc (0 : ℝ) (r n), ‖η s.toNNReal‖ ^ q)| / q := by
        have hηv : IntegrableOn (fun s : ℝ ↦ η s.toNNReal (u (tn n))) (Icc (0 : ℝ) T) :=
          (ContinuousLinearMap.apply ℝ ℝ (u (tn n))).integrable_comp hη_int1
        let a : ℝ := min (t₀ : ℝ) (r n)
        let b : ℝ := max (t₀ : ℝ) (r n)
        have ha_nn : 0 ≤ a := le_min (NNReal.coe_nonneg t₀) (hr_S n).1.1
        have hb_le : b ≤ T := max_le (NNReal.coe_le_coe.mpr ht₀) (hr_S n).1.2
        have hab : a ≤ b := min_le_max
        have hsub_ab : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha_nn hb_le
        have hdiff_eq : |(∫ s in Icc (0 : ℝ) t₀, η s.toNNReal (u (tn n))) -
            (∫ s in Icc (0 : ℝ) (r n), η s.toNNReal (u (tn n)))| =
            |∫ s in Icc a b, η s.toNNReal (u (tn n))| := by
          have hint_t0 : IntervalIntegrable (fun s : ℝ ↦ η s.toNNReal (u (tn n))) volume 0 t₀ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg t₀)).mpr
              (hηv.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₀)))
          have hint_rn : IntervalIntegrable (fun s : ℝ ↦ η s.toNNReal (u (tn n))) volume 0 (r n) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (hr_S n).1.1).mpr
              (hηv.mono_set (Icc_subset_Icc_right (hr_S n).1.2))
          rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t₀),
            ← intervalIntegral.integral_of_le (hr_S n).1.1,
            intervalIntegral.integral_interval_sub_left hint_t0 hint_rn]
          rcases le_total (r n) (t₀ : ℝ) with hle | hle
          · have hae : a = r n := min_eq_right hle
            have hbe : b = (t₀ : ℝ) := max_eq_left hle
            rw [hae, hbe, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
          · have hae : a = (t₀ : ℝ) := min_eq_left hle
            have hbe : b = r n := max_eq_right hle
            rw [hae, hbe, intervalIntegral.integral_symm, abs_neg,
              intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
        have hdiff_q : |(∫ s in Icc (0 : ℝ) t₀, ‖η s.toNNReal‖ ^ q) -
            (∫ s in Icc (0 : ℝ) (r n), ‖η s.toNNReal‖ ^ q)| =
            ∫ s in Icc a b, ‖η s.toNNReal‖ ^ q := by
          have hint_t0 : IntervalIntegrable (fun s : ℝ ↦ ‖η s.toNNReal‖ ^ q) volume 0 t₀ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg t₀)).mpr
              (hη_q.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht₀)))
          have hint_rn : IntervalIntegrable (fun s : ℝ ↦ ‖η s.toNNReal‖ ^ q) volume 0 (r n) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (hr_S n).1.1).mpr
              (hη_q.mono_set (Icc_subset_Icc_right (hr_S n).1.2))
          rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le (NNReal.coe_nonneg t₀),
            ← intervalIntegral.integral_of_le (hr_S n).1.1,
            intervalIntegral.integral_interval_sub_left hint_t0 hint_rn]
          rcases le_total (r n) (t₀ : ℝ) with hle | hle
          · have hae : a = r n := min_eq_right hle
            have hbe : b = (t₀ : ℝ) := max_eq_left hle
            rw [hae, hbe, intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
              abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _)]
          · have hae : a = (t₀ : ℝ) := min_eq_left hle
            have hbe : b = r n := max_eq_right hle
            rw [hae, hbe, intervalIntegral.integral_symm, abs_neg,
              intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
              abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _)]
        rw [hdiff_eq, hdiff_q]
        have hba : b - a = |(t₀ : ℝ) - r n| := by
          dsimp only [a, b]; rcases le_total (t₀ : ℝ) (r n) with hle | hle
          · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
          · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        have hint_ab := setIntegral_mono_on (hηv.mono_set hsub_ab).abs
          (((continuousOn_const (c := ‖u (tn n)‖ ^ p / p)).integrableOn_Icc).fun_add
            ((hη_q.mono_set hsub_ab).div_const q)) measurableSet_Icc fun s _ ↦ by
          have h1 := ContinuousLinearMap.le_opNorm (η s.toNNReal) (u (tn n))
          have hy := Real.young_inequality_of_nonneg (norm_nonneg (u (tn n)))
            (norm_nonneg (η s.toNNReal)) hconj
          rw [Real.norm_eq_abs, mul_comm] at h1
          exact h1.trans hy
        rw [integral_add (continuousOn_const (c := ‖u (tn n)‖ ^ p / p)).integrableOn_Icc
            ((hη_q.mono_set hsub_ab).div_const q),
          setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, integral_div, hba] at hint_ab
        have heq_mul : |(t₀ : ℝ) - r n| * (‖u (tn n)‖ ^ p / p) =
            |(t₀ : ℝ) - r n| * ‖u (tn n)‖ ^ p / p := by ring
        rw [heq_mul] at hint_ab
        exact abs_integral_le_integral_abs.trans hint_ab
      exact (abs_add_le _ _).trans (add_le_add htermη htermI)
    have hinner_lim : Tendsto (fun n ↦ ⟪X t₀, X (tn n)⟫_ℝ) atTop (𝓝 (Φ t₀)) := by
      have h1 : Tendsto (fun n ↦ Φ (tn n) + ⟪X t₀ - X (tn n), X (tn n)⟫_ℝ) atTop
          (𝓝 (Φ t₀ + 0)) := hPhi_lim.add hinner_diff_lim
      rw [add_zero] at h1
      exact h1.congr fun n ↦ by
        rw [← (hX_on_S (hr_S n)).2, inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs_lim : Tendsto (fun n ↦ ‖X t₀‖ * Real.sqrt (Φ (tn n))) atTop
        (𝓝 (‖X t₀‖ * Real.sqrt (Φ t₀))) :=
      ((Real.continuous_sqrt.tendsto (Φ t₀)).comp hPhi_lim).const_mul ‖X t₀‖
    have hΦ_le_cs : Φ t₀ ≤ ‖X t₀‖ * Real.sqrt (Φ t₀) :=
      le_of_tendsto_of_tendsto hinner_lim hcs_lim (Eventually.of_forall fun n ↦ by
        have hcs := real_inner_le_norm (X t₀) (X (tn n))
        rwa [← Real.sqrt_sq (norm_nonneg (X (tn n))), (hX_on_S (hr_S n)).2] at hcs)
    have hΦ_le_sq : Φ t₀ ≤ ‖X t₀‖ ^ 2 := by
      rcases (hΦ_nn ht₀).eq_or_lt with h0 | hpos
      · rw [← h0]; exact sq_nonneg _
      · have hspos : 0 < Real.sqrt (Φ t₀) := Real.sqrt_pos.mpr hpos
        have hsq : Real.sqrt (Φ t₀) ^ 2 = Φ t₀ := Real.sq_sqrt (hΦ_nn ht₀)
        have hle : Real.sqrt (Φ t₀) ≤ ‖X t₀‖ := by nlinarith
        nlinarith
    exact le_antisymm (hX_le_Φ ht₀) hΦ_le_sq
  have hX_strong : ∀ t ≤ T, Tendsto (fun k ↦ X_k k t) atTop (𝓝 (X t)) := fun t ht ↦ by
    have h1 := hnorm_sub_lim ht
    rw [hX_norm_eq t ht, sub_self] at h1
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h1
  have hX_cont : ContinuousOn X (Iic T) := by
    intro t₀ ht₀
    have hweak_cont (z : H) : ContinuousWithinAt (fun t : ℝ≥0 ↦ ⟪X t, z⟫_ℝ) (Iic T) t₀ := by
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hδ : 0 < ε / (4 * (C + 1)) := by positivity
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hι_dense z) _ hδ
      rw [dist_eq_norm] at hv
      have hv_cont : ContinuousOn (fun t : ℝ≥0 ↦ ⟪X t, ι v⟫_ℝ) (Iic T) := by
        have hηv : IntegrableOn (fun s : ℝ ↦ η s.toNNReal v) (Icc (0 : ℝ) T) :=
          (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hη_int1
        have hInt_v : IntervalIntegrable (fun s : ℝ ↦ η s.toNNReal v) volume (0 : ℝ) (T : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]; exact hηv
        have hprim := intervalIntegral.continuousOn_primitive_interval' hInt_v left_mem_uIcc
        rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
        have hint_c : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t, η s.toNNReal v) (Iic T) :=
          (hprim.comp NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) ↦
            ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ by
            dsimp only [Function.comp_apply]
            rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
              ← integral_Icc_eq_integral_Ioc]
        have hIc : ContinuousOn (fun t : ℝ≥0 ↦ ⟪I t, ι v⟫_ℝ) (Iic T) :=
          ((innerSL ℝ (ι v)).continuous.comp_continuousOn hI_cont).congr fun _ _ ↦
            real_inner_comm _ _
        exact (((continuousOn_const (c := ⟪x₀, ι v⟫_ℝ)).add hint_c).add hIc).congr fun t ht ↦ by
          dsimp only [Pi.add_apply]; exact hX_eq_v ht v
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hv_cont t₀ ht₀) (ε / 2)
        (half_pos hε)
      refine ⟨δ', hδ'_pos, fun t ht hdist ↦ ?_⟩
      have h1 : |⟪X t, z - ι v⟫_ℝ| ≤ C * ‖z - ι v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hX_bd ht) (norm_nonneg _))
      have h2 : |⟪X t₀, z - ι v⟫_ℝ| ≤ C * ‖z - ι v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hX_bd ht₀) (norm_nonneg _))
      have h3 : |⟪X t, ι v⟫_ℝ - ⟪X t₀, ι v⟫_ℝ| < ε / 2 := by
        simpa [Real.dist_eq] using hδ' ht hdist
      have hC_lt : C * ‖z - ι v‖ < ε / 4 := by
        have hC1 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        rcases hC_nn.eq_or_lt with h0 | hC_pos
        · rw [← h0, zero_mul]; positivity
        · exact (mul_lt_mul_of_pos_left hv hC_pos).trans_le hC1
      have hdecomp : ⟪X t, z⟫_ℝ - ⟪X t₀, z⟫_ℝ =
          ⟪X t, z - ι v⟫_ℝ + (⟪X t, ι v⟫_ℝ - ⟪X t₀, ι v⟫_ℝ) - ⟪X t₀, z - ι v⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [Real.dist_eq, hdecomp]
      have ht1 := abs_sub (⟪X t, z - ι v⟫_ℝ + (⟪X t, ι v⟫_ℝ - ⟪X t₀, ι v⟫_ℝ)) ⟪X t₀, z - ι v⟫_ℝ
      have ht2 := abs_add_le ⟪X t, z - ι v⟫_ℝ (⟪X t, ι v⟫_ℝ - ⟪X t₀, ι v⟫_ℝ)
      linarith
    have hsq_lim : Tendsto (fun t : ℝ≥0 ↦ ‖X t - X t₀‖ ^ 2) (𝓝[Iic T] t₀) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ≥0 ↦ Φ t - 2 * ⟪X t, X t₀⟫_ℝ + Φ t₀) (𝓝[Iic T] t₀)
          (𝓝 (Φ t₀ - 2 * ⟪X t₀, X t₀⟫_ℝ + Φ t₀)) :=
        ((hΦ_cont t₀ ht₀).tendsto.sub ((hweak_cont (X t₀)).tendsto.const_mul 2)).add
          tendsto_const_nhds
      have hzero : Φ t₀ - 2 * ⟪X t₀, X t₀⟫_ℝ + Φ t₀ = 0 := by
        rw [real_inner_self_eq_norm_sq, hX_norm_eq t₀ ht₀]; ring
      rw [hzero] at h1
      refine h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      dsimp only
      rw [norm_sub_sq_real, hX_norm_eq t ht, hX_norm_eq t₀ ht₀]
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  refine ⟨X, hX_strong, hX_cont, fun t ht v ↦ hX_eq_v ht v, hX_norm_eq, ?_⟩
  filter_upwards [hXk_ae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
  exact (hX_on_S ⟨hs_mem, hs⟩).1

end StepsEF

/-! ### Step G: Full Krylov–Rozovskii variational Itô formula -/

section StepG

private lemma variational_ito_exp_identity {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {X : ℝ≥0 → Ω → H} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsCylindricalInnerIntegral ℱ P β e T X Z M)
    (hito : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω)) +
      2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (K : ℝ) :
    Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
      ∫ r in Icc (0 : ℝ) T, Real.exp (-K * r) *
        ((∫ ω, (2 * η r.toNNReal ω (u r.toNNReal ω) +
          (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
          K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P)) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, _, hq_pos, hconj⟩ := holderConj_div_sub_one hp
  let g : ℝ≥0 → Ω → ℝ := fun r ω ↦
    2 * η r ω (u r ω) + (Z r ω).hilbertSchmidtNorm ^ 2
  have hηu_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ η r ω (u r ω)) := fun r hr ↦
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hη_prog r hr).prodMk (hu_prog r hr))
  have hg_prog : IsStronglyProgressiveOn ℱ T g := fun r hr ↦
    ((hηu_prog r hr).const_mul 2).add
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hM.isStronglyProgressiveOn_diffusion
        (fun s hs ω ↦ hM.isHilbertSchmidt_diffusion hs ω) r hr)
  have hηu_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) := by
    filter_upwards [hu_ae, hη_ae] with ω huω hηω
    refine ((huω.div_const p).fun_add (hηω.div_const q)).mono'
      (stronglyMeasurable_eval_of_progressive hηu_prog ω)
      (Eventually.of_forall fun s ↦ ?_)
    have h1 := ContinuousLinearMap.le_opNorm (η s.toNNReal ω) (u s.toNNReal ω)
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg (η s.toNNReal ω)) hconj
    rw [mul_comm] at h1
    exact h1.trans hy
  have hηu_abs_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, |η s.toNNReal ω (u s.toNNReal ω)|) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |η r ω (u r ω)|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable (hηu_prog r hr)
    refine ((hu_int.div_const p).fun_add (hη_int.div_const q)).mono'
      (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable) ?_
    filter_upwards [hu_ae, hη_ae, hηu_ae] with ω huω hηω hηuω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    rw [← integral_div, ← integral_div,
      ← integral_add (huω.div_const p) (hηω.div_const q)]
    refine setIntegral_mono_on hηuω.abs ((huω.div_const p).fun_add (hηω.div_const q))
      measurableSet_Icc fun s _ ↦ ?_
    have h1 := ContinuousLinearMap.le_opNorm (η s.toNNReal ω) (u s.toNNReal ω)
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg (η s.toNNReal ω)) hconj
    rw [Real.norm_eq_abs, mul_comm] at h1
    exact h1.trans hy
  have hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T) := by
    filter_upwards [hηu_ae, hM.ae_integrableOn_hilbertSchmidtNorm_sq] with ω h1 h2
    exact (h1.const_mul 2).fun_add h2
  have hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω|) P := by
    have habs_prog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |g r ω|) := fun r hr ↦
      continuous_abs.comp_stronglyMeasurable (hg_prog r hr)
    refine ((hηu_abs_int.const_mul 2).fun_add hM.integrable_integral_hilbertSchmidtNorm_sq).mono'
      (((habs_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable)
      ?_
    filter_upwards [hηu_ae, hM.ae_integrableOn_hilbertSchmidtNorm_sq] with ω h1 h2
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    rw [← integral_const_mul, ← integral_add (h1.abs.const_mul 2) h2]
    refine setIntegral_mono_on ((h1.const_mul 2).fun_add h2).abs ((h1.abs.const_mul 2).fun_add h2)
      measurableSet_Icc fun s _ ↦ ?_
    calc |2 * η s.toNNReal ω (u s.toNNReal ω) + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2|
        ≤ |2 * η s.toNNReal ω (u s.toNNReal ω)| + |(Z s.toNNReal ω).hilbertSchmidtNorm ^ 2| :=
          abs_add_le _ _
      _ = 2 * |η s.toNNReal ω (u s.toNNReal ω)| + (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (Z s.toNNReal ω).hilbertSchmidtNorm)]
  obtain ⟨_, hG_int, hswap_all⟩ :=
    integral_setIntegral_swap_abs hg_prog (hg_ae.mono fun _ h ↦ h.abs) hg_int
  have hX0_eq : ∫ ω, ‖X 0 ω‖ ^ 2 ∂P = ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
    refine integral_congr_ae (hito.mono fun ω hω ↦ ?_)
    have h0 := hω 0 (zero_le : (0 : ℝ≥0) ≤ T)
    have hI0 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0), η s.toNNReal ω (u s.toNNReal ω)) = 0 := by simp
    have hZ0 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0), (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) = 0 := by
      simp
    dsimp only
    rw [h0, hI0, hZ0, hM.eval_zero ω]; ring
  have hΦ_eq : ∀ s ∈ Icc (0 : ℝ) (T : ℝ),
      (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P) = (∫ ω, ‖X (0 : ℝ).toNNReal ω‖ ^ 2 ∂P) +
        ∫ r in (0 : ℝ)..s, (∫ ω, g r.toNNReal ω ∂P) := by
    intro s hs
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsub : Icc (0 : ℝ) s.toNNReal ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hsT)
    have hX0_i : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P := hX₀_lp.norm.integrable_sq
    have hG_i : Integrable (fun ω ↦ ∫ r in Icc (0 : ℝ) s.toNNReal, g r.toNNReal ω) P := by
      refine hg_int.mono'
        (((hg_prog.stronglyMeasurable_setIntegral_Icc hsT).mono (ℱ.le _)).aestronglyMeasurable) ?_
      filter_upwards [hg_ae] with ω hω
      rw [Real.norm_eq_abs]
      exact abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hω.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall hsub))
    have hM_i : Integrable (fun ω ↦ M s.toNNReal ω) P :=
      (hM.hasContinuousSupMoment.memLp_eval hsT).integrable le_rfl
    have hint_ito : ∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P =
        (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) + (∫ ω, (∫ r in Icc (0 : ℝ) s.toNNReal, g r.toNNReal ω) ∂P) := by
      have hae_eq : (fun ω ↦ ‖X s.toNNReal ω‖ ^ 2) =ᵐ[P] fun ω ↦
          ‖X₀ ω‖ ^ 2 + (∫ r in Icc (0 : ℝ) s.toNNReal, g r.toNNReal ω) + 2 * M s.toNNReal ω := by
        filter_upwards [hito, hηu_ae, hM.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω h1 h2
        rw [hω s.toNNReal hsT, integral_add ((h1.mono_set hsub).const_mul 2) (h2.mono_set hsub),
          integral_const_mul]
        ring
      rw [integral_congr_ae hae_eq, integral_add (hX0_i.fun_add hG_i) (hM_i.const_mul 2),
        integral_add hX0_i hG_i, integral_const_mul, hM.integral_eq_zero hsT]
      ring
    have hswap := hswap_all s.toNNReal hsT
    rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc,
      show s = (s.toNNReal : ℝ) from (Real.coe_toNNReal s hs.1).symm,
      Real.toNNReal_coe, ← hswap, Real.toNNReal_zero, hX0_eq]
    exact hint_ito
  have hid := exp_neg_mul_sub_eq_integral K hG_int hΦ_eq ⟨NNReal.coe_nonneg T, le_rfl⟩
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T), ← integral_Icc_eq_integral_Ioc] at hid
  simpa only [sub_zero, Real.toNNReal_coe, Real.toNNReal_zero, hX0_eq, g] using hid

private lemma exists_variational_ito_solution_zero {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {ι : V →L[ℝ] H} {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} {η : ℝ≥0 → Ω → StrongDual ℝ V}
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e 0 Z I) :
    ∃ (X : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
      HasContinuousSupMoment ℱ P 0 2 X ∧
      (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) (0 : ℝ≥0))).prod P,
        X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
      IsCylindricalInnerIntegral ℱ P β e 0 X Z M ∧
      (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ (0 : ℝ≥0),
        ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ (0 : ℝ≥0),
        ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω (u r.toNNReal ω)) +
          2 * M t ω +
          ∫ r in Icc (0 : ℝ) t, (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
      (∀ K : ℝ, Real.exp (-K * ((0 : ℝ≥0) : ℝ)) * (∫ ω, ‖X 0 ω‖ ^ 2 ∂P) -
          (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
        ∫ r in Icc (0 : ℝ) (0 : ℝ≥0), Real.exp (-K * r) *
          ((∫ ω, (2 * η r.toNNReal ω (u r.toNNReal ω) +
            (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
            K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P))) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let X : ℝ≥0 → Ω → H := fun _ ω ↦ X₀ ω
  have hX_sup : HasContinuousSupMoment ℱ P 0 2 X := by
    refine ⟨fun t ht ↦ by rw [le_zero_iff.mp ht]; exact hX₀_meas,
      fun _ ↦ continuousOn_const, ?_⟩
    have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic 0)) = fun ω ↦ ‖X₀ ω‖ := by
      funext ω
      have himg : (fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic 0 = {‖X₀ ω‖} := by
        ext r; simp only [mem_image, mem_Iic, le_zero_iff, mem_singleton_iff, X]
        constructor
        · rintro ⟨_, rfl, rfl⟩; rfl
        · intro hr; exact ⟨0, rfl, hr.symm⟩
      rw [himg, csSup_singleton]
    rw [heq]; exact hX₀_lp.norm
  obtain ⟨M, hM⟩ := hβ.exists_isCylindricalInnerIntegral e 0 hX_sup hI.isStronglyProgressiveOn
    (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hvol0 : volume.restrict (Icc (0 : ℝ) (0 : ℝ≥0)) = 0 := by
    rw [NNReal.coe_zero, Icc_self, Measure.restrict_eq_zero, Real.volume_singleton]
  refine ⟨X, M, hX_sup, ?_, hM, fun v ↦ Eventually.of_forall fun ω t ht ↦ ?_,
    Eventually.of_forall fun ω t ht ↦ ?_, fun K ↦ ?_⟩
  · rw [hvol0, Measure.zero_prod]; simp
  · rw [le_zero_iff.mp ht, NNReal.coe_zero, Icc_self, hI.eval_zero ω]; simp [X]
  · rw [le_zero_iff.mp ht, NNReal.coe_zero, Icc_self, hM.eval_zero ω]; simp [X]
  · rw [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, sub_self, Icc_self]; simp

private lemma variational_ito_M_lim_eq {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) {T : ℝ≥0}
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {X_seq : ℕ → ℝ≥0 → Ω → H} {X_mod : ℝ≥0 → Ω → H}
    {M_seq : ℕ → ℝ≥0 → Ω → ℝ} {M_lim M' : ℝ≥0 → Ω → ℝ} {C_unif : ℝ} (hC_nn : 0 ≤ C_unif)
    (hX_sup : ∀ k, HasContinuousSupMoment ℱ P T 2 (X_seq k))
    (hX_bd : ∀ k, ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T)) ^ 2 ∂P ≤ C_unif)
    (hX_mod_sup : HasContinuousSupMoment ℱ P T 2 X_mod)
    (hM_seq : ∀ k, IsCylindricalInnerIntegral ℱ P β e T (X_seq k) Z (M_seq k))
    (hM' : IsCylindricalInnerIntegral ℱ P β e T X_mod Z M')
    (herr_bd : ∀ k, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖X_seq k s.toNNReal ω - X_mod s.toNNReal ω‖ ^ 2) ∂P ≤ (1 / 2 : ℝ) ^ k)
    (hM_ae : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ M_lim t ω) (Iic T) ∧
      Tendsto (fun k ↦ sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M_lim t ω = M' t ω := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hlim_M : Tendsto (fun k ↦ ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T) ∂P)
      atTop (𝓝 0) := by
    have hlim_tail := tendsto_integral_tail_hs_zero e hM'.isStronglyProgressiveOn_diffusion
      (fun s hs ω ↦ hM'.isHilbertSchmidt_diffusion hs ω) hM'.ae_integrableOn_hilbertSchmidtNorm_sq
      hM'.integrable_integral_hilbertSchmidtNorm_sq
    have hSmod_i : Integrable (fun ω ↦
        (sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2) P :=
      hX_mod_sup.memLp_sSup_norm.integrable_sq
    let C_tot : ℝ := 2 * C_unif + 2 * (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2 ∂P)
    have hCtot_nn : 0 ≤ C_tot := by
      dsimp only [C_tot]; linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg
        (sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T))]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K_s : ℝ := 9 * Real.sqrt C_tot + 1
    have hKs_pos : 0 < K_s := by positivity
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim_tail.eventually
      (Iio_mem_nhds (by positivity : 0 < (ε / (2 * K_s)) ^ 2)))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by linarith [le_max_right R₀ 1]
    have htail_lt := hR₀ R (le_max_left R₀ 1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually
        (Iio_mem_nhds (by positivity : 0 < (ε / (18 * R)) ^ 2)))
    refine ⟨N₀, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ sSup_abs_image_Iic_nonneg _)]
    have hsplit := IsCylindricalInnerIntegral.integral_sSup_abs_sub_le_bdg_split hβ
      (hM_seq k) hM' hR_pos.le
    have hSsum_le : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T) +
        sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2 ∂P ≤ C_tot := by
      have h1i : Integrable (fun ω ↦
          (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T)) ^ 2) P :=
        (hX_sup k).memLp_sSup_norm.integrable_sq
      have hsum_i : Integrable (fun ω ↦
          (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T) +
          sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2) P :=
        ((hX_sup k).memLp_sSup_norm.add hX_mod_sup.memLp_sSup_norm).integrable_sq
      have hle := integral_mono hsum_i ((h1i.const_mul 2).fun_add (hSmod_i.const_mul 2))
        fun ω ↦ by
          nlinarith [sq_nonneg
            (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T) -
             sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T))]
      rw [integral_add (h1i.const_mul 2) (hSmod_i.const_mul 2), integral_const_mul,
        integral_const_mul] at hle
      dsimp only [C_tot]; linarith [hX_bd k]
    have hterm1 : 9 * R * Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖X_seq k s.toNNReal ω - X_mod s.toNNReal ω‖ ^ 2) ∂P) < ε / 2 := by
      have hsq : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖X_seq k s.toNNReal ω - X_mod s.toNNReal ω‖ ^ 2) ∂P) < ε / (18 * R) := by
        rw [Real.sqrt_lt' (by positivity)]; exact (herr_bd k).trans_lt (hN₀ k hk)
      have hmul := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 9 * R)
      have heq : 9 * R * (ε / (18 * R)) = ε / 2 := by field_simp [hR_pos.ne']; ring
      linarith
    have hterm2 : 9 * Real.sqrt (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X_seq k t ω‖) '' Iic T) +
        sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2 ∂P) *
        Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          if (Z s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
          else (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) < ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSsum_le)
        (by norm_num : (0 : ℝ) ≤ 9)
      have h2 : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          if (Z s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
          else (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) < ε / (2 * K_s) := by
        rw [Real.sqrt_lt' (by positivity)]; exact htail_lt
      have h3 : 9 * Real.sqrt C_tot < K_s := by dsimp only [K_s]; linarith
      have h4 : 9 * Real.sqrt C_tot * (ε / (2 * K_s)) < ε / 2 := by
        have hlt := mul_lt_mul_of_pos_right h3 (by positivity : 0 < ε / (2 * K_s))
        have heq : K_s * (ε / (2 * K_s)) = ε / 2 := by field_simp [hKs_pos.ne']
        linarith
      calc 9 * Real.sqrt _ * Real.sqrt _
          ≤ 9 * Real.sqrt C_tot * Real.sqrt _ :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ ≤ 9 * Real.sqrt C_tot * (ε / (2 * K_s)) :=
            mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ < ε / 2 := h4
    linarith
  have hsup_lim_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T))
      atTop (𝓝 (sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T))) := by
    filter_upwards [hM_ae] with ω hω
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hω.2
    rw [Real.norm_eq_abs, abs_le]
    have hM_c (k : ℕ) := (hM_seq k).hasContinuousSupMoment.continuousOn_path ω
    have hM'_c := hM'.hasContinuousSupMoment.continuousOn_path ω
    constructor
    · have h1 : sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T) ≤
          sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T) +
          sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have ha := abs_le_sSup_image_Iic ht ((hM_c k).sub hM'_c)
        have hb := abs_le_sSup_image_Iic ht ((hM_c k).sub hω.1)
        dsimp only [Pi.sub_apply] at ha hb
        have htri := abs_sub_le (M_lim t ω) (M_seq k t ω) (M' t ω)
        rw [abs_sub_comm (M_lim t ω) (M_seq k t ω)] at htri
        linarith
      linarith
    · have h1 : sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T) ≤
          sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T) +
          sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T) := by
        refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        have ha := abs_le_sSup_image_Iic ht (hω.1.sub hM'_c)
        have hb := abs_le_sSup_image_Iic ht ((hM_c k).sub hω.1)
        dsimp only [Pi.sub_apply] at ha hb
        linarith [abs_sub_le (M_seq k t ω) (M_lim t ω) (M' t ω)]
      linarith
  have hint_sub (k : ℕ) : Integrable (fun ω ↦
      sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T)) P :=
    integrable_sSup_abs_sub
      (fun t ht ↦ (hM_seq k).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hM_seq k).hasContinuousSupMoment.continuousOn_path ω)
      ((hM_seq k).hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      (fun t ht ↦ hM'.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM'.hasContinuousSupMoment.continuousOn_path ω)
      (hM'.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
  have hmeas_lim : ∀ᵐ ω ∂P, ENNReal.ofReal
      (sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T)) =
      liminf (fun k ↦ ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T))) atTop :=
    hsup_lim_ae.mono fun _ h ↦
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq.symm
  have hlint0 : ∫⁻ ω, ENNReal.ofReal
      (sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T)) ∂P = 0 := by
    have hfatou := lintegral_liminf_le' (u := atTop) (f := fun (k : ℕ) ω ↦ ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T)))
      (fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hint_sub k).aestronglyMeasurable.aemeasurable)
    have hlim_en : Tendsto (fun k ↦ ∫⁻ ω, ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T)) ∂P) atTop (𝓝 0) := by
      have heq (k : ℕ) : ∫⁻ ω, ENNReal.ofReal
          (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T)) ∂P =
          ENNReal.ofReal (∫ ω, sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hint_sub k)
          (Eventually.of_forall fun _ ↦ sSup_abs_image_Iic_nonneg _)).symm
      simp_rw [heq]
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_M
    have hle0 : ∫⁻ ω, ENNReal.ofReal
        (sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T)) ∂P ≤ 0 := by
      calc _ ≤ ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal
            (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T))) atTop ∂P :=
            lintegral_mono_ae (hmeas_lim.mono fun _ h ↦ h.le)
        _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal
            (sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M' t ω|) '' Iic T)) ∂P) atTop := hfatou
        _ = 0 := hlim_en.liminf_eq
    exact le_antisymm hle0 zero_le
  have hae_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal
      (sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T))) P :=
    (AEMeasurable.liminf fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      (hint_sub k).aestronglyMeasurable.aemeasurable).congr (hmeas_lim.mono fun _ h ↦ h.symm)
  have hzero_ae : ∀ᵐ ω ∂P, sSup ((fun t : ℝ≥0 ↦ |M_lim t ω - M' t ω|) '' Iic T) = 0 := by
    filter_upwards [(lintegral_eq_zero_iff' hae_meas).mp hlint0] with ω hω
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (sSup_abs_image_Iic_nonneg _)
  filter_upwards [hzero_ae, hM_ae] with ω h0 hω t ht
  have hle := (abs_le_sSup_image_Iic ht (hω.1.sub
    (hM'.hasContinuousSupMoment.continuousOn_path ω))).trans_eq h0
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- **Krylov–Rozovskii Variational Itô Formula (Step G)**:
given a Gelfand triple `ι : V →L[ℝ] H` with dense range, `p > 1`, strongly progressive
`u ∈ L^p([0, T] × Ω; V)`, `η ∈ L^q([0, T] × Ω; V*)`, a cylindrical Hilbert–Schmidt Wiener integral
`I` of `Z`, and the weak evolution equation `(dt ⊗ P)`-a.e. against every `v : V`, there exist a
continuous `H`-valued semimartingale modification `X` with `HasContinuousSupMoment ℱ P T 2 X` and
a cylindrical scalar inner integral `M` of `(X, Z)` satisfying:
1. `X = ι ∘ u` `(dt|_{[0, T]} ⊗ P)`-a.e.,
2. the weak evolution equation simultaneously for all `t ≤ T` (`P`-a.s. per `v : V`),
3. the pathwise Itô squared-norm identity on `[0, T]`, and
4. the exponentially weighted expected energy identity for every `K : ℝ`. -/
theorem exists_variational_ito_solution {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hweak : ∀ v : V, ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
      ⟪ι (u q.1.toNNReal q.2), ι v⟫_ℝ = ⟪X₀ q.2, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) q.1, η r.toNNReal q.2 v) + ⟪I q.1.toNNReal q.2, ι v⟫_ℝ) :
    ∃ (X : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
      HasContinuousSupMoment ℱ P T 2 X ∧
      (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
        X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
      IsCylindricalInnerIntegral ℱ P β e T X Z M ∧
      (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
        ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω (u r.toNNReal ω)) +
          2 * M t ω +
          ∫ r in Icc (0 : ℝ) t, (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
      (∀ K : ℝ, Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
        ∫ r in Icc (0 : ℝ) T, Real.exp (-K * r) *
          ((∫ ω, (2 * η r.toNNReal ω (u r.toNNReal ω) +
            (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
            K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P))) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
  · subst hT0; exact exists_variational_ito_solution_zero hβ hX₀_meas hX₀_lp hI
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
  let q : ℝ := p / (p - 1)
  obtain ⟨_, hq, _, _⟩ := holderConj_div_sub_one hp
  obtain ⟨u', η', hu'_prog, hη'_prog, hu'_all, hη'_all, hae_eq'⟩ :=
    exists_everywhere_integrable_version hβ hp hu_prog hu_ae hη_prog hη_ae
  have hu'_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u' s.toNNReal ω‖ ^ p) P :=
    hu_int.congr (hae_eq'.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      rw [(hω s.toNNReal).1])
  have hη'_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η' s.toNNReal ω‖ ^ q) P :=
    hη_int.congr (hae_eq'.mono fun ω hω ↦ setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
      rw [(hω s.toNNReal).2])
  have hweak' : ∀ v : V, ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      ⟪ι (u' s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η' r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ := by
    intro v
    have hswap : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
        ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ :=
      Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := P)
          (ν := volume.restrict (Icc (0 : ℝ) T))).quasiMeasurePreserving.ae (hweak v))
    filter_upwards [hswap, hae_eq'] with ω hω hEq
    filter_upwards [hω] with s hs
    have h1 : u' s.toNNReal ω = u s.toNNReal ω := (hEq s.toNNReal).1
    have h2 : (∫ r in Icc (0 : ℝ) s, η' r.toNNReal ω v) =
        ∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v :=
      setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by rw [(hEq r.toNNReal).2]
    rw [h1, h2]; exact hs
  have hweak_all := ae_forall_weak_eq hp hη'_prog hη'_all hweak'
  obtain ⟨lam, M_seq, M_lim, C_unif, _, hlam_ge, hC_nn, hX_sup, hX_bd, hM_seq, herr_bd, hΩ₁⟩ :=
    smoothState_cauchy_subseq hβ hι_dense hp hX₀_meas hX₀_lp hu'_prog hu'_all hu'_int
      hη'_prog hη'_all hη'_int hI hweak_all
  let Ω₁ : Set Ω := {ω |
    ContinuousOn (fun t : ℝ≥0 ↦ M_lim t ω) (Iic T) ∧
    Tendsto (fun k ↦ sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T)) atTop (𝓝 0) ∧
    IntegrableOn (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) ∧
    IntegrableOn (fun s : ℝ ↦ η' s.toNNReal ω (u' s.toNNReal ω)) (Icc (0 : ℝ) T) ∧
    (∃ C : ℝ, ∀ k, ∀ t ≤ T, ‖smoothState ι X₀ u' I (lam k) t ω‖ ≤ C) ∧
    (∀ t ≤ T, ∀ v : V, Tendsto (fun k ↦ ⟪smoothState ι X₀ u' I (lam k) t ω, ι v⟫_ℝ) atTop
      (𝓝 (⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η' r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ))) ∧
    (∀ t ≤ T, Tendsto (fun k ↦ ‖smoothState ι X₀ u' I (lam k) t ω‖ ^ 2) atTop
      (𝓝 (‖X₀ ω‖ ^ 2 + 2 * (∫ s in Icc (0 : ℝ) t, η' s.toNNReal ω (u' s.toNNReal ω)) +
        2 * M_lim t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2))) ∧
    (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun k ↦ smoothState ι X₀ u' I (lam k) s.toNNReal ω) atTop
        (𝓝 (ι (u' s.toNNReal ω))))}
  let N : Set Ω := toMeasurable P Ω₁ᶜ
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P Ω₁ᶜ
  have hPN : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hΩ₁
  have hN_F0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hPN
  have hpath : ∀ ω ∉ N,
      ∃ Xω : ℝ≥0 → H,
        (∀ t ≤ T, Tendsto (fun k ↦ smoothState ι X₀ u' I (lam k) t ω) atTop (𝓝 (Xω t))) ∧
        ContinuousOn Xω (Iic T) ∧
        (∀ t ≤ T, ∀ v : V, ⟪Xω t, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ r in Icc (0 : ℝ) t, η' r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ) ∧
        (∀ t ≤ T, ‖Xω t‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ r in Icc (0 : ℝ) t, η' r.toNNReal ω (u' r.toNNReal ω)) +
          2 * M_lim t ω + ∫ r in Icc (0 : ℝ) t, (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
        (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), Xω s.toNNReal = ι (u' s.toNNReal ω)) := by
    intro ω hωN
    have hω : ω ∈ Ω₁ := by
      by_contra hnot; exact hωN (subset_toMeasurable P Ω₁ᶜ hnot)
    rcases hω with ⟨hM_c, _, hZ_i, hηu_i, hXk_bdd, hXk_weak, hXk_norm, hXk_ae⟩
    have hη'_int1 : IntegrableOn (fun s : ℝ ↦ η' s.toNNReal ω) (Icc (0 : ℝ) T) :=
      integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη'_prog ω)
        (hη'_all ω)
    let Φω : ℝ≥0 → ℝ := fun t ↦ ‖X₀ ω‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t, η' s.toNNReal ω (u' s.toNNReal ω)) +
      2 * M_lim t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2
    have hΦ_cont : ContinuousOn Φω (Iic T) := by
      have h1 : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t,
          η' s.toNNReal ω (u' s.toNNReal ω)) (Iic T) := by
        have hInt1 : IntervalIntegrable (fun s : ℝ ↦ η' s.toNNReal ω (u' s.toNNReal ω))
            volume (0 : ℝ) (T : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]; exact hηu_i
        have hprim := intervalIntegral.continuousOn_primitive_interval' hInt1 left_mem_uIcc
        rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
        exact (hprim.comp NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) ↦
          ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ by
          dsimp only [Function.comp_apply]
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
      have h2 : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t,
          (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Iic T) := by
        have hInt2 : IntervalIntegrable (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            volume (0 : ℝ) (T : ℝ) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]; exact hZ_i
        have hprim := intervalIntegral.continuousOn_primitive_interval' hInt2 left_mem_uIcc
        rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
        exact (hprim.comp NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) ↦
          ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ by
          dsimp only [Function.comp_apply]
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
      exact (((continuousOn_const (c := ‖X₀ ω‖ ^ 2)).add (h1.const_mul 2)).add
        (hM_c.const_mul 2)).add h2
    exact variational_ito_pathwise (x₀ := X₀ ω) (u := fun t ↦ u' t ω) (η := fun t ↦ η' t ω)
      (I := fun t ↦ I t ω) (Φ := Φω) (X_k := fun k t ↦ smoothState ι X₀ u' I (lam k) t ω)
      hι_dense hT_real hp (hu'_all ω) (hη'_all ω) hη'_int1
      (hI.hasContinuousSupMoment.continuousOn_path ω) hΦ_cont hXk_bdd hXk_weak hXk_norm hXk_ae
  let X_mod : ℝ≥0 → Ω → H := fun t ω ↦
    if ω ∈ N then 0 else limUnder atTop (fun k ↦ smoothState ι X₀ u' I (lam k) t ω)
  have hX_mod_eq {ω : Ω} (hωN : ω ∉ N) {t : ℝ≥0} (ht : t ≤ T) :
      X_mod t ω = (hpath ω hωN).choose t := by
    dsimp only [X_mod]; simp only [hωN, ↓reduceIte]
    exact ((hpath ω hωN).choose_spec.1 t ht).limUnder_eq
  have hX_mod_lim {ω : Ω} (hωN : ω ∉ N) {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun k ↦ smoothState ι X₀ u' I (lam k) t ω) atTop (𝓝 (X_mod t ω)) := by
    rw [hX_mod_eq hωN ht]; exact (hpath ω hωN).choose_spec.1 t ht
  have hX_mod_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X_mod t) := by
    intro t ht
    have hNt : MeasurableSet[ℱ t] N := ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hN_F0
    refine stronglyMeasurable_of_tendsto atTop (f := fun k ω ↦
        if ω ∈ N then (0 : H) else smoothState ι X₀ u' I (lam k) t ω)
      (fun k ↦ StronglyMeasurable.ite hNt stronglyMeasurable_const
        ((hX_sup k).stronglyAdapted ht)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hωN : ω ∈ N
    · simp only [hωN, ↓reduceIte, X_mod]; exact tendsto_const_nhds
    · simp only [hωN, ↓reduceIte]; exact hX_mod_lim hωN ht
  have hX_mod_cont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X_mod t ω) (Iic T) := by
    intro ω
    by_cases hωN : ω ∈ N
    · exact (continuousOn_const (c := (0 : H))).congr fun t _ ↦ by
        dsimp only [X_mod]; simp only [hωN, ↓reduceIte]
    · exact (hpath ω hωN).choose_spec.2.1.congr fun t ht ↦ hX_mod_eq hωN ht
  have hX_mod_sup_lp : MemLp (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) 2 P := by
    have hmeas_S : Measurable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) :=
      measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ (hX_mod_adapt t ht).mono (ℱ.le t)) hX_mod_cont
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmeas_S.aestronglyMeasurable, ENNReal.toReal_ofNat]
    have hfin : ∫⁻ ω, ‖sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal C_unif := by
      have hpt : ∀ ω, ‖sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)‖ₑ ^ (2 : ℝ) ≤
          liminf (fun k ↦ ENNReal.ofReal
            ((sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u' I (lam k) t ω‖) '' Iic T)) ^ 2)) atTop := by
        intro ω
        have heq_l : ‖sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)‖ₑ ^ (2 : ℝ) =
            ENNReal.ofReal ((sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T)) ^ 2) := by
          rw [Real.eNorm_eq_ofReal (sSup_norm_image_Iic_nonneg' _), ENNReal.rpow_two,
            ENNReal.ofReal_pow (sSup_norm_image_Iic_nonneg' _)]
        rw [heq_l]
        by_cases hωN : ω ∈ N
        · have h0 : sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T) = 0 := by
            have himg : (fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T = {0} := by
              ext r
              simp only [mem_image, mem_Iic, mem_singleton_iff, X_mod, hωN, ↓reduceIte, norm_zero]
              exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, zero_le, h.symm⟩⟩
            rw [himg, csSup_singleton]
          rw [h0]; simp
        · have hcomp : IsCompact (Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
          obtain ⟨tstar, htstar, hmax⟩ := hcomp.exists_isMaxOn (nonempty_Iic (a := T))
            (hX_mod_cont ω).norm
          have hsup_eq : sSup ((fun t : ℝ≥0 ↦ ‖X_mod t ω‖) '' Iic T) = ‖X_mod tstar ω‖ := by
            refine le_antisymm (csSup_le ((nonempty_Iic (a := T)).image _) ?_)
              (norm_le_sSup_image_Iic htstar (hX_mod_cont ω))
            rintro _ ⟨t, ht, rfl⟩; exact hmax ht
          rw [hsup_eq]
          have hlim_en : Tendsto (fun k ↦
              ENNReal.ofReal (‖smoothState ι X₀ u' I (lam k) tstar ω‖ ^ 2))
              atTop (𝓝 (ENNReal.ofReal (‖X_mod tstar ω‖ ^ 2))) :=
            ENNReal.continuous_ofReal.continuousAt.tendsto.comp
              (((continuous_norm.pow 2).tendsto _).comp (hX_mod_lim hωN htstar))
          rw [← hlim_en.liminf_eq]
          refine liminf_le_liminf (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ?_)
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_le_sSup_image_Iic htstar ((hX_sup k).continuousOn_path ω)) 2
      have hfatou := lintegral_liminf_le' (u := atTop) (f := fun k ω ↦ ENNReal.ofReal
          ((sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u' I (lam k) t ω‖) '' Iic T)) ^ 2))
        (fun k ↦ ENNReal.measurable_ofReal.comp_aemeasurable
          (((hX_sup k).memLp_sSup_norm.aestronglyMeasurable.aemeasurable).pow_const 2))
      have hterm_le (k : ℕ) : ∫⁻ ω, ENNReal.ofReal
          ((sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u' I (lam k) t ω‖) '' Iic T)) ^ 2) ∂P ≤
          ENNReal.ofReal C_unif := by
        have hint_k : Integrable (fun ω ↦
            (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u' I (lam k) t ω‖) '' Iic T)) ^ 2) P :=
          (hX_sup k).memLp_sSup_norm.integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hX_bd k)
      exact (lintegral_mono hpt).trans (hfatou.trans (liminf_le_of_le (by isBoundedDefault)
        (fun b hb ↦ by
          obtain ⟨k, hk⟩ := hb.exists
          exact hk.trans (hterm_le k))))
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top).ne
  have hX_mod_sup : HasContinuousSupMoment ℱ P T 2 X_mod :=
    ⟨hX_mod_adapt, hX_mod_cont, hX_mod_sup_lp⟩
  obtain ⟨M', hM'⟩ := hβ.exists_isCylindricalInnerIntegral e T hX_mod_sup hI.isStronglyProgressiveOn
    (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hNc : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hPN
  have herr_mod (k : ℕ) : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖smoothState ι X₀ u' I (lam k) s.toNNReal ω - X_mod s.toNNReal ω‖ ^ 2) ∂P ≤
      (1 / 2 : ℝ) ^ k := by
    have hD_eq : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖smoothState ι X₀ u' I (lam k) s.toNNReal ω - X_mod s.toNNReal ω‖ ^ 2) ∂P =
        ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖smoothState ι X₀ u' I (lam k) s.toNNReal ω - ι (u' s.toNNReal ω)‖ ^ 2) ∂P := by
      refine integral_congr_ae (hNc.mono fun ω hωN ↦ setIntegral_congr_ae measurableSet_Icc ?_)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (hpath ω hωN).choose_spec.2.2.2.2] with s hs hs_mem
      rw [hX_mod_eq hωN (Real.toNNReal_le_iff_le_coe.mpr hs_mem.2), hs hs_mem]
    rw [hD_eq]; exact (herr_bd k).le
  have hM'_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, M_lim t ω = M' t ω :=
    variational_ito_M_lim_eq hβ e hC_nn hX_sup hX_bd hX_mod_sup hM_seq hM' herr_mod
      (hΩ₁.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have hX_ae_prod : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
      X_mod q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2) := by
    let clamp : ℝ × Ω → Set.Iic T × Ω := fun q ↦
      (⟨min q.1.toNNReal T, min_le_right _ _⟩, q.2)
    have hclamp_meas : Measurable clamp :=
      (((measurable_real_toNNReal.comp measurable_fst).min measurable_const).subtype_mk).prodMk
        measurable_snd
    have hf1 : StronglyMeasurable (fun q : ℝ × Ω ↦ X_mod (min q.1.toNNReal T) q.2) :=
      ((hX_mod_sup.isStronglyProgressiveOn T le_rfl).mono
        (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).comp_measurable hclamp_meas
    have hf2 : StronglyMeasurable (fun q : ℝ × Ω ↦ ι (u (min q.1.toNNReal T) q.2)) :=
      (ι.continuous.comp_stronglyMeasurable
        ((hu_prog T le_rfl).mono
          (MeasurableSpace.prod_mono le_rfl (ℱ.le T)))).comp_measurable hclamp_meas
    let S_eq : Set (ℝ × Ω) := {q | X_mod (min q.1.toNNReal T) q.2 = ι (u (min q.1.toNNReal T) q.2)}
    have hS_meas : MeasurableSet S_eq := by
      have hsub : StronglyMeasurable (fun q : ℝ × Ω ↦
          X_mod (min q.1.toNNReal T) q.2 - ι (u (min q.1.toNNReal T) q.2)) := hf1.sub hf2
      have heq : S_eq = (fun q : ℝ × Ω ↦
          ‖X_mod (min q.1.toNNReal T) q.2 - ι (u (min q.1.toNNReal T) q.2)‖) ⁻¹' {0} := by
        ext q; simp [S_eq, sub_eq_zero]
      rw [heq]; exact hsub.norm.measurable (measurableSet_singleton 0)
    have hS_ae : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P, q ∈ S_eq := by
      rw [ae_iff]
      change ((volume.restrict (Icc (0 : ℝ) T)).prod P) S_eqᶜ = 0
      rw [Measure.prod_apply_symm hS_meas.compl]
      have hzero : (fun ω ↦ (volume.restrict (Icc (0 : ℝ) T))
          ((fun x ↦ (x, ω)) ⁻¹' S_eqᶜ)) =ᵐ[P] 0 := by
        filter_upwards [hNc, hae_eq'] with ω hωN hEq
        have hae_s : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), (s, ω) ∈ S_eq := by
          filter_upwards [(hpath ω hωN).choose_spec.2.2.2.2,
            ae_restrict_mem measurableSet_Icc] with s hs hs_mem
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs_mem.2
          simp only [S_eq, mem_ofPred_eq, min_eq_left hsT]
          rw [hX_mod_eq hωN hsT, hs, (hEq s.toNNReal).1]
        exact ae_iff.mp hae_s
      rw [lintegral_congr_ae hzero]; simp
    have hIcc_ae : ∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
        q.1 ∈ Icc (0 : ℝ) T := by
      have h1 : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), s ∈ Icc (0 : ℝ) T :=
        ae_restrict_mem measurableSet_Icc
      exact Measure.quasiMeasurePreserving_fst.ae h1
    filter_upwards [hS_ae, hIcc_ae] with q hq hqI
    have hqT : q.1.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hqI.2
    simpa only [S_eq, mem_ofPred_eq, min_eq_left hqT] using hq
  have hito_mod : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖X_mod t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
      2 * (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω (u r.toNNReal ω)) +
      2 * M' t ω + ∫ r in Icc (0 : ℝ) t, (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    filter_upwards [hNc, hae_eq', hM'_eq] with ω hωN hEq hMω t ht
    rw [hX_mod_eq hωN ht, (hpath ω hωN).choose_spec.2.2.2.1 t ht, hMω t ht]
    have h1 : (∫ r in Icc (0 : ℝ) t, η' r.toNNReal ω (u' r.toNNReal ω)) =
        ∫ r in Icc (0 : ℝ) t, η r.toNNReal ω (u r.toNNReal ω) :=
      setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by
        rw [(hEq r.toNNReal).1, (hEq r.toNNReal).2]
    rw [h1]
  refine ⟨X_mod, M', hX_mod_sup, hX_ae_prod, hM', fun v ↦ ?_, hito_mod, fun K ↦
    variational_ito_exp_identity hβ hp hX₀_lp hu_prog hu_ae hu_int hη_prog hη_ae hη_int
      hM' hito_mod K⟩
  filter_upwards [hNc, hae_eq'] with ω hωN hEq t ht
  rw [hX_mod_eq hωN ht, (hpath ω hωN).choose_spec.2.2.1 t ht v]
  have h1 : (∫ r in Icc (0 : ℝ) t, η' r.toNNReal ω v) = ∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v :=
    setIntegral_congr_fun measurableSet_Icc fun r _ ↦ by rw [(hEq r.toNNReal).2]
  rw [h1]

end StepG

end ProbabilityTheory
