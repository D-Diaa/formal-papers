module

public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedNonuniform

/-!
# Dynamical Subspaces, Nonuniform Dichotomy Spectral Decomposition, and Product Spectra

Dynamical stable/unstable subspaces, resolvent projection uniqueness and local constancy,
compact-interval spectral decomposition in finite dimensions, and direct-product spectral
calculus for two-sided nonuniform $\mu$-dichotomies of invertible whole-line evolution families.

## Main declarations

- `Dynamics.nonuniformStableSubspace`, `Dynamics.nonuniformUnstableSubspace`,
  `Dynamics.nonuniformStableSubspace_mono`, `Dynamics.nonuniformUnstableSubspace_anti`,
  `Dynamics.nonuniformStableSubspace_eq_range_proj`,
  `Dynamics.nonuniformUnstableSubspace_eq_ker_proj`,
  `Dynamics.twoSidedDichotomyProj_eq_of_dichotomy`, `Dynamics.nonuniformResolventProj`,
  `Dynamics.nonuniformResolventProj_spec`, `Dynamics.nonuniformResolventProj_eq_of_dichotomy`,
  `Dynamics.HasTwoSidedMuDichotomyWith.shifted_of_abs_sub_lt`,
  `Dynamics.isOpen_twoSidedNonuniformResolvent`, `Dynamics.isClosed_twoSidedNonuniformSpectrum`,
  `Dynamics.hasTwoSidedMuDichotomyWith_id_of_gt`, `Dynamics.hasTwoSidedMuDichotomyWith_zero_of_lt`,
  `Dynamics.twoSidedNonuniformSpectrum_subset_Icc`, `Dynamics.isCompact_twoSidedNonuniformSpectrum`,
  `Dynamics.nonuniformResolventProj_eq_of_Icc_subset_resolvent`,
  `Dynamics.nonuniformResolventProj_eq_zero_of_Iic_subset_resolvent`,
  `Dynamics.nonuniformResolventProj_eq_id_of_Ici_subset_resolvent`,
  `Dynamics.nonuniformResolventProj_eq_zero_of_lt_first`,
  `Dynamics.nonuniformResolventProj_eq_id_of_last_lt`, `Dynamics.nonuniformStableFinrank`,
  `Dynamics.monotone_nonuniformStableFinrank`,
  `Dynamics.Icc_subset_twoSidedNonuniformResolvent_of_finrank_eq`,
  `Dynamics.exists_twoSidedNonuniformSpectrum_decomposition`,
  `Dynamics.nonuniformResolventProj_ne_zero_and_ne_id_on_bounded_gap`.
- `Dynamics.prodEvol`, `Dynamics.IsInvertibleWholeLineEvol.prodEvol`,
  `Dynamics.shiftedEvol_prodEvol`, `Dynamics.HasTwoSidedMuDichotomyWith.prodEvol`,
  `Dynamics.hasTwoSidedMuDichotomy_prodEvol_of_compatible`,
  `Dynamics.hasTwoSidedMuDichotomy_prodEvol_of_eq_nonunif`,
  `Dynamics.HasTwoSidedMuDichotomyWith.of_prodEvol`,
  `Dynamics.twoSidedNonuniformSpectrum_union_subset_prodEvol`,
  `Dynamics.twoSidedUniformSpectrum_prodEvol`,
  `Dynamics.exists_strict_subset_twoSidedNonuniformSpectrum_prodEvol`,
  `Dynamics.twoSidedNonuniformSpectrum_expContractionEvol`.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Dynamics

section SpectralDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-bounded subspace $S_{\mu,\gamma}(s)$. -/
noncomputable def nonuniformStableSubspace (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ s : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦
    by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg c)⟩

lemma nonuniformStableSubspace_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ s : ℝ) :
    (nonuniformStableSubspace Φ μ γ s : Set E) =
      {v : E | ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C} := rfl

lemma mem_nonuniformStableSubspace_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ s : ℝ} {v : E} : v ∈ nonuniformStableSubspace Φ μ γ s ↔
      ∃ C : ℝ, ∀ t : ℝ, s ≤ t → ‖shiftedEvol Φ μ γ t s v‖ ≤ C := Iff.rfl

/-- Monotonicity of $S_{\mu,\gamma}(s)$ in $\gamma$ for any two-sided growth rate $\mu$. -/
theorem nonuniformStableSubspace_mono (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (s : ℝ) :
    nonuniformStableSubspace Φ μ γ₁ s ≤ nonuniformStableSubspace Φ μ γ₂ s := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun t hst ↦ ?_⟩
  rw [shiftedEvol_eq_smul Φ hμ γ₂ γ₁ t s, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (div_pos (hμ.pos t) (hμ.pos s)).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
    ((_root_.one_le_div (hμ.pos s)).mpr (hμ.strictMono.monotone hst))
    (sub_nonpos.mpr hle))).trans (hC t hst)

/-- Backward-bounded subspace $U_{\mu,\gamma}(s)$. -/
noncomputable def nonuniformUnstableSubspace (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ s : ℝ) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦
    by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * C, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC t ht) (abs_nonneg c)⟩

lemma nonuniformUnstableSubspace_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ s : ℝ) :
    (nonuniformUnstableSubspace Φ μ γ s : Set E) =
      {v : E | ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C} := rfl

lemma mem_nonuniformUnstableSubspace_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    {γ s : ℝ} {v : E} : v ∈ nonuniformUnstableSubspace Φ μ γ s ↔
      ∃ C : ℝ, ∀ t : ℝ, t ≤ s → ‖shiftedEvol Φ μ γ t s v‖ ≤ C := Iff.rfl

/-- Antitonicity of $U_{\mu,\gamma}(s)$ in $\gamma$ for any two-sided growth rate $\mu$. -/
theorem nonuniformUnstableSubspace_anti (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (s : ℝ) :
    nonuniformUnstableSubspace Φ μ γ₂ s ≤ nonuniformUnstableSubspace Φ μ γ₁ s := by
  rintro v ⟨C, hC⟩; refine ⟨C, fun t hts ↦ ?_⟩
  rw [shiftedEvol_eq_smul Φ hμ γ₁ γ₂ t s, smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (div_pos (hμ.pos t) (hμ.pos s)).le _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one
    (div_pos (hμ.pos t) (hμ.pos s)).le ((_root_.div_le_one (hμ.pos s)).mpr
    (hμ.strictMono.monotone hts)) (sub_nonneg.mpr hle))).trans (hC t hts)

private lemma nonuniformStableSubspace_map {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (γ t s : ℝ) :
    Submodule.map (Φ t s : E →ₗ[ℝ] E) (nonuniformStableSubspace Φ μ γ s) =
      nonuniformStableSubspace Φ μ γ t := by
  have hsub : ∀ u w : ℝ, Submodule.map (Φ u w : E →ₗ[ℝ] E)
      (nonuniformStableSubspace Φ μ γ w) ≤ nonuniformStableSubspace Φ μ γ u := by
    rintro u w _ ⟨v, ⟨C, hC⟩, rfl⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc u w) (hΦ.continuous w v).continuousOn
    set c := (μ w / μ u) ^ (-γ); set r₀ := μ (min u w) / μ w
    have hc : 0 ≤ c := Real.rpow_nonneg (div_pos (hμ.pos w) (hμ.pos u)).le _
    have hr₀ : 0 < r₀ := div_pos (hμ.pos _) (hμ.pos w)
    refine ⟨c * max C (max 1 (r₀ ^ (-γ)) * max 0 M), fun τ hτ ↦ ?_⟩
    have hrel : shiftedEvol Φ μ γ τ u (Φ u w v) = c • shiftedEvol Φ μ γ τ w v := by
      simp only [c, shiftedEvol_apply, hΦ.comp_apply τ u w v, smul_smul]
      rw [show μ τ / μ u = (μ w / μ u) * (μ τ / μ w) by
          field_simp [(hμ.pos w).ne', (hμ.pos u).ne'],
        Real.mul_rpow (div_pos (hμ.pos w) (hμ.pos u)).le (div_pos (hμ.pos τ) (hμ.pos w)).le]
    rw [ContinuousLinearMap.coe_coe, hrel, norm_smul, Real.norm_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((le_or_gt w τ).elim (fun h ↦ (hC τ h).trans
      (le_max_left _ _)) fun hτw ↦ ?_) hc
    have hle₀ : r₀ ≤ μ τ / μ w := div_le_div_of_nonneg_right
      (hμ.strictMono.monotone ((min_le_left u w).trans hτ)) (hμ.pos w).le
    have hr : (μ τ / μ w) ^ (-γ) ≤ max 1 (r₀ ^ (-γ)) := (le_or_gt 0 (-γ)).elim
      (fun hp ↦ (Real.rpow_le_one (hr₀.trans_le hle₀).le ((_root_.div_le_one (hμ.pos w)).mpr
        (hμ.strictMono.monotone hτw.le)) hp).trans (le_max_left _ _))
      (fun hp ↦ (Real.rpow_le_rpow_of_nonpos hr₀ hle₀ hp.le).trans (le_max_right _ _))
    rw [shiftedEvol_apply, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (div_pos (hμ.pos τ) (hμ.pos w)).le _)]
    exact (mul_le_mul hr ((hM τ ⟨hτ, hτw.le⟩).trans (le_max_right 0 M)) (norm_nonneg _)
      (le_max_of_le_left zero_le_one)).trans (le_max_right _ _)
  exact le_antisymm (hsub t s)
    fun v hv ↦ ⟨Φ s t v, hsub s t ⟨v, hv, rfl⟩, hΦ.comp_symm_apply t s v⟩

private lemma idempotent_apply_self {P : E →L[ℝ] E} (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x := DFunLike.congr_fun hP.eq x

private lemma eq_of_isIdempotentElem_range_ker {P₁ P₂ : E →L[ℝ] E}
    (h₁ : IsIdempotentElem P₁) (h₂ : IsIdempotentElem P₂)
    (hr : LinearMap.range (P₁ : E →ₗ[ℝ] E) = LinearMap.range (P₂ : E →ₗ[ℝ] E))
    (hk : LinearMap.ker (P₁ : E →ₗ[ℝ] E) = LinearMap.ker (P₂ : E →ₗ[ℝ] E)) : P₁ = P₂ := by
  ext x; obtain ⟨y, hy⟩ : P₁ x ∈ LinearMap.range (P₂ : E →ₗ[ℝ] E) := hr ▸ ⟨x, rfl⟩
  change P₂ y = P₁ x at hy
  have h0 : P₂ (x - P₁ x) = 0 := by
    change x - P₁ x ∈ LinearMap.ker (P₂ : E →ₗ[ℝ] E); rw [← hk]
    change P₁ (x - P₁ x) = 0; simp [idempotent_apply_self h₁ x]
  rw [map_sub, ← hy, idempotent_apply_self h₂ y, hy, sub_eq_zero] at h0; exact h0.symm

private lemma rpow_mul_growthWeight_eq {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    (p q s t : ℝ) : (μ s / μ t) ^ p * growthWeight μ q t =
      μ s ^ p * Real.exp (Real.log (μ t) * (Real.sign t * q - p)) := by
  rw [growthWeight_def, Real.div_rpow (hμ.pos s).le (hμ.pos t).le, div_eq_mul_inv,
    ← Real.rpow_neg (hμ.pos t).le, mul_assoc, ← Real.rpow_add (hμ.pos t),
    Real.rpow_def_of_pos (hμ.pos t)]; congr 2; ring

/-- Dynamical characterization $S_{\mu,\gamma}(s) = \mathrm{range}\, P(s)$. -/
theorem nonuniformStableSubspace_eq_range_proj {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {γ K α β θ ν : ℝ}
    (hd : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β θ ν) (s : ℝ) :
    nonuniformStableSubspace Φ μ γ s = LinearMap.range (P s : E →ₗ[ℝ] E) := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, hα, -, -, -, -, hdom₂, hidem, hcomm, hfwd, hbwd⟩
  ext v; simp only [mem_nonuniformStableSubspace_iff, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨v, (sub_eq_zero.mp ?_).symm⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hbw : ∀ t > max s 0, ‖(ContinuousLinearMap.id ℝ E - P s) v‖ ≤
        (K * μ s ^ β) * Real.exp (Real.log (μ t) * (-(β - ν))) * max 0 C := fun t ht ↦ by
      have hst : s ≤ t := ((le_max_left s 0).trans_lt ht).le
      have hcw : ((shiftedEvol Φ μ γ s t).comp (ContinuousLinearMap.id ℝ E - P t))
          (shiftedEvol Φ μ γ t s v) = (ContinuousLinearMap.id ℝ E - P s) v := by
        have hc := DFunLike.congr_fun (hcomm t s) v
        simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply] at hc ⊢
        rw [hc, ← map_sub (shiftedEvol Φ μ γ t s), shiftedEvol_comp_symm_apply hΦ hμ γ s t]
      have hb := hbwd s t hst
      rw [mul_assoc K, rpow_mul_growthWeight_eq hμ β ν s t,
        Real.sign_of_pos ((le_max_right s 0).trans_lt ht), ← mul_assoc] at hb
      rw [← hcw]; refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_
        ((hC t hst).trans (le_max_right 0 C)) (norm_nonneg _) (mul_nonneg (mul_nonneg
        (by linarith) (Real.rpow_nonneg (hμ.pos s).le _)) (Real.exp_nonneg _)))
      simpa [sub_eq_add_neg, neg_add_rev, add_comm] using hb
    exact norm_le_zero_iff.mp (ge_of_tendsto (by
      simpa using ((Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg
        (neg_lt_zero.mpr hdom₂) (Real.tendsto_log_atTop.comp hμ.tendsto_atTop))).const_mul
        (K * μ s ^ β)).mul_const (max 0 C)) ((eventually_gt_atTop (max s 0)).mono hbw))
  · subst hx; refine ⟨K * growthWeight μ θ s * ‖P s x‖, fun t hst ↦ ?_⟩
    have h1 : ‖shiftedEvol Φ μ γ t s (P s x)‖ ≤
        (K * (μ t / μ s) ^ α * growthWeight μ θ s) * ‖P s x‖ := by
      rw [show shiftedEvol Φ μ γ t s (P s x) = ((shiftedEvol Φ μ γ t s).comp (P s)) (P s x) by
        simp [idempotent_apply_self (hidem s) x]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hfwd t s hst) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos ((_root_.one_le_div (hμ.pos s)).mpr
        (hμ.strictMono.monotone hst)) hα.le)) (growthWeight_pos hμ θ s).le) (norm_nonneg _))

/-- Dynamical characterization $U_{\mu,\gamma}(s) = \ker P(s)$. -/
theorem nonuniformUnstableSubspace_eq_ker_proj {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {γ K α β θ ν : ℝ}
    (hd : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β θ ν) (s : ℝ) :
    nonuniformUnstableSubspace Φ μ γ s = LinearMap.ker (P s : E →ₗ[ℝ] E) := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, -, hβ, -, -, hdom₁, -, hidem, hcomm, hfwd, hbwd⟩
  ext v; simp only [mem_nonuniformUnstableSubspace_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hPv ↦ ⟨K * growthWeight μ ν s * ‖v‖, fun t hts ↦ ?_⟩⟩
  · have hbp : ∀ t < min s 0, ‖P s v‖ ≤
        (K * μ s ^ α) * Real.exp (Real.log (μ t) * (-(α + θ))) * max 0 C := fun t ht ↦ by
      have hts : t ≤ s := (ht.trans_le (min_le_left s 0)).le
      have hcz : ((shiftedEvol Φ μ γ s t).comp (P t)) (shiftedEvol Φ μ γ t s v) = P s v := by
        have hc := DFunLike.congr_fun (hcomm t s) v
        simp only [ContinuousLinearMap.comp_apply] at hc ⊢
        rw [hc]; exact shiftedEvol_comp_symm_apply hΦ hμ γ s t (P s v)
      have hf := hfwd s t hts
      rw [mul_assoc K, rpow_mul_growthWeight_eq hμ α θ s t,
        Real.sign_of_neg (ht.trans_le (min_le_right s 0)), ← mul_assoc] at hf
      rw [← hcz]; refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_
        ((hC t hts).trans (le_max_right 0 C)) (norm_nonneg _) (mul_nonneg (mul_nonneg
        (by linarith) (Real.rpow_nonneg (hμ.pos s).le _)) (Real.exp_nonneg _)))
      convert hf using 3; ring
    have hlog := Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hμ.tendsto_atBot
        (Eventually.of_forall hμ.pos))
    exact norm_le_zero_iff.mp (ge_of_tendsto (by
      simpa using ((Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const
        (neg_pos.mpr hdom₁) hlog)).const_mul (K * μ s ^ α)).mul_const (max 0 C))
      ((eventually_lt_atBot (min s 0)).mono hbp))
  · have h1 : ‖shiftedEvol Φ μ γ t s v‖ ≤ (K * (μ t / μ s) ^ β * growthWeight μ ν s) * ‖v‖ := by
      rw [show shiftedEvol Φ μ γ t s v =
        ((shiftedEvol Φ μ γ t s).comp (ContinuousLinearMap.id ℝ E - P s)) v by simp [hPv]]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbwd t s hts) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      (by linarith) (Real.rpow_le_one (div_pos (hμ.pos t) (hμ.pos s)).le
        ((_root_.div_le_one (hμ.pos s)).mpr (hμ.strictMono.monotone hts)) hβ.le))
      (growthWeight_pos hμ ν s).le) (norm_nonneg _))

/-- Uniqueness of the invariant projection family witnessing `HasTwoSidedMuDichotomyWith`. -/
theorem twoSidedDichotomyProj_eq_of_dichotomy {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {P₁ P₂ : ℝ → E →L[ℝ] E} {γ K₁ α₁ β₁ θ₁ ν₁ K₂ α₂ β₂ θ₂ ν₂ : ℝ}
    (h₁ : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P₁ μ K₁ α₁ β₁ θ₁ ν₁)
    (h₂ : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P₂ μ K₂ α₂ β₂ θ₂ ν₂) : P₁ = P₂ :=
  funext fun s ↦ eq_of_isIdempotentElem_range_ker
    ((hasTwoSidedMuDichotomyWith_iff.mp h₁).2.2.2.2.2.2.2.1 s)
    ((hasTwoSidedMuDichotomyWith_iff.mp h₂).2.2.2.2.2.2.2.1 s)
    (by rw [← nonuniformStableSubspace_eq_range_proj hΦ hμ h₁ s,
      nonuniformStableSubspace_eq_range_proj hΦ hμ h₂ s])
    (by rw [← nonuniformUnstableSubspace_eq_ker_proj hΦ hμ h₁ s,
      nonuniformUnstableSubspace_eq_ker_proj hΦ hμ h₂ s])

/-- Canonical two-sided nonuniform resolvent projection family $P_{\gamma}$. -/
noncomputable def nonuniformResolventProj (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ : ℝ) : ℝ → E →L[ℝ] E := by
  classical
  exact if h : γ ∈ twoSidedNonuniformResolvent Φ μ then
    (hasTwoSidedMuDichotomy_iff.mp (mem_twoSidedNonuniformResolvent_iff.mp h)).choose else 0

lemma nonuniformResolventProj_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ : ℝ) :
    nonuniformResolventProj Φ μ γ = by
      classical
      exact if h : γ ∈ twoSidedNonuniformResolvent Φ μ then
        (hasTwoSidedMuDichotomy_iff.mp (mem_twoSidedNonuniformResolvent_iff.mp h)).choose
      else 0 := rfl

@[simp, grind =]
lemma nonuniformResolventProj_of_not_mem {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : ℝ}
    (hγ : γ ∉ twoSidedNonuniformResolvent Φ μ) : nonuniformResolventProj Φ μ γ = 0 := by
  rw [nonuniformResolventProj_def]; split_ifs; rfl

/-- `nonuniformResolventProj Φ μ γ` witnesses `HasTwoSidedMuDichotomyWith` on
$\rho_{\mathrm{NU},\mu}(\Phi)$. -/
theorem nonuniformResolventProj_spec {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : ℝ}
    (hγ : γ ∈ twoSidedNonuniformResolvent Φ μ) :
    ∃ K α β θ ν : ℝ, HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ)
      (nonuniformResolventProj Φ μ γ) μ K α β θ ν := by
  have h := hasTwoSidedMuDichotomy_iff.mp (mem_twoSidedNonuniformResolvent_iff.mp hγ)
  have heq : nonuniformResolventProj Φ μ γ = h.choose := by
    rw [nonuniformResolventProj_def]; split_ifs; rfl
  rw [heq]; exact h.choose_spec

/-- Any dichotomy projection for $\Phi_{\gamma,\mu}$ coincides with `nonuniformResolventProj`. -/
theorem nonuniformResolventProj_eq_of_dichotomy {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {P : ℝ → E →L[ℝ] E} {γ K α β θ ν : ℝ}
    (hd : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P μ K α β θ ν) :
    nonuniformResolventProj Φ μ γ = P :=
  let ⟨_, _, _, _, _, hd'⟩ := nonuniformResolventProj_spec
    (mem_twoSidedNonuniformResolvent_iff.mpr ⟨P, K, α, β, θ, ν, hd⟩)
  twoSidedDichotomyProj_eq_of_dichotomy hΦ hμ hd' hd

private lemma norm_shifted_comp_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {γ₀ γ K p q t s : ℝ} {Q : E →L[ℝ] E}
    (hb : ‖(shiftedEvol Φ μ γ₀ t s).comp Q‖ ≤ K * (μ t / μ s) ^ p * growthWeight μ q s) :
    ‖(shiftedEvol Φ μ γ t s).comp Q‖ ≤
      K * (μ t / μ s) ^ (p + γ₀ - γ) * growthWeight μ q s := by
  have hpos := div_pos (hμ.pos t) (hμ.pos s)
  rw [shiftedEvol_eq_smul Φ hμ γ γ₀ t s, ContinuousLinearMap.smul_comp, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hpos.le _)).trans_eq ?_
  rw [show (μ t / μ s) ^ (γ₀ - γ) * (K * (μ t / μ s) ^ p * growthWeight μ q s) =
    K * ((μ t / μ s) ^ p * (μ t / μ s) ^ (γ₀ - γ)) * growthWeight μ q s by ring,
    ← Real.rpow_add hpos, add_sub_assoc]

/-- Persistence of `HasTwoSidedMuDichotomyWith` under small spectral perturbations. -/
theorem HasTwoSidedMuDichotomyWith.shifted_of_abs_sub_lt {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ₀ γ K α β θ ν : ℝ}
    (hd : HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ₀) P μ K α β θ ν)
    (hμ : IsTwoSidedGrowthRate μ) (hdist : |γ - γ₀| < min (-(α + θ)) (β - ν)) :
    HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) P μ K (α + γ₀ - γ) (β + γ₀ - γ) θ ν := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, -, -, hθ, hν, -, -, hidem, hcomm, hfwd, hbwd⟩
  have hd₁ := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
  have hd₂ := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
  exact hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK, by linarith, by linarith, hθ, hν, by linarith,
    by linarith, hidem, fun t s ↦ by rw [shiftedEvol_eq_smul Φ hμ γ γ₀ t s,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm t s],
    fun t s hst ↦ norm_shifted_comp_le hμ (hfwd t s hst),
    fun t s hts ↦ norm_shifted_comp_le hμ (hbwd t s hts)⟩

/-- $\rho_{\mathrm{NU},\mu}(\Phi)$ is open in $\mathbb{R}$. -/
theorem isOpen_twoSidedNonuniformResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) : IsOpen (twoSidedNonuniformResolvent Φ μ) :=
  Metric.isOpen_iff.mpr fun γ₀ hγ₀ ↦ by
    obtain ⟨P, K, α, β, θ, ν, hd⟩ :=
      hasTwoSidedMuDichotomy_iff.mp (mem_twoSidedNonuniformResolvent_iff.mp hγ₀)
    have u := hasTwoSidedMuDichotomyWith_iff.mp hd
    exact ⟨min (-(α + θ)) (β - ν), lt_min (neg_pos.mpr u.2.2.2.2.2.1) u.2.2.2.2.2.2.1,
      fun γ hγ ↦ mem_twoSidedNonuniformResolvent_iff.mpr ⟨P, K, α + γ₀ - γ, β + γ₀ - γ, θ, ν,
        hd.shifted_of_abs_sub_lt hμ (by simpa [Real.dist_eq] using hγ)⟩⟩

/-- $\Sigma_{\mathrm{NU},\mu}(\Phi)$ is closed in $\mathbb{R}$. -/
theorem isClosed_twoSidedNonuniformSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) : IsClosed (twoSidedNonuniformSpectrum Φ μ) :=
  (twoSidedNonuniformSpectrum_eq_compl Φ μ).symm ▸
    (isOpen_twoSidedNonuniformResolvent Φ hμ).isClosed_compl

private lemma exists_ball_nonuniformResolventProj_eq {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {γ₀ : ℝ} (hγ₀ : γ₀ ∈ twoSidedNonuniformResolvent Φ μ) :
    ∃ δ > 0, ∀ γ : ℝ, |γ - γ₀| < δ → γ ∈ twoSidedNonuniformResolvent Φ μ ∧
      nonuniformResolventProj Φ μ γ = nonuniformResolventProj Φ μ γ₀ := by
  obtain ⟨K, α, β, θ, ν, hd₀⟩ := nonuniformResolventProj_spec hγ₀
  have u := hasTwoSidedMuDichotomyWith_iff.mp hd₀
  refine ⟨min (-(α + θ)) (β - ν), lt_min (neg_pos.mpr u.2.2.2.2.2.1) u.2.2.2.2.2.2.1,
    fun γ hdist ↦ ?_⟩
  have hd := hd₀.shifted_of_abs_sub_lt hμ hdist
  exact ⟨mem_twoSidedNonuniformResolvent_iff.mpr ⟨_, _, _, _, _, _, hd⟩,
    nonuniformResolventProj_eq_of_dichotomy hΦ hμ hd⟩

/-- For $\gamma > a + \varepsilon$, `shiftedEvol Φ μ γ` admits a dichotomy with
$P \equiv \mathrm{Id}$. -/
theorem hasTwoSidedMuDichotomyWith_id_of_gt {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K a ε γ : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε)
    (hgt : a + ε < γ) :
    HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) (fun _ ↦ ContinuousLinearMap.id ℝ E)
      μ K (a - γ) 1 ε 0 := by
  rcases hasNonuniformMuGrowthWith_iff.mp hg with ⟨hK, -, hε, hbound⟩
  refine hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK, by linarith, zero_lt_one, hε, le_rfl,
    by linarith, by norm_num, fun _ ↦ ContinuousLinearMap.id_comp _,
    fun _ _ ↦ by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
    fun t s hst ↦ ?_, fun t s _ ↦ by
      have hdiv := div_pos (hμ.pos t) (hμ.pos s)
      rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
      positivity⟩
  have hpos := div_pos (hμ.pos t) (hμ.pos s)
  have hrat : growthRatioPower μ a t s = (μ t / μ s) ^ a := by
    rw [growthRatioPower_eq_exp_abs_log hμ, abs_of_nonneg (sub_nonneg.mpr
      (Real.log_le_log (hμ.pos s) (hμ.strictMono.monotone hst))),
      ← Real.log_div (hμ.pos t).ne' (hμ.pos s).ne', Real.rpow_def_of_pos hpos, mul_comm]
  rw [ContinuousLinearMap.comp_id, shiftedEvol_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine (mul_le_mul_of_nonneg_left (hbound t s) (Real.rpow_nonneg hpos.le _)).trans_eq ?_
  rw [hrat, show (μ t / μ s) ^ (-γ) * (K * (μ t / μ s) ^ a * growthWeight μ ε s) =
    K * ((μ t / μ s) ^ a * (μ t / μ s) ^ (-γ)) * growthWeight μ ε s by ring,
    ← Real.rpow_add hpos, sub_eq_add_neg]

/-- For $\gamma < -(a + \varepsilon)$, `shiftedEvol Φ μ γ` admits a dichotomy with $P = 0$. -/
theorem hasTwoSidedMuDichotomyWith_zero_of_lt {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K a ε γ : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε)
    (hlt : γ < -(a + ε)) :
    HasTwoSidedMuDichotomyWith (shiftedEvol Φ μ γ) 0 μ K (-1) (-(a + γ)) 0 ε := by
  rcases hasNonuniformMuGrowthWith_iff.mp hg with ⟨hK, -, hε, hbound⟩
  refine hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK, by norm_num, by linarith, le_rfl, hε,
    by norm_num, by linarith, fun _ ↦ ContinuousLinearMap.zero_comp _, fun _ _ ↦ by simp,
    fun t s _ ↦ by
      have hdiv := div_pos (hμ.pos t) (hμ.pos s)
      rw [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
      positivity,
    fun t s hts ↦ ?_⟩
  have hpos := div_pos (hμ.pos t) (hμ.pos s)
  have hrat : growthRatioPower μ a t s = (μ t / μ s) ^ (-a) := by
    rw [growthRatioPower_eq_exp_abs_log hμ, abs_of_nonpos (sub_nonpos.mpr
      (Real.log_le_log (hμ.pos t) (hμ.strictMono.monotone hts))),
      ← Real.log_div (hμ.pos t).ne' (hμ.pos s).ne', Real.rpow_def_of_pos hpos]; congr 1; ring
  simp only [Pi.zero_apply, sub_zero, ContinuousLinearMap.comp_id, shiftedEvol_def, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  refine (mul_le_mul_of_nonneg_left (hbound t s) (Real.rpow_nonneg hpos.le _)).trans_eq ?_
  rw [hrat, show (μ t / μ s) ^ (-γ) * (K * (μ t / μ s) ^ (-a) * growthWeight μ ε s) =
    K * ((μ t / μ s) ^ (-a) * (μ t / μ s) ^ (-γ)) * growthWeight μ ε s by ring,
    ← Real.rpow_add hpos, show -a + -γ = -(a + γ) by ring]

/-- Under `HasNonuniformMuGrowthWith`, $\Sigma_{\mathrm{NU},\mu}(\Phi) \subseteq
[-(a + \varepsilon), a + \varepsilon]$. -/
theorem twoSidedNonuniformSpectrum_subset_Icc {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) :
    twoSidedNonuniformSpectrum Φ μ ⊆ Icc (-(a + ε)) (a + ε) := by
  intro γ hγ; by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · exact (mem_twoSidedNonuniformSpectrum_iff.mp hγ)
      ⟨0, _, _, _, _, _, hasTwoSidedMuDichotomyWith_zero_of_lt hμ hg hlt⟩
  · exact (mem_twoSidedNonuniformSpectrum_iff.mp hγ)
      ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, _, _, _, _, _,
        hasTwoSidedMuDichotomyWith_id_of_gt hμ hg hgt⟩

/-- Under `HasNonuniformMuGrowthWith`, $\Sigma_{\mathrm{NU},\mu}(\Phi)$ is compact. -/
theorem isCompact_twoSidedNonuniformSpectrum {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) :
    IsCompact (twoSidedNonuniformSpectrum Φ μ) :=
  isCompact_Icc.of_isClosed_subset (isClosed_twoSidedNonuniformSpectrum Φ hμ)
    (twoSidedNonuniformSpectrum_subset_Icc hμ hg)

private lemma nonuniformResolventProj_eq_on_connected {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {S : Set ℝ} (hS : IsPreconnected S) (hsub : S ⊆ twoSidedNonuniformResolvent Φ μ)
    {γ₁ γ₂ : ℝ} (h₁ : γ₁ ∈ S) (h₂ : γ₂ ∈ S) :
    nonuniformResolventProj Φ μ γ₁ = nonuniformResolventProj Φ μ γ₂ := by
  set ρ := twoSidedNonuniformResolvent Φ μ; set P₀ := nonuniformResolventProj Φ μ γ₁
  have hA : IsOpen {γ ∈ ρ | nonuniformResolventProj Φ μ γ = P₀} := Metric.isOpen_iff.mpr fun γ₀
      ⟨hρ₀, heq₀⟩ ↦ let ⟨δ, hδ, hb⟩ := exists_ball_nonuniformResolventProj_eq hΦ hμ hρ₀
    ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
      ⟨hρ, heq.trans heq₀⟩⟩
  have hB : IsOpen {γ ∈ ρ | nonuniformResolventProj Φ μ γ ≠ P₀} := Metric.isOpen_iff.mpr fun γ₀
      ⟨hρ₀, hne₀⟩ ↦ let ⟨δ, hδ, hb⟩ := exists_ball_nonuniformResolventProj_eq hΦ hμ hρ₀
    ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ)
      ⟨hρ, heq.symm ▸ hne₀⟩⟩
  by_contra hne
  obtain ⟨_, -, hA', hB'⟩ := hS _ _ hA hB
    (fun γ hγ ↦ (em _).imp (fun h ↦ ⟨hsub hγ, h⟩) (fun h ↦ ⟨hsub hγ, h⟩))
    ⟨γ₁, h₁, hsub h₁, rfl⟩ ⟨γ₂, h₂, hsub h₂, Ne.symm hne⟩
  exact hB'.2 hA'.2

/-- Constancy of `nonuniformResolventProj` across $[\gamma_1, \gamma_2] \subseteq \rho$. -/
theorem nonuniformResolventProj_eq_of_Icc_subset_resolvent {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) (hsub : Icc γ₁ γ₂ ⊆ twoSidedNonuniformResolvent Φ μ) :
    nonuniformResolventProj Φ μ γ₁ = nonuniformResolventProj Φ μ γ₂ :=
  nonuniformResolventProj_eq_on_connected hΦ hμ isPreconnected_Icc hsub
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)

/-- If $(-\infty, \gamma] \subseteq \rho_{\mathrm{NU},\mu}(\Phi)$, then
`nonuniformResolventProj Φ μ γ = 0`. -/
theorem nonuniformResolventProj_eq_zero_of_Iic_subset_resolvent {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) {γ : ℝ}
    (hsub : Iic γ ⊆ twoSidedNonuniformResolvent Φ μ) :
    nonuniformResolventProj Φ μ γ = 0 := by
  rw [← nonuniformResolventProj_eq_of_Icc_subset_resolvent hΦ hμ
    ((min_le_right (-(a + ε) - 1) (γ - 1)).trans (by linarith : γ - 1 ≤ γ))
    fun _ hx ↦ hsub hx.2]
  exact nonuniformResolventProj_eq_of_dichotomy hΦ hμ
    (hasTwoSidedMuDichotomyWith_zero_of_lt hμ hg
      ((min_le_left _ _).trans_lt (by linarith : -(a + ε) - 1 < -(a + ε))))

/-- If $[\gamma, +\infty) \subseteq \rho_{\mathrm{NU},\mu}(\Phi)$, then
`nonuniformResolventProj Φ μ γ` is the identity. -/
theorem nonuniformResolventProj_eq_id_of_Ici_subset_resolvent {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) {γ : ℝ}
    (hsub : Ici γ ⊆ twoSidedNonuniformResolvent Φ μ) :
    nonuniformResolventProj Φ μ γ = fun _ ↦ ContinuousLinearMap.id ℝ E := by
  rw [nonuniformResolventProj_eq_of_Icc_subset_resolvent hΦ hμ
    ((by linarith : γ ≤ γ + 1).trans (le_max_right (a + ε + 1) (γ + 1)))
    fun _ hx ↦ hsub hx.1]
  exact nonuniformResolventProj_eq_of_dichotomy hΦ hμ (hasTwoSidedMuDichotomyWith_id_of_gt hμ hg
    ((by linarith : a + ε < a + ε + 1).trans_le (le_max_left _ _)))

/-- Below the leftmost spectral interval $(-\infty, a_1)$, `nonuniformResolventProj` vanishes. -/
theorem nonuniformResolventProj_eq_zero_of_lt_first {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) {n : ℕ} (hn : 1 ≤ n)
    {a_end b_end : Fin n → ℝ} (hab : ∀ i, a_end i ≤ b_end i)
    (hsep : ∀ i j, i < j → b_end i < a_end j)
    (hspec : twoSidedNonuniformSpectrum Φ μ = ⋃ i : Fin n, Icc (a_end i) (b_end i))
    {γ : ℝ} (hγ : γ < a_end ⟨0, hn⟩) : nonuniformResolventProj Φ μ γ = 0 := by
  have ha_mono : Monotone a_end := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hab i).trans (hsep i j hlt).le
  have hIio : Iio (a_end ⟨0, hn⟩) ⊆ twoSidedNonuniformResolvent Φ μ := fun x hx ↦ by
    rw [twoSidedNonuniformResolvent_eq_compl, mem_compl_iff, hspec, mem_iUnion]; rintro ⟨i, hi⟩
    linarith [ha_mono (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1), mem_Iio.mp hx, hi.1]
  exact nonuniformResolventProj_eq_zero_of_Iic_subset_resolvent hΦ hμ hg
    fun _ hx ↦ hIio ((mem_Iic.mp hx).trans_lt hγ)

/-- Above the rightmost spectral interval $(b_n, +\infty)$, `nonuniformResolventProj` is `Id`. -/
theorem nonuniformResolventProj_eq_id_of_last_lt {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K a ε : ℝ} (hg : HasNonuniformMuGrowthWith Φ μ K a ε) {n : ℕ} (hn : 1 ≤ n)
    {a_end b_end : Fin n → ℝ} (hab : ∀ i, a_end i ≤ b_end i)
    (hsep : ∀ i j, i < j → b_end i < a_end j)
    (hspec : twoSidedNonuniformSpectrum Φ μ = ⋃ i : Fin n, Icc (a_end i) (b_end i))
    {γ : ℝ} (hγ : b_end ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < γ) :
    nonuniformResolventProj Φ μ γ = fun _ ↦ ContinuousLinearMap.id ℝ E := by
  set ilast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hb_mono : Monotone b_end := fun i j hij ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsep i j hlt).le.trans (hab j)
  have hIoi : Ioi (b_end ilast) ⊆ twoSidedNonuniformResolvent Φ μ := fun x hx ↦ by
    rw [twoSidedNonuniformResolvent_eq_compl, mem_compl_iff, hspec, mem_iUnion]; rintro ⟨i, hi⟩
    linarith [hb_mono (show i ≤ ilast by change i.1 ≤ n - 1; omega), mem_Ioi.mp hx, hi.2]
  exact nonuniformResolventProj_eq_id_of_Ici_subset_resolvent hΦ hμ hg
    fun _ hx ↦ hIoi (hγ.trans_le (mem_Ici.mp hx))

/-- Dimension of the nonuniformly stable subspace $S_{\mu,\gamma}(0)$ at time $0$. -/
noncomputable def nonuniformStableFinrank (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ : ℝ) : ℕ := Module.finrank ℝ (nonuniformStableSubspace Φ μ γ 0)

lemma nonuniformStableFinrank_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ : ℝ) :
    nonuniformStableFinrank Φ μ γ = Module.finrank ℝ (nonuniformStableSubspace Φ μ γ 0) := rfl

private lemma finrank_range_nonuniformResolventProj_eq {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {γ : ℝ} (hγ : γ ∈ twoSidedNonuniformResolvent Φ μ) (t : ℝ) :
    Module.finrank ℝ (LinearMap.range (nonuniformResolventProj Φ μ γ t : E →ₗ[ℝ] E)) =
      nonuniformStableFinrank Φ μ γ := by
  obtain ⟨_, _, _, _, _, hd⟩ := nonuniformResolventProj_spec hγ
  rw [← nonuniformStableSubspace_eq_range_proj hΦ hμ hd t,
    ← nonuniformStableSubspace_map hΦ hμ γ t 0, nonuniformStableFinrank_def]
  exact ((LinearEquiv.ofBijective (Φ t 0 : E →ₗ[ℝ] E) (hΦ.bijective t 0)).submoduleMap
    (nonuniformStableSubspace Φ μ γ 0)).finrank_eq.symm

private lemma isOpen_nonuniformStableFinrank_level {Φ : ℝ → ℝ → E →L[ℝ] E}
    (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) (k : ℕ) :
    IsOpen {γ ∈ twoSidedNonuniformResolvent Φ μ | nonuniformStableFinrank Φ μ γ = k} :=
  Metric.isOpen_iff.mpr fun γ₀ ⟨hρ₀, hdim₀⟩ ↦
    let ⟨δ, hδ, hb⟩ := exists_ball_nonuniformResolventProj_eq hΦ hμ hρ₀
    ⟨δ, hδ, fun γ hγ ↦ let ⟨hρ, heq⟩ := hb γ (by simpa [Real.dist_eq] using hγ); ⟨hρ, by
      rw [← finrank_range_nonuniformResolventProj_eq hΦ hμ hρ 0, heq,
        finrank_range_nonuniformResolventProj_eq hΦ hμ hρ₀ 0, hdim₀]⟩⟩

/-- Monotonicity of $\gamma \mapsto \dim S_{\mu,\gamma}(0)$ in finite dimensions. -/
theorem monotone_nonuniformStableFinrank [FiniteDimensional ℝ E] (Φ : ℝ → ℝ → E →L[ℝ] E)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) : Monotone (nonuniformStableFinrank Φ μ) :=
  fun _ _ hle ↦ Submodule.finrank_mono (nonuniformStableSubspace_mono Φ hμ hle 0)

/-- `nonuniformStableFinrank` is bounded above by the dimension of the ambient space. -/
lemma nonuniformStableFinrank_le [FiniteDimensional ℝ E] (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ)
    (γ : ℝ) : nonuniformStableFinrank Φ μ γ ≤ Module.finrank ℝ E := Submodule.finrank_le _

/-- Gap-filling theorem for the two-sided nonuniform resolvent. -/
theorem Icc_subset_twoSidedNonuniformResolvent_of_finrank_eq [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ) {μ : ℝ → ℝ}
    (hμ : IsTwoSidedGrowthRate μ) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂)
    (h₁ : γ₁ ∈ twoSidedNonuniformResolvent Φ μ) (h₂ : γ₂ ∈ twoSidedNonuniformResolvent Φ μ)
    (hdim : nonuniformStableFinrank Φ μ γ₁ = nonuniformStableFinrank Φ μ γ₂) :
    Icc γ₁ γ₂ ⊆ twoSidedNonuniformResolvent Φ μ := by
  obtain ⟨K₁, α₁, β₁, θ₁, ν₁, hd₁⟩ := nonuniformResolventProj_spec h₁
  obtain ⟨K₂, α₂, β₂, θ₂, ν₂, hd₂⟩ := nonuniformResolventProj_spec h₂
  have hP_eq : nonuniformResolventProj Φ μ γ₁ = nonuniformResolventProj Φ μ γ₂ := funext fun s ↦
    have hrn₁ := LinearMap.finrank_range_add_finrank_ker
      (nonuniformResolventProj Φ μ γ₁ s : E →ₗ[ℝ] E)
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker
      (nonuniformResolventProj Φ μ γ₂ s : E →ₗ[ℝ] E)
    have hfr₁ := finrank_range_nonuniformResolventProj_eq hΦ hμ h₁ s
    have hfr₂ := finrank_range_nonuniformResolventProj_eq hΦ hμ h₂ s
    eq_of_isIdempotentElem_range_ker
      ((hasTwoSidedMuDichotomyWith_iff.mp hd₁).2.2.2.2.2.2.2.1 s)
      ((hasTwoSidedMuDichotomyWith_iff.mp hd₂).2.2.2.2.2.2.2.1 s)
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← nonuniformStableSubspace_eq_range_proj hΦ hμ hd₁ s,
          ← nonuniformStableSubspace_eq_range_proj hΦ hμ hd₂ s]
            exact nonuniformStableSubspace_mono Φ hμ hle s) (by omega))
      (Submodule.eq_of_le_of_finrank_eq
        (by rw [← nonuniformUnstableSubspace_eq_ker_proj hΦ hμ hd₂ s,
          ← nonuniformUnstableSubspace_eq_ker_proj hΦ hμ hd₁ s]
            exact nonuniformUnstableSubspace_anti Φ hμ hle s) (by omega)).symm
  rw [← hP_eq] at hd₂
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd₁ with
    ⟨hK₁, hα₁, -, hθ₁, -, hdom₁, -, hidem₁, hcomm₁, hfwd₁, -⟩
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd₂ with ⟨hK₂, -, hβ₂, -, hν₂, -, hdom₂, -, -, -, hbwd₂⟩
  have hbd : ∀ (γ₀ γ t s K₀ p q : ℝ) (Q : E →L[ℝ] E), (μ t / μ s) ^ (γ₀ - γ) ≤ 1 →
      K₀ ≤ max K₁ K₂ →
      ‖(shiftedEvol Φ μ γ₀ t s).comp Q‖ ≤ K₀ * (μ t / μ s) ^ p * growthWeight μ q s →
      ‖(shiftedEvol Φ μ γ t s).comp Q‖ ≤
        max K₁ K₂ * (μ t / μ s) ^ p * growthWeight μ q s := fun γ₀ γ t s K₀ p q Q hr hK hQ ↦ by
    have hpos := (div_pos (hμ.pos t) (hμ.pos s)).le
    rw [shiftedEvol_eq_smul Φ hμ γ γ₀ t s, ContinuousLinearMap.smul_comp, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos _)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hQ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hpos _)) (growthWeight_pos hμ q s).le)
  intro γ ⟨hγ₁, hγ₂⟩
  exact mem_twoSidedNonuniformResolvent_iff.mpr ⟨_, max K₁ K₂, α₁, β₂, θ₁, ν₂,
    hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK₁.trans (le_max_left _ _), hα₁, hβ₂, hθ₁, hν₂,
      hdom₁, hdom₂, hidem₁, fun t s ↦ by rw [shiftedEvol_eq_smul Φ hμ γ γ₁ t s,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm₁ t s],
      fun t s hst ↦ hbd γ₁ γ t s K₁ α₁ θ₁ _ (Real.rpow_le_one_of_one_le_of_nonpos
        ((_root_.one_le_div (hμ.pos s)).mpr (hμ.strictMono.monotone hst)) (sub_nonpos.mpr hγ₁))
        (le_max_left _ _) (hfwd₁ t s hst),
      fun t s hts ↦ hbd γ₂ γ t s K₂ β₂ ν₂ _ (Real.rpow_le_one (div_pos (hμ.pos t) (hμ.pos s)).le
        ((_root_.div_le_one (hμ.pos s)).mpr (hμ.strictMono.monotone hts)) (sub_nonneg.mpr hγ₂))
        (le_max_right _ _) (hbwd₂ t s hts)⟩⟩

private lemma exists_shift_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ > 0, x - δ ∈ U ∧ x + δ ∈ U :=
  let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
  ⟨ε / 2, half_pos hε,
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε),
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε)⟩

private lemma compl_iUnion_open_ordConnected {d : ℕ} (hd : 0 < d) {R : ℝ}
    {f : ℝ → ℕ} (hf_mono : Monotone f) (hf_le : ∀ x, f x ≤ d) {ρ : Set ℝ}
    (hopen : ∀ k, IsOpen {x ∈ ρ | f x = k}) (hconv : ∀ k, OrdConnected {x ∈ ρ | f x = k})
    (hIio : Iio (-R) ⊆ {x ∈ ρ | f x = 0}) (hIoi : Ioi R ⊆ {x ∈ ρ | f x = d}) :
    ∃ (n : ℕ) (a_end b_end : Fin n → ℝ), 1 ≤ n ∧ n ≤ d ∧ (∀ i, a_end i ≤ b_end i) ∧
      (∀ i j, i < j → b_end i < a_end j) ∧ ρᶜ = ⋃ i : Fin n, Icc (a_end i) (b_end i) := by
  classical
  set U : ℕ → Set ℝ := fun k ↦ {x ∈ ρ | f x = k}
  have hU_lt : ∀ {k₁ k₂}, k₁ < k₂ → ∀ x ∈ U k₁, ∀ y ∈ U k₂, x < y := fun _ x hx y hy ↦ by
    by_contra hnot; have := hf_mono (not_lt.mp hnot); rw [hx.2, hy.2] at this; omega
  set S : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ (U k).Nonempty)
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos d), ⟨-R - 1, hIio (mem_Iio.mpr (by linarith))⟩⟩
  have hdS : d ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self d), ⟨R + 1, hIoi (mem_Ioi.mpr (by linarith))⟩⟩
  have hS_ge : 2 ≤ S.card := by
    simpa [Finset.card_pair hd.ne'.symm] using
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h0S, Finset.singleton_subset_iff.mpr hdS⟩)
  have hS_le : S.card ≤ d + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (d + 1))
  set n := S.card - 1; have hScard : S.card = n + 1 := by omega
  let ks : Fin (n + 1) ↪o ℕ := S.orderEmbOfFin hScard
  have hks_mem : ∀ j, ks j ∈ S := Finset.orderEmbOfFin_mem S hScard
  have hks_ne : ∀ j, (U (ks j)).Nonempty := fun j ↦ (Finset.mem_filter.mp (hks_mem j)).2
  have hks_surj : ∀ k ∈ S, ∃ j : Fin (n + 1), ks j = k := fun k hk ↦ by
    change k ∈ Set.range ks; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hk
  have hks_zero : ks 0 = 0 :=
    let ⟨j, _⟩ := hks_surj 0 h0S; have := ks.monotone (Fin.zero_le j); by omega
  have hks_last : ks (Fin.last n) = d :=
    let ⟨j, _⟩ := hks_surj d hdS; have := ks.monotone (Fin.le_last j)
    have := Nat.lt_succ_iff.mp
      (Finset.mem_range.mp (Finset.mem_filter.mp (hks_mem (Fin.last n))).1)
    by omega
  have hbddA : ∀ i : Fin n, BddAbove (U (ks i.castSucc)) := fun i ↦
    let ⟨y, hy⟩ := hks_ne i.succ
    ⟨y, fun x hx ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  have hbddB : ∀ i : Fin n, BddBelow (U (ks i.succ)) := fun i ↦
    let ⟨x, hx⟩ := hks_ne i.castSucc
    ⟨x, fun y hy ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  set a_end : Fin n → ℝ := fun i ↦ sSup (U (ks i.castSucc))
  set b_end : Fin n → ℝ := fun i ↦ sInf (U (ks i.succ))
  have hle_a : ∀ {j : Fin (n + 1)} {i : Fin n}, j ≤ i.castSucc →
      ∀ x ∈ U (ks j), x ≤ a_end i := fun hj x hx ↦ hj.eq_or_lt.elim
    (fun h ↦ le_csSup (hbddA _) (h ▸ hx)) fun hlt ↦ let ⟨y, hy⟩ := hks_ne _
      (hU_lt (ks.strictMono hlt) x hx y hy).le.trans (le_csSup (hbddA _) hy)
  have hge_b : ∀ {i : Fin n} {j : Fin (n + 1)}, i.succ ≤ j →
      ∀ x ∈ U (ks j), b_end i ≤ x := fun hij x hx ↦ hij.eq_or_lt.elim
    (fun h ↦ csInf_le (hbddB _) (h ▸ hx)) fun hlt ↦ let ⟨y, hy⟩ := hks_ne _
      (csInf_le (hbddB _) hy).trans (hU_lt (ks.strictMono hlt) y hy x hx).le
  refine ⟨n, a_end, b_end, by omega, by omega,
    fun i ↦ le_csInf (hks_ne i.succ) fun y hy ↦ csSup_le (hks_ne i.castSucc) fun x hx ↦
      (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le,
    fun i j hij ↦ let ⟨x₀, hx₀⟩ := hks_ne i.succ
      let ⟨_, _, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks i.succ)) hx₀
      by linarith [csInf_le (hbddB i) hm, hle_a (show i.succ ≤ j.castSucc from hij) _ hp], ?_⟩
  ext lam; constructor
  · intro hlam; by_contra hnot
    simp only [mem_iUnion, mem_Icc, not_exists, not_and_or, not_le] at hnot
    have hx0 : min (-R - 1) (lam - 1) ∈ U (ks 0) := by
      rw [hks_zero]; exact hIio (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hall : ∀ j : Fin (n + 1), ∃ x ∈ U (ks j), x ≤ lam := Fin.induction
      ⟨min (-R - 1) (lam - 1), hx0, (min_le_right _ _).trans (by linarith)⟩
      fun i ⟨x, hx, hxl⟩ ↦ (hnot i).elim (fun hlt ↦ by
        obtain ⟨y, hy, hly⟩ := (lt_csSup_iff (hbddA i) (hks_ne i.castSucc)).mp hlt
        exact False.elim (hlam ((hconv (ks i.castSucc)).out hx hy ⟨hxl, hly.le⟩).1))
        fun hgt ↦ let ⟨z, hz, hzl⟩ := (csInf_lt_iff (hbddB i) (hks_ne i.succ)).mp hgt
          ⟨z, hz, hzl.le⟩
    obtain ⟨x, hx, hxl⟩ := hall (Fin.last n)
    have hy : max (R + 1) (lam + 1) ∈ U (ks (Fin.last n)) := by
      rw [hks_last]; exact hIoi (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    exact hlam ((hconv _).out hx hy
      ⟨hxl, (by linarith : lam ≤ lam + 1).trans (le_max_right _ _)⟩).1
  · intro hmem hρ; obtain ⟨i, ha_le, hb_le⟩ := mem_iUnion.mp hmem
    obtain ⟨j, hj⟩ := hks_surj (f lam) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_le lam)), ⟨lam, hρ, rfl⟩⟩)
    obtain ⟨δ, _, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks j)) ⟨hρ, hj.symm⟩
    by_cases hji : j ≤ i.castSucc
    · linarith [hle_a hji _ hp]
    · have hij : i.succ ≤ j := by have : i.1 < j.1 := not_le.mp hji; change i.1 + 1 ≤ j.1; omega
      linarith [hge_b hij _ hm]

/-- **Finite-Dimensional Nonuniform Dichotomy Spectrum Decomposition**. -/
theorem exists_twoSidedNonuniformSpectrum_decomposition [Nontrivial E] [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K a ε : ℝ}
    (hg : HasNonuniformMuGrowthWith Φ μ K a ε) :
    ∃ (n : ℕ) (a_end b_end : Fin n → ℝ), 1 ≤ n ∧ n ≤ Module.finrank ℝ E ∧
      (∀ i : Fin n, a_end i ≤ b_end i) ∧ (∀ i : Fin n, -(a + ε) ≤ a_end i ∧ b_end i ≤ a + ε) ∧
      (∀ i j : Fin n, i < j → b_end i < a_end j) ∧
      twoSidedNonuniformSpectrum Φ μ = ⋃ i : Fin n, Icc (a_end i) (b_end i) := by
  have hconv : ∀ k, OrdConnected
      {γ ∈ twoSidedNonuniformResolvent Φ μ | nonuniformStableFinrank Φ μ γ = k} := fun _ ↦
    ⟨fun _ hx _ hy _ hz ↦ ⟨Icc_subset_twoSidedNonuniformResolvent_of_finrank_eq hΦ hμ
      (hz.1.trans hz.2) hx.1 hy.1 (hx.2.trans hy.2.symm) hz,
      le_antisymm ((monotone_nonuniformStableFinrank Φ hμ hz.2).trans_eq hy.2)
        (hx.2.symm.trans_le (monotone_nonuniformStableFinrank Φ hμ hz.1))⟩⟩
  have hIio : Iio (-(a + ε)) ⊆
      {γ ∈ twoSidedNonuniformResolvent Φ μ | nonuniformStableFinrank Φ μ γ = 0} := fun γ hγ ↦ by
    have hd := hasTwoSidedMuDichotomyWith_zero_of_lt hμ hg hγ
    refine ⟨mem_twoSidedNonuniformResolvent_iff.mpr ⟨0, _, _, _, _, _, hd⟩, ?_⟩
    rw [nonuniformStableFinrank_def, nonuniformStableSubspace_eq_range_proj hΦ hμ hd 0]; simp
  have hIoi : Ioi (a + ε) ⊆ {γ ∈ twoSidedNonuniformResolvent Φ μ |
      nonuniformStableFinrank Φ μ γ = Module.finrank ℝ E} := fun γ hγ ↦ by
    have hd := hasTwoSidedMuDichotomyWith_id_of_gt hμ hg hγ
    refine ⟨mem_twoSidedNonuniformResolvent_iff.mpr
      ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, _, _, _, _, _, hd⟩, ?_⟩
    rw [nonuniformStableFinrank_def, nonuniformStableSubspace_eq_range_proj hΦ hμ hd 0]
    change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) = Module.finrank ℝ E
    rw [LinearMap.range_id, finrank_top]
  obtain ⟨n, a_end, b_end, hn1, hnd, hab, hsep, hspec⟩ := compl_iUnion_open_ordConnected
    Module.finrank_pos (monotone_nonuniformStableFinrank Φ hμ) (nonuniformStableFinrank_le Φ μ)
    (isOpen_nonuniformStableFinrank_level hΦ hμ) hconv hIio hIoi
  rw [← twoSidedNonuniformSpectrum_eq_compl] at hspec
  have hsub := twoSidedNonuniformSpectrum_subset_Icc hμ hg
  exact ⟨n, a_end, b_end, hn1, hnd, hab, fun i ↦
    ⟨(hsub (hspec ▸ mem_iUnion.mpr ⟨i, le_rfl, hab i⟩)).1,
      (hsub (hspec ▸ mem_iUnion.mpr ⟨i, hab i, le_rfl⟩)).2⟩, hsep, hspec⟩

/-- On each bounded spectral gap $(b_i, a_{i+1})$, `nonuniformResolventProj` is constant with
$0 < \dim \mathrm{range}\, P_{\gamma}(t) < \dim E$, hence $P_{\gamma}(t) \ne 0$ and
$P_{\gamma}(t) \ne \mathrm{Id}$. -/
theorem nonuniformResolventProj_ne_zero_and_ne_id_on_bounded_gap [FiniteDimensional ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K a ε : ℝ}
    (hg : HasNonuniformMuGrowthWith Φ μ K a ε) {n : ℕ} {a_end b_end : Fin n → ℝ}
    (hab : ∀ i, a_end i ≤ b_end i) (hsep : ∀ i j, i < j → b_end i < a_end j)
    (hspec : twoSidedNonuniformSpectrum Φ μ = ⋃ i : Fin n, Icc (a_end i) (b_end i))
    {i : Fin n} (hi : i.1 + 1 < n) {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Ioo (b_end i) (a_end ⟨i.1 + 1, hi⟩))
    (hγ₂ : γ₂ ∈ Ioo (b_end i) (a_end ⟨i.1 + 1, hi⟩)) (t : ℝ) :
    nonuniformResolventProj Φ μ γ₁ = nonuniformResolventProj Φ μ γ₂ ∧
    0 < Module.finrank ℝ (LinearMap.range (nonuniformResolventProj Φ μ γ₁ t : E →ₗ[ℝ] E)) ∧
    Module.finrank ℝ (LinearMap.range (nonuniformResolventProj Φ μ γ₁ t : E →ₗ[ℝ] E)) <
      Module.finrank ℝ E ∧
    nonuniformResolventProj Φ μ γ₁ t ≠ 0 ∧
    nonuniformResolventProj Φ μ γ₁ t ≠ ContinuousLinearMap.id ℝ E := by
  set i₁ : Fin n := ⟨i.1 + 1, hi⟩
  have hgap : Ioo (b_end i) (a_end i₁) ⊆ twoSidedNonuniformResolvent Φ μ := fun x ⟨hx₁, hx₂⟩ ↦ by
    rw [twoSidedNonuniformResolvent_eq_compl, mem_compl_iff, hspec, mem_iUnion]
    rintro ⟨j, hj₁, hj₂⟩; rcases le_or_gt j i with hji | hij
    · have : Monotone b_end := fun u v huv ↦
        huv.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsep u v hlt).le.trans (hab v)
      linarith [this hji]
    · have : Monotone a_end := fun u v huv ↦
        huv.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hab u).trans (hsep u v hlt).le
      linarith [this (show i₁ ≤ j by change i.1 + 1 ≤ j.1; omega)]
  have hρ₁ : γ₁ ∈ twoSidedNonuniformResolvent Φ μ := hgap hγ₁
  have hpos :
      0 < Module.finrank ℝ (LinearMap.range (nonuniformResolventProj Φ μ γ₁ t : E →ₗ[ℝ] E)) := by
    rw [finrank_range_nonuniformResolventProj_eq hΦ hμ hρ₁ t]; by_contra h0
    set γL : ℝ := min (-(a + ε) - 1) (a_end i - 1)
    have hdL := hasTwoSidedMuDichotomyWith_zero_of_lt hμ hg
      (lt_of_le_of_lt (min_le_left _ _) (sub_one_lt _) : γL < -(a + ε))
    have hfinL : nonuniformStableFinrank Φ μ γL = 0 := by
      rw [nonuniformStableFinrank_def, nonuniformStableSubspace_eq_range_proj hΦ hμ hdL 0]; simp
    have hbi_le : γL ≤ b_end i := ((min_le_right _ _).trans (by linarith)).trans (hab i)
    exact (mem_twoSidedNonuniformSpectrum_iff.mp (hspec ▸ mem_iUnion.mpr ⟨i, hab i, le_rfl⟩))
      (mem_twoSidedNonuniformResolvent_iff.mp (Icc_subset_twoSidedNonuniformResolvent_of_finrank_eq
        hΦ hμ (hbi_le.trans hγ₁.1.le) (mem_twoSidedNonuniformResolvent_iff.mpr
          ⟨0, _, _, _, _, _, hdL⟩) hρ₁ (hfinL.trans (Nat.eq_zero_of_not_pos h0).symm)
        ⟨hbi_le, hγ₁.1.le⟩))
  have hlt_top : Module.finrank ℝ
      (LinearMap.range (nonuniformResolventProj Φ μ γ₁ t : E →ₗ[ℝ] E)) < Module.finrank ℝ E := by
    rw [finrank_range_nonuniformResolventProj_eq hΦ hμ hρ₁ t]
    refine lt_of_le_of_ne (nonuniformStableFinrank_le Φ μ γ₁) fun hfinE ↦ ?_
    set γR : ℝ := max (a + ε + 1) (b_end i₁ + 1)
    have hdR := hasTwoSidedMuDichotomyWith_id_of_gt hμ hg
      ((lt_add_one (a + ε)).trans_le (le_max_left _ _) : a + ε < γR)
    have hfinR : nonuniformStableFinrank Φ μ γR = Module.finrank ℝ E := by
      rw [nonuniformStableFinrank_def, nonuniformStableSubspace_eq_range_proj hΦ hμ hdR 0]
      change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) = Module.finrank ℝ E
      rw [LinearMap.range_id, finrank_top]
    have hai_le : a_end i₁ ≤ γR :=
      (hab i₁).trans ((by linarith : b_end i₁ ≤ b_end i₁ + 1).trans (le_max_right _ _))
    exact (mem_twoSidedNonuniformSpectrum_iff.mp (hspec ▸ mem_iUnion.mpr ⟨i₁, le_rfl, hab i₁⟩))
      (mem_twoSidedNonuniformResolvent_iff.mp (Icc_subset_twoSidedNonuniformResolvent_of_finrank_eq
        hΦ hμ (hγ₁.2.le.trans hai_le) hρ₁ (mem_twoSidedNonuniformResolvent_iff.mpr
          ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, _, _, _, _, _, hdR⟩)
        (hfinE.trans hfinR.symm) ⟨hγ₁.2.le, hai_le⟩))
  refine ⟨nonuniformResolventProj_eq_on_connected hΦ hμ isPreconnected_Ioo hgap hγ₁ hγ₂,
    hpos, hlt_top, fun h0 ↦ ?_, fun hid ↦ ?_⟩
  · rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hpos
    exact Nat.not_lt_zero 0 hpos
  · rw [hid] at hlt_top
    change Module.finrank ℝ (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) < _ at hlt_top
    rw [LinearMap.range_id, finrank_top] at hlt_top; exact lt_irrefl _ hlt_top

end SpectralDecomposition

section ProductSpectrum

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Direct-product evolution family $(\Phi_1 \times \Phi_2)(t, s)(v_1, v_2) =
(\Phi_1(t, s) v_1, \Phi_2(t, s) v_2)$ on $E_1 \times E_2$. -/
def prodEvol (Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁) (Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂) (t s : ℝ) :
    (E₁ × E₂) →L[ℝ] (E₁ × E₂) :=
  (Φ₁ t s).prodMap (Φ₂ t s)

lemma prodEvol_def (Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁) (Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂) (t s : ℝ) :
    prodEvol Φ₁ Φ₂ t s = (Φ₁ t s).prodMap (Φ₂ t s) := rfl

@[simp, grind =]
lemma prodEvol_apply (Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁) (Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂) (t s : ℝ)
    (v : E₁ × E₂) : prodEvol Φ₁ Φ₂ t s v = (Φ₁ t s v.1, Φ₂ t s v.2) := rfl

/-- The direct product of two invertible whole-line evolution families is invertible. -/
theorem IsInvertibleWholeLineEvol.prodEvol {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} (hΦ₁ : IsInvertibleWholeLineEvol Φ₁)
    (hΦ₂ : IsInvertibleWholeLineEvol Φ₂) : IsInvertibleWholeLineEvol (Dynamics.prodEvol Φ₁ Φ₂) :=
  isInvertibleWholeLineEvol_iff.mpr ⟨fun t ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦
      Prod.ext (by simp [hΦ₁.diag t]) (by simp [hΦ₂.diag t]),
    fun t s r ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦
      Prod.ext (by simp [hΦ₁.comp_apply t s r]) (by simp [hΦ₂.comp_apply t s r]),
    fun s v ↦ by
      simp_rw [prodEvol_apply]; exact (hΦ₁.continuous s v.1).prodMk (hΦ₂.continuous s v.2)⟩

/-- Spectral shifts commute with `prodEvol`. -/
theorem shiftedEvol_prodEvol (Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁) (Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂) (μ : ℝ → ℝ)
    (γ : ℝ) :
    shiftedEvol (prodEvol Φ₁ Φ₂) μ γ = prodEvol (shiftedEvol Φ₁ μ γ) (shiftedEvol Φ₂ μ γ) :=
  funext fun _ ↦ funext fun _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦
    Prod.ext (by simp [shiftedEvol_apply]) (by simp [shiftedEvol_apply])

private lemma norm_prodMap (T₁ : E₁ →L[ℝ] E₁) (T₂ : E₂ →L[ℝ] E₂) :
    ‖T₁.prodMap T₂‖ = max ‖T₁‖ ‖T₂‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg T₁))
    fun ⟨v₁, v₂⟩ ↦ max_le
      ((ContinuousLinearMap.le_opNorm T₁ v₁).trans (mul_le_mul (le_max_left _ _)
        (le_max_left _ _) (norm_nonneg _) (le_max_of_le_left (norm_nonneg T₁))))
      ((ContinuousLinearMap.le_opNorm T₂ v₂).trans (mul_le_mul (le_max_right _ _)
        (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left (norm_nonneg T₁))))) (max_le ?_ ?_)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₁ ↦ ?_
    simpa [Prod.norm_def] using
      (le_max_left ‖T₁ v₁‖ ‖T₂ 0‖).trans (ContinuousLinearMap.le_opNorm (T₁.prodMap T₂) (v₁, 0))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v₂ ↦ ?_
    simpa [Prod.norm_def] using
      (le_max_right ‖T₁ 0‖ ‖T₂ v₂‖).trans (ContinuousLinearMap.le_opNorm (T₁.prodMap T₂) (0, v₂))

/-- Product of two-sided nonuniform $\mu$-dichotomies sharing exponents $(\alpha, \beta, \theta,
\nu)$. -/
theorem HasTwoSidedMuDichotomyWith.prodEvol {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} {P₁ : ℝ → E₁ →L[ℝ] E₁} {P₂ : ℝ → E₂ →L[ℝ] E₂}
    {μ : ℝ → ℝ} {K₁ K₂ α β θ ν : ℝ}
    (h₁ : HasTwoSidedMuDichotomyWith Φ₁ P₁ μ K₁ α β θ ν)
    (h₂ : HasTwoSidedMuDichotomyWith Φ₂ P₂ μ K₂ α β θ ν) :
    HasTwoSidedMuDichotomyWith (Dynamics.prodEvol Φ₁ Φ₂)
      (fun t ↦ (P₁ t).prodMap (P₂ t)) μ (max K₁ K₂) α β θ ν := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp h₁ with
    ⟨hK₁, hα, hβ, hθ, hν, hdom₁, hdom₂, hidem₁, hcomm₁, hfwd₁, hbwd₁⟩
  rcases hasTwoSidedMuDichotomyWith_iff.mp h₂ with
    ⟨-, -, -, -, -, -, -, hidem₂, hcomm₂, hfwd₂, hbwd₂⟩
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨hK₁.trans (le_max_left _ _), hα, hβ, hθ, hν, hdom₁, hdom₂,
      fun t ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
        Prod.ext (idempotent_apply_self (hidem₁ t) x) (idempotent_apply_self (hidem₂ t) y),
      fun t s ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦
        Prod.ext (DFunLike.congr_fun (hcomm₁ t s) x) (DFunLike.congr_fun (hcomm₂ t s) y),
      fun t s hst ↦ ?_, fun t s hts ↦ ?_⟩
  · have hnn : 0 ≤ (μ t / μ s) ^ α * growthWeight μ θ s := nonneg_of_mul_nonneg_right
      (((norm_nonneg _).trans (hfwd₁ t s hst)).trans_eq (mul_assoc _ _ _)) (by linarith)
    rw [show (Dynamics.prodEvol Φ₁ Φ₂ t s).comp ((P₁ s).prodMap (P₂ s)) =
        ((Φ₁ t s).comp (P₁ s)).prodMap ((Φ₂ t s).comp (P₂ s)) from
        ContinuousLinearMap.ext fun _ ↦ rfl, norm_prodMap, mul_assoc]
    exact max_le ((hfwd₁ t s hst).trans ((mul_assoc K₁ _ _).symm ▸ mul_le_mul_of_nonneg_right
      (le_max_left _ _) hnn)) ((hfwd₂ t s hst).trans ((mul_assoc K₂ _ _).symm ▸
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))
  · have hnn : 0 ≤ (μ t / μ s) ^ β * growthWeight μ ν s := nonneg_of_mul_nonneg_right
      (((norm_nonneg _).trans (hbwd₁ t s hts)).trans_eq (mul_assoc _ _ _)) (by linarith)
    rw [show (Dynamics.prodEvol Φ₁ Φ₂ t s).comp
        (ContinuousLinearMap.id ℝ (E₁ × E₂) - (P₁ s).prodMap (P₂ s)) =
        ((Φ₁ t s).comp (ContinuousLinearMap.id ℝ E₁ - P₁ s)).prodMap
          ((Φ₂ t s).comp (ContinuousLinearMap.id ℝ E₂ - P₂ s)) from
        ContinuousLinearMap.ext fun _ ↦ rfl, norm_prodMap, mul_assoc]
    exact max_le ((hbwd₁ t s hts).trans ((mul_assoc K₁ _ _).symm ▸ mul_le_mul_of_nonneg_right
      (le_max_left _ _) hnn)) ((hbwd₂ t s hts).trans ((mul_assoc K₂ _ _).symm ▸
      mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))

private lemma replace_fwd_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {K α β θ ν α' θ' : ℝ} (hd : HasTwoSidedMuDichotomyWith Φ 0 μ K α β θ ν)
    (hα' : α' < 0) (hθ' : 0 ≤ θ') (hdom₁' : α' + θ' < 0) :
    HasTwoSidedMuDichotomyWith Φ 0 μ K α' β θ' ν := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, -, hβ, -, hν, -, hdom₂, hidem, hcomm, -, hbwd⟩
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨hK, hα', hβ, hθ', hν, hdom₁', hdom₂, hidem, hcomm, fun t s _ ↦ ?_, hbwd⟩
  simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (mul_nonneg (by linarith)
    (Real.rpow_nonneg (div_pos (hμ.pos t) (hμ.pos s)).le _)) (growthWeight_pos hμ θ' s).le

private lemma replace_bwd_of_eq_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K α β θ ν β' ν' : ℝ}
    (hd : HasTwoSidedMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β θ ν)
    (hβ' : 0 < β') (hν' : 0 ≤ ν') (hdom₂' : 0 < β' - ν') :
    HasTwoSidedMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β' θ ν' := by
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, hα, -, hθ, -, hdom₁, -, hidem, hcomm, hfwd, -⟩
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨hK, hα, hβ', hθ, hν', hdom₁, hdom₂', hidem, hcomm, hfwd, fun t s _ ↦ ?_⟩
  rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (mul_nonneg (by linarith)
    (Real.rpow_nonneg (div_pos (hμ.pos t) (hμ.pos s)).le _)) (growthWeight_pos hμ ν' s).le

/-- Two-sided nonuniform $\mu$-dichotomy on `prodEvol Φ₁ Φ₂` under compatible factor exponents.
-/
theorem hasTwoSidedMuDichotomy_prodEvol_of_compatible {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} {P₁ : ℝ → E₁ →L[ℝ] E₁} {P₂ : ℝ → E₂ →L[ℝ] E₂}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K₁ α₁ β₁ θ₁ ν₁ K₂ α₂ β₂ θ₂ ν₂ : ℝ}
    (h₁ : HasTwoSidedMuDichotomyWith Φ₁ P₁ μ K₁ α₁ β₁ θ₁ ν₁)
    (h₂ : HasTwoSidedMuDichotomyWith Φ₂ P₂ μ K₂ α₂ β₂ θ₂ ν₂)
    (hfwd_c : P₁ = 0 ∨ P₂ = 0 ∨ max α₁ α₂ + max θ₁ θ₂ < 0)
    (hbwd_c : P₁ = (fun _ ↦ ContinuousLinearMap.id ℝ E₁) ∨
      P₂ = (fun _ ↦ ContinuousLinearMap.id ℝ E₂) ∨ 0 < min β₁ β₂ - max ν₁ ν₂) :
    HasTwoSidedMuDichotomy (prodEvol Φ₁ Φ₂) μ := by
  obtain ⟨α, θ, hd₁f, hd₂f⟩ : ∃ α θ : ℝ,
      HasTwoSidedMuDichotomyWith Φ₁ P₁ μ K₁ α β₁ θ ν₁ ∧
      HasTwoSidedMuDichotomyWith Φ₂ P₂ μ K₂ α β₂ θ ν₂ := by
    rcases hasTwoSidedMuDichotomyWith_iff.mp h₁ with ⟨_, hα₁, _, hθ₁, _, hdom₁₁, hdom₂₁, _⟩
    rcases hasTwoSidedMuDichotomyWith_iff.mp h₂ with ⟨_, hα₂, _, hθ₂, _, hdom₁₂, hdom₂₂, _⟩
    rcases hfwd_c with hP₁ | hP₂ | hdom
    · rw [hP₁]; exact ⟨α₂, θ₂, replace_fwd_of_eq_zero hμ (hP₁ ▸ h₁) hα₂ hθ₂ hdom₁₂, h₂⟩
    · rw [hP₂]; exact ⟨α₁, θ₁, h₁, replace_fwd_of_eq_zero hμ (hP₂ ▸ h₂) hα₁ hθ₁ hdom₁₁⟩
    · have hαm : max α₁ α₂ < 0 := by linarith [hθ₁.trans (le_max_left θ₁ θ₂)]
      exact ⟨max α₁ α₂, max θ₁ θ₂,
        h₁.mono hμ le_rfl (le_max_left _ _) hαm le_rfl (by linarith) (le_max_left _ _) le_rfl
          hdom hdom₂₁,
        h₂.mono hμ le_rfl (le_max_right _ _) hαm le_rfl (by linarith) (le_max_right _ _) le_rfl
          hdom hdom₂₂⟩
  obtain ⟨β, ν, hd₁b, hd₂b⟩ : ∃ β ν : ℝ,
      HasTwoSidedMuDichotomyWith Φ₁ P₁ μ K₁ α β θ ν ∧
      HasTwoSidedMuDichotomyWith Φ₂ P₂ μ K₂ α β θ ν := by
    rcases hasTwoSidedMuDichotomyWith_iff.mp hd₁f with ⟨_, hα, hβ₁, _, hν₁, hdom₁₁, hdom₂₁, _⟩
    rcases hasTwoSidedMuDichotomyWith_iff.mp hd₂f with ⟨_, _, hβ₂, _, hν₂, hdom₁₂, hdom₂₂, _⟩
    rcases hbwd_c with hP₁ | hP₂ | hdom
    · rw [hP₁]; exact ⟨β₂, ν₂, replace_bwd_of_eq_id hμ (hP₁ ▸ hd₁f) hβ₂ hν₂ hdom₂₂, hd₂f⟩
    · rw [hP₂]; exact ⟨β₁, ν₁, hd₁f, replace_bwd_of_eq_id hμ (hP₂ ▸ hd₂f) hβ₁ hν₁ hdom₂₁⟩
    · have hβm : 0 < min β₁ β₂ := by linarith [hν₁.trans (le_max_left ν₁ ν₂)]
      exact ⟨min β₁ β₂, max ν₁ ν₂,
        hd₁f.mono hμ le_rfl le_rfl hα (min_le_left _ _) hβm le_rfl (le_max_left _ _) hdom₁₁ hdom,
        hd₂f.mono hμ le_rfl le_rfl hα (min_le_right _ _) hβm le_rfl (le_max_right _ _)
          hdom₁₂ hdom⟩
  exact ⟨_, max K₁ K₂, α, β, θ, ν, hd₁b.prodEvol hd₂b⟩

/-- Corollary of `hasTwoSidedMuDichotomy_prodEvol_of_compatible` when the factor dichotomies
share nonuniformity exponents $(\theta, \nu)$. -/
theorem hasTwoSidedMuDichotomy_prodEvol_of_eq_nonunif {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} {P₁ : ℝ → E₁ →L[ℝ] E₁} {P₂ : ℝ → E₂ →L[ℝ] E₂}
    {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) {K₁ α₁ β₁ K₂ α₂ β₂ θ ν : ℝ}
    (h₁ : HasTwoSidedMuDichotomyWith Φ₁ P₁ μ K₁ α₁ β₁ θ ν)
    (h₂ : HasTwoSidedMuDichotomyWith Φ₂ P₂ μ K₂ α₂ β₂ θ ν) :
    HasTwoSidedMuDichotomy (prodEvol Φ₁ Φ₂) μ := by
  have hdom₁₁ := (hasTwoSidedMuDichotomyWith_iff.mp h₁).2.2.2.2.2.1
  have hdom₂₁ := (hasTwoSidedMuDichotomyWith_iff.mp h₁).2.2.2.2.2.2.1
  have hdom₁₂ := (hasTwoSidedMuDichotomyWith_iff.mp h₂).2.2.2.2.2.1
  have hdom₂₂ := (hasTwoSidedMuDichotomyWith_iff.mp h₂).2.2.2.2.2.2.1
  exact hasTwoSidedMuDichotomy_prodEvol_of_compatible hμ h₁ h₂
    (Or.inr (Or.inr (by
      rw [max_self]; rcases le_total α₁ α₂ with h | h <;> simp [h, hdom₁₁, hdom₁₂])))
    (Or.inr (Or.inr (by
      rw [max_self]; rcases le_total β₁ β₂ with h | h
      · simpa [h] using hdom₂₁
      · simpa [h] using hdom₂₂)))

/-- Converse restriction of a two-sided nonuniform $\mu$-dichotomy on
$(\Phi_1 \times \Phi_2)_{\gamma,\mu}$ to block-diagonal projections and factor dichotomies with
the same parameters. -/
theorem HasTwoSidedMuDichotomyWith.of_prodEvol {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} (hΦ₁ : IsInvertibleWholeLineEvol Φ₁)
    (hΦ₂ : IsInvertibleWholeLineEvol Φ₂) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ)
    {P : ℝ → (E₁ × E₂) →L[ℝ] (E₁ × E₂)} {γ K α β θ ν : ℝ}
    (hd : HasTwoSidedMuDichotomyWith (shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ) P μ K α β θ ν) :
    let P₁ : ℝ → E₁ →L[ℝ] E₁ := fun s ↦
      (ContinuousLinearMap.fst ℝ E₁ E₂).comp ((P s).comp (ContinuousLinearMap.inl ℝ E₁ E₂))
    let P₂ : ℝ → E₂ →L[ℝ] E₂ := fun s ↦
      (ContinuousLinearMap.snd ℝ E₁ E₂).comp ((P s).comp (ContinuousLinearMap.inr ℝ E₁ E₂))
    (∀ s : ℝ, P s = (P₁ s).prodMap (P₂ s)) ∧
    HasTwoSidedMuDichotomyWith (shiftedEvol Φ₁ μ γ) P₁ μ K α β θ ν ∧
    HasTwoSidedMuDichotomyWith (shiftedEvol Φ₂ μ γ) P₂ μ K α β θ ν := by
  intro P₁ P₂; have hΦ := hΦ₁.prodEvol hΦ₂
  rcases hasTwoSidedMuDichotomyWith_iff.mp hd with
    ⟨hK, hα, hβ, hθ, hν, hdom₁, hdom₂, hidem, hcomm, hfwd, hbwd⟩
  have hdiag : ∀ s : ℝ, P s = (P₁ s).prodMap (P₂ s) := fun s ↦ by
    have hS := nonuniformStableSubspace_eq_range_proj hΦ hμ hd s
    have hU := nonuniformUnstableSubspace_eq_ker_proj hΦ hμ hd s
    have hSU : ∀ {v w : E₁ × E₂},
        (∀ t, s ≤ t → ‖shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s w‖ ≤
          ‖shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s (P s v)‖) →
        (∀ t, t ≤ s → ‖shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s w‖ ≤
          ‖shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s (v - P s v)‖) → w = 0 := by
      intro v w hSw hUw
      obtain ⟨C₁, hC₁⟩ : P s v ∈ nonuniformStableSubspace (Dynamics.prodEvol Φ₁ Φ₂) μ γ s := by
        rw [hS]; exact ⟨v, rfl⟩
      obtain ⟨C₂, hC₂⟩ :
          v - P s v ∈ nonuniformUnstableSubspace (Dynamics.prodEvol Φ₁ Φ₂) μ γ s := by
        rw [hU]; change P s (v - P s v) = 0; rw [map_sub, idempotent_apply_self (hidem s), sub_self]
      obtain ⟨z, hz⟩ : w ∈ LinearMap.range (P s : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂)) :=
        hS ▸ ⟨C₁, fun t ht ↦ (hSw t ht).trans (hC₁ t ht)⟩
      have hk : w ∈ LinearMap.ker (P s : (E₁ × E₂) →ₗ[ℝ] (E₁ × E₂)) :=
        hU ▸ ⟨C₂, fun t ht ↦ (hUw t ht).trans (hC₂ t ht)⟩
      simpa [← hz, idempotent_apply_self (hidem s) z] using LinearMap.mem_ker.mp hk
    have h12 : ∀ v₁ : E₁, (P s (v₁, 0)).2 = 0 := fun v₁ ↦ congrArg Prod.snd <|
      hSU (v := (v₁, 0)) (w := (0, (P s (v₁, 0)).2))
        (fun t _ ↦ by simp [shiftedEvol_prodEvol, Prod.norm_def])
        (fun t _ ↦ by simp [shiftedEvol_prodEvol, Prod.norm_def])
    have h21 : ∀ v₂ : E₂, (P s (0, v₂)).1 = 0 := fun v₂ ↦ congrArg Prod.fst <|
      hSU (v := (0, v₂)) (w := ((P s (0, v₂)).1, 0))
        (fun t _ ↦ by simp [shiftedEvol_prodEvol, Prod.norm_def])
        (fun t _ ↦ by simp [shiftedEvol_prodEvol, Prod.norm_def])
    exact ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by
      rw [show (v₁, v₂) = (v₁, 0) + (0, v₂) by ext <;> simp, map_add]
      exact Prod.ext (by simp [P₁, h21 v₂]) (by simp [P₂, h12 v₁])
  have heqf : ∀ t s, (shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s).comp (P s) =
      ((shiftedEvol Φ₁ μ γ t s).comp (P₁ s)).prodMap ((shiftedEvol Φ₂ μ γ t s).comp (P₂ s)) :=
    fun t s ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by rw [hdiag s, shiftedEvol_prodEvol]; rfl
  have heqb : ∀ t s, (shiftedEvol (Dynamics.prodEvol Φ₁ Φ₂) μ γ t s).comp
        (ContinuousLinearMap.id ℝ (E₁ × E₂) - P s) =
      ((shiftedEvol Φ₁ μ γ t s).comp (ContinuousLinearMap.id ℝ E₁ - P₁ s)).prodMap
        ((shiftedEvol Φ₂ μ γ t s).comp (ContinuousLinearMap.id ℝ E₂ - P₂ s)) :=
    fun t s ↦ ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by rw [hdiag s, shiftedEvol_prodEvol]; rfl
  refine ⟨hdiag, hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK, hα, hβ, hθ, hν, hdom₁, hdom₂,
      fun t ↦ ContinuousLinearMap.ext fun x ↦ by
        simpa [hdiag t] using congrArg Prod.fst (DFunLike.congr_fun (hidem t).eq (x, 0)),
      fun t s ↦ ContinuousLinearMap.ext fun x ↦ by
        simpa [hdiag t, hdiag s, shiftedEvol_prodEvol] using
          congrArg Prod.fst (DFunLike.congr_fun (hcomm t s) (x, 0)),
      fun t s hst ↦ by
        have hf := hfwd t s hst; rw [heqf t s, norm_prodMap] at hf
        exact (le_max_left _ _).trans hf,
      fun t s hts ↦ by
        have hb := hbwd t s hts; rw [heqb t s, norm_prodMap] at hb
        exact (le_max_left _ _).trans hb⟩,
    hasTwoSidedMuDichotomyWith_iff.mpr ⟨hK, hα, hβ, hθ, hν, hdom₁, hdom₂,
      fun t ↦ ContinuousLinearMap.ext fun y ↦ by
        simpa [hdiag t] using congrArg Prod.snd (DFunLike.congr_fun (hidem t).eq (0, y)),
      fun t s ↦ ContinuousLinearMap.ext fun y ↦ by
        simpa [hdiag t, hdiag s, shiftedEvol_prodEvol] using
          congrArg Prod.snd (DFunLike.congr_fun (hcomm t s) (0, y)),
      fun t s hst ↦ by
        have hf := hfwd t s hst; rw [heqf t s, norm_prodMap] at hf
        exact (le_max_right _ _).trans hf,
      fun t s hts ↦ by
        have hb := hbwd t s hts; rw [heqb t s, norm_prodMap] at hb
        exact (le_max_right _ _).trans hb⟩⟩

/-- General direct-product spectrum inclusion
$\Sigma_{\mathrm{NU},\mu}(\Phi_1) \cup \Sigma_{\mathrm{NU},\mu}(\Phi_2) \subseteq
\Sigma_{\mathrm{NU},\mu}(\Phi_1 \times \Phi_2)$. -/
theorem twoSidedNonuniformSpectrum_union_subset_prodEvol {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} (hΦ₁ : IsInvertibleWholeLineEvol Φ₁)
    (hΦ₂ : IsInvertibleWholeLineEvol Φ₂) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    twoSidedNonuniformSpectrum Φ₁ μ ∪ twoSidedNonuniformSpectrum Φ₂ μ ⊆
      twoSidedNonuniformSpectrum (prodEvol Φ₁ Φ₂) μ := by
  rintro γ (h₁ | h₂) hprod <;>
    obtain ⟨P, K, α, β, θ, ν, hd⟩ := hasTwoSidedMuDichotomy_iff.mp hprod <;>
    obtain ⟨-, hd₁, hd₂⟩ := HasTwoSidedMuDichotomyWith.of_prodEvol hΦ₁ hΦ₂ hμ hd
  · exact h₁ ⟨_, K, α, β, θ, ν, hd₁⟩
  · exact h₂ ⟨_, K, α, β, θ, ν, hd₂⟩

/-- Exact product formula for the two-sided uniform $\mu$-dichotomy spectrum:
$\Sigma_{\mathrm{U},\mu}(\Phi_1 \times \Phi_2) =
\Sigma_{\mathrm{U},\mu}(\Phi_1) \cup \Sigma_{\mathrm{U},\mu}(\Phi_2)$. -/
theorem twoSidedUniformSpectrum_prodEvol {Φ₁ : ℝ → ℝ → E₁ →L[ℝ] E₁}
    {Φ₂ : ℝ → ℝ → E₂ →L[ℝ] E₂} (hΦ₁ : IsInvertibleWholeLineEvol Φ₁)
    (hΦ₂ : IsInvertibleWholeLineEvol Φ₂) {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    twoSidedUniformSpectrum (prodEvol Φ₁ Φ₂) μ =
      twoSidedUniformSpectrum Φ₁ μ ∪ twoSidedUniformSpectrum Φ₂ μ := by
  ext γ; constructor
  · intro hprod; by_contra hnot
    rw [mem_union, not_or, mem_twoSidedUniformSpectrum_iff, not_not,
      mem_twoSidedUniformSpectrum_iff, not_not] at hnot
    obtain ⟨⟨P₁, K₁, α₁, β₁, hd₁⟩, ⟨P₂, K₂, α₂, β₂, hd₂⟩⟩ := hnot
    have hα : max α₁ α₂ < 0 := max_lt
      (hasTwoSidedMuDichotomyWith_iff.mp hd₁).2.1 (hasTwoSidedMuDichotomyWith_iff.mp hd₂).2.1
    have hβ : 0 < min β₁ β₂ := lt_min
      (hasTwoSidedMuDichotomyWith_iff.mp hd₁).2.2.1 (hasTwoSidedMuDichotomyWith_iff.mp hd₂).2.2.1
    have hd₁' := hd₁.mono hμ le_rfl (le_max_left α₁ α₂) hα (min_le_left β₁ β₂) hβ
      le_rfl le_rfl (by linarith) (by linarith)
    have hd₂' := hd₂.mono hμ le_rfl (le_max_right α₁ α₂) hα (min_le_right β₁ β₂) hβ
      le_rfl le_rfl (by linarith) (by linarith)
    exact hprod (by rw [shiftedEvol_prodEvol]; exact ⟨fun s ↦ (P₁ s).prodMap (P₂ s),
      max K₁ K₂, max α₁ α₂, min β₁ β₂, hd₁'.prodEvol hd₂'⟩)
  · rintro (h₁ | h₂) ⟨P, K, α, β, hd⟩ <;>
      obtain ⟨-, hd₁, hd₂⟩ := HasTwoSidedMuDichotomyWith.of_prodEvol hΦ₁ hΦ₂ hμ hd
    · exact h₁ ⟨_, K, α, β, hd₁⟩
    · exact h₂ ⟨_, K, α, β, hd₂⟩

private lemma exp_div_exp_rpow (a b c : ℝ) :
    (Real.exp a / Real.exp b) ^ c = Real.exp (c * (a - b)) := by
  rw [← Real.exp_sub, ← Real.exp_mul, mul_comm]

private lemma isInvertibleWholeLineEvol_expDiff {f : ℝ → ℝ} (hf : Continuous f) :
    IsInvertibleWholeLineEvol (fun t s ↦ Real.exp (f t - f s) • ContinuousLinearMap.id ℝ ℝ) :=
  isInvertibleWholeLineEvol_iff.mpr
    ⟨fun _ ↦ by ext; simp, fun _ _ _ ↦ by
      ext; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, ← mul_assoc, ← Real.exp_add]; congr 2; ring,
     fun s v ↦ by
      simpa [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] using
        (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (f t - f s) * v)⟩

private lemma dichotomy_expDiff_id {f : ℝ → ℝ} {α θ : ℝ} (hα : α < 0) (hθ : 0 ≤ θ)
    (hdom : α + θ < 0) (hb : ∀ t s : ℝ, s ≤ t → f t - f s ≤ α * (t - s) + θ * |s|) :
    HasTwoSidedMuDichotomyWith
      (shiftedEvol (fun t s ↦ Real.exp (f t - f s) • ContinuousLinearMap.id ℝ ℝ) Real.exp 0)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) Real.exp 1 α 1 θ 0 := by
  refine hasTwoSidedMuDichotomyWith_iff.mpr
    ⟨le_rfl, hα, zero_lt_one, hθ, le_rfl, hdom, by norm_num,
      fun _ ↦ ContinuousLinearMap.id_comp _,
      fun _ _ ↦ by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
      fun t s hst ↦ ?_,
      fun _ _ _ ↦ by rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero,
        growthWeight_zero_exp]; positivity⟩
  rw [ContinuousLinearMap.comp_id, shiftedEvol_exp, neg_zero, zero_mul, Real.exp_zero, one_smul,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), exp_div_exp_rpow, growthWeight_exp,
    one_mul, ← Real.exp_add]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (Real.exp_le_exp.mpr (hb t s hst))

private lemma expDiff_bound_of_fwd {f : ℝ → ℝ} {K α θ t s : ℝ} (hK : 0 < K)
    (hfwd : ‖(shiftedEvol (fun a b ↦ Real.exp (f a - f b) • ContinuousLinearMap.id ℝ ℝ)
      Real.exp 0 t s).comp (ContinuousLinearMap.id ℝ ℝ)‖ ≤
      K * (Real.exp t / Real.exp s) ^ α * growthWeight Real.exp θ s) :
    f t - f s ≤ Real.log K + α * (t - s) + θ * |s| := by
  have hb := (ContinuousLinearMap.le_opNorm _ (1 : ℝ)).trans (mul_le_mul_of_nonneg_right hfwd
    (norm_nonneg (1 : ℝ)))
  conv_lhs at hb =>
    rw [ContinuousLinearMap.comp_id, shiftedEvol_exp, neg_zero, zero_mul, Real.exp_zero, one_smul]
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, norm_one, mul_one,
    Real.norm_of_nonneg (Real.exp_nonneg _), exp_div_exp_rpow, growthWeight_exp,
    ← Real.exp_log hK, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hb
  linarith

/-- Sharpness counterexample for direct-product nonuniform spectra:
$\Sigma_{\mathrm{NU},\exp}(\Phi_1) \cup \Sigma_{\mathrm{NU},\exp}(\Phi_2) \subsetneq
\Sigma_{\mathrm{NU},\exp}(\Phi_1 \times \Phi_2)$. -/
theorem exists_strict_subset_twoSidedNonuniformSpectrum_prodEvol :
    ∃ (Φ₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ) (Φ₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ),
      IsInvertibleWholeLineEvol Φ₁ ∧ IsInvertibleWholeLineEvol Φ₂ ∧
      (0 : ℝ) ∉ twoSidedNonuniformSpectrum Φ₁ Real.exp ∪
        twoSidedNonuniformSpectrum Φ₂ Real.exp ∧
      (0 : ℝ) ∈ twoSidedNonuniformSpectrum (prodEvol Φ₁ Φ₂) Real.exp ∧
      twoSidedNonuniformSpectrum Φ₁ Real.exp ∪ twoSidedNonuniformSpectrum Φ₂ Real.exp ⊂
        twoSidedNonuniformSpectrum (prodEvol Φ₁ Φ₂) Real.exp := by
  let f₁ : ℝ → ℝ := fun t ↦ -16 * t + 5 * t * Real.cos t
  let f₂ : ℝ → ℝ := fun t ↦ -2 * t
  let Φ₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun t s ↦ Real.exp (f₁ t - f₁ s) • ContinuousLinearMap.id ℝ ℝ
  let Φ₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun t s ↦ Real.exp (f₂ t - f₂ s) • ContinuousLinearMap.id ℝ ℝ
  have hΦ₁ := isInvertibleWholeLineEvol_expDiff (by fun_prop : Continuous f₁)
  have hΦ₂ := isInvertibleWholeLineEvol_expDiff (by fun_prop : Continuous f₂)
  have hd₁ : HasTwoSidedMuDichotomyWith (shiftedEvol Φ₁ Real.exp 0)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) Real.exp 1 (-11) 1 10 0 :=
    dichotomy_expDiff_id (by norm_num) (by norm_num) (by norm_num) fun t s hst ↦ by
      have habs : ∀ u : ℝ, |5 * u * Real.cos u| ≤ 5 * |u| := fun u ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) (by positivity)).trans_eq
          (mul_one _)
      have hct := (le_abs_self _).trans (habs t); have hcs := (neg_le_abs _).trans (habs s)
      have hat : |t| ≤ (t - s) + |s| := (show |t| = |(t - s) + s| by ring_nf).trans_le
        ((abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hst)]))
      dsimp [f₁]; linarith
  have hd₂ : HasTwoSidedMuDichotomyWith (shiftedEvol Φ₂ Real.exp 0)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) Real.exp 1 (-2) 1 0 0 :=
    dichotomy_expDiff_id (by norm_num) le_rfl (by norm_num) fun t s _ ↦ by dsimp [f₂]; linarith
  have hnot : (0 : ℝ) ∉ twoSidedNonuniformSpectrum Φ₁ Real.exp ∪
      twoSidedNonuniformSpectrum Φ₂ Real.exp := by
    rw [mem_union, not_or, mem_twoSidedNonuniformSpectrum_iff, not_not,
      mem_twoSidedNonuniformSpectrum_iff, not_not]
    exact ⟨⟨_, _, _, _, _, _, hd₁⟩, ⟨_, _, _, _, _, _, hd₂⟩⟩
  have hmem : (0 : ℝ) ∈ twoSidedNonuniformSpectrum (prodEvol Φ₁ Φ₂) Real.exp := by
    rw [mem_twoSidedNonuniformSpectrum_iff]; rintro ⟨P, K, α, β, θ, ν, hd⟩
    obtain ⟨-, hd₁', hd₂'⟩ :=
      HasTwoSidedMuDichotomyWith.of_prodEvol hΦ₁ hΦ₂ isTwoSidedGrowthRate_exp hd
    rw [twoSidedDichotomyProj_eq_of_dichotomy hΦ₁ isTwoSidedGrowthRate_exp hd₁' hd₁] at hd₁'
    rw [twoSidedDichotomyProj_eq_of_dichotomy hΦ₂ isTwoSidedGrowthRate_exp hd₂' hd₂] at hd₂'
    rcases hasTwoSidedMuDichotomyWith_iff.mp hd₁' with ⟨hK, -, -, -, -, hdom₁, -, -, -, hfwd₁, -⟩
    rcases hasTwoSidedMuDichotomyWith_iff.mp hd₂' with ⟨-, -, -, -, -, -, -, -, -, hfwd₂, -⟩
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hα_ge : -2 ≤ α := by
      by_contra hlt; push Not at hlt; set t : ℝ := (Real.log K + 1) / (-2 - α)
      have hb := expDiff_bound_of_fwd hK_pos (hfwd₂ t 0
        (div_nonneg (add_nonneg (Real.log_nonneg hK) zero_le_one) (by linarith)))
      have hmul : (-2 - α) * t = Real.log K + 1 := mul_div_cancel₀ _ (by linarith)
      dsimp [f₂] at hb; simp only [abs_zero, mul_zero, sub_zero, add_zero] at hb; linarith
    have hθ_ge : 10 ≤ θ := by
      by_contra hlt; push Not at hlt
      obtain ⟨k, hk⟩ :=
        exists_nat_gt ((Real.log K + (α + 11) * Real.pi) / ((10 - θ) * Real.pi))
      set sk : ℝ := (2 * (k : ℝ) + 1) * Real.pi; set tk : ℝ := sk + Real.pi
      have hcos_s : Real.cos sk = -1 := by
        rw [show sk = Real.pi + (k : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_pi]
      have hcos_t : Real.cos tk = 1 := by
        rw [show tk = 0 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by dsimp [tk, sk]; push_cast; ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_zero]
      have hb := expDiff_bound_of_fwd hK_pos (hfwd₁ tk sk (by dsimp [tk]; linarith [Real.pi_pos]))
      rw [show f₁ tk - f₁ sk = -11 * Real.pi + 10 * sk by
          dsimp [f₁]; rw [hcos_t, hcos_s]; dsimp [tk]; ring,
        show tk - sk = Real.pi by dsimp [tk]; ring,
        abs_of_pos (mul_pos (by positivity) Real.pi_pos)] at hb
      have h1 := (div_lt_iff₀ (mul_pos (by linarith) Real.pi_pos)).mp hk
      have h2 : (k : ℝ) * ((10 - θ) * Real.pi) ≤ (10 - θ) * sk := by
        simpa [sk, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) (mul_pos (sub_pos.mpr hlt) Real.pi_pos).le
      linarith
    linarith
  exact ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hnot, hmem, ssubset_iff_subset_ne.mpr
    ⟨twoSidedNonuniformSpectrum_union_subset_prodEvol hΦ₁ hΦ₂ isTwoSidedGrowthRate_exp,
      fun heq ↦ hnot (heq ▸ hmem)⟩⟩

end ProductSpectrum

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any nontrivial real normed space $E$, the two-sided nonuniform exponential dichotomy
spectrum of `expContractionEvol` is $\{-1\}$. -/
theorem twoSidedNonuniformSpectrum_expContractionEvol [Nontrivial E] :
    twoSidedNonuniformSpectrum (expContractionEvol (X := E)) Real.exp = {-1} := by
  ext γ; simp only [mem_singleton_iff]; constructor
  · intro hγ; by_contra hne
    have hsh : ∀ t s : ℝ, shiftedEvol (expContractionEvol (X := E)) Real.exp γ t s =
        Real.exp (-(γ + 1) * (t - s)) • ContinuousLinearMap.id ℝ E := fun t s ↦ by
      rw [shiftedEvol_exp, expContractionEvol_def, smul_smul, ← Real.exp_add]; congr 2; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine hγ ⟨0, 1, -1, -(γ + 1), 0, 0, hasTwoSidedMuDichotomyWith_iff.mpr
        ⟨le_rfl, by norm_num, by linarith, le_rfl, le_rfl, by norm_num, by linarith,
          fun _ ↦ ContinuousLinearMap.zero_comp _, fun _ _ ↦ by simp,
          fun _ _ _ ↦ by
            rw [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
            positivity,
          fun t s _ ↦ ?_⟩⟩
      simp only [Pi.zero_apply, sub_zero, ContinuousLinearMap.comp_id, hsh, norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _), growthWeight_zero_exp, mul_one, one_mul,
        exp_div_exp_rpow]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
    · refine hγ ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, 1, -(γ + 1), 1, 0, 0,
        hasTwoSidedMuDichotomyWith_iff.mpr ⟨le_rfl, by linarith, zero_lt_one, le_rfl, le_rfl,
          by linarith, by norm_num, fun _ ↦ ContinuousLinearMap.id_comp _,
          fun _ _ ↦ by rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id],
          fun t s _ ↦ ?_, fun _ _ _ ↦ by
            rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero, growthWeight_zero_exp]
            positivity⟩⟩
      rw [ContinuousLinearMap.comp_id, hsh, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
        growthWeight_zero_exp, mul_one, one_mul, exp_div_exp_rpow]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  · rintro rfl; rw [mem_twoSidedNonuniformSpectrum_iff]
    have heq : shiftedEvol (expContractionEvol (X := E)) Real.exp (-1) =
        fun _ _ ↦ ContinuousLinearMap.id ℝ E := by
      ext t s v; simp only [shiftedEvol_exp, smul_apply, expContractionEvol_apply, smul_smul,
        ← Real.exp_add, show -(-1 : ℝ) * (t - s) + -(t - s) = 0 by ring, Real.exp_zero,
        one_smul, ContinuousLinearMap.id_apply]
    rw [heq]; exact not_hasTwoSidedMuDichotomy_id isTwoSidedGrowthRate_exp

end Witnesses

end Dynamics
