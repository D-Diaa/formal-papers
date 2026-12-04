module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Counting

/-!
# Strict Parameter Monotonicity and Birman--Schwinger Threshold Couplings

Completion of `\label{thm:birman-schwinger-minimax}`(iv)--(v): strict parameter monotonicity of
`LinearPMap.pencilMinimax` (`μ_n(γ)`) below the free bottom on `(0, γ₀]` and the Birman--Schwinger
threshold couplings `LinearPMap.birmanSchwingerThreshold` (`γ_n^*`).

## Main declarations

* `LinearPMap.pencilMinimax_strictMonoOn_of_lt_free`, `LinearPMap.pencilMinimax_strictMonoOn`
* `LinearPMap.birmanSchwingerThreshold`, `LinearPMap.birmanSchwingerThreshold_def`,
  `LinearPMap.birmanSchwingerThreshold_eq_ite`
* `LinearPMap.birmanSchwingerThreshold_nonneg`, `LinearPMap.birmanSchwingerThreshold_le_div`,
  `LinearPMap.birmanSchwingerThreshold_anti`
* `LinearPMap.pencilMinimax_one_lt_zero_iff`, `LinearPMap.pencilMinimax_lt_zero_iff_lt_threshold`,
  `LinearPMap.pencilMinimax_birmanSchwingerThreshold`,
  `LinearPMap.ker_birmanSchwingerPencil_threshold_ne_bot`,
  `LinearPMap.birmanSchwingerThreshold_eq_iff`,
  `LinearPMap.birmanSchwingerThreshold_eq_sSup_nonpos`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section StrictMonoAndThresholds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existence of a subspace `V : Submodule ℝ H` of dimension `≤ n` on whose orthogonal complement
the quadratic form of `birmanSchwingerPencil A S γ` is bounded below by `pencilMinimax A S n γ`. -/
lemma exists_subspace_finrank_le_quad_ge_pencilMinimax {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ : ℝ} (hγ : 0 < γ) {n : ℕ}
    (hμ : pencilMinimax A S n γ < 0 ∨
      (pencilMinimax A S n γ < ε ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) ∨
      ((pencilEssentialSpectrum A).Nonempty ∧ pencilMinimax A S n γ < pencilEssentialInf A)) :
    ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ n ∧
      ∀ x : A.domain, (x : H) ∈ Vᗮ →
        pencilMinimax A S n γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ := by
  classical
  let P := birmanSchwingerPencil A S γ
  by_cases hfd : FiniteDimensional ℝ H
  · obtain ⟨hdom_top, b, ev, hev_mono, hb_eig, hmin_lt, hmin_ge_zero, _, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
    let d := Module.finrank ℝ H
    have hn_lt_d : n < d := by
      rcases hμ with hlt0 | ⟨_, hfd_n⟩ | ⟨⟨lam, c, _, _, hmem⟩, _⟩
      · by_contra hge; linarith [hmin_ge_zero n (not_lt.mp hge)]
      · exact hfd_n hfd
      · exfalso
        have : FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
          finiteDimensional_complexifyL2_iff.mpr hfd
        rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
          ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at hmem
        exact hmem
    let v : Fin n → H := fun j ↦ b ⟨j.1, lt_trans j.2 hn_lt_d⟩
    have hv_orth : Orthonormal ℝ v :=
      ⟨fun j ↦ b.orthonormal.1 ⟨j.1, lt_trans j.2 hn_lt_d⟩,
        fun {i j} hij ↦ b.orthonormal.2 (by intro h; exact hij (Fin.ext (Fin.mk.inj h)))⟩
    let V : Submodule ℝ H := Submodule.span ℝ (Set.range v)
    have hV_fd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
    have hV_dim : Module.finrank ℝ V = n := by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
    refine ⟨V, hV_fd, hV_dim.le, fun x hxV ↦ ?_⟩
    rw [hmin_lt n hn_lt_d]
    let cr : Fin d → ℝ := fun i ↦ b.repr (x : H) i
    have hrepr0 : ∀ (i : Fin d), i.1 < n → cr i = 0 := fun i hi ↦ by
      dsimp [cr]; rw [b.repr_apply_apply]
      exact (Submodule.mem_orthogonal V (x : H)).mp hxV (b i)
        (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
    have hx_sum : (x : H) = ∑ i : Fin d, cr i • b i := (b.sum_repr (x : H)).symm
    have hdom_mem : ∀ u : H, u ∈ P.domain := fun u ↦ by
      change u ∈ A.domain; rw [hdom_top]; exact Submodule.mem_top
    let T : H →ₗ[ℝ] H :=
      { toFun := fun u ↦ P ⟨u, hdom_mem u⟩
        map_add' := fun u w ↦ P.map_add ⟨u, hdom_mem u⟩ ⟨w, hdom_mem w⟩
        map_smul' := fun r u ↦ P.map_smul r ⟨u, hdom_mem u⟩ }
    have hPx : P x = ∑ i : Fin d, (cr i * ev i) • b i := by
      have hx_sub : (⟨x.1, x.2⟩ : P.domain) = ⟨(x : H), hdom_mem (x : H)⟩ := rfl
      change P ⟨x.1, x.2⟩ = _
      rw [hx_sub]
      change T (x : H) = _
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨_, hPi⟩ := hb_eig i
      have hb_eq : T (b i) = ev i • b i := hPi
      rw [T.map_smul, hb_eq, smul_smul]
    have hnorm : ‖(x : H)‖ ^ 2 = ∑ i : Fin d, (cr i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hx_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero,
          mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    have hinner : ⟪(x : H), P x⟫_ℝ = ∑ i : Fin d, (cr i) ^ 2 * ev i := by
      rw [hPx, hx_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero,
          mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    rw [hnorm, hinner, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i.1 < n
    · rw [hrepr0 i hi]; norm_num
    · have hni : (⟨n, hn_lt_d⟩ : Fin d) ≤ i := Fin.mk_le_mk.mpr (not_lt.mp hi)
      nlinarith [sq_nonneg (cr i), hev_mono hni]
  · have hμ' : pencilMinimax A S n γ < ε ∨
        ((pencilEssentialSpectrum A).Nonempty ∧ pencilMinimax A S n γ < pencilEssentialInf A) := by
      rcases hμ with hlt0 | ⟨hltε, _⟩ | hess
      · exact Or.inl (lt_trans hlt0 hε)
      · exact Or.inl hltε
      · exact Or.inr hess
    let Λ := pencilMinimax A S n γ
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) + 1
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have hΛc : 0 < Λ + c := by
      have : -Λ ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ)) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      dsimp [c]; linarith
    have ha_ess := neg_inv_lt_essentialInf_neg_resolvent hfd hA hε hA_gap hAinv_left hS hcomp
      hγ hc_bd hΛc hμ'
    have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
    have hδL : 0 < ε + c - γ⁻¹ * ‖S.comp S‖ := by linarith
    have hgapL : ∀ x : P.domain,
        (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
      intro x; let xA : A.domain := ⟨x.1, x.2⟩
      have hg := hA_gap xA
      have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by
        calc ⟪(x : H), S (S x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
          _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
          _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
      rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
      change _ ≤ c * ‖(x : H)‖ ^ 2 + (⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ)
      linarith
    obtain ⟨hc_res, hW_sa, hW_pos, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
    have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
      mt finiteDimensional_complexifyL2_iff.mp hfd
    let W : H →L[ℝ] H := -P.resolvent (-c)
    let T := -W.complexifyL2
    have hT_sa : IsSelfAdjoint T :=
      (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
    obtain ⟨hfin, hcorr⟩ := realSpectrum_neg_resolvent_below_correspondence hfd
      hP_sa.isFormalAdjoint hc_res hW_sa hW_pos hΛc ha_ess
    obtain ⟨_, hsum_eq, hsub_eq, hfd_sup, hdim_sup⟩ := hcorr hfin
    let V_R : Submodule ℝ H := ⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker
    have : FiniteDimensional ℝ V_R := hfd_sup
    have hVR_le : Module.finrank ℝ V_R ≤ n := by
      have hnot_lt : ¬ (n < Module.finrank ℝ V_R) := by
        rw [hdim_sup, ← hsum_eq,
          ← ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
            hHC hT_sa ha_ess n,
          ← pencilMinimax_lt_iff_courantMinimax_lt hfd hA hA_gap hAinv_mem hAinv_right hS hγ
            hc_bd hΛc ha_ess n]
        exact lt_irrefl _
      exact not_lt.mp hnot_lt
    have hVR_dom : ∀ v ∈ V_R, v ∈ P.domain := by
      have hle : V_R ≤ P.domain := iSup₂_le fun lam _ u hu ↦ by
        obtain ⟨xu, rfl, -⟩ := LinearPMap.mem_ker_iff.mp hu
        exact (subScalar_domain P lam) ▸ xu.2
      exact fun v hv ↦ hle hv
    have hVR_inv : ∀ v (hv : v ∈ V_R), P ⟨v, hVR_dom v hv⟩ ∈ V_R := by
      intro v hv
      have hP0 : P ⟨0, P.domain.zero_mem⟩ ∈ V_R := by
        rw [show (⟨0, P.domain.zero_mem⟩ : P.domain) = 0 from rfl, P.map_zero]
        exact V_R.zero_mem
      let Pv_sub : Submodule ℝ H :=
        { carrier := {u : H | ∃ hdom : u ∈ P.domain, P ⟨u, hdom⟩ ∈ V_R}
          zero_mem' := ⟨P.domain.zero_mem, hP0⟩
          add_mem' := fun {a b} ⟨hx, hPx⟩ ⟨hy, hPy⟩ ↦ ⟨P.domain.add_mem hx hy, by
            change P.toFun (⟨a, hx⟩ + ⟨b, hy⟩) ∈ V_R
            rw [P.toFun.map_add]; exact V_R.add_mem hPx hPy⟩
          smul_mem' := fun r x ⟨hx, hPx⟩ ↦ ⟨P.domain.smul_mem r hx, by
            change P.toFun (r • ⟨x, hx⟩) ∈ V_R
            rw [P.toFun.map_smul]; exact V_R.smul_mem r hPx⟩ }
      have hle : V_R ≤ Pv_sub := iSup₂_le fun lam hlam u hu ↦ by
        obtain ⟨xu, rfl, hxu⟩ := LinearPMap.mem_ker_iff.mp hu
        rw [subScalar_apply, sub_eq_zero] at hxu
        have hdom : (xu : H) ∈ P.domain := (subScalar_domain P lam) ▸ xu.2
        refine ⟨hdom, ?_⟩
        have hPu : P ⟨xu.1, hdom⟩ = lam • (xu : H) := hxu
        rw [hPu]
        exact V_R.smul_mem lam ((le_iSup₂ (f := fun l (_ : l ∈ hfin.toFinset) ↦
          (P.subScalar l).ker) lam hlam) hu)
      exact (hle hv).2
    have hres_bd : ∀ y ∈ V_Rᗮ, ⟪y, W y⟫_ℝ ≤ (Λ + c)⁻¹ * ‖y‖ ^ 2 := fun y hy ↦ by
      have hyC : toLp 2 (Complexification.ofReal y) ∈
          (ContinuousLinearMap.spectralSubspaceBelow T hT_sa (-(Λ + c)⁻¹))ᗮ := by
        rw [show ContinuousLinearMap.spectralSubspaceBelow T hT_sa (-(Λ + c)⁻¹) =
          V_R.complexifyL2 from hsub_eq, orthogonal_complexifyL2_eq, Submodule.mem_complexifyL2]
        exact ⟨by simpa using hy, by simp⟩
      have hre := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
        T hT_sa (-(Λ + c)⁻¹) hyC
      rw [WithLp.complexification_norm_toLp_ofReal] at hre
      have hre_val : (⟪T (toLp 2 (Complexification.ofReal y)),
          toLp 2 (Complexification.ofReal y)⟫_ℂ).re = -⟪y, W y⟫_ℝ := by
        change (⟪(-W.complexifyL2) (toLp 2 (Complexification.ofReal y)),
          toLp 2 (Complexification.ofReal y)⟫_ℂ).re = -⟪y, W y⟫_ℝ
        rw [_root_.neg_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal, inner_neg_left,
          Complex.neg_re, WithLp.complexification_re_inner]
        simp [real_inner_comm (W y)]
      rw [hre_val] at hre; linarith
    refine ⟨V_R, hfd_sup, hVR_le, fun x hxV ↦ ?_⟩
    have hq := quad_lower_of_resolvent_bound hP_sa.isFormalAdjoint hc_res hW_sa hW_pos
      hVR_dom hVR_inv (inv_pos.mpr hΛc) hres_bd x hxV
    rw [inv_inv, add_sub_cancel_right] at hq
    exact hq

/-- **Strict parameter monotonicity below the free bottom**
(`\label{thm:birman-schwinger-minimax}`(iv)):
Fix `n : ℕ` and `0 < γ₀`. Suppose `pencilMinimax A S n γ₀ < pencilSubspaceRayleighInf A ⊤` and
`pencilMinimax A S n γ₀` satisfies any of the discrete-spectrum conditions:
- `pencilMinimax A S n γ₀ < 0`,
- `pencilMinimax A S n γ₀ < ε` and `(FiniteDimensional ℝ H → n < Module.finrank ℝ H)`, or
- `(pencilEssentialSpectrum A).Nonempty` and `pencilMinimax A S n γ₀ < pencilEssentialInf A`.
Then `γ ↦ pencilMinimax A S n γ` is strictly increasing on `Set.Ioc 0 γ₀`. -/
theorem pencilMinimax_strictMonoOn_of_lt_free {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {n : ℕ} {γ₀ : ℝ}
    (hfree : pencilMinimax A S n γ₀ < pencilSubspaceRayleighInf A ⊤)
    (hdisc : pencilMinimax A S n γ₀ < 0 ∨
      (pencilMinimax A S n γ₀ < ε ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) ∨
      ((pencilEssentialSpectrum A).Nonempty ∧ pencilMinimax A S n γ₀ < pencilEssentialInf A)) :
    StrictMonoOn (pencilMinimax A S n) (Set.Ioc 0 γ₀) := by
  intro γ₁ ⟨hγ₁_pos, _⟩ γ₂ ⟨hγ₂_pos, hγ₂_le⟩ hlt
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  have hμ₁_le_₀ : pencilMinimax A S n γ₁ ≤ pencilMinimax A S n γ₀ :=
    pencilMinimax_mono_param hA_gap hAinv_mem hAinv_right hS n hγ₁_pos (hlt.le.trans hγ₂_le)
  have hμ₂_le_₀ : pencilMinimax A S n γ₂ ≤ pencilMinimax A S n γ₀ :=
    pencilMinimax_mono_param hA_gap hAinv_mem hAinv_right hS n hγ₂_pos hγ₂_le
  have hdisc₁ : pencilMinimax A S n γ₁ < 0 ∨
      (pencilMinimax A S n γ₁ < ε ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) ∨
      ((pencilEssentialSpectrum A).Nonempty ∧ pencilMinimax A S n γ₁ < pencilEssentialInf A) := by
    rcases hdisc with h0 | ⟨hε', hfd⟩ | ⟨hne, hess⟩
    · exact Or.inl (hμ₁_le_₀.trans_lt h0)
    · exact Or.inr (Or.inl ⟨hμ₁_le_₀.trans_lt hε', hfd⟩)
    · exact Or.inr (Or.inr ⟨hne, hμ₁_le_₀.trans_lt hess⟩)
  obtain ⟨V, hV_fd, hV_dim, hquad_V⟩ := exists_subspace_finrank_le_quad_ge_pencilMinimax
    hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp hγ₁_pos hdisc₁
  have := hV_fd
  obtain ⟨Λ₂, hμ₂_lt_Λ₂, hΛ₂_cond⟩ : ∃ Λ₂ : ℝ, pencilMinimax A S n γ₂ < Λ₂ ∧
      (Λ₂ ≤ 0 ∨ (Λ₂ < ε ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) ∨
        ((pencilEssentialSpectrum A).Nonempty ∧ Λ₂ < pencilEssentialInf A)) := by
    rcases hdisc with h0 | ⟨hε', hfd⟩ | ⟨hne, hess⟩
    · exact ⟨0, hμ₂_le_₀.trans_lt h0, Or.inl le_rfl⟩
    · exact ⟨(pencilMinimax A S n γ₂ + ε) / 2, by linarith,
        Or.inr (Or.inl ⟨by linarith, hfd⟩)⟩
    · exact ⟨(pencilMinimax A S n γ₂ + pencilEssentialInf A) / 2, by linarith,
        Or.inr (Or.inr ⟨hne, by linarith⟩)⟩
  obtain ⟨e, he_orth, he_eig⟩ := exists_orthonormal_eigenvectors_pencilMinimax hA hε hA_gap
    hAinv_mem hAinv_right hAinv_left hS hcomp hγ₂_pos hμ₂_lt_Λ₂ hΛ₂_cond
  let W₂ : Submodule ℝ H := Submodule.span ℝ (Set.range fun i ↦ (e i : H))
  have : FiniteDimensional ℝ W₂ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW₂_dim : Module.finrank ℝ W₂ = n + 1 := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  have hW₂_dom : ∀ y ∈ W₂, y ∈ A.domain := fun y hy ↦
    Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ (e i).2) A.domain.zero_mem
      (fun _ _ _ _ h1 h2 ↦ A.domain.add_mem h1 h2) (fun r _ _ h1 ↦ A.domain.smul_mem r h1) hy
  have hquad_W₂ : ∀ x : A.domain, (x : H) ∈ W₂ →
      ⟪(x : H), birmanSchwingerPencil A S γ₂ x⟫_ℝ ≤ pencilMinimax A S n γ₂ * ‖(x : H)‖ ^ 2 := by
    intro x hxW
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
    let P₂ := birmanSchwingerPencil A S γ₂
    let eP : Fin (n + 1) → P₂.domain := fun i ↦ ⟨(e i).1, (e i).2⟩
    let xP : P₂.domain := ⟨x.1, x.2⟩
    have hx_eq : xP = ∑ i, c i • eP i := Subtype.ext (by simpa [xP, eP] using hc.symm)
    have hLx : birmanSchwingerPencil A S γ₂ x =
        ∑ i, (c i * pencilMinimax A S i γ₂) • (e i : H) := by
      change P₂.toFun xP = _
      rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heP : P₂.toFun (eP i) = pencilMinimax A S i γ₂ • (e i : H) := he_eig i
      rw [P₂.toFun.map_smul, heP, smul_smul]
    have hcoe : (x : H) = ∑ i, c i • (e i : H) := hc.symm
    have hnorm : ‖(x : H)‖ ^ 2 = ∑ i, (c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hcoe, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_orth.1 i]
      ring
    have hinner : ⟪(x : H), birmanSchwingerPencil A S γ₂ x⟫_ℝ =
        ∑ i, (c i) ^ 2 * pencilMinimax A S i γ₂ := by
      rw [hLx, hcoe, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_orth.1 i]
      ring
    rw [hinner, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le := pencilMinimax_mono_index hAinv_mem hAinv_right S γ₂ (Nat.lt_succ_iff.mp i.2)
    nlinarith [sq_nonneg (c i)]
  obtain ⟨u, huW, huV, hu1⟩ := exists_mem_domain_orthogonal_unit_of_lt
    (A := A) (W := W₂) (V := V) (by omega) hW₂_dom
  have hlo₁ : pencilMinimax A S n γ₁ ≤ ⟪(u : H), birmanSchwingerPencil A S γ₁ u⟫_ℝ := by
    simpa [hu1] using hquad_V u huV
  have hhi₂ : ⟪(u : H), birmanSchwingerPencil A S γ₂ u⟫_ℝ ≤ pencilMinimax A S n γ₂ := by
    simpa [hu1] using hquad_W₂ u huW
  have hA_ge_free : pencilSubspaceRayleighInf A ⊤ ≤ ⟪(u : H), A u⟫_ℝ := by
    rw [pencilSubspaceRayleighInf_def]
    have htop_mem : (u : H) ∈ (⊤ : Submodule ℝ H) := Submodule.mem_top
    refine csInf_le ?_ ⟨u, htop_mem, hu1, rfl⟩
    refine ⟨ε, ?_⟩
    rintro _ ⟨x, -, hx1, rfl⟩
    simpa [hx1] using hA_gap x
  have hL₂_expand : ⟪(u : H), birmanSchwingerPencil A S γ₂ u⟫_ℝ =
      ⟪(u : H), A u⟫_ℝ - γ₂⁻¹ * ‖S (u : H)‖ ^ 2 := by
    have hap := birmanSchwingerPencil_apply A S γ₂ ⟨u.1, u.2⟩
    change birmanSchwingerPencil A S γ₂ u = A u - γ₂⁻¹ • S (S (u : H)) at hap
    rw [hap, inner_sub_right, real_inner_smul_right,
      ← hS_sym (u : H) (S (u : H)), real_inner_self_eq_norm_sq]
  have hL₁_expand : ⟪(u : H), birmanSchwingerPencil A S γ₁ u⟫_ℝ =
      ⟪(u : H), A u⟫_ℝ - γ₁⁻¹ * ‖S (u : H)‖ ^ 2 := by
    have hap := birmanSchwingerPencil_apply A S γ₁ ⟨u.1, u.2⟩
    change birmanSchwingerPencil A S γ₁ u = A u - γ₁⁻¹ • S (S (u : H)) at hap
    rw [hap, inner_sub_right, real_inner_smul_right,
      ← hS_sym (u : H) (S (u : H)), real_inner_self_eq_norm_sq]
  have hSu_pos : 0 < ‖S (u : H)‖ ^ 2 := by
    have hprod_pos : 0 < γ₂⁻¹ * ‖S (u : H)‖ ^ 2 := by linarith
    exact pos_of_mul_pos_right hprod_pos (inv_nonneg.mpr hγ₂_pos.le)
  have hinv_lt : γ₂⁻¹ < γ₁⁻¹ := inv_strictAnti₀ hγ₁_pos hlt
  have hstrict : ⟪(u : H), birmanSchwingerPencil A S γ₁ u⟫_ℝ <
      ⟪(u : H), birmanSchwingerPencil A S γ₂ u⟫_ℝ := by
    rw [hL₁_expand, hL₂_expand]
    nlinarith
  exact hlo₁.trans_lt (hstrict.trans_le hhi₂)

/-- **Strict parameter monotonicity below the gap `ε`**
(`\label{thm:birman-schwinger-minimax}`(iv)):
whenever `pencilMinimax A S n γ₀ < ε` and either `pencilMinimax A S n γ₀ < 0` or
`(FiniteDimensional ℝ H → n < Module.finrank ℝ H)`, `pencilMinimax A S n` is strictly increasing on
`Set.Ioc 0 γ₀`. -/
theorem pencilMinimax_strictMonoOn {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {n : ℕ} {γ₀ : ℝ}
    (h_lt_ε : pencilMinimax A S n γ₀ < ε)
    (h_cond : pencilMinimax A S n γ₀ < 0 ∨ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) :
    StrictMonoOn (pencilMinimax A S n) (Set.Ioc 0 γ₀) := by
  have hn_dim : FiniteDimensional ℝ H → n < Module.finrank ℝ H := by
    rcases h_cond with hlt0 | hfd_n
    · intro hfd
      obtain ⟨_, _, _, _, _, _, hmin_ge_zero, _, _⟩ :=
        finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ₀
      by_contra hge
      linarith [hmin_ge_zero n (not_lt.mp hge)]
    · exact hfd_n
  have hnt : Nontrivial H := by
    by_contra hsub
    have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hsub
    have h0 := hn_dim inferInstance
    rw [Module.finrank_zero_of_subsingleton] at h0
    omega
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u; have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1; exact h1.symm.trans h2
  obtain ⟨y, hy0⟩ := exists_ne (0 : H)
  have hAy0 : Ainv y ≠ 0 := fun h0 ↦ hy0 (hinj (by rw [h0, Ainv.map_zero]))
  let x₀ : A.domain := ⟨‖Ainv y‖⁻¹ • Ainv y, A.domain.smul_mem _ (hAinv_mem y)⟩
  have hx₀1 : ‖(x₀ : H)‖ = 1 := by
    change ‖‖Ainv y‖⁻¹ • Ainv y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAy0)]
  have hε_le_free : ε ≤ pencilSubspaceRayleighInf A ⊤ := by
    rw [pencilSubspaceRayleighInf_def]
    refine le_csInf ⟨_, x₀, Submodule.mem_top, hx₀1, rfl⟩ ?_
    rintro _ ⟨x, -, hx1, rfl⟩
    simpa [hx1] using hA_gap x
  exact pencilMinimax_strictMonoOn_of_lt_free hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS
    hcomp (h_lt_ε.trans_le hε_le_free) (Or.inr (Or.inl ⟨h_lt_ε, hn_dim⟩))

/-- The `n`-th **Birman--Schwinger threshold coupling** `γ_n^*`
(`\label{def:birman-schwinger-pencil}`(iv)): `0` if `pencilMinimax A S n γ ≥ 0` for all `γ > 0`,
and `sSup {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}` otherwise. -/
def birmanSchwingerThreshold (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ) : ℝ :=
  sSup {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}

omit [CompleteSpace H] in
/-- Definitional unfolding of `LinearPMap.birmanSchwingerThreshold`. -/
theorem birmanSchwingerThreshold_def (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ) :
    birmanSchwingerThreshold A S n = sSup {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0} := (rfl)

omit [CompleteSpace H] in
/-- Piecewise characterization matching `\label{def:birman-schwinger-pencil}`(iv):
`birmanSchwingerThreshold A S n` is `0` when `{γ > 0 | μ_n(γ) < 0}` is empty and its `sSup`
otherwise. -/
theorem birmanSchwingerThreshold_eq_ite (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (n : ℕ)
    [Decidable {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}.Nonempty] :
    birmanSchwingerThreshold A S n =
      if {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}.Nonempty then
        sSup {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}
      else 0 := by
  rw [birmanSchwingerThreshold_def]
  split_ifs with hne
  · rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Boundedness above of `{γ > 0 | pencilMinimax A S n γ < 0}` by `‖S.comp S‖ / ε`. -/
lemma bddAbove_birmanSchwingerThresholdSet {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (n : ℕ) :
    BddAbove {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0} := by
  refine ⟨‖S.comp S‖ / ε, fun γ ⟨hγ, hlt⟩ ↦ ?_⟩
  have hn_dim : FiniteDimensional ℝ H → n < Module.finrank ℝ H := fun hfd ↦ by
    obtain ⟨_, _, _, _, _, _, hmin_ge_zero, _, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
    by_contra hge
    linarith [hmin_ge_zero n (not_lt.mp hge)]
  have hlo := le_pencilMinimax_of_lt_finrank hA_gap hAinv_mem hAinv_right S hn_dim hγ
  have hlt' : ε < γ⁻¹ * ‖S.comp S‖ := by linarith
  rw [inv_mul_eq_div, lt_div_iff₀ hγ] at hlt'
  exact (le_div_iff₀ hε).mpr (by linarith)

/-- Every Birman--Schwinger threshold is nonnegative and bounded above by `‖S.comp S‖ / ε`. -/
theorem birmanSchwingerThreshold_nonneg {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (n : ℕ) :
    0 ≤ birmanSchwingerThreshold A S n := by
  rw [birmanSchwingerThreshold_def]
  by_cases hne : {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}.Nonempty
  · obtain ⟨γ, hγ, hlt⟩ := hne
    exact hγ.le.trans (le_csSup
      (bddAbove_birmanSchwingerThresholdSet hA hε hA_gap hAinv_mem hAinv_right hS n) ⟨hγ, hlt⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Upper bound `birmanSchwingerThreshold A S n ≤ ‖S.comp S‖ / ε`. -/
theorem birmanSchwingerThreshold_le_div {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (n : ℕ) :
    birmanSchwingerThreshold A S n ≤ ‖S.comp S‖ / ε := by
  rw [birmanSchwingerThreshold_def]
  by_cases hne : {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}.Nonempty
  · refine csSup_le hne fun γ ⟨hγ, hlt⟩ ↦ ?_
    have hn_dim : FiniteDimensional ℝ H → n < Module.finrank ℝ H := fun hfd ↦ by
      obtain ⟨_, _, _, _, _, _, hmin_ge_zero, _, _⟩ :=
        finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
      by_contra hge
      linarith [hmin_ge_zero n (not_lt.mp hge)]
    have hlo := le_pencilMinimax_of_lt_finrank hA_gap hAinv_mem hAinv_right S hn_dim hγ
    have hlt' : ε < γ⁻¹ * ‖S.comp S‖ := by linarith
    rw [inv_mul_eq_div, lt_div_iff₀ hγ] at hlt'
    exact (le_div_iff₀ hε).mpr (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact div_nonneg (norm_nonneg _) hε.le

/-- **Antitonicity of `birmanSchwingerThreshold`** (`\label{thm:birman-schwinger-minimax}`(v)):
`n ≤ m → birmanSchwingerThreshold A S m ≤ birmanSchwingerThreshold A S n`. -/
theorem birmanSchwingerThreshold_anti {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) :
    Antitone (birmanSchwingerThreshold A S) := by
  intro n m hnm
  have hsub : {γ : ℝ | 0 < γ ∧ pencilMinimax A S m γ < 0} ⊆
      {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0} := fun γ ⟨hγ, hlt⟩ ↦
    ⟨hγ, (pencilMinimax_mono_index hAinv_mem hAinv_right S γ hnm).trans_lt hlt⟩
  by_cases hne : {γ : ℝ | 0 < γ ∧ pencilMinimax A S m γ < 0}.Nonempty
  · rw [birmanSchwingerThreshold_def, birmanSchwingerThreshold_def]
    exact csSup_le_csSup
      (bddAbove_birmanSchwingerThresholdSet hA hε hA_gap hAinv_mem hAinv_right hS n) hne hsub
  · have hm0 : birmanSchwingerThreshold A S m = 0 := by
      rw [birmanSchwingerThreshold_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    rw [hm0]
    exact birmanSchwingerThreshold_nonneg hA hε hA_gap hAinv_mem hAinv_right hS n

/-- **Vanishing at a positive threshold** (`\label{thm:birman-schwinger-minimax}`(v)):
whenever `0 < birmanSchwingerThreshold A S n`, we have
`(FiniteDimensional ℝ H → n < Module.finrank ℝ H)` and
`pencilMinimax A S n (birmanSchwingerThreshold A S n) = 0`. -/
theorem pencilMinimax_birmanSchwingerThreshold {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) {n : ℕ} (hpos : 0 < birmanSchwingerThreshold A S n) :
    (FiniteDimensional ℝ H → n < Module.finrank ℝ H) ∧
      pencilMinimax A S n (birmanSchwingerThreshold A S n) = 0 := by
  let Sset := {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}
  have hne : Sset.Nonempty := by
    by_contra hempty
    dsimp [Sset] at hempty
    have h0 : birmanSchwingerThreshold A S n = 0 := by
      rw [birmanSchwingerThreshold_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty]
    linarith
  have hbd := bddAbove_birmanSchwingerThresholdSet hA hε hA_gap hAinv_mem hAinv_right hS n
  let γ₁ := hne.some
  have hγ₁_neg : pencilMinimax A S n γ₁ < 0 := hne.some_mem.2
  have hn_dim : FiniteDimensional ℝ H → n < Module.finrank ℝ H := fun hfd ↦ by
    obtain ⟨_, _, _, _, _, _, hmin_ge_zero, _, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ₁
    by_contra hge
    linarith [hmin_ge_zero n (not_lt.mp hge)]
  let g := birmanSchwingerThreshold A S n
  refine ⟨hn_dim, le_antisymm ?_ ?_⟩
  · by_contra hgt
    push Not at hgt
    let η := pencilMinimax A S n g / 2
    have hη : 0 < η := by dsimp [η]; linarith
    by_cases hSS0 : ‖S.comp S‖ = 0
    · obtain ⟨γ, ⟨_, hγ_neg⟩, _⟩ := exists_lt_of_lt_csSup hne (half_lt_self hpos)
      have hlip := abs_pencilMinimax_sub_le hA_gap hAinv_mem hAinv_right S n γ g
      rw [hSS0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hlip
      linarith
    · have hSS_pos : 0 < ‖S.comp S‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSS0)
      let δ := min (g / 2) (η * (g / 2) * g / (2 * ‖S.comp S‖))
      have hδ_pos : 0 < δ := lt_min (half_pos hpos) (by positivity)
      obtain ⟨γ, ⟨hγ_pos, hγ_neg⟩, hγ_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self g hδ_pos)
      have hγ_le_g : γ ≤ g := le_csSup hbd ⟨hγ_pos, hγ_neg⟩
      have hγ_ge_half : g / 2 ≤ γ := by
        have : δ ≤ g / 2 := min_le_left _ _
        linarith
      have hlip := abs_pencilMinimax_sub_le hA_gap hAinv_mem hAinv_right S n γ g
      have hinv_diff : |γ⁻¹ - g⁻¹| = (g - γ) / (γ * g) := by
        have h1 : γ⁻¹ - g⁻¹ = (g - γ) / (γ * g) := by
          rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hγ_pos.ne' hpos.ne']; ring
        rw [h1, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      rw [hinv_diff] at hlip
      have hnum_lt : g - γ < δ := by linarith
      have hδ_le : δ ≤ η * (g / 2) * g / (2 * ‖S.comp S‖) := min_le_right _ _
      have hprod_ge : (g / 2) * g ≤ γ * g := mul_le_mul_of_nonneg_right hγ_ge_half hpos.le
      have hg_ne : g ≠ 0 := hpos.ne'
      have hbound : (g - γ) / (γ * g) * ‖S.comp S‖ ≤ η / 2 := by
        calc (g - γ) / (γ * g) * ‖S.comp S‖
            ≤ δ / ((g / 2) * g) * ‖S.comp S‖ := by gcongr
          _ ≤ (η * (g / 2) * g / (2 * ‖S.comp S‖)) / ((g / 2) * g) * ‖S.comp S‖ := by gcongr
          _ = η / 2 := by field_simp [hg_ne, hSS_pos.ne']
      have habs : -(η / 2) ≤ pencilMinimax A S n γ - pencilMinimax A S n g :=
        (abs_le.mp (hlip.trans hbound)).1
      change -(pencilMinimax A S n g / 2 / 2) ≤ _ at habs
      linarith
  · by_contra hlt
    push Not at hlt
    let η := -pencilMinimax A S n g / 2
    have hη : 0 < η := by dsimp [η]; linarith
    by_cases hSS0 : ‖S.comp S‖ = 0
    · have hlip := abs_pencilMinimax_sub_le hA_gap hAinv_mem hAinv_right S n g (g + 1)
      rw [hSS0, mul_zero, abs_nonpos_iff, sub_eq_zero] at hlip
      have hg1_mem : g + 1 ∈ Sset := ⟨by linarith, hlip ▸ hlt⟩
      have hle := le_csSup hbd hg1_mem
      rw [← birmanSchwingerThreshold_def] at hle
      dsimp [g] at hle; linarith
    · have hSS_pos : 0 < ‖S.comp S‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSS0)
      have hg_ne : g ≠ 0 := hpos.ne'
      let δ := η * g ^ 2 / ‖S.comp S‖
      have hδ_pos : 0 < δ := by positivity
      let γ' := g + δ / 2
      have hγ'_pos : 0 < γ' := by dsimp [γ']; linarith
      have hlip := abs_pencilMinimax_sub_le hA_gap hAinv_mem hAinv_right S n g γ'
      have hinv_diff : |g⁻¹ - γ'⁻¹| = (γ' - g) / (g * γ') := by
        have h1 : g⁻¹ - γ'⁻¹ = (γ' - g) / (g * γ') := by
          rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hg_ne hγ'_pos.ne']; ring
        rw [h1, abs_of_nonneg (div_nonneg (by dsimp [γ']; linarith) (by positivity))]
      rw [hinv_diff] at hlip
      have hbound : (γ' - g) / (g * γ') * ‖S.comp S‖ ≤ η / 2 := by
        have hg_sq : g ^ 2 ≤ g * γ' := by dsimp [γ']; nlinarith
        calc (γ' - g) / (g * γ') * ‖S.comp S‖
            = (δ / 2) / (g * γ') * ‖S.comp S‖ := by dsimp [γ']; ring
          _ ≤ (δ / 2) / g ^ 2 * ‖S.comp S‖ := by gcongr
          _ = η / 2 := by dsimp [δ]; field_simp [hg_ne, hSS_pos.ne']
      have hdiff := (abs_le.mp (hlip.trans hbound)).1
      have hγ'_neg : pencilMinimax A S n γ' < 0 := by dsimp [η] at hdiff; linarith
      have hle := le_csSup hbd ⟨hγ'_pos, hγ'_neg⟩
      rw [← birmanSchwingerThreshold_def] at hle
      dsimp [γ', g] at hle; linarith

/-- **Zero-mode existence at a positive threshold** (`\label{thm:birman-schwinger-minimax}`(v)):
whenever `0 < birmanSchwingerThreshold A S n`, `0` is an eigenvalue of
`birmanSchwingerPencil A S (birmanSchwingerThreshold A S n)`. -/
theorem ker_birmanSchwingerPencil_threshold_ne_bot {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {n : ℕ} (hpos : 0 < birmanSchwingerThreshold A S n) :
    (birmanSchwingerPencil A S (birmanSchwingerThreshold A S n)).ker ≠ ⊥ := by
  obtain ⟨hn_dim, hval0⟩ := pencilMinimax_birmanSchwingerThreshold hA hε hA_gap hAinv_mem
    hAinv_right hS hpos
  let g := birmanSchwingerThreshold A S n
  have hlt_half : pencilMinimax A S n g < ε / 2 := by rw [hval0]; exact half_pos hε
  obtain ⟨e, he_orth, he_eig⟩ := exists_orthonormal_eigenvectors_pencilMinimax hA hε hA_gap
    hAinv_mem hAinv_right hAinv_left hS hcomp hpos hlt_half
    (Or.inr (Or.inl ⟨half_lt_self hε, hn_dim⟩))
  let en := e (Fin.last n)
  have hen_eig : birmanSchwingerPencil A S g en = 0 := by
    have h := he_eig (Fin.last n)
    change birmanSchwingerPencil A S g en = pencilMinimax A S n g • (en : H) at h
    rw [hval0, zero_smul] at h
    exact h
  have hen_ne : (en : H) ≠ 0 := by
    have h1 : ‖(en : H)‖ = 1 := he_orth.1 (Fin.last n)
    exact norm_ne_zero_iff.mp (by linarith)
  intro hbot
  have hmem : (en : H) ∈ (birmanSchwingerPencil A S g).ker :=
    LinearPMap.mem_ker_iff.mpr ⟨en, rfl, hen_eig⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hen_ne hmem

/-- **Exact negativity characterization via `birmanSchwingerThreshold`**:
for every `0 < γ`, `pencilMinimax A S n γ < 0 ↔ γ < birmanSchwingerThreshold A S n`. -/
theorem pencilMinimax_lt_zero_iff_lt_threshold {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    pencilMinimax A S n γ < 0 ↔ γ < birmanSchwingerThreshold A S n := by
  constructor
  · intro hlt
    have hle := le_csSup
      (bddAbove_birmanSchwingerThresholdSet hA hε hA_gap hAinv_mem hAinv_right hS n) ⟨hγ, hlt⟩
    rw [← birmanSchwingerThreshold_def] at hle
    have hpos : 0 < birmanSchwingerThreshold A S n := lt_of_lt_of_le hγ hle
    obtain ⟨_, hval0⟩ := pencilMinimax_birmanSchwingerThreshold hA hε hA_gap hAinv_mem
      hAinv_right hS hpos
    exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hlt; linarith
  · intro hlt
    have hpos : 0 < birmanSchwingerThreshold A S n := lt_trans hγ hlt
    obtain ⟨hn_dim, hval0⟩ := pencilMinimax_birmanSchwingerThreshold hA hε hA_gap hAinv_mem
      hAinv_right hS hpos
    have hstrict := pencilMinimax_strictMonoOn hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS
      hcomp (by rw [hval0]; exact hε) (Or.inr hn_dim)
    have hlt_val := hstrict ⟨hγ, hlt.le⟩ ⟨hpos, le_rfl⟩ hlt
    rwa [hval0] at hlt_val

/-- **Unit-coupling threshold criterion** (`\label{thm:birman-schwinger-minimax}`(v)):
`pencilMinimax A S n 1 < 0 ↔ 1 < birmanSchwingerThreshold A S n`. -/
theorem pencilMinimax_one_lt_zero_iff {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) (n : ℕ) :
    pencilMinimax A S n 1 < 0 ↔ 1 < birmanSchwingerThreshold A S n :=
  pencilMinimax_lt_zero_iff_lt_threshold hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS hcomp
    n zero_lt_one

/-- **Uniqueness of positive threshold zeros** (`\label{thm:birman-schwinger-minimax}`(v)):
for `0 < γ`, `birmanSchwingerThreshold A S n = γ` if and only if
`pencilMinimax A S n γ = 0 ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)`. -/
theorem birmanSchwingerThreshold_eq_iff {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    birmanSchwingerThreshold A S n = γ ↔
      pencilMinimax A S n γ = 0 ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H) := by
  constructor
  · rintro rfl
    obtain ⟨hn_dim, hval0⟩ := pencilMinimax_birmanSchwingerThreshold hA hε hA_gap hAinv_mem
      hAinv_right hS hγ
    exact ⟨hval0, hn_dim⟩
  · rintro ⟨hval0, hn_dim⟩
    have hstrict := pencilMinimax_strictMonoOn hA hε hA_gap hAinv_mem hAinv_right hAinv_left hS
      hcomp (by rw [hval0]; exact hε) (Or.inr hn_dim)
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      have hneg := (pencilMinimax_lt_zero_iff_lt_threshold hA hε hA_gap hAinv_mem hAinv_right
        hAinv_left hS hcomp n hγ).mpr hgt
      linarith
    · by_contra hlt
      push Not at hlt
      let γ' := (max 0 (birmanSchwingerThreshold A S n) + γ) / 2
      have hγ'_pos : 0 < γ' := by dsimp [γ']; positivity
      have hγ'_lt : γ' < γ := by
        have : max 0 (birmanSchwingerThreshold A S n) < γ := max_lt hγ hlt
        dsimp [γ']; linarith
      have hlt_val := hstrict ⟨hγ'_pos, hγ'_lt.le⟩ ⟨hγ, le_rfl⟩ hγ'_lt
      rw [hval0] at hlt_val
      have hγ'_lt_thr := (pencilMinimax_lt_zero_iff_lt_threshold hA hε hA_gap hAinv_mem hAinv_right
        hAinv_left hS hcomp n hγ'_pos).mp hlt_val
      have : birmanSchwingerThreshold A S n ≤ max 0 (birmanSchwingerThreshold A S n) :=
        le_max_right _ _
      dsimp [γ'] at hγ'_lt_thr
      linarith

/-- Agreement of `birmanSchwingerThreshold` with `sSup {γ > 0 | pencilMinimax A S n γ ≤ 0}`
whenever `FiniteDimensional ℝ H → n < Module.finrank ℝ H`
(`\label{thm:birman-schwinger-minimax}`(v)). -/
theorem birmanSchwingerThreshold_eq_sSup_nonpos {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {n : ℕ} (hn_dim : FiniteDimensional ℝ H → n < Module.finrank ℝ H) :
    birmanSchwingerThreshold A S n = sSup {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ ≤ 0} := by
  have hbd_le : BddAbove {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ ≤ 0} := by
    refine ⟨‖S.comp S‖ / ε + 1, fun γ ⟨hγ, hle⟩ ↦ ?_⟩
    have hlo := le_pencilMinimax_of_lt_finrank hA_gap hAinv_mem hAinv_right S hn_dim hγ
    have hle' : ε ≤ γ⁻¹ * ‖S.comp S‖ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ hγ] at hle'
    have : γ ≤ ‖S.comp S‖ / ε := (le_div_iff₀ hε).mpr (by linarith)
    linarith
  by_cases hne : {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ ≤ 0}.Nonempty
  · refine le_antisymm ?_ ?_
    · rw [birmanSchwingerThreshold_def]
      by_cases hne_lt : {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0}.Nonempty
      · exact csSup_le_csSup hbd_le hne_lt fun γ ⟨hγ, hlt⟩ ↦ ⟨hγ, hlt.le⟩
      · rw [Set.not_nonempty_iff_eq_empty.mp hne_lt, Real.sSup_empty]
        obtain ⟨γ, hγ, hle⟩ := hne
        exact hγ.le.trans (le_csSup hbd_le ⟨hγ, hle⟩)
    · refine csSup_le hne fun γ ⟨hγ, hle⟩ ↦ ?_
      rcases hle.lt_or_eq with hlt | heq
      · exact ((pencilMinimax_lt_zero_iff_lt_threshold hA hε hA_gap hAinv_mem hAinv_right
          hAinv_left hS hcomp n hγ).mp hlt).le
      · exact ((birmanSchwingerThreshold_eq_iff hA hε hA_gap hAinv_mem hAinv_right hAinv_left
          hS hcomp n hγ).mpr ⟨heq, hn_dim⟩).ge
  · have hempty_lt : {γ : ℝ | 0 < γ ∧ pencilMinimax A S n γ < 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun γ ⟨hγ, hlt⟩ ↦ hne ⟨γ, hγ, hlt.le⟩
    rw [birmanSchwingerThreshold_def, hempty_lt, Set.not_nonempty_iff_eq_empty.mp hne]

end StrictMonoAndThresholds

end LinearPMap
