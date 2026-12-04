module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.ResolventBridge

/-!
# Courant--Fischer--Weyl Minimax Dichotomy and Eigenvalue Multiplicity Counting

Courant--Fischer--Weyl minimax correspondence `courantMinimax (-W_γ(c).complexifyL2) n =
-(pencilMinimax A S n γ + c)⁻¹`, real orthonormal eigenvector extraction on `A.domain`, and
finite-dimensional symmetric spectral summary for `LinearPMap.birmanSchwingerPencil`.

## Main declarations

* `LinearPMap.pencilMinimax_lt_iff_courantMinimax_lt`
* `LinearPMap.courantMinimax_eq_neg_inv_pencilMinimax`
* `LinearPMap.finiteDimensional_pencil_spectral_summary`
* `LinearPMap.exists_orthonormal_eigenvectors_pencilMinimax`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section Dichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Minimax bridge between `pencilMinimax` and `courantMinimax` of the negative shifted
resolvent**: on infinite-dimensional `H`, for `0 < γ` and `a = -(Λ + c)⁻¹ < essentialInf T`,
`pencilMinimax A S n γ < Λ ↔ courantMinimax T n < a`. -/
lemma pencilMinimax_lt_iff_courantMinimax_lt
    (hH : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S)
    {γ c Λ : ℝ} (hγ : 0 < γ) (hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c)
    (hΛc : 0 < Λ + c)
    (ha_ess : -(Λ + c)⁻¹ < ContinuousLinearMap.essentialInf
      (-((- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2)))
    (n : ℕ) :
    pencilMinimax A S n γ < Λ ↔
      ContinuousLinearMap.courantMinimax
        (-((- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2)) n < -(Λ + c)⁻¹ := by
  classical
  have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
    mt finiteDimensional_complexifyL2_iff.mp hH
  let P := birmanSchwingerPencil A S γ
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  have hδL : 0 < ε + c - γ⁻¹ * ‖S.comp S‖ := by linarith
  have hgapL : ∀ x : P.domain,
      (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
    intro x
    let xA : A.domain := ⟨x.1, x.2⟩
    have hg := hA_gap xA
    have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by
      calc ⟪(x : H), S (S x)⟫_ℝ ≤ ‖(x : H)‖ * ‖(S.comp S) x‖ := real_inner_le_norm _ _
        _ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by gcongr; exact (S.comp S).le_opNorm x
        _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring
    have hmul : γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ γ⁻¹ * (‖S.comp S‖ * ‖(x : H)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
    rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
    change (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤
      c * ‖(x : H)‖ ^ 2 + (⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ)
    linarith
  obtain ⟨hc_res, hW_sa, hW_pos, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
  let W : H →L[ℝ] H := -P.resolvent (-c)
  let T := -W.complexifyL2
  have hT : IsSelfAdjoint T := (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
  let a : ℝ := -(Λ + c)⁻¹
  obtain ⟨hfin, hcorr⟩ := realSpectrum_neg_resolvent_below_correspondence hH hP_sa.isFormalAdjoint
    hc_res hW_sa hW_pos hΛc ha_ess
  obtain ⟨_, hsum_eq, hsub_eq, hfd_sup, hdim_sup⟩ := hcorr hfin
  let V_R : Submodule ℝ H := ⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker
  have hVR_fd : FiniteDimensional ℝ V_R := hfd_sup
  have hVR_dom : ∀ v ∈ V_R, v ∈ P.domain := by
    have hle : V_R ≤ P.domain := iSup₂_le fun lam _ u hu ↦ by
      obtain ⟨xu, rfl, -⟩ := LinearPMap.mem_ker_iff.mp hu
      exact (subScalar_domain P lam) ▸ xu.2
    exact fun v hv ↦ hle hv
  have hVR_inv : ∀ v (hv : v ∈ V_R), P ⟨v, hVR_dom v hv⟩ ∈ V_R := by
    intro v hv
    have hP0 : P ⟨0, P.domain.zero_mem⟩ ∈ V_R := by
      have h0eq : (⟨0, P.domain.zero_mem⟩ : P.domain) = 0 := rfl
      rw [h0eq, P.map_zero]
      exact V_R.zero_mem
    let Pv_sub : Submodule ℝ H :=
      { carrier := {u : H | ∃ hdom : u ∈ P.domain, P ⟨u, hdom⟩ ∈ V_R}
        zero_mem' := ⟨P.domain.zero_mem, hP0⟩
        add_mem' := fun ⟨hx, hPx⟩ ⟨hy, hPy⟩ ↦ ⟨P.domain.add_mem hx hy, by
          have : P ⟨_, P.domain.add_mem hx hy⟩ = P ⟨_, hx⟩ + P ⟨_, hy⟩ :=
            P.map_add ⟨_, hx⟩ ⟨_, hy⟩
          rw [this]; exact V_R.add_mem hPx hPy⟩
        smul_mem' := fun r x ⟨hx, hPx⟩ ↦ ⟨P.domain.smul_mem r hx, by
          have : P ⟨_, P.domain.smul_mem r hx⟩ = r • P ⟨_, hx⟩ := P.map_smul r ⟨_, hx⟩
          rw [this]; exact V_R.smul_mem r hPx⟩ }
    have hle : V_R ≤ Pv_sub := iSup₂_le fun lam hlam u hu ↦ by
      obtain ⟨xu, rfl, hxu⟩ := LinearPMap.mem_ker_iff.mp hu
      rw [subScalar_apply, sub_eq_zero] at hxu
      have hdom : (xu : H) ∈ P.domain := (subScalar_domain P lam) ▸ xu.2
      refine ⟨hdom, ?_⟩
      have hPu : P ⟨xu.1, hdom⟩ = lam • (xu : H) := hxu
      rw [hPu]
      exact V_R.smul_mem lam ((le_iSup₂ (f := fun l (_ : l ∈ hfin.toFinset) ↦
        (P.subScalar l).ker) lam hlam) hu)
    obtain ⟨_, hPv⟩ := hle hv
    exact hPv
  rw [ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow hHC hT ha_ess n,
    hsum_eq, ← hdim_sup]
  change pencilMinimax A S n γ < Λ ↔ n < Module.finrank ℝ V_R
  constructor
  · intro hlt_Λ
    by_contra hdim_le
    push Not at hdim_le
    have hres_bd : ∀ y ∈ V_Rᗮ, ⟪y, W y⟫_ℝ ≤ (Λ + c)⁻¹ * ‖y‖ ^ 2 := by
      intro y hy
      have hyC : toLp 2 (Complexification.ofReal y) ∈
          (ContinuousLinearMap.spectralSubspaceBelow T hT a)ᗮ := by
        rw [show ContinuousLinearMap.spectralSubspaceBelow T hT a = V_R.complexifyL2 from hsub_eq,
          orthogonal_complexifyL2_eq, Submodule.mem_complexifyL2]
        exact ⟨by simpa using hy, by simp⟩
      have hre := ContinuousLinearMap.le_re_inner_of_mem_orthogonal_spectralSubspaceBelow
        T hT a hyC
      rw [WithLp.complexification_norm_toLp_ofReal] at hre
      have hre_val : (⟪T (toLp 2 (Complexification.ofReal y)),
          toLp 2 (Complexification.ofReal y)⟫_ℂ).re = -⟪y, W y⟫_ℝ := by
        change (⟪(-W.complexifyL2) (toLp 2 (Complexification.ofReal y)),
          toLp 2 (Complexification.ofReal y)⟫_ℂ).re = -⟪y, W y⟫_ℝ
        rw [_root_.neg_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal, inner_neg_left,
          Complex.neg_re, WithLp.complexification_re_inner]
        simp [real_inner_comm (W y)]
      rw [hre_val] at hre
      dsimp [a] at hre
      linarith
    have hquad_lo : ∀ x : P.domain, (x : H) ∈ V_Rᗮ → Λ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), P x⟫_ℝ := by
      intro x hxV
      have hq := quad_lower_of_resolvent_bound hP_sa.isFormalAdjoint hc_res hW_sa hW_pos
        hVR_dom hVR_inv (inv_pos.mpr hΛc) hres_bd x hxV
      rw [inv_inv, add_sub_cancel_right] at hq
      exact hq
    have hex_inf : ∃ w : Fin (Module.finrank ℝ V_R + 1) → H, LinearIndependent ℝ w ∧
        ∀ i, w i ∈ A.domain := by
      have hinj : Function.Injective Ainv := fun u v huv ↦ by
        have h1 := hAinv_right u; have h2 := hAinv_right v
        have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
        rw [heq] at h1; exact h1.symm.trans h2
      have hex_li : ∀ k : ℕ, ∃ v : Fin k → H, LinearIndependent ℝ v := by
        intro k; induction k with
        | zero => exact ⟨Fin.elim0, linearIndependent_empty_type⟩
        | succ k ih =>
          obtain ⟨v, hv⟩ := ih
          have hsp_ne_top : Submodule.span ℝ (Set.range v) ≠ ⊤ := fun htop ↦ hH <| by
            have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
              FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
            have : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ this
            exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H))
          obtain ⟨u, _, hu⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hsp_ne_top)
          exact ⟨Fin.cons u v, linearIndependent_finCons.mpr ⟨hv, hu⟩⟩
      obtain ⟨v₀, hv₀⟩ := hex_li (Module.finrank ℝ V_R + 1)
      exact ⟨fun i ↦ Ainv (v₀ i),
        hv₀.map' Ainv.toLinearMap (LinearMap.ker_eq_bot.mpr hinj),
        fun i ↦ hAinv_mem (v₀ i)⟩
    obtain ⟨w, hw_li, hw_dom⟩ := hex_inf
    let M_sub := Submodule.span ℝ (Set.range w)
    have : FiniteDimensional ℝ M_sub := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
    have hM_dim : Module.finrank ℝ M_sub = Module.finrank ℝ V_R + 1 := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hM_dom : ∀ y ∈ M_sub, y ∈ A.domain := fun y hy ↦
      Submodule.span_induction (fun _ ⟨i, hr⟩ ↦ hr ▸ hw_dom i) A.domain.zero_mem
        (fun _ _ _ _ h1 h2 ↦ A.domain.add_mem h1 h2) (fun r _ _ h1 ↦ A.domain.smul_mem r h1) hy
    obtain ⟨x₀, -, hx₀V, hx₀1⟩ := exists_mem_domain_orthogonal_unit_of_lt
      (A := A) (W := M_sub) (V := V_R) (by omega) hM_dom
    have hray_ge : Λ ≤ pencilSubspaceRayleighInf P V_Rᗮ := by
      rw [pencilSubspaceRayleighInf_def]
      refine le_csInf ⟨_, x₀, hx₀V, hx₀1, rfl⟩ ?_
      rintro _ ⟨x, hxV, hx1, rfl⟩
      simpa [hx1] using hquad_lo x hxV
    have hmin_ge : Λ ≤ pencilMinimax A S n γ := by
      rw [pencilMinimax_def]
      exact hray_ge.trans (le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S n γ)
        ⟨V_R, hVR_fd, hdim_le, rfl⟩)
    linarith
  · intro hlt_dim
    have hne_fin : hfin.toFinset.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hbot : V_R = ⊥ := by simp [V_R, hempty]
      rw [hbot, finrank_bot] at hlt_dim
      omega
    let M : ℝ := hfin.toFinset.max' hne_fin
    have hM_lt : M < Λ := (hfin.mem_toFinset.mp (Finset.max'_mem _ hne_fin)).1
    have hquad_sub : ∀ s : Finset ℝ, s ⊆ hfin.toFinset →
        ∀ x : P.domain, (x : H) ∈ (⨆ lam ∈ s, (P.subScalar lam).ker : Submodule ℝ H) →
          ⟪(x : H), P x⟫_ℝ ≤ M * ‖(x : H)‖ ^ 2 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
        intro x hx
        have hx0 : (x : H) = 0 := by simpa using hx
        have hxP0 : x = 0 := Subtype.ext hx0
        rw [hxP0, P.map_zero]; simp
      | @insert b t hbt ih =>
        intro x hx
        rw [Finset.iSup_insert] at hx
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
        obtain ⟨xu, rfl, hxu⟩ := LinearPMap.mem_ker_iff.mp hu
        rw [subScalar_apply, sub_eq_zero] at hxu
        let uP : P.domain := ⟨xu.1, (subScalar_domain P b) ▸ xu.2⟩
        have hPu : P uP = b • (uP : H) := hxu
        have hv_VR : v ∈ V_R := by
          have hsub_t : (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H) ≤ V_R :=
            iSup₂_le fun l hl ↦ le_iSup₂ (f := fun m (_ : m ∈ hfin.toFinset) ↦
              (P.subScalar m).ker) l (hs (Finset.mem_insert_of_mem hl))
          exact hsub_t hv
        have hv_dom : v ∈ P.domain := hVR_dom v hv_VR
        let vP : P.domain := ⟨v, hv_dom⟩
        have hx_eq : x = uP + vP := Subtype.ext huv.symm
        have horth_uv : ⟪(uP : H), v⟫_ℝ = 0 := by
          have horth_t : (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H) ≤
              ((P.subScalar b).ker)ᗮ :=
            iSup₂_le fun lam hlam w hw ↦ (Submodule.mem_orthogonal _ w).mpr fun z hz ↦
              inner_eq_zero_of_subScalar_ker hP_sa.isFormalAdjoint
                (fun heq : b = lam ↦ hbt (heq ▸ hlam)) hz hw
          exact real_inner_comm v (uP : H) ▸ (Submodule.mem_orthogonal _ v).mp (horth_t hv) _ hu
        have horth_uPv : ⟪(uP : H), P vP⟫_ℝ = 0 := by
          rw [← hP_sa.isFormalAdjoint uP vP, hPu, real_inner_smul_left, horth_uv, mul_zero]
        have horth_vPu : ⟪v, P uP⟫_ℝ = 0 := by
          rw [hPu, real_inner_smul_right, real_inner_comm (uP : H) v, horth_uv, mul_zero]
        have hPx : P x = P uP + P vP := by rw [hx_eq]; exact P.map_add uP vP
        have hcoe : (x : H) = (uP : H) + v := huv.symm
        have hinner : ⟪(x : H), P x⟫_ℝ = b * ‖(uP : H)‖ ^ 2 + ⟪v, P vP⟫_ℝ := by
          rw [hPx, hcoe, inner_add_left, inner_add_right, inner_add_right,
            horth_vPu, horth_uPv, hPu, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
        have hnorm : ‖(x : H)‖ ^ 2 = ‖(uP : H)‖ ^ 2 + ‖v‖ ^ 2 := by
          rw [hcoe, norm_add_sq_real, horth_uv]; ring
        have hb_le : b ≤ M := Finset.le_max' _ b (hs (Finset.mem_insert_self b t))
        have hv_le := ih (Finset.Subset.trans (Finset.subset_insert b t) hs) vP hv
        change ⟪v, P vP⟫_ℝ ≤ M * ‖v‖ ^ 2 at hv_le
        rw [hinner, hnorm]
        nlinarith [sq_nonneg ‖(uP : H)‖]
    have hmin_le_M : pencilMinimax A S n γ ≤ M := by
      rw [pencilMinimax_def]
      refine csSup_le (nonempty_pencilMinimaxSet A S n γ) fun _ ⟨V, hV, hdim, hr⟩ ↦ ?_
      have := hV
      rw [hr, pencilSubspaceRayleighInf_def]
      obtain ⟨x, hxW, hxV, hx1⟩ := exists_mem_domain_orthogonal_unit_of_lt
        (A := A) (W := V_R) (V := V) (lt_of_le_of_lt hdim hlt_dim) hVR_dom
      refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ Vᗮ)
        ⟨x, hxV, hx1, rfl⟩).trans ?_
      simpa [hx1] using hquad_sub hfin.toFinset Finset.Subset.rfl x hxW
    exact hmin_le_M.trans_lt hM_lt

omit [CompleteSpace H] in
private lemma orthonormal_snoc_real {n : ℕ} {w : Fin n → H} (hw : Orthonormal ℝ w) {u : H}
    (hu1 : ‖u‖ = 1) (hu_orth : ∀ i : Fin n, ⟪w i, u⟫_ℝ = 0) :
    Orthonormal ℝ (Fin.snoc w u) := by
  refine ⟨fun i ↦ Fin.lastCases (by simpa using hu1) (fun i₀ ↦ by simpa using hw.1 i₀) i,
    fun {i j} ↦ ?_⟩
  refine Fin.lastCases (Fin.lastCases (fun h ↦ (h rfl).elim) (fun j₀ _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [real_inner_comm]; exact hu_orth j₀) j)
    (fun i₀ ↦ Fin.lastCases (fun _ ↦ by simpa using hu_orth i₀) (fun j₀ hij ↦ by
      simp only [Fin.snoc_castSucc]; exact hw.2 fun h ↦ hij (congrArg Fin.castSucc h)) j) i

omit [CompleteSpace H] in
private lemma exists_mem_inf_orthogonal_ne_zero_real {V L : Submodule ℝ H}
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ L]
    (hdim : Module.finrank ℝ L < Module.finrank ℝ V) :
    ∃ x : H, x ∈ V ∧ x ∈ Lᗮ ∧ x ≠ 0 := by
  let b := Module.finBasis ℝ L
  let φ : V →ₗ[ℝ] (Fin (Module.finrank ℝ L) → ℝ) :=
    { toFun := fun x i ↦ ⟪(b i : H), (x : H)⟫_ℝ
      map_add' := fun _ _ ↦ funext fun _ ↦ inner_add_right _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ real_inner_smul_right _ _ _ }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ L :=
      (Submodule.finrank_le _).trans (by simp)
    omega
  have hne : LinearMap.ker φ ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(w : H), w.2, (Submodule.mem_orthogonal L (w : H)).mpr fun v hv ↦ ?_,
    fun h ↦ hw0 (Subtype.ext h)⟩
  have hv_eq : (⟨v, hv⟩ : L) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr ⟨v, hv⟩).symm
  have hvH : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : H) := by
    calc v = ((⟨v, hv⟩ : L) : H) := rfl
      _ = ((∑ i, b.repr ⟨v, hv⟩ i • b i : L) : H) := congrArg Subtype.val hv_eq
      _ = ∑ i, b.repr ⟨v, hv⟩ i • (b i : H) := by push_cast; rfl
  rw [hvH, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [real_inner_smul_left, show ⟪(b i : H), (w : H)⟫_ℝ = 0 from congrFun hw_ker i, mul_zero]

/-- Exact Courant--Fischer--Weyl minimax correspondence on infinite-dimensional `H`: whenever
`pencilMinimax A S n γ < Λ` under a valid resolvent shift `c`, `courantMinimax T n = -(μ_n + c)⁻¹`
and `courantMinimax T n < essentialInf T`. -/
lemma courantMinimax_eq_neg_inv_pencilMinimax
    (hH : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ Λ : ℝ} (hγ : 0 < γ)
    (hΛ : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A))
    {n : ℕ} (hn : pencilMinimax A S n γ < Λ) :
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) + 1
    let T := -((- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2)
    0 < pencilMinimax A S n γ + c ∧
      ContinuousLinearMap.courantMinimax T n = -(pencilMinimax A S n γ + c)⁻¹ ∧
      ContinuousLinearMap.courantMinimax T n < ContinuousLinearMap.essentialInf T := by
  intro c T
  have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
    have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε)
      (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    dsimp [c]; linarith
  have hΛc : 0 < Λ + c := by
    have : -Λ ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε)
      (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp [c]; linarith
  have hlo := le_pencilMinimax_of_gap hH hA_gap hAinv_mem hAinv_right S n hγ
  have hμc : 0 < pencilMinimax A S n γ + c := by
    have : -(ε - γ⁻¹ * ‖S.comp S‖) ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε)
      (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    dsimp [c]; linarith
  have ha_ess : -(Λ + c)⁻¹ < ContinuousLinearMap.essentialInf T :=
    neg_inv_lt_essentialInf_neg_resolvent hH hA hε hA_gap hAinv_left hS hcomp hγ hc_bd hΛc hΛ
  have hT_lt_a : ContinuousLinearMap.courantMinimax T n < -(Λ + c)⁻¹ :=
    (pencilMinimax_lt_iff_courantMinimax_lt hH hA hA_gap hAinv_mem hAinv_right hS hγ hc_bd hΛc
      ha_ess n).mp hn
  have hT_lt_ess : ContinuousLinearMap.courantMinimax T n < ContinuousLinearMap.essentialInf T :=
    hT_lt_a.trans ha_ess
  refine ⟨hμc, le_antisymm ?_ ?_, hT_lt_ess⟩
  · by_contra hgt
    push Not at hgt
    have hT_neg : ContinuousLinearMap.courantMinimax T n < 0 :=
      hT_lt_a.trans (neg_neg_of_pos (inv_pos.mpr hΛc))
    let r : ℝ := (-ContinuousLinearMap.courantMinimax T n)⁻¹ - c
    have hμ_lt_r : pencilMinimax A S n γ < r := by
      have h1 : -ContinuousLinearMap.courantMinimax T n < (pencilMinimax A S n γ + c)⁻¹ := by
        linarith
      have h2 := (lt_inv_comm₀ (neg_pos.mpr hT_neg) hμc).mp h1
      dsimp [r]; linarith
    let Λ' : ℝ := (pencilMinimax A S n γ + min Λ r) / 2
    have hμ_lt_Λ' : pencilMinimax A S n γ < Λ' := by dsimp [Λ']; linarith [lt_min hn hμ_lt_r]
    have hΛ'_lt_Λ : Λ' < Λ := by dsimp [Λ']; linarith [min_le_left Λ r]
    have hΛ'_lt_r : Λ' < r := by dsimp [Λ']; linarith [min_le_right Λ r]
    have hΛ'c : 0 < Λ' + c := by linarith
    have hΛ'_cond : Λ' < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ' < pencilEssentialInf A) :=
      hΛ.imp (fun h ↦ hΛ'_lt_Λ.trans h) (fun ⟨hne, h⟩ ↦ ⟨hne, hΛ'_lt_Λ.trans h⟩)
    have ha'_ess : -(Λ' + c)⁻¹ < ContinuousLinearMap.essentialInf T :=
      neg_inv_lt_essentialInf_neg_resolvent hH hA hε hA_gap hAinv_left hS hcomp hγ hc_bd
        hΛ'c hΛ'_cond
    have hT_lt_a' : ContinuousLinearMap.courantMinimax T n < -(Λ' + c)⁻¹ :=
      (pencilMinimax_lt_iff_courantMinimax_lt hH hA hA_gap hAinv_mem hAinv_right
        hS hγ hc_bd hΛ'c ha'_ess n).mp hμ_lt_Λ'
    have hr_le : -(r + c)⁻¹ = ContinuousLinearMap.courantMinimax T n := by
      dsimp [r]; rw [sub_add_cancel, inv_inv, neg_neg]
    have hlt_rc : Λ' + c < r + c := by linarith
    have ha'_gt : -(Λ' + c)⁻¹ < -(r + c)⁻¹ := neg_lt_neg (inv_strictAnti₀ hΛ'c hlt_rc)
    linarith
  · have hμ_cond : pencilMinimax A S n γ < ε ∨
        ((pencilEssentialSpectrum A).Nonempty ∧ pencilMinimax A S n γ < pencilEssentialInf A) :=
      hΛ.imp (fun h ↦ hn.trans h) (fun ⟨hne, h⟩ ↦ ⟨hne, hn.trans h⟩)
    have haμ_ess : -(pencilMinimax A S n γ + c)⁻¹ < ContinuousLinearMap.essentialInf T :=
      neg_inv_lt_essentialInf_neg_resolvent hH hA hε hA_gap hAinv_left hS hcomp hγ hc_bd
        hμc hμ_cond
    have hnot_lt : ¬ (ContinuousLinearMap.courantMinimax T n <
        -(pencilMinimax A S n γ + c)⁻¹) := by
      rw [← pencilMinimax_lt_iff_courantMinimax_lt hH hA hA_gap hAinv_mem hAinv_right hS hγ hc_bd
        hμc haμ_ess n]
      exact lt_irrefl _
    exact not_lt.mp hnot_lt

/-- **Infinite-dimensional real orthonormal eigenvector extraction**: if `¬ FiniteDimensional ℝ H`,
`0 < γ`, and `pencilMinimax A S n γ < Λ` with `Λ < ε` or
`((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)`, then there exist orthonormal
vectors `e : Fin (n + 1) → A.domain` with `L_γ (e i) = pencilMinimax A S i γ • (e i : H)`. -/
private lemma exists_orthonormal_eigenvectors_of_not_finiteDimensional
    (hH : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ Λ : ℝ} (hγ : 0 < γ)
    (hΛ : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)) :
    ∀ {n : ℕ}, pencilMinimax A S n γ < Λ →
      ∃ e : Fin (n + 1) → A.domain, Orthonormal ℝ (fun i ↦ (e i : H)) ∧
        ∀ i : Fin (n + 1),
          birmanSchwingerPencil A S γ (e i) = pencilMinimax A S i γ • (e i : H) := by
  classical
  have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
    mt finiteDimensional_complexifyL2_iff.mp hH
  let P := birmanSchwingerPencil A S γ
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  intro n
  induction n with
  | zero =>
    intro h0
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) + 1
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε)
        (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [c]; linarith
    obtain ⟨_, hc_res, -⟩ :=
      isCompactOperator_sub_neg_resolvent_pencil hA hA_gap hAinv_left hS hcomp hγ hc_bd
    obtain ⟨hμc, hTeq, hT_ess⟩ := courantMinimax_eq_neg_inv_pencilMinimax hH hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp hγ hΛ h0
    let T := -((-P.resolvent (-c)).complexifyL2)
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
    obtain ⟨_, hW_sa, -, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
    have hT_sa : IsSelfAdjoint T :=
      (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
    have hTeq_T : ContinuousLinearMap.courantMinimax T 0 = -(pencilMinimax A S 0 γ + c)⁻¹ := hTeq
    have hT_ess_T : ContinuousLinearMap.courantMinimax T 0 < ContinuousLinearMap.essentialInf T :=
      hT_ess
    have hdisc := ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff.mp
      (ContinuousLinearMap.courantMinimax_mem_discreteEigenvaluesBelow hHC hT_sa hT_ess_T)
    have hnt_C := ContinuousLinearMap.nontrivial_ker_of_mem_realDiscreteSpectrum hT_sa hdisc.1
    have hfd_C :=
      ContinuousLinearMap.finiteDimensional_ker_of_mem_realDiscreteSpectrum hT_sa hdisc.1
    rw [hTeq_T] at hnt_C hfd_C
    obtain ⟨_, hdim_eq⟩ := finrank_ker_subScalar_eq_finrank_complex_resolvent hc_res hμc.ne' hfd_C
    have hpos_C : 0 < Module.finrank ℂ (T - ((-(pencilMinimax A S 0 γ + c)⁻¹ : ℝ) : ℂ) • 1).ker :=
      @Module.finrank_pos_iff_of_free ℂ _ _ _ _ |>.mpr hnt_C
    have hdim_eq' : Module.finrank ℝ (P.subScalar (pencilMinimax A S 0 γ)).ker =
        Module.finrank ℂ (T - ((-(pencilMinimax A S 0 γ + c)⁻¹ : ℝ) : ℂ) • 1).ker := hdim_eq
    have hker_ne : (P.subScalar (pencilMinimax A S 0 γ)).ker ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim_eq'; omega
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let u : H := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have hu_ker : u ∈ (P.subScalar (pencilMinimax A S 0 γ)).ker :=
      (P.subScalar _).ker.smul_mem _ hv_ker
    obtain ⟨xu, hxu_eq, hxu⟩ := LinearPMap.mem_ker_iff.mp hu_ker
    rw [subScalar_apply, sub_eq_zero] at hxu
    let e0 : A.domain := ⟨xu.1, (subScalar_domain P _) ▸ xu.2⟩
    have he0_coe : (e0 : H) = u := hxu_eq.symm
    refine ⟨fun _ ↦ e0, ⟨fun _ ↦ by dsimp only; rw [he0_coe, hu1],
      fun {i j} hij ↦ (hij (Fin.ext (by omega))).elim⟩, fun i ↦ ?_⟩
    rw [show i = 0 from Fin.ext (by omega)]
    exact hxu
  | succ n ih =>
    intro hn
    have hn_prev : pencilMinimax A S n γ < Λ :=
      (pencilMinimax_mono_index hAinv_mem hAinv_right S γ (Nat.le_succ n)).trans_lt hn
    obtain ⟨e, he_orth, he_eig⟩ := ih hn_prev
    let μ := pencilMinimax A S (n + 1) γ
    let c := max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) + 1
    have hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c := by
      have : γ⁻¹ * ‖S.comp S‖ - ε ≤ max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε)
        (max (-Λ) (-(ε - γ⁻¹ * ‖S.comp S‖)))) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      dsimp [c]; linarith
    obtain ⟨_, hc_res, -⟩ :=
      isCompactOperator_sub_neg_resolvent_pencil hA hA_gap hAinv_left hS hcomp hγ hc_bd
    obtain ⟨hμc, hTeq, hT_ess⟩ := courantMinimax_eq_neg_inv_pencilMinimax hH hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp hγ hΛ hn
    let T := -((-P.resolvent (-c)).complexifyL2)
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
    obtain ⟨_, hW_sa, -, -⟩ := mem_resolventSet_neg_of_shifted_gap hP_sa hδL hgapL
    have hT_sa : IsSelfAdjoint T :=
      (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
    have hTeq_T : ContinuousLinearMap.courantMinimax T (n + 1) = -(μ + c)⁻¹ := hTeq
    have hT_ess_T :
        ContinuousLinearMap.courantMinimax T (n + 1) < ContinuousLinearMap.essentialInf T := hT_ess
    have hdisc := ContinuousLinearMap.mem_discreteEigenvaluesBelow_iff.mp
      (ContinuousLinearMap.courantMinimax_mem_discreteEigenvaluesBelow hHC hT_sa hT_ess_T)
    have hfd_C :=
      ContinuousLinearMap.finiteDimensional_ker_of_mem_realDiscreteSpectrum hT_sa hdisc.1
    have hfd_C' : FiniteDimensional ℂ (T - ((-(μ + c)⁻¹ : ℝ) : ℂ) • 1).ker := hTeq_T ▸ hfd_C
    obtain ⟨hfd_K, hdim_K⟩ :=
      finrank_ker_subScalar_eq_finrank_complex_resolvent hc_res hμc.ne' hfd_C'
    let K : Submodule ℝ H := (P.subScalar μ).ker
    have : FiniteDimensional ℝ K := hfd_K
    let idxEq : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun i : Fin (n + 1) ↦ pencilMinimax A S i γ = μ
    have hcard_lt : idxEq.card < Module.finrank ℝ K := by
      have hk := ContinuousLinearMap.finrank_spectralSubspaceBelow_courantMinimax_le hHC hT_sa
        hT_ess_T
      have hle := ContinuousLinearMap.le_finrank_spectralSubspaceLE_courantMinimax hHC hT_sa
        hT_ess_T
      have hsplit := ContinuousLinearMap.finrank_spectralSubspaceLE_eq_add_finrank_ker hHC hT_sa
        hT_ess_T
      let ν := ContinuousLinearMap.courantMinimax T (n + 1)
      let k := Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow T hT_sa ν)
      have hsub : idxEq ⊆ Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.1 := by
        intro i hi
        simp only [idxEq, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hlt; push Not at hlt
        have hlt_ν := (ContinuousLinearMap.courantMinimax_lt_iff_lt_finrank_spectralSubspaceBelow
          hHC hT_sa hT_ess_T i.1).mpr hlt
        have hi_lt : pencilMinimax A S i γ < Λ :=
          (pencilMinimax_mono_index hAinv_mem hAinv_right S γ (by omega)).trans_lt hn
        obtain ⟨_, hTeq_i, -⟩ := courantMinimax_eq_neg_inv_pencilMinimax hH hA hε hA_gap
          hAinv_mem hAinv_right hAinv_left hS hcomp hγ hΛ hi_lt
        have hTeq_i' : ContinuousLinearMap.courantMinimax T i.1 =
            -(pencilMinimax A S i.1 γ + c)⁻¹ := hTeq_i
        rw [hi] at hTeq_i'
        have hν_eq : ν = -(μ + c)⁻¹ := hTeq_T
        linarith
      have hcard_le : (Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.1).card = n + 1 - k := by
        have himg : (Finset.univ.filter fun i : Fin (n + 1) ↦ k ≤ i.1).image Fin.val =
            Finset.Ico k (n + 1) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico]
          exact ⟨fun ⟨i, hki, hi⟩ ↦ hi ▸ ⟨hki, i.2⟩, fun ⟨hkm, hmn⟩ ↦ ⟨⟨m, hmn⟩, hkm, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      have hcard_idx : idxEq.card ≤ n + 1 - k := (Finset.card_le_card hsub).trans_eq hcard_le
      have hdim_K' : Module.finrank ℝ K = Module.finrank ℂ (T - (ν : ℂ) • 1).ker := by
        have h1 : Module.finrank ℝ K =
            Module.finrank ℂ (T - ((-(μ + c)⁻¹ : ℝ) : ℂ) • 1).ker := hdim_K
        have h2 : ν = -(μ + c)⁻¹ := hTeq_T
        exact h2 ▸ h1
      rw [hdim_K']
      have hk' : k ≤ n + 1 := hk
      have hle' : n + 2 ≤ Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceLE T hT_sa ν) := hle
      have hsp' : Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceLE T hT_sa ν) =
          k + Module.finrank ℂ (T - (ν : ℂ) • 1).ker := hsplit
      omega
    let L := Submodule.span ℝ (idxEq.image (fun i ↦ (e i : H)) : Set H)
    have : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet _)
    have hL_dim : Module.finrank ℝ L ≤ idxEq.card :=
      (finrank_span_le_card _).trans (by
        simpa [Fintype.card_coe] using
          Finset.card_image_le (f := fun i ↦ (e i : H)) (s := idxEq))
    obtain ⟨v, hvK, hvL, hv0⟩ := exists_mem_inf_orthogonal_ne_zero_real (V := K) (L := L)
      (lt_of_le_of_lt hL_dim hcard_lt)
    let u : H := ‖v‖⁻¹ • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    have huK : u ∈ K := K.smul_mem _ hvK
    obtain ⟨xu, hxu_eq, hxu⟩ := LinearPMap.mem_ker_iff.mp huK
    rw [subScalar_apply, sub_eq_zero] at hxu
    let en : A.domain := ⟨xu.1, (subScalar_domain P μ) ▸ xu.2⟩
    have hen_coe : (en : H) = u := hxu_eq.symm
    have hen_eig : P en = μ • (en : H) := hxu
    have hu_orth : ∀ i : Fin (n + 1), ⟪(e i : H), (en : H)⟫_ℝ = 0 := fun i ↦ by
      by_cases hμ : pencilMinimax A S i γ = μ
      · rw [hen_coe]
        exact (Submodule.mem_orthogonal L u).mp (Lᗮ.smul_mem _ hvL) (e i : H)
          (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem (fun j ↦ (e j : H)) (by simp [idxEq, hμ]))))
      · have hei_ker : (e i : H) ∈ (P.subScalar (pencilMinimax A S i γ)).ker := by
          rw [LinearPMap.mem_ker_iff]
          refine ⟨⟨(e i).1, (subScalar_domain P _).symm ▸ (e i).2⟩, rfl, ?_⟩
          rw [subScalar_apply, sub_eq_zero]
          exact he_eig i
        have hen_ker : (en : H) ∈ K := hen_coe ▸ huK
        exact inner_eq_zero_of_subScalar_ker hP_sa.isFormalAdjoint hμ hei_ker hen_ker
    let e_ext : Fin (n + 2) → A.domain := Fin.snoc e en
    have he_ext_coe : (fun i : Fin (n + 2) ↦ (e_ext i : H)) =
        Fin.snoc (fun i : Fin (n + 1) ↦ (e i : H)) (en : H) := by
      ext i; refine Fin.lastCases (by simp [e_ext]) (fun j ↦ by simp [e_ext]) i
    refine ⟨e_ext, he_ext_coe ▸ orthonormal_snoc_real he_orth (hen_coe ▸ hu1) hu_orth, fun i ↦ ?_⟩
    refine Fin.lastCases (by simpa [e_ext, μ] using hen_eig)
      (fun j ↦ by simpa [e_ext] using he_eig j) i

/-- **Finite-dimensional symmetric spectral decomposition of `birmanSchwingerPencil A S γ`**:
when `FiniteDimensional ℝ H`, `A.domain = ⊤`, and there exists an orthonormal basis
`b : OrthonormalBasis (Fin (Module.finrank ℝ H)) ℝ H` of eigenvectors of `L_γ` with nondecreasing
eigenvalues `ev_0 ≤ ev_1 ≤ ... ≤ ev_{d-1}` matching `pencilMinimax A S k γ` for `k < d`. -/
lemma finiteDimensional_pencil_spectral_summary [FiniteDimensional ℝ H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (γ : ℝ) :
    let d := Module.finrank ℝ H
    let P := birmanSchwingerPencil A S γ
    A.domain = ⊤ ∧
      (∃ (b : OrthonormalBasis (Fin d) ℝ H) (ev : Fin d → ℝ),
        Monotone ev ∧
        (∀ i : Fin d, ∃ hi : b i ∈ A.domain, P ⟨b i, hi⟩ = ev i • b i) ∧
        (∀ (k : ℕ) (hk : k < d), pencilMinimax A S k γ = ev ⟨k, hk⟩) ∧
        (∀ k : ℕ, d ≤ k → 0 ≤ pencilMinimax A S k γ) ∧
        (∀ lam : ℝ, Module.finrank ℝ (P.subScalar lam).ker =
          (Finset.univ.filter fun i : Fin d ↦ ev i = lam).card) ∧
        (∀ Λ : ℝ, (pencilEigenvaluesBelow P Λ).Finite)) := by
  classical
  intro d P
  have hinj : Function.Injective Ainv := fun u v huv ↦ by
    have h1 := hAinv_right u; have h2 := hAinv_right v
    have heq : (⟨Ainv u, hAinv_mem u⟩ : A.domain) = ⟨Ainv v, hAinv_mem v⟩ := Subtype.ext huv
    rw [heq] at h1; exact h1.symm.trans h2
  have hdom_top : A.domain = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective.mp hinj) x
    exact hAinv_mem y
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_birmanSchwingerPencil hA hS γ
  let T : H →ₗ[ℝ] H :=
    { toFun := fun x ↦ P ⟨x, hdom_top ▸ Submodule.mem_top⟩
      map_add' := fun x y ↦ P.map_add ⟨x, hdom_top ▸ Submodule.mem_top⟩
        ⟨y, hdom_top ▸ Submodule.mem_top⟩
      map_smul' := fun r x ↦ P.map_smul r ⟨x, hdom_top ▸ Submodule.mem_top⟩ }
  have hT_sym : T.IsSymmetric := fun x y ↦
    hP_sa.isFormalAdjoint ⟨x, hdom_top ▸ Submodule.mem_top⟩ ⟨y, hdom_top ▸ Submodule.mem_top⟩
  have hd_eq : Module.finrank ℝ H = d := rfl
  let b0 : OrthonormalBasis (Fin d) ℝ H := hT_sym.eigenvectorBasis hd_eq
  let ev0 : Fin d → ℝ := hT_sym.eigenvalues hd_eq
  let b : OrthonormalBasis (Fin d) ℝ H := b0.reindex Fin.revPerm
  let ev : Fin d → ℝ := fun i ↦ ev0 (Fin.rev i)
  have hev_mono : Monotone ev := (hT_sym.eigenvalues_antitone hd_eq).comp Fin.rev_anti
  have hb_apply : ∀ i : Fin d, b i = b0 (Fin.rev i) := fun i ↦ by
    simp [b, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
  have hb_eig_T : ∀ i : Fin d, T (b i) = ev i • b i := fun i ↦ by
    rw [hb_apply i]
    exact hT_sym.apply_eigenvectorBasis hd_eq (Fin.rev i)
  have hb_eig_P : ∀ i : Fin d, ∃ hi : b i ∈ A.domain, P ⟨b i, hi⟩ = ev i • b i := fun i ↦
    ⟨hdom_top ▸ Submodule.mem_top, hb_eig_T i⟩
  have hker_eq : ∀ lam : ℝ, (P.subScalar lam).ker = Module.End.eigenspace T lam := by
    intro lam; ext x
    rw [LinearPMap.mem_ker_iff, Module.End.mem_eigenspace_iff]
    constructor
    · rintro ⟨y, rfl, hy⟩
      rw [subScalar_apply, sub_eq_zero] at hy; exact hy
    · intro hx
      refine ⟨⟨x, (subScalar_domain P lam).symm ▸ (hdom_top ▸ Submodule.mem_top)⟩, rfl, ?_⟩
      rw [subScalar_apply, sub_eq_zero]; exact hx
  have hfinrank_ker : ∀ lam : ℝ, Module.finrank ℝ (P.subScalar lam).ker =
      (Finset.univ.filter fun i : Fin d ↦ ev i = lam).card := by
    intro lam
    rw [hker_eq lam, ← hT_sym.card_filter_eigenvalues_eq hd_eq lam]
    refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
    simp [ev, ev0]
  have hfin_below : ∀ Λ : ℝ, (pencilEigenvaluesBelow P Λ).Finite := by
    intro Λ
    refine ((Finset.univ.image ev).finite_toSet).subset fun lam ⟨_, hne⟩ ↦ ?_
    have hpos : 0 < Module.finrank ℝ (P.subScalar lam).ker :=
      @Module.finrank_pos_iff_of_free ℝ _ _ _ _ |>.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
    rw [hfinrank_ker lam, Finset.card_pos] at hpos
    obtain ⟨i, hi⟩ := hpos
    rw [Finset.mem_filter] at hi
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.2⟩)
  have hmin_lt : ∀ (k : ℕ) (hk : k < d), pencilMinimax A S k γ = ev ⟨k, hk⟩ := by
    intro k hk
    refine le_antisymm ?_ ?_
    · let e : Fin (k + 1) → P.domain := fun j ↦
        ⟨b ⟨j.1, by omega⟩, hdom_top ▸ Submodule.mem_top⟩
      have he_orth : Orthonormal ℝ (fun j ↦ (e j : H)) :=
        ⟨fun j ↦ b.orthonormal.1 ⟨j.1, by omega⟩,
          fun {i j} hij ↦ b.orthonormal.2 (by intro h; exact hij (Fin.ext (Fin.mk.inj h)))⟩
      have he_eig : ∀ j, P (e j) = ev ⟨j.1, by omega⟩ • (e j : H) :=
        fun j ↦ hb_eig_T ⟨j.1, by omega⟩
      have hlam_le : ∀ j : Fin (k + 1), ev ⟨j.1, by omega⟩ ≤ ev ⟨k, hk⟩ := fun j ↦
        hev_mono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2))
      exact pencilMinimax_le_of_orthonormal_eigenvectors he_orth he_eig hlam_le hA_gap
    · let v : Fin k → H := fun j ↦ b ⟨j.1, lt_trans j.2 hk⟩
      have hv_orth : Orthonormal ℝ v :=
        ⟨fun j ↦ b.orthonormal.1 ⟨j.1, lt_trans j.2 hk⟩,
          fun {i j} hij ↦ b.orthonormal.2 (by intro h; exact hij (Fin.ext (Fin.mk.inj h)))⟩
      let V : Submodule ℝ H := Submodule.span ℝ (Set.range v)
      have hV_fd : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
      have hV_dim : Module.finrank ℝ V = k := by
        rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
      have hquad_ge : ∀ x : P.domain, (x : H) ∈ Vᗮ →
          ev ⟨k, hk⟩ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), P x⟫_ℝ := by
        intro x hxV
        let c : Fin d → ℝ := fun i ↦ b.repr (x : H) i
        have hrepr0 : ∀ (i : Fin d), i.1 < k → c i = 0 := fun i hi ↦ by
          dsimp [c]; rw [b.repr_apply_apply]
          exact (Submodule.mem_orthogonal V (x : H)).mp hxV (b i)
            (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
        have hx_sum : (x : H) = ∑ i : Fin d, c i • b i := (b.sum_repr (x : H)).symm
        have hTx : P x = ∑ i : Fin d, (c i * ev i) • b i := by
          change T (x : H) = _
          conv_lhs => rw [hx_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [T.map_smul, hb_eig_T i, smul_smul]
        have hnorm : ‖(x : H)‖ ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hx_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero,
              mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            b.orthonormal.1 i]
          ring
        have hinner : ⟪(x : H), P x⟫_ℝ = ∑ i : Fin d, (c i) ^ 2 * ev i := by
          rw [hTx, hx_sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
            rw [real_inner_smul_left, real_inner_smul_right, b.orthonormal.2 hji.symm, mul_zero,
              mul_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim),
            real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            b.orthonormal.1 i]
          ring
        rw [hnorm, hinner, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i.1 < k
        · rw [hrepr0 i hi]; norm_num
        · have hki : (⟨k, hk⟩ : Fin d) ≤ i := Fin.mk_le_mk.mpr (not_lt.mp hi)
          nlinarith [sq_nonneg (c i), hev_mono hki]
      let xk : P.domain := ⟨b ⟨k, hk⟩, hdom_top ▸ Submodule.mem_top⟩
      have hxk_V : (xk : H) ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        intro y hy
        refine Submodule.span_induction (fun z ⟨j, hj⟩ ↦ ?_) (by simp)
          (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
          (fun r _ _ h1 ↦ by rw [real_inner_smul_left, h1, mul_zero]) hy
        subst hj
        exact b.orthonormal.2 (by intro h; exact j.2.ne (Fin.mk.inj h))
      have hxk_1 : ‖(xk : H)‖ = 1 := b.orthonormal.1 ⟨k, hk⟩
      have hray_ge : ev ⟨k, hk⟩ ≤ pencilSubspaceRayleighInf P Vᗮ := by
        rw [pencilSubspaceRayleighInf_def]
        refine le_csInf ⟨_, xk, hxk_V, hxk_1, rfl⟩ ?_
        rintro _ ⟨x, hxV, hx1, rfl⟩
        simpa [hx1] using hquad_ge x hxV
      rw [pencilMinimax_def]
      exact hray_ge.trans (le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S k γ)
        ⟨V, hV_fd, hV_dim.le, rfl⟩)
  have hmin_ge_zero : ∀ k : ℕ, d ≤ k → 0 ≤ pencilMinimax A S k γ := by
    intro k hdk
    have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ H) ≤ k := by simpa [d] using hdk
    have hbot_ray : pencilSubspaceRayleighInf P (⊤ : Submodule ℝ H)ᗮ = 0 := by
      rw [Submodule.top_orthogonal_eq_bot, pencilSubspaceRayleighInf_def]
      have hempty : {r : ℝ | ∃ x : P.domain, (x : H) ∈ (⊥ : Submodule ℝ H) ∧
          ‖(x : H)‖ = 1 ∧ r = ⟪(x : H), P x⟫_ℝ} = ∅ := by
        ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x hx0 hx1
        rw [(Submodule.mem_bot ℝ).mp hx0, norm_zero] at hx1
        norm_num at hx1
      rw [hempty, Real.sInf_empty]
    rw [pencilMinimax_def, ← hbot_ray]
    exact le_csSup (bddAbove_pencilMinimaxSet hAinv_mem hAinv_right S k γ)
      ⟨⊤, inferInstance, htop_dim, rfl⟩
  exact ⟨hdom_top, b, ev, hev_mono, hb_eig_P, hmin_lt, hmin_ge_zero, hfinrank_ker, hfin_below⟩

/-- **Orthonormal eigenvector extraction for `birmanSchwingerPencil`**
(`\label{thm:birman-schwinger-minimax}`(iii)):
For `0 < γ` and `n : ℕ`, suppose `pencilMinimax A S n γ < Λ` where `Λ` satisfies any of:
- `Λ ≤ 0` (unconditionally on any complete real Hilbert space `H`, including finite-dimensional),
- `Λ < ε` and `(FiniteDimensional ℝ H → n < Module.finrank ℝ H)`,
- `(pencilEssentialSpectrum A).Nonempty` and `Λ < pencilEssentialInf A`.
Then there exist orthonormal vectors `e : Fin (n + 1) → A.domain` in `H` such that
`birmanSchwingerPencil A S γ (e i) = pencilMinimax A S i γ • (e i : H)` for all `i : Fin (n + 1)`.
-/
theorem exists_orthonormal_eigenvectors_pencilMinimax {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ Λ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : pencilMinimax A S n γ < Λ)
    (hΛ : Λ ≤ 0 ∨ (Λ < ε ∧ (FiniteDimensional ℝ H → n < Module.finrank ℝ H)) ∨
      ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)) :
    ∃ e : Fin (n + 1) → A.domain, Orthonormal ℝ (fun i ↦ (e i : H)) ∧
      ∀ i : Fin (n + 1),
        birmanSchwingerPencil A S γ (e i) = pencilMinimax A S i γ • (e i : H) := by
  by_cases hfd : FiniteDimensional ℝ H
  · obtain ⟨hdom_top, b, ev, _, hb_eig, hmin_lt, hmin_ge_zero, _, _⟩ :=
      finiteDimensional_pencil_spectral_summary hA hA_gap hAinv_mem hAinv_right hS γ
    have hn_lt_d : n < Module.finrank ℝ H := by
      rcases hΛ with hΛ0 | ⟨_, hfd_n⟩ | ⟨⟨lam, c, _, _, hmem⟩, _⟩
      · by_contra hge
        linarith [hmin_ge_zero n (not_lt.mp hge)]
      · exact hfd_n hfd
      · exfalso
        have : FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
          finiteDimensional_complexifyL2_iff.mpr hfd
        rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
          ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at hmem
        exact hmem
    let e : Fin (n + 1) → A.domain := fun i ↦
      ⟨b ⟨i.1, lt_of_lt_of_le i.2 hn_lt_d⟩, hdom_top ▸ Submodule.mem_top⟩
    refine ⟨e, ⟨fun i ↦ b.orthonormal.1 ⟨i.1, lt_of_lt_of_le i.2 hn_lt_d⟩,
      fun {i j} hij ↦ b.orthonormal.2 (by intro h; exact hij (Fin.ext (Fin.mk.inj h)))⟩,
      fun i ↦ ?_⟩
    have hi_lt : i.1 < Module.finrank ℝ H := lt_of_lt_of_le i.2 hn_lt_d
    rw [hmin_lt i.1 hi_lt]
    exact (hb_eig ⟨i.1, hi_lt⟩).2
  · have hΛ_inf : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A) := by
      rcases hΛ with hΛ0 | ⟨hΛε, _⟩ | hess
      · exact Or.inl (lt_of_le_of_lt hΛ0 hε)
      · exact Or.inl hΛε
      · exact Or.inr hess
    exact exists_orthonormal_eigenvectors_of_not_finiteDimensional hfd hA hε hA_gap
      hAinv_mem hAinv_right hAinv_left hS hcomp hγ hΛ_inf hn

end Dichotomy

end LinearPMap
