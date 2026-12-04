module

public import PaperLib.Analysis.Spectral.BirmanSchwinger.Minimax

/-!
# Shifted-Resolvent Complexification Bridge for Birman--Schwinger Operator Pencils

Real-to-complex eigenspace and Courant--Fischer--Weyl minimax correspondence between the unbounded
real self-adjoint operator pencil `LinearPMap.birmanSchwingerPencil` (`L_γ = A - γ⁻¹ S²`) and the
complexified negative shifted resolvent `-((-L_γ.resolvent (-c)).complexifyL2)` on
`WithLp 2 (Complexification H)`.

## Main declarations

* `LinearPMap.pencilEigenvaluesBelow`, `LinearPMap.pencilEigenvaluesBelow_def`,
  `LinearPMap.mem_pencilEigenvaluesBelow_iff`
* `LinearPMap.finrank_complexifyL2_submodule`, `LinearPMap.orthogonal_complexifyL2_eq`
* `LinearPMap.finrank_ker_subScalar_eq_finrank_complex_resolvent`
* `LinearPMap.quad_lower_of_resolvent_bound`
* `LinearPMap.pencilMinimax_le_of_orthonormal_eigenvectors`,
  `LinearPMap.pencilMinimax_lt_of_orthonormal_eigenvectors`
* `LinearPMap.realSpectrum_neg_resolvent_below_correspondence`,
  `LinearPMap.neg_inv_lt_essentialInf_neg_resolvent`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section RealComplexificationBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The set of real eigenvalues of a partial linear map `P : H →ₗ.[ℝ] H` strictly below `Λ`. -/
def pencilEigenvaluesBelow (P : H →ₗ.[ℝ] H) (Λ : ℝ) : Set ℝ :=
  {lam : ℝ | lam < Λ ∧ (P.subScalar lam).ker ≠ ⊥}

omit [CompleteSpace H] in
/-- Definitional unfolding of `LinearPMap.pencilEigenvaluesBelow`. -/
theorem pencilEigenvaluesBelow_def (P : H →ₗ.[ℝ] H) (Λ : ℝ) :
    pencilEigenvaluesBelow P Λ = {lam : ℝ | lam < Λ ∧ (P.subScalar lam).ker ≠ ⊥} := (rfl)

omit [CompleteSpace H] in
@[simp]
theorem mem_pencilEigenvaluesBelow_iff (P : H →ₗ.[ℝ] H) (Λ lam : ℝ) :
    lam ∈ pencilEigenvaluesBelow P Λ ↔ lam < Λ ∧ (P.subScalar lam).ker ≠ ⊥ := Iff.rfl

omit [CompleteSpace H] in
/-- Complexifying a real subspace `V : Submodule ℝ H` preserves finite-dimensionality and
`Module.finrank`: `Module.finrank ℂ V.complexifyL2 = Module.finrank ℝ V`. -/
lemma finrank_complexifyL2_submodule (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    FiniteDimensional ℂ V.complexifyL2 ∧
      Module.finrank ℂ V.complexifyL2 = Module.finrank ℝ V := by
  let b := Module.finBasis ℝ V
  let emb : Fin (Module.finrank ℝ V) → WithLp 2 (Complexification H) :=
    fun i ↦ toLp 2 (Complexification.ofReal (b i : H))
  have hemb_mem (i : Fin (Module.finrank ℝ V)) : emb i ∈ V.complexifyL2 := by
    rw [Submodule.mem_complexifyL2]
    exact ⟨by simp [emb], by simp [emb]⟩
  let c : Fin (Module.finrank ℝ V) → V.complexifyL2 := fun i ↦ ⟨emb i, hemb_mem i⟩
  have hc_li : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval : (∑ j, g j • emb j : WithLp 2 (Complexification H)) = 0 := by
      simpa [c] using congrArg Subtype.val hg
    have hre : ∑ j, (g j).re • (b j : H) = 0 := by
      simpa [emb, Complexification.reCLM_apply] using
        congrArg (fun z : WithLp 2 (Complexification H) ↦ Complexification.reCLM H z.ofLp) hval
    have him : ∑ j, (g j).im • (b j : H) = 0 := by
      simpa [emb, Complexification.imCLM_apply] using
        congrArg (fun z : WithLp 2 (Complexification H) ↦ Complexification.imCLM H z.ofLp) hval
    have hreV : ∑ j, (g j).re • b j = 0 := Subtype.ext (by simpa using hre)
    have himV : ∑ j, (g j).im • b j = 0 := Subtype.ext (by simpa using him)
    exact Complex.ext
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ hreV i)
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ himV i)
  have hc_span : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨z, hz⟩ _
    obtain ⟨hzr, hzi⟩ := (Submodule.mem_complexifyL2 V z).mp hz
    let α : Fin (Module.finrank ℝ V) → ℝ := b.repr ⟨z.ofLp.re, hzr⟩
    let β : Fin (Module.finrank ℝ V) → ℝ := b.repr ⟨z.ofLp.im, hzi⟩
    have hzr_eq : (⟨z.ofLp.re, hzr⟩ : V) = ∑ i, α i • b i := (b.sum_repr _).symm
    have hzi_eq : (⟨z.ofLp.im, hzi⟩ : V) = ∑ i, β i • b i := (b.sum_repr _).symm
    have hzrH : z.ofLp.re = ∑ i, α i • (b i : H) := by
      calc z.ofLp.re = ((⟨z.ofLp.re, hzr⟩ : V) : H) := rfl
        _ = ((∑ i, α i • b i : V) : H) := congrArg Subtype.val hzr_eq
        _ = ∑ i, α i • (b i : H) := by push_cast; rfl
    have hziH : z.ofLp.im = ∑ i, β i • (b i : H) := by
      calc z.ofLp.im = ((⟨z.ofLp.im, hzi⟩ : V) : H) := rfl
        _ = ((∑ i, β i • b i : V) : H) := congrArg Subtype.val hzi_eq
        _ = ∑ i, β i • (b i : H) := by push_cast; rfl
    have hz_eq : (⟨z, hz⟩ : V.complexifyL2) = ∑ i, (⟨α i, β i⟩ : ℂ) • c i := by
      apply Subtype.ext
      apply ofLp_injective 2
      apply Complexification.ext
      · calc z.ofLp.re = ∑ i, α i • (b i : H) := hzrH
          _ = Complexification.reCLM H
                ((↑(∑ i, (⟨α i, β i⟩ : ℂ) • c i : V.complexifyL2) :
                  WithLp 2 (Complexification H)).ofLp) := by
                simp [c, emb, Complexification.reCLM_apply]
          _ = _ := Complexification.reCLM_apply _
      · calc z.ofLp.im = ∑ i, β i • (b i : H) := hziH
          _ = Complexification.imCLM H
                ((↑(∑ i, (⟨α i, β i⟩ : ℂ) • c i : V.complexifyL2) :
                  WithLp 2 (Complexification H)).ofLp) := by
                simp [c, emb, Complexification.imCLM_apply]
          _ = _ := Complexification.imCLM_apply _
    rw [hz_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let B : Module.Basis (Fin (Module.finrank ℝ V)) ℂ V.complexifyL2 :=
    Module.Basis.mk hc_li hc_span.ge
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

omit [CompleteSpace H] in
/-- Orthogonal complement commutes with `Submodule.complexifyL2`:
`(V.complexifyL2)ᗮ = (Vᗮ).complexifyL2`. -/
lemma orthogonal_complexifyL2_eq (V : Submodule ℝ H) :
    (V.complexifyL2)ᗮ = (Vᗮ).complexifyL2 := by
  ext z
  rw [Submodule.mem_orthogonal, Submodule.mem_complexifyL2]
  constructor
  · intro hz
    refine ⟨(Submodule.mem_orthogonal V z.ofLp.re).mpr fun v hv ↦ ?_,
      (Submodule.mem_orthogonal V z.ofLp.im).mpr fun v hv ↦ ?_⟩
    · have hvC : toLp 2 (Complexification.ofReal v) ∈ V.complexifyL2 :=
        (Submodule.mem_complexifyL2 V _).mpr ⟨by simpa using hv, by simp⟩
      have h0 := congrArg Complex.re (hz _ hvC)
      simpa [WithLp.complexification_re_inner] using h0
    · have hvC : toLp 2 (Complexification.ofReal v) ∈ V.complexifyL2 :=
        (Submodule.mem_complexifyL2 V _).mpr ⟨by simpa using hv, by simp⟩
      have h0 := congrArg Complex.im (hz _ hvC)
      simpa [WithLp.complexification_im_inner] using h0
  · rintro ⟨hzr, hzi⟩ u hu
    obtain ⟨hur, hui⟩ := (Submodule.mem_complexifyL2 V u).mp hu
    apply Complex.ext
    · simp only [WithLp.complexification_re_inner, Complex.zero_re]
      rw [(Submodule.mem_orthogonal V _).mp hzr _ hur,
        (Submodule.mem_orthogonal V _).mp hzi _ hui, add_zero]
    · simp only [WithLp.complexification_im_inner, Complex.zero_im]
      rw [(Submodule.mem_orthogonal V _).mp hzr _ hui,
        (Submodule.mem_orthogonal V _).mp hzi _ hur, sub_self]

omit [CompleteSpace H] in
/-- For any bounded real operator `W : H →L[ℝ] H` and real scalar `ν : ℝ`,
`(-W.complexifyL2 - (ν : ℂ) • 1).ker = (W + ν • id).ker.complexifyL2`. -/
lemma ker_neg_complexifyL2_sub_smul (W : H →L[ℝ] H) (ν : ℝ) :
    (-W.complexifyL2 - (ν : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)).ker =
      (W + ν • ContinuousLinearMap.id ℝ H).ker.complexifyL2 := by
  let T : H →L[ℝ] H := W + ν • ContinuousLinearMap.id ℝ H
  have hop : -W.complexifyL2 - (ν : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _) =
      (-T).complexifyL2 := by
    calc -W.complexifyL2 - (ν : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)
        = -W.complexifyL2 - ν • (ContinuousLinearMap.id ℝ H).complexifyL2 := by
            rw [ContinuousLinearMap.one_def, ← ContinuousLinearMap.complexifyL2_id,
              Complex.coe_smul]
      _ = -(W.complexifyL2 + (ν • ContinuousLinearMap.id ℝ H).complexifyL2) := by
            rw [ContinuousLinearMap.complexifyL2_smul]; abel
      _ = -(T.complexifyL2) := by rw [← ContinuousLinearMap.complexifyL2_add]
      _ = (-T).complexifyL2 := by
            simpa using ((ContinuousLinearMap.complexifyL2ₗᵢ H H).map_neg T).symm
  rw [hop]
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_complexifyL2, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 : ((-T).complexifyL2 z).ofLp = 0 := congrArg WithLp.ofLp h
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply] at h1
    have hre := congrArg Complexification.re h1
    have him := congrArg Complexification.im h1
    simp only [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
      _root_.neg_apply, Complexification.zero_re, Complexification.zero_im, neg_eq_zero] at hre him
    exact ⟨hre, him⟩
  · rintro ⟨hre, him⟩
    change T z.ofLp.re = 0 at hre
    change T z.ofLp.im = 0 at him
    change (-T).complexifyL2 z = 0
    apply ofLp_injective 2
    rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ofLp_zero]
    apply Complexification.ext
    · rw [ContinuousLinearMap.complexify_apply_re, _root_.neg_apply, hre, neg_zero,
        Complexification.zero_re]
    · rw [ContinuousLinearMap.complexify_apply_im, _root_.neg_apply, him, neg_zero,
        Complexification.zero_im]

omit [CompleteSpace H] in
/-- On `H`, for `-c ∈ P.resolventSet` (`W := -P.resolvent (-c)`) and `lam : ℝ` with `lam + c ≠ 0`,
`LinearPMap.ker (P.subScalar lam) = (W + (-(lam + c)⁻¹) • id).ker`. -/
lemma ker_subScalar_eq_ker_neg_resolvent {P : H →ₗ.[ℝ] H} {c lam : ℝ}
    (hc : -c ∈ P.resolventSet) (hlc : lam + c ≠ 0) :
    (P.subScalar lam).ker =
      ((-P.resolvent (-c)) + (-(lam + c)⁻¹) • ContinuousLinearMap.id ℝ H).ker := by
  let W : H →L[ℝ] H := -P.resolvent (-c)
  ext x
  rw [LinearPMap.mem_ker_iff, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl, hy⟩
    rw [subScalar_apply, sub_eq_zero] at hy
    let yP : P.domain := ⟨y, (subScalar_domain P lam) ▸ y.2⟩
    have hPy : P yP = lam • (yP : H) := hy
    have hleft := resolvent_smul_sub_apply hc yP
    have hcomb : (-c) • (yP : H) - P yP = (-(lam + c)) • (yP : H) := by
      rw [hPy]; module
    rw [hcomb, ContinuousLinearMap.map_smul] at hleft
    have hWy : (lam + c) • W (yP : H) = (yP : H) := by
      change (lam + c) • (-P.resolvent (-c) (yP : H)) = (yP : H)
      rw [smul_neg, ← neg_smul]
      exact hleft
    have hWy' : W (yP : H) = (lam + c)⁻¹ • (yP : H) := by
      calc W (yP : H) = (lam + c)⁻¹ • ((lam + c) • W (yP : H)) := by
            rw [smul_smul, inv_mul_cancel₀ hlc, one_smul]
        _ = (lam + c)⁻¹ • (yP : H) := by rw [hWy]
    change W (yP : H) + (-(lam + c)⁻¹) • (yP : H) = 0
    rw [hWy', neg_smul, add_neg_cancel]
  · intro hx
    have hWx : W x = (lam + c)⁻¹ • x := by
      have h1 : W x + (-(lam + c)⁻¹) • x = 0 := hx
      rw [neg_smul, add_eq_zero_iff_eq_neg, neg_neg] at h1
      exact h1
    have hRx : P.resolvent (-c) x = (-(lam + c)⁻¹) • x := by
      have h1 : -P.resolvent (-c) x = (lam + c)⁻¹ • x := hWx
      rw [neg_eq_iff_eq_neg] at h1
      simpa [neg_smul] using h1
    have hx_dom : x ∈ P.domain := by
      have hmem := resolvent_mem_domain hc x
      rw [hRx] at hmem
      have hsm := P.domain.smul_mem (-(lam + c)) hmem
      rwa [smul_smul, neg_mul_neg, mul_inv_cancel₀ hlc, one_smul] at hsm
    refine ⟨⟨x, (subScalar_domain P lam).symm ▸ hx_dom⟩, rfl, ?_⟩
    rw [subScalar_apply, sub_eq_zero]
    have hright := smul_sub_apply_resolvent hc x
    have hsub : (⟨P.resolvent (-c) x, resolvent_mem_domain hc x⟩ : P.domain) =
        (-(lam + c)⁻¹) • (⟨x, hx_dom⟩ : P.domain) := Subtype.ext hRx
    rw [hsub, P.map_smul, hRx] at hright
    have hmul := congrArg (fun v : H ↦ (lam + c) • v) hright
    simp only [smul_sub, smul_smul] at hmul
    have h1 : (lam + c) * (-(lam + c)⁻¹) = -1 := by field_simp [hlc]
    have h2 : (lam + c) * (-c * -(lam + c)⁻¹) = c := by field_simp [hlc]
    rw [h2, h1] at hmul
    change c • x - (-1 : ℝ) • P ⟨x, hx_dom⟩ = (lam + c) • x at hmul
    rw [neg_one_smul, sub_neg_eq_add] at hmul
    calc P ⟨x, hx_dom⟩ = (lam + c) • x - c • x := eq_sub_of_add_eq' hmul
      _ = lam • x := by module

omit [CompleteSpace H] in
/-- Equality of complex resolvent eigenspace dimension and real operator eigenspace dimension. -/
lemma finrank_ker_subScalar_eq_finrank_complex_resolvent {P : H →ₗ.[ℝ] H} {c lam : ℝ}
    (hc : -c ∈ P.resolventSet) (hlc : lam + c ≠ 0)
    (hfd : FiniteDimensional ℂ
      ((-(-P.resolvent (-c)).complexifyL2) -
        ((-(lam + c)⁻¹ : ℝ) : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)).ker) :
    FiniteDimensional ℝ (P.subScalar lam).ker ∧
      Module.finrank ℝ (P.subScalar lam).ker =
        Module.finrank ℂ ((-(-P.resolvent (-c)).complexifyL2) -
          ((-(lam + c)⁻¹ : ℝ) : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)).ker := by
  let W : H →L[ℝ] H := -P.resolvent (-c)
  let K : Submodule ℝ H := (P.subScalar lam).ker
  have hK_eq : K = (W + (-(lam + c)⁻¹) • ContinuousLinearMap.id ℝ H).ker :=
    ker_subScalar_eq_ker_neg_resolvent hc hlc
  have hK_c : ((-W.complexifyL2) -
      ((-(lam + c)⁻¹ : ℝ) : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)).ker =
      K.complexifyL2 := by
    rw [hK_eq]
    exact ker_neg_complexifyL2_sub_smul W (-(lam + c)⁻¹)
  have hfd_Kc : FiniteDimensional ℂ K.complexifyL2 := hK_c ▸ hfd
  have hfd_K : FiniteDimensional ℝ K := by
    have hR : FiniteDimensional ℝ K.complexifyL2 := FiniteDimensional.trans ℝ ℂ K.complexifyL2
    let projRe : K.complexifyL2 →ₗ[ℝ] K :=
      { toFun := fun z ↦ ⟨z.1.ofLp.re, ((Submodule.mem_complexifyL2 K z.1).mp z.2).1⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by apply Subtype.ext; simp }
    refine LinearMap.finiteDimensional_of_surjective projRe (LinearMap.range_eq_top.mpr fun x ↦ ?_)
    have hx_mem : toLp 2 (Complexification.ofReal x.1) ∈ K.complexifyL2 := by
      rw [Submodule.mem_complexifyL2]
      exact ⟨by simp, by simp⟩
    refine ⟨⟨toLp 2 (Complexification.ofReal x.1), hx_mem⟩, ?_⟩
    apply Subtype.ext
    change (toLp 2 (Complexification.ofReal x.1)).ofLp.re = x.1
    simp
  have hdim := (finrank_complexifyL2_submodule K).2
  exact ⟨hfd_K, by rw [hK_c, hdim]⟩

/-- For a bounded self-adjoint nonnegative operator `W : H →L[ℝ] H` and a closed `W`-invariant
subspace `M` on which `⟪y, W y⟫_ℝ ≤ B * ‖y‖ ^ 2` (`0 < B`), we have
`‖W y‖ ^ 2 ≤ B * ⟪y, W y⟫_ℝ` for all `y ∈ M`. -/
lemma norm_apply_sq_le_of_invariant_bound {W : H →L[ℝ] H}
    (hW_sa : IsSelfAdjoint W) (hW_pos : ∀ z : H, 0 ≤ ⟪z, W z⟫_ℝ)
    {M : Submodule ℝ H} [CompleteSpace M] (hM_inv : ∀ y ∈ M, W y ∈ M)
    {B : ℝ} (hB_pos : 0 < B) (hbound : ∀ y ∈ M, ⟪y, W y⟫_ℝ ≤ B * ‖y‖ ^ 2)
    {y : H} (hyM : y ∈ M) :
    ‖W y‖ ^ 2 ≤ B * ⟪y, W y⟫_ℝ := by
  let WM : M →L[ℝ] M :=
    { toFun := fun z ↦ ⟨W z.1, hM_inv z.1 z.2⟩
      map_add' := fun x z ↦ Subtype.ext (W.map_add x.1 z.1)
      map_smul' := fun r z ↦ Subtype.ext (W.map_smul r z.1)
      cont := Continuous.subtype_mk (W.continuous.comp continuous_subtype_val) _ }
  have hWM_sa : IsSelfAdjoint WM := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW_sa) u.1 v.1
  have hWM_pos : ∀ z : M, 0 ≤ ⟪z, WM z⟫_ℝ := fun z ↦ hW_pos z.1
  have hWM_norm : ‖WM‖ ≤ B := by
    by_cases hWM0 : WM = 0
    · rw [hWM0, norm_zero]; exact hB_pos.le
    · have hnorm_pos : 0 < ‖WM‖ := norm_pos_iff.mpr hWM0
      have hsq : ∀ z : M, ‖WM z‖ ≤ Real.sqrt (‖WM‖ * B) * ‖z‖ := fun z ↦ by
        have h1 := norm_apply_sq_le_opNorm_mul_inner hWM_sa hWM_pos z
        have h2 : ⟪z, WM z⟫_ℝ ≤ B * ‖z‖ ^ 2 := hbound z.1 z.2
        have h3 : ‖WM z‖ ^ 2 ≤ (‖WM‖ * B) * ‖z‖ ^ 2 := by nlinarith [h1, h2]
        have h4 : (Real.sqrt (‖WM‖ * B) * ‖z‖) ^ 2 = (‖WM‖ * B) * ‖z‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hnorm_pos.le hB_pos.le)]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h3.trans_eq h4.symm)
      have hle : ‖WM‖ ≤ Real.sqrt (‖WM‖ * B) :=
        WM.opNorm_le_bound (Real.sqrt_nonneg _) hsq
      have hsq2 : ‖WM‖ ^ 2 ≤ ‖WM‖ * B := by
        have := pow_le_pow_left₀ hnorm_pos.le hle 2
        rwa [Real.sq_sqrt (mul_nonneg hnorm_pos.le hB_pos.le)] at this
      nlinarith
  have hcs := norm_apply_sq_le_opNorm_mul_inner hWM_sa hWM_pos ⟨y, hyM⟩
  change ‖W y‖ ^ 2 ≤ ‖WM‖ * ⟪y, W y⟫_ℝ at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hWM_norm (hW_pos y))

/-- **Quadratic-form lower bound on `Vᗮ` from resolvent upper bound on `Vᗮ`**:
If `-c ∈ P.resolventSet`, `W = -P.resolvent (-c)` is self-adjoint and nonnegative, `V` is a
finite-dimensional subspace of `P.domain` satisfying `∀ v ∈ V, P v ∈ V`, and on `Vᗮ` we have
`⟪y, W y⟫_ℝ ≤ B * ‖y‖ ^ 2` (`0 < B`), then for every `x : P.domain` with `(x : H) ∈ Vᗮ`,
`(B⁻¹ - c) * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), P x⟫_ℝ`. -/
lemma quad_lower_of_resolvent_bound {P : H →ₗ.[ℝ] H} (hP_sym : P.IsFormalAdjoint P)
    {c B : ℝ} (hc : -c ∈ P.resolventSet)
    (hW_sa : IsSelfAdjoint (-P.resolvent (-c)))
    (hW_pos : ∀ y : H, 0 ≤ ⟪y, (-P.resolvent (-c)) y⟫_ℝ)
    {V : Submodule ℝ H} [FiniteDimensional ℝ V]
    (hV_dom : ∀ v ∈ V, v ∈ P.domain)
    (hV_inv : ∀ v (hv : v ∈ V), P ⟨v, hV_dom v hv⟩ ∈ V)
    (hB_pos : 0 < B)
    (hbound : ∀ y ∈ Vᗮ, ⟪y, (-P.resolvent (-c)) y⟫_ℝ ≤ B * ‖y‖ ^ 2)
    (x : P.domain) (hxV : (x : H) ∈ Vᗮ) :
    (B⁻¹ - c) * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), P x⟫_ℝ := by
  let W : H →L[ℝ] H := -P.resolvent (-c)
  have hW_sym : ∀ u v : H, ⟪W u, v⟫_ℝ = ⟪u, W v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hW_sa) u v
  let T_V : V →ₗ[ℝ] V :=
    { toFun := fun v ↦ ⟨c • v.1 + P ⟨v.1, hV_dom v.1 v.2⟩,
        V.add_mem (V.smul_mem c v.2) (hV_inv v.1 v.2)⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        have hPadd : P ⟨u.1 + v.1, hV_dom (u.1 + v.1) (u + v).2⟩ =
            P ⟨u.1, hV_dom u.1 u.2⟩ + P ⟨v.1, hV_dom v.1 v.2⟩ :=
          P.map_add ⟨u.1, hV_dom u.1 u.2⟩ ⟨v.1, hV_dom v.1 v.2⟩
        change c • (u.1 + v.1) + P ⟨u.1 + v.1, hV_dom (u.1 + v.1) (u + v).2⟩ =
          (c • u.1 + P ⟨u.1, hV_dom u.1 u.2⟩) + (c • v.1 + P ⟨v.1, hV_dom v.1 v.2⟩)
        rw [hPadd, smul_add]; abel
      map_smul' := fun r v ↦ by
        apply Subtype.ext
        have hPsmul : P ⟨r • v.1, hV_dom (r • v.1) (r • v).2⟩ =
            r • P ⟨v.1, hV_dom v.1 v.2⟩ :=
          P.map_smul r ⟨v.1, hV_dom v.1 v.2⟩
        change c • (r • v.1) + P ⟨r • v.1, hV_dom (r • v.1) (r • v).2⟩ =
          r • (c • v.1 + P ⟨v.1, hV_dom v.1 v.2⟩)
        rw [hPsmul, smul_add, smul_comm] }
  have hT_inj : Function.Injective T_V := fun u v huv ↦ by
    have hval : c • u.1 + P ⟨u.1, hV_dom u.1 u.2⟩ = c • v.1 + P ⟨v.1, hV_dom v.1 v.2⟩ :=
      congrArg Subtype.val huv
    have hsub : (-c) • (u.1 - v.1) - P (⟨u.1, hV_dom u.1 u.2⟩ - ⟨v.1, hV_dom v.1 v.2⟩) = 0 := by
      rw [P.map_sub, neg_smul, smul_sub]
      have : c • u.1 - c • v.1 + (P ⟨u.1, hV_dom u.1 u.2⟩ - P ⟨v.1, hV_dom v.1 v.2⟩) = 0 := by
        calc c • u.1 - c • v.1 + (P ⟨u.1, hV_dom u.1 u.2⟩ - P ⟨v.1, hV_dom v.1 v.2⟩)
            = (c • u.1 + P ⟨u.1, hV_dom u.1 u.2⟩) - (c • v.1 + P ⟨v.1, hV_dom v.1 v.2⟩) := by abel
          _ = 0 := sub_eq_zero.mpr hval
      calc -(c • u.1 - c • v.1) - (P ⟨u.1, hV_dom u.1 u.2⟩ - P ⟨v.1, hV_dom v.1 v.2⟩)
          = -(c • u.1 - c • v.1 + (P ⟨u.1, hV_dom u.1 u.2⟩ - P ⟨v.1, hV_dom v.1 v.2⟩)) := by abel
        _ = 0 := by rw [this, neg_zero]
    have h0 := resolvent_smul_sub_apply hc (⟨u.1, hV_dom u.1 u.2⟩ - ⟨v.1, hV_dom v.1 v.2⟩)
    change P.resolvent (-c) ((-c) • (u.1 - v.1) -
      P (⟨u.1, hV_dom u.1 u.2⟩ - ⟨v.1, hV_dom v.1 v.2⟩)) = u.1 - v.1 at h0
    rw [hsub, ContinuousLinearMap.map_zero] at h0
    exact Subtype.ext (sub_eq_zero.mp h0.symm)
  have hT_surj : Function.Surjective T_V := LinearMap.injective_iff_surjective.mp hT_inj
  have hW_V : ∀ v ∈ V, W v ∈ V := fun v hv ↦ by
    obtain ⟨u, hu⟩ := hT_surj ⟨v, hv⟩
    have hv_eq : c • u.1 + P ⟨u.1, hV_dom u.1 u.2⟩ = v := congrArg Subtype.val hu
    have hWu : W v = u.1 := by
      have hleft := resolvent_smul_sub_apply hc ⟨u.1, hV_dom u.1 u.2⟩
      have hv_eq' : v = -((-c) • u.1 - P ⟨u.1, hV_dom u.1 u.2⟩) := by
        rw [← hv_eq]; module
      change -P.resolvent (-c) v = u.1
      rw [hv_eq', ContinuousLinearMap.map_neg, neg_neg, hleft]
    rw [hWu]; exact u.2
  have hW_Vorth : ∀ y ∈ Vᗮ, W y ∈ Vᗮ := fun y hy ↦ by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [← hW_sym v y]
    exact (Submodule.mem_orthogonal V y).mp hy (W v) (hW_V v hv)
  have : CompleteSpace Vᗮ := (Submodule.isClosed_orthogonal V).completeSpace_coe
  let y : H := c • (x : H) + P x
  have hyV : y ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [inner_add_right, real_inner_smul_right,
      (Submodule.mem_orthogonal V (x : H)).mp hxV v hv, mul_zero, zero_add]
    have hsym := hP_sym ⟨v, hV_dom v hv⟩ x
    change ⟪P ⟨v, hV_dom v hv⟩, (x : H)⟫_ℝ = ⟪v, P x⟫_ℝ at hsym
    rw [← hsym]
    exact (Submodule.mem_orthogonal V (x : H)).mp hxV _ (hV_inv v hv)
  have hWy : W y = (x : H) := by
    have hleft := resolvent_smul_sub_apply hc x
    have hy_eq : y = -((-c) • (x : H) - P x) := by dsimp [y]; module
    change -P.resolvent (-c) y = (x : H)
    rw [hy_eq, ContinuousLinearMap.map_neg, neg_neg, hleft]
  have hcs := norm_apply_sq_le_of_invariant_bound hW_sa hW_pos hW_Vorth hB_pos hbound hyV
  rw [hWy] at hcs
  have hinner : ⟪y, (x : H)⟫_ℝ = c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
    dsimp [y]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm (P x)]
  rw [hinner] at hcs
  have hdiv : B⁻¹ * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
    rw [inv_mul_eq_div, div_le_iff₀ hB_pos]
    linarith
  linarith

omit [CompleteSpace H] in
/-- Orthonormal eigenvectors `e : Fin (n + 1) → A.domain` of `birmanSchwingerPencil A S γ` with
eigenvalues `lam i ≤ Λ` imply `pencilMinimax A S n γ ≤ Λ`. -/
lemma pencilMinimax_le_of_orthonormal_eigenvectors {A : H →ₗ.[ℝ] H}
    {S : H →L[ℝ] H} {γ : ℝ} {n : ℕ}
    {e : Fin (n + 1) → (birmanSchwingerPencil A S γ).domain}
    (he_orth : Orthonormal ℝ (fun i ↦ (e i : H)))
    {lam : Fin (n + 1) → ℝ}
    (he_eig : ∀ i, birmanSchwingerPencil A S γ (e i) = lam i • (e i : H))
    {Λ : ℝ} (hlam : ∀ i, lam i ≤ Λ)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ) :
    pencilMinimax A S n γ ≤ Λ := by
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range fun i ↦ (e i : H))
  have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW_dim : Module.finrank ℝ W = n + 1 := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  have hW_dom : ∀ y ∈ W, y ∈ A.domain := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) A.domain.zero_mem
      (fun _ _ _ _ h1 h2 ↦ A.domain.add_mem h1 h2)
      (fun c _ _ h1 ↦ A.domain.smul_mem c h1) hy
    obtain ⟨i, rfl⟩ := hz
    exact (e i).2
  have hquad_W : ∀ x : (birmanSchwingerPencil A S γ).domain, (x : H) ∈ W →
      ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ ≤ Λ * ‖(x : H)‖ ^ 2 := by
    intro x hxW
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxW
    have hx_eq : x = ∑ i, c i • e i := Subtype.ext (by simpa using hc.symm)
    have hLx : birmanSchwingerPencil A S γ x = ∑ i, (c i * lam i) • (e i : H) := by
      rw [hx_eq]
      change (birmanSchwingerPencil A S γ).toFun (∑ i, c i • e i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change birmanSchwingerPencil A S γ (c i • e i) = (c i * lam i) • (e i : H)
      rw [(birmanSchwingerPencil A S γ).map_smul, he_eig i, smul_smul]
    have hcoe : (x : H) = ∑ i, c i • (e i : H) := hc.symm
    have hnorm : ‖(x : H)‖ ^ 2 = ∑ i, (c i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hcoe, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_orth.1 i]
      ring
    have hinner : ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ = ∑ i, (c i) ^ 2 * lam i := by
      rw [hLx, hcoe, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 hji.symm, mul_zero, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he_orth.1 i]
      ring
    rw [hinner, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [sq_nonneg (c i), hlam i]
  rw [pencilMinimax_def]
  refine csSup_le (nonempty_pencilMinimaxSet A S n γ) fun _ ⟨V, hV, hdim, hr⟩ ↦ ?_
  have := hV
  rw [hr, pencilSubspaceRayleighInf_def]
  obtain ⟨x, hxW, hxV, hx1⟩ := exists_mem_domain_orthogonal_unit_of_lt
    (A := A) (W := W) (V := V) (by omega) hW_dom
  refine (csInf_le (bddBelow_pencilRayleighSet_of_gap hA_gap S γ Vᗮ) ⟨x, hxV, hx1, rfl⟩).trans ?_
  simpa [hx1] using hquad_W x hxW

omit [CompleteSpace H] in
/-- Strict version: orthonormal eigenvectors `e : Fin (n + 1) → domain` with `lam i < Λ` imply
`pencilMinimax A S n γ < Λ`. -/
lemma pencilMinimax_lt_of_orthonormal_eigenvectors {A : H →ₗ.[ℝ] H}
    {S : H →L[ℝ] H} {γ : ℝ} {n : ℕ}
    {e : Fin (n + 1) → (birmanSchwingerPencil A S γ).domain}
    (he_orth : Orthonormal ℝ (fun i ↦ (e i : H)))
    {lam : Fin (n + 1) → ℝ}
    (he_eig : ∀ i, birmanSchwingerPencil A S γ (e i) = lam i • (e i : H))
    {Λ : ℝ} (hlam : ∀ i, lam i < Λ)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ) :
    pencilMinimax A S n γ < Λ := by
  let M : ℝ := (Finset.univ.image lam).max' (Finset.univ_nonempty.image lam)
  have hM_lt : M < Λ := by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.max'_mem _ (Finset.univ_nonempty.image lam))
    change lam i = M at hi
    rw [← hi]
    exact hlam i
  have hle_M : ∀ i, lam i ≤ M := fun i ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem lam (Finset.mem_univ i))
  exact (pencilMinimax_le_of_orthonormal_eigenvectors he_orth he_eig hle_M hA_gap).trans_lt hM_lt

omit [CompleteSpace H] in
/-- Distinct real eigenspaces of a formally self-adjoint partial linear map are mutually
orthogonal. -/
lemma inner_eq_zero_of_subScalar_ker {P : H →ₗ.[ℝ] H} (hP : P.IsFormalAdjoint P)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂) {u v : H}
    (hu : u ∈ (P.subScalar lam₁).ker) (hv : v ∈ (P.subScalar lam₂).ker) :
    ⟪u, v⟫_ℝ = 0 := by
  obtain ⟨xu, rfl, hxu⟩ := LinearPMap.mem_ker_iff.mp hu
  obtain ⟨xv, rfl, hxv⟩ := LinearPMap.mem_ker_iff.mp hv
  rw [subScalar_apply, sub_eq_zero] at hxu hxv
  let uP : P.domain := ⟨xu.1, (subScalar_domain P lam₁) ▸ xu.2⟩
  let vP : P.domain := ⟨xv.1, (subScalar_domain P lam₂) ▸ xv.2⟩
  have hu' : P uP = lam₁ • (uP : H) := hxu
  have hv' : P vP = lam₂ • (vP : H) := hxv
  have hsym := hP uP vP
  change ⟪P uP, (vP : H)⟫_ℝ = ⟪(uP : H), P vP⟫_ℝ at hsym
  rw [hu', hv', real_inner_smul_left, real_inner_smul_right] at hsym
  have hdiff : (lam₁ - lam₂) * ⟪(uP : H), (vP : H)⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

omit [CompleteSpace H] in
/-- Complexification distributes over `sup` of two real subspaces. -/
lemma sup_complexifyL2 (U V : Submodule ℝ H) :
    (U ⊔ V).complexifyL2 = U.complexifyL2 ⊔ V.complexifyL2 := by
  refine le_antisymm ?_ (sup_le
    (fun z hz ↦ by
      obtain ⟨hr, hi⟩ := (Submodule.mem_complexifyL2 U z).mp hz
      exact (Submodule.mem_complexifyL2 _ z).mpr
        ⟨(le_sup_left : U ≤ U ⊔ V) hr, (le_sup_left : U ≤ U ⊔ V) hi⟩)
    (fun z hz ↦ by
      obtain ⟨hr, hi⟩ := (Submodule.mem_complexifyL2 V z).mp hz
      exact (Submodule.mem_complexifyL2 _ z).mpr
        ⟨(le_sup_right : V ≤ U ⊔ V) hr, (le_sup_right : V ≤ U ⊔ V) hi⟩))
  intro z hz
  obtain ⟨hr, hi⟩ := (Submodule.mem_complexifyL2 (U ⊔ V) z).mp hz
  obtain ⟨ur, hur, vr, hvr, hzr⟩ := Submodule.mem_sup.mp hr
  obtain ⟨ui, hui, vi, hvi, hzi⟩ := Submodule.mem_sup.mp hi
  have hz_eq : z = toLp 2 ⟨ur, ui⟩ + toLp 2 ⟨vr, vi⟩ := by
    apply ofLp_injective 2
    apply Complexification.ext
    · change z.ofLp.re = ur + vr; exact hzr.symm
    · change z.ofLp.im = ui + vi; exact hzi.symm
  rw [hz_eq]
  exact Submodule.add_mem_sup ((Submodule.mem_complexifyL2 U _).mpr ⟨hur, hui⟩)
    ((Submodule.mem_complexifyL2 V _).mpr ⟨hvr, hvi⟩)

omit [CompleteSpace H] in
/-- Complexification distributes over finite suprema of real subspaces. -/
lemma biSup_complexifyL2 {α : Type*} (s : Finset α) (f : α → Submodule ℝ H) :
    (⨆ i ∈ s, f i).complexifyL2 = ⨆ i ∈ s, (f i).complexifyL2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    ext z
    rw [Submodule.mem_complexifyL2, Submodule.mem_bot, Submodule.mem_bot]
    refine ⟨fun ⟨hr, hi⟩ ↦ ofLp_injective 2 (Complexification.ext hr hi), fun hz ↦ ?_⟩
    subst hz; simp
  | @insert a t hat ih =>
    rw [Finset.iSup_insert, Finset.iSup_insert, sup_complexifyL2, ih]

/-- Every eigenvalue `ν ∈ realSpectrum (-(-P.resolvent (-c)).complexifyL2)` with `ν < a` (where
`a < 0`) is strictly negative, non-zero, and corresponds to a real eigenvalue
`lam = (-ν)⁻¹ - c < (-a)⁻¹ - c` of `P`. -/
lemma realSpectrum_neg_resolvent_below_correspondence
    (hH : ¬ FiniteDimensional ℝ H) {P : H →ₗ.[ℝ] H} (hP_sym : P.IsFormalAdjoint P)
    {c Λ : ℝ} (hc : -c ∈ P.resolventSet)
    (hW_sa : IsSelfAdjoint (-P.resolvent (-c)))
    (hW_pos : ∀ y : H, 0 ≤ ⟪y, (-P.resolvent (-c)) y⟫_ℝ)
    (hΛc : 0 < Λ + c)
    (ha_ess : -(Λ + c)⁻¹ <
      ContinuousLinearMap.essentialInf (-((-P.resolvent (-c)).complexifyL2))) :
    let T := -((-P.resolvent (-c)).complexifyL2)
    let hT : IsSelfAdjoint T := (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
    let a := -(Λ + c)⁻¹
    (pencilEigenvaluesBelow P Λ).Finite ∧
      ∀ hfin : (pencilEigenvaluesBelow P Λ).Finite,
        (∀ lam ∈ hfin.toFinset, FiniteDimensional ℝ (P.subScalar lam).ker) ∧
        Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow T hT a) =
          ∑ lam ∈ hfin.toFinset, Module.finrank ℝ (P.subScalar lam).ker ∧
        ContinuousLinearMap.spectralSubspaceBelow T hT a =
          ((⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker : Submodule ℝ H)).complexifyL2 ∧
        FiniteDimensional ℝ (⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker : Submodule ℝ H) ∧
        Module.finrank ℝ (⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker : Submodule ℝ H) =
          ∑ lam ∈ hfin.toFinset, Module.finrank ℝ (P.subScalar lam).ker := by
  classical
  have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
    mt finiteDimensional_complexifyL2_iff.mp hH
  let W : H →L[ℝ] H := -P.resolvent (-c)
  let T : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H) := -W.complexifyL2
  have hT : IsSelfAdjoint T := (ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hW_sa).neg
  let a : ℝ := -(Λ + c)⁻¹
  have ha_neg : a < 0 := neg_neg_of_pos (inv_pos.mpr hΛc)
  have hgap_T : ∀ μ ∈ ContinuousLinearMap.realEssentialSpectrum T, a < μ := fun _ hμ ↦
    ha_ess.trans_le ((ContinuousLinearMap.isLeast_realEssentialSpectrum_essentialInf hHC hT).2 hμ)
  have hfin_T : (ContinuousLinearMap.realSpectrum T ∩ Set.Iio a).Finite :=
    (ContinuousLinearMap.finite_realSpectrum_inter_Iic_of_forall_lt hT hgap_T).subset
      (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
  have hmem_T_to_P : ∀ ν ∈ ContinuousLinearMap.realSpectrum T ∩ Set.Iio a,
      ν < 0 ∧ ((-ν)⁻¹ - c) ∈ pencilEigenvaluesBelow P Λ ∧
        FiniteDimensional ℝ (P.subScalar ((-ν)⁻¹ - c)).ker ∧
        Module.finrank ℝ (P.subScalar ((-ν)⁻¹ - c)).ker =
          Module.finrank ℂ (T - (ν : ℂ) • 1).ker := by
    rintro ν ⟨hν_spec, hν_lt⟩
    have hν_lt_a : ν < a := hν_lt
    have hν_neg : ν < 0 := lt_trans hν_lt_a ha_neg
    have hν_disc : ν ∈ ContinuousLinearMap.realDiscreteSpectrum T :=
      ContinuousLinearMap.mem_realDiscreteSpectrum_iff.mpr
        (ContinuousLinearMap.mem_discreteSpectrum_iff.mpr
          ⟨ContinuousLinearMap.mem_realSpectrum_iff.mp hν_spec,
            fun hess ↦ (lt_irrefl ν (lt_trans hν_lt_a
              (hgap_T ν (ContinuousLinearMap.mem_realEssentialSpectrum_iff.mpr hess)))).elim⟩)
    have hfd_C := ContinuousLinearMap.finiteDimensional_ker_of_mem_realDiscreteSpectrum hT hν_disc
    have hnt_C := ContinuousLinearMap.nontrivial_ker_of_mem_realDiscreteSpectrum hT hν_disc
    let lam : ℝ := (-ν)⁻¹ - c
    have hlc_pos : 0 < lam + c := by
      dsimp [lam]; rw [sub_add_cancel]; exact inv_pos.mpr (neg_pos.mpr hν_neg)
    have hν_eq : -(lam + c)⁻¹ = ν := by
      dsimp [lam]; rw [sub_add_cancel, inv_inv, neg_neg]
    have hfd_C' : FiniteDimensional ℂ
        ((-(-P.resolvent (-c)).complexifyL2) -
          ((-(lam + c)⁻¹ : ℝ) : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _)).ker := by
      rw [hν_eq]; exact hfd_C
    obtain ⟨hfd_R, hdim_eq⟩ := finrank_ker_subScalar_eq_finrank_complex_resolvent hc hlc_pos.ne'
      hfd_C'
    have hdim_eq' : Module.finrank ℝ (P.subScalar lam).ker =
        Module.finrank ℂ (T - (ν : ℂ) • 1).ker := by
      rw [hν_eq] at hdim_eq; exact hdim_eq
    have hpos_C : 0 < Module.finrank ℂ (T - (ν : ℂ) • 1).ker :=
      @Module.finrank_pos_iff_of_free ℂ _ _ _ _ |>.mpr hnt_C
    have hker_ne : (P.subScalar lam).ker ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim_eq'; omega
    have hlam_lt : lam < Λ := by
      have h1 : (-ν)⁻¹ < (-a)⁻¹ := inv_strictAnti₀ (neg_pos.mpr ha_neg) (neg_lt_neg hν_lt_a)
      have ha_inv : (-a)⁻¹ = Λ + c := by dsimp [a]; rw [neg_neg, inv_inv]
      have h2 : (-ν)⁻¹ < Λ + c := ha_inv ▸ h1
      dsimp [lam]; linarith
    exact ⟨hν_neg, ⟨hlam_lt, hker_ne⟩, hfd_R, hdim_eq'⟩
  have hmem_P_to_T : ∀ lam ∈ pencilEigenvaluesBelow P Λ,
      0 < lam + c ∧ -(lam + c)⁻¹ ∈ ContinuousLinearMap.realSpectrum T ∩ Set.Iio a := by
    rintro lam ⟨hlam_lt, hker_ne⟩
    obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    obtain ⟨xv, hxv_eq, hxv⟩ := LinearPMap.mem_ker_iff.mp hv_ker
    rw [subScalar_apply, sub_eq_zero] at hxv
    let uP : P.domain := ⟨xv.1, (subScalar_domain P lam) ▸ xv.2⟩
    have hPu : P uP = lam • (uP : H) := hxv
    have hv_eq_uP : (uP : H) = v := hxv_eq.symm
    have hlc_ne : lam + c ≠ 0 := fun h0 ↦ by
      have hlam_eq : lam = -c := eq_neg_of_add_eq_zero_left h0
      have hzero : (-c) • (uP : H) - P uP = 0 := by rw [hPu, hlam_eq, sub_self]
      have hleft := resolvent_smul_sub_apply hc uP
      rw [hzero, ContinuousLinearMap.map_zero, hv_eq_uP] at hleft
      exact hv0 hleft.symm
    have hvW : v ∈ (W + (-(lam + c)⁻¹) • ContinuousLinearMap.id ℝ H).ker := by
      rwa [← ker_subScalar_eq_ker_neg_resolvent hc hlc_ne]
    have hWv : W v = (lam + c)⁻¹ • v := by
      have h1 : W v + (-(lam + c)⁻¹) • v = 0 := LinearMap.mem_ker.mp hvW
      rw [neg_smul, add_eq_zero_iff_eq_neg, neg_neg] at h1
      exact h1
    have hlc_pos : 0 < lam + c := by
      by_contra hle
      have hneg : (lam + c)⁻¹ < 0 := inv_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hle) hlc_ne)
      have hnn := hW_pos v
      change 0 ≤ ⟪v, W v⟫_ℝ at hnn
      rw [hWv, real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
      have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      nlinarith
    let ν : ℝ := -(lam + c)⁻¹
    have hν_lt : ν < a := by
      dsimp [ν, a]
      exact neg_lt_neg (inv_strictAnti₀ hlc_pos (by linarith))
    have hvC_ker : toLp 2 (Complexification.ofReal v) ∈ (T - (ν : ℂ) • 1).ker := by
      rw [show T - (ν : ℂ) • (1 : WithLp 2 (Complexification H) →L[ℂ] _) =
        -W.complexifyL2 - (ν : ℂ) • 1 from rfl, ker_neg_complexifyL2_sub_smul,
        Submodule.mem_complexifyL2]
      exact ⟨by simpa [ν] using hvW, by simp⟩
    have hvC_ne : toLp 2 (Complexification.ofReal v) ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0
      rw [WithLp.complexification_norm_toLp_ofReal, norm_zero] at this
      exact hv0 (norm_eq_zero.mp this)
    have hspec : (ν : ℂ) ∈ _root_.spectrum ℂ T := by
      rw [_root_.spectrum.mem_iff]; rintro ⟨u, hu⟩
      let E := WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)
      let vC : WithLp 2 (Complexification H) := toLp 2 (Complexification.ofReal v)
      have h0 : (algebraMap ℂ E (ν : ℂ) - T) vC = 0 := by
        have h1 : T vC - (ν : ℂ) • vC = 0 := by simpa [vC] using LinearMap.mem_ker.mp hvC_ker
        change (ν : ℂ) • vC - T vC = 0
        rw [← neg_sub, h1, neg_zero]
      have hm : ((u⁻¹ : Eˣ) : E) * (u : E) = 1 := u.inv_val
      have hinv : ((u⁻¹ : Eˣ) : E) ((u : E) vC) = vC :=
        congrArg (fun f : E ↦ f vC) hm
      rw [hu, h0] at hinv
      have hzero : ((u⁻¹ : Eˣ) : E) 0 = 0 := ContinuousLinearMap.map_zero _
      rw [hzero] at hinv
      exact hvC_ne hinv.symm
    exact ⟨hlc_pos, ContinuousLinearMap.mem_realSpectrum_iff.mpr hspec, hν_lt⟩
  have hsub_img : pencilEigenvaluesBelow P Λ ⊆
      (fun ν : ℝ ↦ (-ν)⁻¹ - c) '' (ContinuousLinearMap.realSpectrum T ∩ Set.Iio a) := by
    intro lam hlam
    obtain ⟨hlc_pos, hmemT⟩ := hmem_P_to_T lam hlam
    refine ⟨-(lam + c)⁻¹, hmemT, ?_⟩
    dsimp only
    rw [neg_neg, inv_inv, add_sub_cancel_right]
  have hfin_P : (pencilEigenvaluesBelow P Λ).Finite :=
    (hfin_T.image _).subset hsub_img
  refine ⟨hfin_P, fun hfin ↦ ?_⟩
  have hfd_each : ∀ lam ∈ hfin.toFinset, FiniteDimensional ℝ (P.subScalar lam).ker := by
    intro lam hlam
    rw [Set.Finite.mem_toFinset] at hlam
    obtain ⟨hlc_pos, hmemT⟩ := hmem_P_to_T lam hlam
    have hd := (hmem_T_to_P _ hmemT).2.2.1
    rwa [neg_neg, inv_inv, add_sub_cancel_right] at hd
  have hsum_eq : Module.finrank ℂ (ContinuousLinearMap.spectralSubspaceBelow T hT a) =
      ∑ lam ∈ hfin.toFinset, Module.finrank ℝ (P.subScalar lam).ker := by
    rw [ContinuousLinearMap.finrank_spectralSubspaceBelow_eq_sum_finrank_ker hT hgap_T hfin_T]
    refine Finset.sum_bij (fun ν hν ↦ (-ν)⁻¹ - c)
      (fun ν hν ↦ hfin.mem_toFinset.mpr (hmem_T_to_P ν (hfin_T.mem_toFinset.mp hν)).2.1)
      (fun ν₁ hν₁ ν₂ hν₂ heq ↦ by
        have h1 : (-ν₁)⁻¹ = (-ν₂)⁻¹ := by linarith
        exact neg_inj.mp (inv_inj.mp h1))
      (fun lam hlam ↦ by
        obtain ⟨hlc_pos, hmemT⟩ := hmem_P_to_T lam (hfin.mem_toFinset.mp hlam)
        exact ⟨-(lam + c)⁻¹, hfin_T.mem_toFinset.mpr hmemT,
          by rw [neg_neg, inv_inv, add_sub_cancel_right]⟩)
      (fun ν hν ↦ ((hmem_T_to_P ν (hfin_T.mem_toFinset.mp hν)).2.2.2).symm)
  have hsub_eq : ContinuousLinearMap.spectralSubspaceBelow T hT a =
      ((⨆ lam ∈ hfin.toFinset, (P.subScalar lam).ker : Submodule ℝ H)).complexifyL2 := by
    rw [ContinuousLinearMap.spectralSubspaceBelow_eq_iSup_ker hT hgap_T, biSup_complexifyL2]
    refine le_antisymm
      (iSup₂_le fun ν hν ↦ ?_)
      (iSup₂_le fun lam hlam ↦ ?_)
    · let lam : ℝ := (-ν)⁻¹ - c
      have hν_neg := (hmem_T_to_P ν hν).1
      have hlam_mem : lam ∈ hfin.toFinset :=
        hfin.mem_toFinset.mpr (hmem_T_to_P ν hν).2.1
      have hlc_pos : 0 < lam + c := by
        dsimp [lam]; rw [sub_add_cancel]; exact inv_pos.mpr (neg_pos.mpr hν_neg)
      have hν_eq : -(lam + c)⁻¹ = ν := by dsimp [lam]; rw [sub_add_cancel, inv_inv, neg_neg]
      have hker_eq : (T - (ν : ℂ) • 1).ker = ((P.subScalar lam).ker).complexifyL2 := by
        rw [← hν_eq, ker_subScalar_eq_ker_neg_resolvent hc hlc_pos.ne']
        exact ker_neg_complexifyL2_sub_smul W (-(lam + c)⁻¹)
      rw [hker_eq]
      exact le_iSup₂ (f := fun l (_ : l ∈ hfin.toFinset) ↦ ((P.subScalar l).ker).complexifyL2)
        lam hlam_mem
    · obtain ⟨hlc_pos, hmemT⟩ := hmem_P_to_T lam (hfin.mem_toFinset.mp hlam)
      let ν : ℝ := -(lam + c)⁻¹
      have hker_eq : ((P.subScalar lam).ker).complexifyL2 = (T - (ν : ℂ) • 1).ker := by
        rw [ker_subScalar_eq_ker_neg_resolvent hc hlc_pos.ne']
        exact (ker_neg_complexifyL2_sub_smul W (-(lam + c)⁻¹)).symm
      rw [hker_eq]
      exact le_iSup₂ (f := fun μ (_ : μ ∈ ContinuousLinearMap.realSpectrum T ∩ Set.Iio a) ↦
        (T - (μ : ℂ) • 1).ker) ν hmemT
  have hreal_finrank : ∀ s : Finset ℝ,
      (∀ lam ∈ s, FiniteDimensional ℝ (P.subScalar lam).ker) →
      FiniteDimensional ℝ (⨆ lam ∈ s, (P.subScalar lam).ker : Submodule ℝ H) ∧
        Module.finrank ℝ (⨆ lam ∈ s, (P.subScalar lam).ker : Submodule ℝ H) =
          ∑ lam ∈ s, Module.finrank ℝ (P.subScalar lam).ker := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      have hbot : (⨆ lam ∈ (∅ : Finset ℝ), (P.subScalar lam).ker : Submodule ℝ H) = ⊥ := by simp
      rw [hbot, Finset.sum_empty]
      exact ⟨inferInstance, finrank_bot ℝ H⟩
    | @insert b t hbt ih =>
      obtain ⟨hfd_t, hsum_t⟩ := ih fun lam hlam ↦ hs lam (Finset.mem_insert_of_mem hlam)
      have : FiniteDimensional ℝ (P.subScalar b).ker := hs b (Finset.mem_insert_self b t)
      have : FiniteDimensional ℝ (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H) := hfd_t
      have horth_sub : (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H) ≤
          ((P.subScalar b).ker)ᗮ := by
        refine iSup₂_le fun lam hlam v hv ↦ (Submodule.mem_orthogonal _ v).mpr fun u hu ↦ ?_
        exact inner_eq_zero_of_subScalar_ker hP_sym (fun heq : b = lam ↦ hbt (heq ▸ hlam)) hu hv
      have hinf : (P.subScalar b).ker ⊓ (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H) = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxb, hxt⟩
        have hx0 := (Submodule.mem_orthogonal _ x).mp (horth_sub hxt) x hxb
        rw [real_inner_self_eq_norm_sq] at hx0
        exact (Submodule.mem_bot ℝ).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hx0))
      rw [Finset.iSup_insert, Finset.sum_insert hbt]
      refine ⟨inferInstance, ?_⟩
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (P.subScalar b).ker
        (⨆ lam ∈ t, (P.subScalar lam).ker : Submodule ℝ H)
      rw [hinf, finrank_bot, add_zero, hsum_t] at hadd
      exact hadd
  obtain ⟨hfd_sup, hdim_sup⟩ := hreal_finrank hfin.toFinset hfd_each
  exact ⟨hfd_each, hsum_eq, hsub_eq, hfd_sup, hdim_sup⟩

/-- **Shifted-resolvent essential infimum bound**: on infinite-dimensional `H`, for `0 < γ` and
`c > max 0 (max (γ⁻¹ * ‖S.comp S‖ - ε) (-Λ))`, if `Λ < ε` or
`((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)`, then
`-(Λ + c)⁻¹ < essentialInf (-((-((birmanSchwingerPencil A S γ).resolvent (-c))).complexifyL2))`. -/
lemma neg_inv_lt_essentialInf_neg_resolvent
    (hH : ¬ FiniteDimensional ℝ H) {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv))
    {γ c Λ : ℝ} (hγ : 0 < γ) (hc_bd : γ⁻¹ * ‖S.comp S‖ - ε < c)
    (hΛc : 0 < Λ + c)
    (hΛ : Λ < ε ∨ ((pencilEssentialSpectrum A).Nonempty ∧ Λ < pencilEssentialInf A)) :
    -(Λ + c)⁻¹ < ContinuousLinearMap.essentialInf
      (-((- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2)) := by
  have hHC : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) :=
    mt finiteDimensional_complexifyL2_iff.mp hH
  obtain ⟨hresA, _, hK⟩ :=
    isCompactOperator_sub_neg_resolvent_pencil hA hA_gap hAinv_left hS hcomp hγ hc_bd
  have hSS_nn : 0 ≤ γ⁻¹ * ‖S.comp S‖ := mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg _)
  have hδA : 0 < ε + c := by linarith
  have hgapA : ∀ x : A.domain, (ε + c) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), A x⟫_ℝ :=
    fun x ↦ by linarith [hA_gap x]
  obtain ⟨_, hWA_sa, hWA_pos, -⟩ := mem_resolventSet_neg_of_shifted_gap hA hδA hgapA
  let WA := (-A.resolvent (-c)).complexifyL2
  let WL := (- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2
  have hWL_eq : WL = WA + ((- (birmanSchwingerPencil A S γ).resolvent (-c) -
      (-A.resolvent (-c)))).complexifyL2 := by
    dsimp [WL, WA]
    rw [← ContinuousLinearMap.complexifyL2_add]
    congr 1; abel
  have hess_eq : ContinuousLinearMap.essentialInf (-WL) =
      -ContinuousLinearMap.essentialSup WA := by
    rw [ContinuousLinearMap.essentialInf_neg, hWL_eq,
      ContinuousLinearMap.essentialSup_add_of_isCompactOperator WA
        (isCompactOperator_complexifyL2 hK)]
  rw [hess_eq]
  have hWA_saC : IsSelfAdjoint WA := ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hWA_sa
  have hgreatest := ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hHC hWA_saC
  let s : ℝ := ContinuousLinearMap.essentialSup WA
  change -(Λ + c)⁻¹ < -s
  rw [neg_lt_neg_iff]
  have hs_nonneg : 0 ≤ s := by
    have hs_spec : s ∈ ContinuousLinearMap.realSpectrum WA :=
      ContinuousLinearMap.realEssentialSpectrum_subset_realSpectrum WA hgreatest.1
    have hnt : Nontrivial (WithLp 2 (Complexification H)) := by
      by_contra hsub
      have : Subsingleton (WithLp 2 (Complexification H)) := not_nontrivial_iff_subsingleton.mp hsub
      exact hHC inferInstance
    have hray_lo : 0 ≤ ContinuousLinearMap.rayleighInf WA :=
      ContinuousLinearMap.le_rayleighInf_of_forall_re_inner_le WA fun z _ ↦ by
        have hre : (⟪WA z, z⟫_ℂ).re =
            ⟪z.ofLp.re, (-A.resolvent (-c)) z.ofLp.re⟫_ℝ +
              ⟪z.ofLp.im, (-A.resolvent (-c)) z.ofLp.im⟫_ℝ := by
          rw [WithLp.complexification_re_inner, ContinuousLinearMap.ofLp_complexifyL2_apply,
            ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
            real_inner_comm ((-A.resolvent (-c)) z.ofLp.re),
            real_inner_comm ((-A.resolvent (-c)) z.ofLp.im)]
        rw [hre]
        exact add_nonneg (hWA_pos _) (hWA_pos _)
    exact hray_lo.trans ((ContinuousLinearMap.isLeast_realSpectrum_rayleighInf hWA_saC).2 hs_spec)
  rcases hs_nonneg.eq_or_lt with hs0 | hs_pos
  · rw [← hs0]; exact inv_pos.mpr hΛc
  · have hs_inv_mem : s⁻¹ - c ∈ pencilEssentialSpectrum A := by
      have hlc : (s⁻¹ - c) + c ≠ 0 := by rw [sub_add_cancel]; exact inv_ne_zero hs_pos.ne'
      rw [mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hresA hlc, sub_add_cancel, inv_inv]
      exact hgreatest.1
    have hneA : (pencilEssentialSpectrum A).Nonempty := ⟨s⁻¹ - c, hs_inv_mem⟩
    have hbdA : BddBelow (pencilEssentialSpectrum A) :=
      ⟨ε, fun _ hlam ↦ le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hlam⟩
    have hinf_le : pencilEssentialInf A ≤ s⁻¹ - c := csInf_le hbdA hs_inv_mem
    have hΛ_lt_inf : Λ < pencilEssentialInf A := by
      rcases hΛ with hΛε | ⟨_, hΛinf⟩
      · exact hΛε.trans_le (le_pencilEssentialInf_of_gap hA hε hA_gap hneA)
      · exact hΛinf
    have hlt_sinv : Λ + c < s⁻¹ := by linarith
    exact (lt_inv_comm₀ hΛc hs_pos).mp hlt_sinv

end RealComplexificationBridge

end LinearPMap
