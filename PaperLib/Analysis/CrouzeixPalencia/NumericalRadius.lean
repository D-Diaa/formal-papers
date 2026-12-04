module

public import PaperLib.Analysis.CrouzeixPalencia.SpectralSet

import Mathlib.Analysis.Convex.Topology

/-!
# Möbius Spectral-to-Numerical-Radius Transfer and `√2` Corollary

Establishes the Möbius `1/2 (K + K⁻¹)` numerical-radius transfer and deduces `w(f(A)) ≤ √2
‖f‖_∞`.

## Main declarations

- `ContinuousLinearMap.numericalRadius_le_half_add_inv_of_mobius`.
- `ContinuousLinearMap.numericalRadius_evalOnOpen_le_sqrt_two`.
- `ContinuousLinearMap.numericalRadius_aeval_le_sqrt_two`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Real InnerProductSpace

namespace Complex

/-- Disk-automorphism bound: if $0 < r < 1$ and $\|w\| \le 1$, then $1 - r w \ne 0$ and
$\|(w - r)(1 - r w)^{-1}\| \le 1$. -/
theorem norm_mobiusSub_le {r : ℝ} (hr_pos : 0 < r) (hr_lt1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - (r : ℂ) * w ≠ 0 ∧ ‖(w - (r : ℂ)) * (1 - (r : ℂ) * w)⁻¹‖ ≤ 1 := by
  have hprod_lt1 : ‖(r : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith [norm_nonneg w]
  have hden_ne : 1 - (r : ℂ) * w ≠ 0 := by
    intro h0
    have h1 : (r : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hprod_lt1
    exact lt_irrefl 1 hprod_lt1
  refine ⟨hden_ne, ?_⟩
  have hden_pos : 0 < ‖1 - (r : ℂ) * w‖ := norm_pos_iff.mpr hden_ne
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hden_pos]
  have hw_sq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at h1
  have hsq_le : ‖w - (r : ℂ)‖ ^ 2 ≤ ‖1 - (r : ℂ) * w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have hdiff : ((1 - r * w.re) * (1 - r * w.re) + (-(r * w.im)) * (-(r * w.im))) -
        ((w.re - r) * (w.re - r) + w.im * w.im) =
        (1 - r ^ 2) * (1 - (w.re ^ 2 + w.im ^ 2)) := by ring
    have hr_sq : 0 ≤ 1 - r ^ 2 := by nlinarith
    nlinarith
  exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) hden_pos.le hsq_le

/-- Arithmetic simplification $\frac{1}{2}\bigl((1 + \sqrt{2}) + (1 + \sqrt{2})^{-1}\bigr) =
\sqrt{2}$. -/
theorem half_crouzeixPalencia_add_inv_eq_sqrt_two :
    ((1 + Real.sqrt 2) + (1 + Real.sqrt 2)⁻¹) / 2 = Real.sqrt 2 := by
  have hinv : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 :=
    inv_eq_of_mul_eq_one_right (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  rw [hinv]; ring

end Complex

namespace ContinuousLinearMap

section MobiusTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- **Abstract Möbius Spectral-to-Numerical-Radius Inequality**: if $T : H \toL[\mathbb{C}] H$ and
$1 < K$ satisfy that for every unimodular scalar $u \in \mathbb{C}$ ($\|u\| = 1$) there exists
$U_{\mathrm{op}} : H \toL[\mathbb{C}] H$ with $\|U_{\mathrm{op}}\| \le K$ and
$u T - K^{-1} I = U_{\mathrm{op}} (I - K^{-1} u T)$, then $w(T) \le \frac{1}{2}(K + K^{-1})$. -/
theorem numericalRadius_le_half_add_inv_of_mobius (T : H →L[ℂ] H) {K : ℝ} (hK : 1 < K)
    (hmob : ∀ u : ℂ, ‖u‖ = 1 → ∃ U_op : H →L[ℂ] H, ‖U_op‖ ≤ K ∧
      u • T - ((K⁻¹ : ℝ) : ℂ) • 1 = U_op * (1 - ((K⁻¹ : ℝ) : ℂ) • (u • T))) :
    T.numericalRadius ≤ (K + K⁻¹) / 2 := by
  have hK_pos : 0 < K := lt_trans zero_lt_one hK
  have hr_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  rw [T.numericalRadius_le_iff (by positivity)]
  intro x hx_sp
  let z₀ : ℂ := ⟪x, T x⟫_ℂ
  by_cases hz₀ : z₀ = 0
  · change ‖z₀‖ ≤ _
    rw [hz₀, norm_zero]; positivity
  · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
    let u : ℂ := star z₀ / ‖z₀‖
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz₀_pos,
        div_self hz₀_pos.ne']
    obtain ⟨U_op, hU_norm, hU_eq⟩ := hmob u hu_norm
    let T₂ : H →L[ℂ] H := u • T
    have hre_T₂ : RCLike.re ⟪x, T₂ x⟫_ℂ = ‖z₀‖ := by
      have huz : u * z₀ = (‖z₀‖ : ℂ) := by
        dsimp only [u]
        have hst : star z₀ * z₀ = (‖z₀‖ : ℂ) ^ 2 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hn0 : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
        rw [div_mul_eq_mul_div, hst, sq, mul_div_cancel_right₀ _ hn0]
      dsimp only [T₂]
      rw [smul_apply, inner_smul_right]
      change RCLike.re (u * z₀) = ‖z₀‖
      rw [huz]; simp
    have hre_symm : RCLike.re ⟪T₂ x, x⟫_ℂ = ‖z₀‖ := by
      rw [← inner_conj_symm (T₂ x) x, RCLike.conj_re]
      exact hre_T₂
    let N_vec : H := (T₂ - ((K⁻¹ : ℝ) : ℂ) • 1) x
    let D_vec : H := (1 - ((K⁻¹ : ℝ) : ℂ) • T₂) x
    have hND_eq : N_vec = U_op D_vec := by
      dsimp only [N_vec, D_vec, T₂]
      rw [hU_eq, mul_apply_eq_comp]
    have hND_norm : ‖N_vec‖ ≤ K * ‖D_vec‖ := by
      rw [hND_eq]
      exact (U_op.le_opNorm D_vec).trans (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _))
    have hND_sq : ‖N_vec‖ ^ 2 ≤ K ^ 2 * ‖D_vec‖ ^ 2 := by
      have h1 := mul_self_le_mul_self (norm_nonneg _) hND_norm
      nlinarith
    have hN_expand : ‖N_vec‖ ^ 2 = ‖T₂ x‖ ^ 2 - 2 * K⁻¹ * ‖z₀‖ + (K⁻¹) ^ 2 := by
      have hNv : N_vec = T₂ x - ((K⁻¹ : ℝ) : ℂ) • x := by
        dsimp only [N_vec]
        rw [sub_apply, smul_apply, smul_apply, one_apply_eq_self]
      rw [hNv, @norm_sub_sq ℂ H _ _ _, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, hx_sp, mul_one, inner_smul_right]
      have hre_r : RCLike.re (((K⁻¹ : ℝ) : ℂ) * ⟪T₂ x, x⟫_ℂ) = K⁻¹ * RCLike.re ⟪T₂ x, x⟫_ℂ := by
        simp
      rw [hre_r, hre_symm]; ring
    have hD_expand : K ^ 2 * ‖D_vec‖ ^ 2 = K ^ 2 - 2 * K * ‖z₀‖ + ‖T₂ x‖ ^ 2 := by
      have hDv : D_vec = x - ((K⁻¹ : ℝ) : ℂ) • (T₂ x) := by
        change ((1 : H →L[ℂ] H) - ((K⁻¹ : ℝ) : ℂ) • T₂) x = x - ((K⁻¹ : ℝ) : ℂ) • (T₂ x)
        rw [sub_apply, one_apply_eq_self, smul_apply]
      rw [hDv, @norm_sub_sq ℂ H _ _ _, hx_sp, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, inner_smul_right]
      have hre_r : RCLike.re (((K⁻¹ : ℝ) : ℂ) * ⟪x, T₂ x⟫_ℂ) = K⁻¹ * RCLike.re ⟪x, T₂ x⟫_ℂ := by
        simp
      rw [hre_r, hre_T₂]
      field_simp [hK_pos.ne']
    rw [hN_expand, hD_expand] at hND_sq
    have hdiff_pos : 0 < K - K⁻¹ := by
      have : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
      linarith
    have hlin : 2 * (K - K⁻¹) * ‖z₀‖ ≤ (K - K⁻¹) * (K + K⁻¹) := by linarith
    change ‖z₀‖ ≤ (K + K⁻¹) / 2
    nlinarith

/-- **Disk-Algebra Möbius Spectral-to-Numerical-Radius Theorem**: if $1 < K$,
$\Omega$ is open and bounded, $\overline{W(A)} \subseteq \Omega$, and
$\|h(A)\| \le K \|h\|_\infty$ for all $h \in \mathcal{A}(\Omega)$, then
$w(f(A)) \le \frac{1}{2}(K + K^{-1}) \|f\|_\infty$ for all $f \in \mathcal{A}(\Omega)$. -/
theorem numericalRadius_evalOnOpen_le_of_norm_le (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hA : closure A.numericalRange ⊆ Ω) {K : ℝ} (hK : 1 < K)
    (hspec : ∀ (h : ℂ → ℂ) (hh : DiffContOnCl ℂ h Ω),
      ‖A.evalOnOpen hΩ hA h hh.differentiableOn‖ ≤ K * Complex.uniformNormOn h (closure Ω))
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    (A.evalOnOpen hΩ hA f hf.differentiableOn).numericalRadius ≤
      ((K + K⁻¹) / 2) * Complex.uniformNormOn f (closure Ω) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [numericalRadius_eq_zero_of_subsingleton]
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · simp [Complex.uniformNormOn_def]
    · have hbdd := hΩ_bdd.isCompact_closure.bddAbove_image
        (continuous_norm.comp_continuousOn hf.continuousOn)
      have hnn : 0 ≤ Complex.uniformNormOn f (closure Ω) := (norm_nonneg (f z₀)).trans
        (by
          simpa [Complex.uniformNormOn_def] using
            le_csSup hbdd (mem_image_of_mem _ (subset_closure hz₀)))
      have hK_pos : 0 < K := lt_trans zero_lt_one hK
      positivity
  · have hΩ_ne : Ω.Nonempty := A.numericalRange_nonempty.closure.mono hA
    obtain ⟨z₀, hz₀⟩ := hΩ_ne
    have hbdd_f : BddAbove ((fun z ↦ ‖f z‖) '' closure Ω) :=
      hΩ_bdd.isCompact_closure.bddAbove_image (continuous_norm.comp_continuousOn hf.continuousOn)
    have hM_nn : 0 ≤ Complex.uniformNormOn f (closure Ω) := (norm_nonneg (f z₀)).trans
      (by
        simpa [Complex.uniformNormOn_def] using
          le_csSup hbdd_f (mem_image_of_mem _ (subset_closure hz₀)))
    rcases hM_nn.eq_or_lt with hM0 | hM_pos
    · have hf0 : Set.EqOn f (fun _ ↦ 0) Ω := fun z hz ↦ by
        have hle : ‖f z‖ ≤ Complex.uniformNormOn f (closure Ω) := by
          simpa [Complex.uniformNormOn_def] using
            le_csSup hbdd_f (mem_image_of_mem _ (subset_closure hz))
        exact norm_le_zero_iff.mp (hle.trans hM0.symm.le)
      rw [← hM0, mul_zero,
        A.evalOnOpen_congr hΩ hA hf.differentiableOn (differentiableOn_const 0) hf0,
        A.evalOnOpen_const, zero_smul]
      exact (0 : H →L[ℂ] H).numericalRadius_le_opNorm.trans (by simp)
    · let M : ℝ := Complex.uniformNormOn f (closure Ω)
      let f₁ : ℂ → ℂ := fun z ↦ ((M⁻¹ : ℝ) : ℂ) * f z
      have hf₁ : DiffContOnCl ℂ f₁ Ω :=
        ⟨hf.differentiableOn.const_mul ((M⁻¹ : ℝ) : ℂ), continuousOn_const.mul hf.continuousOn⟩
      have hf₁_le1 : ∀ z ∈ closure Ω, ‖f₁ z‖ ≤ 1 := fun z hz ↦ by
        dsimp only [f₁]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos)]
        have hle : ‖f z‖ ≤ M := by
          simpa [M, Complex.uniformNormOn_def] using le_csSup hbdd_f (mem_image_of_mem _ hz)
        exact (inv_mul_le_iff₀ hM_pos).mpr (by linarith)
      let T₁ : H →L[ℂ] H := A.evalOnOpen hΩ hA f₁ hf₁.differentiableOn
      have hT₁_rad : T₁.numericalRadius ≤ (K + K⁻¹) / 2 := by
        refine T₁.numericalRadius_le_half_add_inv_of_mobius hK fun u hu_norm ↦ ?_
        have hr_pos : 0 < K⁻¹ := inv_pos.mpr (lt_trans zero_lt_one hK)
        have hr_lt1 : K⁻¹ < 1 := inv_lt_one_of_one_lt₀ hK
        have hmob_z : ∀ z ∈ closure Ω,
            1 - ((K⁻¹ : ℝ) : ℂ) * (u * f₁ z) ≠ 0 ∧
              ‖(u * f₁ z - ((K⁻¹ : ℝ) : ℂ)) * (1 - ((K⁻¹ : ℝ) : ℂ) * (u * f₁ z))⁻¹‖ ≤ 1 := by
          intro z hz
          refine Complex.norm_mobiusSub_le hr_pos hr_lt1 ?_
          rw [norm_mul, hu_norm, one_mul]
          exact hf₁_le1 z hz
        let num_fn : ℂ → ℂ := fun z ↦ u * f₁ z - ((K⁻¹ : ℝ) : ℂ)
        let den_fn : ℂ → ℂ := fun z ↦ 1 - ((K⁻¹ : ℝ) : ℂ) * (u * f₁ z)
        let h_fn : ℂ → ℂ := fun z ↦ num_fn z * (den_fn z)⁻¹
        have hnum_dc : DiffContOnCl ℂ num_fn Ω :=
          ⟨(hf₁.differentiableOn.const_mul u).sub (differentiableOn_const _),
            (continuousOn_const.mul hf₁.continuousOn).sub continuousOn_const⟩
        have hden_dc : DiffContOnCl ℂ den_fn Ω :=
          ⟨(differentiableOn_const 1).sub
            ((hf₁.differentiableOn.const_mul u).const_mul ((K⁻¹ : ℝ) : ℂ)),
            continuousOn_const.sub
              (continuousOn_const.mul (continuousOn_const.mul hf₁.continuousOn))⟩
        have hh_dc : DiffContOnCl ℂ h_fn Ω :=
          ⟨hnum_dc.differentiableOn.mul
            (hden_dc.differentiableOn.inv fun z hz ↦ (hmob_z z (subset_closure hz)).1),
            hnum_dc.continuousOn.mul (hden_dc.continuousOn.inv₀ fun z hz ↦ (hmob_z z hz).1)⟩
        have hh_sup : Complex.uniformNormOn h_fn (closure Ω) ≤ 1 := by
          rw [Complex.uniformNormOn_def]
          refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
          rintro _ ⟨z, hz, rfl⟩
          exact (hmob_z z hz).2
        let U_op := A.evalOnOpen hΩ hA h_fn hh_dc.differentiableOn
        refine ⟨U_op, (hspec h_fn hh_dc).trans
          ((mul_le_mul_of_nonneg_left hh_sup
            (lt_trans zero_lt_one hK).le).trans_eq (mul_one K)), ?_⟩
        have hnum_eval : A.evalOnOpen hΩ hA num_fn hnum_dc.differentiableOn =
            u • T₁ - ((K⁻¹ : ℝ) : ℂ) • 1 := by
          dsimp only [num_fn, T₁]
          rw [A.evalOnOpen_sub hΩ hA (hf₁.differentiableOn.const_mul u) (differentiableOn_const _),
            A.evalOnOpen_smul hΩ hA u hf₁.differentiableOn, A.evalOnOpen_const]
        have hden_eval : A.evalOnOpen hΩ hA den_fn hden_dc.differentiableOn =
            1 - ((K⁻¹ : ℝ) : ℂ) • (u • T₁) := by
          dsimp only [den_fn, T₁]
          rw [A.evalOnOpen_sub hΩ hA (differentiableOn_const 1)
            ((hf₁.differentiableOn.const_mul u).const_mul ((K⁻¹ : ℝ) : ℂ)),
            A.evalOnOpen_one, A.evalOnOpen_smul hΩ hA ((K⁻¹ : ℝ) : ℂ)
              (hf₁.differentiableOn.const_mul u),
            A.evalOnOpen_smul hΩ hA u hf₁.differentiableOn]
        rw [← hnum_eval, ← hden_eval]
        dsimp only [U_op]
        rw [← A.evalOnOpen_mul hΩ hA hh_dc.differentiableOn hden_dc.differentiableOn]
        exact A.evalOnOpen_congr hΩ hA _ _ fun z hz ↦ by
          dsimp only [h_fn]
          rw [mul_assoc, inv_mul_cancel₀ (hmob_z z (subset_closure hz)).1, mul_one]
      have hT₁_eq : T₁ = ((M⁻¹ : ℝ) : ℂ) • A.evalOnOpen hΩ hA f hf.differentiableOn :=
        A.evalOnOpen_smul hΩ hA _ hf.differentiableOn
      rw [hT₁_eq, numericalRadius_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hM_pos)] at hT₁_rad
      rw [mul_comm]
      exact (inv_mul_le_iff₀ hM_pos).mp hT₁_rad

end MobiusTransfer

end ContinuousLinearMap

namespace Complex.SmoothConvexBoundary

variable {Ω : Set ℂ} (B : SmoothConvexBoundary Ω)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If
$\overline{W(A)} \subseteq \Omega$ and $f \in \mathcal{A}(\Omega)$, then
$w(f(A)) \le \sqrt{2} \sup_{z \in \overline{\Omega}} |f(z)|$. -/
theorem numericalRadius_evalOnOpen_le_sqrt_two {A : H →L[ℂ] H}
    (hA : closure A.numericalRange ⊆ Ω) {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f Ω) :
    (A.evalOnOpen B.isOpen_domain hA f hf.differentiableOn).numericalRadius ≤
      Real.sqrt 2 * uniformNormOn f (closure Ω) := by
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h := A.numericalRadius_evalOnOpen_le_of_norm_le B.isOpen_domain B.isBounded_domain hA h1
    (fun g hg ↦ B.norm_evalOnOpen_le hA hg) hf
  rwa [Complex.half_crouzeixPalencia_add_inv_eq_sqrt_two] at h

end Complex.SmoothConvexBoundary

namespace ContinuousLinearMap

section Corollary4Unconditional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For **every**
bounded Hilbert-space operator $A : H \toL[\mathbb{C}] H$, open neighborhood
$U \supseteq \overline{W(A)}$, and holomorphic function $f$ on $U$,
$$w(f(A)) \le \sqrt{2} \sup_{z \in \overline{W(A)}} |f(z)|.$$ -/
theorem numericalRadius_evalOnOpen_le_sqrt_two (A : H →L[ℂ] H) {U : Set ℂ} (hU : IsOpen U)
    (hA : closure A.numericalRange ⊆ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (A.evalOnOpen hU hA f hf).numericalRadius ≤
      Real.sqrt 2 * Complex.uniformNormOn f (closure A.numericalRange) := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [numericalRadius_eq_zero_of_subsingleton, A.numericalRange_eq_empty_of_subsingleton,
      closure_empty]
    simp [Complex.uniformNormOn_def]
  · let K : Set ℂ := closure A.numericalRange
    have hK_ne : K.Nonempty := A.numericalRange_nonempty.closure
    have hK_compact : IsCompact K := A.isBounded_numericalRange.isCompact_closure
    have hK_convex : Convex ℝ K := A.convex_numericalRange.closure
    have hf_cont_U : ContinuousOn f U := hf.continuousOn
    have hbdd_K : BddAbove ((fun z ↦ ‖f z‖) '' K) :=
      hK_compact.bddAbove_image (continuous_norm.comp_continuousOn (hf_cont_U.mono hA))
    let M : ℝ := Complex.uniformNormOn f K
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * Real.sqrt 2)
    have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hδ_pos : 0 < δ := by positivity
    let U_δ : Set ℂ := {z ∈ U | ‖f z‖ < M + δ}
    have hUδ_open : IsOpen U_δ := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hzU, hfz⟩
      have hf_at : ContinuousAt f z := (hf_cont_U z hzU).continuousAt (hU.mem_nhds hzU)
      filter_upwards [hU.mem_nhds hzU,
        (continuous_norm.continuousAt.comp hf_at).eventually (Iio_mem_nhds hfz)] with w hwU hfw
      exact ⟨hwU, hfw⟩
    have hK_Uδ : K ⊆ U_δ := fun z hzK ↦ ⟨hA hzK, by
      have hle : ‖f z‖ ≤ M := by
        simpa [M, Complex.uniformNormOn_def] using le_csSup hbdd_K (mem_image_of_mem _ hzK)
      linarith⟩
    obtain ⟨Ω, B, hK_Ω, hclΩ_Uδ⟩ :=
      Complex.exists_smoothConvexBoundary_between hK_ne hK_compact hK_convex hUδ_open hK_Uδ
    have hΩ_U : Ω ⊆ U := subset_closure.trans (hclΩ_Uδ.trans fun _ hw ↦ hw.1)
    have hf_dc : DiffContOnCl ℂ f Ω :=
      ⟨hf.mono hΩ_U, hf_cont_U.mono (hclΩ_Uδ.trans fun _ hw ↦ hw.1)⟩
    have heq_eval : A.evalOnOpen hU hA f hf =
        A.evalOnOpen B.isOpen_domain hK_Ω f hf_dc.differentiableOn :=
      (A.evalOnOpen_restrict B.isOpen_domain hU hΩ_U hK_Ω hf).symm
    have hsup_Ω : Complex.uniformNormOn f (closure Ω) ≤ M + δ := by
      obtain ⟨z₀, hz₀⟩ := B.nonempty_domain
      rw [Complex.uniformNormOn_def]
      refine csSup_le (Nonempty.image _ ⟨z₀, subset_closure hz₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (hclΩ_Uδ hz).2.le
    have hbound := B.numericalRadius_evalOnOpen_le_sqrt_two hK_Ω hf_dc
    rw [← heq_eval] at hbound
    have hmul_le : Real.sqrt 2 * Complex.uniformNormOn f (closure Ω) ≤ Real.sqrt 2 * (M + δ) :=
      mul_le_mul_of_nonneg_left hsup_Ω hrt2_pos.le
    have hrhs : Real.sqrt 2 * (M + δ) = Real.sqrt 2 * M + ε / 2 := by
      dsimp only [δ]; field_simp [hrt2_pos.ne']
    linarith

/-- **Polynomial Numerical-Radius Bound**: for `[Nontrivial H]`, every bounded
operator $A : H \toL[\mathbb{C}] H$ and polynomial $p \in \mathbb{C}[X]$ satisfy
$w(p(A)) \le \sqrt{2} \sup_{z \in W(A)} |p(z)|$. -/
theorem numericalRadius_aeval_le_sqrt_two [Nontrivial H] (A : H →L[ℂ] H) (p : Polynomial ℂ) :
    (Polynomial.aeval A p).numericalRadius ≤
      Real.sqrt 2 * Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
  have heval := A.evalOnOpen_polynomial isOpen_univ (subset_univ _) p
  have hbound := A.numericalRadius_evalOnOpen_le_sqrt_two isOpen_univ (subset_univ _)
    p.differentiable.differentiableOn
  rw [heval] at hbound
  have hW_ne := A.numericalRange_nonempty
  have hcont : Continuous (fun z : ℂ ↦ ‖p.eval z‖) := continuous_norm.comp p.continuous
  have hbdd_cl : BddAbove ((fun z ↦ ‖p.eval z‖) '' closure A.numericalRange) :=
    A.isBounded_numericalRange.isCompact_closure.bddAbove_image hcont.continuousOn
  have hbdd_W : BddAbove ((fun z ↦ ‖p.eval z‖) '' A.numericalRange) :=
    hbdd_cl.mono (image_mono subset_closure)
  have hsup_eq : Complex.uniformNormOn (fun z ↦ p.eval z) (closure A.numericalRange) =
      Complex.uniformNormOn (fun z ↦ p.eval z) A.numericalRange := by
    rw [Complex.uniformNormOn_def, Complex.uniformNormOn_def]
    apply le_antisymm
    · refine csSup_le (Nonempty.image _ hW_ne.closure) ?_
      rintro _ ⟨z, hz, rfl⟩
      let S_le : Set ℂ :=
        {w : ℂ | ‖p.eval w‖ ≤ sSup ((fun u ↦ ‖p.eval u‖) '' A.numericalRange)}
      exact closure_minimal
        (fun w hw ↦ by rw [Set.mem_ofPred_eq]; exact le_csSup hbdd_W (mem_image_of_mem _ hw))
        (isClosed_le hcont continuous_const) hz
    · exact csSup_le_csSup hbdd_cl (Nonempty.image _ hW_ne) (image_mono subset_closure)
  rwa [hsup_eq] at hbound

/-- **Radial Boundary-Inclusion Numerical-Radius Bound**: if $\Omega \subset \mathbb{C}$
is open, bounded, and convex with $z_0 \in \Omega$, and $W(A) \subseteq \overline{\Omega}$, then for
every $r \in (0, 1)$, the radial contraction $A_r = r A + (1 - r) z_0 I$ satisfies
$\overline{W(A_r)} \subseteq \Omega$ and
$$w(f(A_r)) \le \sqrt{2} \sup_{z \in \overline{\Omega}} |f(z)|$$
for all $f \in \mathcal{A}(\Omega)$. -/
theorem numericalRadius_evalOnOpen_radial_le_sqrt_two (A : H →L[ℂ] H) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (hA : A.numericalRange ⊆ closure Ω) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ hA_r : closure (((r : ℂ) • A + ((1 - r : ℝ) : ℂ) • (z₀ • 1)).numericalRange) ⊆ Ω,
      ∀ (f : ℂ → ℂ) (hf : DiffContOnCl ℂ f Ω),
        (((r : ℂ) • A + ((1 - r : ℝ) : ℂ) • (z₀ • 1)).evalOnOpen hΩ hA_r f
          hf.differentiableOn).numericalRadius ≤
          Real.sqrt 2 * Complex.uniformNormOn f (closure Ω) := by
  let A_r : H →L[ℂ] H := (r : ℂ) • A + ((1 - r : ℝ) : ℂ) • (z₀ • 1)
  have hA_r : closure A_r.numericalRange ⊆ Ω := by
    have hcl_W : closure A.numericalRange ⊆ closure Ω := closure_minimal hA isClosed_closure
    have hW_r : A_r.numericalRange ⊆
        (fun w : ℂ ↦ r • w + (1 - r) • z₀) '' closure A.numericalRange := by
      rintro w ⟨x, hx_sp, rfl⟩
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx_sp
      refine ⟨⟪x, A x⟫_ℂ, subset_closure ⟨x, hx_sp, rfl⟩, ?_⟩
      dsimp only [A_r]
      rw [add_apply, smul_apply, smul_apply, smul_apply, one_apply_eq_self, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx1,
        Complex.real_smul, Complex.real_smul]
      simp
    have hcont_aff : Continuous (fun w : ℂ ↦ r • w + (1 - r) • z₀) :=
      (continuous_id.const_smul r).add continuous_const
    rcases subsingleton_or_nontrivial H with _ | _
    · rw [A_r.numericalRange_eq_empty_of_subsingleton, closure_empty]; exact empty_subset _
    · have hK_comp : IsCompact ((fun w : ℂ ↦ r • w + (1 - r) • z₀) '' closure A.numericalRange) :=
        A.isBounded_numericalRange.isCompact_closure.image hcont_aff
      refine (closure_minimal hW_r hK_comp.isClosed).trans ?_
      rintro _ ⟨w, hw_K, rfl⟩
      have h_int := hΩ_conv.combo_closure_interior_mem_interior (hcl_W hw_K)
        (hΩ.interior_eq.symm ▸ hz₀) hr0.le (sub_pos.mpr hr1) (add_sub_cancel r 1)
      rwa [hΩ.interior_eq] at h_int
  refine ⟨hA_r, fun f hf ↦ ?_⟩
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h := A_r.numericalRadius_evalOnOpen_le_of_norm_le hΩ hΩ_bdd hA_r h1
    (fun g hg ↦ A_r.norm_evalOnOpen_le_of_isBounded hΩ hΩ_bdd hA_r hg) hf
  rwa [Complex.half_crouzeixPalencia_add_inv_eq_sqrt_two] at h

end Corollary4Unconditional

end ContinuousLinearMap
