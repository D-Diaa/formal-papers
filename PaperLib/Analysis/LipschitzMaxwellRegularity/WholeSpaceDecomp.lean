module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative

import PaperLib.Analysis.LipschitzMaxwellRegularity.HelmholtzUniqueness
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Whole-Space $\mathbf{H}(\mathrm{curl}, \mathbb{R}^3)$ Regular Decomposition

This module proves the global regular curl decomposition on $\mathbb{R}^3$: every pair
$(v, w) \in L^2(\mathbb{R}^3; \mathbb{C}^3)^2$ satisfying $\nabla \times v = w$ weakly on
$\mathbb{R}^3$ splits almost everywhere as $v = v_s + \nabla \psi$ with
$v_s \in \mathbf{H}^1(\mathbb{R}^3; \mathbb{C}^3)$ and $\psi \in H^1(\mathbb{R}^3; \mathbb{C})$
controlled uniformly by $\|v\|_{L^2(\mathbb{R}^3)} + \|w\|_{L^2(\mathbb{R}^3)}$.

The proof is completely elementary and avoids Fourier transforms or singular integrals:
1. Build the closed complex Hilbert spaces $H^1(\mathbb{R}^3; \mathbb{C})$ and
   $\mathbf{H}^1(\mathbb{R}^3; \mathbb{C}^3)$ inside `PiLp 2` over `multiIndicesLe 3 1`.
2. Solve $(1 - \Delta)\psi = -\mathrm{div}\,v$ in $H^1(\mathbb{R}^3; \mathbb{C})$ and
   $(1 - \Delta)v_s = v + \nabla \times w$ in $\mathbf{H}^1(\mathbb{R}^3; \mathbb{C}^3)$ by the
   Riesz representation theorem (`InnerProductSpace.toDual`).
3. Verify $\int_{\mathbb{R}^3} \langle v_s + \nabla\psi - v, (1 - \Delta)\Phi \rangle = 0$ for
   all $\Phi \in C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$ using weak integration by parts and the
   classical identity $\nabla \times (\nabla \times \Phi) - \nabla(\mathrm{div}\,\Phi) =
   -\Delta \Phi$.
4. Apply `ae_zero_of_orthogonal_one_sub_laplacian_vec` to conclude $v_s + \nabla\psi = v$ a.e.

## Main declarations

* `MeasureTheory.exists_regularDecomposition_univ`: whole-space regular decomposition of
  $\mathbf{H}(\mathrm{curl}, \mathbb{R}^3)$ with explicit uniform $\mathbf{H}^1 \times H^1$ bound.
-/

@[expose] public section

namespace MeasureTheory

section WholeSpaceH1RegularDecomposition

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

private def idxZero : multiIndicesLe 3 1 := ⟨0, by simp⟩

private def idxUnit (k : Fin 3) : multiIndicesLe 3 1 := ⟨unitMultiIndex k, by simp⟩

private lemma eq_idxZero_or_exists_idxUnit (α : multiIndicesLe 3 1) :
    α = idxZero ∨ ∃ k : Fin 3, α = idxUnit k := by
  have hle : α.1 0 + α.1 1 + α.1 2 ≤ 1 := by
    simpa [multiIndexAbs_apply, Fin.sum_univ_three, add_assoc] using mem_multiIndicesLe.mp α.2
  have h012 : (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
      (α.1 0 = 1 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
      (α.1 0 = 0 ∧ α.1 1 = 1 ∧ α.1 2 = 0) ∨
      (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 1) := by omega
  rcases h012 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · left; apply Subtype.ext; funext i; fin_cases i <;> simp [idxZero, h0, h1, h2]
  · right; refine ⟨0, Subtype.ext (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [idxUnit, unitMultiIndex_def, h0, h1, h2]
  · right; refine ⟨1, Subtype.ext (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [idxUnit, unitMultiIndex_def, h0, h1, h2]
  · right; refine ⟨2, Subtype.ext (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [idxUnit, unitMultiIndex_def, h0, h1, h2]

private lemma idxUnit_ne_idxZero (k : Fin 3) : idxUnit k ≠ idxZero := by
  intro h
  have := congrArg (fun α : multiIndicesLe 3 1 ↦ α.1 k) h
  simp [idxUnit, idxZero] at this

private lemma idxUnit_injective : Function.Injective idxUnit := by
  intro i j h
  have := congrArg (fun α : multiIndicesLe 3 1 ↦ α.1 i) h
  by_contra hne
  simp [idxUnit, unitMultiIndex_def, Ne.symm hne] at this

private lemma sum_multiIndicesLe_one {M : Type*} [AddCommMonoid M]
    (f : multiIndicesLe 3 1 → M) :
    ∑ α : multiIndicesLe 3 1, f α = f idxZero + ∑ k : Fin 3, f (idxUnit k) := by
  have huniv : (Finset.univ : Finset (multiIndicesLe 3 1)) =
      insert idxZero (Finset.univ.image idxUnit) := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    rcases eq_idxZero_or_exists_idxUnit α with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  have hnotmem : idxZero ∉ Finset.univ.image idxUnit := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk ↦ idxUnit_ne_idxZero k hk
  rw [huniv, Finset.sum_insert hnotmem, Finset.sum_image (fun i _ j _ h ↦ idxUnit_injective h)]

private lemma integral_complex_ofReal {μ : Measure Euclid3} {f : Euclid3 → ℝ}
    (hf : Integrable f μ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private lemma integrable_inner_of_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {μ : Measure Euclid3} {f g : Euclid3 → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) μ := by
  refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

private lemma integrable_star_mul_of_memLp {μ : Measure Euclid3} {f g : Euclid3 → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ star (f x) * g x) μ := by
  simpa only [RCLike.inner_apply, mul_comm, Complex.star_def] using
    integrable_inner_of_memLp hf hg

private lemma L2_norm_sq_eq_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {μ : Measure Euclid3} (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hre : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := by rw [← h]; exact (Complex.ofReal_re _).symm
  rw [hre, L2.inner_def]
  have hcomm : (∫ x, ⟪f x, f x⟫_ℂ ∂μ).re = ∫ x, (⟪f x, f x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
  rw [hcomm]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hx : ((‖f x‖ ^ 2 : ℝ) : ℂ) = ⟪f x, f x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← hx]; exact Complex.ofReal_re _

/-- Complex pairing characterization of `HasComplexMultiIndexWeakDeriv` for real smooth tests. -/
private lemma hasComplexMultiIndexWeakDeriv_iff_complex_integral {Ω : Set Euclid3}
    {α : Fin 3 → ℕ} {u w : Euclid3 → ℂ} :
    HasComplexMultiIndexWeakDeriv Ω α u w ↔
      LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn w Ω volume ∧
      ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
        ∫ x in Ω, u x * (multiIndexPartialDeriv α φ x : ℂ) =
          (-1 : ℂ) ^ multiIndexAbs α * ∫ x in Ω, w x * (φ x : ℂ) := by
  rw [hasComplexMultiIndexWeakDeriv_iff, hasMultiIndexWeakDeriv_iff, hasMultiIndexWeakDeriv_iff]
  have hloc_iff (f : Euclid3 → ℂ) :
      LocallyIntegrableOn f Ω volume ↔
        LocallyIntegrableOn (fun x ↦ (f x).re) Ω volume ∧
        LocallyIntegrableOn (fun x ↦ (f x).im) Ω volume := by
    refine ⟨fun hf ↦ ⟨Complex.reCLM.locallyIntegrableOn_comp hf,
        Complex.imCLM.locallyIntegrableOn_comp hf⟩, fun ⟨hre, him⟩ ↦ ?_⟩
    have heq : f = fun x ↦ ((f x).re : ℂ) + Complex.I • ((f x).im : ℂ) := by
      ext x; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.ofRealCLM.locallyIntegrableOn_comp hre).add
      ((Complex.ofRealCLM.locallyIntegrableOn_comp him).smul Complex.I)
  have hint_split {f : Euclid3 → ℂ} {g : Euclid3 → ℝ}
      (hf : LocallyIntegrableOn f Ω volume) (hg : IsSmoothCompactSupportedOn Ω g) :
      (∫ x in Ω, f x * (g x : ℂ)) =
        ((∫ x in Ω, (f x).re * g x : ℝ) : ℂ) +
          Complex.I * ((∫ x in Ω, (f x).im * g x : ℝ) : ℂ) := by
    have hre_r : IntegrableOn (fun x ↦ (f x).re * g x) Ω volume :=
      ((Complex.reCLM.locallyIntegrableOn_comp hf).integrable_smul_right_of_hasCompactSupport
        hg.2.1.continuous hg.1 hg.2.2).integrableOn
    have him_r : IntegrableOn (fun x ↦ (f x).im * g x) Ω volume :=
      ((Complex.imCLM.locallyIntegrableOn_comp hf).integrable_smul_right_of_hasCompactSupport
        hg.2.1.continuous hg.1 hg.2.2).integrableOn
    have hre_c : IntegrableOn (fun x ↦ (((f x).re * g x : ℝ) : ℂ)) Ω volume :=
      Complex.ofRealCLM.integrable_comp hre_r
    have him_c : IntegrableOn (fun x ↦ (((f x).im * g x : ℝ) : ℂ)) Ω volume :=
      Complex.ofRealCLM.integrable_comp him_r
    have heq : (fun x ↦ f x * (g x : ℂ)) =
        fun x ↦ (((f x).re * g x : ℝ) : ℂ) + Complex.I * (((f x).im * g x : ℝ) : ℂ) := by
      ext x; apply Complex.ext <;> simp
    rw [heq, integral_add hre_c (him_c.const_mul Complex.I),
      integral_const_mul, integral_complex_ofReal hre_r, integral_complex_ofReal him_r]
  have hpow : (-1 : ℂ) ^ multiIndexAbs α = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) := by
    push_cast; rfl
  constructor
  · rintro ⟨⟨hu_re, hw_re, hre⟩, ⟨hu_im, hw_im, him⟩⟩
    have hu := (hloc_iff u).mpr ⟨hu_re, hu_im⟩
    have hw := (hloc_iff w).mpr ⟨hw_re, hw_im⟩
    refine ⟨hu, hw, fun φ hφ ↦ ?_⟩
    rw [hint_split hu (hφ.multiIndexPartialDeriv α), hint_split hw hφ,
      hre φ hφ, him φ hφ]
    push_cast; ring
  · rintro ⟨hu, hw, hc⟩
    obtain ⟨hu_re, hu_im⟩ := (hloc_iff u).mp hu
    obtain ⟨hw_re, hw_im⟩ := (hloc_iff w).mp hw
    refine ⟨⟨hu_re, hw_re, fun φ hφ ↦ ?_⟩, ⟨hu_im, hw_im, fun φ hφ ↦ ?_⟩⟩
    · have h := congrArg Complex.re (hc φ hφ)
      rw [hint_split hu (hφ.multiIndexPartialDeriv α), hint_split hw hφ, hpow] at h
      simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero] using h
    · have h := congrArg Complex.im (hc φ hφ)
      rw [hint_split hu (hφ.multiIndexPartialDeriv α), hint_split hw hφ, hpow] at h
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, one_mul, zero_mul, add_zero, zero_add] using h

/-- For a complex first-order weak derivative on `univ`, integrating against a smooth compactly
supported complex test function shifts the derivative with a minus sign:
`∫ star u * ∂_k ψ = - ∫ star w * ψ`. -/
private lemma integral_conj_mul_partialDerivComplex_eq_neg {k : Fin 3} {u w ψ : Euclid3 → ℂ}
    (hwd : HasComplexMultiIndexWeakDeriv univ (unitMultiIndex k) u w)
    (hψ : IsSmoothCompactComplexTestOn univ ψ) :
    (∫ x in (univ : Set Euclid3), star (u x) * partialDerivComplex k ψ x) =
      -∫ x in (univ : Set Euclid3), star (w x) * ψ x := by
  have hdiff := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hr_re := hwd.1.2.2 _ hψ.1
  have hr_im := hwd.1.2.2 _ hψ.2
  have hi_re := hwd.2.2.2 _ hψ.1
  have hi_im := hwd.2.2.2 _ hψ.2
  simp only [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one,
    neg_one_mul] at hr_re hr_im hi_re hi_im
  have hint_r (f : Euclid3 → ℝ) (hf : LocallyIntegrableOn f univ volume) (g : Euclid3 → ℝ)
      (hg : IsSmoothCompactSupportedOn univ g) :
      IntegrableOn (fun x ↦ f x * g x) univ volume :=
    (hf.integrable_smul_right_of_hasCompactSupport hg.2.1.continuous hg.1 hg.2.2).integrableOn
  have hsplit_pair (f : Euclid3 → ℂ) (hf_re : LocallyIntegrableOn (fun x ↦ (f x).re) univ volume)
      (hf_im : LocallyIntegrableOn (fun x ↦ (f x).im) univ volume)
      (g₁ g₂ : Euclid3 → ℝ) (hg₁ : IsSmoothCompactSupportedOn univ g₁)
      (hg₂ : IsSmoothCompactSupportedOn univ g₂) :
      (∫ x in (univ : Set Euclid3), star (f x) * ((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ))) =
        ((∫ x in (univ : Set Euclid3), (f x).re * g₁ x : ℝ) : ℂ) +
        ((∫ x in (univ : Set Euclid3), (f x).im * g₂ x : ℝ) : ℂ) +
        Complex.I * (((∫ x in (univ : Set Euclid3), (f x).re * g₂ x : ℝ) : ℂ) -
          ((∫ x in (univ : Set Euclid3), (f x).im * g₁ x : ℝ) : ℂ)) := by
    have r1 := hint_r _ hf_re _ hg₁
    have r2 := hint_r _ hf_im _ hg₂
    have r3 := hint_r _ hf_re _ hg₂
    have r4 := hint_r _ hf_im _ hg₁
    have i1 : IntegrableOn (fun x ↦ (((f x).re * g₁ x : ℝ) : ℂ)) univ volume :=
      Complex.ofRealCLM.integrable_comp r1
    have i2 : IntegrableOn (fun x ↦ (((f x).im * g₂ x : ℝ) : ℂ)) univ volume :=
      Complex.ofRealCLM.integrable_comp r2
    have i3 : IntegrableOn (fun x ↦ (((f x).re * g₂ x : ℝ) : ℂ)) univ volume :=
      Complex.ofRealCLM.integrable_comp r3
    have i4 : IntegrableOn (fun x ↦ (((f x).im * g₁ x : ℝ) : ℂ)) univ volume :=
      Complex.ofRealCLM.integrable_comp r4
    have h12 : IntegrableOn (fun x ↦
        (((f x).re * g₁ x : ℝ) : ℂ) + (((f x).im * g₂ x : ℝ) : ℂ)) univ volume := i1.add i2
    have h34 : IntegrableOn (fun x ↦
        (((f x).re * g₂ x : ℝ) : ℂ) - (((f x).im * g₁ x : ℝ) : ℂ)) univ volume := i3.sub i4
    have heq : (fun x ↦ star (f x) * ((g₁ x : ℂ) + Complex.I * (g₂ x : ℂ))) = fun x ↦
        ((((f x).re * g₁ x : ℝ) : ℂ) + (((f x).im * g₂ x : ℝ) : ℂ)) +
          Complex.I * ((((f x).re * g₂ x : ℝ) : ℂ) - (((f x).im * g₁ x : ℝ) : ℂ)) := by
      ext x; apply Complex.ext <;> simp; ring
    rw [heq, integral_add h12 (h34.const_mul Complex.I), integral_add i1 i2,
      integral_const_mul, integral_sub i3 i4,
      integral_complex_ofReal r1, integral_complex_ofReal r2,
      integral_complex_ofReal r3, integral_complex_ofReal r4]
  have hlhs_eq : (fun x ↦ star (u x) * partialDerivComplex k ψ x) = fun x ↦
      star (u x) * ((partialDerivReal k (fun y ↦ (ψ y).re) x : ℂ) +
        Complex.I * (partialDerivReal k (fun y ↦ (ψ y).im) x : ℂ)) := by
    ext x; rw [partialDerivComplex_eq_re_add_I_im hdiff k x]
  have hrhs_eq : (fun x ↦ star (w x) * ψ x) = fun x ↦
      star (w x) * (((ψ x).re : ℂ) + Complex.I * ((ψ x).im : ℂ)) := by
    ext x; congr 1; apply Complex.ext <;> simp
  rw [hlhs_eq, hrhs_eq,
    hsplit_pair u hwd.1.1 hwd.2.1 _ _ (hψ.1.partialDerivReal k) (hψ.2.partialDerivReal k),
    hsplit_pair w hwd.1.2.1 hwd.2.2.1 _ _ hψ.1 hψ.2,
    hr_re, hr_im, hi_re, hi_im]
  push_cast; ring

/-- Ambient Hilbert space $\ell^2(\mathcal{I}_1; L^2(\mathbb{R}^3; \mathbb{C}))$ for scalar $H^1$.
-/
private abbrev ScalarH1Ambient : Type :=
  PiLp 2 fun _ : multiIndicesLe 3 1 ↦ Lp ℂ 2 (volume.restrict (univ : Set Euclid3))

/-- Ambient Hilbert space $\ell^2(\mathcal{I}_1; L^2(\mathbb{R}^3; \mathbb{C}^3))$ for vector
$\mathbf{H}^1$. -/
private abbrev VecH1Ambient : Type :=
  PiLp 2 fun _ : multiIndicesLe 3 1 ↦ Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))

private lemma memLp_realTest_complex {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn univ φ) :
    MemLp (fun x ↦ (φ x : ℂ)) 2 (volume.restrict (univ : Set Euclid3)) :=
  ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
    (hφ.1.comp_left Complex.ofReal_zero)).restrict univ

private lemma integral_mul_real_eq_L2_inner (u : Lp ℂ 2 (volume.restrict (univ : Set Euclid3)))
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn univ φ) :
    (∫ x in (univ : Set Euclid3), u x * (φ x : ℂ)) =
      ⟪(memLp_realTest_complex hφ).toLp (fun x ↦ (φ x : ℂ)), u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_realTest_complex hφ).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal]

/-- Closed complex Hilbert submodule $H^1(\mathbb{R}^3; \mathbb{C})$ inside `ScalarH1Ambient`. -/
private noncomputable def scalarH1Univ : Submodule ℂ ScalarH1Ambient where
  carrier := {P | ∀ α : multiIndicesLe 3 1,
    HasComplexMultiIndexWeakDeriv univ α.1 (P idxZero) (P α)}
  zero_mem' α := by
    refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
    rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
      integral_mul_real_eq_L2_inner _ hφ]
    simp
  add_mem' {P Q} hP hQ α := by
    refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
    have hPα := (hasComplexMultiIndexWeakDeriv_iff_complex_integral.mp (hP α)).2.2 φ hφ
    have hQα := (hasComplexMultiIndexWeakDeriv_iff_complex_integral.mp (hQ α)).2.2 φ hφ
    rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
      integral_mul_real_eq_L2_inner _ hφ] at hPα hQα ⊢
    simp only [PiLp.add_apply, inner_add_right, hPα, hQα, mul_add]
  smul_mem' c {P} hP α := by
    refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
      ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
    have hPα := (hasComplexMultiIndexWeakDeriv_iff_complex_integral.mp (hP α)).2.2 φ hφ
    rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
      integral_mul_real_eq_L2_inner _ hφ] at hPα ⊢
    simp only [PiLp.smul_apply, inner_smul_right, hPα]
    ring

private lemma isClosed_scalarH1Univ : IsClosed (scalarH1Univ : Set ScalarH1Ambient) := by
  have heq : (scalarH1Univ : Set ScalarH1Ambient) =
      ⋂ p : multiIndicesLe 3 1 × {φ : Euclid3 → ℝ // IsSmoothCompactSupportedOn univ φ},
        {P : ScalarH1Ambient |
          ⟪(memLp_realTest_complex (p.2.2.multiIndexPartialDeriv p.1.1)).toLp _, P idxZero⟫_ℂ =
            (-1 : ℂ) ^ multiIndexAbs p.1.1 *
              ⟪(memLp_realTest_complex p.2.2).toLp _, P p.1⟫_ℂ} := by
    ext P
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    change (∀ α, HasComplexMultiIndexWeakDeriv univ α.1 (P idxZero) (P α)) ↔ _
    constructor
    · intro h p
      have hp := (hasComplexMultiIndexWeakDeriv_iff_complex_integral.mp (h p.1)).2.2 p.2.1 p.2.2
      rwa [integral_mul_real_eq_L2_inner _ (p.2.2.multiIndexPartialDeriv p.1.1),
        integral_mul_real_eq_L2_inner _ p.2.2] at hp
    · intro h α
      refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
        ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
      rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
        integral_mul_real_eq_L2_inner _ hφ]
      exact h ⟨α, ⟨φ, hφ⟩⟩
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_eq ?_ ?_
  · exact continuous_const.inner (PiLp.continuous_apply 2 _ idxZero)
  · exact continuous_const.mul (continuous_const.inner (PiLp.continuous_apply 2 _ p.1))

private instance instCompleteSpaceScalarH1Univ : CompleteSpace scalarH1Univ :=
  isClosed_scalarH1Univ.completeSpace_coe

/-- Coordinate projection $L^2(\mathbb{R}^3; \mathbb{C}^3) \to L^2(\mathbb{R}^3; \mathbb{C})$. -/
private noncomputable def coordLpCLM (j : Fin 3) :
    Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) →L[ℂ]
      Lp ℂ 2 (volume.restrict (univ : Set Euclid3)) :=
  (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).compLpL 2 (volume.restrict (univ : Set Euclid3))

private lemma coordLpCLM_ae (j : Fin 3)
    (u : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))) :
    (coordLpCLM j u : Euclid3 → ℂ) =ᵐ[volume.restrict (univ : Set Euclid3)] fun x ↦ u x j :=
  (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).coeFn_compLp u

/-- Coordinate inclusion $\mathbb{C} \to \mathbb{C}^3$ sending $c \mapsto c e_k$. -/
private noncomputable def singleVec3CLM (k : Fin 3) : ℂ →L[ℂ] Vec3C :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (EuclideanSpace.single k (1 : ℂ))

private lemma singleVec3CLM_apply (k : Fin 3) (c : ℂ) :
    singleVec3CLM k c = EuclideanSpace.single k c := by
  ext j; by_cases h : j = k
  · subst h; simp [singleVec3CLM]
  · simp [singleVec3CLM, h]

private lemma singleVec3CLM_compLpL_ae (k : Fin 3)
    (u : Lp ℂ 2 (volume.restrict (univ : Set Euclid3))) :
    (((singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3)) u :
        Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))) : Euclid3 → Vec3C) =ᵐ[
          volume.restrict (univ : Set Euclid3)]
      fun x ↦ EuclideanSpace.single k (u x) := by
  refine ((singleVec3CLM k).coeFn_compLp u).mono fun x hx ↦ ?_
  change (((singleVec3CLM k).compLp u : Lp Vec3C 2 _) : Euclid3 → Vec3C) x = _
  rw [hx]; exact singleVec3CLM_apply k (u x)

/-- Closed complex Hilbert submodule $\mathbf{H}^1(\mathbb{R}^3; \mathbb{C}^3)$ inside
`VecH1Ambient`. -/
private noncomputable def vecH1Univ : Submodule ℂ VecH1Ambient where
  carrier := {P | ∀ (α : multiIndicesLe 3 1) (j : Fin 3),
    HasComplexMultiIndexWeakDeriv univ α.1 (fun x ↦ P idxZero x j) (fun x ↦ P α x j)}
  zero_mem' α j := by
    have h0 : HasComplexMultiIndexWeakDeriv univ α.1
        (coordLpCLM j (0 : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))))
        (coordLpCLM j (0 : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)))) := by
      refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
        ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
      rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
        integral_mul_real_eq_L2_inner _ hφ]
      simp
    exact h0.congr_ae (coordLpCLM_ae j _) (coordLpCLM_ae j _)
  add_mem' {P Q} hP hQ α j := by
    have h1 := (hP α j).congr_ae (coordLpCLM_ae j _).symm (coordLpCLM_ae j _).symm
    have h2 := (hQ α j).congr_ae (coordLpCLM_ae j _).symm (coordLpCLM_ae j _).symm
    have hadd : HasComplexMultiIndexWeakDeriv univ α.1
        (coordLpCLM j (P idxZero + Q idxZero)) (coordLpCLM j (P α + Q α)) := by
      refine (h1.add h2).congr_ae ?_ ?_
      · rw [map_add]; exact (Lp.coeFn_add _ _).symm
      · rw [map_add]; exact (Lp.coeFn_add _ _).symm
    exact hadd.congr_ae (coordLpCLM_ae j _) (coordLpCLM_ae j _)
  smul_mem' c {P} hP α j := by
    have h1 := (hP α j).congr_ae (coordLpCLM_ae j _).symm (coordLpCLM_ae j _).symm
    have hsm : HasComplexMultiIndexWeakDeriv univ α.1
        (coordLpCLM j (c • P idxZero)) (coordLpCLM j (c • P α)) := by
      refine (h1.smul c).congr_ae ?_ ?_
      · rw [map_smul]; exact (Lp.coeFn_smul c _).symm
      · rw [map_smul]; exact (Lp.coeFn_smul c _).symm
    exact hsm.congr_ae (coordLpCLM_ae j _) (coordLpCLM_ae j _)

private lemma isClosed_vecH1Univ : IsClosed (vecH1Univ : Set VecH1Ambient) := by
  have heq : (vecH1Univ : Set VecH1Ambient) =
      ⋂ p : (multiIndicesLe 3 1 × Fin 3) × {φ : Euclid3 → ℝ // IsSmoothCompactSupportedOn univ φ},
        {P : VecH1Ambient |
          ⟪(memLp_realTest_complex (p.2.2.multiIndexPartialDeriv p.1.1.1)).toLp _,
              coordLpCLM p.1.2 (P idxZero)⟫_ℂ =
            (-1 : ℂ) ^ multiIndexAbs p.1.1.1 *
              ⟪(memLp_realTest_complex p.2.2).toLp _, coordLpCLM p.1.2 (P p.1.1)⟫_ℂ} := by
    ext P
    simp only [SetLike.mem_coe, mem_iInter, mem_ofPred_eq]
    change (∀ α j, HasComplexMultiIndexWeakDeriv univ α.1
        (fun x ↦ P idxZero x j) (fun x ↦ P α x j)) ↔ _
    constructor
    · intro h p
      have hp := (h p.1.1 p.1.2).congr_ae (coordLpCLM_ae p.1.2 _).symm (coordLpCLM_ae p.1.2 _).symm
      have hid := (hasComplexMultiIndexWeakDeriv_iff_complex_integral.mp hp).2.2 p.2.1 p.2.2
      rwa [integral_mul_real_eq_L2_inner _ (p.2.2.multiIndexPartialDeriv p.1.1.1),
        integral_mul_real_eq_L2_inner _ p.2.2] at hid
    · intro h α j
      have hcoord : HasComplexMultiIndexWeakDeriv univ α.1
          (coordLpCLM j (P idxZero)) (coordLpCLM j (P α)) := by
        refine hasComplexMultiIndexWeakDeriv_iff_complex_integral.mpr
          ⟨Lp.locallyIntegrableOn _ one_le_two, Lp.locallyIntegrableOn _ one_le_two, fun φ hφ ↦ ?_⟩
        rw [integral_mul_real_eq_L2_inner _ (hφ.multiIndexPartialDeriv α.1),
          integral_mul_real_eq_L2_inner _ hφ]
        exact h ⟨⟨α, j⟩, ⟨φ, hφ⟩⟩
      exact hcoord.congr_ae (coordLpCLM_ae j _) (coordLpCLM_ae j _)
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_eq ?_ ?_
  · exact continuous_const.inner
      ((coordLpCLM p.1.2).continuous.comp (PiLp.continuous_apply 2 _ idxZero))
  · exact continuous_const.mul
      (continuous_const.inner
        ((coordLpCLM p.1.2).continuous.comp (PiLp.continuous_apply 2 _ p.1.1)))

private instance instCompleteSpaceVecH1Univ : CompleteSpace vecH1Univ :=
  isClosed_vecH1Univ.completeSpace_coe

private lemma sobolevHmNormOn_eq_norm_piLp {V : Type*} [NormedAddCommGroup V]
    (P : PiLp 2 fun _ : multiIndicesLe 3 1 ↦ Lp V 2 (volume.restrict (univ : Set Euclid3))) :
    sobolevHmNormOn univ 1 (fun α ↦ (P α : Euclid3 → V)) = ‖P‖ := by
  rw [sobolevHmNormOn_apply, sobolevHmNormSqOn_apply, PiLp.norm_eq_of_L2]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun α _ ↦ ?_)
  have hnorm : lpNorm (P α : Euclid3 → V) 2 (volume.restrict (univ : Set Euclid3)) = ‖P α‖ := by
    rw [Lp.norm_def, ← toReal_eLpNorm]
  rw [hnorm]

private lemma lpNorm_eq_norm_toLp {V : Type*} [NormedAddCommGroup V]
    {μ : Measure Euclid3} {f : Euclid3 → V} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = ‖hf.toLp f‖ := by
  rw [Lp.norm_def, ← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae hf.coeFn_toLp.symm)

/-- Weak gradient linear map $H^1(\mathbb{R}^3; \mathbb{C}) \to L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
private noncomputable def scalarH1GradCLM :
    scalarH1Univ →L[ℂ] Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) :=
  ∑ k : Fin 3,
    ((singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3))).comp
      ((PiLp.proj 2 (fun _ : multiIndicesLe 3 1 ↦
          Lp ℂ 2 (volume.restrict (univ : Set Euclid3))) (idxUnit k)).comp
        scalarH1Univ.subtypeL)

private lemma scalarH1GradCLM_ae (u : scalarH1Univ) :
    (scalarH1GradCLM u : Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)]
      fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (u.1 (idxUnit k) : Euclid3 → ℂ) x := by
  let t (k : Fin 3) : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) :=
    ((singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3))) (u.1 (idxUnit k))
  have hval : scalarH1GradCLM u = (t 0 + t 1) + t 2 := by
    simp only [scalarH1GradCLM, Fin.sum_univ_three, _root_.add_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      PiLp.proj_apply, t]
  rw [hval]
  filter_upwards [Lp.coeFn_add (t 0 + t 1) (t 2), Lp.coeFn_add (t 0) (t 1),
    singleVec3CLM_compLpL_ae 0 (u.1 (idxUnit 0)),
    singleVec3CLM_compLpL_ae 1 (u.1 (idxUnit 1)),
    singleVec3CLM_compLpL_ae 2 (u.1 (idxUnit 2))] with x ha1 ha2 h0 h1 h2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply]
  change (t 0 : Euclid3 → Vec3C) x + (t 1 : Euclid3 → Vec3C) x + (t 2 : Euclid3 → Vec3C) x = _
  rw [h0, h1, h2]
  ext j; fin_cases j <;> simp

private lemma norm_scalarH1GradCLM_le (u : scalarH1Univ) :
    ‖scalarH1GradCLM u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsq_grad : ‖scalarH1GradCLM u‖ ^ 2 = ∑ k : Fin 3, ‖u.1 (idxUnit k)‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_norm_sq (scalarH1GradCLM u)]
    simp_rw [L2_norm_sq_eq_integral_norm_sq (u.1 (idxUnit _))]
    rw [← integral_finsetSum _ fun k _ ↦ (Lp.memLp (u.1 (idxUnit k))).norm.integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [scalarH1GradCLM_ae u] with x hx
    rw [hx, EuclideanSpace.norm_sq_eq]
  have hsq_u : ‖u‖ ^ 2 = ‖u.1 idxZero‖ ^ 2 + ∑ k : Fin 3, ‖u.1 (idxUnit k)‖ ^ 2 := by
    change ‖u.1‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, sum_multiIndicesLe_one]
  linarith [sq_nonneg ‖u.1 idxZero‖]

/-- Weak curl linear map $\mathbf{H}^1(\mathbb{R}^3; \mathbb{C}^3) \to
L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
private noncomputable def vecH1CurlCLM :
    vecH1Univ →L[ℂ] Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) :=
  let projD (i j : Fin 3) : vecH1Univ →L[ℂ] Lp ℂ 2 (volume.restrict (univ : Set Euclid3)) :=
    (coordLpCLM j).comp ((PiLp.proj 2 (fun _ : multiIndicesLe 3 1 ↦
        Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))) (idxUnit i)).comp vecH1Univ.subtypeL)
  let emb (k : Fin 3) : Lp ℂ 2 (volume.restrict (univ : Set Euclid3)) →L[ℂ]
      Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) :=
    (singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3))
  (emb 0).comp (projD 1 2 - projD 2 1) +
    (emb 1).comp (projD 2 0 - projD 0 2) +
    (emb 2).comp (projD 0 1 - projD 1 0)

private lemma vecH1CurlCLM_ae (U : vecH1Univ) :
    (vecH1CurlCLM U : Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)]
      fun x ↦ WithLp.toLp 2 ![
        U.1 (idxUnit 1) x 2 - U.1 (idxUnit 2) x 1,
        U.1 (idxUnit 2) x 0 - U.1 (idxUnit 0) x 2,
        U.1 (idxUnit 0) x 1 - U.1 (idxUnit 1) x 0] := by
  let projD (i j : Fin 3) : Lp ℂ 2 (volume.restrict (univ : Set Euclid3)) :=
    coordLpCLM j (U.1 (idxUnit i))
  let emb (k : Fin 3) := (singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3))
  have hc (k i₁ j₁ i₂ j₂ : Fin 3) :
      (emb k (projD i₁ j₁ - projD i₂ j₂) : Euclid3 → Vec3C) =ᵐ[
          volume.restrict (univ : Set Euclid3)]
        fun x ↦ EuclideanSpace.single k (U.1 (idxUnit i₁) x j₁ - U.1 (idxUnit i₂) x j₂) := by
    filter_upwards [singleVec3CLM_compLpL_ae k (projD i₁ j₁ - projD i₂ j₂),
      Lp.coeFn_sub (projD i₁ j₁) (projD i₂ j₂), coordLpCLM_ae j₁ (U.1 (idxUnit i₁)),
      coordLpCLM_ae j₂ (U.1 (idxUnit i₂))] with x he hs h1 h2
    change (((singleVec3CLM k).compLpL 2 (volume.restrict (univ : Set Euclid3))
      (projD i₁ j₁ - projD i₂ j₂) : Lp Vec3C 2 _) : Euclid3 → Vec3C) x = _
    rw [he, hs, Pi.sub_apply, h1, h2]
  change ((emb 0 (projD 1 2 - projD 2 1) + emb 1 (projD 2 0 - projD 0 2) +
    emb 2 (projD 0 1 - projD 1 0) : Lp Vec3C 2 _) : Euclid3 → Vec3C) =ᵐ[_] _
  filter_upwards [Lp.coeFn_add (emb 0 (projD 1 2 - projD 2 1) + emb 1 (projD 2 0 - projD 0 2))
      (emb 2 (projD 0 1 - projD 1 0)),
    Lp.coeFn_add (emb 0 (projD 1 2 - projD 2 1)) (emb 1 (projD 2 0 - projD 0 2)),
    hc 0 1 2 2 1, hc 1 2 0 0 2, hc 2 0 1 1 0] with x ha1 ha2 h0 h1 h2
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, h0, h1, h2]
  ext k; fin_cases k <;> simp

private lemma norm_vecH1CurlCLM_le (U : vecH1Univ) :
    ‖vecH1CurlCLM U‖ ≤ Real.sqrt 2 * ‖U‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum_le : ‖vecH1CurlCLM U‖ ^ 2 ≤ 2 * ∑ k : Fin 3, ‖U.1 (idxUnit k)‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral_norm_sq (vecH1CurlCLM U)]
    simp_rw [L2_norm_sq_eq_integral_norm_sq (U.1 (idxUnit _))]
    rw [← integral_finsetSum _ fun k _ ↦ (Lp.memLp (U.1 (idxUnit k))).norm.integrable_sq,
      ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp (vecH1CurlCLM U)).norm.integrable_sq)
      ((integrable_finsetSum _ fun k _ ↦ (Lp.memLp (U.1 (idxUnit k))).norm.integrable_sq
        ).const_mul 2) ?_
    filter_upwards [vecH1CurlCLM_ae U] with x hx
    rw [hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsub (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a - b)]
    linarith [hsub (U.1 (idxUnit 1) x 2) (U.1 (idxUnit 2) x 1),
      hsub (U.1 (idxUnit 2) x 0) (U.1 (idxUnit 0) x 2),
      hsub (U.1 (idxUnit 0) x 1) (U.1 (idxUnit 1) x 0),
      sq_nonneg ‖U.1 (idxUnit 0) x 0‖, sq_nonneg ‖U.1 (idxUnit 1) x 1‖,
      sq_nonneg ‖U.1 (idxUnit 2) x 2‖]
  have hU_sq : ‖U‖ ^ 2 = ‖U.1 idxZero‖ ^ 2 + ∑ k : Fin 3, ‖U.1 (idxUnit k)‖ ^ 2 := by
    change ‖U.1‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, sum_multiIndicesLe_one]
  linarith [sq_nonneg ‖U.1 idxZero‖]

private lemma partialDerivComplex_add (k : Fin 3) {f g : Euclid3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Euclid3) :
    partialDerivComplex k (fun y ↦ f y + g y) x =
      partialDerivComplex k f x + partialDerivComplex k g x := by
  change fderiv ℝ (f + g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    _root_.add_apply]; rfl

private lemma partialDerivComplex_sub (k : Fin 3) {f g : Euclid3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Euclid3) :
    partialDerivComplex k (fun y ↦ f y - g y) x =
      partialDerivComplex k f x - partialDerivComplex k g x := by
  change fderiv ℝ (f - g) x (EuclideanSpace.single k 1) = _
  rw [fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    _root_.sub_apply]; rfl

private lemma isSmoothCompactComplexTestOn_partialDerivComplex {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) (k : Fin 3) :
    IsSmoothCompactComplexTestOn univ (partialDerivComplex k ψ) := by
  have hdiff := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hre : (fun x ↦ (partialDerivComplex k ψ x).re) =
      partialDerivReal k (fun y ↦ (ψ y).re) := by
    ext x; rw [partialDerivComplex_eq_re_add_I_im hdiff k x]; simp
  have him : (fun x ↦ (partialDerivComplex k ψ x).im) =
      partialDerivReal k (fun y ↦ (ψ y).im) := by
    ext x; rw [partialDerivComplex_eq_re_add_I_im hdiff k x]; simp
  rw [isSmoothCompactComplexTestOn_iff, hre, him]
  exact ⟨hψ.1.partialDerivReal k, hψ.2.partialDerivReal k⟩

private lemma isSmoothCompactComplexTestOn_add {ψ₁ ψ₂ : Euclid3 → ℂ}
    (h₁ : IsSmoothCompactComplexTestOn univ ψ₁) (h₂ : IsSmoothCompactComplexTestOn univ ψ₂) :
    IsSmoothCompactComplexTestOn univ (ψ₁ + ψ₂) :=
  ⟨⟨h₁.1.1.add h₂.1.1, h₁.1.2.1.add h₂.1.2.1, subset_univ _⟩,
    ⟨h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, subset_univ _⟩⟩

private lemma isSmoothCompactComplexTestOn_neg {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) :
    IsSmoothCompactComplexTestOn univ (-ψ) :=
  ⟨⟨hψ.1.1.neg, hψ.1.2.1.neg, subset_univ _⟩, ⟨hψ.2.1.neg, hψ.2.2.1.neg, subset_univ _⟩⟩

private lemma isSmoothCompactComplexTestOn_sub {ψ₁ ψ₂ : Euclid3 → ℂ}
    (h₁ : IsSmoothCompactComplexTestOn univ ψ₁) (h₂ : IsSmoothCompactComplexTestOn univ ψ₂) :
    IsSmoothCompactComplexTestOn univ (ψ₁ - ψ₂) := by
  simpa [sub_eq_add_neg] using
    isSmoothCompactComplexTestOn_add h₁ (isSmoothCompactComplexTestOn_neg h₂)

private lemma isSmoothCompactComplexTestOn_classicalDivVec3C {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    IsSmoothCompactComplexTestOn univ (classicalDivVec3C Φ) := by
  have heq : classicalDivVec3C Φ =
      (partialDerivComplex 0 (fun y ↦ Φ y 0) + partialDerivComplex 1 (fun y ↦ Φ y 1)) +
        partialDerivComplex 2 (fun y ↦ Φ y 2) := by
    ext x; simp [classicalDivVec3C_apply, Fin.sum_univ_three, add_assoc]
  rw [heq]
  exact isSmoothCompactComplexTestOn_add
    (isSmoothCompactComplexTestOn_add (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 0) 0)
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 1) 1))
    (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 2) 2)

private lemma isSmoothCompactVec3TestOn_classicalCurlVec3C {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    IsSmoothCompactVec3TestOn univ (classicalCurlVec3C Φ) := fun j ↦ by
  fin_cases j
  · exact isSmoothCompactComplexTestOn_sub
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 2) 1)
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 1) 2)
  · exact isSmoothCompactComplexTestOn_sub
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 0) 2)
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 2) 0)
  · exact isSmoothCompactComplexTestOn_sub
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 1) 0)
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ 0) 1)

private lemma isSmoothCompactComplexTestOn_classicalLaplacianC {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) :
    IsSmoothCompactComplexTestOn univ (classicalLaplacianC ψ) := by
  have heq : classicalLaplacianC ψ =
      (partialDerivComplex 0 (partialDerivComplex 0 ψ) +
        partialDerivComplex 1 (partialDerivComplex 1 ψ)) +
        partialDerivComplex 2 (partialDerivComplex 2 ψ) := by
    ext x; simp [classicalLaplacianC_apply, Fin.sum_univ_three, add_assoc]
  rw [heq]
  exact isSmoothCompactComplexTestOn_add
    (isSmoothCompactComplexTestOn_add
      (isSmoothCompactComplexTestOn_partialDerivComplex
        (isSmoothCompactComplexTestOn_partialDerivComplex hψ 0) 0)
      (isSmoothCompactComplexTestOn_partialDerivComplex
        (isSmoothCompactComplexTestOn_partialDerivComplex hψ 1) 1))
    (isSmoothCompactComplexTestOn_partialDerivComplex
      (isSmoothCompactComplexTestOn_partialDerivComplex hψ 2) 2)

private lemma partialDerivComplex_comm {f : Euclid3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 3) (x : Euclid3) :
    partialDerivComplex i (partialDerivComplex j f) x =
      partialDerivComplex j (partialDerivComplex i f) x := by
  have hre : ContDiff ℝ ∞ (fun y ↦ (f y).re) := Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ ∞ (fun y ↦ (f y).im) := Complex.imCLM.contDiff.comp hf
  have hpd (k : Fin 3) : partialDerivComplex k f = fun y ↦
      (partialDerivReal k (fun z ↦ (f z).re) y : ℂ) +
        Complex.I * (partialDerivReal k (fun z ↦ (f z).im) y : ℂ) :=
    funext fun y ↦ partialDerivComplex_eq_re_add_I_im hf k y
  have hcd (k : Fin 3) : ContDiff ℝ ∞ (partialDerivComplex k f) := by
    rw [hpd k]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_partialDerivReal k hre)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_partialDerivReal k him)))
  have hre_k (k : Fin 3) :
      (fun y ↦ (partialDerivComplex k f y).re) = partialDerivReal k (fun z ↦ (f z).re) := by
    ext y; rw [hpd k]; simp
  have him_k (k : Fin 3) :
      (fun y ↦ (partialDerivComplex k f y).im) = partialDerivReal k (fun z ↦ (f z).im) := by
    ext y; rw [hpd k]; simp
  rw [partialDerivComplex_eq_re_add_I_im (hcd j) i x,
    partialDerivComplex_eq_re_add_I_im (hcd i) j x, hre_k j, him_k j, hre_k i, him_k i]
  have hcomm_r (g : Euclid3 → ℝ) (hg : ContDiff ℝ ∞ g) :
      partialDerivReal i (partialDerivReal j g) x =
        partialDerivReal j (partialDerivReal i g) x := by
    have hadd1 := congrFun (multiIndexPartialDeriv_add (unitMultiIndex i) (unitMultiIndex j) hg) x
    have hadd2 := congrFun (multiIndexPartialDeriv_add (unitMultiIndex j) (unitMultiIndex i) hg) x
    rw [add_comm] at hadd1
    simpa [multiIndexPartialDeriv_unitMultiIndex] using hadd1.symm.trans hadd2
  rw [hcomm_r _ hre, hcomm_r _ him]

/-- Pointwise vector-calculus identity
$\nabla \times (\nabla \times \Phi) - \nabla(\mathrm{div}\,\Phi) = -\Delta \Phi$ on $C^\infty$. -/
private lemma classicalCurl_classicalCurl_sub_classicalGrad_classicalDiv
    {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn univ Φ) (x : Euclid3) :
    classicalCurlVec3C (classicalCurlVec3C Φ) x -
        classicalGradScalar3C (classicalDivVec3C Φ) x =
      -classicalLaplacianVec3C Φ x := by
  have hcd (m : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ y m) :=
    contDiff_of_isSmoothCompactComplexTestOn (hΦ m)
  have hpd_cd (i m : Fin 3) : ContDiff ℝ ∞ (partialDerivComplex i (fun y ↦ Φ y m)) :=
    contDiff_of_isSmoothCompactComplexTestOn
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ m) i)
  have hdiv_pd (k : Fin 3) :
      partialDerivComplex k (classicalDivVec3C Φ) x =
        partialDerivComplex k (partialDerivComplex 0 (fun y ↦ Φ y 0)) x +
        partialDerivComplex k (partialDerivComplex 1 (fun y ↦ Φ y 1)) x +
        partialDerivComplex k (partialDerivComplex 2 (fun y ↦ Φ y 2)) x := by
    have heq : classicalDivVec3C Φ =
        fun y ↦ (partialDerivComplex 0 (fun z ↦ Φ z 0) y +
          partialDerivComplex 1 (fun z ↦ Φ z 1) y) +
          partialDerivComplex 2 (fun z ↦ Φ z 2) y := by
      ext y; simp [classicalDivVec3C_apply, Fin.sum_univ_three, add_assoc]
    rw [heq, partialDerivComplex_add k ((hpd_cd 0 0).add (hpd_cd 1 1)) (hpd_cd 2 2),
      partialDerivComplex_add k (hpd_cd 0 0) (hpd_cd 1 1)]
  ext j; fin_cases j
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.neg_apply, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, classicalGradScalar3C_apply,
      classicalLaplacianVec3C_apply, classicalLaplacianC_apply, Fin.sum_univ_three]
    rw [partialDerivComplex_sub 1 (hpd_cd 0 1) (hpd_cd 1 0),
      partialDerivComplex_sub 2 (hpd_cd 2 0) (hpd_cd 0 2), hdiv_pd 0,
      partialDerivComplex_comm (hcd 1) 1 0 x, partialDerivComplex_comm (hcd 2) 2 0 x]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.neg_apply, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, classicalGradScalar3C_apply,
      classicalLaplacianVec3C_apply, classicalLaplacianC_apply, Fin.sum_univ_three]
    rw [partialDerivComplex_sub 2 (hpd_cd 1 2) (hpd_cd 2 1),
      partialDerivComplex_sub 0 (hpd_cd 0 1) (hpd_cd 1 0), hdiv_pd 1,
      partialDerivComplex_comm (hcd 2) 2 1 x, partialDerivComplex_comm (hcd 0) 0 1 x]
    ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, PiLp.neg_apply, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, classicalGradScalar3C_apply,
      classicalLaplacianVec3C_apply, classicalLaplacianC_apply, Fin.sum_univ_three]
    rw [partialDerivComplex_sub 0 (hpd_cd 2 0) (hpd_cd 0 2),
      partialDerivComplex_sub 1 (hpd_cd 1 2) (hpd_cd 2 1), hdiv_pd 2,
      partialDerivComplex_comm (hcd 0) 0 2 x, partialDerivComplex_comm (hcd 1) 1 2 x]
    ring

/-- Pointwise identity $\mathrm{div}(\Phi - \Delta\Phi) = \mathrm{div}\,\Phi -
\Delta(\mathrm{div}\,\Phi)$ on $C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$. -/
private lemma div_sub_laplacian_eq {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn univ Φ)
    (x : Euclid3) :
    ∑ k : Fin 3, partialDerivComplex k (fun y ↦ Φ y k - classicalLaplacianC (fun z ↦ Φ z k) y) x =
      classicalDivVec3C Φ x - classicalLaplacianC (classicalDivVec3C Φ) x := by
  have hcd_k (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ y k) :=
    contDiff_of_isSmoothCompactComplexTestOn (hΦ k)
  have hpd_k (k : Fin 3) : ContDiff ℝ ∞ (partialDerivComplex k (fun y ↦ Φ y k)) :=
    contDiff_of_isSmoothCompactComplexTestOn
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ k) k)
  have hlap_k (k : Fin 3) : ContDiff ℝ ∞ (classicalLaplacianC (fun y ↦ Φ y k)) :=
    contDiff_of_isSmoothCompactComplexTestOn
      (isSmoothCompactComplexTestOn_classicalLaplacianC (hΦ k))
  have hsub_pd (k : Fin 3) :
      partialDerivComplex k (fun y ↦ Φ y k - classicalLaplacianC (fun z ↦ Φ z k) y) x =
        partialDerivComplex k (fun y ↦ Φ y k) x -
          partialDerivComplex k (classicalLaplacianC (fun y ↦ Φ y k)) x :=
    partialDerivComplex_sub k (hcd_k k) (hlap_k k) x
  have hlap_pd (k : Fin 3) :
      partialDerivComplex k (classicalLaplacianC (fun y ↦ Φ y k)) x =
        ∑ m : Fin 3, partialDerivComplex m
          (partialDerivComplex m (partialDerivComplex k (fun y ↦ Φ y k))) x := by
    have hdd (m : Fin 3) :
        ContDiff ℝ ∞ (partialDerivComplex m (partialDerivComplex m (fun y ↦ Φ y k))) :=
      contDiff_of_isSmoothCompactComplexTestOn
        (isSmoothCompactComplexTestOn_partialDerivComplex
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ k) m) m)
    have heq : classicalLaplacianC (fun y ↦ Φ y k) =
        fun y ↦ (partialDerivComplex 0 (partialDerivComplex 0 (fun z ↦ Φ z k)) y +
          partialDerivComplex 1 (partialDerivComplex 1 (fun z ↦ Φ z k)) y) +
          partialDerivComplex 2 (partialDerivComplex 2 (fun z ↦ Φ z k)) y := by
      ext y; simp [classicalLaplacianC_apply, Fin.sum_univ_three, add_assoc]
    rw [heq, partialDerivComplex_add k ((hdd 0).add (hdd 1)) (hdd 2),
      partialDerivComplex_add k (hdd 0) (hdd 1), Fin.sum_univ_three]
    have hcomm3 (m : Fin 3) :
        partialDerivComplex k (partialDerivComplex m (partialDerivComplex m (fun y ↦ Φ y k))) x =
          partialDerivComplex m
            (partialDerivComplex m (partialDerivComplex k (fun y ↦ Φ y k))) x := by
      have h1 := partialDerivComplex_comm
        (contDiff_of_isSmoothCompactComplexTestOn
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ k) m)) k m x
      have h2 : partialDerivComplex k (partialDerivComplex m (fun y ↦ Φ y k)) =
          partialDerivComplex m (partialDerivComplex k (fun y ↦ Φ y k)) :=
        funext fun y ↦ partialDerivComplex_comm (hcd_k k) k m y
      rw [h1, h2]
    rw [hcomm3 0, hcomm3 1, hcomm3 2]
  have hlap_div : classicalLaplacianC (classicalDivVec3C Φ) x =
      ∑ m : Fin 3, ∑ k : Fin 3,
        partialDerivComplex m
          (partialDerivComplex m (partialDerivComplex k (fun y ↦ Φ y k))) x := by
    rw [classicalLaplacianC_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcd_mk (k : Fin 3) :
        ContDiff ℝ ∞ (partialDerivComplex m (partialDerivComplex k (fun y ↦ Φ y k))) :=
      contDiff_of_isSmoothCompactComplexTestOn
        (isSmoothCompactComplexTestOn_partialDerivComplex
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ k) k) m)
    have heq1 : classicalDivVec3C Φ = fun y ↦
        (partialDerivComplex 0 (fun z ↦ Φ z 0) y +
          partialDerivComplex 1 (fun z ↦ Φ z 1) y) +
          partialDerivComplex 2 (fun z ↦ Φ z 2) y := by
      ext y; simp [classicalDivVec3C_apply, Fin.sum_univ_three, add_assoc]
    have hpm : partialDerivComplex m (classicalDivVec3C Φ) = fun y ↦
        (partialDerivComplex m (partialDerivComplex 0 (fun z ↦ Φ z 0)) y +
          partialDerivComplex m (partialDerivComplex 1 (fun z ↦ Φ z 1)) y) +
          partialDerivComplex m (partialDerivComplex 2 (fun z ↦ Φ z 2)) y := by
      ext y
      rw [heq1, partialDerivComplex_add m ((hpd_k 0).add (hpd_k 1)) (hpd_k 2),
        partialDerivComplex_add m (hpd_k 0) (hpd_k 1)]
    rw [hpm, partialDerivComplex_add m ((hcd_mk 0).add (hcd_mk 1)) (hcd_mk 2),
      partialDerivComplex_add m (hcd_mk 0) (hcd_mk 1), Fin.sum_univ_three]
  simp_rw [hsub_pd, hlap_pd, Finset.sum_sub_distrib, hlap_div]
  congr 1
  exact Finset.sum_comm

private noncomputable def scalarTestJet (ψ : Euclid3 → ℂ) (α : multiIndicesLe 3 1) :
    Euclid3 → ℂ :=
  fun x ↦ (multiIndexPartialDeriv α.1 (fun y ↦ (ψ y).re) x : ℂ) +
    Complex.I * (multiIndexPartialDeriv α.1 (fun y ↦ (ψ y).im) x : ℂ)

private lemma scalarTestJet_memLp {ψ : Euclid3 → ℂ} (hψ : IsSmoothCompactComplexTestOn univ ψ)
    (α : multiIndicesLe 3 1) :
    MemLp (scalarTestJet ψ α) 2 (volume.restrict (univ : Set Euclid3)) :=
  (memLp_realTest_complex (hψ.1.multiIndexPartialDeriv α.1)).add
    ((memLp_realTest_complex (hψ.2.multiIndexPartialDeriv α.1)).const_mul Complex.I)

/-- Embed a smooth compactly supported complex scalar test function into `scalarH1Univ`. -/
private noncomputable def scalarH1OfTest {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) : scalarH1Univ :=
  ⟨WithLp.toLp 2 fun α ↦ (scalarTestJet_memLp hψ α).toLp (scalarTestJet ψ α), by
    intro α
    have hP0 : (((scalarTestJet_memLp hψ idxZero).toLp (scalarTestJet ψ idxZero)) :
        Euclid3 → ℂ) =ᵐ[volume.restrict (univ : Set Euclid3)] ψ :=
      ((scalarTestJet_memLp hψ idxZero).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
        apply Complex.ext <;> simp [scalarTestJet, idxZero])
    have hwd := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ α.1
      ((contDiff_of_isSmoothCompactComplexTestOn hψ).of_le (by simp)).contDiffOn
    exact hwd.congr_ae hP0.symm ((scalarTestJet_memLp hψ α).coeFn_toLp).symm⟩

private lemma scalarH1OfTest_zero_ae {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) :
    ((scalarH1OfTest hψ).1 idxZero : Euclid3 → ℂ) =ᵐ[volume.restrict (univ : Set Euclid3)] ψ :=
  ((scalarTestJet_memLp hψ idxZero).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
    apply Complex.ext <;> simp [scalarTestJet, idxZero])

private lemma scalarH1OfTest_unit_ae {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn univ ψ) (k : Fin 3) :
    ((scalarH1OfTest hψ).1 (idxUnit k) : Euclid3 → ℂ) =ᵐ[volume.restrict (univ : Set Euclid3)]
      partialDerivComplex k ψ :=
  ((scalarTestJet_memLp hψ (idxUnit k)).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
    rw [partialDerivComplex_eq_re_add_I_im (contDiff_of_isSmoothCompactComplexTestOn hψ) k x]
    simp [scalarTestJet, idxUnit])

private noncomputable def vecTestJet (Φ : Euclid3 → Vec3C) (α : multiIndicesLe 3 1) :
    Euclid3 → Vec3C :=
  fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    (multiIndexPartialDeriv α.1 (fun y ↦ (Φ y j).re) x : ℂ) +
      Complex.I * (multiIndexPartialDeriv α.1 (fun y ↦ (Φ y j).im) x : ℂ)

private lemma vecTestJet_memLp {Φ : Euclid3 → Vec3C} (hΦ : IsSmoothCompactVec3TestOn univ Φ)
    (α : multiIndicesLe 3 1) :
    MemLp (vecTestJet Φ α) 2 (volume.restrict (univ : Set Euclid3)) := by
  have hcont : Continuous (vecTestJet Φ α) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (Complex.continuous_ofReal.comp ((hΦ j).1.multiIndexPartialDeriv α.1).2.1.continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hΦ j).2.multiIndexPartialDeriv α.1).2.1.continuous)))
  have hsupp : HasCompactSupport (vecTestJet Φ α) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun j : Fin 3 ↦
        (((hΦ j).1.multiIndexPartialDeriv α.1).1.isCompact.union
          ((hΦ j).2.multiIndexPartialDeriv α.1).1.isCompact)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot; apply hx; ext j
    have hre0 : multiIndexPartialDeriv α.1 (fun y ↦ (Φ y j).re) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨j, Or.inl hm⟩)
    have him0 : multiIndexPartialDeriv α.1 (fun y ↦ (Φ y j).im) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (mem_iUnion.mpr ⟨j, Or.inr hm⟩)
    simp [vecTestJet, hre0, him0]
  exact (hcont.memLp_of_hasCompactSupport hsupp).restrict univ

/-- Embed a smooth compactly supported complex vector test field into `vecH1Univ`. -/
private noncomputable def vecH1OfTest {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) : vecH1Univ :=
  ⟨WithLp.toLp 2 fun α ↦ (vecTestJet_memLp hΦ α).toLp (vecTestJet Φ α), by
    intro α j
    have hP0 : (((vecTestJet_memLp hΦ idxZero).toLp (vecTestJet Φ idxZero)) :
        Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)] Φ :=
      ((vecTestJet_memLp hΦ idxZero).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
        ext m; apply Complex.ext <;> simp [vecTestJet, idxZero])
    have hwd := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ α.1
      ((contDiff_of_isSmoothCompactComplexTestOn (hΦ j)).of_le (by simp)).contDiffOn
    exact hwd.congr_ae (hP0.symm.mono fun x hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)
      (((vecTestJet_memLp hΦ α).coeFn_toLp).symm.mono fun x hx ↦ congrArg (fun v : Vec3C ↦ v j) hx)⟩

private lemma vecH1OfTest_zero_ae {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    ((vecH1OfTest hΦ).1 idxZero : Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)] Φ :=
  ((vecTestJet_memLp hΦ idxZero).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
    ext j; apply Complex.ext <;> simp [vecTestJet, idxZero])

private lemma vecH1OfTest_unit_ae {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) (k : Fin 3) :
    ((vecH1OfTest hΦ).1 (idxUnit k) : Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)]
      fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ partialDerivComplex k (fun y ↦ Φ y j) x :=
  ((vecTestJet_memLp hΦ (idxUnit k)).coeFn_toLp).trans (Eventually.of_forall fun x ↦ by
    ext j; dsimp only
    rw [partialDerivComplex_eq_re_add_I_im (contDiff_of_isSmoothCompactComplexTestOn (hΦ j)) k x]
    simp [vecTestJet, idxUnit])

private lemma vecH1CurlCLM_vecH1OfTest_ae {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    (vecH1CurlCLM (vecH1OfTest hΦ) : Euclid3 → Vec3C) =ᵐ[volume.restrict (univ : Set Euclid3)]
      classicalCurlVec3C Φ := by
  filter_upwards [vecH1CurlCLM_ae (vecH1OfTest hΦ), vecH1OfTest_unit_ae hΦ 0,
    vecH1OfTest_unit_ae hΦ 1, vecH1OfTest_unit_ae hΦ 2] with x hc h0 h1 h2
  rw [hc, h0, h1, h2]
  ext j; fin_cases j <;> simp [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
    classicalCurlVec3C_apply_two]

/-- Pairing an element of `vecH1Univ` with `(1 - Δ)Φ` equals its `H¹` inner product with
`vecH1OfTest hΦ`. -/
private lemma integral_vecH1_one_sub_laplacian (U : vecH1Univ) {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    (∫ x in (univ : Set Euclid3),
        ⟪(U.1 idxZero : Euclid3 → Vec3C) x, Φ x - classicalLaplacianVec3C Φ x⟫_ℂ) =
      ⟪U, vecH1OfTest hΦ⟫_ℂ := by
  have hinner_H1 : ⟪U, vecH1OfTest hΦ⟫_ℂ =
      ⟪U.1 idxZero, (vecH1OfTest hΦ).1 idxZero⟫_ℂ +
      ∑ k : Fin 3, ⟪U.1 (idxUnit k), (vecH1OfTest hΦ).1 (idxUnit k)⟫_ℂ := by
    change ⟪U.1, (vecH1OfTest hΦ).1⟫_ℂ = _
    rw [PiLp.inner_apply, sum_multiIndicesLe_one]
  rw [hinner_H1]
  have h0_eq : ⟪U.1 idxZero, (vecH1OfTest hΦ).1 idxZero⟫_ℂ =
      ∫ x in (univ : Set Euclid3), ⟪(U.1 idxZero : Euclid3 → Vec3C) x, Φ x⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [vecH1OfTest_zero_ae hΦ] with x hx
    rw [hx]
  have hint_j2 (k j : Fin 3) :
      IntegrableOn (fun x ↦ star ((U.1 idxZero : Euclid3 → Vec3C) x j) *
        partialDerivComplex k (partialDerivComplex k (fun y ↦ Φ y j)) x) univ volume :=
    integrable_star_mul_of_memLp
      ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' (Lp.memLp (U.1 idxZero)))
      (memLp_of_isSmoothCompactComplexTestOn
        (isSmoothCompactComplexTestOn_partialDerivComplex
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ j) k) k))
  have hk_eq (k : Fin 3) :
      ⟪U.1 (idxUnit k), (vecH1OfTest hΦ).1 (idxUnit k)⟫_ℂ =
        -∫ x in (univ : Set Euclid3),
          ∑ j : Fin 3, star ((U.1 idxZero : Euclid3 → Vec3C) x j) *
            partialDerivComplex k (partialDerivComplex k (fun y ↦ Φ y j)) x := by
    have hint_j (j : Fin 3) :
        IntegrableOn (fun x ↦ star ((U.1 (idxUnit k) : Euclid3 → Vec3C) x j) *
          partialDerivComplex k (fun y ↦ Φ y j) x) univ volume :=
      integrable_star_mul_of_memLp
        ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' (Lp.memLp (U.1 (idxUnit k))))
        (memLp_of_isSmoothCompactComplexTestOn
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ j) k))
    have hl : ⟪U.1 (idxUnit k), (vecH1OfTest hΦ).1 (idxUnit k)⟫_ℂ =
        ∑ j : Fin 3, ∫ x in (univ : Set Euclid3),
          star ((U.1 (idxUnit k) : Euclid3 → Vec3C) x j) *
            partialDerivComplex k (fun y ↦ Φ y j) x := by
      rw [L2.inner_def, ← integral_finsetSum _ fun j _ ↦ hint_j j]
      refine integral_congr_ae ?_
      filter_upwards [vecH1OfTest_unit_ae hΦ k] with x hx
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hl, integral_finsetSum _ fun j _ ↦ hint_j2 k j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hibp := integral_conj_mul_partialDerivComplex_eq_neg (U.2 (idxUnit k) j)
      (isSmoothCompactComplexTestOn_partialDerivComplex (hΦ j) k)
    simpa using (congrArg Neg.neg hibp).symm
  have hint_lap (k : Fin 3) :
      IntegrableOn (fun x ↦ ∑ j : Fin 3, star ((U.1 idxZero : Euclid3 → Vec3C) x j) *
        partialDerivComplex k (partialDerivComplex k (fun y ↦ Φ y j)) x) univ volume :=
    integrable_finsetSum _ fun j _ ↦ hint_j2 k j
  have hint_vPhi : IntegrableOn (fun x ↦ ⟪(U.1 idxZero : Euclid3 → Vec3C) x, Φ x⟫_ℂ) univ volume :=
    integrable_inner_of_memLp (Lp.memLp (U.1 idxZero)) (memLp_of_isSmoothCompactVec3TestOn hΦ)
  rw [h0_eq]
  simp_rw [hk_eq]
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
    ← integral_finsetSum _ fun k _ ↦ hint_lap k,
    ← integral_sub hint_vPhi (integrable_finsetSum _ fun k _ ↦ hint_lap k)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_sub_right]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [classicalLaplacianVec3C_apply, classicalLaplacianC_apply, Pi.star_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Pairing `∇ψ` of `ψ ∈ scalarH1Univ` with `(1 - Δ)Φ` equals `-⟪ψ, div Φ⟫_{H¹}`. -/
private lemma integral_scalarH1_grad_one_sub_laplacian (u : scalarH1Univ) {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn univ Φ) :
    (∫ x in (univ : Set Euclid3),
        ⟪(WithLp.toLp 2 fun k : Fin 3 ↦ (u.1 (idxUnit k) : Euclid3 → ℂ) x : Vec3C),
          Φ x - classicalLaplacianVec3C Φ x⟫_ℂ) =
      -⟪u, scalarH1OfTest (isSmoothCompactComplexTestOn_classicalDivVec3C hΦ)⟫_ℂ := by
  let φ : Euclid3 → ℂ := classicalDivVec3C Φ
  have hφ_test : IsSmoothCompactComplexTestOn univ φ :=
    isSmoothCompactComplexTestOn_classicalDivVec3C hΦ
  let Θ : Euclid3 → Vec3C := fun x ↦ Φ x - classicalLaplacianVec3C Φ x
  have hΘ_test : IsSmoothCompactVec3TestOn univ Θ := fun j ↦
    isSmoothCompactComplexTestOn_sub (hΦ j)
      (isSmoothCompactComplexTestOn_classicalLaplacianC (hΦ j))
  have hstep1 : (∫ x in (univ : Set Euclid3),
      ⟪(WithLp.toLp 2 fun k : Fin 3 ↦ (u.1 (idxUnit k) : Euclid3 → ℂ) x : Vec3C), Θ x⟫_ℂ) =
      -∫ x in (univ : Set Euclid3),
        star ((u.1 idxZero : Euclid3 → ℂ) x) * (φ x - classicalLaplacianC φ x) := by
    have hint_k (k : Fin 3) :
        IntegrableOn (fun x ↦ star ((u.1 (idxUnit k) : Euclid3 → ℂ) x) * Θ x k) univ volume :=
      integrable_star_mul_of_memLp (Lp.memLp (u.1 (idxUnit k)))
        (memLp_of_isSmoothCompactComplexTestOn (hΘ_test k))
    have hint_pk (k : Fin 3) :
        IntegrableOn (fun x ↦ star ((u.1 idxZero : Euclid3 → ℂ) x) *
          partialDerivComplex k (fun y ↦ Θ y k) x) univ volume :=
      integrable_star_mul_of_memLp (Lp.memLp (u.1 idxZero))
        (memLp_of_isSmoothCompactComplexTestOn
          (isSmoothCompactComplexTestOn_partialDerivComplex (hΘ_test k) k))
    have h1 : (∫ x in (univ : Set Euclid3),
        ⟪(WithLp.toLp 2 fun k : Fin 3 ↦ (u.1 (idxUnit k) : Euclid3 → ℂ) x : Vec3C), Θ x⟫_ℂ) =
        ∑ k : Fin 3, ∫ x in (univ : Set Euclid3),
          star ((u.1 (idxUnit k) : Euclid3 → ℂ) x) * Θ x k := by
      rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have h2 (k : Fin 3) :
        (∫ x in (univ : Set Euclid3), star ((u.1 (idxUnit k) : Euclid3 → ℂ) x) * Θ x k) =
          -∫ x in (univ : Set Euclid3),
            star ((u.1 idxZero : Euclid3 → ℂ) x) * partialDerivComplex k (fun y ↦ Θ y k) x := by
      have hibp := integral_conj_mul_partialDerivComplex_eq_neg (u.2 (idxUnit k)) (hΘ_test k)
      simpa using (congrArg Neg.neg hibp).symm
    rw [h1]
    simp_rw [h2]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun k _ ↦ hint_pk k]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    exact div_sub_laplacian_eq hΦ x
  have hstep2 : (∫ x in (univ : Set Euclid3),
      star ((u.1 idxZero : Euclid3 → ℂ) x) * (φ x - classicalLaplacianC φ x)) =
      ⟪u, scalarH1OfTest hφ_test⟫_ℂ := by
    have hinner_H1 : ⟪u, scalarH1OfTest hφ_test⟫_ℂ =
        ⟪u.1 idxZero, (scalarH1OfTest hφ_test).1 idxZero⟫_ℂ +
        ∑ k : Fin 3, ⟪u.1 (idxUnit k), (scalarH1OfTest hφ_test).1 (idxUnit k)⟫_ℂ := by
      change ⟪u.1, (scalarH1OfTest hφ_test).1⟫_ℂ = _
      rw [PiLp.inner_apply, sum_multiIndicesLe_one]
    rw [hinner_H1]
    have h0_eq : ⟪u.1 idxZero, (scalarH1OfTest hφ_test).1 idxZero⟫_ℂ =
        ∫ x in (univ : Set Euclid3), star ((u.1 idxZero : Euclid3 → ℂ) x) * φ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [scalarH1OfTest_zero_ae hφ_test] with x hx
      rw [hx, RCLike.inner_apply, mul_comm]; rfl
    have hk_eq (k : Fin 3) :
        ⟪u.1 (idxUnit k), (scalarH1OfTest hφ_test).1 (idxUnit k)⟫_ℂ =
          -∫ x in (univ : Set Euclid3),
            star ((u.1 idxZero : Euclid3 → ℂ) x) *
              partialDerivComplex k (partialDerivComplex k φ) x := by
      have hl : ⟪u.1 (idxUnit k), (scalarH1OfTest hφ_test).1 (idxUnit k)⟫_ℂ =
          ∫ x in (univ : Set Euclid3),
            star ((u.1 (idxUnit k) : Euclid3 → ℂ) x) * partialDerivComplex k φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [scalarH1OfTest_unit_ae hφ_test k] with x hx
        rw [hx, RCLike.inner_apply, mul_comm]; rfl
      rw [hl]
      have hibp := integral_conj_mul_partialDerivComplex_eq_neg (u.2 (idxUnit k))
        (isSmoothCompactComplexTestOn_partialDerivComplex hφ_test k)
      simpa using (congrArg Neg.neg hibp).symm
    have hint_0 : IntegrableOn (fun x ↦ star ((u.1 idxZero : Euclid3 → ℂ) x) * φ x) univ volume :=
      integrable_star_mul_of_memLp (Lp.memLp (u.1 idxZero))
        (memLp_of_isSmoothCompactComplexTestOn hφ_test)
    have hint_k (k : Fin 3) :
        IntegrableOn (fun x ↦ star ((u.1 idxZero : Euclid3 → ℂ) x) *
          partialDerivComplex k (partialDerivComplex k φ) x) univ volume :=
      integrable_star_mul_of_memLp (Lp.memLp (u.1 idxZero))
        (memLp_of_isSmoothCompactComplexTestOn
          (isSmoothCompactComplexTestOn_partialDerivComplex
            (isSmoothCompactComplexTestOn_partialDerivComplex hφ_test k) k))
    rw [h0_eq]
    simp_rw [hk_eq]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg,
      ← integral_finsetSum _ fun k _ ↦ hint_k k,
      ← integral_sub hint_0 (integrable_finsetSum _ fun k _ ↦ hint_k k)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [classicalLaplacianC_apply, mul_sub, Finset.mul_sum]
  rw [hstep1, hstep2]

/-- **Whole-space regular decomposition of $\mathbf{H}(\mathrm{curl}, \mathbb{R}^3)$**: every
$(v, w) \in L^2(\mathbb{R}^3; \mathbb{C}^3)^2$ with weak curl $\nabla \times v = w$ splits as
$v = v_s + D\psi$ almost everywhere on $\mathbb{R}^3$ with $v_s \in \mathbf{H}^1(\mathbb{R}^3)$
and $\psi \in H^1(\mathbb{R}^3)$ satisfying $\|V_s\|_{H^1(\mathbb{R}^3)} +
\|\Psi\|_{H^1(\mathbb{R}^3)} \le 3 (\|v\|_{L^2(\mathbb{R}^3)} + \|w\|_{L^2(\mathbb{R}^3)})$. -/
theorem exists_regularDecomposition_univ :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (v w : Euclid3 → Vec3C),
        MemLp v 2 (volume.restrict (univ : Set Euclid3)) →
        MemLp w 2 (volume.restrict (univ : Set Euclid3)) →
        HasWeakCurlOn univ v w →
        ∃ (v_s : Euclid3 → Vec3C) (V_s : multiIndicesLe 3 1 → Euclid3 → Vec3C)
          (ψ : Euclid3 → ℂ) (Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ) (Dψ : Euclid3 → Vec3C),
          v =ᵐ[volume.restrict (univ : Set Euclid3)] v_s + Dψ ∧
          HasComplexSobolevJetVecOn univ 1 v_s V_s ∧
          HasComplexSobolevJetScalarOn univ 1 ψ Ψ ∧
          HasWeakGradScalarOn univ ψ Dψ ∧
          sobolevHmNormOn univ 1 V_s + sobolevHmNormOn univ 1 Ψ ≤
            C * (lpNorm v 2 (volume.restrict (univ : Set Euclid3)) +
              lpNorm w 2 (volume.restrict (univ : Set Euclid3))) := by
  refine ⟨3, by norm_num, fun v w hv hw hcurl ↦ ?_⟩
  let vLp : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) := hv.toLp v
  let wLp : Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) := hw.toLp w
  -- Step 1: Solve (1 - Δ)ψ = -div v in H¹(ℝ³; ℂ) by Riesz representation.
  let L_psi : scalarH1Univ →L[ℂ] ℂ := (innerSL ℂ vLp).comp scalarH1GradCLM
  let psiH1 : scalarH1Univ := (InnerProductSpace.toDual ℂ scalarH1Univ).symm L_psi
  have hpsi_riesz (y : scalarH1Univ) : ⟪psiH1, y⟫_ℂ = ⟪vLp, scalarH1GradCLM y⟫_ℂ :=
    congrArg (fun f : StrongDual ℂ scalarH1Univ ↦ f y)
      ((InnerProductSpace.toDual ℂ scalarH1Univ).apply_symm_apply L_psi)
  have hpsi_norm : ‖psiH1‖ ≤ ‖vLp‖ := by
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg vLp) fun y ↦ ?_
    change ‖⟪vLp, scalarH1GradCLM y⟫_ℂ‖ ≤ ‖vLp‖ * ‖y‖
    exact (norm_inner_le_norm vLp (scalarH1GradCLM y)).trans
      (mul_le_mul_of_nonneg_left (norm_scalarH1GradCLM_le y) (norm_nonneg vLp))
  -- Step 2: Solve (1 - Δ)v_s = v + curl w in H¹(ℝ³; ℂ³) by Riesz representation.
  let proj0Vec : vecH1Univ →L[ℂ] Lp Vec3C 2 (volume.restrict (univ : Set Euclid3)) :=
    (PiLp.proj 2 (fun _ : multiIndicesLe 3 1 ↦
      Lp Vec3C 2 (volume.restrict (univ : Set Euclid3))) idxZero).comp vecH1Univ.subtypeL
  let L_vs : vecH1Univ →L[ℂ] ℂ :=
    (innerSL ℂ vLp).comp proj0Vec + (innerSL ℂ wLp).comp vecH1CurlCLM
  let vsH1 : vecH1Univ := (InnerProductSpace.toDual ℂ vecH1Univ).symm L_vs
  have hvs_riesz (Y : vecH1Univ) :
      ⟪vsH1, Y⟫_ℂ = ⟪vLp, Y.1 idxZero⟫_ℂ + ⟪wLp, vecH1CurlCLM Y⟫_ℂ :=
    congrArg (fun f : StrongDual ℂ vecH1Univ ↦ f Y)
      ((InnerProductSpace.toDual ℂ vecH1Univ).apply_symm_apply L_vs)
  have hvs_norm : ‖vsH1‖ ≤ ‖vLp‖ + Real.sqrt 2 * ‖wLp‖ := by
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ ?_
    change ‖⟪vLp, Y.1 idxZero⟫_ℂ + ⟪wLp, vecH1CurlCLM Y⟫_ℂ‖ ≤
      (‖vLp‖ + Real.sqrt 2 * ‖wLp‖) * ‖Y‖
    have h0_le : ‖Y.1 idxZero‖ ≤ ‖Y‖ := PiLp.norm_apply_le Y.1 idxZero
    calc ‖⟪vLp, Y.1 idxZero⟫_ℂ + ⟪wLp, vecH1CurlCLM Y⟫_ℂ‖
      _ ≤ ‖⟪vLp, Y.1 idxZero⟫_ℂ‖ + ‖⟪wLp, vecH1CurlCLM Y⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖vLp‖ * ‖Y.1 idxZero‖ + ‖wLp‖ * ‖vecH1CurlCLM Y‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖vLp‖ * ‖Y‖ + ‖wLp‖ * (Real.sqrt 2 * ‖Y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left h0_le (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_vecH1CurlCLM_le Y) (norm_nonneg _))
      _ = (‖vLp‖ + Real.sqrt 2 * ‖wLp‖) * ‖Y‖ := by ring
  -- Step 3: Extract concrete representatives.
  let v_s : Euclid3 → Vec3C := (vsH1.1 idxZero : Euclid3 → Vec3C)
  let V_s : multiIndicesLe 3 1 → Euclid3 → Vec3C := fun α ↦ (vsH1.1 α : Euclid3 → Vec3C)
  let ψ : Euclid3 → ℂ := (psiH1.1 idxZero : Euclid3 → ℂ)
  let Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ := fun α ↦ (psiH1.1 α : Euclid3 → ℂ)
  let Dψ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ Ψ (idxUnit k) x
  have hDψ_lp : MemLp Dψ 2 (volume.restrict (univ : Set Euclid3)) :=
    (Lp.memLp (scalarH1GradCLM psiH1)).ae_eq (scalarH1GradCLM_ae psiH1)
  -- Step 4: Verify (1 - Δ)* orthogonality for d = v_s + Dψ - v.
  let d : Euclid3 → Vec3C := fun x ↦ v_s x + Dψ x - v x
  have hd_lp : MemLp d 2 (volume.restrict (univ : Set Euclid3)) :=
    ((Lp.memLp (vsH1.1 idxZero)).add hDψ_lp).sub hv
  have hd_orth : ∀ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn univ Φ →
      ∫ x in (univ : Set Euclid3), ⟪d x, Φ x - classicalLaplacianVec3C Φ x⟫_ℂ = 0 := by
    intro Φ hΦ
    let Θ : Euclid3 → Vec3C := fun x ↦ Φ x - classicalLaplacianVec3C Φ x
    have hΘ_test : IsSmoothCompactVec3TestOn univ Θ := fun j ↦
      isSmoothCompactComplexTestOn_sub (hΦ j)
        (isSmoothCompactComplexTestOn_classicalLaplacianC (hΦ j))
    have hΘ_lp : MemLp Θ 2 (volume.restrict (univ : Set Euclid3)) :=
      memLp_of_isSmoothCompactVec3TestOn hΘ_test
    have hsplit : (∫ x in (univ : Set Euclid3), ⟪d x, Θ x⟫_ℂ) =
        (∫ x in (univ : Set Euclid3), ⟪v_s x, Θ x⟫_ℂ) +
        (∫ x in (univ : Set Euclid3), ⟪Dψ x, Θ x⟫_ℂ) -
        (∫ x in (univ : Set Euclid3), ⟪v x, Θ x⟫_ℂ) := by
      have hi1 := integrable_inner_of_memLp (Lp.memLp (vsH1.1 idxZero)) hΘ_lp
      have hi2 := integrable_inner_of_memLp hDψ_lp hΘ_lp
      have hi3 := integrable_inner_of_memLp hv hΘ_lp
      have hi12 : IntegrableOn (fun x ↦ ⟪v_s x, Θ x⟫_ℂ + ⟪Dψ x, Θ x⟫_ℂ) univ volume := hi1.add hi2
      have hcongr : (fun x ↦ ⟪d x, Θ x⟫_ℂ) =
          fun x ↦ (⟪v_s x, Θ x⟫_ℂ + ⟪Dψ x, Θ x⟫_ℂ) - ⟪v x, Θ x⟫_ℂ := by
        ext x; simp [d, inner_sub_left, inner_add_left]
      rw [hcongr, integral_sub hi12 hi3, integral_add hi1 hi2]
    have hterm_vs : (∫ x in (univ : Set Euclid3), ⟪v_s x, Θ x⟫_ℂ) =
        (∫ x in (univ : Set Euclid3), ⟪v x, Φ x⟫_ℂ) +
        (∫ x in (univ : Set Euclid3), ⟪w x, classicalCurlVec3C Φ x⟫_ℂ) := by
      rw [integral_vecH1_one_sub_laplacian vsH1 hΦ, hvs_riesz (vecH1OfTest hΦ)]
      congr 1
      · rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hv.coeFn_toLp, vecH1OfTest_zero_ae hΦ] with x h1 h2; rw [h1, h2]
      · rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hw.coeFn_toLp, vecH1CurlCLM_vecH1OfTest_ae hΦ] with x h1 h2; rw [h1, h2]
    have hterm_Dψ : (∫ x in (univ : Set Euclid3), ⟪Dψ x, Θ x⟫_ℂ) =
        -∫ x in (univ : Set Euclid3), ⟪v x, classicalGradScalar3C (classicalDivVec3C Φ) x⟫_ℂ := by
      have hdiv_test := isSmoothCompactComplexTestOn_classicalDivVec3C hΦ
      rw [integral_scalarH1_grad_one_sub_laplacian psiH1 hΦ, hpsi_riesz (scalarH1OfTest hdiv_test)]
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hv.coeFn_toLp, scalarH1GradCLM_ae (scalarH1OfTest hdiv_test),
        scalarH1OfTest_unit_ae hdiv_test 0, scalarH1OfTest_unit_ae hdiv_test 1,
        scalarH1OfTest_unit_ae hdiv_test 2] with x h1 hg h0 h1' h2'
      rw [h1, hg]
      congr 1
      ext k; fin_cases k
      · simpa [classicalGradScalar3C_apply] using h0
      · simpa [classicalGradScalar3C_apply] using h1'
      · simpa [classicalGradScalar3C_apply] using h2'
    have hcurl_phi : (∫ x in (univ : Set Euclid3), ⟪w x, classicalCurlVec3C Φ x⟫_ℂ) =
        ∫ x in (univ : Set Euclid3), ⟪v x, classicalCurlVec3C (classicalCurlVec3C Φ) x⟫_ℂ :=
      (hcurl.2.2 (classicalCurlVec3C Φ) (isSmoothCompactVec3TestOn_classicalCurlVec3C hΦ)).symm
    have hi_Phi := integrable_inner_of_memLp hv (memLp_of_isSmoothCompactVec3TestOn hΦ)
    have hi_cc := integrable_inner_of_memLp hv
      (memLp_classicalCurlVec3C_of_isSmoothCompactVec3TestOn
        (isSmoothCompactVec3TestOn_classicalCurlVec3C hΦ))
    have hi_gd := integrable_inner_of_memLp hv
      (memLp_classicalGradScalar3C_of_isSmoothCompactComplexTestOn
        (isSmoothCompactComplexTestOn_classicalDivVec3C hΦ))
    have hi_add : IntegrableOn (fun x ↦
        ⟪v x, Φ x⟫_ℂ + ⟪v x, classicalCurlVec3C (classicalCurlVec3C Φ) x⟫_ℂ) univ volume :=
      hi_Phi.add hi_cc
    rw [hsplit, hterm_vs, hterm_Dψ, hcurl_phi, ← sub_eq_add_neg,
      ← integral_add hi_Phi hi_cc, ← integral_sub hi_add hi_gd, sub_eq_zero]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hbac := classicalCurl_classicalCurl_sub_classicalGrad_classicalDiv hΦ x
    have hΘx : Θ x = Φ x + (classicalCurlVec3C (classicalCurlVec3C Φ) x -
        classicalGradScalar3C (classicalDivVec3C Φ) x) := by
      rw [hbac]; simp [Θ, sub_eq_add_neg]
    rw [hΘx, inner_add_right, inner_sub_right]; ring
  -- Step 5: Conclude d = 0 a.e. and assemble the regular decomposition.
  have hd_zero : d =ᵐ[volume.restrict (univ : Set Euclid3)] 0 :=
    ae_zero_of_orthogonal_one_sub_laplacian_vec hd_lp hd_orth
  have hv_eq : v =ᵐ[volume.restrict (univ : Set Euclid3)] v_s + Dψ :=
    hd_zero.mono fun x hx ↦ (sub_eq_zero.mp hx).symm
  have hVs_jet : HasComplexSobolevJetVecOn univ 1 v_s V_s := by
    rw [hasComplexSobolevJetVecOn_iff]
    exact ⟨fun α j ↦ vsH1.2 α j, fun α ↦ Lp.memLp (vsH1.1 α), EventuallyEq.rfl⟩
  have hΨ_jet : HasComplexSobolevJetScalarOn univ 1 ψ Ψ := by
    rw [hasComplexSobolevJetScalarOn_iff]
    exact ⟨fun α ↦ ⟨psiH1.2 α, Lp.memLp (psiH1.1 α)⟩, EventuallyEq.rfl⟩
  have hDψ_grad : HasWeakGradScalarOn univ ψ Dψ := by
    rw [hasWeakGradScalarOn_iff]
    exact fun k ↦ psiH1.2 (idxUnit k)
  refine ⟨v_s, V_s, ψ, Ψ, Dψ, hv_eq, hVs_jet, hΨ_jet, hDψ_grad, ?_⟩
  rw [sobolevHmNormOn_eq_norm_piLp vsH1.1, sobolevHmNormOn_eq_norm_piLp psiH1.1,
    lpNorm_eq_norm_toLp hv, lpNorm_eq_norm_toLp hw]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hvs_le : ‖vsH1.1‖ ≤ ‖vLp‖ + Real.sqrt 2 * ‖wLp‖ := hvs_norm
  have hpsi_le : ‖psiH1.1‖ ≤ ‖vLp‖ := hpsi_norm
  nlinarith [norm_nonneg vLp, norm_nonneg wLp]

end WholeSpaceH1RegularDecomposition

end MeasureTheory
