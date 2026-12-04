module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P1.ModulatedHaar
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Archimedean Connes--Weil Principal Values and Continuity on Schwartz and Test Function Spaces

This module develops Connes' principal value on $\mathcal{S}(F_v)$ and the Connes--Weil principal
value on $\mathcal{D}(F_v^\times) = C_c^\infty(F_v^\times)$ at Archimedean local fields
($F_v = \mathbb{R}$ and $F_v = \mathbb{C}$), relative to any nontrivial unitary additive character.

For a real place $F_v = \mathbb{R}$ and parameter $a \in \mathbb{R}^\times$, the additive
character $\alpha_{\mathbb{R},a}(x) = e^{-2\pi i a x}$ has self-dual Haar measure
$\nu_{\mathbb{R},a} = \lvert a \rvert^{1/2}\,dx$ and Fourier transform
$$(\mathcal{F}_{\mathbb{R},a} f)(y) = \int_{\mathbb{R}} f(x)\,e^{-2\pi i a x y}\,
  d\nu_{\mathbb{R},a}(x) = \lvert a \rvert^{1/2} (\mathcal{F} f)(a y).$$
Given a radial logarithmic kernel $J(x) = c_1 \log \lvert x \rvert + c_0$ (canonically
$J_{\mathbb{R}}(x) = 2(\log \lvert x \rvert + \log(2\pi) + \gamma)$), the functional
$$C_{\alpha_{\mathbb{R},a}}(f) := -\int_{\mathbb{R}} J_{\mathbb{R}}(y)\,
  (\mathcal{F}_{\mathbb{R},a} f)(y)\,d\nu_{\mathbb{R},a}(y)$$
defines a continuous $\mathbb{C}$-linear functional on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
Replacing $a$ by $a u$ ($u \in \mathbb{R}^\times$) shifts $C_{\alpha_{\mathbb{R},a}}$ by
$2 \log \lvert u \rvert \cdot f(0)$; in particular, it is invariant under unit dilations
$\lvert u \rvert = 1$ ($u = \pm 1$). Composing with the continuous shift-and-weight map
$\mathcal{D}(\mathbb{R}^\times, \mathbb{C}) \to \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$f \mapsto (x \mapsto f(1 + x)\,\lvert 1 + x \rvert^{-1/2})$, yields the continuous
Connes--Weil principal value on $\mathcal{D}(\mathbb{R}^\times, \mathbb{C})$.

For a complex place $F_v = \mathbb{C}$ and parameter $a \in \mathbb{C}^\times$, the additive
character $\alpha_{\mathbb{C},a}(z) = e^{-4\pi i \mathrm{Re}(a z)}$ has self-dual measure
$\nu_{\mathbb{C},a} = 2 \lVert a \rVert\,d\mathrm{vol}_{\mathbb{C}}$ and Fourier transform
$$(\mathcal{F}_{\mathbb{C},a} f)(w) = 2 \lVert a \rVert (\mathcal{F} f)(2 \overline{a w}).$$
With radial logarithmic kernel $J(z) = c_1 \log(\lVert z \rVert^2) + c_0$ (canonically
$J_{\mathbb{C}}(z) = 2\pi (\log(\lVert z \rVert^2) + 2 \log(2\pi) + 2\gamma)$), the functional
$$C_{\alpha_{\mathbb{C},a}}(f) := -\int_{\mathbb{C}} J_{\mathbb{C}}(w)\,
  (\mathcal{F}_{\mathbb{C},a} f)(w)\,d\nu_{\mathbb{C},a}(w)$$
is a continuous $\mathbb{C}$-linear functional on $\mathcal{S}(\mathbb{C}, \mathbb{C})$, shifts
by $2\pi \log(\lVert u \rVert^2) \cdot f(0)$ under $a \mapsto a u$ (hence is invariant for
$\lVert u \rVert = 1$), and composes with the continuous shift-and-weight map
$f \mapsto (z \mapsto f(1 + z)\,\lVert 1 + z \rVert^{-1})$ to define the continuous Connes--Weil
principal value on $\mathcal{D}(\mathbb{C}^\times, \mathbb{C})$.

## Main declarations

* `HeckeAnalytic.realAddChar`, `HeckeAnalytic.realSelfDualMeasure`,
  `HeckeAnalytic.realFourierCLM`, `HeckeAnalytic.realLogKernel`,
  `HeckeAnalytic.realConnesKernel`, `HeckeAnalytic.realLogFunctionalCLM`,
  `HeckeAnalytic.realConnesPVCLM`, `HeckeAnalytic.realConnesPVCLM_mul`,
  `HeckeAnalytic.realConnesPVCLM_mul_unit`:
  real Fourier transform, logarithmic kernels, continuous Connes principal value on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$, character-change law, and $\{\pm 1\}$-invariance.
* `HeckeAnalytic.realUnitsOpen`, `HeckeAnalytic.realShiftWeightCLM`,
  `HeckeAnalytic.realConnesWeilPVCLM`, `HeckeAnalytic.realConnesWeilPVCLM_mul`,
  `HeckeAnalytic.realConnesWeilPVCLM_mul_unit`:
  continuous shift-and-weight map $\mathcal{D}(\mathbb{R}^\times, \mathbb{C}) \to
  \mathcal{S}(\mathbb{R}, \mathbb{C})$ and Connes--Weil principal value on
  $\mathcal{D}(\mathbb{R}^\times, \mathbb{C})$.
* `HeckeAnalytic.complexAddChar`, `HeckeAnalytic.complexSelfDualMeasure`,
  `HeckeAnalytic.complexFourierCLM`, `HeckeAnalytic.complexLogKernel`,
  `HeckeAnalytic.complexConnesKernel`, `HeckeAnalytic.complexLogFunctionalCLM`,
  `HeckeAnalytic.complexConnesPVCLM`, `HeckeAnalytic.complexConnesPVCLM_mul`,
  `HeckeAnalytic.complexConnesPVCLM_mul_unit`:
  complex Fourier transform, logarithmic kernels, continuous Connes principal value on
  $\mathcal{S}(\mathbb{C}, \mathbb{C})$, character-change law, and $S^1$-invariance.
* `HeckeAnalytic.complexUnitsOpen`, `HeckeAnalytic.complexShiftWeightCLM`,
  `HeckeAnalytic.complexConnesWeilPVCLM`, `HeckeAnalytic.complexConnesWeilPVCLM_mul`,
  `HeckeAnalytic.complexConnesWeilPVCLM_mul_unit`:
  continuous shift-and-weight map $\mathcal{D}(\mathbb{C}^\times, \mathbb{C}) \to
  \mathcal{S}(\mathbb{C}, \mathbb{C})$ and Connes--Weil principal value on
  $\mathcal{D}(\mathbb{C}^\times, \mathbb{C})$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform NNReal Real RealInnerProductSpace
open scoped SchwartzMap

namespace HeckeAnalytic

/-! ### Auxiliary Continuous Linear Equivalences and Weight Pullbacks -/

section AuxCLMs

/-- Continuous $\mathbb{R}$-linear equivalence on $\mathbb{R}$ given by multiplication by
$a \in \mathbb{R}^\times$. -/
noncomputable def realMulCLE (a : ℝˣ) : ℝ ≃L[ℝ] ℝ where
  toFun x := (a : ℝ) * x
  invFun x := ((a⁻¹ : ℝˣ) : ℝ) * x
  map_add' x y := mul_add (a : ℝ) x y
  map_smul' r x := by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
theorem realMulCLE_apply (a : ℝˣ) (x : ℝ) : realMulCLE a x = (a : ℝ) * x := rfl

@[simp]
theorem realMulCLE_symm_apply (a : ℝˣ) (x : ℝ) :
    (realMulCLE a).symm x = ((a⁻¹ : ℝˣ) : ℝ) * x := rfl

/-- Continuous $\mathbb{R}$-linear equivalence on $\mathbb{C}$ given by multiplication by
$a \in \mathbb{C}^\times$. -/
noncomputable def complexMulCLE (a : ℂˣ) : ℂ ≃L[ℝ] ℂ where
  toFun z := (a : ℂ) * z
  invFun z := ((a⁻¹ : ℂˣ) : ℂ) * z
  map_add' z w := mul_add (a : ℂ) z w
  map_smul' r z := by simp only [Complex.real_smul, RingHom.id_apply]; ring
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
theorem complexMulCLE_apply (a : ℂˣ) (z : ℂ) : complexMulCLE a z = (a : ℂ) * z := rfl

@[simp]
theorem complexMulCLE_symm_apply (a : ℂˣ) (z : ℂ) :
    (complexMulCLE a).symm z = ((a⁻¹ : ℂˣ) : ℂ) * z := rfl

/-- Continuous $\mathbb{R}$-linear equivalence on $\mathbb{C}$ given by
$w \mapsto 2 \overline{a w}$ for $a \in \mathbb{C}^\times$. -/
noncomputable def complexFourierArgCLE (a : ℂˣ) : ℂ ≃L[ℝ] ℂ :=
  ((complexMulCLE a).trans Complex.conjCLE).trans
    (complexMulCLE (Units.mk0 (2 : ℂ) two_ne_zero))

@[simp]
theorem complexFourierArgCLE_apply (a : ℂˣ) (w : ℂ) :
    complexFourierArgCLE a w = 2 * starRingEnd ℂ ((a : ℂ) * w) := rfl

/-- Unitary rotation $z \mapsto (a / \lVert a \rVert) z$ as a real linear isometry equivalence
of $\mathbb{C}$ for $a \in \mathbb{C}^\times$. -/
private noncomputable def complexUnitRot (a : ℂˣ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  let hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  let u : ℂ := (‖(a : ℂ)‖⁻¹ : ℝ) • (a : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hna), inv_mul_cancel₀ hna.ne']
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu_norm
  { toFun := fun z ↦ u * z
    invFun := fun z ↦ u⁻¹ * z
    map_add' := fun z w ↦ mul_add u z w
    map_smul' := fun r z ↦ by simp only [Complex.real_smul, RingHom.id_apply]; ring
    left_inv := fun z ↦ by simp [← mul_assoc, inv_mul_cancel₀ hu0]
    right_inv := fun z ↦ by simp [← mul_assoc, mul_inv_cancel₀ hu0]
    norm_map' := fun z ↦ by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu_norm, one_mul] }

private lemma complex_mul_eq_norm_smul_rot (a : ℂˣ) (z : ℂ) :
    (a : ℂ) * z = ‖(a : ℂ)‖ • complexUnitRot a z := by
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  change (a : ℂ) * z = ‖(a : ℂ)‖ • (((‖(a : ℂ)‖⁻¹ : ℝ) • (a : ℂ)) * z)
  simp only [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hna.ne', Complex.ofReal_one, one_mul]

/-- Change-of-variables formula for complex multiplication on Lebesgue measure:
$\int_{\mathbb{C}} g(a z)\,d\mathrm{vol}_{\mathbb{C}}(z) =
\lVert a \rVert^{-2} \int_{\mathbb{C}} g(w)\,d\mathrm{vol}_{\mathbb{C}}(w)$ for
$a \in \mathbb{C}^\times$. -/
theorem integral_comp_complex_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂˣ) (g : ℂ → E) :
    (∫ z : ℂ, g ((a : ℂ) * z)) = (‖(a : ℂ)‖ ^ 2)⁻¹ • ∫ w : ℂ, g w := by
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  have h1 : (∫ z : ℂ, g ((a : ℂ) * z)) = ∫ z : ℂ, g (‖(a : ℂ)‖ • complexUnitRot a z) :=
    integral_congr_ae (ae_of_all _ fun z ↦ congrArg g (complex_mul_eq_norm_smul_rot a z))
  have h2 : (∫ z : ℂ, g (‖(a : ℂ)‖ • complexUnitRot a z)) = ∫ w : ℂ, g (‖(a : ℂ)‖ • w) :=
    (complexUnitRot a).measurePreserving.integral_comp
      (complexUnitRot a).toHomeomorph.measurableEmbedding (fun w ↦ g (‖(a : ℂ)‖ • w))
  rw [h1, h2, Measure.integral_comp_smul, Complex.finrank_real_complex,
    abs_of_pos (inv_pos.mpr (pow_pos hna 2))]

private lemma integral_comp_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) :
    (∫ z : ℂ, g (starRingEnd ℂ z)) = ∫ z : ℂ, g z :=
  Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding g

/-- Integrability of `z ↦ g (a * z)` on `ℂ` is equivalent to integrability of `g` for
$a \in \mathbb{C}^\times$. -/
theorem integrable_comp_complex_mul_left_iff {E : Type*} [NormedAddCommGroup E]
    (a : ℂˣ) (g : ℂ → E) :
    Integrable (fun z : ℂ ↦ g ((a : ℂ) * z)) ↔ Integrable g := by
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  have hfactor :
      (fun z : ℂ ↦ g ((a : ℂ) * z)) = (fun w : ℂ ↦ g (‖(a : ℂ)‖ • w)) ∘ complexUnitRot a := by
    ext z; exact congrArg g (complex_mul_eq_norm_smul_rot a z)
  rw [hfactor, (complexUnitRot a).measurePreserving.integrable_comp_emb
    (complexUnitRot a).toHomeomorph.measurableEmbedding,
    integrable_comp_smul_iff volume g hna.ne']

/-- Given a compact subset $K$ of an open set $\Omega \subset E$ in a normed $\mathbb{R}$-vector
space, a smooth real weight $w$ on $\Omega$, and a shift $c \in E$, the map
$f \mapsto (x \mapsto w(x + c) \cdot f(x + c))$ is a continuous $\mathbb{C}$-linear map from
$\mathcal{D}_K^\infty(E, \mathbb{C})$ to $\mathcal{S}(E, \mathbb{C})$. -/
noncomputable def shiftWeightOnCompactCLM {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Opens E} {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (c : E) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    𝓓^{⊤}_{K}(E, ℂ) →L[ℂ] 𝓢(E, ℂ) := by
  let toFun : 𝓓^{⊤}_{K}(E, ℂ) → E → ℂ := fun f x ↦ (w (x + c) : ℂ) * f (x + c)
  have hsmooth : ∀ f : 𝓓^{⊤}_{K}(E, ℂ), ContDiff ℝ ∞ (toFun f) := by
    intro f
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x + c ∈ (K : Set E)
    · have hwAt : ContDiffAt ℝ ∞ w (x + c) := hw.contDiffAt (Ω.isOpen.mem_nhds (hK hx))
      have hwC : ContDiffAt ℝ ∞ (fun y : E ↦ (w (y + c) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (hwAt.comp x (contDiffAt_id.add contDiffAt_const))
      exact hwC.mul (f.contDiff.contDiffAt.comp x (contDiffAt_id.add contDiffAt_const))
    · have hopen : IsOpen ((fun y : E ↦ y + c) ⁻¹' (K : Set E)ᶜ) :=
        K.isCompact.isClosed.isOpen_compl.preimage (continuous_id.add continuous_const)
      have hev : toFun f =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        simp [toFun, f.zero_on_compl hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcs : ∀ f : 𝓓^{⊤}_{K}(E, ℂ), HasCompactSupport (toFun f) := by
    intro f
    have hsub : Function.support (toFun f) ⊆ (fun y : E ↦ y - c) '' (K : Set E) := by
      intro x hx
      have hfx : f (x + c) ≠ 0 := fun h0 ↦ hx (by simp [toFun, h0])
      have hmem : x + c ∈ (K : Set E) := by
        by_contra hnot; exact hfx (f.zero_on_compl hnot)
      exact ⟨x + c, hmem, by simp⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (K.isCompact.image (continuous_id.sub continuous_const)) hsub
  let P : 𝓓^{⊤}_{K}(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) :=
    { toFun := fun f ↦ (hcs f).toSchwartzMap (hsmooth f)
      map_add' := fun f g ↦ by
        ext x; simp [HasCompactSupport.toSchwartzMap_toFun, toFun, mul_add]
      map_smul' := fun a f ↦ by
        ext x; simp [HasCompactSupport.toSchwartzMap_toFun, toFun]; ring }
  refine ContinuousLinearMap.mk P ?_
  change Continuous P
  refine WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
    (schwartz_withSeminorms ℂ E ℂ) P (.of_real fun ⟨k, n⟩ ↦ ?_)
  obtain ⟨R, hR⟩ :=
    (K.isCompact.image (continuous_id.sub continuous_const)).isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max 0 R
  have hR'_nonneg : 0 ≤ R' := le_max_left _ _
  have hw_cont : ∀ j ≤ n, ContinuousOn (fun y : E ↦ ‖iteratedFDeriv ℝ j w y‖) (K : Set E) := by
    intro j _
    have hcont : ContinuousOn (fun y : E ↦ ‖iteratedFDerivWithin ℝ j w Ω y‖) (K : Set E) :=
      (hw.continuousOn_iteratedFDerivWithin (by simp) Ω.isOpen.uniqueDiffOn).norm.mono hK
    refine hcont.congr fun y hy ↦ ?_
    dsimp only
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Ω.isOpen.uniqueDiffOn
      ((hw.contDiffAt (Ω.isOpen.mem_nhds (hK hy))).of_le (by simp)) (hK hy)]
  have hsup_cont : ContinuousOn
      (fun y : E ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ ‖iteratedFDeriv ℝ j w y‖)) (K : Set E) :=
    ContinuousOn.finset_sup'_apply Finset.nonempty_range_add_one fun j hj ↦
      hw_cont j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  obtain ⟨M₀, hM₀⟩ := K.isCompact.exists_bound_of_continuousOn hsup_cont
  let M : ℝ := max 0 M₀
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hw_bound : ∀ j ≤ n, ∀ y ∈ (K : Set E), ‖iteratedFDeriv ℝ j w y‖ ≤ M := by
    intro j hj y hy
    have h1 : ‖iteratedFDeriv ℝ j w y‖ ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ ‖iteratedFDeriv ℝ i w y‖) :=
      Finset.le_sup' (fun i ↦ ‖iteratedFDeriv ℝ i w y‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have h2 : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ‖iteratedFDeriv ℝ i w y‖) ≤ M₀ := by
      have h0 : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ 0 w y‖ := norm_nonneg _
      have hnn : 0 ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ ‖iteratedFDeriv ℝ i w y‖) :=
        h0.trans (Finset.le_sup' (fun i ↦ ‖iteratedFDeriv ℝ i w y‖)
          (Finset.mem_range.mpr (Nat.succ_pos n)))
      simpa [Real.norm_of_nonneg hnn] using hM₀ y hy
    exact h1.trans (h2.trans (le_max_right _ _))
  refine ⟨Finset.Iic n, R' ^ k * 2 ^ n * M, fun f ↦ ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n (P f) (by positivity) fun x ↦ ?_
  have hcoe : (P f : E → ℂ) = toFun f := funext fun y ↦
    HasCompactSupport.toSchwartzMap_toFun (hcs f) (hsmooth f) y
  rw [hcoe]
  by_cases hx : x + c ∈ (K : Set E)
  · have hxR : ‖x‖ ≤ R' := by
      have hxmem : x ∈ (fun y : E ↦ y - c) '' (K : Set E) := ⟨x + c, hx, by simp⟩
      have hxle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxmem
      exact hxle.trans (le_max_right 0 R)
    have hshift_eq :
        iteratedFDeriv ℝ n (toFun f) x =
          iteratedFDeriv ℝ n (fun y : E ↦ (w y : ℂ) * f y) (x + c) := by
      simpa [toFun] using iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := fun y : E ↦ (w y : ℂ) * f y) n c x
    rw [hshift_eq]
    have hmemΩ : x + c ∈ (Ω : Set E) := hK hx
    have hwithin :
        iteratedFDeriv ℝ n (fun y : E ↦ (w y : ℂ) * f y) (x + c) =
          iteratedFDerivWithin ℝ n (fun y : E ↦ w y • f y) Ω (x + c) := by
      have heq : (fun y : E ↦ (w y : ℂ) * f y) = fun y : E ↦ w y • f y := by
        ext y; simp [Complex.real_smul]
      rw [heq]
      have hcd : ContDiffAt ℝ n (fun y : E ↦ w y • f y) (x + c) :=
        ((hw.contDiffAt (Ω.isOpen.mem_nhds hmemΩ)).of_le (by simp)).smul
          (f.contDiff.contDiffAt.of_le (by simp))
      exact (iteratedFDerivWithin_eq_iteratedFDeriv Ω.isOpen.uniqueDiffOn hcd hmemΩ).symm
    rw [hwithin]
    have hleib := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (N := (∞ : ℕ∞ω))
      hw f.contDiff.contDiffOn Ω.isOpen.uniqueDiffOn hmemΩ (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hderiv_le :
        ‖iteratedFDerivWithin ℝ n (fun y : E ↦ w y • f y) Ω (x + c)‖ ≤
          2 ^ n * M * ((Finset.Iic n).sup fun m ↦ N[ℂ]_{K, (⊤ : ℕ∞), m}) f := by
      calc ‖iteratedFDerivWithin ℝ n (fun y : E ↦ w y • f y) Ω (x + c)‖
        _ ≤ ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i w Ω (x + c)‖ *
                ‖iteratedFDerivWithin ℝ (n - i) (f : E → ℂ) Ω (x + c)‖ := hleib
        _ ≤ ∑ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * M *
                ((Finset.Iic n).sup fun m ↦ N[ℂ]_{K, (⊤ : ℕ∞), m}) f := by
            gcongr with i hi
            · have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [iteratedFDerivWithin_eq_iteratedFDeriv Ω.isOpen.uniqueDiffOn
                ((hw.contDiffAt (Ω.isOpen.mem_nhds hmemΩ)).of_le (by simp)) hmemΩ]
              exact hw_bound i hi_le (x + c) hx
            · have hni_le : n - i ≤ n := Nat.sub_le n i
              rw [iteratedFDerivWithin_eq_iteratedFDeriv Ω.isOpen.uniqueDiffOn
                (f.contDiff.contDiffAt.of_le (by simp)) hmemΩ]
              exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ
                (by simp : ((n - i : ℕ) : ℕ∞) ≤ ⊤)).trans
                (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr hni_le))
        _ = 2 ^ n * M * ((Finset.Iic n).sup fun m ↦ N[ℂ]_{K, (⊤ : ℕ∞), m}) f := by
            simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast; ring
    calc ‖x‖ ^ k * ‖iteratedFDerivWithin ℝ n (fun y : E ↦ w y • f y) Ω (x + c)‖
      _ ≤ R' ^ k * (2 ^ n * M * ((Finset.Iic n).sup fun m ↦ N[ℂ]_{K, (⊤ : ℕ∞), m}) f) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hxR k) hderiv_le (norm_nonneg _)
            (by positivity)
      _ = R' ^ k * 2 ^ n * M * ((Finset.Iic n).sup fun m ↦ N[ℂ]_{K, (⊤ : ℕ∞), m}) f := by ring
  · have hopen : IsOpen ((fun y : E ↦ y + c) ⁻¹' (K : Set E)ᶜ) :=
      K.isCompact.isClosed.isOpen_compl.preimage (continuous_id.add continuous_const)
    have hev : toFun f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [toFun, f.zero_on_compl hy]
    have hzero : iteratedFDeriv ℝ n (toFun f) x = 0 := by
      rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero]
      rfl
    rw [hzero, norm_zero, mul_zero]
    positivity

@[simp]
theorem shiftWeightOnCompactCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (c : E)
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) (f : 𝓓^{⊤}_{K}(E, ℂ)) (x : E) :
    shiftWeightOnCompactCLM hw c hK f x = (w (x + c) : ℂ) * f (x + c) := by
  simp only [shiftWeightOnCompactCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, HasCompactSupport.toSchwartzMap_toFun]

/-- Given a smooth real weight $w$ on an open set $\Omega \subset E$ and a shift $c \in E$, the
map $f \mapsto (x \mapsto w(x + c) \cdot f(x + c))$ is a continuous $\mathbb{C}$-linear map from
$\mathcal{D}(\Omega, \mathbb{C})$ to $\mathcal{S}(E, \mathbb{C})$. -/
noncomputable def shiftWeightCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (c : E) :
    𝓓(Ω, ℂ) →L[ℂ] 𝓢(E, ℂ) := by
  have hsmooth : ∀ f : 𝓓(Ω, ℂ), ContDiff ℝ ∞ (fun x : E ↦ (w (x + c) : ℂ) * f (x + c)) := by
    intro f
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x + c ∈ tsupport (f : E → ℂ)
    · have hwAt : ContDiffAt ℝ ∞ w (x + c) :=
        hw.contDiffAt (Ω.isOpen.mem_nhds (f.tsupport_subset hx))
      have hwC : ContDiffAt ℝ ∞ (fun y : E ↦ (w (y + c) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp x
          (hwAt.comp x (contDiffAt_id.add contDiffAt_const))
      exact hwC.mul (f.contDiff.contDiffAt.comp x (contDiffAt_id.add contDiffAt_const))
    · have hopen : IsOpen ((fun y : E ↦ y + c) ⁻¹' (tsupport (f : E → ℂ))ᶜ) :=
        (isClosed_tsupport _).isOpen_compl.preimage (continuous_id.add continuous_const)
      have hev : (fun y : E ↦ (w (y + c) : ℂ) * f (y + c)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcs : ∀ f : 𝓓(Ω, ℂ), HasCompactSupport (fun x : E ↦ (w (x + c) : ℂ) * f (x + c)) := by
    intro f
    have hsub : Function.support (fun x : E ↦ (w (x + c) : ℂ) * f (x + c)) ⊆
        (fun y : E ↦ y - c) '' tsupport f := by
      intro x hx
      have hfx : f (x + c) ≠ 0 := fun h0 ↦ hx (by simp [h0])
      exact ⟨x + c, subset_tsupport f hfx, by simp⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.image (continuous_id.sub continuous_const)) hsub
  refine TestFunction.limitCLM ℂ
    (fun f ↦ (hcs f).toSchwartzMap (hsmooth f))
    (fun K hK ↦ shiftWeightOnCompactCLM hw c hK)
    (fun K hK f ↦ ?_)
  ext x
  rw [shiftWeightOnCompactCLM_apply]
  rfl

@[simp]
theorem shiftWeightCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} {w : E → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (c : E)
    (f : 𝓓(Ω, ℂ)) (x : E) :
    shiftWeightCLM hw c f x = (w (x + c) : ℂ) * f (x + c) := rfl

end AuxCLMs

/-! ### Real Place ($\mathbb{R}$): Fourier Transform, Radial Log Kernels, and Principal Values -/

section RealPV

/-- Nontrivial unitary additive character $\alpha_{\mathbb{R},a}(x) = e^{-2\pi i a x}$ on
$\mathbb{R}$ parameterized by $a \in \mathbb{R}^\times$. -/
noncomputable def realAddChar (a : ℝˣ) : AddChar ℝ ℂ where
  toFun x := Complex.exp (↑(-2 * π * (a : ℝ) * x) * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

@[simp]
theorem realAddChar_apply (a : ℝˣ) (x : ℝ) :
    realAddChar a x = Complex.exp (↑(-2 * π * (a : ℝ) * x) * Complex.I) := rfl

/-- The self-dual additive Haar measure $\nu_{\mathbb{R},a} = \lvert a \rvert^{1/2}\,dx$ on
$\mathbb{R}$ relative to $\alpha_{\mathbb{R},a}$. -/
noncomputable def realSelfDualMeasure (a : ℝˣ) : Measure ℝ :=
  ENNReal.ofReal (Real.sqrt |(a : ℝ)|) • (volume : Measure ℝ)

/-- Continuous $\mathbb{C}$-linear Fourier transform
$(\mathcal{F}_{\mathbb{R},a} f)(y) = \lvert a \rvert^{1/2} (\mathcal{F} f)(a y)$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ relative to $\alpha_{\mathbb{R},a}$ and its self-dual
measure $\nu_{\mathbb{R},a}$. -/
noncomputable def realFourierCLM (a : ℝˣ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt |(a : ℝ)| : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realMulCLE a))).comp
    (SchwartzMap.fourierTransformCLM ℂ)

/-- Pointwise evaluation of `realFourierCLM`:
$(\mathcal{F}_{\mathbb{R},a} f)(y) = \lvert a \rvert^{1/2} (\mathcal{F} f)(a y)$. -/
@[simp]
theorem realFourierCLM_apply (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    realFourierCLM a f y = (Real.sqrt |(a : ℝ)| : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y) :=
  rfl

/-- Integral representation of `realFourierCLM` with respect to `realAddChar a` and
`realSelfDualMeasure a`. -/
theorem realFourierCLM_eq_integral (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    realFourierCLM a f y =
      ∫ x : ℝ, realAddChar a (x * y) * f x ∂(realSelfDualMeasure a) := by
  rw [realFourierCLM_apply, realSelfDualMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul,
    Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [realAddChar_apply, smul_eq_mul]
  congr 2; push_cast; ring

/-- Fourier inversion at the origin on $\mathbb{R}$ for any parameter $a \in \mathbb{R}^\times$:
$\int_{\mathbb{R}} (\mathcal{F}_{\mathbb{R},a} f)(y)\,d\nu_{\mathbb{R},a}(y) = f(0)$. -/
theorem integral_realFourierCLM_eq_apply_zero (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    ∫ y : ℝ, realFourierCLM a f y ∂(realSelfDualMeasure a) = f 0 := by
  have habs : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  rw [realSelfDualMeasure, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Complex.real_smul]
  have h1 : (∫ y : ℝ, realFourierCLM a f y) =
      (Real.sqrt |(a : ℝ)| : ℂ) * ∫ y : ℝ, (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y) := by
    simpa only [realFourierCLM_apply] using integral_const_mul (Real.sqrt |(a : ℝ)| : ℂ)
      (fun y : ℝ ↦ (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y))
  have hcomp := Measure.integral_comp_mul_left (fun z : ℝ ↦ (𝓕 (f : ℝ → ℂ)) z) (a : ℝ)
  rw [h1, hcomp, Complex.real_smul, abs_inv]
  have hinv : ∫ z : ℝ, (𝓕 (f : ℝ → ℂ)) z = f 0 := by
    have h := f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
    simpa [Real.fourierInv_eq, inner_zero_right] using congrFun h 0
  rw [hinv]
  have hsq :
      (Real.sqrt |(a : ℝ)| : ℂ) * ((Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ)) = 1 := by
    have hr : Real.sqrt |(a : ℝ)| * Real.sqrt |(a : ℝ)| * |(a : ℝ)|⁻¹ = 1 := by
      rw [Real.mul_self_sqrt habs.le, mul_inv_cancel₀ habs.ne']
    calc (Real.sqrt |(a : ℝ)| : ℂ) * ((Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ))
      _ = ((Real.sqrt |(a : ℝ)| * Real.sqrt |(a : ℝ)| * |(a : ℝ)|⁻¹ : ℝ) : ℂ) := by
            push_cast; ring
      _ = 1 := by rw [hr, Complex.ofReal_one]
  calc (Real.sqrt |(a : ℝ)| : ℂ) * ((Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)|⁻¹ : ℝ) * f 0))
    _ = ((Real.sqrt |(a : ℝ)| : ℂ) * ((Real.sqrt |(a : ℝ)| : ℂ) * ((|(a : ℝ)|⁻¹ : ℝ) : ℂ))) *
          f 0 := by ring
    _ = f 0 := by rw [hsq, one_mul]

/-- General radial logarithmic kernel $x \mapsto c_1 \log \lvert x \rvert + c_0$ on $\mathbb{R}$
(vanishing at $0$). -/
noncomputable def realLogKernel (c₁ c₀ : ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else c₁ * Real.log |x| + c₀

/-- Canonical real Connes--Weil logarithmic kernel
$J_{\mathbb{R}}(x) = 2(\log \lvert x \rvert + \log(2\pi) + \gamma)$ (for $x \ne 0$), where
$\gamma = \mathrm{Real.eulerMascheroniConstant}$. -/
noncomputable def realConnesKernel (x : ℝ) : ℝ :=
  realLogKernel 2 (2 * (Real.log (2 * π) + Real.eulerMascheroniConstant)) x

@[simp]
theorem realLogKernel_zero (c₁ c₀ : ℝ) : realLogKernel c₁ c₀ 0 = 0 := by
  simp [realLogKernel]

theorem realLogKernel_of_ne_zero (c₁ c₀ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    realLogKernel c₁ c₀ x = c₁ * Real.log |x| + c₀ := by
  simp [realLogKernel, hx]

/-- Scaling law for `realLogKernel`: for $u \in \mathbb{R}^\times$ and $x \ne 0$,
$J(u^{-1} x) = J(x) - c_1 \log \lvert u \rvert$. -/
theorem realLogKernel_inv_mul (c₁ c₀ : ℝ) (u : ℝˣ) {x : ℝ} (hx : x ≠ 0) :
    realLogKernel c₁ c₀ ((u : ℝ)⁻¹ * x) = realLogKernel c₁ c₀ x - c₁ * Real.log |(u : ℝ)| := by
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have hux : (u : ℝ)⁻¹ * x ≠ 0 := mul_ne_zero (inv_ne_zero hu) hx
  rw [realLogKernel_of_ne_zero c₁ c₀ hux, realLogKernel_of_ne_zero c₁ c₀ hx,
    abs_mul, abs_inv, Real.log_mul (inv_ne_zero (abs_ne_zero.mpr hu)) (abs_ne_zero.mpr hx),
    Real.log_inv]
  ring

/-- `realLogKernel c₁ c₀` is measurable on `ℝ`. -/
theorem measurable_realLogKernel (c₁ c₀ : ℝ) : Measurable (realLogKernel c₁ c₀) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.mul (Real.measurable_log.comp continuous_abs.measurable)).add
    measurable_const

/-- The weighted kernel
$\lvert \mathrm{realLogKernel}\ c_1\ c_0\ x \rvert \cdot (1 + \lvert x \rvert)^{-3}$
is integrable on $\mathbb{R}$. -/
theorem integrable_realLogKernel_mul_inv_cube (c₁ c₀ : ℝ) :
    Integrable (fun x : ℝ ↦ |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ))) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ))) volume :=
    ((continuous_abs.measurable.comp (measurable_realLogKernel c₁ c₀)).mul
      ((continuous_const.add continuous_abs).measurable.pow_const _)).aestronglyMeasurable
  have hs : MeasurableSet (Set.Icc (-1 : ℝ) 1) := measurableSet_Icc
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn (fun x : ℝ ↦ |Real.log x|) (Set.Icc (-1 : ℝ) 1) := by
      have hi : IntegrableOn Real.log (Set.Ioc (-1 : ℝ) 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
          intervalIntegral.intervalIntegrable_log'
      have hnorm : IntegrableOn (fun x : ℝ ↦ |Real.log x|) (Set.Ioc (-1 : ℝ) 1) := by
        simpa only [IntegrableOn, Real.norm_eq_abs] using hi.norm
      exact hnorm.congr_set_ae Ioc_ae_eq_Icc.symm
    have hdom : IntegrableOn (fun x : ℝ ↦ |c₁| * |Real.log x| + |c₀|) (Set.Icc (-1 : ℝ) 1) :=
      (hlog.const_mul |c₁|).add (integrableOn_const (by simp))
    refine hdom.mono' hmeas.restrict (ae_of_all _ fun x ↦ ?_)
    have hw_le : (1 + |x|) ^ (-(3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [abs_nonneg x]) (by norm_num))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    calc |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ))
      _ ≤ |realLogKernel c₁ c₀ x| * 1 := mul_le_mul_of_nonneg_left hw_le (abs_nonneg _)
      _ = |realLogKernel c₁ c₀ x| := mul_one _
      _ ≤ |c₁| * |Real.log x| + |c₀| := by
            by_cases hx : x = 0
            · simp only [hx, realLogKernel_zero, abs_zero]; positivity
            · rw [realLogKernel_of_ne_zero c₁ c₀ hx, Real.log_abs]
              exact (abs_add_le _ _).trans (by rw [abs_mul])
  · have hinv_sq : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
      simpa [Real.rpow_neg_one] using integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2)
        (by simp)
    have hdom : IntegrableOn (fun x : ℝ ↦ (|c₁| + |c₀|) * (1 + x ^ 2)⁻¹) (Set.Icc (-1 : ℝ) 1)ᶜ :=
      (hinv_sq.const_mul (|c₁| + |c₀|)).integrableOn
    refine hdom.mono' hmeas.restrict ((ae_restrict_mem hs.compl).mono fun x hx ↦ ?_)
    have hgt : 1 < |x| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact hgt
    have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hgt)
    have hlog_le : |Real.log (|x|)| ≤ 1 + |x| := by
      rw [abs_of_nonneg (Real.log_nonneg hgt.le)]
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans hgt)).trans (by linarith)
    have hker_le : |realLogKernel c₁ c₀ x| ≤ (|c₁| + |c₀|) * (1 + |x|) := by
      rw [realLogKernel_of_ne_zero c₁ c₀ hx0]
      calc |c₁ * Real.log (|x|) + c₀|
        _ ≤ |c₁| * |Real.log (|x|)| + |c₀| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |c₁| * (1 + |x|) + |c₀| * (1 + |x|) := by
              have h1 : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
              nlinarith [abs_nonneg c₁, abs_nonneg c₀]
        _ = (|c₁| + |c₀|) * (1 + |x|) := by ring
    have hpos : 0 < 1 + |x| := by positivity
    have hpow : (1 + |x|) * (1 + |x|) ^ (-(3 : ℝ)) = ((1 + |x|) ^ 2)⁻¹ := by
      have h3 : (-(3 : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_neg hpos.le, Real.rpow_natCast]
      field_simp
    have hsq_le : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))]
    calc |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ))
      _ ≤ ((|c₁| + |c₀|) * (1 + |x|)) * (1 + |x|) ^ (-(3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hker_le (Real.rpow_nonneg hpos.le _)
      _ = (|c₁| + |c₀|) * ((1 + |x|) ^ 2)⁻¹ := by rw [mul_assoc, hpow]
      _ ≤ (|c₁| + |c₀|) * (1 + x ^ 2)⁻¹ := by gcongr

/-- For every Schwartz function $g \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and every radial log
kernel `realLogKernel c₁ c₀`, the product $x \mapsto J(x) g(x)$ is integrable on $\mathbb{R}$. -/
theorem integrable_realLogKernel_mul_schwartz (c₁ c₀ : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ (realLogKernel c₁ c₀ x : ℂ) * g x) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (realLogKernel c₁ c₀ x : ℂ) * g x) volume :=
    ((Complex.measurable_ofReal.comp (measurable_realLogKernel c₁ c₀)).aestronglyMeasurable).mul
      g.continuous.aestronglyMeasurable
  set C := 2 ^ 3 * (Finset.Iic ((3, 0) : ℕ × ℕ)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
  have hdom := (integrable_realLogKernel_mul_inv_cube c₁ c₀).mul_const C
  refine hdom.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < 1 + |x| := by positivity
  have hg_le : ‖g x‖ ≤ (1 + |x|) ^ (-(3 : ℝ)) * C := by
    rw [Real.rpow_neg hpos.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hpos _)]
    have hpow : (1 + |x|) ^ (3 : ℝ) = (1 + ‖x‖) ^ (3 : ℕ) := by simp [Real.norm_eq_abs]
    rw [hpow]
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := ((3, 0) : ℕ × ℕ)) (k := 3) (n := 0) le_rfl le_rfl g x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |realLogKernel c₁ c₀ x| * ‖g x‖
    _ ≤ |realLogKernel c₁ c₀ x| * ((1 + |x|) ^ (-(3 : ℝ)) * C) :=
        mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
    _ = |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ)) * C := by ring

/-- Continuous $\mathbb{C}$-linear pairing
$g \mapsto \int_{\mathbb{R}} (c_1 \log \lvert x \rvert + c_0)\,g(x)\,dx$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def realLogFunctionalCLM (c₁ c₀ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun g : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, (realLogKernel c₁ c₀ x : ℂ) * g x)
    (fun f g ↦ by
      simpa only [add_apply, mul_add] using
        integral_add (integrable_realLogKernel_mul_schwartz c₁ c₀ f)
          (integrable_realLogKernel_mul_schwartz c₁ c₀ g))
    (fun a f ↦ by
      simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext x; ring)
    (by
      refine ⟨Finset.Iic ((3, 0) : ℕ × ℕ),
        2 ^ 3 * ∫ x : ℝ, |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ)),
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun g ↦ ?_⟩
      unfold schwartzSeminormFamily
      set S := (Finset.Iic ((3, 0) : ℕ × ℕ)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
      have hbound : ∀ x : ℝ,
          ‖(realLogKernel c₁ c₀ x : ℂ) * g x‖ ≤
            |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ)) * (2 ^ 3 * S) := by
        intro x
        have hpos : 0 < 1 + |x| := by positivity
        have hg_le : ‖g x‖ ≤ (1 + |x|) ^ (-(3 : ℝ)) * (2 ^ 3 * S) := by
          rw [Real.rpow_neg hpos.le, ← div_eq_inv_mul,
            le_div_iff₀' (Real.rpow_pos_of_pos hpos _)]
          have hpow : (1 + |x|) ^ (3 : ℝ) = (1 + ‖x‖) ^ (3 : ℕ) := by simp [Real.norm_eq_abs]
          rw [hpow]
          simpa [S] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
            (m := ((3, 0) : ℕ × ℕ)) (k := 3) (n := 0) le_rfl le_rfl g x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |realLogKernel c₁ c₀ x| * ‖g x‖
          _ ≤ |realLogKernel c₁ c₀ x| * ((1 + |x|) ^ (-(3 : ℝ)) * (2 ^ 3 * S)) :=
              mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
          _ = |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ)) * (2 ^ 3 * S) := by ring
      have hint_dom := (integrable_realLogKernel_mul_inv_cube c₁ c₀).mul_const (2 ^ 3 * S)
      calc ‖∫ x : ℝ, (realLogKernel c₁ c₀ x : ℂ) * g x‖
        _ ≤ ∫ x : ℝ, ‖(realLogKernel c₁ c₀ x : ℂ) * g x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ)) * (2 ^ 3 * S) :=
            integral_mono (integrable_realLogKernel_mul_schwartz c₁ c₀ g).norm hint_dom hbound
        _ = (2 ^ 3 * ∫ x : ℝ, |realLogKernel c₁ c₀ x| * (1 + |x|) ^ (-(3 : ℝ))) * S := by
            rw [integral_mul_const]; ring)

@[simp]
theorem realLogFunctionalCLM_apply (c₁ c₀ : ℝ) (g : 𝓢(ℝ, ℂ)) :
    realLogFunctionalCLM c₁ c₀ g = ∫ x : ℝ, (realLogKernel c₁ c₀ x : ℂ) * g x := rfl

/-- General real Connes principal value functional attached to radial logarithmic kernel
$J(x) = c_1 \log \lvert x \rvert + c_0$ and additive character parameter $a \in \mathbb{R}^\times$,
as a continuous $\mathbb{C}$-linear functional on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$$C_{\alpha_{\mathbb{R},a}}^{(c_1, c_0)}(f) := -\int_{\mathbb{R}} J(y)\,
  (\mathcal{F}_{\mathbb{R},a} f)(y)\,d\nu_{\mathbb{R},a}(y).$$ -/
noncomputable def realLogPVCLM (c₁ c₀ : ℝ) (a : ℝˣ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  (-(Real.sqrt |(a : ℝ)| : ℂ)) • ((realLogFunctionalCLM c₁ c₀).comp (realFourierCLM a))

/-- Canonical real Connes principal value on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ relative to
$\alpha_{\mathbb{R},a}$, using $J_{\mathbb{R}}(x) = 2(\log \lvert x \rvert + \log(2\pi) + \gamma)$,
packaged as a continuous $\mathbb{C}$-linear functional. -/
noncomputable def realConnesPVCLM (a : ℝˣ) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  realLogPVCLM 2 (2 * (Real.log (2 * π) + Real.eulerMascheroniConstant)) a

/-- Integral evaluation formula for `realLogPVCLM`. -/
theorem realLogPVCLM_apply (c₁ c₀ : ℝ) (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realLogPVCLM c₁ c₀ a f =
      -∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * realFourierCLM a f y ∂(realSelfDualMeasure a) := by
  simp only [realLogPVCLM, smul_apply, ContinuousLinearMap.comp_apply,
    realLogFunctionalCLM_apply, smul_eq_mul, realSelfDualMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Complex.real_smul]
  ring

/-- Integral evaluation formula for `realConnesPVCLM`. -/
theorem realConnesPVCLM_apply (a : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realConnesPVCLM a f =
      -∫ y : ℝ, (realConnesKernel y : ℂ) * realFourierCLM a f y ∂(realSelfDualMeasure a) :=
  realLogPVCLM_apply _ _ a f

/-- **Change of additive character on $\mathbb{R}$ (general log kernel):** replacing $a$ by
$a u$ ($u \in \mathbb{R}^\times$) shifts `realLogPVCLM c₁ c₀` by
$c_1 \log \lvert u \rvert \cdot f(0)$. -/
theorem realLogPVCLM_mul (c₁ c₀ : ℝ) (a u : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realLogPVCLM c₁ c₀ (a * u) f =
      (c₁ * Real.log |(u : ℝ)| : ℂ) * f 0 + realLogPVCLM c₁ c₀ a f := by
  have hu : (u : ℝ) ≠ 0 := u.ne_zero
  have habs_a : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
  have habs_u : 0 < |(u : ℝ)| := abs_pos.mpr hu
  set aa : ℝ := |(a : ℝ)|
  set uu : ℝ := |(u : ℝ)|
  rw [realLogPVCLM_apply, realLogPVCLM_apply]
  have h1 :
      ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * realFourierCLM (a * u) f y
        ∂(realSelfDualMeasure (a * u)) =
      ((aa * uu : ℝ) : ℂ) *
        ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * ((u : ℝ) * y)) := by
    rw [realSelfDualMeasure, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Complex.real_smul]
    simp only [realFourierCLM_apply, Units.val_mul, abs_mul]
    have hpull :
        ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) *
            ((Real.sqrt (aa * uu) : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * (u : ℝ) * y)) =
          (Real.sqrt (aa * uu) : ℂ) *
            ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * ((u : ℝ) * y)) := by
      rw [← integral_const_mul]
      congr 1; ext y; ring_nf
    rw [hpull, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg habs_a.le habs_u.le)]
  have h2 :
      ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * realFourierCLM a f y ∂(realSelfDualMeasure a) =
      (aa : ℂ) *
        ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y) := by
    rw [realSelfDualMeasure, integral_smul_measure, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Complex.real_smul]
    simp only [realFourierCLM_apply]
    have hpull :
        ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) *
            ((Real.sqrt aa : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y)) =
          (Real.sqrt aa : ℂ) *
            ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * y) := by
      rw [← integral_const_mul]
      congr 1; ext y; ring
    rw [hpull, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt habs_a.le]
  rw [h1, h2]
  have hchg :
      ∫ y : ℝ, (realLogKernel c₁ c₀ y : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * ((u : ℝ) * y)) =
        ((uu⁻¹ : ℝ) : ℂ) *
          ∫ z : ℝ, (realLogKernel c₁ c₀ ((u : ℝ)⁻¹ * z) : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun z : ℝ ↦ (realLogKernel c₁ c₀ ((u : ℝ)⁻¹ * z) : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z))
      (u : ℝ)
    simp only [Complex.real_smul, abs_inv] at hcomp
    rw [← hcomp]
    congr 1; ext y; rw [inv_mul_cancel_left₀ hu]
  rw [hchg]
  have hcancel : ((aa * uu : ℝ) : ℂ) * ((uu⁻¹ : ℝ) : ℂ) = (aa : ℂ) := by
    rw [← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ habs_u.ne', mul_one]
  rw [← mul_assoc, hcancel]
  have hae :
      (fun z : ℝ ↦ (realLogKernel c₁ c₀ ((u : ℝ)⁻¹ * z) : ℂ) *
          (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) =ᵐ[volume]
      (fun z : ℝ ↦
        (realLogKernel c₁ c₀ z : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z) -
          (c₁ * Real.log uu : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) := by
    have hne : ∀ᵐ z : ℝ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with z hz
    rw [realLogKernel_inv_mul c₁ c₀ u hz]
    push_cast; ring
  rw [integral_congr_ae hae]
  have hga : Integrable (fun z : ℝ ↦ (realLogKernel c₁ c₀ z : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) :=
    integrable_realLogKernel_mul_schwartz c₁ c₀
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realMulCLE a) (𝓕 f))
  have hfa : Integrable (fun z : ℝ ↦ (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (realMulCLE a) (𝓕 f)).integrable
  rw [integral_sub hga (hfa.const_mul _), integral_const_mul]
  have hinv_a : (aa : ℂ) * ∫ z : ℝ, (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z) = f 0 := by
    have hcomp := Measure.integral_comp_mul_left (fun z : ℝ ↦ (𝓕 (f : ℝ → ℂ)) z) (a : ℝ)
    rw [hcomp, Complex.real_smul, abs_inv]
    have hinv : ∫ z : ℝ, (𝓕 (f : ℝ → ℂ)) z = f 0 := by
      have h := f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
      simpa [Real.fourierInv_eq, inner_zero_right] using congrFun h 0
    rw [hinv, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ habs_a.ne', Complex.ofReal_one,
      one_mul]
  calc -((aa : ℂ) *
          ((∫ z : ℝ, (realLogKernel c₁ c₀ z : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) -
            (c₁ * Real.log uu : ℂ) * ∫ z : ℝ, (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)))
    _ = (c₁ * Real.log uu : ℂ) * ((aa : ℂ) * ∫ z : ℝ, (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) +
        -((aa : ℂ) * ∫ z : ℝ, (realLogKernel c₁ c₀ z : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) := by
          ring
    _ = (c₁ * Real.log uu : ℂ) * f 0 +
        -((aa : ℂ) * ∫ z : ℝ, (realLogKernel c₁ c₀ z : ℂ) * (𝓕 (f : ℝ → ℂ)) ((a : ℝ) * z)) := by
          rw [hinv_a]

/-- **Change of additive character for `realConnesPVCLM`:**
$C_{\alpha_{\mathbb{R}, a u}}(f) = 2 \log \lvert u \rvert \cdot f(0) +
C_{\alpha_{\mathbb{R}, a}}(f)$. -/
theorem realConnesPVCLM_mul (a u : ℝˣ) (f : 𝓢(ℝ, ℂ)) :
    realConnesPVCLM (a * u) f =
      ((2 : ℂ) * (Real.log |(u : ℝ)| : ℂ)) * f 0 + realConnesPVCLM a f := by
  simpa [realConnesPVCLM] using
    realLogPVCLM_mul 2 (2 * (Real.log (2 * π) + Real.eulerMascheroniConstant)) a u f

/-- **Unit-dilation invariance on $\mathbb{R}$:** replacing $\alpha_{\mathbb{R}, a}$ by
$x \mapsto \alpha_{\mathbb{R}, a}(u x)$ with $\lvert u \rvert = 1$ (i.e. $u = \pm 1$) leaves
`realConnesPVCLM` unchanged. -/
theorem realConnesPVCLM_mul_unit (a u : ℝˣ) (hu : |(u : ℝ)| = 1) (f : 𝓢(ℝ, ℂ)) :
    realConnesPVCLM (a * u) f = realConnesPVCLM a f := by
  rw [realConnesPVCLM_mul, hu, Real.log_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]

/-- The open subset $\mathbb{R}^\times = \{x \in \mathbb{R} : x \ne 0\} \subset \mathbb{R}$. -/
def realUnitsOpen : Opens ℝ :=
  ⟨{x : ℝ | x ≠ 0}, isOpen_ne⟩

@[simp]
theorem mem_realUnitsOpen {x : ℝ} : x ∈ realUnitsOpen ↔ x ≠ 0 := Iff.rfl

/-- Smoothness of the weight $x \mapsto \lvert x \rvert^{-1/2}$ on $\mathbb{R} \setminus \{0\}$. -/
theorem contDiffOn_real_abs_rpow_neg_half :
    ContDiffOn ℝ ∞ (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) realUnitsOpen := by
  intro x hx
  have hx0 : x ≠ 0 := hx
  exact ((contDiffAt_abs hx0).rpow_const_of_ne (abs_ne_zero.mpr hx0)).contDiffWithinAt

/-- Continuous $\mathbb{C}$-linear shift-and-weight map
$\mathcal{D}(\mathbb{R}^\times, \mathbb{C}) \to \mathcal{S}(\mathbb{R}, \mathbb{C})$ sending
$f \mapsto (x \mapsto f(1 + x)\,\lvert 1 + x \rvert^{-1/2})$. -/
noncomputable def realShiftWeightCLM : 𝓓(realUnitsOpen, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  shiftWeightCLM contDiffOn_real_abs_rpow_neg_half (1 : ℝ)

@[simp]
theorem realShiftWeightCLM_apply (f : 𝓓(realUnitsOpen, ℂ)) (x : ℝ) :
    realShiftWeightCLM f x = ((|1 + x| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (1 + x) := by
  rw [realShiftWeightCLM, shiftWeightCLM_apply, add_comm]

/-- Evaluation at $0$ of `realShiftWeightCLM f` equals $f(1)$. -/
theorem realShiftWeightCLM_apply_zero (f : 𝓓(realUnitsOpen, ℂ)) :
    realShiftWeightCLM f 0 = f 1 := by
  simp [realShiftWeightCLM_apply]

/-- Continuous $\mathbb{C}$-linear Connes--Weil principal value on
$\mathcal{D}(\mathbb{R}^\times, \mathbb{C})$ relative to $\alpha_{\mathbb{R}, a}$:
$$W_{\alpha_{\mathbb{R}, a}}(f) := C_{\alpha_{\mathbb{R}, a}}\bigl(
  x \mapsto f(1 + x)\,\lvert 1 + x \rvert^{-1/2}\bigr).$$ -/
noncomputable def realConnesWeilPVCLM (a : ℝˣ) : 𝓓(realUnitsOpen, ℂ) →L[ℂ] ℂ :=
  (realConnesPVCLM a).comp realShiftWeightCLM

@[simp]
theorem realConnesWeilPVCLM_apply (a : ℝˣ) (f : 𝓓(realUnitsOpen, ℂ)) :
    realConnesWeilPVCLM a f = realConnesPVCLM a (realShiftWeightCLM f) := rfl

/-- **Change of additive character for `realConnesWeilPVCLM`:**
$W_{\alpha_{\mathbb{R}, a u}}(f) = 2 \log \lvert u \rvert \cdot f(1) +
W_{\alpha_{\mathbb{R}, a}}(f)$. -/
theorem realConnesWeilPVCLM_mul (a u : ℝˣ) (f : 𝓓(realUnitsOpen, ℂ)) :
    realConnesWeilPVCLM (a * u) f =
      ((2 : ℂ) * (Real.log |(u : ℝ)| : ℂ)) * f 1 + realConnesWeilPVCLM a f := by
  rw [realConnesWeilPVCLM_apply, realConnesPVCLM_mul, realShiftWeightCLM_apply_zero]
  rfl

/-- **Unit-dilation invariance for `realConnesWeilPVCLM`:** for $\lvert u \rvert = 1$,
$W_{\alpha_{\mathbb{R}, a u}}(f) = W_{\alpha_{\mathbb{R}, a}}(f)$. -/
theorem realConnesWeilPVCLM_mul_unit (a u : ℝˣ) (hu : |(u : ℝ)| = 1)
    (f : 𝓓(realUnitsOpen, ℂ)) :
    realConnesWeilPVCLM (a * u) f = realConnesWeilPVCLM a f := by
  rw [realConnesWeilPVCLM_mul, hu, Real.log_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_add]

end RealPV

/-! ### Complex Place ($\mathbb{C}$): Fourier Transform, Radial Log Kernels, and Principal Values -/

section ComplexPV

/-- Nontrivial unitary additive character
$\alpha_{\mathbb{C}, a}(z) = e^{-4\pi i \mathrm{Re}(a z)}$ on $\mathbb{C}$ parameterized by
$a \in \mathbb{C}^\times$ (matching Tate's normalization $e^{-2\pi i (a z + \overline{a z})}$). -/
noncomputable def complexAddChar (a : ℂˣ) : AddChar ℂ ℂ where
  toFun z := Complex.exp (↑(-4 * π * ((a : ℂ) * z).re) * Complex.I)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by
    rw [← Complex.exp_add]
    congr 1; rw [mul_add, Complex.add_re]; push_cast; ring

@[simp]
theorem complexAddChar_apply (a : ℂˣ) (z : ℂ) :
    complexAddChar a z = Complex.exp (↑(-4 * π * ((a : ℂ) * z).re) * Complex.I) := rfl

/-- The self-dual additive Haar measure
$\nu_{\mathbb{C}, a} = \lvert a \rvert_{\mathbb{C}}^{1/2} \cdot \nu_{\mathbb{C}} =
2 \lVert a \rVert \cdot d\mathrm{vol}_{\mathbb{C}}$ on $\mathbb{C}$ relative to
$\alpha_{\mathbb{C}, a}$. -/
noncomputable def complexSelfDualMeasure (a : ℂˣ) : Measure ℂ :=
  ENNReal.ofReal (2 * ‖(a : ℂ)‖) • (volume : Measure ℂ)

/-- Continuous $\mathbb{C}$-linear Fourier transform
$(\mathcal{F}_{\mathbb{C}, a} f)(w) = 2 \lVert a \rVert (\mathcal{F} f)(2 \overline{a w})$ on
$\mathcal{S}(\mathbb{C}, \mathbb{C})$ relative to $\alpha_{\mathbb{C}, a}$ and its self-dual
measure $\nu_{\mathbb{C}, a}$. -/
noncomputable def complexFourierCLM (a : ℂˣ) : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (complexFourierArgCLE a))).comp
    (SchwartzMap.fourierTransformCLM ℂ)

@[simp]
theorem complexFourierCLM_apply (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourierCLM a f w =
      ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) * (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)) :=
  rfl

/-- Integral representation of `complexFourierCLM` with respect to `complexAddChar a` and
`complexSelfDualMeasure a`. -/
theorem complexFourierCLM_eq_integral (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourierCLM a f w =
      ∫ z : ℂ, complexAddChar a (z * w) * f z ∂(complexSelfDualMeasure a) := by
  rw [complexFourierCLM_apply, complexSelfDualMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [complexAddChar_apply, smul_eq_mul]
  have hinner : inner ℝ z (2 * starRingEnd ℂ ((a : ℂ) * w)) = 2 * ((a : ℂ) * (z * w)).re := by
    rw [Complex.inner]
    have hmul : (2 * starRingEnd ℂ ((a : ℂ) * w)) * starRingEnd ℂ z =
        starRingEnd ℂ (2 * ((a : ℂ) * (z * w))) := by
      simp only [map_mul, map_ofNat]; ring
    rw [hmul, Complex.conj_re]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [hinner]
  congr 2; push_cast; ring

/-- Fourier inversion at the origin on $\mathbb{C}$ for any parameter $a \in \mathbb{C}^\times$:
$\int_{\mathbb{C}} (\mathcal{F}_{\mathbb{C}, a} f)(w)\,d\nu_{\mathbb{C}, a}(w) = f(0)$. -/
theorem integral_complexFourierCLM_eq_apply_zero (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    ∫ w : ℂ, complexFourierCLM a f w ∂(complexSelfDualMeasure a) = f 0 := by
  have hna : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
  rw [complexSelfDualMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul]
  have h1 :
      (∫ w : ℂ, complexFourierCLM a f w) =
        ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
          ∫ w : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)) := by
    simpa only [complexFourierCLM_apply] using
      integral_const_mul ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ)
        (fun w : ℂ ↦ (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)))
  rw [h1]
  have hchg1 :
      ∫ w : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)) =
        ((‖(a : ℂ)‖ ^ 2)⁻¹ : ℝ) • ∫ u : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ u) :=
    integral_comp_complex_mul_left a (fun u ↦ (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ u))
  have hchg2 :
      ∫ u : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ u) =
        ∫ v : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * v) :=
    integral_comp_conj (fun v ↦ (𝓕 (f : ℂ → ℂ)) (2 * v))
  have hchg3 :
      ∫ v : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * v) =
        ((‖(2 : ℂ)‖ ^ 2)⁻¹ : ℝ) • ∫ z : ℂ, (𝓕 (f : ℂ → ℂ)) z :=
    integral_comp_complex_mul_left (Units.mk0 (2 : ℂ) two_ne_zero) (fun z ↦ (𝓕 (f : ℂ → ℂ)) z)
  have hinv : ∫ z : ℂ, (𝓕 (f : ℂ → ℂ)) z = f 0 := by
    have h := f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable
    simpa [Real.fourierInv_eq, inner_zero_right] using congrFun h 0
  rw [hchg1, hchg2, hchg3, hinv]
  simp only [Complex.real_smul, Complex.norm_ofNat]
  have hcancel :
      ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
        (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
          (((‖(a : ℂ)‖ ^ 2)⁻¹ : ℝ) * (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ))) = 1 := by
    have hr : (2 * ‖(a : ℂ)‖) * (2 * ‖(a : ℂ)‖) * (‖(a : ℂ)‖ ^ 2)⁻¹ * (2 ^ 2)⁻¹ = 1 := by
      field_simp [hna.ne']
    calc ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
          (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
            (((‖(a : ℂ)‖ ^ 2)⁻¹ : ℝ) * (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)))
      _ = (((2 * ‖(a : ℂ)‖) * (2 * ‖(a : ℂ)‖) * (‖(a : ℂ)‖ ^ 2)⁻¹ * (2 ^ 2)⁻¹ : ℝ) : ℂ) := by
            push_cast; ring
      _ = 1 := by rw [hr, Complex.ofReal_one]
  calc ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
        (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
          (((‖(a : ℂ)‖ ^ 2)⁻¹ : ℝ) * (((2 ^ 2 : ℝ)⁻¹ : ℝ) * f 0)))
    _ = (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
          (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
            (((‖(a : ℂ)‖ ^ 2)⁻¹ : ℝ) * (((2 ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)))) * f 0 := by ring
    _ = f 0 := by rw [hcancel, one_mul]

/-- General radial logarithmic kernel $z \mapsto c_1 \log(\lVert z \rVert^2) + c_0$ on $\mathbb{C}$
(vanishing at $0$), written in terms of the normalized complex modulus
$\lvert z \rvert_{\mathbb{C}} = \lVert z \rVert^2$. -/
noncomputable def complexLogKernel (c₁ c₀ : ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else c₁ * Real.log (‖z‖ ^ 2) + c₀

/-- Canonical complex Connes--Weil logarithmic kernel
$J_{\mathbb{C}}(z) = 2\pi (\log(\lVert z \rVert^2) + 2 \log(2\pi) + 2\gamma)$ (for $z \ne 0$). -/
noncomputable def complexConnesKernel (z : ℂ) : ℝ :=
  complexLogKernel (2 * π) (2 * π * (2 * Real.log (2 * π) + 2 * Real.eulerMascheroniConstant)) z

@[simp]
theorem complexLogKernel_zero (c₁ c₀ : ℝ) : complexLogKernel c₁ c₀ 0 = 0 := by
  simp [complexLogKernel]

theorem complexLogKernel_of_ne_zero (c₁ c₀ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    complexLogKernel c₁ c₀ z = c₁ * Real.log (‖z‖ ^ 2) + c₀ := by
  simp [complexLogKernel, hz]

/-- Scaling law for `complexLogKernel`: for $u \in \mathbb{C}^\times$ and $z \ne 0$,
$J(u^{-1} z) = J(z) - c_1 \log(\lVert u \rVert^2)$. -/
theorem complexLogKernel_inv_mul (c₁ c₀ : ℝ) (u : ℂˣ) {z : ℂ} (hz : z ≠ 0) :
    complexLogKernel c₁ c₀ ((u : ℂ)⁻¹ * z) =
      complexLogKernel c₁ c₀ z - c₁ * Real.log (‖(u : ℂ)‖ ^ 2) := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have huz : (u : ℂ)⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero hu) hz
  rw [complexLogKernel_of_ne_zero c₁ c₀ huz, complexLogKernel_of_ne_zero c₁ c₀ hz,
    norm_mul, norm_inv, mul_pow, inv_pow,
    Real.log_mul (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)),
    Real.log_inv]
  ring

/-- `complexLogKernel c₁ c₀` is measurable on `ℂ`. -/
theorem measurable_complexLogKernel (c₁ c₀ : ℝ) : Measurable (complexLogKernel c₁ c₀) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.mul (Real.measurable_log.comp (continuous_norm.pow 2).measurable)).add
    measurable_const

/-- The function $z \mapsto \lvert \log(\lVert z \rVert^2) \rvert$ is integrable on the closed
unit ball $\overline{B}(0, 1) \subset \mathbb{C}$. -/
private lemma integrableOn_abs_log_norm_sq_closedBall :
    IntegrableOn (fun z : ℂ ↦ |Real.log (‖z‖ ^ 2)|) (Metric.closedBall (0 : ℂ) 1) := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ |Real.log (‖z‖ ^ 2)|)
      (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
    (continuous_abs.measurable.comp
      (Real.measurable_log.comp (continuous_norm.pow 2).measurable)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hcast :
      ∫⁻ z in Metric.closedBall (0 : ℂ) 1, ‖|Real.log (‖z‖ ^ 2)|‖ₑ =
        ∫⁻ z : ℂ, (Metric.closedBall (0 : ℂ) 1).indicator
          (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|) z := by
    rw [← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    congr 1; ext z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        Real.eNorm_eq_ofReal (abs_nonneg _)]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  rw [hcast]
  have hvol := Complex.volume_preserving_equiv_real_prod.lintegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun q : ℝ × ℝ ↦ (Metric.closedBall (0 : ℂ) 1).indicator
      (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|)
      (Complex.equivRealProd.symm q))
  have hvol' :
      ∫⁻ z : ℂ, (Metric.closedBall (0 : ℂ) 1).indicator
          (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|) z =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          ((Metric.closedBall (0 : ℂ) 1).indicator
            (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|)
            (Complex.equivRealProd.symm (polarCoord.symm p))) := by
    have hvol_eq :
        ∫⁻ q : ℝ × ℝ, (Metric.closedBall (0 : ℂ) 1).indicator
            (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|)
            (Complex.equivRealProd.symm q) =
          ∫⁻ z : ℂ, (Metric.closedBall (0 : ℂ) 1).indicator
            (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|) z := by
      simpa [Complex.measurableEquivRealProd] using hvol.symm
    rw [← hvol_eq]
    exact (lintegral_comp_polarCoord_symm _).symm
  rw [hvol']
  have hnorm_polar : ∀ p : ℝ × ℝ, 0 < p.1 →
      ‖Complex.equivRealProd.symm (polarCoord.symm p)‖ = p.1 := by
    intro ⟨r, θ⟩ hr
    simp only [polarCoord_symm_apply, Complex.equivRealProd_symm_apply, Complex.norm_def,
      Complex.normSq_add_mul_I]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq, Real.sqrt_sq hr.le]
  have hle :
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          ((Metric.closedBall (0 : ℂ) 1).indicator
            (fun z : ℂ ↦ ENNReal.ofReal |Real.log (‖z‖ ^ 2)|)
            (Complex.equivRealProd.symm (polarCoord.symm p))) ≤
        ∫⁻ _ in (Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi), (2 : ℝ≥0∞) := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo)]
    refine lintegral_mono fun ⟨r, θ⟩ ↦ ?_
    by_cases htar : (r, θ) ∈ polarCoord.target
    · rw [Set.indicator_of_mem htar]
      have hr0 : 0 < r := htar.1
      by_cases hr1 : r ≤ 1
      · have hmem_ball : Complex.equivRealProd.symm (polarCoord.symm (r, θ)) ∈
            Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hnorm_polar (r, θ) hr0]
          exact hr1
        have hmem_rect : (r, θ) ∈ (Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioo (-Real.pi) Real.pi) :=
          ⟨⟨hr0, hr1⟩, htar.2⟩
        rw [Set.indicator_of_mem hmem_ball, Set.indicator_of_mem hmem_rect,
          hnorm_polar (r, θ) hr0, ← ENNReal.ofReal_mul hr0.le]
        have hbound : r * |Real.log (r ^ 2)| ≤ 2 := by
          rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos zero_lt_two,
            abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
          have hlog_inv : -Real.log r ≤ r⁻¹ := by
            rw [← Real.log_inv]
            exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)).trans (by linarith)
          calc r * (2 * -Real.log r)
            _ ≤ r * (2 * r⁻¹) := by gcongr
            _ = 2 := by field_simp [hr0.ne']
        exact (ENNReal.ofReal_le_ofReal hbound).trans (by norm_num)
      · have hnot_ball : Complex.equivRealProd.symm (polarCoord.symm (r, θ)) ∉
            Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hnorm_polar (r, θ) hr0]
          exact hr1
        rw [Set.indicator_of_notMem hnot_ball, mul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem htar]
      exact bot_le
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- The weighted kernel $\lvert \mathrm{complexLogKernel}\ c_1\ c_0\ z \rvert \cdot
(1 + \lVert z \rVert)^{-4}$ is integrable on $\mathbb{C}$. -/
theorem integrable_complexLogKernel_mul_inv_pow4 (c₁ c₀ : ℝ) :
    Integrable (fun z : ℂ ↦ |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ))) := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℂ ↦ |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ))) volume :=
    ((continuous_abs.measurable.comp (measurable_complexLogKernel c₁ c₀)).mul
      ((continuous_const.add continuous_norm).measurable.pow_const _)).aestronglyMeasurable
  set B := Metric.closedBall (0 : ℂ) 1
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  rw [← integrableOn_univ, ← Set.union_compl_self B]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun z : ℂ ↦ |c₁| * |Real.log (‖z‖ ^ 2)| + |c₀|) B :=
      (integrableOn_abs_log_norm_sq_closedBall.const_mul |c₁|).add
        (integrableOn_const (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne)
    refine hdom.mono' hmeas.restrict (ae_of_all _ fun z ↦ ?_)
    have hw_le : (1 + ‖z‖) ^ (-(4 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [norm_nonneg z]) (by norm_num))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))]
    calc |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ))
      _ ≤ |complexLogKernel c₁ c₀ z| * 1 := mul_le_mul_of_nonneg_left hw_le (abs_nonneg _)
      _ = |complexLogKernel c₁ c₀ z| := mul_one _
      _ ≤ |c₁| * |Real.log (‖z‖ ^ 2)| + |c₀| := by
            by_cases hz : z = 0
            · simp only [hz, complexLogKernel_zero, abs_zero]; positivity
            · rw [complexLogKernel_of_ne_zero c₁ c₀ hz]
              exact (abs_add_le _ _).trans (by rw [abs_mul])
  · have hbase : Integrable (fun z : ℂ ↦ (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) :=
      integrable_rpow_neg_one_add_norm_sq (E := ℂ) (r := 3)
        (by simp [Complex.finrank_real_complex]; norm_num)
    have hdom : IntegrableOn
        (fun z : ℂ ↦ (2 * |c₁| + |c₀|) * (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2)) Bᶜ :=
      (hbase.const_mul (2 * |c₁| + |c₀|)).integrableOn
    refine hdom.mono' hmeas.restrict ((ae_restrict_mem hB.compl).mono fun z hz ↦ ?_)
    have hgt : 1 < ‖z‖ := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
    have hlog_le : |Real.log (‖z‖ ^ 2)| ≤ 2 * (1 + ‖z‖) := by
      rw [Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos zero_lt_two,
        abs_of_nonneg (Real.log_nonneg hgt.le)]
      have hl : Real.log ‖z‖ ≤ ‖z‖ :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hgt)).trans (by linarith)
      linarith
    have hker_le : |complexLogKernel c₁ c₀ z| ≤ (2 * |c₁| + |c₀|) * (1 + ‖z‖) := by
      rw [complexLogKernel_of_ne_zero c₁ c₀ hz0]
      calc |c₁ * Real.log (‖z‖ ^ 2) + c₀|
        _ ≤ |c₁| * |Real.log (‖z‖ ^ 2)| + |c₀| := (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |c₁| * (2 * (1 + ‖z‖)) + |c₀| * (1 + ‖z‖) := by
              have h1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
              nlinarith [abs_nonneg c₁, abs_nonneg c₀]
        _ = (2 * |c₁| + |c₀|) * (1 + ‖z‖) := by ring
    have hpos : 0 < 1 + ‖z‖ := by positivity
    have hpow : (1 + ‖z‖) * (1 + ‖z‖) ^ (-(4 : ℝ)) = (1 + ‖z‖) ^ (-(3 : ℝ)) := by
      have h4 : (-(4 : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
      have h3 : (-(3 : ℝ)) = -((3 : ℕ) : ℝ) := by norm_num
      rw [h4, h3, Real.rpow_neg hpos.le, Real.rpow_neg hpos.le,
        Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hpos.ne']
    have hcomp : (1 + ‖z‖) ^ (-(3 : ℝ)) ≤ (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
      have hsq : 1 + ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
      have hrew : (1 + ‖z‖) ^ (-(3 : ℝ)) = ((1 + ‖z‖) ^ 2) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (1 + ‖z‖) 2, ← Real.rpow_mul hpos.le]
        congr 1; norm_num
      rw [hrew]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))]
    calc |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ))
      _ ≤ ((2 * |c₁| + |c₀|) * (1 + ‖z‖)) * (1 + ‖z‖) ^ (-(4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hker_le (Real.rpow_nonneg hpos.le _)
      _ = (2 * |c₁| + |c₀|) * (1 + ‖z‖) ^ (-(3 : ℝ)) := by rw [mul_assoc, hpow]
      _ ≤ (2 * |c₁| + |c₀|) * (1 + ‖z‖ ^ 2) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)

/-- For every Schwartz function $g \in \mathcal{S}(\mathbb{C}, \mathbb{C})$ and every radial log
kernel `complexLogKernel c₁ c₀`, the product $z \mapsto J(z) g(z)$ is integrable on $\mathbb{C}$. -/
theorem integrable_complexLogKernel_mul_schwartz (c₁ c₀ : ℝ) (g : 𝓢(ℂ, ℂ)) :
    Integrable (fun z : ℂ ↦ (complexLogKernel c₁ c₀ z : ℂ) * g z) := by
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ (complexLogKernel c₁ c₀ z : ℂ) * g z) volume :=
    ((Complex.measurable_ofReal.comp (measurable_complexLogKernel c₁ c₀)).aestronglyMeasurable).mul
      g.continuous.aestronglyMeasurable
  set C := 2 ^ 4 * (Finset.Iic ((4, 0) : ℕ × ℕ)).sup
    (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
  have hdom := (integrable_complexLogKernel_mul_inv_pow4 c₁ c₀).mul_const C
  refine hdom.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 < 1 + ‖z‖ := by positivity
  have hg_le : ‖g z‖ ≤ (1 + ‖z‖) ^ (-(4 : ℝ)) * C := by
    rw [Real.rpow_neg hpos.le, ← div_eq_inv_mul, le_div_iff₀' (Real.rpow_pos_of_pos hpos _)]
    have hpow : (1 + ‖z‖) ^ (4 : ℝ) = (1 + ‖z‖) ^ (4 : ℕ) := by norm_cast
    rw [hpow]
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := ((4, 0) : ℕ × ℕ)) (k := 4) (n := 0) le_rfl le_rfl g z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |complexLogKernel c₁ c₀ z| * ‖g z‖
    _ ≤ |complexLogKernel c₁ c₀ z| * ((1 + ‖z‖) ^ (-(4 : ℝ)) * C) :=
        mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
    _ = |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ)) * C := by ring

/-- Continuous $\mathbb{C}$-linear pairing
$g \mapsto \int_{\mathbb{C}} (c_1 \log(\lVert z \rVert^2) + c_0)\,g(z)\,
d\mathrm{vol}_{\mathbb{C}}(z)$ on $\mathcal{S}(\mathbb{C}, \mathbb{C})$. -/
noncomputable def complexLogFunctionalCLM (c₁ c₀ : ℝ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ) (σ := RingHom.id ℂ)
    (fun g : 𝓢(ℂ, ℂ) ↦ ∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) * g z)
    (fun f g ↦ by
      simpa only [add_apply, mul_add] using
        integral_add (integrable_complexLogKernel_mul_schwartz c₁ c₀ f)
          (integrable_complexLogKernel_mul_schwartz c₁ c₀ g))
    (fun a f ↦ by
      simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext z; ring)
    (by
      refine ⟨Finset.Iic ((4, 0) : ℕ × ℕ),
        2 ^ 4 * ∫ z : ℂ, |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ)),
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity), fun g ↦ ?_⟩
      unfold schwartzSeminormFamily
      set S := (Finset.Iic ((4, 0) : ℕ × ℕ)).sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) g
      have hbound : ∀ z : ℂ,
          ‖(complexLogKernel c₁ c₀ z : ℂ) * g z‖ ≤
            |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ)) * (2 ^ 4 * S) := by
        intro z
        have hpos : 0 < 1 + ‖z‖ := by positivity
        have hg_le : ‖g z‖ ≤ (1 + ‖z‖) ^ (-(4 : ℝ)) * (2 ^ 4 * S) := by
          rw [Real.rpow_neg hpos.le, ← div_eq_inv_mul,
            le_div_iff₀' (Real.rpow_pos_of_pos hpos _)]
          have hpow : (1 + ‖z‖) ^ (4 : ℝ) = (1 + ‖z‖) ^ (4 : ℕ) := by norm_cast
          rw [hpow]
          simpa [S] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
            (m := ((4, 0) : ℕ × ℕ)) (k := 4) (n := 0) le_rfl le_rfl g z
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |complexLogKernel c₁ c₀ z| * ‖g z‖
          _ ≤ |complexLogKernel c₁ c₀ z| * ((1 + ‖z‖) ^ (-(4 : ℝ)) * (2 ^ 4 * S)) :=
              mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
          _ = |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ)) * (2 ^ 4 * S) := by ring
      have hint_dom := (integrable_complexLogKernel_mul_inv_pow4 c₁ c₀).mul_const (2 ^ 4 * S)
      calc ‖∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) * g z‖
        _ ≤ ∫ z : ℂ, ‖(complexLogKernel c₁ c₀ z : ℂ) * g z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z : ℂ, |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ)) * (2 ^ 4 * S) :=
            integral_mono (integrable_complexLogKernel_mul_schwartz c₁ c₀ g).norm hint_dom hbound
        _ = (2 ^ 4 * ∫ z : ℂ, |complexLogKernel c₁ c₀ z| * (1 + ‖z‖) ^ (-(4 : ℝ))) * S := by
            rw [integral_mul_const]; ring)

@[simp]
theorem complexLogFunctionalCLM_apply (c₁ c₀ : ℝ) (g : 𝓢(ℂ, ℂ)) :
    complexLogFunctionalCLM c₁ c₀ g = ∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) * g z := rfl

/-- General complex Connes principal value functional attached to the radial logarithmic kernel
$J(z) = c_1 \log(\lVert z \rVert^2) + c_0$ and parameter $a \in \mathbb{C}^\times$, as a
continuous $\mathbb{C}$-linear functional on $\mathcal{S}(\mathbb{C}, \mathbb{C})$:
$$C_{\alpha_{\mathbb{C}, a}}^{(c_1, c_0)}(f) := -\int_{\mathbb{C}} J(w)\,
  (\mathcal{F}_{\mathbb{C}, a} f)(w)\,d\nu_{\mathbb{C}, a}(w).$$ -/
noncomputable def complexLogPVCLM (c₁ c₀ : ℝ) (a : ℂˣ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  (-((2 * ‖(a : ℂ)‖ : ℝ) : ℂ)) • ((complexLogFunctionalCLM c₁ c₀).comp (complexFourierCLM a))

/-- Canonical complex Connes principal value on $\mathcal{S}(\mathbb{C}, \mathbb{C})$ relative to
$\alpha_{\mathbb{C}, a}$, using
$J_{\mathbb{C}}(z) = 2\pi(\log(\lVert z \rVert^2) + 2\log(2\pi) + 2\gamma)$,
packaged as a continuous $\mathbb{C}$-linear functional. -/
noncomputable def complexConnesPVCLM (a : ℂˣ) : 𝓢(ℂ, ℂ) →L[ℂ] ℂ :=
  complexLogPVCLM (2 * π)
    (2 * π * (2 * Real.log (2 * π) + 2 * Real.eulerMascheroniConstant)) a

/-- Integral evaluation formula for `complexLogPVCLM`. -/
theorem complexLogPVCLM_apply (c₁ c₀ : ℝ) (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexLogPVCLM c₁ c₀ a f =
      -∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) * complexFourierCLM a f w
        ∂(complexSelfDualMeasure a) := by
  simp only [complexLogPVCLM, smul_apply, ContinuousLinearMap.comp_apply,
    complexLogFunctionalCLM_apply, smul_eq_mul, complexSelfDualMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ‖(a : ℂ)‖), Complex.real_smul]
  ring

/-- Integral evaluation formula for `complexConnesPVCLM`. -/
theorem complexConnesPVCLM_apply (a : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexConnesPVCLM a f =
      -∫ w : ℂ, (complexConnesKernel w : ℂ) * complexFourierCLM a f w
        ∂(complexSelfDualMeasure a) :=
  complexLogPVCLM_apply _ _ a f

/-- **Change of additive character on $\mathbb{C}$ (general log kernel):** replacing $a$ by
$a u$ ($u \in \mathbb{C}^\times$) shifts `complexLogPVCLM c₁ c₀` by
$c_1 \log(\lVert u \rVert^2) \cdot f(0)$. -/
theorem complexLogPVCLM_mul (c₁ c₀ : ℝ) (a u : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexLogPVCLM c₁ c₀ (a * u) f =
      (c₁ * Real.log (‖(u : ℂ)‖ ^ 2) : ℂ) * f 0 + complexLogPVCLM c₁ c₀ a f := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  have hnu : 0 < ‖(u : ℂ)‖ := norm_pos_iff.mpr hu
  rw [complexLogPVCLM_apply, complexLogPVCLM_apply]
  have h1 :
      ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) * complexFourierCLM (a * u) f w
        ∂(complexSelfDualMeasure (a * u)) =
      ((4 * ‖(a : ℂ)‖ ^ 2 * ‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
          (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * ((u : ℂ) * w))) := by
    rw [complexSelfDualMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    simp only [complexFourierCLM_apply, Units.val_mul, norm_mul]
    have hpull :
        ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
            (((2 * (‖(a : ℂ)‖ * ‖(u : ℂ)‖) : ℝ) : ℂ) *
              (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * (u : ℂ) * w))) =
          ((2 * (‖(a : ℂ)‖ * ‖(u : ℂ)‖) : ℝ) : ℂ) *
            ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
              (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * ((u : ℂ) * w))) := by
      rw [← integral_const_mul]
      congr 1; ext w; simp only [mul_assoc]; ring
    rw [hpull, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; ring
  have h2 :
      ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) * complexFourierCLM a f w
        ∂(complexSelfDualMeasure a) =
      ((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
          (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)) := by
    rw [complexSelfDualMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    simp only [complexFourierCLM_apply]
    have hpull :
        ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
            (((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
              (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w))) =
          ((2 * ‖(a : ℂ)‖ : ℝ) : ℂ) *
            ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
              (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * w)) := by
      rw [← integral_const_mul]
      congr 1; ext w; ring
    rw [hpull, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2; ring
  rw [h1, h2]
  have hchg :
      ∫ w : ℂ, (complexLogKernel c₁ c₀ w : ℂ) *
          (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * ((u : ℂ) * w))) =
        ((‖(u : ℂ)‖ ^ 2)⁻¹ : ℝ) *
          ∫ z : ℂ, (complexLogKernel c₁ c₀ ((u : ℂ)⁻¹ * z) : ℂ) *
            (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z)) := by
    have hcomp := integral_comp_complex_mul_left u
      (fun z : ℂ ↦ (complexLogKernel c₁ c₀ ((u : ℂ)⁻¹ * z) : ℂ) *
        (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z)))
    simp only [Complex.real_smul] at hcomp
    rw [← hcomp]
    congr 1; ext w; rw [inv_mul_cancel_left₀ hu]
  rw [hchg]
  have hcancel :
      ((4 * ‖(a : ℂ)‖ ^ 2 * ‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) * (((‖(u : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
        ((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnu.ne'), mul_one]
  rw [← mul_assoc, hcancel]
  have hae :
      (fun z : ℂ ↦ (complexLogKernel c₁ c₀ ((u : ℂ)⁻¹ * z) : ℂ) *
          (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) =ᵐ[volume]
      (fun z : ℂ ↦
        (complexLogKernel c₁ c₀ z : ℂ) *
            (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z)) -
          (c₁ * Real.log (‖(u : ℂ)‖ ^ 2) : ℂ) *
            (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) := by
    have hne : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with z hz
    rw [complexLogKernel_inv_mul c₁ c₀ u hz]
    push_cast; ring
  rw [integral_congr_ae hae]
  have hga : Integrable (fun z : ℂ ↦ (complexLogKernel c₁ c₀ z : ℂ) *
      (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) :=
    integrable_complexLogKernel_mul_schwartz c₁ c₀
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (complexFourierArgCLE a) (𝓕 f))
  have hfa : Integrable (fun z : ℂ ↦ (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (complexFourierArgCLE a) (𝓕 f)).integrable
  rw [integral_sub hga (hfa.const_mul _), integral_const_mul]
  have hinv_a :
      ((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        ∫ z : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z)) = f 0 := by
    have hinv := integral_complexFourierCLM_eq_apply_zero a f
    rw [complexSelfDualMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul] at hinv
    simp only [complexFourierCLM_apply] at hinv
    rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul] at hinv
    simpa only [show (2 * ‖(a : ℂ)‖) * (2 * ‖(a : ℂ)‖) = 4 * ‖(a : ℂ)‖ ^ 2 by ring] using hinv
  calc -(((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ((∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) *
              (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) -
            (c₁ * Real.log (‖(u : ℂ)‖ ^ 2) : ℂ) *
              ∫ z : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))))
    _ = (c₁ * Real.log (‖(u : ℂ)‖ ^ 2) : ℂ) *
          (((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
            ∫ z : ℂ, (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) +
        -(((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) *
            (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) := by ring
    _ = (c₁ * Real.log (‖(u : ℂ)‖ ^ 2) : ℂ) * f 0 +
        -(((4 * ‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) *
          ∫ z : ℂ, (complexLogKernel c₁ c₀ z : ℂ) *
            (𝓕 (f : ℂ → ℂ)) (2 * starRingEnd ℂ ((a : ℂ) * z))) := by
          rw [hinv_a]

/-- **Change of additive character for `complexConnesPVCLM`:**
$C_{\alpha_{\mathbb{C}, a u}}(f) = 2\pi \log(\lVert u \rVert^2) \cdot f(0) +
C_{\alpha_{\mathbb{C}, a}}(f)$. -/
theorem complexConnesPVCLM_mul (a u : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexConnesPVCLM (a * u) f =
      (((2 * π : ℝ) : ℂ) * (Real.log (‖(u : ℂ)‖ ^ 2) : ℂ)) * f 0 + complexConnesPVCLM a f := by
  have h := complexLogPVCLM_mul (2 * π)
    (2 * π * (2 * Real.log (2 * π) + 2 * Real.eulerMascheroniConstant)) a u f
  simpa [complexConnesPVCLM, Complex.ofReal_mul] using h

/-- **Unit-dilation invariance on $\mathbb{C}$:** replacing $\alpha_{\mathbb{C}, a}$ by
$z \mapsto \alpha_{\mathbb{C}, a}(u z)$ with $\lVert u \rVert = 1$ (i.e. $u \in S^1$) leaves
`complexConnesPVCLM` unchanged. -/
theorem complexConnesPVCLM_mul_unit (a u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1) (f : 𝓢(ℂ, ℂ)) :
    complexConnesPVCLM (a * u) f = complexConnesPVCLM a f := by
  rw [complexConnesPVCLM_mul, hu, one_pow, Real.log_one, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_add]

/-- The open subset $\mathbb{C}^\times = \{z \in \mathbb{C} : z \ne 0\} \subset \mathbb{C}$. -/
def complexUnitsOpen : Opens ℂ :=
  ⟨{z : ℂ | z ≠ 0}, isOpen_ne⟩

@[simp]
theorem mem_complexUnitsOpen {z : ℂ} : z ∈ complexUnitsOpen ↔ z ≠ 0 := Iff.rfl

/-- Smoothness of the weight $z \mapsto \lVert z \rVert^{-1} = \lvert z \rvert_{\mathbb{C}}^{-1/2}$
on $\mathbb{C} \setminus \{0\}$. -/
theorem contDiffOn_complex_norm_inv :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ ‖z‖⁻¹) complexUnitsOpen := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  exact ((contDiffAt_norm ℝ hz0).inv (norm_ne_zero_iff.mpr hz0)).contDiffWithinAt

/-- Continuous $\mathbb{C}$-linear shift-and-weight map
$\mathcal{D}(\mathbb{C}^\times, \mathbb{C}) \to \mathcal{S}(\mathbb{C}, \mathbb{C})$ sending
$f \mapsto (z \mapsto f(1 + z)\,\lvert 1 + z \rvert_{\mathbb{C}}^{-1/2} =
f(1 + z)\,\lVert 1 + z \rVert^{-1})$. -/
noncomputable def complexShiftWeightCLM : 𝓓(complexUnitsOpen, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  shiftWeightCLM contDiffOn_complex_norm_inv (1 : ℂ)

@[simp]
theorem complexShiftWeightCLM_apply (f : 𝓓(complexUnitsOpen, ℂ)) (z : ℂ) :
    complexShiftWeightCLM f z = ((‖1 + z‖⁻¹ : ℝ) : ℂ) * f (1 + z) := by
  rw [complexShiftWeightCLM, shiftWeightCLM_apply, add_comm]

/-- Evaluation at $0$ of `complexShiftWeightCLM f` equals $f(1)$. -/
theorem complexShiftWeightCLM_apply_zero (f : 𝓓(complexUnitsOpen, ℂ)) :
    complexShiftWeightCLM f 0 = f 1 := by
  simp [complexShiftWeightCLM_apply]

/-- Continuous $\mathbb{C}$-linear Connes--Weil principal value on
$\mathcal{D}(\mathbb{C}^\times, \mathbb{C})$ relative to $\alpha_{\mathbb{C}, a}$:
$$W_{\alpha_{\mathbb{C}, a}}(f) := C_{\alpha_{\mathbb{C}, a}}\bigl(
  z \mapsto f(1 + z)\,\lVert 1 + z \rVert^{-1}\bigr).$$ -/
noncomputable def complexConnesWeilPVCLM (a : ℂˣ) : 𝓓(complexUnitsOpen, ℂ) →L[ℂ] ℂ :=
  (complexConnesPVCLM a).comp complexShiftWeightCLM

@[simp]
theorem complexConnesWeilPVCLM_apply (a : ℂˣ) (f : 𝓓(complexUnitsOpen, ℂ)) :
    complexConnesWeilPVCLM a f = complexConnesPVCLM a (complexShiftWeightCLM f) := rfl

/-- **Change of additive character for `complexConnesWeilPVCLM`:**
$W_{\alpha_{\mathbb{C}, a u}}(f) = 2\pi \log(\lVert u \rVert^2) \cdot f(1) +
W_{\alpha_{\mathbb{C}, a}}(f)$. -/
theorem complexConnesWeilPVCLM_mul (a u : ℂˣ) (f : 𝓓(complexUnitsOpen, ℂ)) :
    complexConnesWeilPVCLM (a * u) f =
      (((2 * π : ℝ) : ℂ) * (Real.log (‖(u : ℂ)‖ ^ 2) : ℂ)) * f 1 + complexConnesWeilPVCLM a f := by
  rw [complexConnesWeilPVCLM_apply, complexConnesPVCLM_mul, complexShiftWeightCLM_apply_zero]
  rfl

/-- **Unit-dilation invariance for `complexConnesWeilPVCLM`:** for $\lVert u \rVert = 1$,
$W_{\alpha_{\mathbb{C}, a u}}(f) = W_{\alpha_{\mathbb{C}, a}}(f)$. -/
theorem complexConnesWeilPVCLM_mul_unit (a u : ℂˣ) (hu : ‖(u : ℂ)‖ = 1)
    (f : 𝓓(complexUnitsOpen, ℂ)) :
    complexConnesWeilPVCLM (a * u) f = complexConnesWeilPVCLM a f := by
  rw [complexConnesWeilPVCLM_mul, hu, one_pow, Real.log_one, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_add]

end ComplexPV

end HeckeAnalytic
