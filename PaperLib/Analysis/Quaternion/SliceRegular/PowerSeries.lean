module

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import PaperLib.Analysis.Quaternion.SliceRegular.StarProduct

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Global Slice Derivatives and Power-Series Expansions

Global slice derivatives (`Quaternion.sliceDeriv`, `Quaternion.iteratedSliceDeriv`), Maclaurin
coefficients (`Quaternion.sliceTaylorCoeff`), convergent power-series expansions on balls,
Cauchy-product and regular-conjugation coefficient formulas, and the slice quotient conjugation
map (`Quaternion.sliceQuotientMap`) for left slice-regular functions on quaternionic domains,
proved under standard Lean axioms.

## Main declarations

- `Quaternion.sliceDeriv`, `Quaternion.iteratedSliceDeriv`, `Quaternion.sliceTaylorCoeff`:
  global slice derivatives, iterated derivatives, and Maclaurin coefficients.
- `Quaternion.hasSum_sliceTaylorCoeff`, `Quaternion.tsum_sliceTaylorCoeff_eq`,
  `Quaternion.summable_norm_sliceTaylorCoeff_mul_pow`,
  `Quaternion.sliceTaylorCoeff_tsum_pow_mul_const`, `Quaternion.eqOn_of_sliceTaylorCoeff_eq`,
  `Quaternion.sliceTaylorCoeff_sliceMul`, `Quaternion.sliceTaylorCoeff_regularConj`,
  `Quaternion.sliceTaylorCoeff_sliceSymmetrize`:
  ball power-series convergence, uniqueness, and slice-algebra coefficient formulas.
- `Quaternion.sliceQuotientMap`, `Quaternion.sliceInv_eq_inv_comp_sliceQuotientMap`,
  `Quaternion.sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap`,
  `Quaternion.sliceQuotientMap_regularConj_comp`, `Quaternion.sliceQuotientMap_comp_regularConj`:
  slice quotient representation and involution on axially symmetric slice domains.
-/

public section

open Filter Topology Metric Set PaperLib.Quaternion
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Global slice derivative, iterated derivatives, and Maclaurin coefficients -/

section SliceDeriv

/-- Global left slice derivative $\partial_c f(q)$ of $f : \mathbb{H} \to \mathbb{H}$, defined on
real points along $\mathbf{i}$ and on non-real points along $\|\mathrm{Im}(q)\|^{-1}
\mathrm{Im}(q)$. -/
noncomputable def sliceDeriv (f : ℍ → ℍ) (q : ℍ) : ℍ := by
  classical
  exact if q.im = 0 then leftSliceDeriv f ⟨0, 1, 0, 0⟩ (q.re : ℂ)
    else leftSliceDeriv f (‖q.im‖⁻¹ • q.im) ⟨q.re, ‖q.im‖⟩

/-- Evaluation of `Quaternion.sliceDeriv` when `q.im = 0`. -/
theorem sliceDeriv_of_im_eq_zero {f : ℍ → ℍ} {q : ℍ} (hq : q.im = 0) :
    sliceDeriv f q = leftSliceDeriv f ⟨0, 1, 0, 0⟩ (q.re : ℂ) := by
  classical
  simp [sliceDeriv, hq]

/-- Evaluation of `Quaternion.sliceDeriv` when `q.im ≠ 0`. -/
theorem sliceDeriv_of_im_ne_zero {f : ℍ → ℍ} {q : ℍ} (hq : q.im ≠ 0) :
    sliceDeriv f q = leftSliceDeriv f (‖q.im‖⁻¹ • q.im) ⟨q.re, ‖q.im‖⟩ := by
  classical
  simp [sliceDeriv, hq]

/-- Along $\mathbb{R} \subseteq \mathbb{H}$, `Quaternion.sliceDeriv` evaluates along $\mathbf{i}$.
-/
@[simp, grind =]
theorem sliceDeriv_coe_real (f : ℍ → ℍ) (t : ℝ) :
    sliceDeriv f (t : ℍ) = leftSliceDeriv f ⟨0, 1, 0, 0⟩ (t : ℂ) := by
  rw [sliceDeriv_of_im_eq_zero (im_coe t), re_coe]

private lemma hasLeftSliceDerivAt_neg_star {f : ℍ → ℍ} {I : ℍ} {z : ℂ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I z b) : HasLeftSliceDerivAt f (-I) (star z) b := by
  rw [hasLeftSliceDerivAt_iff] at hf ⊢
  have hf' : HasFDerivAt (fun w : ℂ ↦ f (sliceEmbed I w)) (sliceRightMulCLM I b)
      (Complex.conjCLE (star z)) := by simpa [Complex.conjCLE_apply, star_star] using hf
  have hcomp := hf'.comp (star z) Complex.conjCLE.hasFDerivAt
  rw [show (fun w : ℂ ↦ f (sliceEmbed (-I) w)) = fun w : ℂ ↦ f (sliceEmbed I (star w)) from
      funext fun w ↦ by rw [sliceEmbed_neg_left],
    ← show (sliceRightMulCLM I b).comp Complex.conjCLE.toContinuousLinearMap =
      sliceRightMulCLM (-I) b by ext1 h; simp [sliceEmbed_neg_left]]
  exact hcomp

private lemma hasDerivAt_coe_real_of_hasLeftSliceDerivAt {f : ℍ → ℍ} {I : ℍ} {t : ℝ} {b : ℍ}
    (hf : HasLeftSliceDerivAt f I (t : ℂ) b) : HasDerivAt (fun x : ℝ ↦ f (x : ℍ)) b t := by
  rw [hasLeftSliceDerivAt_iff] at hf
  have hcomp : HasFDerivAt (fun x : ℝ ↦ f (sliceEmbed I (x : ℂ)))
      ((sliceRightMulCLM I b).comp Complex.ofRealCLM) t := hf.comp t Complex.ofRealCLM.hasFDerivAt
  rw [show (fun x : ℝ ↦ f (sliceEmbed I (x : ℂ))) = fun x : ℝ ↦ f (x : ℍ) from
    funext fun x ↦ by rw [sliceEmbed_coe_real]] at hcomp
  simpa [hasDerivAt_iff_hasFDerivAt, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using
    hcomp.hasDerivAt

/-- For left slice-regular $f$ on $U$, `Quaternion.sliceDeriv f` agrees with
`Quaternion.leftSliceDeriv f I` along every slice $I \in \mathbb{S}$. -/
theorem sliceDeriv_sliceEmbed {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I : ℍ} (hI : I ∈ imaginaryUnitSphere) {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceDeriv f (sliceEmbed I z) = leftSliceDeriv f I z := by
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · have him : (sliceEmbed I z).im ≠ 0 := by
      rw [im_sliceEmbed hI]; exact smul_ne_zero hlt.ne (ne_zero_of_mem_imaginaryUnitSphere hI)
    rw [sliceDeriv_of_im_ne_zero him, re_sliceEmbed hI, im_sliceEmbed hI, norm_smul, hI.2,
      mul_one, Real.norm_eq_abs, abs_of_neg hlt,
      show (-z.im)⁻¹ • (z.im • I) = -I by
        rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne, neg_one_smul],
      show (⟨z.re, -z.im⟩ : ℂ) = star z from Complex.ext rfl rfl]
    exact (hasLeftSliceDerivAt_neg_star (hf.hasLeftSliceDerivAt hI hz)).leftSliceDeriv_eq
  · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [heq])
    have htU : (z.re : ℍ) ∈ U := by
      rw [mem_slicePreimage_iff, hz_eq, sliceEmbed_coe_real] at hz; exact hz
    rw [hz_eq, sliceEmbed_coe_real, sliceDeriv_coe_real]
    exact (hasDerivAt_coe_real_of_hasLeftSliceDerivAt
      (hf.hasLeftSliceDerivAt imI_mem_imaginaryUnitSphere
        (by rw [mem_slicePreimage_iff, sliceEmbed_coe_real]; exact htU))).unique
      (hasDerivAt_coe_real_of_hasLeftSliceDerivAt (hf.hasLeftSliceDerivAt hI (by rwa [← hz_eq])))
  · have him : (sliceEmbed I z).im ≠ 0 := by
      rw [im_sliceEmbed hI]; exact smul_ne_zero hgt.ne' (ne_zero_of_mem_imaginaryUnitSphere hI)
    rw [sliceDeriv_of_im_ne_zero him, re_sliceEmbed hI, im_sliceEmbed hI, norm_smul, hI.2,
      mul_one, Real.norm_eq_abs, abs_of_pos hgt, smul_smul, inv_mul_cancel₀ hgt.ne', one_smul]

/-- Along $\mathbb{R}$, `Quaternion.sliceDeriv f` equals the real derivative of $x \mapsto f(x)$.
-/
theorem sliceDeriv_coe_real_eq_deriv {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {t : ℝ} (ht : (t : ℍ) ∈ U) : sliceDeriv f (t : ℍ) = deriv (fun x : ℝ ↦ f (x : ℍ)) t := by
  rw [sliceDeriv_coe_real]
  exact (hasDerivAt_coe_real_of_hasLeftSliceDerivAt
    (hf.hasLeftSliceDerivAt imI_mem_imaginaryUnitSphere
      (by rw [mem_slicePreimage_iff, sliceEmbed_coe_real]; exact ht))).deriv.symm

/-- First orthogonal splitting component of `Quaternion.sliceDeriv f`. -/
theorem sliceSplitFst_sliceDeriv {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceSplitFst (sliceDeriv f) hI hJ hIJ z = deriv (sliceSplitFst f hI hJ hIJ) z := by
  have h1 := sliceDeriv_sliceEmbed hf hI hz
  rw [leftSliceDeriv_eq_sliceSplitFst_snd hI hJ hIJ (hf hI hz),
    ← sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd (sliceDeriv f) hI hJ hIJ z] at h1
  exact ((sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp h1).1

/-- Second orthogonal splitting component of `Quaternion.sliceDeriv f`. -/
theorem sliceSplitSnd_sliceDeriv {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {I J : ℍ} (hI : I ∈ imaginaryUnitSphere) (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0)
    {z : ℂ} (hz : z ∈ slicePreimage I U) :
    sliceSplitSnd (sliceDeriv f) hI hJ hIJ z = deriv (sliceSplitSnd f hI hJ hIJ) z := by
  have h1 := sliceDeriv_sliceEmbed hf hI hz
  rw [leftSliceDeriv_eq_sliceSplitFst_snd hI hJ hIJ (hf hI hz),
    ← sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd (sliceDeriv f) hI hJ hIJ z] at h1
  exact ((sliceEmbed_add_mul_eq_iff hI hJ hIJ).mp h1).2

/-- The global slice derivative of a left slice-regular function on an open set is left slice
regular. -/
theorem IsLeftSliceRegularOn.sliceDeriv {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) : IsLeftSliceRegularOn (Quaternion.sliceDeriv f) U := by
  intro I hI
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  have hV : IsOpen (slicePreimage I U) := isOpen_slicePreimage I hU
  obtain ⟨hF, hG⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    f hI hJ hIJ hV).mp (hf hI)
  exact (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    (Quaternion.sliceDeriv f) hI hJ hIJ hV).mpr
    ⟨(hF.deriv hV).congr fun z hz ↦ sliceSplitFst_sliceDeriv hf hI hJ hIJ hz,
     (hG.deriv hV).congr fun z hz ↦ sliceSplitSnd_sliceDeriv hf hI hJ hIJ hz⟩

/-- Functions agreeing on an open set $U$ have equal global slice derivatives on $U$. -/
theorem sliceDeriv_congr {U : Set ℍ} (hU : IsOpen U) {f g : ℍ → ℍ} (hfg : EqOn f g U) :
    EqOn (sliceDeriv f) (sliceDeriv g) U := by
  intro q hq
  have hleft : ∀ K z, sliceEmbed K z = q → leftSliceDeriv f K z = leftSliceDeriv g K z := by
    intro K z hz
    have hev : (fun w : ℂ ↦ f (sliceEmbed K w)) =ᶠ[𝓝 z] fun w : ℂ ↦ g (sliceEmbed K w) :=
      eventually_of_mem ((isOpen_slicePreimage K hU).mem_nhds
        (by rwa [mem_slicePreimage_iff, hz])) fun _ hw ↦ hfg hw
    rw [leftSliceDeriv_def, leftSliceDeriv_def, hev.fderiv_eq]
  by_cases him : q.im = 0
  · rw [sliceDeriv_of_im_eq_zero him, sliceDeriv_of_im_eq_zero him]
    exact hleft ⟨0, 1, 0, 0⟩ (q.re : ℂ) (by simpa [sliceEmbed_coe_real, him] using re_add_im q)
  · rw [sliceDeriv_of_im_ne_zero him, sliceDeriv_of_im_ne_zero him]
    refine hleft (‖q.im‖⁻¹ • q.im) ⟨q.re, ‖q.im‖⟩ ?_
    rw [sliceEmbed_def, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr him).ne', one_smul, re_add_im]

private lemma sliceDeriv_eq_of_hasLeftSliceDerivAt {U : Set ℍ} {f : ℍ → ℍ} {q b : ℍ}
    (hf : IsLeftSliceRegularOn f U) (hq : q ∈ U)
    (hb : ∀ (I : ℍ), I ∈ imaginaryUnitSphere → ∀ (z : ℂ), z ∈ slicePreimage I U →
      sliceEmbed I z = q → HasLeftSliceDerivAt f I z b) : sliceDeriv f q = b := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ slicePreimage I U := by rwa [mem_slicePreimage_iff, hIq]
  rw [← hIq, sliceDeriv_sliceEmbed hf hI hz]
  exact (hb I hI _ hz hIq).leftSliceDeriv_eq

/-- The slice derivative of a constant function is zero. -/
@[simp] theorem sliceDeriv_const (c q : ℍ) : sliceDeriv (fun _ : ℍ ↦ c) q = 0 :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (isLeftSliceRegularOn_const c Set.univ) (mem_univ q)
    fun I _ z _ _ ↦ hasLeftSliceDerivAt_const c I z

/-- The slice derivative of the identity function is $1$. -/
@[simp, grind =] theorem sliceDeriv_id (q : ℍ) : sliceDeriv (fun p : ℍ ↦ p) q = 1 :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (isLeftSliceRegularOn_id Set.univ) (mem_univ q)
    fun I _ z _ _ ↦ hasLeftSliceDerivAt_id I z

/-- The slice derivative of $q \mapsto q^n$ is $n \cdot q^{n - 1}$. -/
theorem sliceDeriv_pow (n : ℕ) (q : ℍ) :
    sliceDeriv (fun p : ℍ ↦ p ^ n) q = (n : ℝ) • q ^ (n - 1) :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (isLeftSliceRegularOn_pow n Set.univ) (mem_univ q)
    fun _ hI z _ hIq ↦ hIq ▸ hasLeftSliceDerivAt_pow hI n z

/-- Additivity of `Quaternion.sliceDeriv` on left slice-regular functions. -/
theorem sliceDeriv_add {U : Set ℍ} {f g : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hg : IsLeftSliceRegularOn g U) {q : ℍ} (hq : q ∈ U) :
    sliceDeriv (fun p ↦ f p + g p) q = sliceDeriv f q + sliceDeriv g q :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (hf.add hg) hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz, sliceDeriv_sliceEmbed hg hI hz]
    exact (hf.hasLeftSliceDerivAt hI hz).add (hg.hasLeftSliceDerivAt hI hz)

/-- Subtraction rule for `Quaternion.sliceDeriv`. -/
theorem sliceDeriv_sub {U : Set ℍ} {f g : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (hg : IsLeftSliceRegularOn g U) {q : ℍ} (hq : q ∈ U) :
    sliceDeriv (fun p ↦ f p - g p) q = sliceDeriv f q - sliceDeriv g q :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (hf.sub hg) hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz, sliceDeriv_sliceEmbed hg hI hz]
    exact (hf.hasLeftSliceDerivAt hI hz).sub (hg.hasLeftSliceDerivAt hI hz)

/-- Negation rule for `Quaternion.sliceDeriv`. -/
theorem sliceDeriv_neg {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : sliceDeriv (fun p ↦ -f p) q = -sliceDeriv f q :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt hf.neg hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz]; exact (hf.hasLeftSliceDerivAt hI hz).neg

/-- Real scalar multiplication rule for `Quaternion.sliceDeriv`. -/
theorem sliceDeriv_real_smul {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (r : ℝ) {q : ℍ} (hq : q ∈ U) : sliceDeriv (fun p ↦ r • f p) q = r • sliceDeriv f q :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (hf.real_smul r) hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz]; exact (hf.hasLeftSliceDerivAt hI hz).real_smul r

/-- Right-constant multiplication rule for `Quaternion.sliceDeriv`. -/
theorem sliceDeriv_mul_const {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    (c : ℍ) {q : ℍ} (hq : q ∈ U) : sliceDeriv (fun p ↦ f p * c) q = sliceDeriv f q * c :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (hf.mul_const c) hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz]; exact (hf.hasLeftSliceDerivAt hI hz).mul_const c

/-- Leibniz rule for left multiplication by the identity map $q \mapsto q f(q)$. -/
theorem HasLeftSliceDerivAt.id_mul {f : ℍ → ℍ} {I : ℍ} (hI : I ∈ imaginaryUnitSphere)
    {z : ℂ} {b : ℍ} (hf : HasLeftSliceDerivAt f I z b) :
    HasLeftSliceDerivAt (fun q : ℍ ↦ q * f q) I z (f (sliceEmbed I z) + sliceEmbed I z * b) := by
  rw [hasLeftSliceDerivAt_iff] at hf ⊢
  have hid : HasFDerivAt (fun w : ℂ ↦ sliceEmbed I w) (sliceEmbedCLM I) z := by
    rw [show (fun w : ℂ ↦ sliceEmbed I w) = ⇑(sliceEmbedCLM I) from
      funext fun w ↦ (sliceEmbedCLM_apply I w).symm]
    exact (sliceEmbedCLM I).hasFDerivAt
  have hmul := ((ContinuousLinearMap.mul ℝ ℍ).isBoundedBilinearMap.hasFDerivAt
    (sliceEmbed I z, f (sliceEmbed I z))).comp z (hid.prodMk hf)
  rw [show ((fun x : ℍ × ℍ ↦ (ContinuousLinearMap.mul ℝ ℍ x.1) x.2) ∘
      fun x : ℂ ↦ (sliceEmbed I x, f (sliceEmbed I x))) =
      fun w : ℂ ↦ sliceEmbed I w * f (sliceEmbed I w) from rfl] at hmul
  convert hmul using 1
  ext1 h
  simp only [sliceRightMulCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply, ContinuousLinearMap.mul_apply', sliceEmbedCLM_apply, mul_add]
  rw [← mul_assoc, ← sliceEmbed_mul hI, mul_comm h z, sliceEmbed_mul hI, mul_assoc]; abel

/-- Left multiplication by the identity $q \mapsto q f(q)$ preserves left slice regularity. -/
theorem IsLeftSliceRegularOn.id_mul {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) :
    IsLeftSliceRegularOn (fun q : ℍ ↦ q * f q) U :=
  fun _ hI _ hz ↦ ⟨_, HasLeftSliceDerivAt.id_mul hI (hf.hasLeftSliceDerivAt hI hz)⟩

/-- Product rule for `Quaternion.sliceDeriv` of $q \mapsto q f(q)$. -/
theorem sliceDeriv_id_mul {U : Set ℍ} {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : sliceDeriv (fun p ↦ p * f p) q = f q + q * sliceDeriv f q :=
  sliceDeriv_eq_of_hasLeftSliceDerivAt (IsLeftSliceRegularOn.id_mul hf) hq fun _ hI _ hz hIq ↦ by
    rw [← hIq, sliceDeriv_sliceEmbed hf hI hz]
    exact HasLeftSliceDerivAt.id_mul hI (hf.hasLeftSliceDerivAt hI hz)

/-- The $n$-th iterated global slice derivative $\partial_c^n f$ of $f : \mathbb{H} \to \mathbb{H}$.
-/
noncomputable def iteratedSliceDeriv (n : ℕ) (f : ℍ → ℍ) : ℍ → ℍ := sliceDeriv^[n] f

/-- Definitional unfolding of `Quaternion.iteratedSliceDeriv`. -/
theorem iteratedSliceDeriv_def (n : ℕ) (f : ℍ → ℍ) :
    iteratedSliceDeriv n f = sliceDeriv^[n] f := by rfl

/-- The $0$-th iterated slice derivative is $f$. -/
@[simp, grind =] theorem iteratedSliceDeriv_zero (f : ℍ → ℍ) : iteratedSliceDeriv 0 f = f := by rfl

/-- The $1$-st iterated slice derivative is `Quaternion.sliceDeriv f`. -/
@[simp, grind =] theorem iteratedSliceDeriv_one (f : ℍ → ℍ) :
    iteratedSliceDeriv 1 f = sliceDeriv f := by rfl

/-- Successor recursion $\partial_c^{n+1} f = \partial_c(\partial_c^n f)$. -/
theorem iteratedSliceDeriv_succ (n : ℕ) (f : ℍ → ℍ) :
    iteratedSliceDeriv (n + 1) f = sliceDeriv (iteratedSliceDeriv n f) := by
  rw [iteratedSliceDeriv_def, iteratedSliceDeriv_def, Function.iterate_succ_apply']

/-- Alternative successor recursion $\partial_c^{n+1} f = \partial_c^n(\partial_c f)$. -/
theorem iteratedSliceDeriv_succ' (n : ℕ) (f : ℍ → ℍ) :
    iteratedSliceDeriv (n + 1) f = iteratedSliceDeriv n (sliceDeriv f) := by
  rw [iteratedSliceDeriv_def, iteratedSliceDeriv_def, Function.iterate_succ_apply]

/-- Iterated slice derivatives of a left slice-regular function on an open set are left slice
regular. -/
theorem IsLeftSliceRegularOn.iteratedSliceDeriv {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) (n : ℕ) :
    IsLeftSliceRegularOn (Quaternion.iteratedSliceDeriv n f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [iteratedSliceDeriv_succ]; exact IsLeftSliceRegularOn.sliceDeriv hU ih

/-- Functions agreeing on an open set $U$ have equal iterated slice derivatives on $U$. -/
theorem iteratedSliceDeriv_congr {U : Set ℍ} (hU : IsOpen U) {f g : ℍ → ℍ} (hfg : EqOn f g U)
    (n : ℕ) : EqOn (iteratedSliceDeriv n f) (iteratedSliceDeriv n g) U := by
  induction n with
  | zero => exact hfg
  | succ n ih => rw [iteratedSliceDeriv_succ, iteratedSliceDeriv_succ]; exact sliceDeriv_congr hU ih

/-- First orthogonal splitting component of `Quaternion.iteratedSliceDeriv n f`. -/
theorem sliceSplitFst_iteratedSliceDeriv {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) {I J : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (n : ℕ) {z : ℂ}
    (hz : z ∈ slicePreimage I U) :
    sliceSplitFst (iteratedSliceDeriv n f) hI hJ hIJ z =
      iteratedDeriv n (sliceSplitFst f hI hJ hIJ) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedSliceDeriv_succ,
      sliceSplitFst_sliceDeriv (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) hI hJ hIJ hz,
      iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq
      (eventually_of_mem ((isOpen_slicePreimage I hU).mem_nhds hz) fun _ hw ↦ ih hw)

/-- Second orthogonal splitting component of `Quaternion.iteratedSliceDeriv n f`. -/
theorem sliceSplitSnd_iteratedSliceDeriv {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) {I J : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (n : ℕ) {z : ℂ}
    (hz : z ∈ slicePreimage I U) :
    sliceSplitSnd (iteratedSliceDeriv n f) hI hJ hIJ z =
      iteratedDeriv n (sliceSplitSnd f hI hJ hIJ) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedSliceDeriv_succ,
      sliceSplitSnd_sliceDeriv (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) hI hJ hIJ hz,
      iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq
      (eventually_of_mem ((isOpen_slicePreimage I hU).mem_nhds hz) fun _ hw ↦ ih hw)

/-- Orthogonal splitting formula for `Quaternion.iteratedSliceDeriv` along $I, J \in \mathbb{S}$. -/
theorem iteratedSliceDeriv_sliceEmbed {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) {I J : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (n : ℕ) {z : ℂ}
    (hz : z ∈ slicePreimage I U) :
    iteratedSliceDeriv n f (sliceEmbed I z) =
      sliceEmbed I (iteratedDeriv n (sliceSplitFst f hI hJ hIJ) z) +
        sliceEmbed I (iteratedDeriv n (sliceSplitSnd f hI hJ hIJ) z) * J := by
  rw [← sliceSplitFst_iteratedSliceDeriv hU hf hI hJ hIJ n hz,
    ← sliceSplitSnd_iteratedSliceDeriv hU hf hI hJ hIJ n hz,
    sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd]

private lemma iteratedSliceDeriv_id_mul_succ_eqOn {U : Set ℍ} (hU : IsOpen U) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f U) (n : ℕ) :
    EqOn (iteratedSliceDeriv (n + 1) (fun p ↦ p * f p))
      (fun p ↦ ((n + 1 : ℕ) : ℝ) • iteratedSliceDeriv n f p +
        p * iteratedSliceDeriv (n + 1) f p) U := by
  induction n with
  | zero => intro q hq; simpa [iteratedSliceDeriv_one] using sliceDeriv_id_mul hf hq
  | succ n ih =>
    intro q hq
    rw [iteratedSliceDeriv_succ (n + 1), sliceDeriv_congr hU ih hq,
      sliceDeriv_add ((IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n).real_smul _)
        (IsLeftSliceRegularOn.id_mul (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf (n + 1))) hq,
      sliceDeriv_real_smul (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) _ hq,
      sliceDeriv_id_mul (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf (n + 1)) hq,
      ← iteratedSliceDeriv_succ n f, ← iteratedSliceDeriv_succ (n + 1) f]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel

/-- The $k$-th Maclaurin coefficient $(k!)^{-1} \partial_c^k f(0)$ of $f : \mathbb{H} \to
\mathbb{H}$. -/
noncomputable def sliceTaylorCoeff (f : ℍ → ℍ) (k : ℕ) : ℍ :=
  ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedSliceDeriv k f 0

/-- Definitional unfolding of `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_def (f : ℍ → ℍ) (k : ℕ) :
    sliceTaylorCoeff f k = ((k.factorial : ℝ)⁻¹ : ℝ) • iteratedSliceDeriv k f 0 := by rfl

/-- The $0$-th Maclaurin coefficient of $f$ is $f(0)$. -/
@[simp, grind =] theorem sliceTaylorCoeff_zero (f : ℍ → ℍ) : sliceTaylorCoeff f 0 = f 0 := by
  simp [sliceTaylorCoeff_def]

/-- The $1$-st Maclaurin coefficient of $f$ is `Quaternion.sliceDeriv f 0`. -/
@[simp, grind =] theorem sliceTaylorCoeff_one (f : ℍ → ℍ) :
    sliceTaylorCoeff f 1 = sliceDeriv f 0 := by simp [sliceTaylorCoeff_def]

/-- Vanishing of `Quaternion.sliceTaylorCoeff f k` is equivalent to vanishing of
`Quaternion.iteratedSliceDeriv k f 0`. -/
theorem sliceTaylorCoeff_eq_zero_iff (f : ℍ → ℍ) (k : ℕ) :
    sliceTaylorCoeff f k = 0 ↔ iteratedSliceDeriv k f 0 = 0 := by
  rw [sliceTaylorCoeff_def, smul_eq_zero]; simp [Nat.factorial_ne_zero]

/-- Functions agreeing on an open neighborhood of $0$ have identical Maclaurin coefficients. -/
theorem sliceTaylorCoeff_congr_of_isOpen {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f g : ℍ → ℍ} (hfg : EqOn f g U) (k : ℕ) : sliceTaylorCoeff f k = sliceTaylorCoeff g k := by
  rw [sliceTaylorCoeff_def, sliceTaylorCoeff_def, iteratedSliceDeriv_congr hU hfg k h0]

/-- Functions agreeing on an open ball $B(0, R)$ ($R > 0$) have identical Maclaurin coefficients.
-/
theorem sliceTaylorCoeff_congr {R : ℝ} (hR : 0 < R) {f g : ℍ → ℍ}
    (hfg : EqOn f g (ball (0 : ℍ) R)) (k : ℕ) : sliceTaylorCoeff f k = sliceTaylorCoeff g k :=
  sliceTaylorCoeff_congr_of_isOpen isOpen_ball (mem_ball_self hR) hfg k

/-- Orthogonal splitting formula for `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_eq_sliceSplit {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) {I J : ℍ} (hI : I ∈ imaginaryUnitSphere)
    (hJ : J ∈ imaginaryUnitSphere) (hIJ : ⟪I, J⟫ = 0) (k : ℕ) :
    sliceTaylorCoeff f k =
      sliceEmbed I (Complex.taylorCoeffAtZero (sliceSplitFst f hI hJ hIJ) k) +
        sliceEmbed I (Complex.taylorCoeffAtZero (sliceSplitSnd f hI hJ hIJ) k) * J := by
  have hit := iteratedSliceDeriv_sliceEmbed hU hf hI hJ hIJ k
    (by rw [mem_slicePreimage_iff, sliceEmbed_zero]; exact h0)
  rw [sliceEmbed_zero] at hit
  rw [sliceTaylorCoeff_def, hit, smul_add, ← smul_mul_assoc, ← sliceEmbed_smul, ← sliceEmbed_smul,
    Complex.taylorCoeffAtZero_def, Complex.taylorCoeffAtZero_def]
  simp [Complex.real_smul]

/-- Maclaurin coefficients of a constant function. -/
@[simp] theorem sliceTaylorCoeff_const (c : ℍ) (k : ℕ) :
    sliceTaylorCoeff (fun _ : ℍ ↦ c) k = if k = 0 then c else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    have h0 : iteratedSliceDeriv (k + 1) (fun _ : ℍ ↦ c) 0 = 0 := by
      rw [iteratedSliceDeriv_succ', show sliceDeriv (fun _ : ℍ ↦ c) = fun _ : ℍ ↦ (0 : ℍ) from
        funext (sliceDeriv_const c)]
      induction k with
      | zero => rfl
      | succ m ih =>
        rwa [iteratedSliceDeriv_succ', show sliceDeriv (fun _ : ℍ ↦ (0 : ℍ)) = fun _ : ℍ ↦ (0 : ℍ)
          from funext (sliceDeriv_const 0)]
    simp [sliceTaylorCoeff_def, h0]

/-- Maclaurin coefficients of the identity function $q \mapsto q$. -/
@[simp, grind =] theorem sliceTaylorCoeff_id (k : ℕ) :
    sliceTaylorCoeff (fun q : ℍ ↦ q) k = if k = 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [sliceTaylorCoeff_def, iteratedSliceDeriv_succ',
      show sliceDeriv (fun q : ℍ ↦ q) = fun _ : ℍ ↦ (1 : ℍ) from funext sliceDeriv_id]
    have hderiv : iteratedSliceDeriv (k + 1) (fun _ : ℍ ↦ (1 : ℍ)) 0 = 0 :=
      (sliceTaylorCoeff_eq_zero_iff _ _).mp (by simp)
    simp [hderiv]

private lemma iteratedSliceDeriv_linear_eqOn {U : Set ℍ} (hU : IsOpen U) (g : ℕ → ℍ → ℍ)
    (hstep : ∀ n, EqOn (sliceDeriv (g n)) (g (n + 1)) U) (n : ℕ) :
    EqOn (iteratedSliceDeriv n (g 0)) (g n) U := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih => intro q hq; rw [iteratedSliceDeriv_succ, sliceDeriv_congr hU ih hq, hstep n hq]

/-- Additivity of `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_add {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f g : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) (k : ℕ) :
    sliceTaylorCoeff (fun p ↦ f p + g p) k = sliceTaylorCoeff f k + sliceTaylorCoeff g k := by
  have h := iteratedSliceDeriv_linear_eqOn hU
    (fun n p ↦ iteratedSliceDeriv n f p + iteratedSliceDeriv n g p)
    (fun n q hq ↦ by
      rw [sliceDeriv_add (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n)
        (IsLeftSliceRegularOn.iteratedSliceDeriv hU hg n) hq,
        ← iteratedSliceDeriv_succ, ← iteratedSliceDeriv_succ]) k h0
  rw [sliceTaylorCoeff_def, show iteratedSliceDeriv k (fun p ↦ f p + g p) 0 =
    iteratedSliceDeriv k f 0 + iteratedSliceDeriv k g 0 from h, smul_add,
    sliceTaylorCoeff_def, sliceTaylorCoeff_def]

/-- Subtraction rule for `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_sub {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f g : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (hg : IsLeftSliceRegularOn g U) (k : ℕ) :
    sliceTaylorCoeff (fun p ↦ f p - g p) k = sliceTaylorCoeff f k - sliceTaylorCoeff g k := by
  have h := iteratedSliceDeriv_linear_eqOn hU
    (fun n p ↦ iteratedSliceDeriv n f p - iteratedSliceDeriv n g p)
    (fun n q hq ↦ by
      rw [sliceDeriv_sub (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n)
        (IsLeftSliceRegularOn.iteratedSliceDeriv hU hg n) hq,
        ← iteratedSliceDeriv_succ, ← iteratedSliceDeriv_succ]) k h0
  rw [sliceTaylorCoeff_def, show iteratedSliceDeriv k (fun p ↦ f p - g p) 0 =
    iteratedSliceDeriv k f 0 - iteratedSliceDeriv k g 0 from h, smul_sub,
    sliceTaylorCoeff_def, sliceTaylorCoeff_def]

/-- Negation rule for `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_neg {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (k : ℕ) :
    sliceTaylorCoeff (fun p ↦ -f p) k = -sliceTaylorCoeff f k := by
  have h := iteratedSliceDeriv_linear_eqOn hU (fun n p ↦ -iteratedSliceDeriv n f p)
    (fun n q hq ↦ by
      rw [sliceDeriv_neg (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) hq,
        ← iteratedSliceDeriv_succ]) k h0
  rw [sliceTaylorCoeff_def, show iteratedSliceDeriv k (fun p ↦ -f p) 0 =
    -iteratedSliceDeriv k f 0 from h, smul_neg, sliceTaylorCoeff_def]

/-- Real scalar multiplication rule for `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_real_smul {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (r : ℝ) (k : ℕ) :
    sliceTaylorCoeff (fun p ↦ r • f p) k = r • sliceTaylorCoeff f k := by
  have h := iteratedSliceDeriv_linear_eqOn hU (fun n p ↦ r • iteratedSliceDeriv n f p)
    (fun n q hq ↦ by
      rw [sliceDeriv_real_smul (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) r hq,
        ← iteratedSliceDeriv_succ]) k h0
  rw [sliceTaylorCoeff_def, show iteratedSliceDeriv k (fun p ↦ r • f p) 0 =
    r • iteratedSliceDeriv k f 0 from h, smul_comm, sliceTaylorCoeff_def]

/-- Right-constant multiplication rule for `Quaternion.sliceTaylorCoeff`. -/
theorem sliceTaylorCoeff_mul_const {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (c : ℍ) (k : ℕ) :
    sliceTaylorCoeff (fun p ↦ f p * c) k = sliceTaylorCoeff f k * c := by
  have h := iteratedSliceDeriv_linear_eqOn hU (fun n p ↦ iteratedSliceDeriv n f p * c)
    (fun n q hq ↦ by
      rw [sliceDeriv_mul_const (IsLeftSliceRegularOn.iteratedSliceDeriv hU hf n) c hq,
        ← iteratedSliceDeriv_succ]) k h0
  rw [sliceTaylorCoeff_def, show iteratedSliceDeriv k (fun p ↦ f p * c) 0 =
    iteratedSliceDeriv k f 0 * c from h, ← smul_mul_assoc, sliceTaylorCoeff_def]

/-- Maclaurin coefficient shift identity for `Quaternion.sliceDeriv`. -/
theorem sliceTaylorCoeff_sliceDeriv (f : ℍ → ℍ) (k : ℕ) :
    sliceTaylorCoeff (sliceDeriv f) k = ((k + 1 : ℝ) : ℍ) * sliceTaylorCoeff f (k + 1) := by
  rw [sliceTaylorCoeff_def, sliceTaylorCoeff_def, ← iteratedSliceDeriv_succ', coe_mul_eq_smul,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0), one_mul]

/-- The $0$-th Maclaurin coefficient of $q \mapsto q f(q)$ vanishes. -/
theorem sliceTaylorCoeff_mul_id_zero (f : ℍ → ℍ) :
    sliceTaylorCoeff (fun q : ℍ ↦ q * f q) 0 = 0 := by simp

/-- The $(k + 1)$-st Maclaurin coefficient of $q \mapsto q f(q)$ equals `sliceTaylorCoeff f k`. -/
theorem sliceTaylorCoeff_mul_id_succ {U : Set ℍ} (hU : IsOpen U) (h0 : (0 : ℍ) ∈ U)
    {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (k : ℕ) :
    sliceTaylorCoeff (fun q : ℍ ↦ q * f q) (k + 1) = sliceTaylorCoeff f k := by
  have hit := iteratedSliceDeriv_id_mul_succ_eqOn hU hf k h0
  dsimp only at hit
  rw [sliceTaylorCoeff_def, hit, zero_mul, add_zero, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
    one_mul, ← sliceTaylorCoeff_def]

/-- Maclaurin coefficients of the monomial $q \mapsto q^n$. -/
theorem sliceTaylorCoeff_pow (n k : ℕ) :
    sliceTaylorCoeff (fun q : ℍ ↦ q ^ n) k = if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show (fun q : ℍ ↦ q ^ (n + 1)) = fun q : ℍ ↦ q * q ^ n from funext fun q ↦ pow_succ' q n,
        sliceTaylorCoeff_mul_id_succ isOpen_univ (mem_univ (0 : ℍ))
          (isLeftSliceRegularOn_pow n Set.univ) k, ih k]
      simp

end SliceDeriv

/-! ### 2. Power-series expansion on balls, coefficient algebra, and slice quotient map -/

section PowerSeriesAndAlgebra

private lemma isSliceDomain_ball_zero {R : ℝ} (hR : 0 < R) : IsSliceDomain (ball (0 : ℍ) R) := by
  simpa using isSliceDomain_ball_coe_real (c := 0) hR

private lemma isAxiallySymmetric_ball_zero (R : ℝ) : IsAxiallySymmetric (ball (0 : ℍ) R) := by
  simpa using isAxiallySymmetric_ball_coe_real 0 R

/-- The preimage of $B_{\mathbb{H}}(0, R)$ under $\iota_I$ ($I \in \mathbb{S}$) is
$B_{\mathbb{C}}(0, R)$. -/
@[simp, grind =] theorem slicePreimage_ball_zero {I : ℍ} (hI : I ∈ imaginaryUnitSphere) (R : ℝ) :
    slicePreimage I (ball (0 : ℍ) R) = ball (0 : ℂ) R := by
  ext z; simp [mem_slicePreimage_iff, norm_sliceEmbed hI]

/-- **Power-series expansion on balls**: every left slice-regular function $f$ on
$B_{\mathbb{H}}(0, R)$ ($R > 0$) satisfies $\sum_{k=0}^\infty q^k a_k = f(q)$. -/
theorem hasSum_sliceTaylorCoeff {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) {q : ℍ} (hq : q ∈ ball (0 : ℍ) R) :
    HasSum (fun k : ℕ ↦ q ^ k * sliceTaylorCoeff f k) (f q) := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hz : z ∈ ball (0 : ℂ) R := by
    rwa [← slicePreimage_ball_zero hI R, mem_slicePreimage_iff, hIq]
  obtain ⟨hF, hG⟩ := (forall_exists_hasLeftSliceDerivAt_iff_differentiableOn_sliceSplitFst_snd
    f hI hJ hIJ (isOpen_slicePreimage I isOpen_ball)).mp (hf hI)
  rw [slicePreimage_ball_zero hI R] at hF hG
  have hsumF : HasSum (fun k : ℕ ↦ z ^ k * Complex.taylorCoeffAtZero
      (sliceSplitFst f hI hJ hIJ) k) (sliceSplitFst f hI hJ hIJ z) :=
    (Complex.hasSum_taylorSeries_on_ball hF hz).congr_fun fun k ↦ by
      simp only [Complex.taylorCoeffAtZero_def, sub_zero, smul_eq_mul]; ring
  have hsumG : HasSum (fun k : ℕ ↦ z ^ k * Complex.taylorCoeffAtZero
      (sliceSplitSnd f hI hJ hIJ) k) (sliceSplitSnd f hI hJ hIJ z) :=
    (Complex.hasSum_taylorSeries_on_ball hG hz).congr_fun fun k ↦ by
      simp only [Complex.taylorCoeffAtZero_def, sub_zero, smul_eq_mul]; ring
  have hadd := (hsumF.map (sliceEmbedCLM I).toAddMonoidHom (sliceEmbedCLM I).continuous).add
    (hsumG.map (sliceRightMulCLM I J).toAddMonoidHom (sliceRightMulCLM I J).continuous)
  have hsum_val : (sliceEmbedCLM I).toAddMonoidHom (sliceSplitFst f hI hJ hIJ z) +
      (sliceRightMulCLM I J).toAddMonoidHom (sliceSplitSnd f hI hJ hIJ z) = f q := by
    change sliceEmbedCLM I _ + sliceRightMulCLM I J _ = f q
    rw [sliceEmbedCLM_apply, sliceRightMulCLM_apply, sliceEmbed_sliceSplitFst_add_mul_sliceSplitSnd,
      hIq]
  rw [hsum_val] at hadd
  refine hadd.congr_fun fun k ↦ ?_
  change q ^ k * sliceTaylorCoeff f k = sliceEmbedCLM I _ + sliceRightMulCLM I J _
  simp only [sliceEmbedCLM_apply, sliceRightMulCLM_apply,
    sliceTaylorCoeff_eq_sliceSplit isOpen_ball (mem_ball_self hR) hf hI hJ hIJ k,
    sliceEmbed_mul hI, sliceEmbed_pow hI, hIq, mul_add, mul_assoc]

/-- `tsum` form of the Maclaurin power-series expansion on $B_{\mathbb{H}}(0, R)$. -/
theorem tsum_sliceTaylorCoeff_eq {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) {q : ℍ} (hq : q ∈ ball (0 : ℍ) R) :
    ∑' k : ℕ, q ^ k * sliceTaylorCoeff f k = f q :=
  (hasSum_sliceTaylorCoeff hR hf hq).tsum_eq

/-- Absolute radial summability $\sum_{k=0}^\infty \|a_k\| r^k < \infty$ for $0 \le r < R$. -/
theorem summable_norm_sliceTaylorCoeff_mul_pow {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun k : ℕ ↦ ‖sliceTaylorCoeff f k‖ * r ^ k) := by
  obtain ⟨ρ, hρr, hρR⟩ := exists_between hrR
  have hρ0 : 0 < ρ := hr0.trans_lt hρr
  have hmem : (ρ : ℍ) ∈ ball (0 : ℍ) R := by
    rw [mem_ball_zero_iff, norm_coe, Real.norm_of_nonneg hρ0.le]; exact hρR
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero.comp
    (hasSum_sliceTaylorCoeff hR hf hmem).summable.tendsto_atTop_zero) 1 zero_lt_one
  let S : Finset ℕ := insert 0 (Finset.range N)
  set C : ℝ := max 1 (S.sup' ⟨0, by simp [S]⟩ fun k ↦ ‖sliceTaylorCoeff f k‖ * ρ ^ k)
  have hC : ∀ k : ℕ, ‖sliceTaylorCoeff f k‖ * ρ ^ k ≤ C := fun k ↦ by
    by_cases hk : k < N
    · exact (Finset.le_sup' (fun j ↦ ‖sliceTaylorCoeff f j‖ * ρ ^ j)
        (Finset.mem_insert_of_mem (Finset.mem_range.mpr hk))).trans (le_max_right _ _)
    · have hlt := hN k (not_lt.mp hk)
      rw [Function.comp_apply, Real.dist_0_eq_abs, abs_norm, norm_mul, norm_pow, norm_coe,
        Real.norm_of_nonneg hρ0.le, mul_comm] at hlt
      exact hlt.le.trans (le_max_left _ _)
  have hq0 : 0 ≤ r / ρ := div_nonneg hr0 hρ0.le
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hq0 ((div_lt_one hρ0).mpr hρr)).mul_left C)
  rw [show ‖sliceTaylorCoeff f k‖ * r ^ k = (‖sliceTaylorCoeff f k‖ * ρ ^ k) * (r / ρ) ^ k by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k hρ0.ne')]]
  exact mul_le_mul_of_nonneg_right (hC k) (pow_nonneg hq0 k)

private lemma complex_taylorCoeffAtZero_eq_of_hasSum {F : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun k : ℕ ↦ c k * z ^ k) (F z)) (k : ℕ) :
    Complex.taylorCoeffAtZero F k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt F p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun z hz ↦ by
    rw [zero_add]; exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

/-- **Uniqueness of power-series coefficients**: the $k$-th Maclaurin coefficient of
$\sum_{n=0}^\infty q^n a_n$ on $B_{\mathbb{H}}(0, R)$ ($R > 0$) equals $a_k$. -/
theorem sliceTaylorCoeff_tsum_pow_mul_const {a : ℕ → ℍ} {R : ℝ} (hR : 0 < R)
    (hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun k : ℕ ↦ ‖a k‖ * r ^ k)) (k : ℕ) :
    sliceTaylorCoeff (fun q : ℍ ↦ ∑' n : ℕ, q ^ n * a n) k = a k := by
  have hI := imI_mem_imaginaryUnitSphere
  have hJ := imJ_mem_imaginaryUnitSphere
  have hIJ : ⟪(⟨0, 1, 0, 0⟩ : ℍ), ⟨0, 0, 1, 0⟩⟫ = 0 := by simp [inner_def]
  set f : ℍ → ℍ := fun q ↦ ∑' n : ℕ, q ^ n * a n
  have hf := isLeftSliceRegularOn_tsum_pow_mul_const hconv
  set b : ℕ → ℂ := fun n ↦ ((sliceSplitCLE hI hJ hIJ).symm (a n)).1
  set c : ℕ → ℂ := fun n ↦ ((sliceSplitCLE hI hJ hIJ).symm (a n)).2
  have ha_split : ∀ n, sliceEmbed ⟨0, 1, 0, 0⟩ (b n) +
      sliceEmbed ⟨0, 1, 0, 0⟩ (c n) * ⟨0, 0, 1, 0⟩ = a n := fun n ↦ by
    simpa [b, c, sliceSplitCLE_apply] using (sliceSplitCLE hI hJ hIJ).apply_symm_apply (a n)
  have hterm : ∀ (z : ℂ) (n : ℕ),
      (sliceSplitCLE hI hJ hIJ).symm (sliceEmbed ⟨0, 1, 0, 0⟩ z ^ n * a n) =
        (b n * z ^ n, c n * z ^ n) := fun z n ↦ (sliceSplitCLE hI hJ hIJ).injective <| by
    rw [(sliceSplitCLE hI hJ hIJ).apply_symm_apply, sliceSplitCLE_apply, ← ha_split n, mul_add,
      ← mul_assoc, ← sliceEmbed_pow hI, ← sliceEmbed_mul hI, ← sliceEmbed_mul hI,
      mul_comm (z ^ n) (b n), mul_comm (z ^ n) (c n)]
  have hsum_pair : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ (b n * z ^ n, c n * z ^ n))
      ((sliceSplitCLE hI hJ hIJ).symm (f (sliceEmbed ⟨0, 1, 0, 0⟩ z))) := fun z hz ↦
    ((Summable.of_norm_bounded
      (hconv ‖sliceEmbed ⟨0, 1, 0, 0⟩ z‖ (norm_nonneg _)
        (by rw [norm_sliceEmbed hI]; exact mem_ball_zero_iff.mp hz))
      fun n ↦ by rw [norm_mul, norm_pow, mul_comm]).hasSum.map
      (sliceSplitCLE hI hJ hIJ).symm.toAddMonoidHom
      (sliceSplitCLE hI hJ hIJ).symm.continuous).congr_fun fun n ↦ (hterm z n).symm
  have hb : Complex.taylorCoeffAtZero (sliceSplitFst f hI hJ hIJ) k = b k :=
    complex_taylorCoeffAtZero_eq_of_hasSum
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
          exact ((hsum_pair z hz).map (AddMonoidHom.fst ℂ ℂ) continuous_fst).congr_fun
            fun _ ↦ rfl) k
  have hc : Complex.taylorCoeffAtZero (sliceSplitSnd f hI hJ hIJ) k = c k :=
    complex_taylorCoeffAtZero_eq_of_hasSum
      (by filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
          exact ((hsum_pair z hz).map (AddMonoidHom.snd ℂ ℂ) continuous_snd).congr_fun
            fun _ ↦ rfl) k
  rw [sliceTaylorCoeff_eq_sliceSplit isOpen_ball (mem_ball_self hR) hf hI hJ hIJ k, hb, hc,
    ha_split k]

/-- Two left slice-regular functions on $B_{\mathbb{H}}(0, R)$ with equal Maclaurin coefficients
coincide on $B_{\mathbb{H}}(0, R)$. -/
theorem eqOn_of_sliceTaylorCoeff_eq {R : ℝ} (hR : 0 < R) {f g : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R))
    (hg : IsLeftSliceRegularOn g (ball (0 : ℍ) R))
    (hcoeff : ∀ k : ℕ, sliceTaylorCoeff f k = sliceTaylorCoeff g k) :
    EqOn f g (ball (0 : ℍ) R) := fun _ hq ↦ by
  have hf_sum := hasSum_sliceTaylorCoeff hR hf hq
  simp_rw [hcoeff] at hf_sum
  exact hf_sum.unique (hasSum_sliceTaylorCoeff hR hg hq)

/-- **Cauchy-product formula for Maclaurin coefficients of the slice $\ast$-product**:
$(f \ast g)_k = \sum_{n=0}^k f_n g_{k - n}$. -/
theorem sliceTaylorCoeff_sliceMul {R : ℝ} (hR : 0 < R) {f g : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R))
    (hg : IsLeftSliceRegularOn g (ball (0 : ℍ) R)) (k : ℕ) :
    sliceTaylorCoeff (sliceMul f g) k =
      ∑ n ∈ Finset.range (k + 1), sliceTaylorCoeff f n * sliceTaylorCoeff g (k - n) := by
  set c : ℕ → ℍ := fun m ↦
    ∑ n ∈ Finset.range (m + 1), sliceTaylorCoeff f n * sliceTaylorCoeff g (m - n)
  have hconv : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun m : ℕ ↦ ‖c m‖ * r ^ m) := fun r hr0 hrR ↦ by
    have hsu : Summable (fun n ↦ ‖‖sliceTaylorCoeff f n‖ * r ^ n‖) :=
      (summable_norm_sliceTaylorCoeff_mul_pow hR hf hr0 hrR).congr fun n ↦
        (Real.norm_of_nonneg (by positivity)).symm
    have hsv : Summable (fun n ↦ ‖‖sliceTaylorCoeff g n‖ * r ^ n‖) :=
      (summable_norm_sliceTaylorCoeff_mul_pow hR hg hr0 hrR).congr fun n ↦
        (Real.norm_of_nonneg (by positivity)).symm
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      (hasSum_sum_range_mul_of_summable_norm hsu hsv).summable
    calc ‖c m‖ * r ^ m
        ≤ (∑ n ∈ Finset.range (m + 1),
            ‖sliceTaylorCoeff f n * sliceTaylorCoeff g (m - n)‖) * r ^ m :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr0 m)
      _ = ∑ n ∈ Finset.range (m + 1),
            (‖sliceTaylorCoeff f n‖ * r ^ n) * (‖sliceTaylorCoeff g (m - n)‖ * r ^ (m - n)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [norm_mul, show r ^ m = r ^ n * r ^ (m - n) by
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]]
          ring
  have heqOn : EqOn (sliceMul f g) (fun q ↦ ∑' m : ℕ, q ^ m * c m) (ball (0 : ℍ) R) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real (isSliceDomain_ball_zero hR)
      (isAxiallySymmetric_ball_zero R)
      (IsLeftSliceRegularOn.sliceMul (isSliceDomain_ball_zero hR)
        (isAxiallySymmetric_ball_zero R) hf hg)
      (isLeftSliceRegularOn_tsum_pow_mul_const hconv) fun t ht ↦ ?_
    have htR : |t| < R := by simpa [mem_ball_zero_iff, norm_coe, Real.norm_eq_abs] using ht
    have hsf_norm : Summable (fun n : ℕ ↦ ‖(t : ℍ) ^ n * sliceTaylorCoeff f n‖) := by
      simpa [norm_mul, norm_pow, norm_coe, Real.norm_eq_abs, mul_comm] using
        summable_norm_sliceTaylorCoeff_mul_pow hR hf (abs_nonneg t) htR
    have hsg_norm : Summable (fun n : ℕ ↦ ‖(t : ℍ) ^ n * sliceTaylorCoeff g n‖) := by
      simpa [norm_mul, norm_pow, norm_coe, Real.norm_eq_abs, mul_comm] using
        summable_norm_sliceTaylorCoeff_mul_pow hR hg (abs_nonneg t) htR
    have hsum_mul := hasSum_sum_range_mul_of_summable_norm hsf_norm hsg_norm
    rw [tsum_sliceTaylorCoeff_eq hR hf ht, tsum_sliceTaylorCoeff_eq hR hg ht] at hsum_mul
    rw [sliceMul_coe_real]
    refine (hsum_mul.congr_fun fun m ↦ ?_).tsum_eq.symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hcomm : sliceTaylorCoeff f n * (t : ℍ) ^ (m - n) =
        (t : ℍ) ^ (m - n) * sliceTaylorCoeff f n := by rw [← coe_pow, ← coe_commutes]
    have hpow : (t : ℍ) ^ n * (t : ℍ) ^ (m - n) = (t : ℍ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [← hpow, mul_assoc, mul_assoc ((t : ℍ) ^ n), ← mul_assoc (sliceTaylorCoeff f n), hcomm,
      mul_assoc]
  rw [sliceTaylorCoeff_congr hR heqOn k]
  exact sliceTaylorCoeff_tsum_pow_mul_const hR hconv k

/-- **Maclaurin coefficients of the regular conjugate**: $(f^c)_k = \overline{f_k}$. -/
theorem sliceTaylorCoeff_regularConj {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) (k : ℕ) :
    sliceTaylorCoeff (regularConj f) k = star (sliceTaylorCoeff f k) := by
  have hconv : ∀ r : ℝ, 0 ≤ r → r < R →
      Summable (fun m : ℕ ↦ ‖star (sliceTaylorCoeff f m)‖ * r ^ m) := fun r hr0 hrR ↦ by
    simpa [norm_star] using summable_norm_sliceTaylorCoeff_mul_pow hR hf hr0 hrR
  have heqOn : EqOn (regularConj f) (fun q ↦ ∑' m : ℕ, q ^ m * star (sliceTaylorCoeff f m))
      (ball (0 : ℍ) R) := by
    refine eqOn_of_isLeftSliceRegularOn_of_eqOn_real (isSliceDomain_ball_zero hR)
      (isAxiallySymmetric_ball_zero R)
      (IsLeftSliceRegularOn.regularConj (isSliceDomain_ball_zero hR)
        (isAxiallySymmetric_ball_zero R) hf)
      (isLeftSliceRegularOn_tsum_pow_mul_const hconv) fun t ht ↦ ?_
    rw [regularConj_coe_real]
    refine (((hasSum_sliceTaylorCoeff hR hf ht).map (starAddEquiv : ℍ ≃+ ℍ).toAddMonoidHom
      continuous_star).congr_fun fun m ↦ ?_).tsum_eq.symm
    change (t : ℍ) ^ m * star (sliceTaylorCoeff f m) = star ((t : ℍ) ^ m * sliceTaylorCoeff f m)
    rw [star_mul, ← coe_pow, star_coe, ← coe_commutes]
  rw [sliceTaylorCoeff_congr hR heqOn k]
  exact sliceTaylorCoeff_tsum_pow_mul_const hR hconv k

/-- **Maclaurin coefficients of the symmetrization**:
$(f^s)_k = \sum_{n=0}^k f_n \overline{f_{k - n}}$. -/
theorem sliceTaylorCoeff_sliceSymmetrize {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) (k : ℕ) :
    sliceTaylorCoeff (sliceSymmetrize f) k =
      ∑ n ∈ Finset.range (k + 1), sliceTaylorCoeff f n * star (sliceTaylorCoeff f (k - n)) := by
  rw [sliceSymmetrize_def, sliceTaylorCoeff_sliceMul hR hf
    (IsLeftSliceRegularOn.regularConj (isSliceDomain_ball_zero hR)
      (isAxiallySymmetric_ball_zero R) hf) k]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [sliceTaylorCoeff_regularConj hR hf (k - n)]

/-- The slice quotient conjugation map $T_f(q) := f^c(q)^{-1} q f^c(q)$. -/
noncomputable def sliceQuotientMap (f : ℍ → ℍ) (q : ℍ) : ℍ :=
  (regularConj f q)⁻¹ * q * regularConj f q

/-- Definitional unfolding of `Quaternion.sliceQuotientMap`. -/
theorem sliceQuotientMap_def (f : ℍ → ℍ) (q : ℍ) :
    sliceQuotientMap f q = (regularConj f q)⁻¹ * q * regularConj f q := by rfl

/-- At a real point $t$ where $f(t) \ne 0$, $T_f(t) = t$. -/
theorem sliceQuotientMap_coe_real {f : ℍ → ℍ} {t : ℝ} (hf : f (t : ℍ) ≠ 0) :
    sliceQuotientMap f (t : ℍ) = (t : ℍ) := by
  have hfc : regularConj f (t : ℍ) ≠ 0 := by rw [regularConj_coe_real]; exact star_ne_zero.mpr hf
  rw [sliceQuotientMap_def, mul_assoc, coe_commutes, ← mul_assoc, inv_mul_cancel₀ hfc, one_mul]

/-- Whenever $f^c(q) \ne 0$, $T_f(q)$ lies on the axial $2$-sphere $[q]$. -/
theorem sliceQuotientMap_mem_sAxialSphere {f : ℍ → ℍ} {q : ℍ} (hfc : regularConj f q ≠ 0) :
    sliceQuotientMap f q ∈ sAxialSphere q :=
  mem_sAxialSphere_iff_exists_isUnit_conj.mpr
    ⟨(Units.mk0 (regularConj f q) hfc)⁻¹, by simp [sliceQuotientMap_def]⟩

private lemma sliceSymmetrize_comm_self {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : sliceSymmetrize f q * q = q * sliceSymmetrize f q := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  have hz : (⟨q.re, ‖q.im‖⟩ : ℂ) ∈ slicePreimage I U := by
    simpa [mem_slicePreimage_iff, hIq] using hq
  rw [← hIq, sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hz, ← sliceEmbed_mul hI,
    ← sliceEmbed_mul hI, mul_comm]

/-- Symmetrization of the regular conjugate: $(f^c)^s = f^s$. -/
theorem sliceSymmetrize_regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) : sliceSymmetrize (regularConj f) q = sliceSymmetrize f q :=
  eqOn_of_isLeftSliceRegularOn_of_eqOn_real hdom hsym
    (IsLeftSliceRegularOn.sliceSymmetrize hdom hsym
      (IsLeftSliceRegularOn.regularConj hdom hsym hf))
    (IsLeftSliceRegularOn.sliceSymmetrize hdom hsym hf)
    (fun t _ ↦ by
      rw [sliceSymmetrize_coe_real, sliceSymmetrize_coe_real, regularConj_coe_real, normSq_star]) hq

/-- Pointwise evaluation of `Quaternion.sliceInv`: $f^{-\ast}(q) = f(T_f(q))^{-1}$ whenever
$f^s(q) \ne 0$. -/
theorem sliceInv_eq_inv_comp_sliceQuotientMap {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) (hfs : sliceSymmetrize f q ≠ 0) :
    sliceInv f q = (f (sliceQuotientMap f q))⁻¹ := by
  have hprod : regularConj f q * f (sliceQuotientMap f q) = sliceSymmetrize f q := by
    simpa [sliceMul_def, sliceQuotientMap_def] using sliceMul_regularConj_comm hdom hsym hf hq
  have hfc : regularConj f q ≠ 0 := left_ne_zero_of_mul (hprod.symm ▸ hfs)
  rw [sliceInv_def, ← hprod, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hfc, mul_one]

/-- **Slice quotient representation**: $(f^{-\ast} \ast g)(q) = f(T_f(q))^{-1} g(T_f(q))$
whenever $f^s(q) \ne 0$. -/
theorem sliceInv_sliceMul_eq_inv_mul_comp_sliceQuotientMap {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) (g : ℍ → ℍ)
    {q : ℍ} (hq : q ∈ U) (hfs : sliceSymmetrize f q ≠ 0) :
    sliceMul (sliceInv f) g q = (f (sliceQuotientMap f q))⁻¹ * g (sliceQuotientMap f q) := by
  have hcomm := sliceSymmetrize_comm_self hdom hsym hf hq
  have hconj : (sliceInv f q)⁻¹ * q * sliceInv f q = sliceQuotientMap f q := by
    rw [sliceInv_def, mul_inv_rev, inv_inv, sliceQuotientMap_def]
    calc (regularConj f q)⁻¹ * sliceSymmetrize f q * q *
          ((sliceSymmetrize f q)⁻¹ * regularConj f q)
        = (regularConj f q)⁻¹ * q * (sliceSymmetrize f q * (sliceSymmetrize f q)⁻¹) *
            regularConj f q := by
          rw [mul_assoc ((regularConj f q)⁻¹), hcomm]; simp only [mul_assoc]
      _ = (regularConj f q)⁻¹ * q * regularConj f q := by rw [mul_inv_cancel₀ hfs, mul_one]
  rw [sliceMul_def, hconj, sliceInv_eq_inv_comp_sliceQuotientMap hdom hsym hf hq hfs]

/-- Left inversion $T_{f^c}(T_f(q)) = q$ on the non-vanishing locus $f^s(q) \ne 0$. -/
theorem sliceQuotientMap_regularConj_comp {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) (hfs : sliceSymmetrize f q ≠ 0) :
    sliceQuotientMap (regularConj f) (sliceQuotientMap f q) = q := by
  have hprod : regularConj f q * f (sliceQuotientMap f q) = sliceSymmetrize f q := by
    simpa [sliceMul_def, sliceQuotientMap_def] using sliceMul_regularConj_comm hdom hsym hf hq
  have hTqU : sliceQuotientMap f q ∈ U :=
    hsym hq (sliceQuotientMap_mem_sAxialSphere (left_ne_zero_of_mul (hprod.symm ▸ hfs)))
  have hcomm := sliceSymmetrize_comm_self hdom hsym hf hq
  rw [sliceQuotientMap_def, regularConj_regularConj hdom hsym hf hTqU, sliceQuotientMap_def]
  calc (f (sliceQuotientMap f q))⁻¹ *
        ((regularConj f q)⁻¹ * q * regularConj f q) * f (sliceQuotientMap f q)
      = (sliceSymmetrize f q)⁻¹ * q * sliceSymmetrize f q := by
        rw [← hprod, mul_inv_rev]; simp only [mul_assoc]
    _ = q := by rw [mul_assoc, ← hcomm, ← mul_assoc, inv_mul_cancel₀ hfs, one_mul]

/-- Right inversion $T_f(T_{f^c}(q)) = q$ on the non-vanishing locus $f^s(q) \ne 0$. -/
theorem sliceQuotientMap_comp_regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) (hfs : sliceSymmetrize f q ≠ 0) :
    sliceQuotientMap f (sliceQuotientMap (regularConj f) q) = q := by
  have hfs_c : sliceSymmetrize (regularConj f) q ≠ 0 := by
    rwa [sliceSymmetrize_regularConj hdom hsym hf hq]
  have h := sliceQuotientMap_regularConj_comp hdom hsym
    (IsLeftSliceRegularOn.regularConj hdom hsym hf) hq hfs_c
  have hprod : regularConj (regularConj f) q * regularConj f (sliceQuotientMap (regularConj f) q) =
      sliceSymmetrize (regularConj f) q := by
    simpa [sliceMul_def, sliceQuotientMap_def] using
      sliceMul_regularConj_comm hdom hsym (IsLeftSliceRegularOn.regularConj hdom hsym hf) hq
  have hTfcU : sliceQuotientMap (regularConj f) q ∈ U :=
    hsym hq (sliceQuotientMap_mem_sAxialSphere (left_ne_zero_of_mul (hprod.symm ▸ hfs_c)))
  rwa [sliceQuotientMap_def,
    regularConj_regularConj hdom hsym (IsLeftSliceRegularOn.regularConj hdom hsym hf) hTfcU] at h

/-- On any axially symmetric slice domain $U$, the norm $\|f^s(p)\|$ of the symmetrization is
constant along each axial $2$-sphere $[q] \subseteq U$. -/
theorem norm_sliceSymmetrize_eq_of_mem_sAxialSphere {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q p : ℍ} (hq : q ∈ U) (hp : p ∈ sAxialSphere q) :
    ‖sliceSymmetrize f p‖ = ‖sliceSymmetrize f q‖ := by
  obtain ⟨I, hI, hIq⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed q
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_imaginaryUnitSphere_orthogonal I
  obtain ⟨K, hK, hKp⟩ := exists_mem_imaginaryUnitSphere_sliceEmbed p
  have hp_re : p.re = q.re := (mem_sAxialSphere_iff.mp hp).1
  have hp_norm : ‖p‖ = ‖q‖ := (mem_sAxialSphere_iff.mp hp).2
  have hp_im : ‖p.im‖ = ‖q.im‖ := by
    have hns : normSq p = normSq q := by
      rw [normSq_eq_norm_mul_self, normSq_eq_norm_mul_self, hp_norm]
    have hns_im : ∀ x : ℍ, normSq x = x.re ^ 2 + ‖x.im‖ ^ 2 := fun x ↦ by
      rw [show ‖x.im‖ ^ 2 = normSq x.im by rw [normSq_eq_norm_mul_self, sq],
        normSq_def', normSq_def']
      simp; ring
    rw [hns_im p, hns_im q, hp_re] at hns
    nlinarith [norm_nonneg p.im, norm_nonneg q.im]
  set z : ℂ := ⟨q.re, ‖q.im‖⟩
  have hz : z ∈ slicePreimage I U := by simpa [z, mem_slicePreimage_iff, hIq] using hq
  have hsz : star z ∈ slicePreimage I U := (star_mem_slicePreimage_iff hsym hI).mpr hz
  have hKp' : sliceEmbed K z = p := by simpa [z, hp_re, hp_im] using hKp
  set w : ℂ := sliceSplitFst f hI hJ hIJ z * star (sliceSplitFst f hI hJ hIJ (star z)) +
      sliceSplitSnd f hI hJ hIJ z * star (sliceSplitSnd f hI hJ hIJ (star z))
  have hfs_z : sliceSymmetrize f (sliceEmbed I z) = sliceEmbed I w :=
    sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hz
  have hfs_sz : sliceSymmetrize f (sliceEmbed I (star z)) = sliceEmbed I (star w) := by
    rw [sliceSymmetrize_sliceEmbed hdom hsym hf hI hJ hIJ hsz, star_star]
    congr 1
    simp only [w, star_add, star_mul, star_star]
  have hzK : z ∈ slicePreimage K U := by
    rwa [slicePreimage_eq_of_isAxiallySymmetric hsym hK hI]
  have hrep := leftSliceRegular_representation_formula hdom hsym
    (IsLeftSliceRegularOn.sliceSymmetrize hdom hsym hf) hK hI hzK
  rw [hKp', hfs_z, hfs_sz] at hrep
  have hadd : (2⁻¹ : ℝ) • (sliceEmbed I w + sliceEmbed I (star w)) = (w.re : ℍ) := by
    rw [← sliceEmbed_add, show w + star w = ((2 * w.re : ℝ) : ℂ) by
      apply Complex.ext <;> simp [two_mul], sliceEmbed_coe_real, ← coe_mul_eq_smul, ← coe_mul]
    congr 1; ring
  have hsub : (2⁻¹ : ℝ) • (I * (sliceEmbed I (star w) - sliceEmbed I w)) = (w.im : ℍ) := by
    rw [← sliceEmbed_sub, show star w - w = ⟨0, -(2 * w.im)⟩ by
      apply Complex.ext <;> simp [two_mul]; ring, sliceEmbed_def]
    change (2⁻¹ : ℝ) • (I * ((0 : ℝ) + (-(2 * w.im)) • I)) = (w.im : ℍ)
    rw [coe_zero, zero_add, neg_smul, mul_neg, mul_smul_comm, ← sq,
      sq_eq_neg_one_of_mem_imaginaryUnitSphere hI, smul_neg, smul_smul, smul_neg, neg_neg,
      show (2⁻¹ : ℝ) * (2 * w.im) = w.im by ring, ← coe_mul_eq_smul, mul_one]
  have hfs_p : sliceSymmetrize f p = sliceEmbed K w := by
    rw [hrep, hadd, show (2⁻¹ : ℝ) • (K * (I * (sliceEmbed I (star w) - sliceEmbed I w))) =
        K * ((2⁻¹ : ℝ) • (I * (sliceEmbed I (star w) - sliceEmbed I w))) by
      rw [← mul_smul_comm], hsub,
      show K * (w.im : ℍ) = w.im • K by rw [← coe_commutes w.im K, coe_mul_eq_smul],
      sliceEmbed_def]
  rw [hfs_p, ← hIq, hfs_z, norm_sliceEmbed hK, norm_sliceEmbed hI]

/-- If $f^s(q) \ne 0$, then $f^s(T_f(q)) \ne 0$. -/
theorem sliceSymmetrize_sliceQuotientMap_ne_zero {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U)
    {q : ℍ} (hq : q ∈ U) (hfs : sliceSymmetrize f q ≠ 0) :
    sliceSymmetrize f (sliceQuotientMap f q) ≠ 0 := by
  have hprod : regularConj f q * f (sliceQuotientMap f q) = sliceSymmetrize f q := by
    simpa [sliceMul_def, sliceQuotientMap_def] using sliceMul_regularConj_comm hdom hsym hf hq
  have hmem : sliceQuotientMap f q ∈ sAxialSphere q :=
    sliceQuotientMap_mem_sAxialSphere (left_ne_zero_of_mul (hprod.symm ▸ hfs))
  rw [← norm_ne_zero_iff, norm_sliceSymmetrize_eq_of_mem_sAxialSphere hdom hsym hf hq hmem]
  exact norm_ne_zero_iff.mpr hfs

/-- $T_f$ maps $U \setminus Z_{f^s}$ into $U \setminus Z_{f^s}$. -/
theorem mapsTo_sliceQuotientMap {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) :
    MapsTo (sliceQuotientMap f)
      {q ∈ U | sliceSymmetrize f q ≠ 0} {q ∈ U | sliceSymmetrize f q ≠ 0} := by
  rintro q ⟨hq, hfs⟩
  have hprod : regularConj f q * f (sliceQuotientMap f q) = sliceSymmetrize f q := by
    simpa [sliceMul_def, sliceQuotientMap_def] using sliceMul_regularConj_comm hdom hsym hf hq
  have hmem : sliceQuotientMap f q ∈ sAxialSphere q :=
    sliceQuotientMap_mem_sAxialSphere (left_ne_zero_of_mul (hprod.symm ▸ hfs))
  exact ⟨hsym hq hmem, sliceSymmetrize_sliceQuotientMap_ne_zero hdom hsym hf hq hfs⟩

/-- $T_{f^c}$ maps $U \setminus Z_{f^s}$ into $U \setminus Z_{f^s}$. -/
theorem mapsTo_sliceQuotientMap_regularConj {U : Set ℍ} (hdom : IsSliceDomain U)
    (hsym : IsAxiallySymmetric U) {f : ℍ → ℍ} (hf : IsLeftSliceRegularOn f U) :
    MapsTo (sliceQuotientMap (regularConj f))
      {q ∈ U | sliceSymmetrize f q ≠ 0} {q ∈ U | sliceSymmetrize f q ≠ 0} := by
  rintro q ⟨hq, hfs⟩
  have hfs_c : sliceSymmetrize (regularConj f) q ≠ 0 := by
    rwa [sliceSymmetrize_regularConj hdom hsym hf hq]
  have hmap := mapsTo_sliceQuotientMap hdom hsym
    (IsLeftSliceRegularOn.regularConj hdom hsym hf) ⟨hq, hfs_c⟩
  refine ⟨hmap.1, ?_⟩
  rw [← sliceSymmetrize_regularConj hdom hsym hf hmap.1]
  exact hmap.2

/-- Every left slice-regular function on an open ball $B_{\mathbb{H}}(0, R)$ is real $C^\infty$
smooth on $B_{\mathbb{H}}(0, R)$ (being represented by a convergent real power series). -/
theorem IsLeftSliceRegularOn.contDiffOn_ball {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) :
    ContDiffOn ℝ (⊤ : ℕ∞) f (ball (0 : ℍ) R) := by
  let p : FormalMultilinearSeries ℝ ℍ ℍ := fun k ↦
    ((ContinuousLinearMap.mul ℝ ℍ).flip (sliceTaylorCoeff f k)).compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℍ)
  have hp_apply : ∀ k : ℕ, ∀ q : ℍ, p k (fun _ ↦ q) = q ^ k * sliceTaylorCoeff f k := by
    intro k q
    change ((ContinuousLinearMap.mul ℝ ℍ).flip (sliceTaylorCoeff f k))
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℍ fun _ ↦ q) = q ^ k * sliceTaylorCoeff f k
    have hpow : (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℍ fun _ ↦ q) = q ^ k := by
      simp
    rw [hpow]
    rfl
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ ‖sliceTaylorCoeff f k‖ := by
    intro k
    calc ‖p k‖ ≤ ‖(ContinuousLinearMap.mul ℝ ℍ).flip (sliceTaylorCoeff f k)‖ *
            ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℍ‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖sliceTaylorCoeff f k‖ * 1 := by
          rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin]
          refine mul_le_mul_of_nonneg_right ?_ zero_le_one
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
          change ‖x * sliceTaylorCoeff f k‖ ≤ ‖sliceTaylorCoeff f k‖ * ‖x‖
          rw [norm_mul, mul_comm]
      _ = ‖sliceTaylorCoeff f k‖ := mul_one _
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨r', rfl⟩ : ∃ r' : NNReal, (r' : ENNReal) = r :=
      ⟨r.toNNReal, ENNReal.coe_toNNReal (ne_top_of_lt (hr.trans_le le_top))⟩
    have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr
    have hsum_top : Summable (fun k : ℕ ↦ ‖sliceTaylorCoeff f k‖ * (r' : ℝ) ^ k) :=
      summable_norm_sliceTaylorCoeff_mul_pow hR hf r'.2 hr'_lt
    have hsum_p : Summable (fun k : ℕ ↦ ‖p k‖ * (r' : ℝ) ^ k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ mul_le_mul_of_nonneg_right (hp_norm k) (pow_nonneg r'.2 k)) hsum_top
    exact p.le_radius_of_summable hsum_p
  have hfps : HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R) :=
    { r_le := hrad
      r_pos := ENNReal.ofReal_pos.mpr hR
      hasSum := fun {y} hy ↦ by
        have hy_ball : y ∈ ball (0 : ℍ) R := by
          simpa [Metric.mem_eball, edist_zero_right, Metric.mem_ball, dist_zero_right,
            ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] using hy
        simpa only [zero_add, hp_apply] using hasSum_sliceTaylorCoeff hR hf hy_ball }
  have hcd := hfps.analyticOnNhd.contDiffOn_of_completeSpace (n := (⊤ : ℕ∞))
  convert hcd using 1
  ext q
  simp only [Metric.mem_ball, dist_zero_right, Metric.mem_eball, edist_zero_right,
    ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR]

private lemma contDiffOn_quaternion_inv {s : Set ℍ} {g : ℍ → ℍ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g s) (hne : ∀ q ∈ s, g q ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ (g q)⁻¹) s := by
  let reCLM : ℍ →L[ℝ] ℝ :=
    ⟨⟨⟨fun q : ℍ ↦ q.re, Quaternion.re_add⟩, fun r x ↦ by simp⟩, Quaternion.continuous_re⟩
  let imICLM : ℍ →L[ℝ] ℝ :=
    ⟨⟨⟨fun q : ℍ ↦ q.imI, Quaternion.imI_add⟩, fun r x ↦ by simp⟩, Quaternion.continuous_imI⟩
  let imJCLM : ℍ →L[ℝ] ℝ :=
    ⟨⟨⟨fun q : ℍ ↦ q.imJ, Quaternion.imJ_add⟩, fun r x ↦ by simp⟩, Quaternion.continuous_imJ⟩
  let imKCLM : ℍ →L[ℝ] ℝ :=
    ⟨⟨⟨fun q : ℍ ↦ q.imK, Quaternion.imK_add⟩, fun r x ↦ by simp⟩, Quaternion.continuous_imK⟩
  let starCLM : ℍ →L[ℝ] ℍ :=
    ⟨⟨⟨star, star_add⟩, fun r x ↦ by ext <;> simp⟩, continuous_star⟩
  have hfun : (fun q ↦ (g q)⁻¹) =
      fun q ↦ (reCLM (g q) * reCLM (g q) + imICLM (g q) * imICLM (g q) +
        imJCLM (g q) * imJCLM (g q) + imKCLM (g q) * imKCLM (g q))⁻¹ • starCLM (g q) := by
    funext q
    rw [inv_def, normSq_def']
    simp only [sq]
    rfl
  rw [hfun]
  have hre : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ reCLM (g q)) s := reCLM.contDiff.comp_contDiffOn hg
  have hi : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ imICLM (g q)) s := imICLM.contDiff.comp_contDiffOn hg
  have hj : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ imJCLM (g q)) s := imJCLM.contDiff.comp_contDiffOn hg
  have hk : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ imKCLM (g q)) s := imKCLM.contDiff.comp_contDiffOn hg
  have hns : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q ↦ reCLM (g q) * reCLM (g q) + imICLM (g q) * imICLM (g q) +
        imJCLM (g q) * imJCLM (g q) + imKCLM (g q) * imKCLM (g q)) s :=
    (((hre.mul hre).add (hi.mul hi)).add (hj.mul hj)).add (hk.mul hk)
  have hns_ne : ∀ q ∈ s,
      reCLM (g q) * reCLM (g q) + imICLM (g q) * imICLM (g q) +
        imJCLM (g q) * imJCLM (g q) + imKCLM (g q) * imKCLM (g q) ≠ 0 := fun q hq ↦ by
    have hEq : reCLM (g q) * reCLM (g q) + imICLM (g q) * imICLM (g q) +
        imJCLM (g q) * imJCLM (g q) + imKCLM (g q) * imKCLM (g q) = normSq (g q) := by
      rw [normSq_def']; simp only [sq]; rfl
    rw [hEq, normSq_eq_norm_mul_self]
    exact mul_ne_zero (norm_ne_zero_iff.mpr (hne q hq)) (norm_ne_zero_iff.mpr (hne q hq))
  have hstar : ContDiffOn ℝ (⊤ : ℕ∞) (fun q ↦ starCLM (g q)) s :=
    starCLM.contDiff.comp_contDiffOn hg
  exact (hns.inv hns_ne).smul hstar

/-- Smoothness of the slice quotient conjugation map $T_f$ on $B_{\mathbb{H}}(0, R) \setminus
Z_{f^s}$. -/
theorem contDiffOn_sliceQuotientMap {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sliceQuotientMap f)
      {q ∈ ball (0 : ℍ) R | sliceSymmetrize f q ≠ 0} := by
  have hdom : IsSliceDomain (ball (0 : ℍ) R) := by
    simpa using isSliceDomain_ball_coe_real (c := 0) hR
  have hsym : IsAxiallySymmetric (ball (0 : ℍ) R) := by
    simpa using isAxiallySymmetric_ball_coe_real 0 R
  have hfc_cd : ContDiffOn ℝ (⊤ : ℕ∞) (regularConj f)
      {q ∈ ball (0 : ℍ) R | sliceSymmetrize f q ≠ 0} :=
    (IsLeftSliceRegularOn.contDiffOn_ball hR
      (IsLeftSliceRegularOn.regularConj hdom hsym hf)).mono (fun _ hq ↦ hq.1)
  have hfc_ne : ∀ q ∈ {q ∈ ball (0 : ℍ) R | sliceSymmetrize f q ≠ 0}, regularConj f q ≠ 0 := by
    rintro q ⟨hq, hfs⟩
    have hprod : regularConj f q * f (sliceQuotientMap f q) = sliceSymmetrize f q := by
      simpa [sliceMul_def, sliceQuotientMap_def] using sliceMul_regularConj_comm hdom hsym hf hq
    exact left_ne_zero_of_mul (hprod.symm ▸ hfs)
  have hfun : sliceQuotientMap f = fun q ↦ (regularConj f q)⁻¹ * q * regularConj f q :=
    funext (sliceQuotientMap_def f)
  rw [hfun]
  exact ((contDiffOn_quaternion_inv hfc_cd hfc_ne).mul contDiffOn_id).mul hfc_cd

/-- Smoothness of the inverse slice quotient conjugation map $T_{f^c}$ on
$B_{\mathbb{H}}(0, R) \setminus Z_{f^s}$. -/
theorem contDiffOn_sliceQuotientMap_regularConj {R : ℝ} (hR : 0 < R) {f : ℍ → ℍ}
    (hf : IsLeftSliceRegularOn f (ball (0 : ℍ) R)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sliceQuotientMap (regularConj f))
      {q ∈ ball (0 : ℍ) R | sliceSymmetrize f q ≠ 0} := by
  have hdom : IsSliceDomain (ball (0 : ℍ) R) := by
    simpa using isSliceDomain_ball_coe_real (c := 0) hR
  have hsym : IsAxiallySymmetric (ball (0 : ℍ) R) := by
    simpa using isAxiallySymmetric_ball_coe_real 0 R
  have hcd := contDiffOn_sliceQuotientMap hR (IsLeftSliceRegularOn.regularConj hdom hsym hf)
  convert hcd using 1
  ext q
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hq
  rw [sliceSymmetrize_regularConj hdom hsym hf hq]

end PowerSeriesAndAlgebra

end Quaternion
