module
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceSolver
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
/-! # Half-Space 3D Neumann Resolvent in $L^q(\mathbb{R}^3_+)$
$\lambda$-uniform ($\lambda > 0$, $1 < q < \infty$) $W^{2,q}(\mathbb{R}^3_+)$ theory for
$(\lambda - \Delta) v = f$ in $\mathbb{R}^3_+$, $\partial_{x_3} v|_{x_3 = 0} = G_N$:
`halfSpaceNeumann_compat`, `ae_eq_zero_of_halfSpace_neumann`,
`exists_halfSpace_neumann_resolvent`, and `exists_halfSpace_neumann_apriori`. -/
public section
noncomputable section
namespace TauCeti.PDE
open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform
open scoped Laplacian
/-! ### Section 1: Half-Space Geometry, Signed Extensions, and Half-Space IBP -/
section HalfSpaceGeometry
/-- The open upper half-space $\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 \mid x_3 > 0\}$. -/
def halfSpace3 : Set Euclid3 := {x : Euclid3 | 0 < x 2}
@[simp] lemma mem_halfSpace3_iff (x : Euclid3) : x ∈ halfSpace3 ↔ 0 < x 2 := Iff.rfl
lemma isOpen_halfSpace3 : IsOpen halfSpace3 :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2)
lemma measurableSet_halfSpace3 : MeasurableSet halfSpace3 := isOpen_halfSpace3.measurableSet
/-- Weak variational formulation of the half-space Neumann resolvent problem
$(\lambda - \Delta) v = f$ on $\mathbb{R}^3_+$ with $\partial_2 v|_{x_2 = 0} = G_N|_{x_2 = 0}$. -/
def IsHalfSpaceNeumannResolvent (lam : ℝ) (f G_N : Euclid3 → ℂ) (DG_N : Euclid3 → Vec3C)
    (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) : Prop :=
  HasWeakGradScalarOn halfSpace3 v Dv ∧ HasWeakGradScalarOn halfSpace3 G_N DG_N ∧
  ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
    ∫ x in halfSpace3,
      ((lam : ℂ) * v x * (φ x : ℂ) + ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) =
    ∫ x in halfSpace3,
      (f x * (φ x : ℂ) + DG_N x 2 * (φ x : ℂ) + G_N x * (partialDerivReal 2 φ x : ℂ))
@[simp] lemma isHalfSpaceNeumannResolvent_zero (lam : ℝ) :
    IsHalfSpaceNeumannResolvent lam 0 0 0 0 0 :=
  ⟨fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun k ↦ ⟨hasMultiIndexWeakDeriv_zero_fun _ _, hasMultiIndexWeakDeriv_zero_fun _ _⟩,
    fun _ _ ↦ by simp⟩
private abbrev μHs : Measure Euclid3 := volume.restrict halfSpace3
private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q
private lemma ofReal_q_gt_one {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
private def reflect3 : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun x := WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -x 2 else x j
  invFun x := WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -x 2 else x j
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' c x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]; simp
private lemma reflect3_apply (x : Euclid3) (j : Fin 3) :
    reflect3 x j = if j = 2 then -x 2 else x j := rfl
private lemma reflect3_invol (x : Euclid3) : reflect3 (reflect3 x) = x := reflect3.left_inv x
private lemma integral_comp_reflect3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Euclid3 → E) : ∫ x : Euclid3, g (reflect3 x) = ∫ x : Euclid3, g x :=
  reflect3.measurePreserving.integral_comp' (f := reflect3.toHomeomorph.toMeasurableEquiv) g
private lemma volume_hyperplane_zero : (volume : Measure Euclid3) {x : Euclid3 | x 2 = 0} = 0 := by
  let S : Submodule ℝ Euclid3 :=
    LinearMap.ker (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap
  exact Measure.addHaar_submodule volume S fun htop ↦ by
    have h1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := by
      change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S; rw [htop]; exact Submodule.mem_top
    simp at h1
private lemma ae_coord2_ne_zero : ∀ᵐ x : Euclid3 ∂volume, x 2 ≠ 0 := by
  rw [ae_iff]; simpa using volume_hyperplane_zero
private def signedExt (s : ℂ) (f : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  if 0 < x 2 then f x else s * f (reflect3 x)
private abbrev evenExt (f : Euclid3 → ℂ) : Euclid3 → ℂ := signedExt 1 f
private abbrev oddExt (f : Euclid3 → ℂ) : Euclid3 → ℂ := signedExt (-1) f
private lemma signedExt_of_mem {s : ℂ} {f : Euclid3 → ℂ} {x : Euclid3} (hx : x ∈ halfSpace3) :
    signedExt s f x = f x := by simp [signedExt, show 0 < x 2 from hx]
private lemma signedExt_ae_reflect {s : ℂ} (hs : s * s = 1) (f : Euclid3 → ℂ) :
    (fun x ↦ signedExt s f (reflect3 x)) =ᵐ[volume] fun x ↦ s * signedExt s f x := by
  filter_upwards [ae_coord2_ne_zero] with x hx
  simp only [signedExt, reflect3_apply, ↓reduceIte, Left.neg_pos_iff, reflect3_invol]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [hlt, not_lt.mpr hlt.le, ← mul_assoc, hs]
  · simp [hgt, not_lt.mpr hgt.le]
private lemma evenExt_ae_even (f : Euclid3 → ℂ) :
    (fun x ↦ evenExt f (reflect3 x)) =ᵐ[volume] evenExt f := by
  simpa [evenExt] using signedExt_ae_reflect (s := 1) (by ring) f
private lemma oddExt_ae_odd (f : Euclid3 → ℂ) :
    (fun x ↦ oddExt f (reflect3 x)) =ᵐ[volume] fun x ↦ -oddExt f x := by
  simpa [oddExt] using signedExt_ae_reflect (s := -1) (by ring) f
private abbrev halfSpace3Neg : Set Euclid3 := {x : Euclid3 | x 2 < 0}
private lemma measurableSet_halfSpace3Neg : MeasurableSet halfSpace3Neg :=
  (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const).measurableSet
private lemma integral_univ_eq_halfSpace_add_reflect {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Euclid3 → E} (hg : Integrable g (volume : Measure Euclid3)) :
    ∫ x : Euclid3, g x = (∫ x in halfSpace3, g x) + ∫ x in halfSpace3, g (reflect3 x) := by
  have hunion : (halfSpace3 ∪ halfSpace3Neg : Set Euclid3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_halfSpace3_iff, halfSpace3Neg,
        mem_ofPred_eq, not_or, not_lt] at hx; exact le_antisymm hx.1 hx.2) volume_hyperplane_zero⟩
  have hdisj : Disjoint halfSpace3 halfSpace3Neg :=
    Set.disjoint_left.mpr fun x (h1 : 0 < x 2) (h2 : x 2 < 0) ↦ not_lt.mpr h1.le h2
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union hdisj measurableSet_halfSpace3Neg hg.integrableOn hg.integrableOn]
  congr 1
  have hmp : MeasurePreserving reflect3 μHs (volume.restrict halfSpace3Neg) := by
    simpa [show reflect3 ⁻¹' halfSpace3Neg = halfSpace3 by ext x; simp [reflect3_apply]] using
      reflect3.measurePreserving.restrict_preimage measurableSet_halfSpace3Neg
  exact (hmp.integral_comp' (f := reflect3.toHomeomorph.toMeasurableEquiv) (g := g)).symm
private lemma memLp_signedExt {s : ℂ} (hs : ‖s‖ = 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μHs) :
    MemLp (signedExt s f) p (volume : Measure Euclid3) ∧
      eLpNorm (signedExt s f) p volume ≤ 2 * eLpNorm f p μHs := by
  have h1 := (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hf
  have hmp : MeasurePreserving reflect3 (volume.restrict halfSpace3Neg) μHs := by
    simpa [show reflect3 ⁻¹' halfSpace3 = halfSpace3Neg by ext x; simp [reflect3_apply]] using
      reflect3.measurePreserving.restrict_preimage measurableSet_halfSpace3
  have h2 := (memLp_indicator_iff_restrict measurableSet_halfSpace3Neg.nullMeasurableSet).mpr
    ((hf.comp_measurePreserving hmp).const_mul s)
  have hae : (halfSpace3.indicator f + halfSpace3Neg.indicator (fun x ↦ s * f (reflect3 x)))
      =ᵐ[volume] signedExt s f := by
    filter_upwards [ae_coord2_ne_zero] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [signedExt, halfSpace3, hlt, not_lt.mpr hlt.le]
    · simp [signedExt, halfSpace3, hgt, not_lt.mpr hgt.le]
  refine ⟨(h1.add h2).ae_eq hae, by
    rw [← eLpNorm_congr_ae hae]
    exact (eLpNorm_add_le hp).trans_eq (by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3Neg.nullMeasurableSet,
        show (fun x ↦ s * f (reflect3 x)) = s • (f ∘ reflect3) from rfl, eLpNorm_const_smul,
        ← ofReal_norm, hs, ENNReal.ofReal_one, one_mul,
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp, two_mul])⟩
private lemma lpNorm_signedExt_le {s : ℂ} (hs : ‖s‖ = 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μHs) :
    lpNorm (signedExt s f) p volume ≤ 2 * lpNorm f p μHs := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top)
    (memLp_signedExt hs hp hf).2
private lemma partialDerivReal_comp_reflect3 {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin 3) (x : Euclid3) : partialDerivReal k (φ ∘ reflect3) x =
      (if k = 2 then (-1 : ℝ) else 1) * partialDerivReal k φ (reflect3 x) := by
  have hc := (hφ.differentiable (by simp) (reflect3 x)).hasFDerivAt.comp x
    reflect3.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [partialDerivReal_apply, partialDerivReal_apply, hc.fderiv, ContinuousLinearMap.comp_apply]
  have he : reflect3 (EuclideanSpace.single k (1 : ℝ)) =
      (if k = 2 then (-1 : ℝ) else 1) • EuclideanSpace.single k (1 : ℝ) := by
    ext j; fin_cases k <;> fin_cases j <;> simp [reflect3_apply]
  change (fderiv ℝ φ (reflect3 x)) (reflect3 (EuclideanSpace.single k (1 : ℝ))) = _
  rw [he, map_smul, smul_eq_mul]
private lemma secondPartialDeriv_comp_reflect3 {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin 3) (x : Euclid3) :
    multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) (φ ∘ reflect3) x =
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ (reflect3 x) := by
  have h1 : partialDerivReal k (φ ∘ reflect3) =
      fun y ↦ (if k = 2 then (-1 : ℝ) else 1) * partialDerivReal k φ (reflect3 y) :=
    funext fun y ↦ partialDerivReal_comp_reflect3 hφ k y
  have hcd_p : ContDiff ℝ ∞ (partialDerivReal k φ) := by
    simpa [multiIndexPartialDeriv_unitMultiIndex] using
      contDiff_multiIndexPartialDeriv (unitMultiIndex k) hφ
  have hcd_r : ContDiff ℝ ∞ (φ ∘ reflect3) := hφ.comp reflect3.toContinuousLinearEquiv.contDiff
  have hfd : HasFDerivAt
      (fun y ↦ (if k = 2 then (-1 : ℝ) else 1) * partialDerivReal k φ (reflect3 y))
      ((if k = 2 then (-1 : ℝ) else 1) • fderiv ℝ (partialDerivReal k φ ∘ reflect3) x) x :=
    ((hcd_p.comp reflect3.toContinuousLinearEquiv.contDiff).differentiable (by simp) x
      |>.hasFDerivAt).const_mul _
  rw [congrFun (multiIndexPartialDeriv_add _ _ hcd_r) x,
    congrFun (multiIndexPartialDeriv_add _ _ hφ) (reflect3 x),
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex, h1,
    partialDerivReal_apply, hfd.fderiv, smul_apply, smul_eq_mul, ← partialDerivReal_apply,
    partialDerivReal_comp_reflect3 hcd_p k x]
  split_ifs <;> ring
private lemma isSmoothCompactSupportedOn_comp_reflect3 {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    IsSmoothCompactSupportedOn Set.univ (φ ∘ reflect3) :=
  ⟨hφ.1.comp_homeomorph reflect3.toHomeomorph,
    hφ.2.1.comp reflect3.toContinuousLinearEquiv.contDiff, subset_univ _⟩
private lemma memLp_cc_ofReal (s : ℝ) {g : Euclid3 → ℝ}
    (hg : IsSmoothCompactSupportedOn Set.univ g) :
    MemLp (fun x ↦ (g x : ℂ)) (pQ (s / (s - 1))) (volume : Measure Euclid3) :=
  (Complex.continuous_ofReal.comp hg.2.1.continuous).memLp_of_hasCompactSupport
    (hg.1.comp_left Complex.ofReal_zero)
private lemma integrableOn_mul_halfSpace3 {q : ℝ} (hq : 1 < q) {u g : Euclid3 → ℂ}
    (hu : MemLp u (pQ q) μHs) (hg : MemLp g (pQ (q / (q - 1))) μHs) :
    Integrable (fun x ↦ u x * g x) μHs := by
  have hi := (norm_integral_mul_le_lpNorm_mul hq
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hu)
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hg)).1
  rwa [show (fun x ↦ halfSpace3.indicator u x * halfSpace3.indicator g x) =
      halfSpace3.indicator (fun x ↦ u x * g x) by
        ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx],
    integrable_indicator_iff measurableSet_halfSpace3] at hi
private lemma integrableOn_mul_cc_hs {q : ℝ} (hq : 1 < q) {u : Euclid3 → ℂ}
    (hu : MemLp u (pQ q) μHs) {g : Euclid3 → ℝ} (hg : IsSmoothCompactSupportedOn Set.univ g) :
    Integrable (fun x ↦ u x * (g x : ℂ)) μHs :=
  integrableOn_mul_halfSpace3 hq hu ((memLp_cc_ofReal q hg).restrict halfSpace3)
private lemma halfSpace_ibp_cc {q : ℝ} (hq : 1 < q) {k : Fin 3} {u w : Euclid3 → ℂ}
    (hwd : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u w)
    (hu : MemLp u (pQ q) μHs) (hw : MemLp w (pQ q) μHs) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) (hvan : k ≠ 2 ∨ ∀ x : Euclid3, x 2 = 0 → φ x = 0) :
    ∫ x in halfSpace3, u x * (partialDerivReal k φ x : ℂ) =
      -∫ x in halfSpace3, w x * (φ x : ℂ) := by
  let cut (n : ℕ) (x : Euclid3) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * x 2 - 1)
  have hcut_cd (n : ℕ) : ContDiff ℝ ∞ (cut n) := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff).sub
      contDiff_const)
  have hcut_pk (n : ℕ) (x : Euclid3) : partialDerivReal k (cut n) x =
      if k = 2 then ((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * x 2 - 1)
      else 0 := by
    have hfd : HasFDerivAt (cut n)
        (deriv Real.smoothTransition (((n : ℝ) + 1) * x 2 - 1) •
          (((n : ℝ) + 1) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousLinearMap)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul
        ((n : ℝ) + 1)).sub_const 1).smoothTransition
    rw [partialDerivReal_apply, hfd.fderiv]
    by_cases hk : k = 2
    · subst hk; simp [EuclideanSpace.proj, mul_comm]
    · fin_cases k <;> simp_all [EuclideanSpace.proj]
  have htest (n : ℕ) : IsSmoothCompactSupportedOn halfSpace3 (fun x ↦ cut n x * φ x) := by
    refine ⟨hφ.1.mul_left, (hcut_cd n).mul hφ.2.1, (closure_minimal (fun x hx ↦ ?_)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))).trans
      fun x hx ↦ lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx⟩
    by_contra hnot
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (lt_of_not_ge hnot)
    exact hx (by simp [cut, Real.smoothTransition.zero_of_nonpos
      (show ((n : ℝ) + 1) * x 2 - 1 ≤ 0 by linarith)])
  have hint_main := integrableOn_mul_cc_hs hq hu (hφ.partialDerivReal k)
  have hint_w := integrableOn_mul_cc_hs hq hw hφ
  have hcd_pk (n : ℕ) : ContDiff ℝ ∞ (partialDerivReal k (cut n)) := by
    simpa [multiIndexPartialDeriv_unitMultiIndex] using
      contDiff_multiIndexPartialDeriv (unitMultiIndex k) (hcut_cd n)
  have hint_err (n : ℕ) : Integrable (fun x ↦ u x * ((partialDerivReal k (cut n) x * φ x : ℝ) : ℂ))
      μHs := integrableOn_mul_cc_hs hq hu ⟨hφ.1.mul_left, (hcd_pk n).mul hφ.2.1, subset_univ _⟩
  have hcut_le (n : ℕ) (v : Euclid3 → ℂ) (x : Euclid3) : ‖(cut n x : ℂ) * v x‖ ≤ ‖v x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hint_cut (n : ℕ) (v : Euclid3 → ℂ) (hv : Integrable v (volume.restrict halfSpace3)) :
      Integrable (fun x ↦ (cut n x : ℂ) * v x) (volume.restrict halfSpace3) :=
    hv.norm.mono' ((Complex.continuous_ofReal.comp (hcut_cd n).continuous).aestronglyMeasurable.mul
      hv.aestronglyMeasurable) (Eventually.of_forall (hcut_le n v))
  have htend_cut (v : Euclid3 → ℂ) (hv : Integrable v (volume.restrict halfSpace3)) :
      Tendsto (fun n : ℕ ↦ ∫ x in halfSpace3, (cut n x : ℂ) * v x) atTop
        (𝓝 (∫ x in halfSpace3, v x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖v x‖)
      (fun n ↦ (hint_cut n v hv).aestronglyMeasurable) hv.norm (fun n ↦ Eventually.of_forall
        (hcut_le n v)) ((ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ by
        have hct : Tendsto (fun n : ℕ ↦ cut n x) atTop (𝓝 1) := tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 / x 2))] with n hn
          have hlt := (div_lt_iff₀ hx).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn))
          exact (Real.smoothTransition.one_of_one_le (by nlinarith [hx])).symm)
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hct).mul
          (tendsto_const_nhds (x := v x)))
  have hpair (n : ℕ) : (∫ x in halfSpace3, (cut n x : ℂ) * (u x * (partialDerivReal k φ x : ℂ))) +
        (∫ x in halfSpace3, u x * ((partialDerivReal k (cut n) x * φ x : ℝ) : ℂ)) =
        -∫ x in halfSpace3, (cut n x : ℂ) * (w x * (φ x : ℂ)) := by
    have hp := hwd.setIntegral_mul_eq (htest n)
    have habs : multiIndexAbs (unitMultiIndex k) = 1 := by simp [multiIndexAbs, unitMultiIndex]
    simp only [multiIndexPartialDeriv_unitMultiIndex, habs, pow_one, neg_one_mul] at hp
    rw [← integral_add (hint_cut n _ hint_main) (hint_err n)]
    refine Eq.trans ?_ (hp.trans (by congr 2; ext x; rw [Complex.ofReal_mul]; ring))
    congr 1; ext x
    have hprod : partialDerivReal k (fun y ↦ cut n y * φ y) x =
        cut n x * partialDerivReal k φ x + partialDerivReal k (cut n) x * φ x := by
      rw [show (fun y ↦ cut n y * φ y) = cut n * φ from rfl, partialDerivReal_apply,
        (((hcut_cd n).differentiable (by simp) x).hasFDerivAt.mul
          (hφ.2.1.differentiable (by simp) x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply]; ring
    rw [hprod, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have herr_tend : Tendsto (fun n : ℕ ↦
      ∫ x in halfSpace3, u x * ((partialDerivReal k (cut n) x * φ x : ℝ) : ℂ)) atTop (𝓝 0) := by
    by_cases hk : k = 2
    swap; · simp_rw [hcut_pk, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; simp
    have hφ0 := hvan.resolve_left (not_not.mpr hk)
    obtain ⟨K_tr, hK_tr⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    obtain ⟨M, hM⟩ := ((hφ.partialDerivReal 2).1).exists_bound_of_continuous
      (hφ.partialDerivReal 2).2.1.continuous
    rw [show (0 : ℂ) = ∫ _ in halfSpace3, (0 : ℂ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * K_tr * max M 0) *
        ‖u x * ((tsupport φ).indicator (fun _ ↦ (1 : ℂ)) x)‖)
      (fun n ↦ (hint_err n).aestronglyMeasurable) ((integrableOn_mul_halfSpace3 hq hu
        ((memLp_indicator_const _ hφ.1.isCompact.measurableSet.nullMeasurableSet (1 : ℂ)
          (Or.inr hφ.1.isCompact.measure_lt_top.ne)).restrict halfSpace3)).norm.const_mul _)
      (fun n ↦ (ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_)
      ((ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ ?_)
    · rw [hcut_pk]; simp only [hk, ↓reduceIte]
      have hK0 : 0 ≤ K_tr := (norm_nonneg _).trans (hK_tr 0)
      by_cases hxK : x ∈ tsupport φ
      · rw [indicator_of_mem hxK, mul_one, norm_mul, Complex.norm_real, norm_mul, norm_mul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
        by_cases hgt : 1 < ((n : ℝ) + 1) * x 2 - 1
        · rw [Real.smoothTransition.deriv_of_one_lt hgt, norm_zero, mul_zero, zero_mul, mul_zero]
          positivity
        · have hφ_le : ‖φ x‖ ≤ max M 0 * x 2 := by
            let x0 := euclideanSplitJoin (tangentialCoord x) 0
            let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
            have hγd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ (x0 + r • e2))
                (partialDerivReal 2 φ (x0 + s • e2)) s :=
              (hφ.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
                (by simpa using ((hasDerivAt_id s).smul_const e2).const_add x0)
            have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := max M 0)
              (fun s _ ↦ (hγd s).differentiableAt)
              (fun s _ ↦ by rw [(hγd s).deriv]; exact (hM _).trans (le_max_left M 0))
              (convex_Icc (0 : ℝ) (x 2)) (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le)
            rw [show φ (x0 + (0 : ℝ) • e2) = 0 by
                rw [zero_smul, add_zero]; exact hφ0 x0 (by simp [x0, euclideanSplitJoin_apply]),
              show x0 + x 2 • e2 = x by
                ext j; fin_cases j <;> simp [x0, e2, euclideanSplitJoin_apply,
                  tangentialCoord_apply],
              sub_zero, sub_zero, Real.norm_of_nonneg hx.le] at hmvt; exact hmvt
          rw [mul_comm (2 * K_tr * max M 0)]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have : ((n : ℝ) + 1) * ‖deriv Real.smoothTransition (((n : ℝ) + 1) * x 2 - 1)‖ *
              ‖φ x‖ ≤ ((n : ℝ) + 1) * K_tr * (max M 0 * x 2) := by gcongr; exact hK_tr _
          nlinarith [le_of_not_gt hgt, mul_nonneg hK0 (le_max_right M 0)]
      · rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero, Complex.ofReal_zero, mul_zero,
          norm_zero]; positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 / x 2))] with n hn
      have hlt := (div_lt_iff₀ hx).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn))
      rw [hcut_pk]
      simp [hk, Real.smoothTransition.deriv_of_one_lt (by nlinarith [hx] :
        1 < ((n : ℝ) + 1) * x 2 - 1)]
  have hL := (htend_cut _ hint_main).add herr_tend
  rw [add_zero] at hL; exact tendsto_nhds_unique (hL.congr hpair) (htend_cut _ hint_w).neg
end HalfSpaceGeometry
/-! ### Section 2: Unconditional $L^q$–$L^r$ Compatibility and Uniqueness -/
section UniquenessAndCompat
private lemma ae_eq_of_distributional_resolvent_sum {q r : ℝ} (hq : 1 < q) (hr : 1 < r)
    {lam : ℝ} (hlam : 0 < lam) {u₁ u₂ : Euclid3 → ℂ}
    (hu₁ : MemLp u₁ (ENNReal.ofReal q) (volume : Measure Euclid3))
    (hu₂ : MemLp u₂ (ENNReal.ofReal r) (volume : Measure Euclid3))
    (hpde : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, (u₁ x - u₂ x) * ((lam : ℂ) * (φ x : ℂ) -
        ∑ k : Fin 3,
          (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ)) = 0) :
    u₁ =ᵐ[volume] u₂ := by
  let u : Euclid3 → ℂ := fun x ↦ u₁ x - u₂ x
  have hint_u (η : 𝓢(Euclid3, ℂ)) : Integrable (fun x ↦ u x * η x) volume :=
    ((norm_integral_mul_le_lpNorm_mul hq hu₁ (η.memLp _ volume)).1.sub
      (norm_integral_mul_le_lpNorm_mul hr hu₂ (η.memLp _ volume)).1).congr
      (Eventually.of_forall fun x ↦ by simp [u, sub_mul])
  have hcont_u : Continuous (fun η : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, u x * η x) := by
    rw [show (fun η : 𝓢(Euclid3, ℂ) ↦ ∫ x : Euclid3, u x * η x) =
        fun η ↦ (∫ x : Euclid3, u₁ x * η x) - ∫ x : Euclid3, u₂ x * η x from funext fun η ↦ by
      rw [← integral_sub (norm_integral_mul_le_lpNorm_mul hq hu₁ (η.memLp _ volume)).1
        (norm_integral_mul_le_lpNorm_mul hr hu₂ (η.memLp _ volume)).1]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [u, sub_mul])]
    exact (continuous_integral_mul_schwartz hq hu₁).sub (continuous_integral_mul_schwartz hr hu₂)
  let L : 𝓢(Euclid3, ℂ) →L[ℂ] 𝓢(Euclid3, ℂ) :=
    (lam : ℂ) • ContinuousLinearMap.id ℂ 𝓢(Euclid3, ℂ) -
      LineDeriv.laplacianCLM ℂ Euclid3 𝓢(Euclid3, ℂ)
  have hL_def (φ : 𝓢(Euclid3, ℂ)) : L φ = (lam : ℂ) • φ - Δ φ := by
    simp [L, SchwartzMap.laplacianCLM_eq]
  let toS (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) : 𝓢(Euclid3, ℂ) :=
    (hφ.1.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hφ.2.1)
  have hL_all : ∀ φ : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, u x * L φ x = 0 :=
    (SchwartzMap.dense_hasCompactSupport (E := Euclid3) (F := ℂ)).induction (fun η hη ↦ by
      have hre : IsSmoothCompactSupportedOn Set.univ (fun x ↦ (η x).re) :=
        ⟨hη.comp_left Complex.zero_re, Complex.reCLM.contDiff.comp (η.smooth ⊤), subset_univ _⟩
      have him : IsSmoothCompactSupportedOn Set.univ (fun x ↦ (η x).im) :=
        ⟨hη.comp_left Complex.zero_im, Complex.imCLM.contDiff.comp (η.smooth ⊤), subset_univ _⟩
      have hreal (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
          ∫ x : Euclid3, u x * L (toS φ hφ) x = 0 := by
        have hlap (x : Euclid3) : (Δ (toS φ hφ)) x = ∑ k : Fin 3,
            (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x : ℂ) := by
          rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show (EuclideanSpace.basisFun (Fin 3) ℝ) k = EuclideanSpace.single k (1 : ℝ) by
            ext j; fin_cases k <;> fin_cases j <;> simp]
          have h1 (y : Euclid3) :
              LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) (toS φ hφ) y =
                (partialDerivReal k φ y : ℂ) := by
            change fderiv ℝ (Complex.ofRealCLM ∘ φ) y (EuclideanSpace.single k (1 : ℝ)) = _
            rw [(Complex.ofRealCLM.hasFDerivAt.comp y
              (hφ.2.1.differentiable (by simp) y).hasFDerivAt).fderiv]; rfl
          change fderiv ℝ (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ))
            (toS φ hφ)) x (EuclideanSpace.single k (1 : ℝ)) = _
          rw [show (LineDeriv.lineDerivOp (EuclideanSpace.single k (1 : ℝ)) (toS φ hφ) :
                Euclid3 → ℂ) = Complex.ofRealCLM ∘ partialDerivReal k φ from funext h1,
            (Complex.ofRealCLM.hasFDerivAt.comp x
              (((hφ.partialDerivReal k).2.1).differentiable (by simp) x).hasFDerivAt).fderiv,
            multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
            multiIndexPartialDeriv_unitMultiIndex]; rfl
        have hval (x : Euclid3) : toS φ hφ x = (φ x : ℂ) := rfl
        simp only [hL_def, sub_apply, smul_apply, smul_eq_mul, hlap, hval]; exact hpde φ hφ
      rw [show η = toS _ hre + Complex.I • toS _ him by
            ext x; change η x = ((η x).re : ℂ) + Complex.I * ((η x).im : ℂ)
            rw [mul_comm Complex.I, Complex.re_add_im],
        map_add, map_smul, show (fun x ↦ u x * (L (toS _ hre) + Complex.I • L (toS _ him)) x) =
            fun x ↦ u x * L (toS _ hre) x + Complex.I * (u x * L (toS _ him) x) by
          ext x; simp only [add_apply, smul_apply, smul_eq_mul]; ring,
        integral_add (hint_u (L (toS _ hre))) ((hint_u (L (toS _ him))).const_mul Complex.I),
        integral_const_mul, hreal _ hre, hreal _ him, mul_zero, add_zero])
      (isClosed_eq (hcont_u.comp L.continuous) continuous_const)
  have hInv : ∀ h : 𝓢(Euclid3, ℂ), ∫ x : Euclid3, u x * (𝓕⁻ h) x = 0 :=
    (SchwartzMap.dense_hasCompactSupport (E := Euclid3) (F := ℂ)).induction (fun k hk ↦ by
      let denom : Euclid3 → ℂ := fun ξ ↦ ((lam + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)
      have hne (ξ : Euclid3) : denom ξ ≠ 0 := by
        dsimp only [denom]
        exact_mod_cast (show (0 : ℝ) < lam + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity).ne'
      let g : 𝓢(Euclid3, ℂ) := hk.mul_left.toSchwartzMap (((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ)))).inv hne).mul (k.smooth ⊤))
      have hEq : L (𝓕⁻ g) = 𝓕⁻ k := by
        apply (FourierTransform.fourierCLE ℂ 𝓢(Euclid3, ℂ)).injective; ext ξ
        rw [hL_def, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
        change (lam : ℂ) * (𝓕 (𝓕⁻ g)) ξ - (𝓕 (Δ (𝓕⁻ g))) ξ = (𝓕 (𝓕⁻ k)) ξ
        rw [SchwartzMap.fourier_laplacian_apply, FourierTransform.fourier_fourierInv_eq,
          FourierTransform.fourier_fourierInv_eq]
        change (lam : ℂ) * ((denom ξ)⁻¹ * k ξ) -
          (-((2 * Real.pi) ^ 2 : ℝ) * ‖ξ‖ ^ 2) • ((denom ξ)⁻¹ * k ξ) = k ξ
        rw [Complex.real_smul]; dsimp only [denom] at hne ⊢; push_cast at hne ⊢
        field_simp [hne ξ]; ring
      change ∫ x : Euclid3, u x * (𝓕⁻ k) x = 0; rw [← hEq]; exact hL_all (𝓕⁻ g))
      (isClosed_eq (hcont_u.comp (FourierTransform.fourierInvCLM ℂ 𝓢(Euclid3, ℂ)).continuous)
        continuous_const)
  exact (isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hu₁.locallyIntegrable (ofReal_q_gt_one hq).le).sub
      (hu₂.locallyIntegrable (ofReal_q_gt_one hr).le)).locallyIntegrableOn Set.univ)
    fun φ hcd hcs _ ↦ by
      have h := hInv (𝓕 (toS φ ⟨hcs, hcd, subset_univ _⟩))
      rw [FourierTransform.fourierInv_fourier_eq] at h
      simpa only [u, Pi.sub_apply, Complex.real_smul, mul_comm (φ _ : ℂ)] using
        (show ∫ x : Euclid3, u x * (φ x : ℂ) = 0 from h)).mono
    fun x hx ↦ sub_eq_zero.mp (hx (mem_univ x))
private lemma secondPartialDeriv_eq {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : Fin 3) :
    multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ =
      partialDerivReal k (partialDerivReal k φ) := funext fun x ↦ by
  rw [multiIndexPartialDeriv_add _ _ hφ, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexPartialDeriv_unitMultiIndex]
private lemma partialDerivReal_add {g₁ g₂ : Euclid3 → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hg₂ : ContDiff ℝ ∞ g₂) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (fun y ↦ g₁ y + g₂ y) x =
      partialDerivReal k g₁ x + partialDerivReal k g₂ x := by
  rw [show (fun y ↦ g₁ y + g₂ y) = g₁ + g₂ from rfl, partialDerivReal_apply,
    ((hg₁.differentiable (by simp) x).hasFDerivAt.add
      (hg₂.differentiable (by simp) x).hasFDerivAt).fderiv]; rfl
private def resolventTestOpReal (lam : ℝ) (φ : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  lam * φ x - ∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x
private def resolventTestOp (lam : ℝ) (ψ : Euclid3 → ℝ) (x : Euclid3) : ℂ :=
  (lam : ℂ) * (ψ x : ℂ) -
    ∑ k : Fin 3, (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) ψ x : ℂ)
private lemma resolventTestOpReal_ofReal (lam : ℝ) (φ : Euclid3 → ℝ) (x : Euclid3) :
    (resolventTestOpReal lam φ x : ℂ) = resolventTestOp lam φ x := by
  simp [resolventTestOpReal, resolventTestOp]
private lemma isSmoothCompactSupportedOn_resolventTestOpReal {Ω : Set Euclid3} (lam : ℝ)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Ω φ) :
    IsSmoothCompactSupportedOn Ω (resolventTestOpReal lam φ) := by
  let lap : Euclid3 → ℝ :=
    fun x ↦ ∑ k : Fin 3, multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x
  have hsum : lap = fun x ↦ multiIndexPartialDeriv (unitMultiIndex 0 + unitMultiIndex 0) φ x +
        multiIndexPartialDeriv (unitMultiIndex 1 + unitMultiIndex 1) φ x +
        multiIndexPartialDeriv (unitMultiIndex 2 + unitMultiIndex 2) φ x :=
    funext fun x ↦ by simp [lap, Fin.sum_univ_three]
  have hcs : HasCompactSupport lap := by
    rw [hsum]; exact (((hφ.multiIndexPartialDeriv _).1).add
      ((hφ.multiIndexPartialDeriv _).1)).add ((hφ.multiIndexPartialDeriv _).1)
  have hcd : ContDiff ℝ ∞ lap := by
    rw [hsum]; exact ((contDiff_multiIndexPartialDeriv _ hφ.2.1).add
      (contDiff_multiIndexPartialDeriv _ hφ.2.1)).add (contDiff_multiIndexPartialDeriv _ hφ.2.1)
  have hts : tsupport lap ⊆ Ω := by
    rw [hsum]; exact (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans
      (union_subset (hφ.multiIndexPartialDeriv _).2.2 (hφ.multiIndexPartialDeriv _).2.2))
      (hφ.multiIndexPartialDeriv _).2.2)
  exact ⟨hφ.1.mul_left.sub hcs, (contDiff_const.mul hφ.2.1).sub hcd,
    (tsupport_sub _ _).trans (union_subset
      ((tsupport_mul_subset_right (f := fun _ ↦ lam) (g := φ)).trans hφ.2.2) hts)⟩
private lemma memLp_resolventTestOp (lam s : ℝ) {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
    MemLp (resolventTestOp lam ψ) (pQ (s / (s - 1))) (volume : Measure Euclid3) :=
  (memLp_cc_ofReal s (isSmoothCompactSupportedOn_resolventTestOpReal lam hψ)).ae_eq
    (Eventually.of_forall fun x ↦ resolventTestOpReal_ofReal lam ψ x)
private lemma resolventTestOp_comp_reflect3 (lam : ℝ) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    resolventTestOp lam (φ ∘ reflect3) x = resolventTestOp lam φ (reflect3 x) := by
  simp only [resolventTestOp, Function.comp_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [secondPartialDeriv_comp_reflect3 hφ k x]
private lemma partialDerivReal_comm {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3)
    (α : Fin 3 → ℕ) (x : Euclid3) :
    partialDerivReal j (multiIndexPartialDeriv α φ) x =
      multiIndexPartialDeriv α (partialDerivReal j φ) x := by
  have h1 := multiIndexPartialDeriv_add (unitMultiIndex j) α hφ
  rw [add_comm (unitMultiIndex j)] at h1
  simpa [multiIndexPartialDeriv_unitMultiIndex] using
    (congrFun h1 x).symm.trans (congrFun (multiIndexPartialDeriv_add α (unitMultiIndex j) hφ) x)
private lemma partialDerivReal_resolventTestOpReal (lam : ℝ) (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    (partialDerivReal j (resolventTestOpReal lam φ) x : ℂ) =
      resolventTestOp lam (partialDerivReal j φ) x := by
  have hd (k : Fin 3) := ((contDiff_multiIndexPartialDeriv
    (unitMultiIndex k + unitMultiIndex k) hφ).differentiable (by simp) x).hasFDerivAt
  have hd_all : HasFDerivAt (resolventTestOpReal lam φ) (lam • fderiv ℝ φ x -
      ((fderiv ℝ (multiIndexPartialDeriv (unitMultiIndex 0 + unitMultiIndex 0) φ) x +
        fderiv ℝ (multiIndexPartialDeriv (unitMultiIndex 1 + unitMultiIndex 1) φ) x) +
        fderiv ℝ (multiIndexPartialDeriv (unitMultiIndex 2 + unitMultiIndex 2) φ) x)) x := by
    convert ((hφ.differentiable (by simp) x).hasFDerivAt.const_mul lam).sub
      (((hd 0).add (hd 1)).add (hd 2)) using 1
    ext y; simp [resolventTestOpReal, Fin.sum_univ_three]
  rw [show partialDerivReal j (resolventTestOpReal lam φ) x = lam * partialDerivReal j φ x -
      ∑ k : Fin 3, partialDerivReal j
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ) x by
    rw [partialDerivReal_apply, hd_all.fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Fin.sum_univ_three,
      ← partialDerivReal_apply]]
  simp only [resolventTestOp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    partialDerivReal_comm hφ j]
private lemma halfSpace_even_test_ibp {s : ℝ} (hs : 1 < s) (lam : ℝ) {v : Euclid3 → ℂ}
    {Dv : Euclid3 → Vec3C} (hv : MemLp v (pQ s) μHs) (hDv : MemLp Dv (pQ s) μHs)
    (hwd : HasWeakGradScalarOn halfSpace3 v Dv) {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Set.univ ψ) (hψ_even : ∀ x, ψ (reflect3 x) = ψ x) :
    ∫ x in halfSpace3, v x * resolventTestOp lam ψ x =
      ∫ x in halfSpace3, ((lam : ℂ) * v x * (ψ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k ψ x : ℂ)) := by
  have hDvk (k : Fin 3) : MemLp (fun x ↦ Dv x k) (pQ s) μHs :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) k).comp_memLp' hDv).ae_eq
      (Eventually.of_forall fun _ ↦ rfl)
  have hibp (k : Fin 3) : ∫ x in halfSpace3, v x *
        (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) ψ x : ℂ) =
      -∫ x in halfSpace3, Dv x k * (partialDerivReal k ψ x : ℂ) := by
    rw [secondPartialDeriv_eq hψ.2.1 k]
    refine halfSpace_ibp_cc hs (hwd k) hv (hDvk k) (hψ.partialDerivReal k) ?_
    by_cases hk : k = 2
    · subst hk; right; intro x hx
      have hcomp := partialDerivReal_comp_reflect3 hψ.2.1 2 x
      rw [show ψ ∘ reflect3 = ψ from funext hψ_even, show reflect3 x = x by
        ext j; fin_cases j <;> simp [reflect3_apply, hx]] at hcomp
      simp at hcomp; exact eq_zero_of_neg_eq hcomp.symm
    · exact Or.inl hk
  have hi_v : Integrable (fun x ↦ (lam : ℂ) * v x * (ψ x : ℂ)) μHs := by
    simpa [mul_assoc] using (integrableOn_mul_cc_hs hs hv hψ).const_mul (lam : ℂ)
  have hi_d2 (k : Fin 3) := integrableOn_mul_cc_hs hs hv
    (hψ.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))
  have hi_dv (k : Fin 3) := integrableOn_mul_cc_hs hs (hDvk k) (hψ.partialDerivReal k)
  rw [show (fun x ↦ v x * resolventTestOp lam ψ x) = fun x ↦ (lam : ℂ) * v x * (ψ x : ℂ) -
      ∑ k : Fin 3, v x * (multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) ψ x : ℂ) by
        ext x; simp only [resolventTestOp, mul_sub, Finset.mul_sum]; ring,
    integral_sub hi_v (integrable_finsetSum _ fun k _ ↦ hi_d2 k),
    integral_finsetSum _ fun k _ ↦ hi_d2 k,
    integral_add hi_v (integrable_finsetSum _ fun k _ ↦ hi_dv k),
    integral_finsetSum _ fun k _ ↦ hi_dv k]
  simp_rw [hibp, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- **Unconditional $L^q$–$L^r$ compatibility** for the half-space Neumann resolvent:
any two weak $W^{1,q}(\mathbb{R}^3_+)$ and $W^{1,r}(\mathbb{R}^3_+)$ solutions for the same data
$(f, G_N, DG_N)$ agree a.e. on $\mathbb{R}^3_+$ along with their weak gradients. -/
theorem halfSpaceNeumann_compat {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {lam : ℝ} (hlam : 0 < lam)
    {f G_N : Euclid3 → ℂ} {DG_N : Euclid3 → Vec3C}
    {v_q v_r : Euclid3 → ℂ} {Dv_q Dv_r : Euclid3 → Vec3C}
    (hvq : MemLp v_q (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDvq : MemLp Dv_q (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hvr : MemLp v_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDvr : MemLp Dv_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hsol_q : IsHalfSpaceNeumannResolvent lam f G_N DG_N v_q Dv_q)
    (hsol_r : IsHalfSpaceNeumannResolvent lam f G_N DG_N v_r Dv_r) :
    v_q =ᵐ[volume.restrict halfSpace3] v_r ∧ Dv_q =ᵐ[volume.restrict halfSpace3] Dv_r := by
  have hu₁ := (memLp_signedExt (s := 1) (by simp) (ofReal_q_gt_one hq).le hvq).1
  have hu₂ := (memLp_signedExt (s := 1) (by simp) (ofReal_q_gt_one hr).le hvr).1
  have hpde : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x : Euclid3, (evenExt v_q x - evenExt v_r x) * resolventTestOp lam φ x = 0 := by
    intro φ hφ; let ψ : Euclid3 → ℝ := fun x ↦ φ x + φ (reflect3 x)
    have hφr := isSmoothCompactSupportedOn_comp_reflect3 hφ
    have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
      ⟨hφ.1.add hφr.1, hφ.2.1.add hφr.2.1, subset_univ _⟩
    have hψ_ev (x : Euclid3) : ψ (reflect3 x) = ψ x := by simp [ψ, reflect3_invol, add_comm]
    have hLψ (x : Euclid3) : resolventTestOp lam ψ x =
        resolventTestOp lam φ x + resolventTestOp lam φ (reflect3 x) := by
      have hd2 (k : Fin 3) : multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) ψ x =
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x +
            multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ (reflect3 x) := by
        rw [← secondPartialDeriv_comp_reflect3 hφ.2.1 k x, secondPartialDeriv_eq hψ.2.1 k,
          secondPartialDeriv_eq hφ.2.1 k, secondPartialDeriv_eq hφr.2.1 k,
          show partialDerivReal k ψ =
              fun y ↦ partialDerivReal k φ y + partialDerivReal k (φ ∘ reflect3) y from
            funext fun y ↦ partialDerivReal_add hφ.2.1 hφr.2.1 k y]
        exact partialDerivReal_add (hφ.partialDerivReal k).2.1 (hφr.partialDerivReal k).2.1 k x
      simp only [resolventTestOp, ψ, hd2, Complex.ofReal_add, Finset.sum_add_distrib]; ring
    have hint_diff (g : Euclid3 → ℝ) (hg : IsSmoothCompactSupportedOn Set.univ g) :
        Integrable (fun x ↦ (evenExt v_q x - evenExt v_r x) * resolventTestOp lam g x) volume :=
      ((norm_integral_mul_le_lpNorm_mul hq hu₁ (memLp_resolventTestOp lam q hg)).1.sub
        (norm_integral_mul_le_lpNorm_mul hr hu₂ (memLp_resolventTestOp lam r hg)).1).congr
        (Eventually.of_forall fun x ↦ by simp [sub_mul])
    rw [integral_univ_eq_halfSpace_add_reflect (hint_diff φ hφ),
      show ∫ x in halfSpace3, (evenExt v_q (reflect3 x) - evenExt v_r (reflect3 x)) *
          resolventTestOp lam φ (reflect3 x) = ∫ x in halfSpace3, (evenExt v_q x - evenExt v_r x) *
            resolventTestOp lam (φ ∘ reflect3) x from integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae (evenExt_ae_even v_q),
          ae_restrict_of_ae (evenExt_ae_even v_r)] with x h1 h2
        rw [h1, h2, resolventTestOp_comp_reflect3 lam hφ.2.1 x]),
      ← integral_add (hint_diff φ hφ).integrableOn (hint_diff _ hφr).integrableOn,
      show ∫ x in halfSpace3, ((evenExt v_q x - evenExt v_r x) * resolventTestOp lam φ x +
            (evenExt v_q x - evenExt v_r x) * resolventTestOp lam (φ ∘ reflect3) x) =
          ∫ x in halfSpace3, (v_q x * resolventTestOp lam ψ x - v_r x * resolventTestOp lam ψ x)
        from setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
          simp only [evenExt, signedExt_of_mem hx]
          rw [resolventTestOp_comp_reflect3 lam hφ.2.1 x, hLψ x]; ring,
      integral_sub
        (integrableOn_mul_halfSpace3 hq hvq ((memLp_resolventTestOp lam q hψ).restrict _))
        (integrableOn_mul_halfSpace3 hr hvr ((memLp_resolventTestOp lam r hψ).restrict _)),
      halfSpace_even_test_ibp hq lam hvq hDvq hsol_q.1 hψ hψ_ev,
      halfSpace_even_test_ibp hr lam hvr hDvr hsol_r.1 hψ hψ_ev,
      hsol_q.2.2 ψ hψ, hsol_r.2.2 ψ hψ, sub_self]
  have hv_ae : v_q =ᵐ[μHs] v_r := by
    filter_upwards [ae_restrict_of_ae
        (ae_eq_of_distributional_resolvent_sum hq hr hlam hu₁ hu₂ hpde),
      ae_restrict_mem measurableSet_halfSpace3] with x hx hm
    rwa [signedExt_of_mem hm, signedExt_of_mem hm] at hx
  refine ⟨hv_ae, ?_⟩
  have hc (k : Fin 3) :=
    ((hsol_q.1 k).congr_ae hv_ae EventuallyEq.rfl).ae_eq isOpen_halfSpace3 (hsol_r.1 k)
  filter_upwards [hc 0, hc 1, hc 2] with x h0 h1 h2; ext k; fin_cases k <;> assumption

/-- **Uniqueness for the homogeneous half-space Neumann resolvent**:
any weak $W^{1,q}(\mathbb{R}^3_+)$ solution of $(\lambda - \Delta) v = 0$ with
$\partial_2 v|_{x_2 = 0} = 0$ vanishes a.e. together with its weak gradient. -/
theorem ae_eq_zero_of_halfSpace_neumann {q : ℝ} (hq : 1 < q) {lam : ℝ} (hlam : 0 < lam)
    {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hsol : IsHalfSpaceNeumannResolvent lam 0 0 0 v Dv) :
    v =ᵐ[volume.restrict halfSpace3] 0 ∧ Dv =ᵐ[volume.restrict halfSpace3] 0 :=
  halfSpaceNeumann_compat hq hq hlam hv hDv MemLp.zero MemLp.zero hsol
    (isHalfSpaceNeumannResolvent_zero lam)
end UniquenessAndCompat
/-! ### Section 3: Reflection Symmetry, Odd-Extension Weak Derivatives, and Resolvent Commutation -/
section ReflectionAndCommutation
private abbrev Lq (q : ℝ) := Lp ℂ (pQ q) (volume : Measure Euclid3)
private abbrev resB {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {lam : ℝ} (hlamC : 0 < (lam : ℂ).re) :=
  wholeSpaceResBase (ofReal_q_gt_one hq) ENNReal.ofReal_ne_top hlamC
private abbrev resG {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {lam : ℝ} (hlamC : 0 < (lam : ℂ).re) :=
  wholeSpaceResGrad (ofReal_q_gt_one hq) ENNReal.ofReal_ne_top hlamC
private abbrev resH {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {lam : ℝ} (hlamC : 0 < (lam : ℂ).re) :=
  wholeSpaceResHess (ofReal_q_gt_one hq) ENNReal.ofReal_ne_top hlamC
private lemma integrable_mul_cc_of_locallyIntegrableOn {f : Euclid3 → ℝ}
    (hf : LocallyIntegrableOn f halfSpace3 (volume : Measure Euclid3))
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn halfSpace3 ψ) :
    Integrable (fun x ↦ f x * ψ x) μHs :=
  ((integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ))).mp
    ((hf.integrableOn_compact_subset hψ.2.2 hψ.1).mul_continuousOn
      hψ.2.1.continuous.continuousOn hψ.1)).integrableOn
private lemma hasComplexMultiIndexWeakDeriv_halfSpace_of_integral_eq {α : Fin 3 → ℕ}
    {u w : Euclid3 → ℂ} (hu : LocallyIntegrable u μHs) (hw : LocallyIntegrable w μHs)
    (hpair : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn halfSpace3 φ →
      ∫ x in halfSpace3, u x * (multiIndexPartialDeriv α φ x : ℂ) =
        (-1 : ℂ) ^ multiIndexAbs α * ∫ x in halfSpace3, w x * (φ x : ℂ)) :
    HasComplexMultiIndexWeakDeriv halfSpace3 α u w := by
  have hint {f : Euclid3 → ℂ} (hf : LocallyIntegrable f μHs)
      {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn halfSpace3 ψ) :
      Integrable (fun x : Euclid3 ↦ f x * (ψ x : ℂ)) μHs :=
    (hf.integrable_smul_left_of_hasCompactSupport
      (Complex.ofRealCLM.contDiff.comp hψ.2.1).continuous
      (hψ.1.comp_left Complex.ofReal_zero)).congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
  have hpart (L : ℂ →L[ℝ] ℝ) (hL_mul : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r)
      (hL_smul : ∀ (r : ℝ) (z : ℂ), L ((r : ℂ) * z) = r * L z) :
      HasMultiIndexWeakDeriv halfSpace3 α (fun x ↦ L (u x)) (fun x ↦ L (w x)) :=
    ⟨L.locallyIntegrableOn_comp (locallyIntegrableOn_of_locallyIntegrable_restrict hu),
      L.locallyIntegrableOn_comp (locallyIntegrableOn_of_locallyIntegrable_restrict hw),
      fun φ hφ ↦ by
        have heq := congrArg L (hpair φ hφ)
        rw [show (-1 : ℂ) ^ multiIndexAbs α = (((-1 : ℝ) ^ multiIndexAbs α : ℝ) : ℂ) by
            push_cast; rfl, hL_smul, ← L.integral_comp_comm (hint hu (hφ.multiIndexPartialDeriv α)),
          ← L.integral_comp_comm (hint hw hφ)] at heq
        simpa only [Function.comp_def, hL_mul] using heq⟩
  exact ⟨hpart Complex.reCLM (fun _ _ ↦ by simp) (fun _ _ ↦ by simp),
    hpart Complex.imCLM (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)⟩
private lemma hasWeakDeriv_restrict_halfSpace3 {α : Fin 3 → ℕ} {u w : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Set.univ α u w) :
    HasComplexMultiIndexWeakDeriv halfSpace3 α u w := by
  have hpart {f g : Euclid3 → ℝ} (hp : HasMultiIndexWeakDeriv Set.univ α f g) :
      HasMultiIndexWeakDeriv halfSpace3 α f g :=
    ⟨hp.1.mono_set (subset_univ _), hp.2.1.mono_set (subset_univ _), fun φ hφ ↦ by
      simpa [Measure.restrict_univ,
        setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := halfSpace3)
          (f := fun x ↦ f x * multiIndexPartialDeriv α φ x) fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun ht ↦
              hx ((hφ.multiIndexPartialDeriv α).2.2 ht)],
        setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := halfSpace3)
          (f := fun x ↦ g x * φ x) fun x hx ↦ by
            simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hφ.2.2 ht)]]
        using hp.2.2 φ ⟨hφ.1, hφ.2.1, subset_univ _⟩⟩
  exact ⟨hpart h.1, hpart h.2⟩
private lemma hasWeakDeriv_halfSpace_sub {α : Fin 3 → ℕ} {u₁ u₂ w₁ w₂ : Euclid3 → ℂ}
    (h₁ : HasComplexMultiIndexWeakDeriv halfSpace3 α u₁ w₁)
    (h₂ : HasComplexMultiIndexWeakDeriv halfSpace3 α u₂ w₂) :
    HasComplexMultiIndexWeakDeriv halfSpace3 α (fun x ↦ u₁ x - u₂ x) (fun x ↦ w₁ x - w₂ x) := by
  have hpart {f₁ f₂ g₁ g₂ : Euclid3 → ℝ} (hp₁ : HasMultiIndexWeakDeriv halfSpace3 α f₁ g₁)
      (hp₂ : HasMultiIndexWeakDeriv halfSpace3 α f₂ g₂) :
      HasMultiIndexWeakDeriv halfSpace3 α (fun x ↦ f₁ x - f₂ x) (fun x ↦ g₁ x - g₂ x) :=
    ⟨hp₁.1.sub hp₂.1, hp₁.2.1.sub hp₂.2.1, fun φ hφ ↦ by
      simp_rw [sub_mul]
      rw [integral_sub
          (integrable_mul_cc_of_locallyIntegrableOn hp₁.1 (hφ.multiIndexPartialDeriv α))
          (integrable_mul_cc_of_locallyIntegrableOn hp₂.1 (hφ.multiIndexPartialDeriv α)),
        integral_sub (integrable_mul_cc_of_locallyIntegrableOn hp₁.2.1 hφ)
          (integrable_mul_cc_of_locallyIntegrableOn hp₂.2.1 hφ),
        hp₁.2.2 φ hφ, hp₂.2.2 φ hφ]; ring⟩
  exact ⟨by simpa only [Complex.sub_re] using hpart h₁.1 h₂.1,
    by simpa only [Complex.sub_im] using hpart h₁.2 h₂.2⟩
private lemma hasWeakDeriv_oddExt_tangential {q : ℝ} (hq : 1 < q) {j : Fin 3} (hj : j ≠ 2)
    {G dG : Euclid3 → ℂ} (hwd : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex j) G dG)
    (hG : MemLp G (pQ q) μHs) (hdG : MemLp dG (pQ q) μHs) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex j) (oddExt G) (oddExt dG) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  refine hasComplexMultiIndexWeakDeriv_univ_of_integral_eq
    ((memLp_signedExt (s := -1) (by simp) hp1 hG).1.locallyIntegrable hp1)
    ((memLp_signedExt (s := -1) (by simp) hp1 hdG).1.locallyIntegrable hp1) fun φ hφ ↦ ?_
  have habs : multiIndexAbs (unitMultiIndex j) = 1 := by simp [multiIndexAbs, unitMultiIndex]
  simp only [multiIndexPartialDeriv_unitMultiIndex, habs, pow_one, neg_one_mul]
  have hodd_int {H : Euclid3 → ℂ} (hH : MemLp H (pQ q) μHs)
      {g : Euclid3 → ℝ} (hg : IsSmoothCompactSupportedOn Set.univ g) :
      ∫ x : Euclid3, oddExt H x * (g x : ℂ) =
        ∫ x in halfSpace3, H x * ((g x - g (reflect3 x) : ℝ) : ℂ) := by
    rw [integral_univ_eq_halfSpace_add_reflect (norm_integral_mul_le_lpNorm_mul hq
        (memLp_signedExt (s := -1) (by simp) hp1 hH).1 (memLp_cc_ofReal q hg)).1,
      show ∫ x in halfSpace3, oddExt H x * (g x : ℂ) = ∫ x in halfSpace3, H x * (g x : ℂ) from
        setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
          change signedExt (-1) H x * _ = _; rw [signedExt_of_mem hx],
      show ∫ x in halfSpace3, oddExt H (reflect3 x) * (g (reflect3 x) : ℂ) =
          -∫ x in halfSpace3, H x * (g (reflect3 x) : ℂ) by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (oddExt_ae_odd H),
          ae_restrict_mem measurableSet_halfSpace3] with x hodd hx
        rw [hodd]; change -(signedExt (-1) H x) * _ = _; rw [signedExt_of_mem hx]; ring,
      ← sub_eq_add_neg, ← integral_sub (integrableOn_mul_cc_hs hq hH hg)
        (show Integrable (fun x ↦ H x * (g (reflect3 x) : ℂ)) μHs from
          integrableOn_mul_cc_hs hq hH (isSmoothCompactSupportedOn_comp_reflect3 hg))]
    congr 1; ext x; rw [Complex.ofReal_sub]; ring
  have hφr := isSmoothCompactSupportedOn_comp_reflect3 hφ
  have hdψ (x : Euclid3) : partialDerivReal j (fun y ↦ φ y - φ (reflect3 y)) x =
      partialDerivReal j φ x - partialDerivReal j φ (reflect3 x) := by
    have h1 := partialDerivReal_comp_reflect3 hφ.2.1 j x; simp only [hj, ↓reduceIte, one_mul] at h1
    rw [show (fun y ↦ φ y - φ (reflect3 y)) = φ - φ ∘ reflect3 from rfl, partialDerivReal_apply,
      ((hφ.2.1.differentiable (by simp) x).hasFDerivAt.sub
        (hφr.2.1.differentiable (by simp) x).hasFDerivAt).fderiv, sub_apply,
      ← partialDerivReal_apply, ← partialDerivReal_apply, h1]
  rw [hodd_int hG (hφ.partialDerivReal j), hodd_int hdG hφ]; simp_rw [← hdψ]
  exact halfSpace_ibp_cc hq hwd hG hdG ⟨hφ.1.sub hφr.1, hφ.2.1.sub hφr.2.1, subset_univ _⟩
    (Or.inl hj)
private lemma wholeSpaceResBase_comp_reflect3 {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re) {c : ℂ} {F : Lq q}
    (hF : (fun x ↦ F (reflect3 x)) =ᵐ[volume] fun x ↦ c * F x) :
    (fun x ↦ resB hq hlamC F (reflect3 x)) =ᵐ[volume] fun x ↦ c * resB hq hlamC F x := by
  set U := resB hq hlamC F
  have hUr_mem : MemLp (fun x ↦ U (reflect3 x)) (pQ q) volume :=
    (Lp.memLp U).comp_measurePreserving reflect3.measurePreserving
  refine ae_eq_of_distributional_resolvent_sum hq hq hlam hUr_mem ((Lp.memLp U).const_mul c)
    fun φ hφ ↦ ?_
  have h1 : ∫ x : Euclid3, U (reflect3 x) * resolventTestOp lam φ x =
      ∫ x : Euclid3, F x * (φ (reflect3 x) : ℂ) := by
    rw [← integral_comp_reflect3 (fun x ↦ U (reflect3 x) * resolventTestOp lam φ x),
      show (fun x ↦ U (reflect3 (reflect3 x)) * resolventTestOp lam φ (reflect3 x)) =
          fun x ↦ U x * resolventTestOp lam (φ ∘ reflect3) x from funext fun x ↦ by
        rw [reflect3_invol, resolventTestOp_comp_reflect3 lam hφ.2.1 x]]
    exact wholeSpaceResBase_distributional_pde hq hlamC F
      (isSmoothCompactSupportedOn_comp_reflect3 hφ)
  have h2 : ∫ x : Euclid3, (c * U x) * resolventTestOp lam φ x =
      c * ∫ x : Euclid3, F x * (φ x : ℂ) := by
    simp_rw [mul_assoc, integral_const_mul]
    rw [show ∫ x : Euclid3, U x * resolventTestOp lam φ x = ∫ x : Euclid3, F x * (φ x : ℂ) from
      wholeSpaceResBase_distributional_pde hq hlamC F hφ]
  have h3 : ∫ x : Euclid3, F x * (φ (reflect3 x) : ℂ) = c * ∫ x : Euclid3, F x * (φ x : ℂ) := by
    rw [← integral_comp_reflect3 (fun x ↦ F x * (φ (reflect3 x) : ℂ)), ← integral_const_mul]
    exact integral_congr_ae (hF.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [reflect3_invol, hx]; ring)
  change ∫ x : Euclid3, (U (reflect3 x) - c * U x) * resolventTestOp lam φ x = 0; simp_rw [sub_mul]
  rw [integral_sub (norm_integral_mul_le_lpNorm_mul hq hUr_mem (memLp_resolventTestOp lam q hφ)).1
      (norm_integral_mul_le_lpNorm_mul hq ((Lp.memLp U).const_mul c)
        (memLp_resolventTestOp lam q hφ)).1, h1, h2, h3, sub_self]
private lemma wholeSpaceResGrad2_even_of_odd {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re) {F : Lq q}
    (hF : (fun x ↦ F (reflect3 x)) =ᵐ[volume] fun x ↦ -F x) :
    (fun x ↦ resG hq hlamC 2 F (reflect3 x)) =ᵐ[volume] resG hq hlamC 2 F := by
  set W := resB hq hlamC F; set U := resG hq hlamC 2 F
  have hW_odd : (fun x ↦ W (reflect3 x)) =ᵐ[volume] fun x ↦ -W x := by
    simpa using wholeSpaceResBase_comp_reflect3 hq hlam hlamC (c := -1) (F := F) (by simpa using hF)
  have hwd := (wholeSpaceRes_weak_derivs hq hlamC F).1 2
  have hUr_mem : MemLp (fun x ↦ U (reflect3 x)) (pQ q) volume :=
    (Lp.memLp U).comp_measurePreserving reflect3.measurePreserving
  have hzero := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((hUr_mem.sub (Lp.memLp U)).locallyIntegrable (ofReal_q_gt_one hq).le).locallyIntegrableOn _)
    fun φ hcd hcs _ ↦ ?_
  · exact hzero.mono fun x hx ↦ sub_eq_zero.mp (hx (mem_univ x))
  have hφ : IsSmoothCompactSupportedOn Set.univ φ := ⟨hcs, hcd, subset_univ _⟩
  have habs : multiIndexAbs (unitMultiIndex (2 : Fin 3)) = 1 := by
    simp [multiIndexAbs, unitMultiIndex]
  have hp1 := hwd.setIntegral_mul_eq hφ
  have hp2 := hwd.setIntegral_mul_eq (isSmoothCompactSupportedOn_comp_reflect3 hφ)
  simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs, pow_one,
    neg_one_mul] at hp1 hp2
  have hp2' : ∫ x : Euclid3, U x * (φ (reflect3 x) : ℂ) =
      -∫ x : Euclid3, W x * (partialDerivReal 2 (φ ∘ reflect3) x : ℂ) :=
    neg_injective (by simpa [neg_neg] using hp2.symm)
  have h1 : ∫ x : Euclid3, U (reflect3 x) * (φ x : ℂ) = ∫ x : Euclid3, U x * (φ x : ℂ) := by
    rw [← integral_comp_reflect3 (fun x ↦ U (reflect3 x) * (φ x : ℂ)),
      show (fun x ↦ U (reflect3 (reflect3 x)) * (φ (reflect3 x) : ℂ)) =
          fun x ↦ U x * (φ (reflect3 x) : ℂ) from funext fun x ↦ by rw [reflect3_invol],
      hp2', ← integral_comp_reflect3 (fun x ↦ W x * (partialDerivReal 2 (φ ∘ reflect3) x : ℂ)),
      show ∫ x : Euclid3, W (reflect3 x) * (partialDerivReal 2 (φ ∘ reflect3) (reflect3 x) : ℂ) =
          ∫ x : Euclid3, W x * (partialDerivReal 2 φ x : ℂ) from integral_congr_ae (hW_odd.mono
            fun x hx ↦ by dsimp only at hx ⊢; rw [hx, partialDerivReal_comp_reflect3 hφ.2.1 2
              (reflect3 x), reflect3_invol]; simp), hp1, neg_neg]
  rw [show (fun x ↦ φ x • ((fun y ↦ U (reflect3 y)) - U) x) =
      fun x ↦ U (reflect3 x) * (φ x : ℂ) - U x * (φ x : ℂ) from funext fun x ↦ by
        simp [Complex.real_smul]; ring,
    integral_sub (norm_integral_mul_le_lpNorm_mul hq hUr_mem (memLp_cc_ofReal q hφ)).1
      (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp U) (memLp_cc_ofReal q hφ)).1, h1, sub_self]
private lemma integral_wholeSpaceResGrad_resolventTestOp {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlamC : 0 < (lam : ℂ).re) (j : Fin 3) (F : Lq q) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∫ x : Euclid3, resG hq hlamC j F x * resolventTestOp lam φ x =
      -∫ x : Euclid3, F x * (partialDerivReal j φ x : ℂ) := by
  have habs : multiIndexAbs (unitMultiIndex j) = 1 := by simp [multiIndexAbs, unitMultiIndex]
  have hp1 := ((wholeSpaceRes_weak_derivs hq hlamC F).1 j).setIntegral_mul_eq
    (isSmoothCompactSupportedOn_resolventTestOpReal lam hφ)
  simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs, pow_one,
    neg_one_mul] at hp1
  have hp1' : ∫ x : Euclid3, resG hq hlamC j F x * (resolventTestOpReal lam φ x : ℂ) =
      -∫ x : Euclid3, resB hq hlamC F x * (partialDerivReal j (resolventTestOpReal lam φ) x : ℂ) :=
    neg_injective (by simpa [neg_neg] using hp1.symm)
  simp only [← resolventTestOpReal_ofReal lam φ]; rw [hp1']
  simp only [partialDerivReal_resolventTestOpReal lam j hφ.2.1]
  exact congrArg Neg.neg (wholeSpaceResBase_distributional_pde hq hlamC F (hφ.partialDerivReal j))
private lemma wholeSpaceRes_comm_weakDeriv {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re) {j : Fin 3} {F W : Lq q}
    (hFW : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex j) F W) :
    resH hq hlamC 2 j F =ᵐ[volume] resG hq hlamC 2 W := by
  have hwdF := wholeSpaceRes_weak_derivs hq hlamC F
  have hgrad_eq : resG hq hlamC j F =ᵐ[volume] resB hq hlamC W :=
    ae_eq_of_distributional_resolvent_sum hq hq hlam (Lp.memLp _) (Lp.memLp _) fun φ hφ ↦ by
      have hp2 := hFW.setIntegral_mul_eq hφ
      have habs : multiIndexAbs (unitMultiIndex j) = 1 := by simp [multiIndexAbs, unitMultiIndex]
      simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs, pow_one,
        neg_one_mul] at hp2
      change ∫ x : Euclid3, (resG hq hlamC j F x - resB hq hlamC W x) * resolventTestOp lam φ x = 0
      simp_rw [sub_mul]
      rw [integral_sub (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _)
            (memLp_resolventTestOp lam q hφ)).1
          (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp _) (memLp_resolventTestOp lam q hφ)).1,
        integral_wholeSpaceResGrad_resolventTestOp hq hlamC j F hφ, hp2, neg_neg,
        show ∫ x : Euclid3, resB hq hlamC W x * resolventTestOp lam φ x =
            ∫ x : Euclid3, W x * (φ x : ℂ) from wholeSpaceResBase_distributional_pde hq hlamC W hφ,
        sub_self]
  have h2j := hwdF.2.1 2 j; rw [add_comm] at h2j
  exact (show resH hq hlamC 2 j F =ᵐ[volume] resH hq hlamC j 2 F by
      simpa [Measure.restrict_univ] using h2j.ae_eq isOpen_univ (hwdF.2.1 j 2)).trans (by
    simpa [Measure.restrict_univ] using ((hwdF.2.2 j 2).congr_ae
      (by simpa [Measure.restrict_univ] using hgrad_eq) EventuallyEq.rfl).ae_eq isOpen_univ
      ((wholeSpaceRes_weak_derivs hq hlamC W).1 2))
private lemma wholeSpaceRes_pde_ae {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlamC : 0 < (lam : ℂ).re) (F : Lq q) :
    (fun x ↦ (lam : ℂ) * resB hq hlamC F x - ∑ k : Fin 3, resH hq hlamC k k F x) =ᵐ[volume] F := by
  have hop := congrArg (fun T ↦ T F)
    (wholeSpaceRes_pde_op (ofReal_q_gt_one hq) ENNReal.ofReal_ne_top hlamC)
  simp only [sub_apply, smul_apply, sum_apply, id_apply] at hop
  let H (k : Fin 3) := resH hq hlamC k k F
  have hsum : (⇑(∑ k : Fin 3, H k)) =ᵐ[volume] fun x ↦ ∑ k : Fin 3, H k x := by
    rw [show ∑ k : Fin 3, H k = (H 0 + H 1) + H 2 by simp [Fin.sum_univ_three]]
    filter_upwards [Lp.coeFn_add (H 0 + H 1) (H 2), Lp.coeFn_add (H 0) (H 1)] with x h1 h2
    simp only [Fin.sum_univ_three, h1, Pi.add_apply, h2]
  filter_upwards [Lp.coeFn_sub ((lam : ℂ) • resB hq hlamC F) (∑ k : Fin 3, H k),
    Lp.coeFn_smul (lam : ℂ) (resB hq hlamC F), hsum] with x hc hs hsu
  rw [congrFun (congrArg (fun g : Lq q ↦ (g : Euclid3 → ℂ)) hop.symm) x, hc, Pi.sub_apply, hs,
    Pi.smul_apply, smul_eq_mul, hsu]
end ReflectionAndCommutation
/-! ### Section 4: $W^{2,q}(\mathbb{R}^3_+)$ Existence, Resolvent Bounds, and A Priori Estimate -/
section ExistenceAndApriori
private lemma memLp_coord_hs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  hf.norm.mono' ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℂ) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using PiLp.norm_apply_le (f x) i)
private lemma lpNorm_coord_le_hs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) (i : ι) :
    lpNorm (fun x ↦ f x i) p μ ≤ lpNorm f p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]; exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
    (eLpNorm_mono (memLp_coord_hs hf i).aestronglyMeasurable fun x ↦ PiLp.norm_apply_le (f x) i)
private lemma euclid_norm_le_sum {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i : ι ↦ ‖v i‖) (fun _ _ ↦ norm_nonneg _)
private lemma memLp_toLp_hs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {μ : Measure Euclid3}
    {g : ι → Euclid3 → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    MemLp (fun x ↦ WithLp.toLp 2 fun i ↦ g i x) p μ := by
  classical
  let e (i : ι) : EuclideanSpace ℂ ι := PiLp.single (p := 2) (β := fun _ : ι ↦ ℂ) i (1 : ℂ)
  refine (memLp_finsetSum Finset.univ fun i _ ↦ (hg i).norm).mono'
    ((Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (hg i).aestronglyMeasurable.smul_const (e i)).congr (Eventually.of_forall fun x ↦ by
        ext j; simp [e, Pi.single_apply]))
    (Eventually.of_forall fun x ↦ euclid_norm_le_sum (WithLp.toLp 2 fun i ↦ g i x))
private lemma lpNorm_euclid_le_sum_hs {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ : Measure Euclid3} {f : Euclid3 → EuclideanSpace ℂ ι} (hf : MemLp f p μ) :
    lpNorm f p μ ≤ ∑ i : ι, lpNorm (fun x ↦ f x i) p μ := by
  have hc (i : ι) := memLp_coord_hs hf i
  have hle : eLpNorm f p μ ≤ ∑ i : ι, eLpNorm (fun x ↦ f x i) p μ :=
    (eLpNorm_mono (g := ∑ i : ι, fun x ↦ ‖f x i‖) hf.aestronglyMeasurable fun x ↦ by
      simp only [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      exact euclid_norm_le_sum (f x)).trans
      ((eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun i x ↦ ‖f x i‖) hp).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ eLpNorm_norm (fun x ↦ f x i) (hc i).aestronglyMeasurable))
  rw [← toReal_eLpNorm]; simp_rw [← toReal_eLpNorm]
  rw [← ENNReal.toReal_sum fun i _ ↦ (hc i).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ (hc i).eLpNorm_ne_top) hle
private lemma lpNorm_add_le_hs {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure Euclid3}
    {f g : Euclid3 → ℂ} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x + g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (f := f) (g := g) hp)
private lemma lpNorm_sub_le_hs {p : ℝ≥0∞} (hp : 1 ≤ p) {μ : Measure Euclid3}
    {f g : Euclid3 → ℂ} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpNorm (fun x ↦ f x - g x) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, lpNorm, eLpNorm_neg] using lpNorm_add_le_hs hp hf hg.neg
private lemma lpNorm_restrict_hs_le {p : ℝ≥0∞} {f : Euclid3 → ℂ} (hf : MemLp f p volume) :
    lpNorm f p μHs ≤ lpNorm f p volume := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)
private lemma integral_signedExt_parity {q : ℝ} (hq : 1 < q) {s : ℂ} (hs : s * s = 1)
    (hsn : ‖s‖ = 1) {g : Euclid3 → ℂ} (hg : MemLp g (pQ q) μHs) {ψ : Euclid3 → ℝ}
    (hψ : IsSmoothCompactSupportedOn Set.univ ψ)
    (hpar : ∀ x, (ψ (reflect3 x) : ℂ) = s * (ψ x : ℂ)) :
    ∫ x : Euclid3, signedExt s g x * (ψ x : ℂ) = (2 : ℂ) * ∫ x in halfSpace3, g x * (ψ x : ℂ) := by
  rw [integral_univ_eq_halfSpace_add_reflect (norm_integral_mul_le_lpNorm_mul hq
      (memLp_signedExt hsn (ofReal_q_gt_one hq).le hg).1 (memLp_cc_ofReal q hψ)).1,
    show ∫ x in halfSpace3, signedExt s g (reflect3 x) * (ψ (reflect3 x) : ℂ) =
        ∫ x in halfSpace3, signedExt s g x * (ψ x : ℂ) from
      integral_congr_ae ((ae_restrict_of_ae (signedExt_ae_reflect hs g)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, hpar]; linear_combination (signedExt s g x * (ψ x : ℂ)) * hs),
    ← two_mul]
  exact congrArg _ (setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
    rw [signedExt_of_mem hx])
private lemma integral_sub4 {μ : Measure Euclid3} {A B C D : Euclid3 → ℂ}
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hD : Integrable D μ) :
    ∫ x, (A x - B x - C x - D x) ∂μ =
      (∫ x, A x ∂μ) - (∫ x, B x ∂μ) - (∫ x, C x ∂μ) - (∫ x, D x ∂μ) := by
  have h1 : Integrable (fun x ↦ A x - B x) μ := hA.sub hB
  have h2 : Integrable (fun x ↦ A x - B x - C x) μ := h1.sub hC
  rw [integral_sub h2 hD, integral_sub h1 hC, integral_sub hA hB]
private def halfSpaceH1 {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {lam : ℝ}
    (hlamC : 0 < (lam : ℂ).re) (DG_N : Euclid3 → Vec3C) (F1 : Lq q) (W1 : Fin 3 → Lq q)
    (k l : Fin 3) : Euclid3 → ℂ :=
  if k ≠ 2 then resH hq hlamC 2 l (W1 k)
  else if l ≠ 2 then resH hq hlamC 2 2 (W1 l)
  else fun x ↦ (lam : ℂ) * resG hq hlamC 2 F1 x -
    resH hq hlamC 2 0 (W1 0) x - resH hq hlamC 2 1 (W1 1) x - DG_N x 2
private lemma halfSpaceNeumann_U1_d2 {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re) {G_N : Euclid3 → ℂ}
    {DG_N : Euclid3 → Vec3C} (hG : MemLp G_N (pQ q) μHs) (hDG : MemLp DG_N (pQ q) μHs)
    (hwdG : HasWeakGradScalarOn halfSpace3 G_N DG_N) {F1 : Lq q}
    (hF1 : (F1 : Euclid3 → ℂ) =ᵐ[volume] oddExt G_N) {W1 : Fin 3 → Lq q}
    (hW1 : ∀ k : Fin 3, (W1 k : Euclid3 → ℂ) =ᵐ[volume] oddExt (fun x ↦ DG_N x k)) :
    (∀ k l : Fin 3, MemLp (halfSpaceH1 hq hlamC DG_N F1 W1 k l) (pQ q) μHs) ∧
    (∀ k l : Fin 3,
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k + unitMultiIndex l)
        (resG hq hlamC 2 F1) (halfSpaceH1 hq hlamC DG_N F1 W1 k l) ∧
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
        (resH hq hlamC 2 k F1) (halfSpaceH1 hq hlamC DG_N F1 W1 k l)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  set U1 := resG hq hlamC 2 F1; set H1 := halfSpaceH1 hq hlamC DG_N F1 W1
  have hDGk (k : Fin 3) := memLp_coord_hs hDG k
  have hwd1 := wholeSpaceRes_weak_derivs hq hlamC F1
  have hwdW (k : Fin 3) := wholeSpaceRes_weak_derivs hq hlamC (W1 k)
  have hcomm (j : Fin 3) (hj : j ≠ 2) : resH hq hlamC 2 j F1 =ᵐ[volume] resG hq hlamC 2 (W1 j) :=
    wholeSpaceRes_comm_weakDeriv hq hlam hlamC ((hasWeakDeriv_oddExt_tangential hq hj (hwdG j) hG
      (hDGk j)).congr_ae (by simpa [Measure.restrict_univ] using hF1.symm)
      (by simpa [Measure.restrict_univ] using (hW1 j).symm))
  have hH1_mem (k l : Fin 3) : MemLp (H1 k l) (pQ q) μHs := by
    dsimp only [H1, halfSpaceH1]; split_ifs
    · exact (Lp.memLp _).restrict _
    · exact (Lp.memLp _).restrict _
    · exact ((((Lp.memLp U1).restrict _).const_mul _).sub ((Lp.memLp _).restrict _)).sub
        ((Lp.memLp _).restrict _) |>.sub (hDGk 2)
  refine ⟨hH1_mem, fun k l ↦ ?_⟩
  have habs1 (m : Fin 3) : multiIndexAbs (unitMultiIndex m) = 1 := by
    simp [multiIndexAbs, unitMultiIndex]
  have habs2 (a b : Fin 3) : multiIndexAbs (unitMultiIndex a + unitMultiIndex b) = 2 := by
    simp [multiIndexAbs, unitMultiIndex, Finset.sum_add_distrib]
  have hgrad_to_hess (k l : Fin 3) {w : Euclid3 → ℂ} (hw : MemLp w (pQ q) μHs)
      (hstep : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
        (resH hq hlamC 2 k F1) w) :
      HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k + unitMultiIndex l) U1 w := by
    refine hasComplexMultiIndexWeakDeriv_halfSpace_of_integral_eq
      (((Lp.memLp U1).restrict _).locallyIntegrable hp1) (hw.locallyIntegrable hp1) fun φ hφ ↦ ?_
    have h1 := (hasWeakDeriv_restrict_halfSpace3 (hwd1.2.2 2 k)).setIntegral_mul_eq
      (hφ.partialDerivReal l)
    have h2 := hstep.setIntegral_mul_eq hφ
    simp only [multiIndexPartialDeriv_unitMultiIndex, habs1, habs2, pow_one,
      neg_one_mul] at h1 h2 ⊢
    rw [show multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) φ =
        partialDerivReal k (partialDerivReal l φ) from funext fun x ↦ by
          rw [multiIndexPartialDeriv_add _ _ hφ.2.1, multiIndexPartialDeriv_unitMultiIndex,
            multiIndexPartialDeriv_unitMultiIndex], h1, h2]; ring
  by_cases hk : k ≠ 2
  · have hstep : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
        (resH hq hlamC 2 k F1) (H1 k l) := by
      rw [show H1 k l = resH hq hlamC 2 l (W1 k) by simp [H1, halfSpaceH1, hk]]
      exact hasWeakDeriv_restrict_halfSpace3 (((hwdW k).2.2 2 l).congr_ae
        (by simpa [Measure.restrict_univ] using (hcomm k hk).symm) EventuallyEq.rfl)
    exact ⟨hgrad_to_hess k l (hH1_mem k l) hstep, hstep⟩
  · push Not at hk; subst hk
    by_cases hl : l ≠ 2
    · have hstep : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
          (resH hq hlamC 2 2 F1) (H1 2 l) := by
        rw [show H1 2 l = resH hq hlamC 2 2 (W1 l) by simp [H1, halfSpaceH1, hl]]
        refine hasWeakDeriv_restrict_halfSpace3 (hasComplexMultiIndexWeakDeriv_univ_of_integral_eq
          ((Lp.memLp _).locallyIntegrable hp1) ((Lp.memLp _).locallyIntegrable hp1) fun φ hφ ↦ ?_)
        simp only [multiIndexPartialDeriv_unitMultiIndex, habs1, pow_one, neg_one_mul]
        have ha := (hwd1.2.2 2 2).setIntegral_mul_eq (hφ.partialDerivReal l)
        have hb := (hwd1.2.2 2 l).setIntegral_mul_eq (hφ.partialDerivReal 2)
        have hc := ((hwdW l).2.2 2 2).setIntegral_mul_eq hφ
        simp only [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, habs1, pow_one,
          neg_one_mul] at ha hb hc
        have hcomm_φ : partialDerivReal 2 (partialDerivReal l φ) =
            partialDerivReal l (partialDerivReal 2 φ) := funext fun x ↦ by
          simpa [multiIndexPartialDeriv_unitMultiIndex] using
            partialDerivReal_comm hφ.2.1 2 (unitMultiIndex l) x
        exact neg_injective (by rw [← ha, hcomm_φ, hb,
          integral_congr_ae ((hcomm l hl).mono fun x hx ↦ by rw [hx]), hc, neg_neg])
      exact ⟨hgrad_to_hess 2 l (hH1_mem 2 l) hstep, hstep⟩
    · push Not at hl; subst hl
      have hkk (j : Fin 3) (hj : j ≠ 2) := hgrad_to_hess j j ((Lp.memLp _).restrict _)
        (hasWeakDeriv_restrict_halfSpace3 (((hwdW j).2.2 2 j).congr_ae
          (by simpa [Measure.restrict_univ] using (hcomm j hj).symm) EventuallyEq.rfl))
      have h22 : HasComplexMultiIndexWeakDeriv halfSpace3
          (unitMultiIndex 2 + unitMultiIndex 2) U1 (H1 2 2) := by
        refine hasComplexMultiIndexWeakDeriv_halfSpace_of_integral_eq
          (((Lp.memLp U1).restrict _).locallyIntegrable hp1)
          ((hH1_mem 2 2).locallyIntegrable hp1) fun φ hφ ↦ ?_
        simp only [habs2, even_two, Even.neg_pow, one_pow, one_mul]
        have hφU : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
        have hU1_pde : ∫ x in halfSpace3, U1 x * resolventTestOp lam φ x =
            ∫ x in halfSpace3, DG_N x 2 * (φ x : ℂ) := by
          have hLhs := isSmoothCompactSupportedOn_resolventTestOpReal lam hφ
          have hrestr : ∫ x in halfSpace3, U1 x * resolventTestOp lam φ x =
              ∫ x : Euclid3, U1 x * resolventTestOp lam φ x := by
            simp_rw [← resolventTestOpReal_ofReal lam φ]
            exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
              simp [image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hLhs.2.2 ht)]
          have hF1_eq : ∫ x : Euclid3, F1 x * (partialDerivReal 2 φ x : ℂ) =
              ∫ x in halfSpace3, G_N x * (partialDerivReal 2 φ x : ℂ) := by
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := halfSpace3)
              (f := fun x ↦ F1 x * (partialDerivReal 2 φ x : ℂ)) fun x hx ↦ by
                rw [image_eq_zero_of_notMem_tsupport fun ht ↦
                  hx ((hφ.partialDerivReal 2).2.2 ht)]; simp]
            exact integral_congr_ae (by
              filter_upwards [ae_restrict_of_ae hF1,
                ae_restrict_mem measurableSet_halfSpace3] with x hx hmem
              rw [hx, oddExt, signedExt_of_mem hmem])
          have hG_ibp := (hwdG 2).setIntegral_mul_eq hφ
          simp only [multiIndexPartialDeriv_unitMultiIndex, habs1, pow_one, neg_one_mul] at hG_ibp
          rw [hrestr, integral_wholeSpaceResGrad_resolventTestOp hq hlamC 2 F1 hφU,
            hF1_eq, hG_ibp, neg_neg]
        have hp00 := (hkk 0 (by decide)).setIntegral_mul_eq hφ
        have hp11 := (hkk 1 (by decide)).setIntegral_mul_eq hφ
        simp only [habs2, even_two, Even.neg_pow, one_pow, one_mul] at hp00 hp11
        have hi_lam : Integrable (fun x ↦ (lam : ℂ) * U1 x * (φ x : ℂ)) μHs := by
          simpa [mul_assoc] using (integrableOn_mul_cc_hs hq ((Lp.memLp U1).restrict _)
            hφU).const_mul (lam : ℂ)
        have hi_d2 (k : Fin 3) := integrableOn_mul_cc_hs hq ((Lp.memLp U1).restrict _)
          (hφU.multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k))
        let D2 (k : Fin 3) (x : Euclid3) : ℂ :=
          multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex k) φ x
        rw [show ∫ x in halfSpace3, U1 x * resolventTestOp lam φ x =
              (∫ x in halfSpace3, (lam : ℂ) * U1 x * (φ x : ℂ)) -
                (∫ x in halfSpace3, U1 x * D2 0 x) - (∫ x in halfSpace3, U1 x * D2 1 x) -
                (∫ x in halfSpace3, U1 x * D2 2 x) by
            rw [← integral_sub4 hi_lam (hi_d2 0) (hi_d2 1) (hi_d2 2)]
            congr 1; ext x; simp only [resolventTestOp, Fin.sum_univ_three]; ring,
          show ∫ x in halfSpace3, U1 x * D2 0 x = _ from hp00,
          show ∫ x in halfSpace3, U1 x * D2 1 x = _ from hp11] at hU1_pde
        rw [show ∫ x in halfSpace3, H1 2 2 x * (φ x : ℂ) =
              (∫ x in halfSpace3, (lam : ℂ) * U1 x * (φ x : ℂ)) -
                (∫ x in halfSpace3, resH hq hlamC 2 0 (W1 0) x * (φ x : ℂ)) -
                (∫ x in halfSpace3, resH hq hlamC 2 1 (W1 1) x * (φ x : ℂ)) -
                (∫ x in halfSpace3, DG_N x 2 * (φ x : ℂ)) by
            rw [← integral_sub4 hi_lam
              (integrableOn_mul_cc_hs hq ((Lp.memLp (resH hq hlamC 2 0 (W1 0))).restrict _) hφU)
              (integrableOn_mul_cc_hs hq ((Lp.memLp (resH hq hlamC 2 1 (W1 1))).restrict _) hφU)
              (integrableOn_mul_cc_hs hq (hDGk 2) hφU)]
            congr 1; ext x; simp only [H1, halfSpaceH1, ne_eq, not_true_eq_false, ↓reduceIte]; ring]
        linear_combination -hU1_pde
      refine ⟨h22, hasComplexMultiIndexWeakDeriv_halfSpace_of_integral_eq
        (((Lp.memLp _).restrict _).locallyIntegrable hp1) ((hH1_mem 2 2).locallyIntegrable hp1)
        fun φ hφ ↦ ?_⟩
      simp only [multiIndexPartialDeriv_unitMultiIndex, habs1, pow_one, neg_one_mul]
      have h1 := (hasWeakDeriv_restrict_halfSpace3 (hwd1.2.2 2 2)).setIntegral_mul_eq
        (hφ.partialDerivReal 2)
      have h2 := h22.setIntegral_mul_eq hφ
      simp only [multiIndexPartialDeriv_unitMultiIndex, habs1, habs2, pow_one, even_two,
        Even.neg_pow, one_pow, one_mul, neg_one_mul] at h1 h2
      exact neg_injective (by rw [← h1, ← secondPartialDeriv_eq hφ.2.1 2, h2, neg_neg])
private lemma halfSpaceNeumann_isWeakSol {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)]
    {lam : ℝ} (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re)
    {f G_N : Euclid3 → ℂ} {DG_N : Euclid3 → Vec3C}
    (hf : MemLp f (pQ q) μHs) (hG : MemLp G_N (pQ q) μHs) (hDG : MemLp DG_N (pQ q) μHs)
    (hwdG : HasWeakGradScalarOn halfSpace3 G_N DG_N)
    {F0 F1 : Lq q} (hF0 : (F0 : Euclid3 → ℂ) =ᵐ[volume] evenExt (fun x ↦ f x + DG_N x 2))
    (hF1 : (F1 : Euclid3 → ℂ) =ᵐ[volume] oddExt G_N)
    {Dv : Euclid3 → Vec3C} {D2v : Euclid3 → Mat3C}
    (hDv_mem : MemLp Dv (pQ q) μHs) (hD2v_mem : MemLp D2v (pQ q) μHs)
    (hwd_v : HasWeakGradScalarOn halfSpace3 (fun x ↦ resB hq hlamC F0 x - resG hq hlamC 2 F1 x) Dv)
    (hwd_dv2 : ∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ Dv x k) (fun x ↦ D2v x (k, l)))
    (hpde_ae : (fun x ↦ (lam : ℂ) * (resB hq hlamC F0 x - resG hq hlamC 2 F1 x) -
        ∑ k : Fin 3, D2v x (k, k)) =ᵐ[μHs] f) :
    IsHalfSpaceNeumannResolvent lam f G_N DG_N
      (fun x ↦ resB hq hlamC F0 x - resG hq hlamC 2 F1 x) Dv := by
  set U0 := resB hq hlamC F0; set U1 := resG hq hlamC 2 F1
  set v : Euclid3 → ℂ := fun x ↦ U0 x - U1 x
  have hv_mem : MemLp v (pQ q) μHs := ((Lp.memLp U0).restrict _).sub ((Lp.memLp U1).restrict _)
  have hDGk (k : Fin 3) := memLp_coord_hs hDG k; have hDvk (k : Fin 3) := memLp_coord_hs hDv_mem k
  have hD2kk (k : Fin 3) := memLp_coord_hs hD2v_mem (k, k)
  refine ⟨hwd_v, hwdG, fun φ hφ ↦ ?_⟩
  have hLHS_int (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x ↦ (lam : ℂ) * v x * (ψ x : ℂ) +
        ∑ k : Fin 3, Dv x k * (partialDerivReal k ψ x : ℂ)) μHs :=
    (show Integrable (fun x ↦ (lam : ℂ) * v x * (ψ x : ℂ)) μHs by
      simpa [mul_assoc] using (integrableOn_mul_cc_hs hq hv_mem hψ).const_mul (lam : ℂ)).add
      (integrable_finsetSum _ fun k _ ↦ integrableOn_mul_cc_hs hq (hDvk k) (hψ.partialDerivReal k))
  have hRHS_int (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      Integrable (fun x ↦ f x * (ψ x : ℂ) + DG_N x 2 * (ψ x : ℂ) +
        G_N x * (partialDerivReal 2 ψ x : ℂ)) μHs :=
    ((integrableOn_mul_cc_hs hq hf hψ).add (integrableOn_mul_cc_hs hq (hDGk 2) hψ)).add
      (integrableOn_mul_cc_hs hq hG (hψ.partialDerivReal 2))
  have hvar_even (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ)
      (hψ_ev : ∀ x, ψ (reflect3 x) = ψ x) :
      ∫ x in halfSpace3, ((lam : ℂ) * v x * (ψ x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k ψ x : ℂ)) =
        ∫ x in halfSpace3, (f x * (ψ x : ℂ) + DG_N x 2 * (ψ x : ℂ) +
          G_N x * (partialDerivReal 2 ψ x : ℂ)) := by
    rw [← halfSpace_even_test_ibp hq lam hv_mem hDv_mem hwd_v hψ hψ_ev]
    have hU0_ev : (fun x ↦ U0 (reflect3 x)) =ᵐ[volume] U0 := by
      simpa using wholeSpaceResBase_comp_reflect3 hq hlam hlamC (c := 1) (F := F0) (by
        filter_upwards [hF0, reflect3.measurePreserving.quasiMeasurePreserving.ae hF0,
          evenExt_ae_even (fun x ↦ f x + DG_N x 2)] with x h1 h2 h3; rw [h2, h1, h3, one_mul])
    have hU1_ev : (fun x ↦ U1 (reflect3 x)) =ᵐ[volume] U1 :=
      wholeSpaceResGrad2_even_of_odd hq hlam hlamC (F := F1) (by
        filter_upwards [hF1, reflect3.measurePreserving.quasiMeasurePreserving.ae hF1,
          oddExt_ae_odd G_N] with x h1 h2 h3; rw [h2, h1, h3])
    have hiU0 := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp U0) (memLp_resolventTestOp lam q hψ))
    have hiU1 := (norm_integral_mul_le_lpNorm_mul hq (Lp.memLp U1) (memLp_resolventTestOp lam q hψ))
    have h2L : (2 : ℂ) * ∫ x in halfSpace3, v x * resolventTestOp lam ψ x =
        (∫ x : Euclid3, U0 x * resolventTestOp lam ψ x) -
          ∫ x : Euclid3, U1 x * resolventTestOp lam ψ x := by
      rw [← integral_sub hiU0.1 hiU1.1, integral_univ_eq_halfSpace_add_reflect (g := fun x ↦
          U0 x * resolventTestOp lam ψ x - U1 x * resolventTestOp lam ψ x) (hiU0.1.sub hiU1.1),
        show ∫ x in halfSpace3, (U0 (reflect3 x) * resolventTestOp lam ψ (reflect3 x) -
            U1 (reflect3 x) * resolventTestOp lam ψ (reflect3 x)) =
            ∫ x in halfSpace3, (U0 x * resolventTestOp lam ψ x -
              U1 x * resolventTestOp lam ψ x) from integral_congr_ae (by
          filter_upwards [ae_restrict_of_ae hU0_ev, ae_restrict_of_ae hU1_ev] with x h0 h1
          rw [h0, h1, ← resolventTestOp_comp_reflect3 lam hψ.2.1 x,
            show ψ ∘ reflect3 = ψ from funext hψ_ev]), two_mul]
      congr 1 <;> (congr 1; ext x; simp [v, sub_mul])
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    rw [h2L, show ∫ x : Euclid3, U0 x * resolventTestOp lam ψ x = ∫ x : Euclid3, F0 x * (ψ x : ℂ)
          from wholeSpaceResBase_distributional_pde hq hlamC F0 hψ,
      show ∫ x : Euclid3, F0 x * (ψ x : ℂ) =
          ∫ x : Euclid3, signedExt 1 (fun y ↦ f y + DG_N y 2) x * (ψ x : ℂ) from
        integral_congr_ae (hF0.mono fun x hx ↦ by dsimp only; rw [hx]),
      integral_signedExt_parity hq (s := 1) (by norm_num) (by simp)
        (show MemLp (fun y ↦ f y + DG_N y 2) _ _ from hf.add (hDGk 2)) hψ fun x ↦ by
          rw [hψ_ev, one_mul],
      integral_wholeSpaceResGrad_resolventTestOp hq hlamC 2 F1 hψ,
      show ∫ x : Euclid3, F1 x * (partialDerivReal 2 ψ x : ℂ) =
          ∫ x : Euclid3, signedExt (-1) G_N x * (partialDerivReal 2 ψ x : ℂ) from
        integral_congr_ae (hF1.mono fun x hx ↦ by dsimp only; rw [hx]),
      integral_signedExt_parity hq (s := -1) (by norm_num) (by simp) hG (hψ.partialDerivReal 2)
        fun x ↦ by
          have h := partialDerivReal_comp_reflect3 hψ.2.1 2 x
          rw [show ψ ∘ reflect3 = ψ from funext hψ_ev] at h
          simp only [↓reduceIte, neg_one_mul] at h
          rw [show partialDerivReal 2 ψ (reflect3 x) = -partialDerivReal 2 ψ x by linarith]; simp,
      sub_neg_eq_add, ← mul_add]; congr 1
    rw [← integral_add (((integrableOn_mul_cc_hs hq hf hψ).add
          (integrableOn_mul_cc_hs hq (hDGk 2) hψ)).congr (Eventually.of_forall fun x ↦ by
            change f x * (ψ x : ℂ) + DG_N x 2 * (ψ x : ℂ) = _; ring))
        (integrableOn_mul_cc_hs hq hG (hψ.partialDerivReal 2))]
    congr 1; ext x; ring
  have hvar_odd (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ)
      (hψ0 : ∀ x : Euclid3, x 2 = 0 → ψ x = 0) :
      ∫ x in halfSpace3, ((lam : ℂ) * v x * (ψ x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k ψ x : ℂ)) =
        ∫ x in halfSpace3, (f x * (ψ x : ℂ) + DG_N x 2 * (ψ x : ℂ) +
          G_N x * (partialDerivReal 2 ψ x : ℂ)) := by
    have hi_v : Integrable (fun x ↦ (lam : ℂ) * v x * (ψ x : ℂ)) μHs := by
      simpa [mul_assoc] using (integrableOn_mul_cc_hs hq hv_mem hψ).const_mul (lam : ℂ)
    have hi_d2 (k : Fin 3) := integrableOn_mul_cc_hs hq (hD2kk k) hψ
    have hi_dv (k : Fin 3) := integrableOn_mul_cc_hs hq (hDvk k) (hψ.partialDerivReal k)
    have hL : ∫ x in halfSpace3, ((lam : ℂ) * v x * (ψ x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k ψ x : ℂ)) =
        ∫ x in halfSpace3, f x * (ψ x : ℂ) := by
      rw [integral_add hi_v (integrable_finsetSum _ fun k _ ↦ hi_dv k),
        integral_finsetSum _ fun k _ ↦ hi_dv k,
        show ∑ k : Fin 3, ∫ x in halfSpace3, Dv x k * (partialDerivReal k ψ x : ℂ) =
            -∑ k : Fin 3, ∫ x in halfSpace3, D2v x (k, k) * (ψ x : ℂ) by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦
            halfSpace_ibp_cc hq (hwd_dv2 k k) (hDvk k) (hD2kk k) hψ (Or.inr hψ0),
        ← sub_eq_add_neg, ← integral_finsetSum _ fun k _ ↦ hi_d2 k,
        ← integral_sub hi_v (integrable_finsetSum _ fun k _ ↦ hi_d2 k)]
      exact integral_congr_ae (hpde_ae.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [← hx, sub_mul, Finset.sum_mul])
    have hR1 := integrableOn_mul_cc_hs hq hf hψ; have hR2 := integrableOn_mul_cc_hs hq (hDGk 2) hψ
    rw [hL, integral_add (show Integrable (fun x ↦ f x * (ψ x : ℂ) + DG_N x 2 * (ψ x : ℂ)) μHs from
        hR1.add hR2) (integrableOn_mul_cc_hs hq hG (hψ.partialDerivReal 2)),
      integral_add hR1 hR2, halfSpace_ibp_cc hq (hwdG 2) hG (hDGk 2) hψ (Or.inr hψ0),
      add_assoc, add_neg_cancel, add_zero]
  let φe : Euclid3 → ℝ := fun x ↦ (φ x + φ (reflect3 x)) / 2
  let φo : Euclid3 → ℝ := fun x ↦ (φ x - φ (reflect3 x)) / 2
  have hφr := isSmoothCompactSupportedOn_comp_reflect3 hφ
  have hφe : IsSmoothCompactSupportedOn Set.univ φe :=
    ⟨(hφ.1.add hφr.1).comp_left (g := fun r : ℝ ↦ r / 2) (zero_div (2 : ℝ)),
      (hφ.2.1.add hφr.2.1).div_const 2, subset_univ _⟩
  have hφo : IsSmoothCompactSupportedOn Set.univ φo :=
    ⟨(hφ.1.sub hφr.1).comp_left (g := fun r : ℝ ↦ r / 2) (zero_div (2 : ℝ)),
      (hφ.2.1.sub hφr.2.1).div_const 2, subset_univ _⟩
  have hφ_sum (x : Euclid3) : φ x = φe x + φo x := by simp only [φe, φo]; ring
  have hd_sum (k : Fin 3) (x : Euclid3) :
      partialDerivReal k φ x = partialDerivReal k φe x + partialDerivReal k φo x := by
    rw [show φ = fun y ↦ φe y + φo y from funext hφ_sum]
    exact partialDerivReal_add hφe.2.1 hφo.2.1 k x
  rw [show ∫ x in halfSpace3, ((lam : ℂ) * v x * (φ x : ℂ) +
          ∑ k : Fin 3, Dv x k * (partialDerivReal k φ x : ℂ)) =
        (∫ x in halfSpace3, ((lam : ℂ) * v x * (φe x : ℂ) +
            ∑ k : Fin 3, Dv x k * (partialDerivReal k φe x : ℂ))) +
          ∫ x in halfSpace3, ((lam : ℂ) * v x * (φo x : ℂ) +
            ∑ k : Fin 3, Dv x k * (partialDerivReal k φo x : ℂ)) by
      rw [← integral_add (hLHS_int φe hφe) (hLHS_int φo hφo)]
      congr 1; ext x; simp only [hφ_sum x, hd_sum _ x, Complex.ofReal_add, mul_add,
        Finset.sum_add_distrib]; ring,
    hvar_even φe hφe fun x ↦ by simp only [φe, reflect3_invol]; ring,
    hvar_odd φo hφo fun x hx ↦ by
      simp [φo, show reflect3 x = x by ext j; fin_cases j <;> simp [reflect3_apply, hx]],
    ← integral_add (hRHS_int φe hφe) (hRHS_int φo hφo)]
  congr 1; ext x; simp only [hφ_sum x, hd_sum 2 x, Complex.ofReal_add]; ring
private lemma lpNorm_resOp_le {q : ℝ} [Fact (1 ≤ pQ q)] {c B M : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (T : Lq q →L[ℂ] Lq q) (G : Lq q) (hT : c * ‖T‖ ≤ B) (hG : ‖G‖ ≤ 2 * M) :
    c * lpNorm (T G : Euclid3 → ℂ) (pQ q) μHs ≤ 2 * B * M := by
  have h1 := mul_le_mul_of_nonneg_left (((lpNorm_restrict_hs_le (Lp.memLp (T G))).trans_eq
    (by rw [Lp.norm_def, toReal_eLpNorm])).trans (le_opNorm T G)) hc
  have h2 := mul_le_mul hT hG (norm_nonneg _) hB
  rw [mul_assoc] at h2; exact (h1.trans h2).trans_eq (by rw [← mul_assoc, mul_comm B 2])
private lemma lpNorm_resOp1_le {q : ℝ} [Fact (1 ≤ pQ q)] {B M : ℝ} (hB : 0 ≤ B)
    (T : Lq q →L[ℂ] Lq q) (G : Lq q) (hT : ‖T‖ ≤ B) (hG : ‖G‖ ≤ 2 * M) :
    lpNorm (T G : Euclid3 → ℂ) (pQ q) μHs ≤ 2 * B * M := by
  simpa only [one_mul] using lpNorm_resOp_le zero_le_one hB T G ((one_mul _).le.trans hT) hG
private lemma lpNorm_sub4_le_hs {p : ℝ≥0∞} (hp : 1 ≤ p) {a b c d : Euclid3 → ℂ}
    (ha : MemLp a p μHs) (hb : MemLp b p μHs) (hc : MemLp c p μHs) (hd : MemLp d p μHs) :
    lpNorm (fun x ↦ a x - b x - c x - d x) p μHs ≤
      lpNorm a p μHs + lpNorm b p μHs + lpNorm c p μHs + lpNorm d p μHs := by
  have hab : MemLp (fun x ↦ a x - b x) p μHs := ha.sub hb
  have habc : MemLp (fun x ↦ a x - b x - c x) p μHs := hab.sub hc
  linarith only [lpNorm_sub_le_hs hp habc hd, lpNorm_sub_le_hs hp hab hc, lpNorm_sub_le_hs hp ha hb]
private lemma halfSpaceH1_lpNorm_le {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {C₀ lam : ℝ}
    (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re) {G_N : Euclid3 → ℂ} {DG_N : Euclid3 → Vec3C}
    (hDG : MemLp DG_N (pQ q) μHs) {F1 : Lq q} {W1 : Fin 3 → Lq q}
    (hU1 : lam * lpNorm (resG hq hlamC 2 F1 : Euclid3 → ℂ) (pQ q) μHs ≤
      2 * C₀ * (Real.sqrt lam * lpNorm G_N (pQ q) μHs))
    (hHW : ∀ k l : Fin 3, lpNorm (resH hq hlamC 2 l (W1 k) : Euclid3 → ℂ) (pQ q) μHs ≤
      2 * C₀ * lpNorm DG_N (pQ q) μHs) (k l : Fin 3) :
    lpNorm (halfSpaceH1 hq hlamC DG_N F1 W1 k l) (pQ q) μHs ≤
      if (k, l) = (2, 2) then 2 * C₀ * (Real.sqrt lam * lpNorm G_N (pQ q) μHs) +
        (4 * C₀ + 1) * lpNorm DG_N (pQ q) μHs else 2 * C₀ * lpNorm DG_N (pQ q) μHs := by
  by_cases hk : k ≠ 2
  · rw [show halfSpaceH1 hq hlamC DG_N F1 W1 k l = resH hq hlamC 2 l (W1 k) by
      simp [halfSpaceH1, hk], ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).1 hk]
    exact hHW k l
  · push Not at hk; subst hk; by_cases hl : l ≠ 2
    · rw [show halfSpaceH1 hq hlamC DG_N F1 W1 2 l = resH hq hlamC 2 2 (W1 l) by
        simp [halfSpaceH1, hl], ite_eq_right_iff.mpr fun h ↦ absurd (Prod.mk.inj h).2 hl]
      exact hHW l 2
    · push Not at hl; subst hl; simp only [halfSpaceH1, ne_eq, not_true_eq_false, ↓reduceIte]
      have hlam_mul : lpNorm (fun x ↦ (lam : ℂ) * resG hq hlamC 2 F1 x) (pQ q) μHs =
          lam * lpNorm (resG hq hlamC 2 F1 : Euclid3 → ℂ) (pQ q) μHs := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm, show (fun x ↦ (lam : ℂ) * resG hq hlamC 2 F1 x) =
            (lam : ℂ) • (resG hq hlamC 2 F1 : Euclid3 → ℂ) from rfl, eLpNorm_const_smul,
          ENNReal.toReal_mul, ← ofReal_norm, show ‖(lam : ℂ)‖ = lam by
            simp [Real.norm_of_nonneg hlam.le], ENNReal.toReal_ofReal hlam.le]
      refine (lpNorm_sub4_le_hs (ofReal_q_gt_one hq).le (((Lp.memLp _).restrict _).const_mul _)
        ((Lp.memLp _).restrict _) ((Lp.memLp _).restrict _) (memLp_coord_hs hDG 2)).trans ?_
      rw [hlam_mul]
      exact (add_le_add (add_le_add (add_le_add hU1 (hHW 0 0)) (hHW 1 1))
        (lpNorm_coord_le_hs hDG 2)).trans_eq (by ring)
private lemma lpNorm_sub_scaled_le {q : ℝ} (hq : 1 < q) {c A B : ℝ} (hc : 0 ≤ c)
    {u0 u1 : Euclid3 → ℂ} (m0 : MemLp u0 (pQ q) μHs) (m1 : MemLp u1 (pQ q) μHs)
    (h0 : c * lpNorm u0 (pQ q) μHs ≤ A) (h1 : c * lpNorm u1 (pQ q) μHs ≤ B) :
    c * lpNorm (fun x ↦ u0 x - u1 x) (pQ q) μHs ≤ A + B :=
  ((mul_le_mul_of_nonneg_left (lpNorm_sub_le_hs (ofReal_q_gt_one hq).le m0 m1) hc).trans_eq
    (mul_add _ _ _)).trans (add_le_add h0 h1)
private lemma lpNorm_vec_sub_le {q : ℝ} (hq : 1 < q) {c A B : ℝ} (hc : 0 ≤ c)
    {g0 g1 : Fin 3 → Euclid3 → ℂ} (m0 : ∀ k, MemLp (g0 k) (pQ q) μHs)
    (m1 : ∀ k, MemLp (g1 k) (pQ q) μHs) (h0 : ∀ k, c * lpNorm (g0 k) (pQ q) μHs ≤ A)
    (h1 : ∀ k, c * lpNorm (g1 k) (pQ q) μHs ≤ B) :
    c * lpNorm (fun x ↦ WithLp.toLp 2 fun k ↦ g0 k x - g1 k x) (pQ q) μHs ≤ 3 * (A + B) := by
  refine (mul_le_mul_of_nonneg_left (lpNorm_euclid_le_sum_hs (ofReal_q_gt_one hq).le
    (memLp_toLp_hs (g := fun k x ↦ g0 k x - g1 k x) fun k ↦ (m0 k).sub (m1 k))) hc).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ : Fin 3 ↦ A + B) fun k _ ↦
    lpNorm_sub_scaled_le hq hc (m0 k) (m1 k) (h0 k) (h1 k)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
private lemma lpNorm_mat_sub_le {q : ℝ} (hq : 1 < q) {A B D : ℝ}
    {h0 h1 : Fin 3 → Fin 3 → Euclid3 → ℂ} (m0 : ∀ k l, MemLp (h0 k l) (pQ q) μHs)
    (m1 : ∀ k l, MemLp (h1 k l) (pQ q) μHs) (hh0 : ∀ k l, lpNorm (h0 k l) (pQ q) μHs ≤ A)
    (hh1 : ∀ k l, lpNorm (h1 k l) (pQ q) μHs ≤ if (k, l) = (2, 2) then B else D) :
    lpNorm (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦ h0 p.1 p.2 x - h1 p.1 p.2 x)
      (pQ q) μHs ≤ 9 * A + B + 8 * D := by
  refine ((lpNorm_euclid_le_sum_hs (ofReal_q_gt_one hq).le (memLp_toLp_hs
    (g := fun (p : Fin 3 × Fin 3) x ↦ h0 p.1 p.2 x - h1 p.1 p.2 x)
    fun p ↦ (m0 p.1 p.2).sub (m1 p.1 p.2))).trans (Finset.sum_le_sum fun p _ ↦
      (lpNorm_sub_le_hs (ofReal_q_gt_one hq).le (m0 p.1 p.2) (m1 p.1 p.2)).trans
        (add_le_add (hh0 p.1 p.2) (hh1 p.1 p.2)))).trans_eq ?_
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]; ring
private lemma halfSpace_coeff_le {C₀ nf nGs nDG : ℝ} (hC₀ : 0 < C₀) (hnf : 0 ≤ nf) (hg : 0 ≤ nGs) :
    (2 * C₀ * (nf + nDG) + 2 * C₀ * nGs) + 3 * (2 * C₀ * (nf + nDG) + 2 * C₀ * nGs) +
      (9 * (2 * C₀ * (nf + nDG)) + (2 * C₀ * nGs + (4 * C₀ + 1) * nDG) + 8 * (2 * C₀ * nDG)) ≤
      (46 * C₀ + 1) * (nf + nGs + nDG) := by nlinarith only [hC₀, hnf, hg]
private lemma halfSpaceNeumann_est {q : ℝ} (hq : 1 < q) [Fact (1 ≤ pQ q)] {C₀ lam : ℝ}
    (hC₀pos : 0 < C₀) (hlam : 0 < lam) (hlamC : 0 < (lam : ℂ).re)
    {f G_N : Euclid3 → ℂ} {DG_N : Euclid3 → Vec3C}
    (hf : MemLp f (pQ q) μHs) (hG : MemLp G_N (pQ q) μHs) (hDG : MemLp DG_N (pQ q) μHs)
    (hB_op : ‖(lam : ℂ)‖ * ‖resB hq hlamC‖ ≤ C₀)
    (hG_op : ∀ k : Fin 3, Real.sqrt ‖(lam : ℂ)‖ * ‖resG hq hlamC k‖ ≤ C₀)
    (hH_op : ∀ k l : Fin 3, ‖resH hq hlamC k l‖ ≤ C₀)
    {F0 F1 : Lq q} {W1 : Fin 3 → Lq q}
    (hF0_ae : (F0 : Euclid3 → ℂ) =ᵐ[volume] signedExt 1 fun x ↦ f x + DG_N x 2)
    (hF1_ae : (F1 : Euclid3 → ℂ) =ᵐ[volume] signedExt (-1) G_N)
    (hW_ae : ∀ k : Fin 3, (W1 k : Euclid3 → ℂ) =ᵐ[volume] signedExt (-1) fun x ↦ DG_N x k)
    (hH1_mem : ∀ k l : Fin 3, MemLp (halfSpaceH1 hq hlamC DG_N F1 W1 k l) (pQ q) μHs) :
    lam * lpNorm (fun x ↦ resB hq hlamC F0 x - resG hq hlamC 2 F1 x) (pQ q) μHs +
      Real.sqrt lam * lpNorm (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
        resG hq hlamC k F0 x - resH hq hlamC 2 k F1 x) (pQ q) μHs +
      lpNorm (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
        resH hq hlamC p.1 p.2 F0 x - halfSpaceH1 hq hlamC DG_N F1 W1 p.1 p.2 x) (pQ q) μHs ≤
      (46 * C₀ + 1) * (lpNorm f (pQ q) μHs + Real.sqrt lam * lpNorm G_N (pQ q) μHs +
        lpNorm DG_N (pQ q) μHs) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (ofReal_q_gt_one hq).le
  rw [show ‖(lam : ℂ)‖ = lam by simp [Real.norm_of_nonneg hlam.le]] at hB_op hG_op
  have hN {s : ℂ} (hs : ‖s‖ = 1) {g : Euclid3 → ℂ} (hg : MemLp g (pQ q) μHs) {G : Lq q}
      (hGe : (G : Euclid3 → ℂ) =ᵐ[volume] signedExt s g) : ‖G‖ ≤ 2 * lpNorm g (pQ q) μHs := by
    rw [Lp.norm_def, eLpNorm_congr_ae hGe, toReal_eLpNorm]; exact lpNorm_signedExt_le hs hp1 hg
  have hF0_n : ‖F0‖ ≤ 2 * (lpNorm f (pQ q) μHs + lpNorm DG_N (pQ q) μHs) :=
    (hN (by simp) (hf.add (memLp_coord_hs hDG 2)) hF0_ae).trans (mul_le_mul_of_nonneg_left
      ((lpNorm_add_le_hs hp1 hf (memLp_coord_hs hDG 2)).trans
        (add_le_add le_rfl (lpNorm_coord_le_hs hDG 2))) (by norm_num))
  have hF1_n : ‖F1‖ ≤ 2 * lpNorm G_N (pQ q) μHs := hN (by simp) hG hF1_ae
  have hWk_n (k : Fin 3) : ‖W1 k‖ ≤ 2 * lpNorm DG_N (pQ q) μHs :=
    (hN (by simp) (memLp_coord_hs hDG k) (hW_ae k)).trans
      (mul_le_mul_of_nonneg_left (lpNorm_coord_le_hs hDG k) (by norm_num))
  have hU1_bd : lam * lpNorm (resG hq hlamC 2 F1 : Euclid3 → ℂ) (pQ q) μHs ≤
      2 * C₀ * (Real.sqrt lam * lpNorm G_N (pQ q) μHs) := by
    have h := mul_le_mul_of_nonneg_left (lpNorm_resOp_le (Real.sqrt_nonneg lam) hC₀pos.le
      (resG hq hlamC 2) F1 (hG_op 2) hF1_n) (Real.sqrt_nonneg lam)
    rwa [← mul_assoc, Real.mul_self_sqrt hlam.le, mul_left_comm] at h
  have hHW_bd (k l : Fin 3) : lpNorm (resH hq hlamC 2 l (W1 k) : Euclid3 → ℂ) (pQ q) μHs ≤
      2 * C₀ * lpNorm DG_N (pQ q) μHs :=
    lpNorm_resOp1_le hC₀pos.le (resH hq hlamC 2 l) (W1 k) (hH_op 2 l) (hWk_n k)
  have hv := lpNorm_sub_scaled_le hq hlam.le ((Lp.memLp (resB hq hlamC F0)).restrict halfSpace3)
    ((Lp.memLp (resG hq hlamC 2 F1)).restrict halfSpace3)
    (lpNorm_resOp_le hlam.le hC₀pos.le (resB hq hlamC) F0 hB_op hF0_n) hU1_bd
  have hDv := lpNorm_vec_sub_le hq (Real.sqrt_nonneg lam)
    (fun k ↦ (Lp.memLp (resG hq hlamC k F0)).restrict halfSpace3)
    (fun k ↦ (Lp.memLp (resH hq hlamC 2 k F1)).restrict halfSpace3)
    (fun k ↦ lpNorm_resOp_le (Real.sqrt_nonneg lam) hC₀pos.le (resG hq hlamC k) F0 (hG_op k) hF0_n)
    (fun k ↦ (mul_le_mul_of_nonneg_left (lpNorm_resOp1_le hC₀pos.le (resH hq hlamC 2 k) F1
      (hH_op 2 k) hF1_n) (Real.sqrt_nonneg lam)).trans_eq (mul_left_comm _ _ _))
  have hD2v := lpNorm_mat_sub_le hq
    (fun k l ↦ (Lp.memLp (resH hq hlamC k l F0)).restrict halfSpace3) hH1_mem
    (fun k l ↦ lpNorm_resOp1_le hC₀pos.le (resH hq hlamC k l) F0 (hH_op k l) hF0_n)
    (halfSpaceH1_lpNorm_le hq hlam hlamC hDG hU1_bd hHW_bd)
  exact (add_le_add (add_le_add hv hDv) hD2v).trans (halfSpace_coeff_le hC₀pos
    ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg lam) ENNReal.toReal_nonneg))
/-- **Half-space 3D Neumann resolvent existence and $\lambda$-uniform $W^{2,q}$ estimates**. -/
theorem exists_halfSpace_neumann_resolvent {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), 0 < lam →
      ∀ (f G_N : Euclid3 → ℂ) (DG_N : Euclid3 → Vec3C),
        MemLp f (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp G_N (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp DG_N (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        HasWeakGradScalarOn halfSpace3 G_N DG_N →
        ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
          HasWeakGradScalarOn halfSpace3 v Dv ∧
          (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
            (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) ∧
          (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
            (unitMultiIndex l) (fun x ↦ Dv x k) (fun x ↦ D2v x (k, l))) ∧
          MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          MemLp D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
          IsHalfSpaceNeumannResolvent lam f G_N DG_N v Dv ∧
          (fun x ↦ (lam : ℂ) * v x - ∑ k : Fin 3, D2v x (k, k))
            =ᵐ[volume.restrict halfSpace3] f ∧
          lam * lpNorm v (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            Real.sqrt lam * lpNorm Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
            C * (lpNorm f (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              Real.sqrt lam * lpNorm G_N (ENNReal.ofReal q) (volume.restrict halfSpace3) +
              lpNorm DG_N (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  have hp : (1 : ℝ≥0∞) < pQ q := ofReal_q_gt_one hq
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := hp.le; have : Fact (1 ≤ pQ q) := ⟨hp1⟩
  obtain ⟨C₀, hC₀pos, hRes, _⟩ := exists_wholeSpaceRes_opNorm_le hp ENNReal.ofReal_ne_top
  refine ⟨46 * C₀ + 1, by positivity, fun lam hlam f G_N DG_N hf hG hDG hwdG ↦ ?_⟩
  have hlamC : 0 < (lam : ℂ).re := by simpa using hlam
  have hF0_mem : MemLp (signedExt 1 fun x ↦ f x + DG_N x 2) (pQ q) volume :=
    (memLp_signedExt (s := 1) (by simp) hp1 (hf.add (memLp_coord_hs hDG 2))).1
  have hF1_mem := (memLp_signedExt (s := -1) (by simp) hp1 hG).1
  have hW_mem (k : Fin 3) := (memLp_signedExt (s := -1) (by simp) hp1 (memLp_coord_hs hDG k)).1
  let F0 : Lq q := hF0_mem.toLp _; let F1 : Lq q := hF1_mem.toLp _
  let W1 (k : Fin 3) : Lq q := (hW_mem k).toLp _
  have hwd0 := wholeSpaceRes_weak_derivs hq hlamC F0
  have hwd1 := wholeSpaceRes_weak_derivs hq hlamC F1
  obtain ⟨hH1_mem, hU1_d2⟩ := halfSpaceNeumann_U1_d2 hq hlam hlamC hG hDG hwdG hF1_mem.coeFn_toLp
    fun k ↦ (hW_mem k).coeFn_toLp
  let v : Euclid3 → ℂ := fun x ↦ resB hq hlamC F0 x - resG hq hlamC 2 F1 x
  let Dv : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    resG hq hlamC k F0 x - resH hq hlamC 2 k F1 x
  let D2v : Euclid3 → Mat3C := fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
    resH hq hlamC p.1 p.2 F0 x - halfSpaceH1 hq hlamC DG_N F1 W1 p.1 p.2 x
  have hv_mem : MemLp v (pQ q) μHs := ((Lp.memLp _).restrict _).sub ((Lp.memLp _).restrict _)
  have hDv_mem : MemLp Dv (pQ q) μHs := memLp_toLp_hs fun k ↦
    ((Lp.memLp _).restrict _).sub ((Lp.memLp _).restrict _)
  have hD2v_mem : MemLp D2v (pQ q) μHs := memLp_toLp_hs fun p ↦
    ((Lp.memLp _).restrict _).sub (hH1_mem p.1 p.2)
  have hwd_v : HasWeakGradScalarOn halfSpace3 v Dv := fun k ↦ hasWeakDeriv_halfSpace_sub
    (hasWeakDeriv_restrict_halfSpace3 (hwd0.1 k)) (hasWeakDeriv_restrict_halfSpace3 (hwd1.2.2 2 k))
  have hwd_d2v (k l : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3
      (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l)) :=
    hasWeakDeriv_halfSpace_sub (hasWeakDeriv_restrict_halfSpace3 (hwd0.2.1 k l)) (hU1_d2 k l).1
  have hwd_dv2 (k l : Fin 3) : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex l)
      (fun x ↦ Dv x k) (fun x ↦ D2v x (k, l)) :=
    hasWeakDeriv_halfSpace_sub (hasWeakDeriv_restrict_halfSpace3 (hwd0.2.2 k l)) (hU1_d2 k l).2
  have hpde_ae : (fun x ↦ (lam : ℂ) * v x - ∑ k : Fin 3, D2v x (k, k)) =ᵐ[μHs] f := by
    filter_upwards [ae_restrict_of_ae (wholeSpaceRes_pde_ae hq hlamC F0),
      ae_restrict_of_ae hF0_mem.coeFn_toLp, ae_restrict_mem measurableSet_halfSpace3]
      with x h0x hF0x hx
    simp only [v, D2v, Fin.sum_univ_three, halfSpaceH1, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, ↓reduceIte, not_true_eq_false]
    simp only [Fin.sum_univ_three] at h0x; rw [hF0x, signedExt_of_mem hx] at h0x
    linear_combination h0x
  have hsol : IsHalfSpaceNeumannResolvent lam f G_N DG_N v Dv :=
    halfSpaceNeumann_isWeakSol hq hlam hlamC hf hG hDG hwdG hF0_mem.coeFn_toLp
      hF1_mem.coeFn_toLp hDv_mem hD2v_mem hwd_v hwd_dv2 hpde_ae
  obtain ⟨hB_op, hG_op, hH_op⟩ := hRes (lam : ℂ) hlamC
  exact ⟨v, Dv, D2v, hwd_v, hwd_d2v, hwd_dv2, hv_mem, hDv_mem, hD2v_mem, hsol, hpde_ae,
    halfSpaceNeumann_est hq hC₀pos hlam hlamC hf hG hDG hB_op hG_op hH_op hF0_mem.coeFn_toLp
      hF1_mem.coeFn_toLp (fun k ↦ (hW_mem k).coeFn_toLp) hH1_mem⟩
/-- **Half-space 3D Neumann resolvent $\lambda$-uniform $W^{2,q}$ a priori estimate**. -/
theorem exists_halfSpace_neumann_apriori {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), 0 < lam →
      ∀ (f G_N : Euclid3 → ℂ) (DG_N : Euclid3 → Vec3C)
        (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        MemLp f (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp G_N (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp DG_N (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) →
        (∀ k l : Fin 3, HasComplexMultiIndexWeakDeriv halfSpace3
          (unitMultiIndex k + unitMultiIndex l) v (fun x ↦ D2v x (k, l))) →
        IsHalfSpaceNeumannResolvent lam f G_N DG_N v Dv →
        MemLp D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ∧
        lam * lpNorm v (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          Real.sqrt lam * lpNorm Dv (ENNReal.ofReal q) (volume.restrict halfSpace3) +
          lpNorm D2v (ENNReal.ofReal q) (volume.restrict halfSpace3) ≤
          C * (lpNorm f (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            Real.sqrt lam * lpNorm G_N (ENNReal.ofReal q) (volume.restrict halfSpace3) +
            lpNorm DG_N (ENNReal.ofReal q) (volume.restrict halfSpace3)) := by
  obtain ⟨C, hCpos, hsolve⟩ := exists_halfSpace_neumann_resolvent hq
  refine ⟨C, hCpos, fun lam hlam f G_N DG_N v Dv D2v hf hG hDG hv hDv hD2v hsol ↦ ?_⟩
  obtain ⟨v', Dv', D2v', _, hD2v', _, hv', hDv', hD2v'_mem, hsol', _, hbd⟩ :=
    hsolve lam hlam f G_N DG_N hf hG hDG hsol.2.1
  obtain ⟨hv_ae, hDv_ae⟩ := halfSpaceNeumann_compat hq hq hlam hv hDv hv' hDv' hsol hsol'
  have hD2v_ae : D2v =ᵐ[μHs] D2v' := by
    have hc (k l : Fin 3) := ((hD2v k l).congr_ae hv_ae EventuallyEq.rfl).ae_eq
      isOpen_halfSpace3 (hD2v' k l)
    filter_upwards [hc 0 0, hc 0 1, hc 0 2, hc 1 0, hc 1 1, hc 1 2, hc 2 0, hc 2 1, hc 2 2] with x
      h00 h01 h02 h10 h11 h12 h20 h21 h22; ext ⟨k, l⟩; fin_cases k <;> fin_cases l <;> assumption
  refine ⟨hD2v'_mem.ae_eq hD2v_ae.symm, ?_⟩
  simpa only [lpNorm, eLpNorm_congr_ae hv_ae, eLpNorm_congr_ae hDv_ae, eLpNorm_congr_ae hD2v_ae]
    using hbd
end ExistenceAndApriori
end TauCeti.PDE
end
end
