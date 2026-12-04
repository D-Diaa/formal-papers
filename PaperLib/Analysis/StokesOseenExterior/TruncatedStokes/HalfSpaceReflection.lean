module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceNeumann
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.SobolevBridge
public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes

import all PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.WholeSpaceStokes
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.Sobolev.HalfSpaceDensity
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Half-Space Reflection, Normal-Trace Divergence, and $W^{1,q}$ Trace/Duality

Provides `HasDivWithZeroNormalTraceOnHalfSpace`, the vertical reflection `reflectHs3`, even/odd
extensions `evenExtHs`, `oddExtHs`, `reflectVecEvenOdd`, integration by parts on `halfSpace3`
(`halfSpace3_ibp_cc`), weak gradient / divergence preservation across $\{x_3 = 0\}$
(`hasWeakGradScalarOn_evenExtHs`, `hasDistributionalDiv_reflectVecEvenOdd`), and the 3D
$W^{1,q}(\mathbb{R}^3_+)$ density, divergence duality, and zero-trace characterizations
(`exists_seq_cc_univ_tendsto_w1q_halfSpace3`, `halfSpace3_div_duality_of_w1q`,
`hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension`,
`zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3`,
`hasDivWithZeroNormalTraceOnHalfSpace_of_hasZeroDirichletTraceOn`).
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace


section ReflectionAndNormalTrace

private abbrev μHs3 : Measure Euclid3 := volume.restrict halfSpace3
private abbrev pQ3 (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private lemma ofReal_q_gt_one_ht {q : ℝ} (hq : 1 < q) : (1 : ℝ≥0∞) < pQ3 q := by
  rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq

private lemma fact_one_le_ofReal_ht {q : ℝ} (hq : 1 < q) : Fact (1 ≤ pQ3 q) :=
  ⟨(ofReal_q_gt_one_ht hq).le⟩

/-- Distributional divergence $\mathrm{div}\, G = g$ on $\mathbb{R}^3_+$ with vanishing normal
trace $G_3|_{x_3 = 0} = 0$, tested against all $\varphi \in C_c^\infty(\mathbb{R}^3)$. -/
@[expose] def HasDivWithZeroNormalTraceOnHalfSpace (G : Euclid3 → Vec3C) (g : Euclid3 → ℂ) :
    Prop :=
  ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
    ∫ x in halfSpace3, (∑ j : Fin 3, G x j * (partialDerivReal j φ x : ℂ)) =
      -∫ x in halfSpace3, g x * (φ x : ℂ)

@[simp]
lemma hasDivWithZeroNormalTraceOnHalfSpace_zero :
    HasDivWithZeroNormalTraceOnHalfSpace 0 0 := fun _ _ ↦ by simp

lemma HasDivWithZeroNormalTraceOnHalfSpace.hasDistributionalDiv {G : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} (h : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    HasDistributionalDiv halfSpace3 G g := by
  intro φ hφ
  exact h φ ⟨hφ.1, hφ.2.1, subset_univ _⟩

/-- Reflection across the hyperplane $\{x_3 = 0\}$ as a linear isometry of $\mathbb{R}^3$. -/
def reflectHs3 : Euclid3 ≃ₗᵢ[ℝ] Euclid3 where
  toFun x := WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -x 2 else x j
  invFun x := WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -x 2 else x j
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' c x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]; simp

@[simp]
lemma reflectHs3_apply (x : Euclid3) (j : Fin 3) :
    reflectHs3 x j = if j = 2 then -x 2 else x j := by rfl

@[simp]
lemma reflectHs3_invol (x : Euclid3) : reflectHs3 (reflectHs3 x) = x := reflectHs3.left_inv x

/-- Even reflection of a scalar function from $\mathbb{R}^3_+$ to $\mathbb{R}^3$. -/
@[expose] def evenExtHs (f : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  if 0 < x 2 then f x else f (reflectHs3 x)

/-- Odd reflection of a scalar function from $\mathbb{R}^3_+$ to $\mathbb{R}^3$. -/
@[expose] def oddExtHs (f : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  if 0 < x 2 then f x else -f (reflectHs3 x)

/-- Even-tangential / odd-normal reflection of a vector field from $\mathbb{R}^3_+$ to
$\mathbb{R}^3$. -/
@[expose] def reflectVecEvenOdd (F : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    if j = 2 then oddExtHs (fun y ↦ F y 2) x else evenExtHs (fun y ↦ F y j) x

@[simp]
lemma evenExtHs_of_pos (f : Euclid3 → ℂ) {x : Euclid3} (hx : 0 < x 2) :
    evenExtHs f x = f x := by simp [evenExtHs, hx]

@[simp]
lemma oddExtHs_of_pos (f : Euclid3 → ℂ) {x : Euclid3} (hx : 0 < x 2) :
    oddExtHs f x = f x := by simp [oddExtHs, hx]

@[simp]
lemma reflectVecEvenOdd_apply (F : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    reflectVecEvenOdd F x j =
      if j = 2 then oddExtHs (fun y ↦ F y 2) x else evenExtHs (fun y ↦ F y j) x := rfl

@[simp]
lemma reflectVecEvenOdd_of_pos (F : Euclid3 → Vec3C) {x : Euclid3} (hx : 0 < x 2) :
    reflectVecEvenOdd F x = F x := by
  ext j; fin_cases j <;> simp [hx]

private lemma volume_hyperplane_zero_ht :
    (volume : Measure Euclid3) {x : Euclid3 | x 2 = 0} = 0 := by
  let S : Submodule ℝ Euclid3 :=
    LinearMap.ker (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) 2).toLinearMap
  exact Measure.addHaar_submodule volume S fun htop ↦ by
    have h1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 0 := by
      change EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S; rw [htop]; exact Submodule.mem_top
    simp at h1

private lemma ae_coord2_ne_zero_ht : ∀ᵐ x : Euclid3 ∂volume, x 2 ≠ 0 := by
  rw [ae_iff]; simpa using volume_hyperplane_zero_ht

private abbrev halfSpace3NegHs : Set Euclid3 := {x : Euclid3 | x 2 < 0}

private lemma measurableSet_halfSpace3NegHs : MeasurableSet halfSpace3NegHs :=
  (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const).measurableSet

private lemma measurePreserving_reflectHs3_neg :
    MeasurePreserving reflectHs3 (volume.restrict halfSpace3NegHs) μHs3 := by
  simpa [show reflectHs3 ⁻¹' halfSpace3 = halfSpace3NegHs by
    ext x; simp [mem_halfSpace3_iff, reflectHs3_apply]] using
    reflectHs3.measurePreserving.restrict_preimage measurableSet_halfSpace3

private lemma integral_univ_eq_halfSpace_add_reflect_ht {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Euclid3 → E} (hg : Integrable g (volume : Measure Euclid3)) :
    ∫ x : Euclid3, g x = (∫ x in halfSpace3, g x) + ∫ x in halfSpace3, g (reflectHs3 x) := by
  have hunion : (halfSpace3 ∪ halfSpace3NegHs : Set Euclid3) =ᵐ[volume] Set.univ := by
    rw [ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_halfSpace3_iff, halfSpace3NegHs,
        mem_ofPred_eq, not_or, not_lt] at hx; exact le_antisymm hx.1 hx.2)
      volume_hyperplane_zero_ht⟩
  have hdisj : Disjoint halfSpace3 halfSpace3NegHs :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr ((mem_halfSpace3_iff x).mp h1).le h2
  rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
    setIntegral_union hdisj measurableSet_halfSpace3NegHs hg.integrableOn hg.integrableOn]
  congr 1
  have hmp : MeasurePreserving reflectHs3 μHs3 (volume.restrict halfSpace3NegHs) := by
    simpa [show reflectHs3 ⁻¹' halfSpace3NegHs = halfSpace3 by
      ext x; simp [mem_halfSpace3_iff, reflectHs3_apply]] using
      reflectHs3.measurePreserving.restrict_preimage measurableSet_halfSpace3NegHs
  exact (hmp.integral_comp' (f := reflectHs3.toHomeomorph.toMeasurableEquiv) (g := g)).symm

private lemma memLp_signedExtHs {s : ℂ} (hs : ‖s‖ = 1) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hf : MemLp f p μHs3) :
    MemLp (fun x ↦ if 0 < x 2 then f x else s * f (reflectHs3 x)) p volume ∧
      lpNorm (fun x ↦ if 0 < x 2 then f x else s * f (reflectHs3 x)) p volume ≤
        2 * lpNorm f p μHs3 := by
  let g : Euclid3 → ℂ := fun x ↦ if 0 < x 2 then f x else s * f (reflectHs3 x)
  have h1 := (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hf
  have h2 := (memLp_indicator_iff_restrict measurableSet_halfSpace3NegHs.nullMeasurableSet).mpr
    ((hf.comp_measurePreserving measurePreserving_reflectHs3_neg).const_mul s)
  have hae : (halfSpace3.indicator f +
      halfSpace3NegHs.indicator (fun x ↦ s * f (reflectHs3 x))) =ᵐ[volume] g := by
    filter_upwards [ae_coord2_ne_zero_ht] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [g, mem_halfSpace3_iff, hlt, not_lt.mpr hlt.le]
    · simp [g, mem_halfSpace3_iff, hgt, not_lt.mpr hgt.le]
  have hel : eLpNorm g p volume ≤ 2 * eLpNorm f p μHs3 := by
    rw [← eLpNorm_congr_ae hae]
    exact (eLpNorm_add_le hp).trans_eq (by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3NegHs.nullMeasurableSet,
        show (fun x ↦ s * f (reflectHs3 x)) = s • (f ∘ reflectHs3) from rfl,
        eLpNorm_const_smul, ← ofReal_norm, hs, ENNReal.ofReal_one, one_mul,
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_reflectHs3_neg,
        two_mul])
  refine ⟨(h1.add h2).ae_eq hae, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hf.eLpNorm_ne_top) hel

lemma memLp_evenExtHs {q : ℝ} (hq : 1 < q) {f : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict halfSpace3)) :
    MemLp (evenExtHs f) (ENNReal.ofReal q) volume ∧
      lpNorm (evenExtHs f) (ENNReal.ofReal q) volume ≤
        2 * lpNorm f (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have heq : evenExtHs f = fun x ↦ if 0 < x 2 then f x else (1 : ℂ) * f (reflectHs3 x) := by
    ext x; simp [evenExtHs]
  rw [heq]
  exact memLp_signedExtHs (s := 1) (by simp) (ofReal_q_gt_one_ht hq).le hf

lemma memLp_oddExtHs {q : ℝ} (hq : 1 < q) {f : Euclid3 → ℂ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict halfSpace3)) :
    MemLp (oddExtHs f) (ENNReal.ofReal q) volume ∧
      lpNorm (oddExtHs f) (ENNReal.ofReal q) volume ≤
        2 * lpNorm f (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have heq : oddExtHs f = fun x ↦ if 0 < x 2 then f x else (-1 : ℂ) * f (reflectHs3 x) := by
    ext x; simp [oddExtHs]
  rw [heq]
  exact memLp_signedExtHs (s := -1) (by simp) (ofReal_q_gt_one_ht hq).le hf

lemma memLp_reflectVecEvenOdd {q : ℝ} (hq : 1 < q) {F : Euclid3 → Vec3C}
    (hF : MemLp F (ENNReal.ofReal q) (volume.restrict halfSpace3)) :
    MemLp (reflectVecEvenOdd F) (ENNReal.ofReal q) volume ∧
      lpNorm (reflectVecEvenOdd F) (ENNReal.ofReal q) volume ≤
        2 * lpNorm F (ENNReal.ofReal q) (volume.restrict halfSpace3) := by
  have hp : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_ht hq).le
  let T : Vec3C ≃ₗᵢ[ℂ] Vec3C :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -v 2 else v j
      invFun := fun v ↦ WithLp.toLp 2 fun j : Fin 3 ↦ if j = 2 then -v 2 else v j
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun v ↦ by ext j; fin_cases j <;> simp
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]; simp }
  have hT (v : Vec3C) (j : Fin 3) : T v j = if j = 2 then -v 2 else v j := rfl
  have h1 := (memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hF
  have hFneg : MemLp (fun x ↦ T (F (reflectHs3 x))) (pQ3 q) (volume.restrict halfSpace3NegHs) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hF.comp_measurePreserving measurePreserving_reflectHs3_neg)
  have h2 :=
    (memLp_indicator_iff_restrict measurableSet_halfSpace3NegHs.nullMeasurableSet).mpr hFneg
  have hae : (halfSpace3.indicator F +
      halfSpace3NegHs.indicator (fun x ↦ T (F (reflectHs3 x)))) =ᵐ[volume]
        reflectVecEvenOdd F := by
    filter_upwards [ae_coord2_ne_zero_ht] with x hx
    ext j
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · fin_cases j <;> simp [hT, reflectVecEvenOdd, evenExtHs, oddExtHs, mem_halfSpace3_iff, hlt,
        not_lt.mpr hlt.le]
    · fin_cases j <;> simp [reflectVecEvenOdd, evenExtHs, oddExtHs, mem_halfSpace3_iff, hgt,
        not_lt.mpr hgt.le]
  have hel : eLpNorm (reflectVecEvenOdd F) (pQ3 q) volume ≤ 2 * eLpNorm F (pQ3 q) μHs3 := by
    rw [← eLpNorm_congr_ae hae]
    have hnorm :
        eLpNorm (fun x ↦ T (F (reflectHs3 x))) (pQ3 q) (volume.restrict halfSpace3NegHs) =
        eLpNorm F (pQ3 q) μHs3 := by
      have h1' :
          eLpNorm (fun x ↦ T (F (reflectHs3 x))) (pQ3 q) (volume.restrict halfSpace3NegHs) =
          eLpNorm (fun x ↦ F (reflectHs3 x)) (pQ3 q) (volume.restrict halfSpace3NegHs) :=
        eLpNorm_congr_norm_ae hFneg.aestronglyMeasurable
          (hF.comp_measurePreserving measurePreserving_reflectHs3_neg).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ T.norm_map _)
      rw [h1']
      exact eLpNorm_comp_measurePreserving hF.aestronglyMeasurable measurePreserving_reflectHs3_neg
    exact (eLpNorm_add_le hp).trans_eq (by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace3NegHs.nullMeasurableSet,
        hnorm, two_mul])
  refine ⟨(h1.add h2).ae_eq hae, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofNat 2, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hF.eLpNorm_ne_top) hel

private lemma partialDerivReal_comp_reflectHs3 {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (φ ∘ reflectHs3) x =
      (if k = 2 then (-1 : ℝ) else 1) * partialDerivReal k φ (reflectHs3 x) := by
  have hc := (hφ.differentiable (by simp) (reflectHs3 x)).hasFDerivAt.comp x
    reflectHs3.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [partialDerivReal_apply, partialDerivReal_apply, hc.fderiv, ContinuousLinearMap.comp_apply]
  have he : reflectHs3 (EuclideanSpace.single k (1 : ℝ)) =
      (if k = 2 then (-1 : ℝ) else 1) • EuclideanSpace.single k (1 : ℝ) := by
    ext j; fin_cases k <;> fin_cases j <;> simp [reflectHs3_apply]
  change (fderiv ℝ φ (reflectHs3 x)) (reflectHs3 (EuclideanSpace.single k (1 : ℝ))) = _
  rw [he, map_smul, smul_eq_mul]

private lemma isSmoothCompactSupportedOn_comp_reflectHs3 {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    IsSmoothCompactSupportedOn Set.univ (φ ∘ reflectHs3) :=
  ⟨hφ.1.comp_homeomorph reflectHs3.toHomeomorph,
    hφ.2.1.comp reflectHs3.toContinuousLinearEquiv.contDiff, subset_univ _⟩

lemma integrableOn_mul_halfSpace3_ht {q : ℝ} (hq : 1 < q) {u g : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hg : MemLp g (ENNReal.ofReal (q / (q - 1))) (volume.restrict halfSpace3)) :
    Integrable (fun x ↦ u x * g x) (volume.restrict halfSpace3) := by
  have hi := (norm_integral_mul_le_lpNorm_mul hq
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hu)
    ((memLp_indicator_iff_restrict measurableSet_halfSpace3.nullMeasurableSet).mpr hg)).1
  rwa [show (fun x ↦ halfSpace3.indicator u x * halfSpace3.indicator g x) =
      halfSpace3.indicator (fun x ↦ u x * g x) by
        ext x; by_cases hx : x ∈ halfSpace3 <;> simp [hx],
    integrable_indicator_iff measurableSet_halfSpace3] at hi

lemma integrableOn_mul_cc_hs_ht {q : ℝ} (hq : 1 < q) {u : Euclid3 → ℂ}
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3)) {g : Euclid3 → ℝ}
    (hg : IsSmoothCompactSupportedOn Set.univ g) :
    Integrable (fun x ↦ u x * (g x : ℂ)) (volume.restrict halfSpace3) :=
  integrableOn_mul_halfSpace3_ht hq hu
    (((Complex.continuous_ofReal.comp hg.2.1.continuous).memLp_of_hasCompactSupport
      (hg.1.comp_left Complex.ofReal_zero)).restrict halfSpace3)

/-- Integration by parts on $\mathbb{R}^3_+$ against $\varphi \in C_c^\infty(\mathbb{R}^3;
\mathbb{R})$ when either the derivative is tangential ($k \neq 2$) or $\varphi$ vanishes on
$\{x_3 = 0\}$. -/
theorem halfSpace3_ibp_cc {q : ℝ} (hq : 1 < q) {k : Fin 3} {u w : Euclid3 → ℂ}
    (hwd : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u w)
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hw : MemLp w (ENNReal.ofReal q) (volume.restrict halfSpace3)) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    (hvan : k ≠ 2 ∨ ∀ x : Euclid3, x 2 = 0 → φ x = 0) :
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
          (((n : ℝ) + 1) •
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toContinuousLinearMap)) x :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.const_mul
        ((n : ℝ) + 1)).sub_const 1).smoothTransition
    rw [partialDerivReal_apply, hfd.fderiv]
    by_cases hk : k = 2
    · subst hk; simp [EuclideanSpace.proj, mul_comm]
    · fin_cases k <;> simp_all [EuclideanSpace.proj]
  have htest (n : ℕ) : IsSmoothCompactSupportedOn halfSpace3 (fun x ↦ cut n x * φ x) := by
    refine ⟨hφ.1.mul_left, (hcut_cd n).mul hφ.2.1, (closure_minimal (fun x hx ↦ ?_)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))).trans
      fun x hx ↦ (mem_halfSpace3_iff x).mpr
        (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hx)⟩
    by_contra hnot
    have := (lt_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp (lt_of_not_ge hnot)
    exact hx (by simp [cut, Real.smoothTransition.zero_of_nonpos
      (show ((n : ℝ) + 1) * x 2 - 1 ≤ 0 by linarith)])
  have hint_main := integrableOn_mul_cc_hs_ht hq hu (hφ.partialDerivReal k)
  have hint_w := integrableOn_mul_cc_hs_ht hq hw hφ
  have hcd_pk (n : ℕ) : ContDiff ℝ ∞ (partialDerivReal k (cut n)) := by
    simpa [multiIndexPartialDeriv_unitMultiIndex] using
      contDiff_multiIndexPartialDeriv (unitMultiIndex k) (hcut_cd n)
  have hint_err (n : ℕ) :
      Integrable (fun x ↦ u x * ((partialDerivReal k (cut n) x * φ x : ℝ) : ℂ)) μHs3 :=
    integrableOn_mul_cc_hs_ht hq hu ⟨hφ.1.mul_left, (hcd_pk n).mul hφ.2.1, subset_univ _⟩
  have hcut_le (n : ℕ) (v : Euclid3 → ℂ) (x : Euclid3) :
      ‖(cut n x : ℂ) * v x‖ ≤ ‖v x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hint_cut (n : ℕ) (v : Euclid3 → ℂ) (hv : Integrable v μHs3) :
      Integrable (fun x ↦ (cut n x : ℂ) * v x) μHs3 :=
    hv.norm.mono' ((Complex.continuous_ofReal.comp (hcut_cd n).continuous).aestronglyMeasurable.mul
      hv.aestronglyMeasurable) (Eventually.of_forall (hcut_le n v))
  have htend_cut (v : Euclid3 → ℂ) (hv : Integrable v μHs3) :
      Tendsto (fun n : ℕ ↦ ∫ x in halfSpace3, (cut n x : ℂ) * v x) atTop
        (𝓝 (∫ x in halfSpace3, v x)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖v x‖)
      (fun n ↦ (hint_cut n v hv).aestronglyMeasurable) hv.norm (fun n ↦ Eventually.of_forall
        (hcut_le n v)) ((ae_restrict_mem measurableSet_halfSpace3).mono fun x hx ↦ by
        have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
        have hct : Tendsto (fun n : ℕ ↦ cut n x) atTop (𝓝 1) := tendsto_const_nhds.congr' (by
          filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 / x 2))] with n hn
          have hlt := (div_lt_iff₀ hx0).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn))
          exact (Real.smoothTransition.one_of_one_le (by nlinarith [hx0])).symm)
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hct).mul
          (tendsto_const_nhds (x := v x)))
  have hpair (n : ℕ) :
      (∫ x in halfSpace3, (cut n x : ℂ) * (u x * (partialDerivReal k φ x : ℂ))) +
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
      ∫ x in halfSpace3, u x * ((partialDerivReal k (cut n) x * φ x : ℝ) : ℂ))
      atTop (𝓝 0) := by
    by_cases hk : k = 2
    swap; · simp_rw [hcut_pk, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; simp
    have hφ0 := hvan.resolve_left (not_not.mpr hk)
    obtain ⟨K_tr, hK_tr⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    obtain ⟨M, hM⟩ := ((hφ.partialDerivReal 2).1).exists_bound_of_continuous
      (hφ.partialDerivReal 2).2.1.continuous
    rw [show (0 : ℂ) = ∫ _ in halfSpace3, (0 : ℂ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * K_tr * max M 0) *
        ‖u x * ((tsupport φ).indicator (fun _ ↦ (1 : ℂ)) x)‖)
      (fun n ↦ (hint_err n).aestronglyMeasurable) ((integrableOn_mul_halfSpace3_ht hq hu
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
            have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
            let x0 := euclideanSplitJoin (tangentialCoord x) 0
            let e2 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
            have hγd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ φ (x0 + r • e2))
                (partialDerivReal 2 φ (x0 + s • e2)) s :=
              (hφ.2.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
                (by simpa using ((hasDerivAt_id s).smul_const e2).const_add x0)
            have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := max M 0)
              (fun s _ ↦ (hγd s).differentiableAt)
              (fun s _ ↦ by rw [(hγd s).deriv]; exact (hM _).trans (le_max_left M 0))
              (convex_Icc (0 : ℝ) (x 2)) (left_mem_Icc.mpr hx0.le) (right_mem_Icc.mpr hx0.le)
            rw [show φ (x0 + (0 : ℝ) • e2) = 0 by
                rw [zero_smul, add_zero]; exact hφ0 x0 (by simp [x0, euclideanSplitJoin_apply]),
              show x0 + x 2 • e2 = x by
                ext j; fin_cases j <;> simp [x0, e2, euclideanSplitJoin_apply,
                  tangentialCoord_apply],
              sub_zero, sub_zero, Real.norm_of_nonneg hx0.le] at hmvt; exact hmvt
          have hnx : ((n : ℝ) + 1) * x 2 ≤ 2 := by linarith
          calc ‖u x‖ * (((n : ℝ) + 1) * ‖deriv Real.smoothTransition _‖ * ‖φ x‖)
              ≤ ‖u x‖ * (((n : ℝ) + 1) * K_tr * (max M 0 * x 2)) := by
                gcongr; exact hK_tr _
            _ = (((n : ℝ) + 1) * x 2) * (K_tr * max M 0 * ‖u x‖) := by ring
            _ ≤ 2 * (K_tr * max M 0 * ‖u x‖) := by gcongr
            _ = 2 * K_tr * max M 0 * ‖u x‖ := by ring
      · rw [image_eq_zero_of_notMem_tsupport hxK, indicator_of_notMem hxK]; simp
    · exact tendsto_const_nhds.congr' (by
        have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
        filter_upwards [Filter.eventually_gt_atTop (Nat.ceil (2 / x 2))] with n hn
        have hlt := (div_lt_iff₀ hx0).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hn))
        rw [hcut_pk]; simp only [hk, ↓reduceIte,
          Real.smoothTransition.deriv_of_one_lt (show 1 < ((n : ℝ) + 1) * x 2 - 1 by nlinarith)]
        simp)
  exact tendsto_nhds_unique
    (by simpa only [add_zero] using (htend_cut _ hint_main).add herr_tend)
    (by simpa only [← hpair] using (htend_cut _ hint_w).neg)

private lemma hasComplexWeakDeriv_of_setIntegral {Ω : Set Euclid3} {k : Fin 3}
    {u w : Euclid3 → ℂ} (hu : LocallyIntegrableOn u Ω volume)
    (hw : LocallyIntegrableOn w Ω volume)
    (h : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Ω φ →
      ∫ x in Ω, u x * (partialDerivReal k φ x : ℂ) = -∫ x in Ω, w x * (φ x : ℂ)) :
    HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) u w := by
  have hpart (L : ℂ →L[ℝ] ℝ) : HasMultiIndexWeakDeriv Ω (unitMultiIndex k)
      (fun x ↦ L (u x)) (fun x ↦ L (w x)) := by
    refine ⟨L.locallyIntegrableOn_comp hu, L.locallyIntegrableOn_comp hw, fun φ hφ ↦ ?_⟩
    have h1 := congrArg L (h φ hφ)
    have hint_u :
        Integrable (fun x ↦ u x * (partialDerivReal k φ x : ℂ)) (volume.restrict Ω) := by
      have hdφ := hφ.partialDerivReal k
      exact (hu.integrable_smul_left_of_hasCompactSupport hdφ.2.1.continuous hdφ.1
        hdφ.2.2).integrableOn.congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Complex.real_smul, mul_comm])
    have hint_w : Integrable (fun x ↦ w x * (φ x : ℂ)) (volume.restrict Ω) :=
      (hw.integrable_smul_left_of_hasCompactSupport hφ.2.1.continuous hφ.1
        hφ.2.2).integrableOn.congr (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Complex.real_smul, mul_comm])
    rw [← L.integral_comp_comm hint_u, map_neg, ← L.integral_comp_comm hint_w] at h1
    have hL_mul (c : ℂ) (r : ℝ) : L (c * (r : ℂ)) = L c * r := by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hL_mul] at h1
    rw [multiIndexPartialDeriv_unitMultiIndex, h1, multiIndexAbs_unitMultiIndex, pow_one]; ring
  exact ⟨hpart Complex.reCLM, hpart Complex.imCLM⟩

/-- Even reflection of $g \in W^{1,q}(\mathbb{R}^3_+)$ has whole-space weak gradient given by
even/odd reflection `reflectVecEvenOdd Dg`. -/
theorem hasWeakGradScalarOn_evenExtHs {q : ℝ} (hq : 1 < q) {g : Euclid3 → ℂ}
    {Dg : Euclid3 → Vec3C}
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDg : MemLp Dg (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hgrad : HasWeakGradScalarOn halfSpace3 g Dg) :
    HasWeakGradScalarOn Set.univ (evenExtHs g) (reflectVecEvenOdd Dg) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_ht hq).le
  have hge := (memLp_evenExtHs hq hg).1
  have hDge := (memLp_reflectVecEvenOdd hq hDg).1
  intro k
  have hDg_k : MemLp (fun x ↦ Dg x k) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDg
  have hDge_k : MemLp (fun x ↦ reflectVecEvenOdd Dg x k) (pQ3 q) volume :=
    (EuclideanSpace.proj (𝕜 := ℂ) k).comp_memLp' hDge
  refine hasComplexWeakDeriv_of_setIntegral
    ((hge.locallyIntegrable hp1).locallyIntegrableOn Set.univ)
    ((hDge_k.locallyIntegrable hp1).locallyIntegrableOn Set.univ) fun φ hφ ↦ ?_
  rw [setIntegral_univ, setIntegral_univ]
  have hφR := isSmoothCompactSupportedOn_comp_reflectHs3 hφ
  have hcc (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      MemLp (fun x ↦ (ψ x : ℂ)) (pQ3 (q / (q - 1))) volume :=
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).memLp_of_hasCompactSupport
      (hψ.1.comp_left Complex.ofReal_zero)
  have hintL : Integrable (fun x ↦ evenExtHs g x * (partialDerivReal k φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq hge (hcc _ (hφ.partialDerivReal k))).1
  have hintR : Integrable (fun x ↦ reflectVecEvenOdd Dg x k * (φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq hDge_k (hcc _ hφ)).1
  rw [integral_univ_eq_halfSpace_add_reflect_ht hintL,
    integral_univ_eq_halfSpace_add_reflect_ht hintR]
  let s : ℝ := if k = 2 then -1 else 1
  let ψ : Euclid3 → ℝ := fun x ↦ φ x + s * φ (reflectHs3 x)
  have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
    ⟨hφ.1.add (hφR.1.mul_left), hφ.2.1.add (contDiff_const.mul hφR.2.1), subset_univ _⟩
  have hψ_pk (x : Euclid3) : partialDerivReal k ψ x =
      partialDerivReal k φ x + partialDerivReal k φ (reflectHs3 x) := by
    have hfd : HasFDerivAt ψ
        (fderiv ℝ φ x + s • fderiv ℝ (φ ∘ reflectHs3) x) x :=
      (hφ.2.1.differentiable (by simp) x).hasFDerivAt.add
        ((hφR.2.1.differentiable (by simp) x).hasFDerivAt.const_mul s)
    rw [partialDerivReal_apply, hfd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply,
      partialDerivReal_comp_reflectHs3 hφ.2.1 k x]
    dsimp only [s]; split_ifs <;> ring
  have hvan : k ≠ 2 ∨ ∀ x : Euclid3, x 2 = 0 → ψ x = 0 := by
    by_cases hk : k = 2
    · right; intro x hx
      have hRx : reflectHs3 x = x := by
        ext j; fin_cases j <;> simp [reflectHs3_apply, hx]
      simp [ψ, s, hk, hRx]
    · exact Or.inl hk
  have hLHS : (∫ x in halfSpace3, evenExtHs g x * (partialDerivReal k φ x : ℂ)) +
      (∫ x in halfSpace3, evenExtHs g (reflectHs3 x) *
        (partialDerivReal k φ (reflectHs3 x) : ℂ)) =
      ∫ x in halfSpace3, g x * (partialDerivReal k ψ x : ℂ) := by
    have ha := integrableOn_mul_cc_hs_ht hq hg (hφ.partialDerivReal k)
    have hb : Integrable (fun x ↦ g x * (partialDerivReal k φ (reflectHs3 x) : ℂ)) μHs3 := by
      have h2 := integrableOn_mul_cc_hs_ht hq hg (hφR.partialDerivReal k)
      refine h2.const_mul (s : ℂ) |>.congr ((ae_restrict_mem measurableSet_halfSpace3).mono
        fun x _ ↦ ?_)
      dsimp only; rw [partialDerivReal_comp_reflectHs3 hφ.2.1 k x, Complex.ofReal_mul]
      dsimp only [s]; split_ifs <;> push_cast <;> ring
    rw [← integral_add (IntegrableOn.congr_fun ha (fun x hx ↦ by
          simp [evenExtHs_of_pos g ((mem_halfSpace3_iff x).mp hx)])
        measurableSet_halfSpace3)
      (IntegrableOn.congr_fun hb (fun x hx ↦ by
        simp [evenExtHs, reflectHs3_apply,
          not_lt.mpr (neg_nonpos.mpr (le_of_lt ((mem_halfSpace3_iff x).mp hx)))])
        measurableSet_halfSpace3)]
    refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
    have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    rw [hψ_pk x]
    simp [evenExtHs, reflectHs3_apply, hx0, not_lt.mpr (neg_nonpos.mpr (le_of_lt hx0)), mul_add]
  have hRHS : (∫ x in halfSpace3, reflectVecEvenOdd Dg x k * (φ x : ℂ)) +
      (∫ x in halfSpace3, reflectVecEvenOdd Dg (reflectHs3 x) k * (φ (reflectHs3 x) : ℂ)) =
      ∫ x in halfSpace3, Dg x k * (ψ x : ℂ) := by
    have ha := integrableOn_mul_cc_hs_ht hq hDg_k hφ
    have hb := (integrableOn_mul_cc_hs_ht hq hDg_k hφR).const_mul (s : ℂ)
    rw [← integral_add (IntegrableOn.congr_fun ha (fun x hx ↦ by
          simp [reflectVecEvenOdd_of_pos Dg ((mem_halfSpace3_iff x).mp hx)])
        measurableSet_halfSpace3)
      (IntegrableOn.congr_fun hb (fun x hx ↦ by
        have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
        fin_cases k <;> simp [s, reflectVecEvenOdd, evenExtHs, oddExtHs, reflectHs3_apply,
          not_lt.mpr (neg_nonpos.mpr (le_of_lt hx0))])
        measurableSet_halfSpace3)]
    refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
    have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    fin_cases k <;>
      simp [ψ, s, reflectVecEvenOdd, evenExtHs, oddExtHs, reflectHs3_apply, hx0,
        not_lt.mpr (neg_nonpos.mpr (le_of_lt hx0)), mul_add]
  rw [hLHS, hRHS]
  exact halfSpace3_ibp_cc hq (hgrad k) hg hDg_k hψ hvan

/-- Even/odd reflection of $G \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ satisfying
`HasDivWithZeroNormalTraceOnHalfSpace G g` has whole-space distributional divergence
`evenExtHs g`. -/
theorem hasDistributionalDiv_reflectVecEvenOdd {q : ℝ} (hq : 1 < q) {G : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ}
    (hG : MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hdiv : HasDivWithZeroNormalTraceOnHalfSpace G g) :
    HasDistributionalDiv Set.univ (reflectVecEvenOdd G) (evenExtHs g) := by
  have hGe := (memLp_reflectVecEvenOdd hq hG).1
  have hge := (memLp_evenExtHs hq hg).1
  intro φ hφ
  rw [setIntegral_univ, setIntegral_univ]
  have hφR := isSmoothCompactSupportedOn_comp_reflectHs3 hφ
  have hcc (ψ : Euclid3 → ℝ) (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
      MemLp (fun x ↦ (ψ x : ℂ)) (pQ3 (q / (q - 1))) volume :=
    (Complex.continuous_ofReal.comp hψ.2.1.continuous).memLp_of_hasCompactSupport
      (hψ.1.comp_left Complex.ofReal_zero)
  have hintL : Integrable (fun x ↦ ∑ j : Fin 3,
      reflectVecEvenOdd G x j * (partialDerivReal j φ x : ℂ)) volume :=
    integrable_finsetSum Finset.univ fun j _ ↦
      (norm_integral_mul_le_lpNorm_mul hq ((EuclideanSpace.proj (𝕜 := ℂ) j).comp_memLp' hGe)
        (hcc _ (hφ.partialDerivReal j))).1
  have hintR : Integrable (fun x ↦ evenExtHs g x * (φ x : ℂ)) volume :=
    (norm_integral_mul_le_lpNorm_mul hq hge (hcc _ hφ)).1
  rw [integral_univ_eq_halfSpace_add_reflect_ht hintL,
    integral_univ_eq_halfSpace_add_reflect_ht hintR]
  let ψ : Euclid3 → ℝ := fun x ↦ φ x + φ (reflectHs3 x)
  have hψ : IsSmoothCompactSupportedOn Set.univ ψ :=
    ⟨hφ.1.add hφR.1, hφ.2.1.add hφR.2.1, subset_univ _⟩
  have hψ_pj (j : Fin 3) (x : Euclid3) : partialDerivReal j ψ x =
      partialDerivReal j φ x + (if j = 2 then (-1 : ℝ) else 1) *
        partialDerivReal j φ (reflectHs3 x) := by
    have hfd : HasFDerivAt ψ (fderiv ℝ φ x + fderiv ℝ (φ ∘ reflectHs3) x) x :=
      (hφ.2.1.differentiable (by simp) x).hasFDerivAt.add
        (hφR.2.1.differentiable (by simp) x).hasFDerivAt
    rw [partialDerivReal_apply, hfd.fderiv]
    simp only [add_apply, ← partialDerivReal_apply, partialDerivReal_comp_reflectHs3 hφ.2.1 j x]
  have hLHS : (∫ x in halfSpace3, ∑ j : Fin 3,
        reflectVecEvenOdd G x j * (partialDerivReal j φ x : ℂ)) +
      (∫ x in halfSpace3, ∑ j : Fin 3,
        reflectVecEvenOdd G (reflectHs3 x) j * (partialDerivReal j φ (reflectHs3 x) : ℂ)) =
      ∫ x in halfSpace3, ∑ j : Fin 3, G x j * (partialDerivReal j ψ x : ℂ) := by
    have h1 : Integrable (fun x ↦ ∑ j : Fin 3,
        reflectVecEvenOdd G x j * (partialDerivReal j φ x : ℂ)) μHs3 := hintL.integrableOn
    have h2 : Integrable (fun x ↦ ∑ j : Fin 3,
        reflectVecEvenOdd G (reflectHs3 x) j * (partialDerivReal j φ (reflectHs3 x) : ℂ))
        μHs3 :=
      (reflectHs3.measurePreserving.integrable_comp_of_integrable hintL).integrableOn
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
    have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hψ_pj j x]
    fin_cases j <;>
      simp [reflectVecEvenOdd, evenExtHs, oddExtHs, reflectHs3_apply, hx0,
        not_lt.mpr (neg_nonpos.mpr (le_of_lt hx0)), mul_add]
  have hRHS : (∫ x in halfSpace3, evenExtHs g x * (φ x : ℂ)) +
      (∫ x in halfSpace3, evenExtHs g (reflectHs3 x) * (φ (reflectHs3 x) : ℂ)) =
      ∫ x in halfSpace3, g x * (ψ x : ℂ) := by
    have h1 : Integrable (fun x ↦ evenExtHs g x * (φ x : ℂ)) μHs3 := hintR.integrableOn
    have h2 : Integrable (fun x ↦ evenExtHs g (reflectHs3 x) * (φ (reflectHs3 x) : ℂ)) μHs3 :=
      (reflectHs3.measurePreserving.integrable_comp_of_integrable hintR).integrableOn
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
    have hx0 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
    simp [ψ, evenExtHs, reflectHs3_apply, hx0,
      not_lt.mpr (neg_nonpos.mpr (le_of_lt hx0)), mul_add]
  rw [hLHS, hRHS]
  exact hdiv ψ hψ

end ReflectionAndNormalTrace

section ZeroTraceAndW1qDuality

open scoped Gradient LineDeriv

private lemma lpNorm_congr_ae_ht {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  rw [lpNorm, lpNorm, eLpNorm_congr_ae h]

private lemma memLp_bdd_smul_ht {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {c : Euclid3 → 𝕜} {f : Euclid3 → E} {M : ℝ} (hf : MemLp f p μ)
    (hc : AEStronglyMeasurable c μ) (hM : ∀ᵐ x ∂μ, ‖c x‖ ≤ M) :
    MemLp (fun x ↦ c x • f x) p μ :=
  (hf.norm.const_mul (max M 0)).mono' (hc.smul hf.aestronglyMeasurable)
    (hM.mono fun x hx ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (norm_nonneg _))

private lemma memLp_smul_const_ht {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Euclid3} {p : ℝ≥0∞}
    {f : Euclid3 → 𝕜} (hf : MemLp f p μ) (v : E) : MemLp (fun x ↦ f x • v) p μ :=
  (ContinuousLinearMap.smulRight (1 : 𝕜 →L[𝕜] 𝕜) v).comp_memLp' hf

private lemma memLp_clm_ht {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → E} (L : E →L[𝕜] F) (hf : MemLp f p μ) :
    MemLp (fun x ↦ L (f x)) p μ := L.comp_memLp' hf

private lemma memLp_proj_ht {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → EuclideanSpace 𝕜 ι}
    (i : ι) (hf : MemLp f p μ) : MemLp (fun x ↦ f x i) p μ :=
  (EuclideanSpace.proj (𝕜 := 𝕜) i).comp_memLp' hf

private lemma memLp_toLp_of_coord_ht {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → ι → 𝕜}
    (hf : ∀ i, MemLp (fun x ↦ f x i) p μ) : MemLp (fun x ↦ WithLp.toLp 2 (f x)) p μ := by
  classical
  have hsum : (fun x ↦ WithLp.toLp 2 (f x)) =
      fun x ↦ ∑ i : ι, f x i • EuclideanSpace.single i (1 : 𝕜) := by
    ext x j; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsum]; exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_smul_const_ht (hf i) _

private lemma norm_euclideanSpace_single_one_ht {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι) : ‖EuclideanSpace.single i (1 : 𝕜)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : ι, ‖(EuclideanSpace.single i (1 : 𝕜)) j‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro b _ hb; simp [EuclideanSpace.single, hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, Real.sqrt_one]

private lemma lpNorm_cplx_le_ht {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Euclid3 → ℂ} (hre : MemLp (fun x ↦ (f x).re) p μ)
    (him : MemLp (fun x ↦ (f x).im) p μ) :
    lpNorm f p μ ≤ lpNorm (fun x ↦ (f x).re) p μ + lpNorm (fun x ↦ (f x).im) p μ := by
  have hsp : f = (fun x ↦ ((f x).re : ℂ)) + (fun x ↦ Complex.I * ((f x).im : ℂ)) := by
    ext x; apply Complex.ext <;> simp
  have h1 := memLp_clm_ht Complex.ofRealCLM hre
  have h2 := (memLp_clm_ht Complex.ofRealCLM him).const_mul Complex.I
  conv_lhs => rw [hsp, lpNorm]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)).trans_eq ?_
  rw [ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top,
    eLpNorm_congr_norm_ae h1.aestronglyMeasurable hre.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Complex.ofRealCLM_apply, Complex.norm_real]),
    eLpNorm_congr_norm_ae h2.aestronglyMeasurable him.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.ofRealCLM_apply, Complex.norm_real]),
    lpNorm, lpNorm]

private lemma lpNorm_euclideanSpace_le_ht {ι : Type*} [Fintype ι]
    {μ : Measure Euclid3} {p : ℝ≥0∞} (hp : 1 ≤ p) {F : Euclid3 → EuclideanSpace ℂ ι}
    (hF : ∀ i, MemLp (fun x ↦ F x i) p μ) :
    lpNorm F p μ ≤ ∑ i : ι, lpNorm (fun x ↦ F x i) p μ := by
  classical
  have hsp : F = fun x ↦ ∑ i : ι, F x i • EuclideanSpace.single i (1 : ℂ) := by
    ext x j; simp [EuclideanSpace.single, Pi.single_apply]
  have hstep (s : Finset ι) :
      lpNorm (fun x ↦ ∑ i ∈ s, F x i • EuclideanSpace.single i (1 : ℂ)) p μ ≤
        ∑ i ∈ s, lpNorm (fun x ↦ F x i) p μ := by
    induction s using Finset.induction_on with
    | empty => simp [lpNorm]
    | insert a s ha ih =>
      have h1 := memLp_smul_const_ht (hF a) (EuclideanSpace.single a (1 : ℂ))
      have h2 := memLp_finsetSum s fun i _ ↦
        memLp_smul_const_ht (hF i) (EuclideanSpace.single i (1 : ℂ))
      have hadd : (fun x ↦ ∑ i ∈ insert a s, F x i • EuclideanSpace.single i (1 : ℂ)) =
          (fun x ↦ F x a • EuclideanSpace.single a (1 : ℂ)) +
          (fun x ↦ ∑ i ∈ s, F x i • EuclideanSpace.single i (1 : ℂ)) := by
        ext x; simp [Finset.sum_insert ha]
      rw [hadd, Finset.sum_insert ha, lpNorm]
      refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
        (eLpNorm_add_le hp)).trans ?_
      rw [ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
      have hn1 : lpNorm (fun x ↦ F x a • EuclideanSpace.single a (1 : ℂ)) p μ =
          lpNorm (fun x ↦ F x a) p μ := by
        rw [lpNorm, lpNorm]
        exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
          h1.aestronglyMeasurable (hF a).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
            rw [norm_smul, norm_euclideanSpace_single_one_ht, mul_one]))
      exact add_le_add hn1.le ih
  conv_lhs => rw [hsp]
  exact hstep Finset.univ

private lemma partialDerivReal_eq_gradient_apply (φ : Euclid3 → ℝ) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k φ x = gradient φ x k := by
  rw [partialDerivReal_apply, ← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma lineDeriv_eq_partialDerivReal {φ : Euclid3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin 3) (x : Euclid3) :
    lineDeriv ℝ φ x (EuclideanSpace.single k 1) = partialDerivReal k φ x := by
  rw [((hφ.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv,
    partialDerivReal_apply]

private lemma contDiff_gradient_cc {Ω : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) : ContDiff ℝ ∞ (gradient φ) := by
  let L := (InnerProductSpace.toDual ℝ Euclid3).symm
  change ContDiff ℝ ∞ (fun x ↦ L (fderiv ℝ φ x))
  exact L.contDiff.comp (ContDiff.fderiv_right hφ.2.1 (by simp))

private lemma hasCompactSupport_gradient_cc {Ω : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) : HasCompactSupport (gradient φ) :=
  (hφ.1.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Euclid3).symm)

private lemma memLp_gradient_cc {Ω U : Set Euclid3} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Ω φ) (p : ℝ≥0∞) :
    MemLp (gradient φ) p (volume.restrict U) :=
  ((contDiff_gradient_cc hφ).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_gradient_cc hφ)).restrict U

private lemma memLp_smul_gradient_cc {Ω : Set Euclid3} {μ : Measure Euclid3}
    {p : ℝ≥0∞} {u : Euclid3 → ℝ} {ψ : Euclid3 → ℝ}
    (hu : MemLp u p μ) (hψ : IsSmoothCompactSupportedOn Ω ψ) :
    MemLp (fun x ↦ u x • gradient ψ x) p μ := by
  obtain ⟨Mg, hMg⟩ := (hasCompactSupport_gradient_cc hψ).exists_bound_of_continuous
    (contDiff_gradient_cc hψ).continuous
  exact (hu.norm.const_mul (max Mg 0)).mono'
    (hu.aestronglyMeasurable.smul (contDiff_gradient_cc hψ).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hMg x).trans (le_max_left Mg 0)) (norm_nonneg _))

private lemma coordHalfSpace_two_eq : PaperLib.Sobolev.coordHalfSpace (2 : Fin 3) = halfSpace3 := by
  ext x; simp [mem_halfSpace3_iff]

private lemma coordHalfSpaceOpen_two_coe :
    ((PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3) : Opens Euclid3) : Set Euclid3) =
      halfSpace3 := by simpa using coordHalfSpace_two_eq

private lemma opens_coordHalfSpace_inf_ball_eq (R : ℝ) :
    ((PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3) ⊓
      ⟨ball (0 : Euclid3) R, isOpen_ball⟩ : Opens Euclid3) : Set Euclid3) =
      truncatedDomain halfSpace3 R := by
  ext x; simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    PaperLib.Sobolev.mem_coordHalfSpaceOpen, Opens.mem_mk, truncatedDomain_def, mem_halfSpace3_iff]

private lemma norm_euclid3_le_sum (w : Euclid3) : ‖w‖ ≤ ∑ m : Fin 3, ‖w m‖ := by
  have hw_eq : w = ∑ m : Fin 3, w m • EuclideanSpace.single m (1 : ℝ) := by
    ext m; fin_cases m <;> simp [Fin.sum_univ_three]
  calc ‖w‖ = ‖∑ m : Fin 3, w m • EuclideanSpace.single m (1 : ℝ)‖ := by rw [← hw_eq]
    _ ≤ ∑ m : Fin 3, ‖w m • EuclideanSpace.single m (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ m : Fin 3, ‖w m‖ := Finset.sum_congr rfl fun m _ ↦ by
      rw [norm_smul, norm_euclideanSpace_single_one_ht, mul_one]

private lemma tendsto_lpNorm_of_tendsto_eLpNorm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : ℕ → Euclid3 → E}
    (h : Tendsto (fun m ↦ eLpNorm (f m) p μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ lpNorm (f m) p μ) atTop (𝓝 0) := by
  simpa [lpNorm, Function.comp_def] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

private lemma tendsto_eLpNorm_of_tendsto_lpNorm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : ℕ → Euclid3 → E} (hf : ∀ m, MemLp (f m) p μ)
    (h : Tendsto (fun m ↦ lpNorm (f m) p μ) atTop (𝓝 0)) :
    Tendsto (fun m ↦ eLpNorm (f m) p μ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m ↦ ENNReal.ofReal (lpNorm (f m) p μ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
  refine h0.congr fun m ↦ ?_
  rw [lpNorm, ENNReal.ofReal_toReal (hf m).eLpNorm_ne_top]

private lemma isSmoothCompactSupportedOn_of_testFun {U : Opens Euclid3} (φ : 𝓓(U, ℝ)) :
    IsSmoothCompactSupportedOn (U : Set Euclid3) (φ : Euclid3 → ℝ) :=
  ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩

private lemma integrableOn_mul_real_hs_ht {q : ℝ} (hq : 1 < q) {a b : Euclid3 → ℝ}
    (ha : MemLp a (pQ3 q) μHs3) (hb : MemLp b (pQ3 (q / (q - 1))) μHs3) :
    Integrable (fun x ↦ a x * b x) μHs3 := by
  have hc := integrableOn_mul_halfSpace3_ht hq (memLp_clm_ht Complex.ofRealCLM ha)
    (memLp_clm_ht Complex.ofRealCLM hb)
  exact (Complex.reCLM.integrable_comp hc).congr
    (Eventually.of_forall fun x ↦ by simp [← Complex.ofReal_mul])

private lemma integrableOn_mul_real_cc_hs_ht {q : ℝ} (hq : 1 < q) {a : Euclid3 → ℝ}
    (ha : MemLp a (pQ3 q) μHs3) {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn Set.univ ψ) :
    Integrable (fun x ↦ a x * ψ x) μHs3 :=
  integrableOn_mul_real_hs_ht hq ha
    ((hψ.2.1.continuous.memLp_of_hasCompactSupport hψ.1).restrict halfSpace3)

private lemma exists_seq_cc_univ_tendsto_w1q_real {q : ℝ} (hq : 1 < q)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : MemLp u (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3)
    (hweak : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u (fun x ↦ g x k)) :
    ∃ φseq : ℕ → Euclid3 → ℝ,
      (∀ n, IsSmoothCompactSupportedOn Set.univ (φseq n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ φseq n x - u x) (pQ3 q) μHs3) atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦ partialDerivReal k (φseq n) x - g x k)
        (pQ3 q) μHs3) atTop (𝓝 0) := by
  have hfd : TauCeti.HasWeakFDerivOn volume (PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3)) u
      (fun x ↦ innerSL ℝ (g x)) :=
    (hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv _).mp (coordHalfSpaceOpen_two_coe.symm ▸ hweak)
  obtain ⟨φ, hφ_v, hφ_g⟩ := PaperLib.Sobolev.exists_testFunction_tendsto_w1q_coordHalfSpace
    (2 : Fin 3) hq (coordHalfSpace_two_eq.symm ▸ hu) (coordHalfSpace_two_eq.symm ▸ hg) hfd
  rw [coordHalfSpace_two_eq] at hφ_v hφ_g
  refine ⟨fun n ↦ (φ n : Euclid3 → ℝ), fun n ↦ isSmoothCompactSupportedOn_of_testFun (φ n),
    tendsto_lpNorm_of_tendsto_eLpNorm hφ_v, fun k ↦ ?_⟩
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) (tendsto_lpNorm_of_tendsto_eLpNorm hφ_g)
  have hcc := isSmoothCompactSupportedOn_of_testFun (φ n)
  have hdiff_m := (memLp_gradient_cc hcc (pQ3 q)).sub hg
  have hpk_m : MemLp (partialDerivReal k (φ n : Euclid3 → ℝ)) (pQ3 q) μHs3 :=
    ((hcc.partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
      (hcc.partialDerivReal k).1).restrict halfSpace3
  refine ENNReal.toReal_mono hdiff_m.eLpNorm_ne_top (eLpNorm_mono_ae
    (hpk_m.sub (memLp_proj_ht k hg)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_))
  rw [partialDerivReal_eq_gradient_apply]
  exact PiLp.norm_apply_le (gradient (φ n : Euclid3 → ℝ) x - g x) k

/-- Density of whole-space smooth compactly supported complex functions in $W^{1,q}(\mathbb{R}^3_+)$
for every $1 < q < \infty$. -/
theorem exists_seq_cc_univ_tendsto_w1q_halfSpace3 {q : ℝ} (hq : 1 < q)
    {f : Euclid3 → ℂ} {Df : Euclid3 → Vec3C}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDf : MemLp Df (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hgrad : HasWeakGradScalarOn halfSpace3 f Df) :
    ∃ fseq : ℕ → Euclid3 → ℂ,
      (∀ n, IsSmoothCompactComplexTestOn Set.univ (fseq n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ fseq n x - f x) (ENNReal.ofReal q)
        (volume.restrict halfSpace3)) atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n ↦
        lpNorm (fun x ↦ classicalGradScalar3C (fseq n) x k - Df x k)
          (ENNReal.ofReal q) (volume.restrict halfSpace3)) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_ht hq).le
  have hcomp (L : ℂ →L[ℝ] ℝ) : MemLp (fun x ↦ L (f x)) (pQ3 q) μHs3 ∧
      MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ L (Df x k)) (pQ3 q) μHs3 :=
    ⟨L.comp_memLp' hf, memLp_toLp_of_coord_ht fun k ↦ memLp_clm_ht L (memLp_proj_ht k hDf)⟩
  obtain ⟨hre_f, hre_g⟩ := hcomp Complex.reCLM
  obtain ⟨him_f, him_g⟩ := hcomp Complex.imCLM
  obtain ⟨φ_re, hφ_re_cc, hφ_re_v, hφ_re_g⟩ :=
    exists_seq_cc_univ_tendsto_w1q_real hq hre_f hre_g fun k ↦ (hgrad k).1
  obtain ⟨φ_im, hφ_im_cc, hφ_im_v, hφ_im_g⟩ :=
    exists_seq_cc_univ_tendsto_w1q_real hq him_f him_g fun k ↦ (hgrad k).2
  let fseq (n : ℕ) (x : Euclid3) : ℂ := (φ_re n x : ℂ) + Complex.I * (φ_im n x : ℂ)
  have hf_re (n : ℕ) : (fun x ↦ (fseq n x).re) = φ_re n := by ext x; simp [fseq]
  have hf_im (n : ℕ) : (fun x ↦ (fseq n x).im) = φ_im n := by ext x; simp [fseq]
  have hf_cc (n : ℕ) : IsSmoothCompactComplexTestOn Set.univ (fseq n) := by
    rw [isSmoothCompactComplexTestOn_iff, hf_re, hf_im]; exact ⟨hφ_re_cc n, hφ_im_cc n⟩
  refine ⟨fseq, hf_cc, ?_, fun k ↦ ?_⟩
  · have hle (n : ℕ) : lpNorm (fun x ↦ fseq n x - f x) (pQ3 q) μHs3 ≤
        lpNorm (fun x ↦ φ_re n x - (f x).re) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ φ_im n x - (f x).im) (pQ3 q) μHs3 := by
      have hm1r : MemLp (fun x ↦ (fseq n x - f x).re) (pQ3 q) μHs3 :=
        ((((hφ_re_cc n).2.1.continuous.memLp_of_hasCompactSupport
          (hφ_re_cc n).1).restrict halfSpace3).sub hre_f).ae_eq
          (Eventually.of_forall fun x ↦ by simp [fseq])
      have hm2r : MemLp (fun x ↦ (fseq n x - f x).im) (pQ3 q) μHs3 :=
        ((((hφ_im_cc n).2.1.continuous.memLp_of_hasCompactSupport
          (hφ_im_cc n).1).restrict halfSpace3).sub him_f).ae_eq
          (Eventually.of_forall fun x ↦ by simp [fseq])
      simpa [fseq] using lpNorm_cplx_le_ht hp1 hm1r hm2r
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle (by simpa using hφ_re_v.add hφ_im_v)
  · have h_cd (n : ℕ) : ContDiff ℝ ∞ (fseq n) := contDiff_of_isSmoothCompactComplexTestOn (hf_cc n)
    have hgrad_eq (n : ℕ) (x : Euclid3) : classicalGradScalar3C (fseq n) x k =
        (partialDerivReal k (φ_re n) x : ℂ) + Complex.I * (partialDerivReal k (φ_im n) x : ℂ) := by
      rw [classicalGradScalar3C_apply, partialDerivComplex_eq_re_add_I_im (h_cd n), hf_re, hf_im]
    have hle (n : ℕ) :
        lpNorm (fun x ↦ classicalGradScalar3C (fseq n) x k - Df x k) (pQ3 q) μHs3 ≤
        lpNorm (fun x ↦ partialDerivReal k (φ_re n) x - (Df x k).re) (pQ3 q) μHs3 +
          lpNorm (fun x ↦ partialDerivReal k (φ_im n) x - (Df x k).im) (pQ3 q) μHs3 := by
      have hm1r : MemLp (fun x ↦ (classicalGradScalar3C (fseq n) x k - Df x k).re) (pQ3 q) μHs3 :=
        (((((hφ_re_cc n).partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
          ((hφ_re_cc n).partialDerivReal k).1).restrict halfSpace3).sub
          (memLp_clm_ht Complex.reCLM (memLp_proj_ht k hDf))).ae_eq
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hgrad_eq]; simp)
      have hm2r : MemLp (fun x ↦ (classicalGradScalar3C (fseq n) x k - Df x k).im) (pQ3 q) μHs3 :=
        (((((hφ_im_cc n).partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
          ((hφ_im_cc n).partialDerivReal k).1).restrict halfSpace3).sub
          (memLp_clm_ht Complex.imCLM (memLp_proj_ht k hDf))).ae_eq
          (Eventually.of_forall fun x ↦ by dsimp only; rw [hgrad_eq]; simp)
      have hsub1 : (fun x ↦ (classicalGradScalar3C (fseq n) x k - Df x k).re) =
          fun x ↦ partialDerivReal k (φ_re n) x - (Df x k).re := by
        ext x; rw [Complex.sub_re, hgrad_eq]; simp
      have hsub2 : (fun x ↦ (classicalGradScalar3C (fseq n) x k - Df x k).im) =
          fun x ↦ partialDerivReal k (φ_im n) x - (Df x k).im := by
        ext x; rw [Complex.sub_im, hgrad_eq]; simp
      have h1 := lpNorm_cplx_le_ht hp1 hm1r hm2r; rwa [hsub1, hsub2] at h1
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle
      (by simpa using (hφ_re_g k).add (hφ_im_g k))

private lemma hasMultiIndexWeakDeriv_clm_comp {Ω : Set Euclid3} {k : Fin 3}
    {q : ℝ} (hq : 1 < q) {u w : Euclid3 → ℂ} (hu : MemLp u (pQ3 q) (volume.restrict Ω))
    (hw : MemLp w (pQ3 q) (volume.restrict Ω))
    (hwd : HasComplexMultiIndexWeakDeriv Ω (unitMultiIndex k) u w) (L : ℂ →L[ℝ] ℝ) :
    HasMultiIndexWeakDeriv Ω (unitMultiIndex k) (fun x ↦ L (u x)) (fun x ↦ L (w x)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_ht hq).le
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
      ((L.comp_memLp' hu).locallyIntegrable hp1),
    locallyIntegrableOn_of_locallyIntegrable_restrict ((L.comp_memLp' hw).locallyIntegrable hp1),
    fun φ hφ ↦ ?_⟩
  have h1 := congrArg L (hwd.setIntegral_mul_eq hφ)
  have hint1 : Integrable (fun x ↦ u x * (multiIndexPartialDeriv (unitMultiIndex k) φ x : ℂ))
      (volume.restrict Ω) := by
    have hdφ := hφ.multiIndexPartialDeriv (unitMultiIndex k)
    exact ((locallyIntegrableOn_of_locallyIntegrable_restrict
      (hu.locallyIntegrable hp1)).integrable_smul_left_of_hasCompactSupport
      hdφ.2.1.continuous hdφ.1 hdφ.2.2).integrableOn.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.real_smul, mul_comm])
  have hint2 : Integrable (fun x ↦ w x * (φ x : ℂ)) (volume.restrict Ω) :=
    ((locallyIntegrableOn_of_locallyIntegrable_restrict
      (hw.locallyIntegrable hp1)).integrable_smul_left_of_hasCompactSupport
      hφ.2.1.continuous hφ.1 hφ.2.2).integrableOn.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.real_smul, mul_comm])
  rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul, ← L.integral_comp_comm hint1,
    map_neg, ← L.integral_comp_comm hint2] at h1
  have hL_mul (c : ℂ) (r : ℝ) : L (c * (r : ℂ)) = L c * r := by
    rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
  simp_rw [hL_mul] at h1; rw [h1, multiIndexAbs_unitMultiIndex, pow_one]; ring

private lemma halfSpace3_div_duality_real_part {q : ℝ} (hq : 1 < q) {G : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ} (hG : MemLp G (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3)
    (hdiv : HasDivWithZeroNormalTraceOnHalfSpace G g) {Φ : Euclid3 → ℂ} {DΦ : Euclid3 → Vec3C}
    (hΦ : MemLp Φ (pQ3 (q / (q - 1))) μHs3) (hDΦ : MemLp DΦ (pQ3 (q / (q - 1))) μHs3)
    (hgradΦ : HasWeakGradScalarOn halfSpace3 Φ DΦ) (L₁ L₂ : ℂ →L[ℝ] ℝ) :
    ∫ x in halfSpace3, (∑ j : Fin 3, L₁ (G x j) * L₂ (DΦ x j)) =
      -∫ x in halfSpace3, L₁ (g x) * L₂ (Φ x) := by
  have hconj : q.HolderConjugate (q / (q - 1)) := Real.holderConjugate_iff.mpr ⟨hq, by
    field_simp [show q ≠ 0 by linarith, show q - 1 ≠ 0 by linarith]; ring⟩
  have hq' : 1 < q / (q - 1) := hconj.symm.lt
  let GR : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ L₁ (G x j)
  let gR : Euclid3 → ℝ := fun x ↦ L₁ (g x)
  let ΦR : Euclid3 → ℝ := fun x ↦ L₂ (Φ x)
  let DΦR : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ L₂ (DΦ x j)
  have hGR : MemLp GR (pQ3 q) μHs3 :=
    memLp_toLp_of_coord_ht fun j ↦ memLp_clm_ht L₁ (memLp_proj_ht j hG)
  have hgR : MemLp gR (pQ3 q) μHs3 := L₁.comp_memLp' hg
  have hΦR : MemLp ΦR (pQ3 (q / (q - 1))) μHs3 := L₂.comp_memLp' hΦ
  have hDΦR : MemLp DΦR (pQ3 (q / (q - 1))) μHs3 :=
    memLp_toLp_of_coord_ht fun j ↦ memLp_clm_ht L₂ (memLp_proj_ht j hDΦ)
  have hdivR (φ : 𝓓(⊤, ℝ)) :
      ∫ x in PaperLib.Sobolev.coordHalfSpace (2 : Fin 3), ⟪GR x, gradient (φ : Euclid3 → ℝ) x⟫_ℝ =
        -∫ x in PaperLib.Sobolev.coordHalfSpace (2 : Fin 3), gR x * φ x := by
    rw [coordHalfSpace_two_eq]
    have hφcc := isSmoothCompactSupportedOn_of_testFun φ
    have h1 := congrArg L₁ (hdiv φ hφcc)
    have hint1 : Integrable (fun x ↦ ∑ j : Fin 3, G x j * (partialDerivReal j φ x : ℂ)) μHs3 :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrableOn_mul_cc_hs_ht hq (memLp_proj_ht j hG) (hφcc.partialDerivReal j)
    rw [← L₁.integral_comp_comm hint1, map_neg,
      ← L₁.integral_comp_comm (integrableOn_mul_cc_hs_ht hq hg hφcc)] at h1
    have hL1_mul (c : ℂ) (r : ℝ) : L₁ (c * (r : ℂ)) = L₁ c * r := by
      rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    have hL1_sum (x : Euclid3) : L₁ (∑ j : Fin 3, G x j * (partialDerivReal j φ x : ℂ)) =
        ⟪GR x, gradient (φ : Euclid3 → ℝ) x⟫_ℝ := by
      rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
      simp_rw [hL1_mul, star_trivial, dotProduct, partialDerivReal_eq_gradient_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [GR, mul_comm]
    simp_rw [hL1_sum, hL1_mul] at h1; exact h1
  have hgradR :
      TauCeti.HasWeakFDerivOn volume (PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3)) ΦR
        (fun x ↦ innerSL ℝ (DΦR x)) :=
    (hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv _).mp (coordHalfSpaceOpen_two_coe.symm ▸ fun k ↦
      hasMultiIndexWeakDeriv_clm_comp hq' hΦ (memLp_proj_ht k hDΦ) (hgradΦ k) L₂)
  have hd := PaperLib.Sobolev.coordHalfSpace_div_duality (2 : Fin 3) hq
    (coordHalfSpace_two_eq.symm ▸ hGR) (coordHalfSpace_two_eq.symm ▸ hgR) hdivR
    (coordHalfSpace_two_eq.symm ▸ hΦR) (coordHalfSpace_two_eq.symm ▸ hDΦR) hgradR
  rw [coordHalfSpace_two_eq] at hd
  simpa [GR, DΦR, gR, ΦR, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hd

private lemma integral_ofReal_add_I_ofReal {f g : Euclid3 → ℝ}
    (hf : Integrable f μHs3) (hg : Integrable g μHs3) :
    ∫ x in halfSpace3, ((f x : ℂ) + Complex.I * (g x : ℂ)) =
      (∫ x in halfSpace3, f x : ℝ) + Complex.I * (∫ x in halfSpace3, g x : ℝ) := by
  have hcf : Integrable (fun x ↦ (f x : ℂ)) μHs3 := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hf
  have hcg : Integrable (fun x ↦ (g x : ℂ)) μHs3 := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hg
  have h1 : ∫ x in halfSpace3, (f x : ℂ) = (∫ x in halfSpace3, f x : ℝ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hf
  have h2 : ∫ x in halfSpace3, (g x : ℂ) = (∫ x in halfSpace3, g x : ℝ) := by
    simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg
  rw [integral_add hcf (hcg.const_mul Complex.I), integral_const_mul, h1, h2]

/-- Duality pairing between $G \in L^q(\mathbb{R}^3_+; \mathbb{C}^3)$ with
`HasDivWithZeroNormalTraceOnHalfSpace G g` and an arbitrary $\Phi \in W^{1,q'}(\mathbb{R}^3_+)$. -/
theorem halfSpace3_div_duality_of_w1q {q : ℝ} (hq : 1 < q) {G : Euclid3 → Vec3C}
    {g : Euclid3 → ℂ}
    (hG : MemLp G (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hdiv : HasDivWithZeroNormalTraceOnHalfSpace G g)
    {Φ : Euclid3 → ℂ} {DΦ : Euclid3 → Vec3C}
    (hΦ : MemLp Φ (ENNReal.ofReal (q / (q - 1))) (volume.restrict halfSpace3))
    (hDΦ : MemLp DΦ (ENNReal.ofReal (q / (q - 1))) (volume.restrict halfSpace3))
    (hgradΦ : HasWeakGradScalarOn halfSpace3 Φ DΦ) :
    ∫ x in halfSpace3, (∑ j : Fin 3, G x j * DΦ x j) =
      -∫ x in halfSpace3, g x * Φ x := by
  have hrr := halfSpace3_div_duality_real_part hq hG hg hdiv hΦ hDΦ hgradΦ
    Complex.reCLM Complex.reCLM
  have hri := halfSpace3_div_duality_real_part hq hG hg hdiv hΦ hDΦ hgradΦ
    Complex.reCLM Complex.imCLM
  have hir := halfSpace3_div_duality_real_part hq hG hg hdiv hΦ hDΦ hgradΦ
    Complex.imCLM Complex.reCLM
  have hii := halfSpace3_div_duality_real_part hq hG hg hdiv hΦ hDΦ hgradΦ
    Complex.imCLM Complex.imCLM
  have hint_sum (L₁ L₂ : ℂ →L[ℝ] ℝ) :
      Integrable (fun x ↦ ∑ j : Fin 3, L₁ (G x j) * L₂ (DΦ x j)) μHs3 :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrableOn_mul_real_hs_ht hq (memLp_clm_ht L₁ (memLp_proj_ht j hG))
        (memLp_clm_ht L₂ (memLp_proj_ht j hDΦ))
  have hint_gΦ (L₁ L₂ : ℂ →L[ℝ] ℝ) : Integrable (fun x ↦ L₁ (g x) * L₂ (Φ x)) μHs3 :=
    integrableOn_mul_real_hs_ht hq (L₁.comp_memLp' hg) (L₂.comp_memLp' hΦ)
  have hrr_i := hint_sum Complex.reCLM Complex.reCLM
  have hii_i := hint_sum Complex.imCLM Complex.imCLM
  have hri_i := hint_sum Complex.reCLM Complex.imCLM
  have hir_i := hint_sum Complex.imCLM Complex.reCLM
  have grr_i := hint_gΦ Complex.reCLM Complex.reCLM
  have gii_i := hint_gΦ Complex.imCLM Complex.imCLM
  have gri_i := hint_gΦ Complex.reCLM Complex.imCLM
  have gir_i := hint_gΦ Complex.imCLM Complex.reCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hrr hri hir hii hrr_i hii_i hri_i hir_i
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at grr_i gii_i gri_i gir_i
  have hL_sub : Integrable (fun x ↦ (∑ j : Fin 3, (G x j).re * (DΦ x j).re) -
      (∑ j : Fin 3, (G x j).im * (DΦ x j).im)) μHs3 := hrr_i.sub hii_i
  have hL_add : Integrable (fun x ↦ (∑ j : Fin 3, (G x j).re * (DΦ x j).im) +
      (∑ j : Fin 3, (G x j).im * (DΦ x j).re)) μHs3 := hri_i.add hir_i
  have hR_sub : Integrable (fun x ↦ (g x).re * (Φ x).re - (g x).im * (Φ x).im) μHs3 :=
    grr_i.sub gii_i
  have hR_add : Integrable (fun x ↦ (g x).re * (Φ x).im + (g x).im * (Φ x).re) μHs3 :=
    gri_i.add gir_i
  have hL : (fun x ↦ ∑ j : Fin 3, G x j * DΦ x j) =
      fun x ↦ (((∑ j : Fin 3, (G x j).re * (DΦ x j).re) -
          (∑ j : Fin 3, (G x j).im * (DΦ x j).im) : ℝ) : ℂ) +
        Complex.I * (((∑ j : Fin 3, (G x j).re * (DΦ x j).im) +
          (∑ j : Fin 3, (G x j).im * (DΦ x j).re) : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp [Finset.sum_add_distrib]
  have hR : (fun x ↦ g x * Φ x) =
      fun x ↦ (((g x).re * (Φ x).re - (g x).im * (Φ x).im : ℝ) : ℂ) +
        Complex.I * (((g x).re * (Φ x).im + (g x).im * (Φ x).re : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [hL, hR, integral_ofReal_add_I_ofReal hL_sub hL_add,
    integral_ofReal_add_I_ofReal hR_sub hR_add,
    integral_sub hrr_i hii_i, integral_add hri_i hir_i,
    integral_sub grr_i gii_i, integral_add gri_i gir_i, hrr, hri, hir, hii]
  push_cast; ring

private lemma hasZeroDirichletTrace_scalar_of_zeroExt {q : ℝ} (hq : 1 < q)
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu : MemLp u (pQ3 q) μHs3) (hg : MemLp g (pQ3 q) μHs3)
    (hweak : ∀ k : Fin 3,
      HasMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k) u (fun x ↦ g x k))
    (hnorm : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x in halfSpace3, u x * partialDerivReal 2 φ x = -∫ x in halfSpace3, g x 2 * φ x)
    {R : ℝ} (hR : 0 < R) {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn (ball 0 R) ψ) :
    ∃ φseq : ℕ → Euclid3 → ℝ,
      (∀ n, IsSmoothCompactSupportedOn (truncatedDomain halfSpace3 R) (φseq n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ ψ x * u x - φseq n x) (pQ3 q)
        (volume.restrict (truncatedDomain halfSpace3 R))) atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n ↦
        lpNorm (fun x ↦ (u x * partialDerivReal k ψ x + ψ x * g x k) -
          partialDerivReal k (φseq n) x) (pQ3 q)
          (volume.restrict (truncatedDomain halfSpace3 R))) atTop (𝓝 0) := by
  have hfd : TauCeti.HasWeakFDerivOn volume (PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3)) u
      (fun x ↦ innerSL ℝ (g x)) :=
    (hasWeakFDerivOn_iff_hasMultiIndexWeakDeriv _).mp (coordHalfSpaceOpen_two_coe.symm ▸ hweak)
  have hnorm_d (φ : 𝓓(⊤, ℝ)) :
      ∫ x in PaperLib.Sobolev.coordHalfSpace (2 : Fin 3),
          u x * lineDeriv ℝ (φ : Euclid3 → ℝ) x (EuclideanSpace.single 2 1) =
        -∫ x in PaperLib.Sobolev.coordHalfSpace (2 : Fin 3), g x 2 * φ x := by
    rw [coordHalfSpace_two_eq]
    have hφcc := isSmoothCompactSupportedOn_of_testFun φ
    simpa only [lineDeriv_eq_partialDerivReal hφcc.2.1 2] using hnorm φ hφcc
  let ψ_test : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ) := ⟨ψ, hψ.2.1, hψ.1, hψ.2.2⟩
  obtain ⟨φ, hφ_v, hφ_g⟩ :=
    PaperLib.Sobolev.exists_testFunction_truncBall_tendsto_of_normal_ibp (2 : Fin 3) hq
      (coordHalfSpace_two_eq.symm ▸ hu) (coordHalfSpace_two_eq.symm ▸ hg) hfd hnorm_d hR ψ_test
  rw [coordHalfSpace_two_eq, ← truncatedDomain_def] at hφ_v hφ_g
  let ΩR : Set Euclid3 := truncatedDomain halfSpace3 R
  let μT : Measure Euclid3 := volume.restrict ΩR
  refine ⟨fun n ↦ (φ n : Euclid3 → ℝ), fun n ↦ ?_,
    tendsto_lpNorm_of_tendsto_eLpNorm hφ_v, fun k ↦ ?_⟩
  · have hcc := isSmoothCompactSupportedOn_of_testFun (φ n)
    exact ⟨hcc.1, hcc.2.1, opens_coordHalfSpace_inf_ball_eq R ▸ hcc.2.2⟩
  · refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
      (tendsto_lpNorm_of_tendsto_eLpNorm hφ_g)
    have hcc := isSmoothCompactSupportedOn_of_testFun (φ n)
    have hres : μT ≤ μHs3 := Measure.restrict_mono (truncatedDomain_subset halfSpace3 R) le_rfl
    obtain ⟨Mψ, hMψ⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
    have h1_m := memLp_smul_gradient_cc (hu.mono_measure hres) hψ
    have h2_m := memLp_bdd_smul_ht (hg.mono_measure hres) hψ.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x)
    have hdiff_m := (h1_m.add h2_m).sub (memLp_gradient_cc hcc (pQ3 q))
    have ha_m : MemLp (fun x ↦ u x * partialDerivReal k ψ x + ψ x * g x k) (pQ3 q) μT := by
      obtain ⟨Mpk, hMpk⟩ := (hψ.partialDerivReal k).1.exists_bound_of_continuous
        (hψ.partialDerivReal k).2.1.continuous
      have ha1 := memLp_bdd_smul_ht (hu.mono_measure hres)
        (hψ.partialDerivReal k).2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMpk x)
      have ha2 := memLp_bdd_smul_ht (memLp_proj_ht k (hg.mono_measure hres))
        hψ.2.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hMψ x)
      exact (ha1.ae_eq (Eventually.of_forall fun x ↦ mul_comm _ _)).add ha2
    have hb_m : MemLp (partialDerivReal k (φ n : Euclid3 → ℝ)) (pQ3 q) μT :=
      ((hcc.partialDerivReal k).2.1.continuous.memLp_of_hasCompactSupport
        (hcc.partialDerivReal k).1).restrict ΩR
    refine ENNReal.toReal_mono hdiff_m.eLpNorm_ne_top (eLpNorm_mono_ae
      (ha_m.sub hb_m).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_))
    rw [partialDerivReal_eq_gradient_apply, partialDerivReal_eq_gradient_apply]
    exact (le_of_eq (by simp)).trans
      (PiLp.norm_apply_le ((u x • gradient ψ x + ψ x • g x) - gradient (φ n : Euclid3 → ℝ) x) k)

/-- If $v, Dv \in L^q(\mathbb{R}^3_+)$ satisfy `HasWeakSpatialGradVec halfSpace3 v Dv` and the
normal zero-extension IBP identity against all $\varphi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$,
then $v$ has zero Dirichlet trace on $\mathbb{R}^3_+$. -/
theorem hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension {q : ℝ} (hq : 1 < q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hgrad : HasWeakSpatialGradVec halfSpace3 v Dv)
    (hnorm : ∀ j : Fin 3, ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn Set.univ φ →
      ∫ x in halfSpace3, v x j * (partialDerivReal 2 φ x : ℂ) =
        -∫ x in halfSpace3, Dv x (j, 2) * (φ x : ℂ)) :
    HasZeroDirichletTraceOn halfSpace3 q v Dv := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ3 q := (ofReal_q_gt_one_ht hq).le
  intro R hR
  have hres : volume.restrict (truncatedDomain halfSpace3 R) ≤ μHs3 :=
    Measure.restrict_mono (truncatedDomain_subset halfSpace3 R) le_rfl
  refine ⟨hv.mono_measure hres, hDv.mono_measure hres, fun ψ hψ ↦ ?_⟩
  have hscalar (j : Fin 3) (L : ℂ →L[ℝ] ℝ) :
      ∃ φseq : ℕ → Euclid3 → ℝ,
        (∀ n, IsSmoothCompactSupportedOn (truncatedDomain halfSpace3 R) (φseq n)) ∧
        Tendsto (fun n ↦ lpNorm (fun x ↦ ψ x * L (v x j) - φseq n x) (pQ3 q)
          (volume.restrict (truncatedDomain halfSpace3 R))) atTop (𝓝 0) ∧
        ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦
          (L (v x j) * partialDerivReal k ψ x + ψ x * L (Dv x (j, k))) -
            partialDerivReal k (φseq n) x) (pQ3 q)
          (volume.restrict (truncatedDomain halfSpace3 R))) atTop (𝓝 0) := by
    have hvj := memLp_clm_ht L (memLp_proj_ht j hv)
    have hDvj := memLp_toLp_of_coord_ht fun k ↦ memLp_clm_ht L (memLp_proj_ht (j, k) hDv)
    have hnormL (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
        ∫ x in halfSpace3, L (v x j) * partialDerivReal 2 φ x =
          -∫ x in halfSpace3, L (Dv x (j, 2)) * φ x := by
      have h1 := congrArg L (hnorm j φ hφ)
      have hint1 := integrableOn_mul_cc_hs_ht hq (memLp_proj_ht j hv) (hφ.partialDerivReal 2)
      have hint2 := integrableOn_mul_cc_hs_ht hq (memLp_proj_ht (j, 2) hDv) hφ
      rw [← L.integral_comp_comm hint1, map_neg, ← L.integral_comp_comm hint2] at h1
      have hL_mul (c : ℂ) (r : ℝ) : L (c * (r : ℂ)) = L c * r := by
        rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      simpa only [hL_mul] using h1
    exact hasZeroDirichletTrace_scalar_of_zeroExt hq hvj hDvj (fun k ↦
      hasMultiIndexWeakDeriv_clm_comp hq (memLp_proj_ht j hv) (memLp_proj_ht (j, k) hDv)
        (hgrad j k) L) hnormL hR hψ
  choose φ_re hre_cc hre_v hre_g using fun j ↦ hscalar j Complex.reCLM
  choose φ_im him_cc him_v him_g using fun j ↦ hscalar j Complex.imCLM
  let Φseq (n : ℕ) (x : Euclid3) : Vec3C :=
    WithLp.toLp 2 fun j : Fin 3 ↦ (φ_re j n x : ℂ) + Complex.I * (φ_im j n x : ℂ)
  have hΦ_re (n : ℕ) (j : Fin 3) : (fun x ↦ (Φseq n x j).re) = φ_re j n := by ext x; simp [Φseq]
  have hΦ_im (n : ℕ) (j : Fin 3) : (fun x ↦ (Φseq n x j).im) = φ_im j n := by ext x; simp [Φseq]
  let μT : Measure Euclid3 := volume.restrict (truncatedDomain halfSpace3 R)
  have hΦ_cc (n : ℕ) : IsSmoothCompactVec3TestOn (truncatedDomain halfSpace3 R) (Φseq n) :=
    fun j ↦ by
      rw [isSmoothCompactComplexTestOn_iff, hΦ_re, hΦ_im]; exact ⟨hre_cc j n, him_cc j n⟩
  refine ⟨Φseq, hΦ_cc, ?_⟩
  obtain ⟨M₀, hM₀⟩ := hψ.1.exists_bound_of_continuous hψ.2.1.continuous
  choose M1 hM1 using fun k : Fin 3 ↦
    (hψ.partialDerivReal k).1.exists_bound_of_continuous (hψ.partialDerivReal k).2.1.continuous
  have hle_tot (n : ℕ) : sobolevW1qNormOn q (truncatedDomain halfSpace3 R)
      (fun x ↦ (ψ x : ℂ) • v x - Φseq n x)
      (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
          (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq n) x p)) ≤
      (∑ j : Fin 3, (lpNorm (fun x ↦ ψ x * (v x j).re - φ_re j n x) (pQ3 q) μT +
        lpNorm (fun x ↦ ψ x * (v x j).im - φ_im j n x) (pQ3 q) μT)) +
      (∑ p : Fin 3 × Fin 3, (lpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 ψ x +
        ψ x * (Dv x p).re) - partialDerivReal p.2 (φ_re p.1 n) x) (pQ3 q) μT +
        lpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 ψ x +
          ψ x * (Dv x p).im) - partialDerivReal p.2 (φ_im p.1 n) x) (pQ3 q) μT)) := by
    rw [sobolevW1qNormOn_def]
    obtain ⟨hΦm, hdΦm, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_cc n) (pQ3 q)
      (U := truncatedDomain halfSpace3 R)
    have hψv_m := memLp_bdd_smul_ht (hv.mono_measure hres)
      (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa using hM₀ x)
    have hpart1 : lpNorm (fun x ↦ (ψ x : ℂ) • v x - Φseq n x) (pQ3 q) μT ≤
        ∑ j : Fin 3, (lpNorm (fun x ↦ ψ x * (v x j).re - φ_re j n x) (pQ3 q) μT +
          lpNorm (fun x ↦ ψ x * (v x j).im - φ_im j n x) (pQ3 q) μT) := by
      have hmj_all (j : Fin 3) := memLp_proj_ht j (hψv_m.sub hΦm)
      refine (lpNorm_euclideanSpace_le_ht hp1 hmj_all).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      refine (lpNorm_cplx_le_ht hp1 (memLp_clm_ht Complex.reCLM (hmj_all j))
        (memLp_clm_ht Complex.imCLM (hmj_all j))).trans_eq ?_
      congr 1 <;> refine lpNorm_congr_ae_ht (Eventually.of_forall fun x ↦ ?_) <;> simp [Φseq]
    have hpart2 : lpNorm (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
          (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq n) x p)) (pQ3 q) μT ≤
        ∑ p : Fin 3 × Fin 3, (lpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 ψ x +
          ψ x * (Dv x p).re) - partialDerivReal p.2 (φ_re p.1 n) x) (pQ3 q) μT +
          lpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 ψ x +
            ψ x * (Dv x p).im) - partialDerivReal p.2 (φ_im p.1 n) x) (pQ3 q) μT) := by
      have hmp (p : Fin 3 × Fin 3) : MemLp (fun x ↦ v x p.1 * (partialDerivReal p.2 ψ x : ℂ) +
          (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq n) x p) (pQ3 q) μT := by
        have h1 := memLp_bdd_smul_ht (memLp_proj_ht p.1 (hv.mono_measure hres))
          (Complex.continuous_ofReal.comp
            (hψ.partialDerivReal p.2).2.1.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa using hM1 p.2 x)
        have h2 := memLp_bdd_smul_ht (memLp_proj_ht p (hDv.mono_measure hres))
          (Complex.continuous_ofReal.comp hψ.2.1.continuous).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa using hM₀ x)
        exact ((h1.ae_eq (Eventually.of_forall fun x ↦ mul_comm _ _)).add h2).sub
          (memLp_proj_ht p hdΦm)
      refine (lpNorm_euclideanSpace_le_ht hp1 hmp).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      refine (lpNorm_cplx_le_ht hp1 (memLp_clm_ht Complex.reCLM (hmp p))
        (memLp_clm_ht Complex.imCLM (hmp p))).trans_eq ?_
      congr 1 <;> refine lpNorm_congr_ae_ht (Eventually.of_forall fun x ↦ ?_) <;>
        simp [classicalGradVec3C_apply, hΦ_re, hΦ_im]
    exact add_le_add hpart1 hpart2
  refine squeeze_zero (fun _ ↦ sobolevW1qNormOn_nonneg _ _ _ _) hle_tot ?_
  have ht1 : Tendsto (fun n ↦ ∑ j : Fin 3,
      (lpNorm (fun x ↦ ψ x * (v x j).re - φ_re j n x) (pQ3 q) μT +
        lpNorm (fun x ↦ ψ x * (v x j).im - φ_im j n x) (pQ3 q) μT)) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ ↦ by
      simpa using (hre_v j).add (him_v j)
    rw [Finset.sum_const_zero] at h0; exact h0
  have ht2 : Tendsto (fun n ↦ ∑ p : Fin 3 × Fin 3,
      (lpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 ψ x + ψ x * (Dv x p).re) -
        partialDerivReal p.2 (φ_re p.1 n) x) (pQ3 q) μT +
      lpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 ψ x + ψ x * (Dv x p).im) -
        partialDerivReal p.2 (φ_im p.1 n) x) (pQ3 q) μT)) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin 3 × Fin 3)) fun p _ ↦ by
      simpa using (hre_g p.1 p.2).add (him_g p.1 p.2)
    rw [Finset.sum_const_zero] at h0; exact h0
  simpa using ht1.add ht2

private lemma clm_cplx_decomp (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L z = L 1 * z.re + L Complex.I * z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [show (z.re : ℂ) = z.re • (1 : ℂ) by simp,
    show (z.im : ℂ) * Complex.I = z.im • Complex.I by simp [Complex.real_smul],
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm z.re, mul_comm z.im]

private lemma zeroExtension_ibp_scalar_of_trace {q : ℝ} (hq : 1 < q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (pQ3 q) μHs3) (hDv : MemLp Dv (pQ3 q) μHs3)
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv)
    (j k : Fin 3) (L : ℂ →L[ℝ] ℝ) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∫ x in halfSpace3, L (v x j) * partialDerivReal k φ x =
      -∫ x in halfSpace3, L (Dv x (j, k)) * φ x := by
  let u : Euclid3 → ℝ := fun x ↦ L (v x j)
  let g : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun m : Fin 3 ↦ L (Dv x (j, m))
  have hu : MemLp u (pQ3 q) μHs3 := memLp_clm_ht L (memLp_proj_ht j hv)
  have hg : MemLp g (pQ3 q) μHs3 :=
    memLp_toLp_of_coord_ht fun m ↦ memLp_clm_ht L (memLp_proj_ht (j, m) hDv)
  have hmul_L (r : ℝ) (z : ℂ) : r * L z = L ((r : ℂ) * z) := by
    rw [← smul_eq_mul, ← L.map_smul, Complex.real_smul]
  have htr_real : ∀ {R : ℝ}, 0 < R →
      ∀ ψ : 𝓓(⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ),
        ∃ φ_m : ℕ → 𝓓(PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3) ⊓
            ⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ),
          Tendsto (fun m ↦ eLpNorm (fun x ↦ ψ x * u x - (φ_m m : Euclid3 → ℝ) x) (pQ3 q)
            (volume.restrict (PaperLib.Sobolev.coordHalfSpace (2 : Fin 3) ∩ ball 0 R)))
            atTop (𝓝 0) ∧
          Tendsto (fun m ↦ eLpNorm (fun x ↦ (u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) -
              gradient (φ_m m : Euclid3 → ℝ) x) (pQ3 q)
            (volume.restrict (PaperLib.Sobolev.coordHalfSpace (2 : Fin 3) ∩ ball 0 R)))
            atTop (𝓝 0) := by
    intro R hR ψ
    rw [coordHalfSpace_two_eq, ← truncatedDomain_def]
    have hψcc := isSmoothCompactSupportedOn_of_testFun ψ
    obtain ⟨hvR, hDvR, htr⟩ := htrace R hR
    obtain ⟨Φseq, hΦ_cc, htend⟩ := htr (ψ : Euclid3 → ℝ) hψcc
    let ΩR : Set Euclid3 := truncatedDomain halfSpace3 R
    let μR : Measure Euclid3 := volume.restrict ΩR
    have hφ_cc (m : ℕ) : IsSmoothCompactSupportedOn ΩR (fun x ↦ L (Φseq m x j)) := by
      obtain ⟨hre, him⟩ := (isSmoothCompactComplexTestOn_iff.mp (hΦ_cc m j))
      rw [show (fun x ↦ L (Φseq m x j)) =
          fun x ↦ L 1 * (Φseq m x j).re + L Complex.I * (Φseq m x j).im from
        funext fun x ↦ clm_cplx_decomp L (Φseq m x j)]
      exact ⟨(hre.1.mul_left).add (him.1.mul_left),
        (contDiff_const.mul hre.2.1).add (contDiff_const.mul him.2.1),
        (tsupport_add _ _).trans (Set.union_subset
          ((tsupport_mul_subset_right).trans hre.2.2) ((tsupport_mul_subset_right).trans him.2.2))⟩
    let φ_m (m : ℕ) : 𝓓(PaperLib.Sobolev.coordHalfSpaceOpen (2 : Fin 3) ⊓
        ⟨ball (0 : Euclid3) R, isOpen_ball⟩, ℝ) :=
      ⟨fun x ↦ L (Φseq m x j), (hφ_cc m).2.1, (hφ_cc m).1,
        (opens_coordHalfSpace_inf_ball_eq R).symm ▸ (hφ_cc m).2.2⟩
    have hval_tend := squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun m ↦ by
      rw [sobolevW1qNormOn_def]; exact le_add_of_nonneg_right lpNorm_nonneg) htend
    have hgrd_tend := squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun m ↦ by
      rw [sobolevW1qNormOn_def]; exact le_add_of_nonneg_left lpNorm_nonneg) htend
    obtain ⟨M₀, hM₀⟩ := hψcc.1.exists_bound_of_continuous hψcc.2.1.continuous
    have hψv_m := memLp_bdd_smul_ht hvR
      (Complex.continuous_ofReal.comp hψcc.2.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa using hM₀ x)
    choose M1 hM1 using fun m : Fin 3 ↦ (hψcc.partialDerivReal m).1.exists_bound_of_continuous
      (hψcc.partialDerivReal m).2.1.continuous
    have hval_mem (m : ℕ) :=
      hψv_m.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_cc m) (pQ3 q) (U := ΩR)).1
    have hgrd_mem (m : ℕ) : MemLp (fun x ↦ WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 (ψ : Euclid3 → ℝ) x : ℂ) +
          (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq m) x p)) (pQ3 q) μR := by
      obtain ⟨_, hdΦm, _⟩ := memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_cc m) (pQ3 q) (U := ΩR)
      refine memLp_toLp_of_coord_ht fun p ↦ ?_
      have ha := memLp_bdd_smul_ht (memLp_proj_ht p.1 hvR)
        (Complex.continuous_ofReal.comp
          (hψcc.partialDerivReal p.2).2.1.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa using hM1 p.2 x)
      have hb := memLp_bdd_smul_ht (memLp_proj_ht p hDvR)
        (Complex.continuous_ofReal.comp hψcc.2.1.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa using hM₀ x)
      exact ((ha.ae_eq (Eventually.of_forall fun x ↦ mul_comm _ _)).add hb).sub
        (memLp_proj_ht p hdΦm)
    have hψ_mul_u_m := memLp_bdd_smul_ht (memLp_clm_ht L (memLp_proj_ht j hvR))
      hψcc.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM₀ x)
    have hφm_mem (m : ℕ) : MemLp (φ_m m : Euclid3 → ℝ) (pQ3 q) μR :=
      ((hφ_cc m).2.1.continuous.memLp_of_hasCompactSupport (hφ_cc m).1).restrict ΩR
    have hgrad_φm_eq (m : ℕ) (x : Euclid3) (m' : Fin 3) :
        gradient (φ_m m : Euclid3 → ℝ) x m' = L (classicalGradVec3C (Φseq m) x (j, m')) := by
      rw [← partialDerivReal_eq_gradient_apply]
      obtain ⟨hre, him⟩ := (isSmoothCompactComplexTestOn_iff.mp (hΦ_cc m j))
      have hfd : HasFDerivAt (φ_m m : Euclid3 → ℝ)
          (L 1 • fderiv ℝ (fun y ↦ (Φseq m y j).re) x +
            L Complex.I • fderiv ℝ (fun y ↦ (Φseq m y j).im) x) x := by
        rw [show (φ_m m : Euclid3 → ℝ) =
            fun y ↦ L 1 * (Φseq m y j).re + L Complex.I * (Φseq m y j).im from
          funext fun y ↦ clm_cplx_decomp L (Φseq m y j)]
        exact ((hre.2.1.differentiable (by simp) x).hasFDerivAt.const_mul (L 1)).add
          ((him.2.1.differentiable (by simp) x).hasFDerivAt.const_mul (L Complex.I))
      rw [partialDerivReal_apply, hfd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply,
        classicalGradVec3C_apply]
      rw [clm_cplx_decomp L (↑(partialDerivReal m' (fun y ↦ (Φseq m y j).re) x) +
        Complex.I * ↑(partialDerivReal m' (fun y ↦ (Φseq m y j).im) x))]
      simp [mul_comm]
    have h1_m := memLp_smul_gradient_cc (memLp_clm_ht L (memLp_proj_ht j hvR)) hψcc
    have h2_m := memLp_bdd_smul_ht
      (memLp_toLp_of_coord_ht fun m ↦ memLp_clm_ht L (memLp_proj_ht (j, m) hDvR))
      hψcc.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM₀ x)
    refine ⟨φ_m, ?_, ?_⟩
    · refine tendsto_eLpNorm_of_tendsto_lpNorm (fun m ↦ hψ_mul_u_m.sub (hφm_mem m))
        (squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun m ↦ ?_) (by simpa using hval_tend.const_mul ‖L‖))
      have h1 : eLpNorm (fun x ↦ ψ x * u x - (φ_m m : Euclid3 → ℝ) x) (pQ3 q) μR ≤
          eLpNorm (fun x ↦ ‖L‖ • ((ψ x : ℂ) • v x - Φseq m x)) (pQ3 q) μR :=
        eLpNorm_mono_ae (hψ_mul_u_m.sub (hφm_mem m)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            have hL_eq : ψ x * u x - (φ_m m : Euclid3 → ℝ) x =
                L (((ψ x : ℂ) • v x - Φseq m x) j) := by
              change ψ x * L (v x j) - L (Φseq m x j) = L ((ψ x : ℂ) * v x j - Φseq m x j)
              rw [L.map_sub, hmul_L]
            rw [hL_eq, norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
            exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (PiLp.norm_apply_le ((ψ x : ℂ) • v x - Φseq m x) j) (norm_nonneg L)))
      refine (ENNReal.toReal_mono ((hval_mem m).const_smul ‖L‖).eLpNorm_ne_top h1).trans_eq ?_
      rw [lpNorm, eLpNorm_const_smul, Real.eNorm_of_nonneg (norm_nonneg L), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (norm_nonneg L)]; rfl
    · refine tendsto_eLpNorm_of_tendsto_lpNorm
        (fun m ↦ (h1_m.add h2_m).sub (memLp_gradient_cc (hφ_cc m) (pQ3 q)))
        (squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun m ↦ ?_)
          (by simpa using hgrd_tend.const_mul (3 * ‖L‖)))
      have h1 : eLpNorm (fun x ↦ (u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) -
            gradient (φ_m m : Euclid3 → ℝ) x) (pQ3 q) μR ≤
          eLpNorm (fun x ↦ (3 * ‖L‖) • WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 (ψ : Euclid3 → ℝ) x : ℂ) +
              (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq m) x p)) (pQ3 q) μR := by
        refine eLpNorm_mono_ae
          ((h1_m.add h2_m).sub (memLp_gradient_cc (hφ_cc m) (pQ3 q))).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        let M := WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 (ψ : Euclid3 → ℝ) x : ℂ) +
            (ψ x : ℂ) * Dv x p - classicalGradVec3C (Φseq m) x p)
        have hwm' (m' : Fin 3) : ‖((u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) -
            gradient (φ_m m : Euclid3 → ℝ) x) m'‖ ≤ ‖L‖ * ‖M‖ := by
          have heq : ((u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) -
              gradient (φ_m m : Euclid3 → ℝ) x) m' = L (M (j, m')) := by
            simp only [M, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              u, g, hgrad_φm_eq m x m', ← partialDerivReal_eq_gradient_apply]
            rw [mul_comm (L (v x j)), hmul_L, hmul_L, ← L.map_add, ← L.map_sub]; congr 1; ring
          rw [heq]
          exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le M (j, m'))
            (norm_nonneg L))
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc ‖(u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) - gradient (φ_m m : Euclid3 → ℝ) x‖
            ≤ ∑ m' : Fin 3, ‖((u x • gradient (ψ : Euclid3 → ℝ) x + ψ x • g x) -
                gradient (φ_m m : Euclid3 → ℝ) x) m'‖ := norm_euclid3_le_sum _
          _ ≤ ∑ _m' : Fin 3, (‖L‖ * ‖M‖) := Finset.sum_le_sum fun m' _ ↦ hwm' m'
          _ = (3 * ‖L‖) * ‖M‖ := by simp [Finset.sum_const]; ring
      refine (ENNReal.toReal_mono ((hgrd_mem m).const_smul (3 * ‖L‖)).eLpNorm_ne_top h1).trans_eq ?_
      rw [lpNorm, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]; rfl
  let φ_test : 𝓓(⊤, ℝ) := ⟨φ, hφ.2.1, hφ.1, hφ.2.2⟩
  have hibp := PaperLib.Sobolev.ibp_of_exists_testFunction_truncBall_tendsto (2 : Fin 3) k hq
    (coordHalfSpace_two_eq.symm ▸ hu) (coordHalfSpace_two_eq.symm ▸ hg) htr_real φ_test
  rw [coordHalfSpace_two_eq] at hibp
  simpa only [u, g, show (φ_test : Euclid3 → ℝ) = φ from rfl,
    lineDeriv_eq_partialDerivReal hφ.2.1 k] using hibp

/-- Converse: `HasZeroDirichletTraceOn halfSpace3 q v Dv` implies the zero-extension IBP identity
against every $\varphi \in C_c^\infty(\mathbb{R}^3; \mathbb{R})$ and every coordinate $k$. -/
theorem zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 {q : ℝ} (hq : 1 < q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv)
    (j k : Fin 3) {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    ∫ x in halfSpace3, v x j * (partialDerivReal k φ x : ℂ) =
      -∫ x in halfSpace3, Dv x (j, k) * (φ x : ℂ) := by
  have hre := zeroExtension_ibp_scalar_of_trace hq hv hDv htrace j k Complex.reCLM hφ
  have him := zeroExtension_ibp_scalar_of_trace hq hv hDv htrace j k Complex.imCLM hφ
  have hv_re := memLp_clm_ht Complex.reCLM (memLp_proj_ht j hv)
  have hv_im := memLp_clm_ht Complex.imCLM (memLp_proj_ht j hv)
  have hDv_re := memLp_clm_ht Complex.reCLM (memLp_proj_ht (j, k) hDv)
  have hDv_im := memLp_clm_ht Complex.imCLM (memLp_proj_ht (j, k) hDv)
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him hv_re hv_im hDv_re hDv_im
  have hL : (fun x ↦ v x j * (partialDerivReal k φ x : ℂ)) = fun x ↦
      (((v x j).re * partialDerivReal k φ x : ℝ) : ℂ) +
        Complex.I * (((v x j).im * partialDerivReal k φ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  have hR : (fun x ↦ Dv x (j, k) * (φ x : ℂ)) = fun x ↦
      (((Dv x (j, k)).re * φ x : ℝ) : ℂ) + Complex.I * (((Dv x (j, k)).im * φ x : ℝ) : ℂ) := by
    ext x; apply Complex.ext <;> simp
  rw [hL, hR,
    integral_ofReal_add_I_ofReal (integrableOn_mul_real_cc_hs_ht hq hv_re (hφ.partialDerivReal k))
      (integrableOn_mul_real_cc_hs_ht hq hv_im (hφ.partialDerivReal k)),
    integral_ofReal_add_I_ofReal (integrableOn_mul_real_cc_hs_ht hq hDv_re hφ)
      (integrableOn_mul_real_cc_hs_ht hq hDv_im hφ), hre, him]
  push_cast; ring

/-- Every $W^{1,q}(\mathbb{R}^3_+)$ vector field with zero Dirichlet trace has zero normal trace
for its divergence. -/
theorem hasDivWithZeroNormalTraceOnHalfSpace_of_hasZeroDirichletTraceOn {q : ℝ} (hq : 1 < q)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (hv : MemLp v (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (hDv : MemLp Dv (ENNReal.ofReal q) (volume.restrict halfSpace3))
    (htrace : HasZeroDirichletTraceOn halfSpace3 q v Dv) :
    HasDivWithZeroNormalTraceOnHalfSpace v (fun x ↦ divOfGrad (Dv x)) := by
  intro φ hφ
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrableOn_mul_cc_hs_ht hq (memLp_proj_ht j hv) (hφ.partialDerivReal j),
    show (∫ x in halfSpace3, divOfGrad (Dv x) * (φ x : ℂ)) =
      ∑ j : Fin 3, ∫ x in halfSpace3, Dv x (j, j) * (φ x : ℂ) from by
      rw [← integral_finsetSum Finset.univ fun j _ ↦
        integrableOn_mul_cc_hs_ht hq (memLp_proj_ht (j, j) hDv) hφ]
      exact setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ by
        simp [divOfGrad_def, Finset.sum_mul], ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦
    zeroExtension_ibp_of_hasZeroDirichletTraceOn_halfSpace3 hq hv hDv htrace j j hφ
end ZeroTraceAndW1qDuality
end TauCeti.PDE

