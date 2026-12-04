module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Isotropic Stable Lévy Measures, Symmetric Cosine Exponents, and Averaged Non-Degeneracy

Measure-theoretic and Fourier-analytic foundations for isotropic $\alpha$-stable jump measures on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and their mixtures under measurable families of
continuous linear maps:

1. **Unit-sphere surface area** (`PaperLib.ProbabilityTheory.sphereSurfaceArea`): polar surface area
of
   $\mathbb{S}^{d-1} \subset \mathbb{R}^d$, unit-ball relation, positivity, and
   $|\mathbb{S}^0| = 2$.
2. **Isotropic $\alpha$-stable Lévy measure**
(`PaperLib.ProbabilityTheory.isotropicStableLevyMeasure`):
   density $c\,\|z\|^{-d-\alpha}\,\mathbf{1}_{z \neq 0}\,\mathrm{d}z$, $\sigma$-finiteness,
   orthogonal and reflection symmetry, $\alpha$-scaling, exact radial moments and tail mass, and
   sharp Lévy-measure characterization $0 < \alpha < 2$.
3. **Pure-jump symmetric Lévy triplets and cosine exponents**
   (`PaperLib.ProbabilityTheory.pureJumpLevyTriplet`,
   `PaperLib.ProbabilityTheory.symmetricCosineExponent`,
   `PaperLib.ProbabilityTheory.isotropicCosineConst`): integrability, continuity, Lévy–Khintchine
   identification, and exact $\alpha$-homogeneity $-\gamma_{d,\alpha,c}\,\|\xi\|^\alpha$ with
   $\gamma_{d,\alpha,c} > 0$.
4. **Averaged linear pushforward Lévy measures and strict non-degeneracy**
   (`PaperLib.ProbabilityTheory.averagedLinearLevyMeasure`,
   `PaperLib.ProbabilityTheory.norm_adjoint_ge_of_sphere_ge`,
`PaperLib.ProbabilityTheory.exists_pos_neg_symmetricCosineExponent_averagedLinearLevyMeasure_ge`).

## Main declarations

* `PaperLib.ProbabilityTheory.sphereSurfaceArea`,
  `PaperLib.ProbabilityTheory.sphereSurfaceArea_eq_mul_ball`,
  `PaperLib.ProbabilityTheory.sphereSurfaceArea_pos`,
  `PaperLib.ProbabilityTheory.sphereSurfaceArea_one`.
* `PaperLib.ProbabilityTheory.isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.map_neg_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.map_smul_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_smul_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.isotropicStableLevyMeasure_smul_set`,
  `PaperLib.ProbabilityTheory.integral_norm_rpow_ball_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.isotropicStableLevyMeasure_real_compl_closedBall`,
  `PaperLib.ProbabilityTheory.isLevyMeasure_isotropicStableLevyMeasure`,
  `PaperLib.ProbabilityTheory.not_isLevyMeasure_isotropicStableLevyMeasure_of_two_le`,
  `PaperLib.ProbabilityTheory.not_isLevyMeasure_isotropicStableLevyMeasure_of_nonpos`.
* `PaperLib.ProbabilityTheory.pureJumpLevyTriplet`,
  `PaperLib.ProbabilityTheory.symmetricCosineExponent`,
  `PaperLib.ProbabilityTheory.levyKhintchineExponent_pureJumpLevyTriplet_eq`,
  `PaperLib.ProbabilityTheory.isotropicCosineConst`,
  `PaperLib.ProbabilityTheory.isotropicCosineConst_pos`,
  `PaperLib.ProbabilityTheory.symmetricCosineExponent_isotropicStableLevyMeasure`.
* `PaperLib.ProbabilityTheory.averagedLinearLevyMeasure`,
  `PaperLib.ProbabilityTheory.isLevyMeasure_averagedLinearLevyMeasure`,
  `PaperLib.ProbabilityTheory.symmetricCosineExponent_averagedLinearLevyMeasure`,
  `PaperLib.ProbabilityTheory.norm_adjoint_ge_of_sphere_ge`,
  `PaperLib.ProbabilityTheory.exists_pos_neg_symmetricCosineExponent_averagedLinearLevyMeasure_ge`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Pointwise ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Unit-sphere surface area in Euclidean space -/

section SphereSurfaceArea

/-- Total surface area $|\mathbb{S}^{d-1}|$ of the unit sphere in $\mathbb{R}^d$, defined via polar
coordinates as `(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ`. -/
def sphereSurfaceArea (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ

/-- Defining equation for `PaperLib.ProbabilityTheory.sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (d : ℕ) :
    sphereSurfaceArea d =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ := by rfl

/-- Polar-coordinate identity $|\mathbb{S}^{d-1}| = d\,|B(0, 1)|$ in $\mathbb{R}^d$. -/
theorem sphereSurfaceArea_eq_mul_ball (d : ℕ) :
    sphereSurfaceArea d =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by
  rw [sphereSurfaceArea_def, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

@[simp, grind =]
theorem sphereSurfaceArea_zero : sphereSurfaceArea 0 = 0 := by
  rw [sphereSurfaceArea_eq_mul_ball]; simp

/-- Nonnegativity of the unit-sphere surface area $|\mathbb{S}^{d-1}|$ in every dimension. -/
theorem sphereSurfaceArea_nonneg (d : ℕ) : 0 ≤ sphereSurfaceArea d :=
  measureReal_nonneg

/-- Strict positivity of the unit-sphere surface area $|\mathbb{S}^{d-1}|$ for $d \ge 1$. -/
theorem sphereSurfaceArea_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphereSurfaceArea d := by
  rw [sphereSurfaceArea_eq_mul_ball]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hball_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne
  exact mul_pos hd_pos hball_pos

/-- One-dimensional benchmark: $|\mathbb{S}^0| = 2$. -/
@[simp, grind =]
theorem sphereSurfaceArea_one : sphereSurfaceArea 1 = 2 := by
  rw [sphereSurfaceArea_eq_mul_ball, Nat.cast_one, one_mul]
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x ↦ EuclideanSpace.single 0 x
      invFun := fun v ↦ v 0
      left_inv := fun x ↦ by simp
      right_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0]; simp
      map_add' := fun x y ↦ by ext i; rw [Subsingleton.elim i 0]; simp
      map_smul' := fun r x ↦ by ext i; rw [Subsingleton.elim i 0]; simp
      norm_map' := fun x ↦ by simp }
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hpre : e ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = Ioo (-1 : ℝ) 1 := by
    ext x; simp [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  rw [Measure.real, ← hmp.measure_preimage measurableSet_ball.nullMeasurableSet, hpre,
    Real.volume_Ioo]
  norm_num

end SphereSurfaceArea

/-! ### Isotropic $\alpha$-stable Lévy measure and scaling -/

section IsotropicStableLevyMeasure

/-- The isotropic $\alpha$-stable Lévy measure on $\mathbb{R}^d$ with intensity constant $c$,
defined by the Lebesgue density $z \mapsto c\,\|z\|^{-d-\alpha}$ on $\mathbb{R}^d \setminus \{0\}$
and assigning zero mass to the origin. -/
def isotropicStableLevyMeasure (d : ℕ) (α c : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))).withDensity
    (fun z ↦ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α)))

/-- Defining equation for `PaperLib.ProbabilityTheory.isotropicStableLevyMeasure`. -/
theorem isotropicStableLevyMeasure_def (d : ℕ) (α c : ℝ) :
    isotropicStableLevyMeasure d α c =
      (volume.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))).withDensity
        (fun z ↦ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α))) := by rfl

/-- Every isotropic $\alpha$-stable measure on $\mathbb{R}^d$ is $\sigma$-finite. -/
instance instSigmaFiniteIsotropicStableLevyMeasure (d : ℕ) (α c : ℝ) :
    SigmaFinite (isotropicStableLevyMeasure d α c) :=
  inferInstanceAs
    (SigmaFinite ((volume.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))).withDensity
      (fun z ↦ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α)))))

@[simp, grind =]
theorem isotropicStableLevyMeasure_singleton_zero (d : ℕ) (α c : ℝ) :
    isotropicStableLevyMeasure d α c {0} = 0 := by
  rw [isotropicStableLevyMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_restrict (measurableSet_singleton 0), inter_compl_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Restricting `isotropicStableLevyMeasure d α c` to $\mathbb{R}^d \setminus \{0\}$ leaves it
unchanged. -/
theorem isotropicStableLevyMeasure_restrict_compl_zero (d : ℕ) (α c : ℝ) :
    (isotropicStableLevyMeasure d α c).restrict {0}ᶜ = isotropicStableLevyMeasure d α c := by
  rw [isotropicStableLevyMeasure_def, restrict_withDensity (measurableSet_singleton 0).compl,
    Measure.restrict_restrict (measurableSet_singleton 0).compl, inter_self]

@[simp, grind =]
theorem isotropicStableLevyMeasure_of_nonpos_const {d : ℕ} {α c : ℝ} (hc : c ≤ 0) :
    isotropicStableLevyMeasure d α c = 0 := by
  rw [isotropicStableLevyMeasure_def]
  convert withDensity_zero (μ := volume.restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) with z
  exact ENNReal.ofReal_eq_zero.mpr
    (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg (norm_nonneg z) _))

@[simp, grind =]
theorem isotropicStableLevyMeasure_dim_zero (α c : ℝ) :
    isotropicStableLevyMeasure 0 α c = 0 := by
  rw [isotropicStableLevyMeasure_def]
  have hempty : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
    ext z; simp [Subsingleton.elim z 0]
  simp [hempty]

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
    simp at h0⟩⟩

private lemma measurable_isotropicDensity (d : ℕ) (α c : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ c * ‖z‖ ^ (-(d : ℝ) - α)) :=
  measurable_const.mul (continuous_norm.measurable.pow_const _)

/-- Invariance of `isotropicStableLevyMeasure d α c` under any linear isometric equivalence of
$\mathbb{R}^d$. -/
theorem map_linearIsometryEquiv_isotropicStableLevyMeasure (d : ℕ) (α c : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (isotropicStableLevyMeasure d α c).map U = isotropicStableLevyMeasure d α c := by
  ext B hB
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  have hemb : MeasurableEmbedding U := U.toHomeomorph.measurableEmbedding
  rw [Measure.map_apply U.continuous.measurable hB, isotropicStableLevyMeasure_def,
    withDensity_apply _ (U.continuous.measurable hB), withDensity_apply _ hB,
    Measure.restrict_restrict (U.continuous.measurable hB), Measure.restrict_restrict hB]
  have hpre : U ⁻¹' B ∩ {0}ᶜ = U ⁻¹' (B ∩ {0}ᶜ) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
    exact and_congr_right' (not_congr
      ⟨fun h0 ↦ by rw [h0, map_zero], fun h0 ↦ U.injective (h0.trans U.map_zero.symm)⟩)
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α))) =
      fun z ↦ ENNReal.ofReal (c * ‖U z‖ ^ (-(d : ℝ) - α)) := by
    funext z; rw [U.norm_map]
  conv_lhs => rw [hpre, hfun]
  exact hmp.setLIntegral_comp_preimage_emb hemb
    (fun z ↦ ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α))) (B ∩ {0}ᶜ)

/-- Reflection symmetry of `isotropicStableLevyMeasure d α c`. -/
theorem map_neg_isotropicStableLevyMeasure (d : ℕ) (α c : ℝ) :
    (isotropicStableLevyMeasure d α c).map Neg.neg = isotropicStableLevyMeasure d α c :=
  map_linearIsometryEquiv_isotropicStableLevyMeasure d α c (.neg ℝ)

/-- Self-similar pushforward scaling of `isotropicStableLevyMeasure d α c` under
$h \mapsto r \cdot h$ for $r > 0$. -/
theorem map_smul_isotropicStableLevyMeasure (d : ℕ) (α c : ℝ) {r : ℝ} (hr : 0 < r) :
    (isotropicStableLevyMeasure d α c).map (fun h ↦ r • h) =
      ENNReal.ofReal (r ^ α) • isotropicStableLevyMeasure d α c := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases le_or_gt c 0 with hc | _hc
  · simp [isotropicStableLevyMeasure_of_nonpos_const hc]
  have := nontrivial_euclideanSpace_of_one_le hd
  ext B hB
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hemb : MeasurableEmbedding φ := φ.measurableEmbedding
  have hφB : MeasurableSet (φ ⁻¹' B) := φ.continuous.measurable hB
  rw [show (fun h : EuclideanSpace ℝ (Fin d) ↦ r • h) = φ from rfl,
    hemb.map_apply, smul_apply, smul_eq_mul, isotropicStableLevyMeasure_def,
    withDensity_apply _ hφB, withDensity_apply _ hB,
    Measure.restrict_restrict hφB, Measure.restrict_restrict hB]
  have hpre : φ ⁻¹' B ∩ {0}ᶜ = r⁻¹ • (B ∩ {0}ᶜ) := by
    ext z
    simp only [φ, Homeomorph.smulOfNeZero_apply, mem_inter_iff, mem_preimage, mem_compl_iff,
      mem_singleton_iff, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
    exact and_congr_right' (not_congr (smul_eq_zero_iff_right hr.ne').symm)
  have hhaar : (volume : Measure (EuclideanSpace ℝ (Fin d))).map φ =
      ENNReal.ofReal (r⁻¹ ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext S _hS
    rw [hemb.map_apply, smul_apply, smul_eq_mul]
    have hset : φ ⁻¹' S = r⁻¹ • S := by
      ext z; simp [φ, Homeomorph.smulOfNeZero_apply,
        mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
    rw [hset, Measure.addHaar_smul volume, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hr) d)]
  have hmap_rest :
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (r⁻¹ • (B ∩ {0}ᶜ))).map φ =
        ENNReal.ofReal (r⁻¹ ^ d) •
          (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (B ∩ {0}ᶜ) := by
    ext S hS
    rw [hemb.map_apply, Measure.restrict_apply (φ.continuous.measurable hS)]
    have hinter : φ ⁻¹' S ∩ r⁻¹ • (B ∩ {0}ᶜ) = φ ⁻¹' (S ∩ (B ∩ {0}ᶜ)) := by
      ext z; simp [φ, Homeomorph.smulOfNeZero_apply,
        mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv]
    rw [hinter, ← hemb.map_apply, hhaar, smul_apply, smul_apply, Measure.restrict_apply hS]
  have hchg := hemb.lintegral_map
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (r⁻¹ • (B ∩ {0}ᶜ)))
    (f := fun w ↦ ENNReal.ofReal (c * ‖φ.symm w‖ ^ (-(d : ℝ) - α)))
  have hcomp_eq :
      (fun h : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (c * ‖φ.symm (φ h)‖ ^ (-(d : ℝ) - α))) =
        fun h ↦ ENNReal.ofReal (c * ‖h‖ ^ (-(d : ℝ) - α)) := by
    funext h; rw [φ.symm_apply_apply]
  have hm_symm : Measurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (c * ‖φ.symm w‖ ^ (-(d : ℝ) - α))) :=
    ((measurable_isotropicDensity d α c).comp φ.symm.continuous.measurable).ennreal_ofReal
  rw [hcomp_eq] at hchg
  rw [hpre, ← hchg, hmap_rest, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ ((measurable_isotropicDensity d α c).ennreal_ofReal),
    ← lintegral_const_mul _ hm_symm]
  refine setLIntegral_congr_fun (hB.inter (measurableSet_singleton 0).compl) fun w hw ↦ ?_
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw.2
  rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hr.le) d),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le α)]
  congr 1
  simp only [φ, Homeomorph.smulOfNeZero_symm_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  rw [Real.mul_rpow (inv_nonneg.mpr hr.le) hw0.le, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le, inv_pow, ← Real.rpow_natCast r d, ← Real.rpow_neg hr.le]
  have hexp : r ^ (-(d : ℝ)) * (c * (r ^ (-((-(d : ℝ)) - α)) * ‖w‖ ^ (-(d : ℝ) - α))) =
      r ^ (-(d : ℝ) + (-((-(d : ℝ)) - α))) * (c * ‖w‖ ^ (-(d : ℝ) - α)) := by
    rw [Real.rpow_add hr]; ring
  rw [hexp]
  congr 2; ring

/-- Bochner change of variables under positive dilation $h \mapsto r \cdot h$ against
`isotropicStableLevyMeasure d α c`. -/
theorem integral_smul_isotropicStableLevyMeasure (d : ℕ) (α c : ℝ) {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ h, g (r • h) ∂isotropicStableLevyMeasure d α c =
      r ^ α * ∫ w, g w ∂isotropicStableLevyMeasure d α c := by
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hchg := φ.measurableEmbedding.integral_map (μ := isotropicStableLevyMeasure d α c) g
  rw [show (fun x ↦ g (φ x)) = (fun h ↦ g (r • h)) from rfl] at hchg
  rw [← hchg, show (isotropicStableLevyMeasure d α c).map φ =
      (isotropicStableLevyMeasure d α c).map (fun h ↦ r • h) from rfl,
    map_smul_isotropicStableLevyMeasure d α c hr, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr α).le]

/-- Set dilation scaling $\nu(a \cdot B) = a^{-\alpha}\,\nu(B)$ for $a > 0$ and any subset
$B \subseteq \mathbb{R}^d$. -/
theorem isotropicStableLevyMeasure_smul_set (d : ℕ) (α c : ℝ) {a : ℝ} (ha : 0 < a)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    isotropicStableLevyMeasure d α c (a • B) =
      ENNReal.ofReal (a ^ (-α)) * isotropicStableLevyMeasure d α c B := by
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hmap : (isotropicStableLevyMeasure d α c).map φ =
      ENNReal.ofReal (a ^ (-α)) • isotropicStableLevyMeasure d α c := by
    rw [show (isotropicStableLevyMeasure d α c).map φ =
        (isotropicStableLevyMeasure d α c).map (fun h ↦ a⁻¹ • h) from rfl,
      map_smul_isotropicStableLevyMeasure d α c (inv_pos.mpr ha),
      Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  have happ := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ B) hmap
  rw [φ.measurableEmbedding.map_apply, smul_apply, smul_eq_mul] at happ
  have hpre : φ ⁻¹' B = a • B := by
    ext z; simp [φ, Homeomorph.smulOfNeZero_apply, mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  rwa [hpre] at happ

end IsotropicStableLevyMeasure

/-! ### Exact radial moments, tail mass, and sharp Lévy-measure characterization -/

section RadialMomentsAndLevyCharacterization

private lemma isotropicStableLevyMeasure_sphere_zero (d : ℕ) (α c R : ℝ) :
    isotropicStableLevyMeasure d α c (Metric.sphere 0 R) = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  rcases lt_trichotomy R 0 with hR | rfl | _hR
  · simp [Metric.sphere_eq_empty_of_neg hR]
  · simp
  · have := nontrivial_euclideanSpace_of_one_le hd
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.sphere 0 R) = 0 := by
      have hae := (volume : Measure (EuclideanSpace ℝ (Fin d))).addHaar_closedBall_ae_eq_ball 0 R
      rw [← Metric.closedBall_sdiff_ball]
      exact (ae_eq_set.mp hae).1
    rw [isotropicStableLevyMeasure_def, withDensity_apply _ isClosed_sphere.measurableSet]
    have h0 : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict {0}ᶜ).restrict
        (Metric.sphere 0 R) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol) bot_le
    rw [h0, lintegral_zero_measure]

/-- Closed and open balls of the same radius carry identical restrictions of
`isotropicStableLevyMeasure d α c` because every sphere has measure zero. -/
theorem isotropicStableLevyMeasure_restrict_closedBall (d : ℕ) (α c R : ℝ) :
    (isotropicStableLevyMeasure d α c).restrict (Metric.closedBall 0 R) =
      (isotropicStableLevyMeasure d α c).restrict (Metric.ball 0 R) := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  have hempty : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R \ Metric.closedBall 0 R = ∅ :=
    sdiff_eq_empty.mpr Metric.ball_subset_closedBall
  rw [Metric.closedBall_sdiff_ball, hempty]
  exact ⟨isotropicStableLevyMeasure_sphere_zero d α c R, measure_empty⟩

/-- Complements of open and closed balls of the same radius carry identical restrictions of
`isotropicStableLevyMeasure d α c`. -/
theorem isotropicStableLevyMeasure_restrict_compl_ball (d : ℕ) (α c R : ℝ) :
    (isotropicStableLevyMeasure d α c).restrict (Metric.ball 0 R)ᶜ =
      (isotropicStableLevyMeasure d α c).restrict (Metric.closedBall 0 R)ᶜ := by
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  have h1 : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ \ (Metric.closedBall 0 R)ᶜ =
      Metric.sphere 0 R := by
    ext x
    simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_ball, Metric.mem_closedBall,
      Metric.mem_sphere, not_lt, not_le]
    exact ⟨fun ⟨hge, hle⟩ ↦ le_antisymm hle hge, fun h ↦ ⟨h.ge, h.le⟩⟩
  have h2 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ \ (Metric.ball 0 R)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball,
      not_le, not_lt, mem_empty_iff_false, iff_false, not_and]
    exact fun hgt ↦ hgt.le
  rw [h1, h2]
  exact ⟨isotropicStableLevyMeasure_sphere_zero d α c R, measure_empty⟩

private lemma integrableOn_isotropicStableLevyMeasure_iff {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hc : 0 < c) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} :
    IntegrableOn g S (isotropicStableLevyMeasure d α c) ↔
      IntegrableOn (fun z ↦ ‖z‖ ^ (-(d : ℝ) - α) * g z) S volume := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [IntegrableOn, IntegrableOn, isotropicStableLevyMeasure_def, restrict_withDensity hS,
    integrable_withDensity_iff ((measurable_isotropicDensity d α c).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_comm hS, MeasureTheory.restrict_compl_singleton]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
      g z * (ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α))).toReal)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict S]
      fun z ↦ c * (‖z‖ ^ (-(d : ℝ) - α) * g z) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hd_nonneg : 0 ≤ c * ‖z‖ ^ (-(d : ℝ) - α) := by positivity
    rw [ENNReal.toReal_ofReal hd_nonneg]; ring
  rw [integrable_congr hae]
  exact ⟨fun h ↦ by simpa [← mul_assoc, inv_mul_cancel₀ hc.ne'] using h.const_mul c⁻¹,
    fun h ↦ h.const_mul c⟩

private lemma setIntegral_isotropicStableLevyMeasure {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hc : 0 ≤ c) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z in S, g z ∂isotropicStableLevyMeasure d α c =
      c * ∫ z in S, ‖z‖ ^ (-(d : ℝ) - α) * g z ∂volume := by
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [isotropicStableLevyMeasure_def, restrict_withDensity hS,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_isotropicDensity d α c).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    Measure.restrict_comm hS, MeasureTheory.restrict_compl_singleton]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (c * ‖z‖ ^ (-(d : ℝ) - α))).toReal • g z)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict S]
      fun z ↦ c * (‖z‖ ^ (-(d : ℝ) - α) * g z) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hd_nonneg : 0 ≤ c * ‖z‖ ^ (-(d : ℝ) - α) :=
      mul_nonneg hc (Real.rpow_nonneg hpos.le _)
    rw [ENNReal.toReal_ofReal hd_nonneg, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul]

/-- Small-jump radial moment integrability: $h \mapsto \|h\|^q$ is integrable on $B(0, R)$ under
`isotropicStableLevyMeasure d α c` whenever $\alpha < q$. -/
theorem integrableOn_norm_rpow_ball_isotropicStableLevyMeasure (d : ℕ) {α : ℝ} (c : ℝ)
    {q : ℝ} (hq : α < q) (R : ℝ) :
    IntegrableOn (fun h ↦ ‖h‖ ^ q) (Metric.ball 0 R) (isotropicStableLevyMeasure d α c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [IntegrableOn]
  rcases le_or_gt c 0 with hc | hc
  · simp [IntegrableOn, isotropicStableLevyMeasure_of_nonpos_const hc]
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [integrableOn_isotropicStableLevyMeasure_iff hd hc measurableSet_ball]
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -(d : ℝ) - α + q := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine (TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs (R := R)).congr ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
  exact Real.rpow_add (norm_pos_iff.mpr hz0) _ _

/-- Small-jump radial moment integrability on the closed ball $\overline{B}(0, R)$ when
$\alpha < q$. -/
theorem integrableOn_norm_rpow_closedBall_isotropicStableLevyMeasure (d : ℕ) {α : ℝ} (c : ℝ)
    {q : ℝ} (hq : α < q) (R : ℝ) :
    IntegrableOn (fun h ↦ ‖h‖ ^ q) (Metric.closedBall 0 R)
      (isotropicStableLevyMeasure d α c) := by
  rw [IntegrableOn, isotropicStableLevyMeasure_restrict_closedBall]
  exact integrableOn_norm_rpow_ball_isotropicStableLevyMeasure d c hq R

/-- Exact small-jump radial moment formula on $B(0, R)$: for $c \ge 0$, $\alpha < q$, and $R \ge 0$,
$\int_{B(0, R)} \|h\|^q\,\mathrm{d}\nu = c\,|\mathbb{S}^{d-1}|\,R^{q-\alpha}/(q-\alpha)$. -/
theorem integral_norm_rpow_ball_isotropicStableLevyMeasure (d : ℕ) {α c : ℝ} (hc : 0 ≤ c)
    {q R : ℝ} (hq : α < q) (hR : 0 ≤ R) :
    ∫ h in Metric.ball 0 R, ‖h‖ ^ q ∂isotropicStableLevyMeasure d α c =
      c * sphereSurfaceArea d * R ^ (q - α) / (q - α) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [setIntegral_isotropicStableLevyMeasure hd hc measurableSet_ball]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α) * ‖z‖ ^ q)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball 0 R)]
      fun z ↦ ‖z‖ ^ (-(d : ℝ) - α + q) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
    exact (Real.rpow_add (norm_pos_iff.mpr hz0) _ _).symm
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -(d : ℝ) - α + q := by
    rw [finrank_euclideanSpace_fin]; linarith
  rw [integral_congr_ae hae, TauCeti.integral_norm_rpow_ball hs hR, finrank_euclideanSpace_fin,
    ← sphereSurfaceArea_eq_mul_ball]
  have hexp : (d : ℝ) + (-(d : ℝ) - α + q) = q - α := by ring
  rw [hexp]; ring

/-- Exact small-jump radial moment formula on $\overline{B}(0, R)$ for $c \ge 0$, $\alpha < q$,
and $R \ge 0$. -/
theorem integral_norm_rpow_closedBall_isotropicStableLevyMeasure (d : ℕ) {α c : ℝ} (hc : 0 ≤ c)
    {q R : ℝ} (hq : α < q) (hR : 0 ≤ R) :
    ∫ h in Metric.closedBall 0 R, ‖h‖ ^ q ∂isotropicStableLevyMeasure d α c =
      c * sphereSurfaceArea d * R ^ (q - α) / (q - α) := by
  rw [isotropicStableLevyMeasure_restrict_closedBall]
  exact integral_norm_rpow_ball_isotropicStableLevyMeasure d hc hq hR

/-- Large-jump radial moment integrability: $h \mapsto \|h\|^q$ is integrable on
$\overline{B}(0, R)^c$ under `isotropicStableLevyMeasure d α c` whenever $q < \alpha$ and
$R > 0$. -/
theorem integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure (d : ℕ) {α : ℝ}
    (c : ℝ) {q R : ℝ} (hq : q < α) (hR : 0 < R) :
    IntegrableOn (fun h ↦ ‖h‖ ^ q) (Metric.closedBall 0 R)ᶜ
      (isotropicStableLevyMeasure d α c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [IntegrableOn]
  rcases le_or_gt c 0 with hc | hc
  · simp [IntegrableOn, isotropicStableLevyMeasure_of_nonpos_const hc]
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [integrableOn_isotropicStableLevyMeasure_iff hd hc isClosed_closedBall.measurableSet.compl]
  have hs : -(d : ℝ) - α + q < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hR).mpr hs).congr ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
  exact Real.rpow_add (norm_pos_iff.mpr hz0) _ _

/-- Large-jump radial moment integrability on $B(0, R)^c$ whenever $q < \alpha$ and $R > 0$. -/
theorem integrableOn_norm_rpow_compl_ball_isotropicStableLevyMeasure (d : ℕ) {α : ℝ} (c : ℝ)
    {q R : ℝ} (hq : q < α) (hR : 0 < R) :
    IntegrableOn (fun h ↦ ‖h‖ ^ q) (Metric.ball 0 R)ᶜ
      (isotropicStableLevyMeasure d α c) := by
  rw [IntegrableOn, isotropicStableLevyMeasure_restrict_compl_ball]
  exact integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hq hR

private lemma integral_norm_rpow_compl_closedBall_volume {d : ℕ} (hd : 1 ≤ d) {s R : ℝ}
    (hs : s < -(d : ℝ)) (hR : 0 < R) :
    ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s ∂volume =
      sphereSurfaceArea d * R ^ ((d : ℝ) + s) / (-(d : ℝ) - s) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ s)
  have hind : ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s ∂volume =
      ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ ∂volume := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [f, Set.indicator, Metric.mem_closedBall])
  rw [hind, integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sphereSurfaceArea_eq_mul_ball]
  have heq : EqOn (fun y : ℝ ↦ y ^ (d - 1) • f y)
      ((Ioi R).indicator fun y ↦ y ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases hyR : R < y
    · have hym : y ∈ Ioi R := hyR
      simp only [f, indicator_of_mem hym, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hy0]
    · simp [f, hyR]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hR.le), integral_Ioi_rpow_of_lt (by linarith) hR]
  have hexp : (d : ℝ) - 1 + s + 1 = (d : ℝ) + s := by ring
  rw [hexp]
  have hden : (d : ℝ) + s ≠ 0 := by linarith
  have hden' : -(d : ℝ) - s ≠ 0 := by linarith
  field_simp [hden, hden']; ring

/-- Exact large-jump radial moment formula on $\overline{B}(0, R)^c$: for $c \ge 0$, $q < \alpha$,
and $R > 0$,
$\int_{\overline{B}(0, R)^c} \|h\|^q\,\mathrm{d}\nu =
c\,|\mathbb{S}^{d-1}|\,R^{q-\alpha}/(\alpha - q)$. -/
theorem integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure (d : ℕ) {α c : ℝ}
    (hc : 0 ≤ c) {q R : ℝ} (hq : q < α) (hR : 0 < R) :
    ∫ h in (Metric.closedBall 0 R)ᶜ, ‖h‖ ^ q ∂isotropicStableLevyMeasure d α c =
      c * sphereSurfaceArea d * R ^ (q - α) / (α - q) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have := nontrivial_euclideanSpace_of_one_le hd
  rw [setIntegral_isotropicStableLevyMeasure hd hc isClosed_closedBall.measurableSet.compl]
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α) * ‖z‖ ^ q)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.closedBall 0 R)ᶜ]
      fun z ↦ ‖z‖ ^ (-(d : ℝ) - α + q) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
    exact (Real.rpow_add (norm_pos_iff.mpr hz0) _ _).symm
  rw [integral_congr_ae hae, integral_norm_rpow_compl_closedBall_volume hd (by linarith) hR]
  have hexp : (d : ℝ) + (-(d : ℝ) - α + q) = q - α := by ring
  have hden : -(d : ℝ) - (-(d : ℝ) - α + q) = α - q := by ring
  rw [hexp, hden]; ring

/-- Exact large-jump radial moment formula on $B(0, R)^c$ for $c \ge 0$, $q < \alpha$, and
$R > 0$. -/
theorem integral_norm_rpow_compl_ball_isotropicStableLevyMeasure (d : ℕ) {α c : ℝ}
    (hc : 0 ≤ c) {q R : ℝ} (hq : q < α) (hR : 0 < R) :
    ∫ h in (Metric.ball 0 R)ᶜ, ‖h‖ ^ q ∂isotropicStableLevyMeasure d α c =
      c * sphereSurfaceArea d * R ^ (q - α) / (α - q) := by
  rw [isotropicStableLevyMeasure_restrict_compl_ball]
  exact integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hq hR

/-- Finiteness of the exterior tail mass $\nu(\overline{B}(0, R)^c) < \infty$ for $\alpha > 0$ and
$R > 0$. -/
theorem isotropicStableLevyMeasure_compl_closedBall_lt_top (d : ℕ) {α : ℝ} (c : ℝ) {R : ℝ}
    (hα : 0 < α) (hR : 0 < R) :
    isotropicStableLevyMeasure d α c (Metric.closedBall 0 R)ᶜ < ⊤ := by
  have hint := integrableOn_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d c hα hR
  simpa [HasFiniteIntegral] using hint.2

/-- Finiteness of the exterior tail mass $\nu(B(0, R)^c) < \infty$ for $\alpha > 0$ and
$R > 0$. -/
theorem isotropicStableLevyMeasure_compl_ball_lt_top (d : ℕ) {α : ℝ} (c : ℝ) {R : ℝ}
    (hα : 0 < α) (hR : 0 < R) :
    isotropicStableLevyMeasure d α c (Metric.ball 0 R)ᶜ < ⊤ := by
  have hrest := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ)
    (isotropicStableLevyMeasure_restrict_compl_ball d α c R)
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hrest
  rw [hrest]
  exact isotropicStableLevyMeasure_compl_closedBall_lt_top d c hα hR

/-- Exact real exterior tail mass formula:
$\nu.\mathrm{real}(\overline{B}(0, R)^c) = c\,|\mathbb{S}^{d-1}|\,R^{-\alpha}/\alpha$ for
$c \ge 0$, $\alpha > 0$, and $R > 0$. -/
theorem isotropicStableLevyMeasure_real_compl_closedBall (d : ℕ) {α c : ℝ} (hc : 0 ≤ c)
    {R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (isotropicStableLevyMeasure d α c).real (Metric.closedBall 0 R)ᶜ =
      c * sphereSurfaceArea d * R ^ (-α) / α := by
  simpa [Real.rpow_zero, zero_sub, sub_zero] using
    integral_norm_rpow_compl_closedBall_isotropicStableLevyMeasure d hc hα hR

/-- Exact real exterior tail mass formula on $B(0, R)^c$ for $c \ge 0$, $\alpha > 0$, and
$R > 0$. -/
theorem isotropicStableLevyMeasure_real_compl_ball (d : ℕ) {α c : ℝ} (hc : 0 ≤ c)
    {R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (isotropicStableLevyMeasure d α c).real (Metric.ball 0 R)ᶜ =
      c * sphereSurfaceArea d * R ^ (-α) / α := by
  have hrest := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.real Set.univ)
    (isotropicStableLevyMeasure_restrict_compl_ball d α c R)
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ] at hrest
  rw [hrest]
  exact isotropicStableLevyMeasure_real_compl_closedBall d hc hα hR

/-- For every dimension $d \in \mathbb{N}$, constant $c \in \mathbb{R}$, and stability index
$0 < \alpha < 2$, `isotropicStableLevyMeasure d α c` is a Lévy measure on $\mathbb{R}^d$. -/
theorem isLevyMeasure_isotropicStableLevyMeasure (d : ℕ) {α : ℝ} (c : ℝ)
    (hα0 : 0 < α) (hα2 : α < 2) :
    IsLevyMeasure (isotropicStableLevyMeasure d α c) := by
  refine ⟨isotropicStableLevyMeasure_singleton_zero d α c, ?_⟩
  have hsplit : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.ball 0 1 ∪ (Metric.ball 0 1)ᶜ := (union_compl_self _).symm
  rw [← setLIntegral_univ, hsplit]
  refine (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hint := integrableOn_norm_rpow_ball_isotropicStableLevyMeasure d c hα2 1
    refine (lintegral_mono fun x ↦ ?_).trans_lt hint.2
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) 2), Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · calc
      ∫⁻ x in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
          ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂isotropicStableLevyMeasure d α c
        ≤ ∫⁻ _ in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
            (1 : ℝ≥0∞) ∂isotropicStableLevyMeasure d α c :=
          lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = isotropicStableLevyMeasure d α c (Metric.ball 0 1)ᶜ := by simp
      _ < ⊤ := isotropicStableLevyMeasure_compl_ball_lt_top d c hα0 zero_lt_one

/-- Sharpness at the upper threshold $\alpha \ge 2$: for $d \ge 1$ and $c > 0$,
`isotropicStableLevyMeasure d α c` fails to integrate $\|z\|^2$ near $0$ and is not a Lévy
measure. -/
theorem not_isLevyMeasure_isotropicStableLevyMeasure_of_two_le {d : ℕ} (hd : 1 ≤ d)
    {α c : ℝ} (hα : 2 ≤ α) (hc : 0 < c) :
    ¬ IsLevyMeasure (isotropicStableLevyMeasure d α c) := by
  intro hL
  have := nontrivial_euclideanSpace_of_one_le hd
  have hint_sq : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (Metric.ball 0 1) (isotropicStableLevyMeasure d α c) :=
    hL.integrable_min_one_norm_sq.integrableOn.congr_fun (fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      exact min_eq_right (by nlinarith [norm_nonneg z])) measurableSet_ball
  rw [integrableOn_isotropicStableLevyMeasure_iff hd hc measurableSet_ball] at hint_sq
  have hae : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α) * ‖z‖ ^ 2)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (Metric.ball 0 1)]
      fun z ↦ ‖z‖ ^ (-(d : ℝ) - α + 2) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with z hz0
    rw [← Real.rpow_two, ← Real.rpow_add (norm_pos_iff.mpr hz0)]
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) zero_lt_one).mp
    (hint_sq.congr hae)
  rw [finrank_euclideanSpace_fin] at hlt
  linarith

/-- Sharpness at the lower threshold $\alpha \le 0$: for $d \ge 1$ and $c > 0$,
`isotropicStableLevyMeasure d α c` assigns infinite mass to $\overline{B}(0, 1)^c$ and is not a
Lévy measure. -/
theorem not_isLevyMeasure_isotropicStableLevyMeasure_of_nonpos {d : ℕ} (hd : 1 ≤ d)
    {α c : ℝ} (hα : α ≤ 0) (hc : 0 < c) :
    ¬ IsLevyMeasure (isotropicStableLevyMeasure d α c) := by
  intro hL
  have := nontrivial_euclideanSpace_of_one_le hd
  have hm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ :=
    isClosed_closedBall.measurableSet.compl
  have hint_one : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (Metric.closedBall 0 1)ᶜ (isotropicStableLevyMeasure d α c) :=
    hL.integrable_min_one_norm_sq.integrableOn.congr_fun (fun z hz ↦ by
      have hz1 : 1 < ‖z‖ := not_le.mp (by simpa [Metric.mem_closedBall] using hz)
      exact min_eq_left (by nlinarith)) hm
  rw [integrableOn_isotropicStableLevyMeasure_iff hd hc hm] at hint_one
  have hrpow : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (-(d : ℝ) - α))
      (Metric.closedBall 0 1)ᶜ volume := by simpa only [mul_one] using hint_one
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) zero_lt_one
    ).mp hrpow
  rw [finrank_euclideanSpace_fin] at hlt
  linarith

end RadialMomentsAndLevyCharacterization

/-! ### Pure-jump symmetric Lévy triplets, cosine exponents, and $\alpha$-homogeneity -/

section SymmetricCosineExponent

variable {d : ℕ}

/-- The pure-jump centered Lévy triplet $(0, 0, \nu)$ associated with a Lévy measure $\nu$ on
$\mathbb{R}^d$. -/
def pureJumpLevyTriplet (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsLevyMeasure ν) :
    LevyTriplet d :=
  ⟨0, 0, Matrix.PosSemidef.zero, ν, hν⟩

/-- Defining equation for `PaperLib.ProbabilityTheory.pureJumpLevyTriplet`. -/
theorem pureJumpLevyTriplet_def (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsLevyMeasure ν) :
    pureJumpLevyTriplet ν hν = ⟨0, 0, Matrix.PosSemidef.zero, ν, hν⟩ := by rfl

@[simp, grind =]
theorem pureJumpLevyTriplet_drift (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsLevyMeasure ν) :
    (pureJumpLevyTriplet ν hν).drift = 0 := by rfl

@[simp, grind =]
theorem pureJumpLevyTriplet_cov (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν : IsLevyMeasure ν) :
    (pureJumpLevyTriplet ν hν).cov = 0 := by rfl

@[simp, grind =]
theorem pureJumpLevyTriplet_levyMeasure (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hν : IsLevyMeasure ν) :
    (pureJumpLevyTriplet ν hν).levyMeasure = ν := by rfl

/-- The symmetric cosine jump exponent
$\int_{\mathbb{R}^d} (\cos \langle \xi, z \rangle - 1)\,\mathrm{d}\nu(z)$ of a measure $\nu$ on
$\mathbb{R}^d$. -/
def symmetricCosineExponent (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, (Real.cos ⟪ξ, z⟫_ℝ - 1) ∂ν

/-- Defining equation for `PaperLib.ProbabilityTheory.symmetricCosineExponent`. -/
theorem symmetricCosineExponent_def (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent ν ξ = ∫ z, (Real.cos ⟪ξ, z⟫_ℝ - 1) ∂ν := by rfl

@[simp, grind =]
theorem symmetricCosineExponent_zero_right (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    symmetricCosineExponent ν 0 = 0 := by
  simp [symmetricCosineExponent_def]

@[simp, grind =]
theorem symmetricCosineExponent_zero_measure (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent (0 : Measure (EuclideanSpace ℝ (Fin d))) ξ = 0 := by
  simp [symmetricCosineExponent_def]

@[simp, grind =]
theorem symmetricCosineExponent_neg_right (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent ν (-ξ) = symmetricCosineExponent ν ξ := by
  simp [symmetricCosineExponent_def, inner_neg_left, Real.cos_neg]

/-- The symmetric cosine exponent is nonpositive everywhere. -/
theorem symmetricCosineExponent_nonpos (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent ν ξ ≤ 0 :=
  integral_nonpos fun z ↦ sub_nonpos.mpr (Real.cos_le_one ⟪ξ, z⟫_ℝ)

private lemma one_sub_cos_eq_two_sin_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul' (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma one_sub_cos_le_min (θ : ℝ) :
    1 - Real.cos θ ≤ min (θ ^ 2 / 2) 2 := by
  refine le_min ?_ (by linarith [Real.neg_one_le_cos θ])
  rw [one_sub_cos_eq_two_sin_sq]
  have hsin := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
  rw [sq_abs, sq_abs] at hsin
  linarith

private lemma norm_cos_sub_one_inner_le (ξ z : EuclideanSpace ℝ (Fin d)) :
    ‖Real.cos ⟪ξ, z⟫_ℝ - 1‖ ≤ (2 + ‖ξ‖ ^ 2 / 2) * min (1 : ℝ) (‖z‖ ^ 2) := by
  have hnonneg : 0 ≤ 1 - Real.cos ⟪ξ, z⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnonneg]
  have hmin := one_sub_cos_le_min ⟪ξ, z⟫_ℝ
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hcs : ⟪ξ, z⟫_ℝ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [← sq_abs ⟪ξ, z⟫_ℝ, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ z) 2
    have h1 : 1 - Real.cos ⟪ξ, z⟫_ℝ ≤ ⟪ξ, z⟫_ℝ ^ 2 / 2 := hmin.trans (min_le_left _ _)
    nlinarith [sq_nonneg ‖z‖]
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    have h2 : 1 - Real.cos ⟪ξ, z⟫_ℝ ≤ 2 := hmin.trans (min_le_right _ _)
    nlinarith [sq_nonneg ‖ξ‖]

/-- For every Lévy measure $\nu$ on $\mathbb{R}^d$ and frequency $\xi \in \mathbb{R}^d$, the
function $z \mapsto \cos \langle \xi, z \rangle - 1$ is $\nu$-integrable. -/
theorem integrable_cos_sub_one_of_isLevyMeasure {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ Real.cos ⟪ξ, z⟫_ℝ - 1) ν := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪ξ, z⟫_ℝ - 1) :=
    (Real.continuous_cos.comp (continuous_const.inner continuous_id)).sub continuous_const
  exact (hν.integrable_min_one_norm_sq.const_mul (2 + ‖ξ‖ ^ 2 / 2)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ norm_cos_sub_one_inner_le ξ z)

/-- Quadratic-plus-constant growth bound on the symmetric cosine exponent of a Lévy measure. -/
theorem abs_symmetricCosineExponent_le {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (ξ : EuclideanSpace ℝ (Fin d)) :
    |symmetricCosineExponent ν ξ| ≤
      (2 + ‖ξ‖ ^ 2 / 2) * ∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂ν := by
  rw [symmetricCosineExponent_def, ← Real.norm_eq_abs]
  calc
    ‖∫ z, (Real.cos ⟪ξ, z⟫_ℝ - 1) ∂ν‖
        ≤ ∫ z, ‖Real.cos ⟪ξ, z⟫_ℝ - 1‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (2 + ‖ξ‖ ^ 2 / 2) * min (1 : ℝ) (‖z‖ ^ 2) ∂ν :=
        integral_mono (integrable_cos_sub_one_of_isLevyMeasure hν ξ).norm
          (hν.integrable_min_one_norm_sq.const_mul _) (fun z ↦ norm_cos_sub_one_inner_le ξ z)
    _ = (2 + ‖ξ‖ ^ 2 / 2) * ∫ z, min (1 : ℝ) (‖z‖ ^ 2) ∂ν := integral_const_mul _ _

/-- Continuity of `symmetricCosineExponent ν` for every Lévy measure $\nu$. -/
@[fun_prop]
theorem continuous_symmetricCosineExponent {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) :
    Continuous (symmetricCosineExponent ν) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  set R : ℝ := ‖ξ₀‖ + 1
  set C : ℝ := 2 + R ^ 2 / 2
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun z ↦ C * min (1 : ℝ) (‖z‖ ^ 2))
    (Eventually.of_forall fun ξ ↦
      (integrable_cos_sub_one_of_isLevyMeasure hν ξ).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds ξ₀ zero_lt_one) fun ξ hξ ↦
      ae_of_all _ fun z ↦ (norm_cos_sub_one_inner_le ξ z).trans <| by
        have hdist : ‖ξ - ξ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hξ
        have hξR : ‖ξ‖ ≤ R := by linarith [norm_sub_norm_le ξ ξ₀]
        have hsq : ‖ξ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξR 2
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (le_min zero_le_one (sq_nonneg _)))
    (hν.integrable_min_one_norm_sq.const_mul C)
    (ae_of_all _ fun z ↦ Continuous.continuousAt <|
      (Real.continuous_cos.comp (continuous_id.inner continuous_const)).sub continuous_const)

/-- For a reflection-symmetric Lévy measure $\nu$, the Lévy–Khintchine exponent of
`pureJumpLevyTriplet ν hν` equals `(symmetricCosineExponent ν ξ : ℂ)`. -/
theorem levyKhintchineExponent_pureJumpLevyTriplet_eq {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (hsymm : ν.map Neg.neg = ν) (ξ : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (pureJumpLevyTriplet ν hν) ξ =
      (symmetricCosineExponent ν ξ : ℂ) := by
  rw [levyKhintchineExponent_def]
  simp only [pureJumpLevyTriplet_drift, pureJumpLevyTriplet_cov, pureJumpLevyTriplet_levyMeasure,
    inner_zero_left, Complex.ofReal_zero, zero_mul, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
    sub_zero, zero_add]
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.neg _
  have hk : Integrable (levyKhintchineKernel ξ) ν := integrable_levyKhintchineKernel hν ξ
  have hk_neg : Integrable (fun z ↦ levyKhintchineKernel ξ (-z)) ν := by
    have h1 : Integrable (levyKhintchineKernel ξ) (ν.map e) := by simpa [e, hsymm] using hk
    exact e.measurableEmbedding.integrable_map_iff.mp h1
  have hint_neg : ∫ z, levyKhintchineKernel ξ (-z) ∂ν = ∫ z, levyKhintchineKernel ξ z ∂ν := by
    simpa [e, hsymm] using
      (e.measurableEmbedding.integral_map (μ := ν) (levyKhintchineKernel ξ)).symm
  have havg : ∫ z, levyKhintchineKernel ξ z ∂ν =
      ∫ z, (1 / 2 : ℂ) * (levyKhintchineKernel ξ z + levyKhintchineKernel ξ (-z)) ∂ν := by
    rw [integral_const_mul, integral_add hk hk_neg, hint_neg]; ring
  rw [havg]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℂ) * (levyKhintchineKernel ξ z + levyKhintchineKernel ξ (-z)) =
        ((Real.cos ⟪ξ, z⟫_ℝ - 1 : ℝ) : ℂ) := fun z ↦ by
    have hexp : Complex.exp ((⟪ξ, z⟫_ℝ : ℂ) * Complex.I) +
        Complex.exp (((-⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos ⟪ξ, z⟫_ℝ : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [levyKhintchineKernel_def, levyKhintchineKernel_def, inner_neg_left, norm_neg,
      real_inner_comm ξ z]
    have hsum : (1 / 2 : ℂ) *
        ((Complex.exp ((⟪ξ, z⟫_ℝ : ℂ) * Complex.I) - 1 -
          (((⟪ξ, z⟫_ℝ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)) +
         (Complex.exp (((-⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I) - 1 -
          (((-⟪ξ, z⟫_ℝ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I))) =
        (1 / 2 : ℂ) * (Complex.exp ((⟪ξ, z⟫_ℝ : ℂ) * Complex.I) +
          Complex.exp (((-⟪ξ, z⟫_ℝ : ℝ) : ℂ) * Complex.I)) - 1 := by
      push_cast; ring
    rw [hsum, hexp]; push_cast; ring
  rw [integral_congr_ae (ae_of_all _ hpt), integral_complex_ofReal, symmetricCosineExponent_def]

/-- Householder linear isometry sending $u$ to $v$ whenever $\|u\| = \|v\|$. -/
private lemma exists_linearIsometryEquiv_apply_eq (u v : EuclideanSpace ℝ (Fin d))
    (hnorm : ‖u‖ = ‖v‖) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), U u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ _, huv⟩
  · set w : EuclideanSpace ℝ (Fin d) := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) • (innerSL ℝ w).toLinearMap).smulRight w
    have hL_apply : ∀ x, L x = x - ((2 / ‖w‖ ^ 2) * ⟪w, x⟫_ℝ) • w := fun x ↦ by
      simp [L, LinearMap.smulRight_apply]
    have hL_norm : ∀ x, ‖L x‖ = ‖x‖ := fun x ↦ by
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hL_apply, norm_sub_sq_real, real_inner_smul_right, real_inner_comm x w,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        field_simp [hw_sq]; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hL_inv : Function.Involutive L := fun x ↦ by
      have hinner : ⟪w, L x⟫_ℝ = -⟪w, x⟫_ℝ := by
        rw [hL_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hw_sq]; ring
      rw [hL_apply (L x), hinner, hL_apply x, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    refine ⟨{ toLinearEquiv := hL_inv.toPerm.toLinearEquiv ⟨L.map_add, L.map_smul⟩
              norm_map' := hL_norm }, ?_⟩
    change L u = v
    have hwu : (2 / ‖w‖ ^ 2) * ⟪w, u⟫_ℝ = 1 := by
      have hsub := norm_sub_sq_real u v
      have hinner_wu : 2 * ⟪w, u⟫_ℝ = ‖w‖ ^ 2 := by
        dsimp only [w] at hsub ⊢
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u v]
        linarith [sq_nonneg ‖u‖, congrArg (· ^ 2) hnorm]
      field_simp [hw_sq]; linarith
    rw [hL_apply, hwu, one_smul]
    dsimp only [w]; abel

/-- Orthogonal invariance of `symmetricCosineExponent (isotropicStableLevyMeasure d α c)` under any
linear isometric equivalence of $\mathbb{R}^d$. -/
theorem symmetricCosineExponent_isotropicStableLevyMeasure_apply_linearIsometryEquiv
    (d : ℕ) (α c : ℝ) (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent (isotropicStableLevyMeasure d α c) (U ξ) =
      symmetricCosineExponent (isotropicStableLevyMeasure d α c) ξ := by
  rw [symmetricCosineExponent_def, symmetricCosineExponent_def]
  have hinner : ∀ z, ⟪U ξ, z⟫_ℝ = ⟪ξ, U.symm z⟫_ℝ := fun z ↦ by
    conv_lhs => rw [← U.apply_symm_apply z, U.inner_map_map]
  simp_rw [hinner]
  have hchg := U.symm.toHomeomorph.measurableEmbedding.integral_map
    (μ := isotropicStableLevyMeasure d α c) (fun w ↦ Real.cos ⟪ξ, w⟫_ℝ - 1)
  have hmap_eq : (isotropicStableLevyMeasure d α c).map U.symm.toHomeomorph =
      isotropicStableLevyMeasure d α c :=
    map_linearIsometryEquiv_isotropicStableLevyMeasure d α c U.symm
  rw [hmap_eq] at hchg
  exact hchg.symm

/-- The positive radial constant $\gamma_{d,\alpha,c}$ in the isotropic $\alpha$-stable cosine
exponent identity
$\int (\cos \langle \xi, z \rangle - 1)\,\mathrm{d}\nu(z) =
-\gamma_{d,\alpha,c}\,\|\xi\|^\alpha$. -/
def isotropicCosineConst (d : ℕ) (α c : ℝ) : ℝ :=
  if hd : 1 ≤ d then
    -symmetricCosineExponent (isotropicStableLevyMeasure d α c)
      (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
  else 0

/-- Defining equation for `PaperLib.ProbabilityTheory.isotropicCosineConst`. -/
theorem isotropicCosineConst_def (d : ℕ) (α c : ℝ) :
    isotropicCosineConst d α c =
      if hd : 1 ≤ d then
        -symmetricCosineExponent (isotropicStableLevyMeasure d α c)
          (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
      else 0 := by rfl

@[simp, grind =]
theorem isotropicCosineConst_dim_zero (α c : ℝ) :
    isotropicCosineConst 0 α c = 0 := by
  simp [isotropicCosineConst_def]

/-- Nonnegativity of `isotropicCosineConst d α c`. -/
theorem isotropicCosineConst_nonneg (d : ℕ) (α c : ℝ) :
    0 ≤ isotropicCosineConst d α c := by
  rw [isotropicCosineConst_def]
  split_ifs
  · exact neg_nonneg.mpr (symmetricCosineExponent_nonpos _ _)
  · exact le_rfl

/-- Strict positivity of `isotropicCosineConst d α c` for $d \ge 1$, $0 < \alpha < 2$, and
$c > 0$. -/
theorem isotropicCosineConst_pos {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hc : 0 < c) :
    0 < isotropicCosineConst d α c := by
  simp only [isotropicCosineConst_def, hd, ↓reduceDIte]
  rw [symmetricCosineExponent_def, ← integral_neg]
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := isotropicStableLevyMeasure d α c
  have hν : IsLevyMeasure ν := isLevyMeasure_isotropicStableLevyMeasure d c hα0 hα2
  have hint : Integrable (fun z ↦ -(Real.cos ⟪e₀, z⟫_ℝ - 1)) ν :=
    (integrable_cos_sub_one_of_isLevyMeasure hν e₀).neg
  have hnn : 0 ≤ᵐ[ν] fun z : EuclideanSpace ℝ (Fin d) ↦ -(Real.cos ⟪e₀, z⟫_ℝ - 1) :=
    Eventually.of_forall fun z ↦ by
      change (0 : ℝ) ≤ -(Real.cos ⟪e₀, z⟫_ℝ - 1)
      linarith [Real.cos_le_one ⟪e₀, z⟫_ℝ]
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hball_sub : Metric.ball e₀ (1 / 2) ⊆
      Function.support (fun z : EuclideanSpace ℝ (Fin d) ↦ -(Real.cos ⟪e₀, z⟫_ℝ - 1)) := by
    intro z hz
    rw [Function.mem_support, ne_eq, neg_eq_zero, sub_eq_zero]
    have hdist : ‖z - e₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hdiff : |⟪e₀, z⟫_ℝ - 1| < 1 / 2 := by
      have h1 : ⟪e₀, z⟫_ℝ - 1 = ⟪e₀, z - e₀⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      rw [h1]
      exact (abs_real_inner_le_norm e₀ (z - e₀)).trans_lt (by rw [he₀_norm, one_mul]; exact hdist)
    have hlo : 1 / 2 < ⟪e₀, z⟫_ℝ := by linarith [(abs_lt.mp hdiff).1]
    have hhi : ⟪e₀, z⟫_ℝ < 3 / 2 := by linarith [(abs_lt.mp hdiff).2]
    have hsin_pos : 0 < Real.sin (⟪e₀, z⟫_ℝ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hcos_lt : Real.cos ⟪e₀, z⟫_ℝ < 1 := by
      have h2 := one_sub_cos_eq_two_sin_sq ⟪e₀, z⟫_ℝ
      nlinarith [sq_pos_of_pos hsin_pos]
    exact hcos_lt.ne
  refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
  have hball_no_zero : Metric.ball e₀ (1 / 2) ⊆ {0}ᶜ := fun z hz hz0 ↦ by
    rw [mem_singleton_iff.mp hz0, Metric.mem_ball, dist_zero_left, he₀_norm] at hz; linarith
  rw [pos_iff_ne_zero]
  change isotropicStableLevyMeasure d α c (Metric.ball e₀ (1 / 2)) ≠ 0
  rw [isotropicStableLevyMeasure_def, withDensity_apply _ measurableSet_ball,
    Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hball_no_zero]
  set m : ℝ := min ((1 / 2 : ℝ) ^ (-(d : ℝ) - α)) ((3 / 2 : ℝ) ^ (-(d : ℝ) - α))
  have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hcm_pos : ENNReal.ofReal (c * m) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hc hm_pos)).ne'
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball e₀ (1 / 2)) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by norm_num))
  intro hzero
  have hle : ENNReal.ofReal (c * m) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball e₀ (1 / 2)) ≤ 0 := by
    rw [← hzero, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have hdist : ‖z - e₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have htri1 : 1 / 2 ≤ ‖z‖ := by
      have h := norm_sub_norm_le e₀ z; rw [norm_sub_rev, he₀_norm] at h; linarith
    have htri2 : ‖z‖ ≤ 3 / 2 := by
      have h := norm_sub_norm_le z e₀; rw [he₀_norm] at h; linarith
    rcases le_total (-(d : ℝ) - α) 0 with hexp | hexp
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by positivity) htri2 hexp)
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) htri1 hexp)
  exact mul_ne_zero hcm_pos hvol_ne (le_antisymm hle bot_le)

/-- Rotational invariance and $\alpha$-homogeneity of the symmetric cosine exponent of
`isotropicStableLevyMeasure d α c`: for $\alpha > 0$ and every $\xi \in \mathbb{R}^d$,
$\Psi^{\mathrm{cos}}_\nu(\xi) = -\gamma_{d,\alpha,c}\,\|\xi\|^\alpha$. -/
theorem symmetricCosineExponent_isotropicStableLevyMeasure (d : ℕ) {α : ℝ} (hα0 : 0 < α)
    (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent (isotropicStableLevyMeasure d α c) ξ =
      -isotropicCosineConst d α c * ‖ξ‖ ^ α := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim ξ 0, Real.zero_rpow hα0.ne']
  by_cases hξ : ξ = 0
  · subst hξ; simp [Real.zero_rpow hα0.ne']
  · have hd1 : 1 ≤ d := hd
    set r : ℝ := ‖ξ‖
    have hr : 0 < r := norm_pos_iff.mpr hξ
    set u : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
    set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    obtain ⟨U, hUu⟩ := exists_linearIsometryEquiv_apply_eq e₀ u (he₀_norm.trans hu_norm.symm)
    have hξ_eq : ξ = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    have hscale : symmetricCosineExponent (isotropicStableLevyMeasure d α c) (r • u) =
        r ^ α * symmetricCosineExponent (isotropicStableLevyMeasure d α c) u := by
      rw [symmetricCosineExponent_def, symmetricCosineExponent_def]
      have hinner : ∀ h : EuclideanSpace ℝ (Fin d), ⟪r • u, h⟫_ℝ = ⟪u, r • h⟫_ℝ := fun h ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]
      simp_rw [hinner]
      exact integral_smul_isotropicStableLevyMeasure d α c hr (fun w ↦ Real.cos ⟪u, w⟫_ℝ - 1)
    have hconst : isotropicCosineConst d α c =
        -symmetricCosineExponent (isotropicStableLevyMeasure d α c) e₀ := by
      simp [isotropicCosineConst_def, hd1, e₀]
    rw [hξ_eq, hscale, ← hUu,
      symmetricCosineExponent_isotropicStableLevyMeasure_apply_linearIsometryEquiv, hconst]
    ring

end SymmetricCosineExponent

/-! ### Averaged linear Lévy measures, adjoint coercivity, and strict non-degeneracy -/

section AveragedLinearLevyMeasure

/-- The averaged linear pushforward jump measure
$\bar{\nu}(B) = \int_Y (\nu \circ \delta(y)^{-1})(B \setminus \{0\})\,\mathrm{d}\mu(y)$ on
$\mathbb{R}^d$. -/
def averagedLinearLevyMeasure {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    (δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  μ.bind (fun y ↦ (ν.map (δ y)).restrict {0}ᶜ)

/-- Defining equation for `PaperLib.ProbabilityTheory.averagedLinearLevyMeasure`. -/
theorem averagedLinearLevyMeasure_def {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    (δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    averagedLinearLevyMeasure μ δ ν =
      μ.bind (fun y ↦ (ν.map (δ y)).restrict {0}ᶜ) := by rfl

private lemma measurable_uncurry_clm {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) :
    Measurable (fun p : Y × EuclideanSpace ℝ (Fin d) ↦ δ p.1 p.2) := by
  have hdecomp : (fun p : Y × EuclideanSpace ℝ (Fin d) ↦ δ p.1 p.2) =
      fun p ↦ ∑ j : Fin d, (p.2 j) • (δ p.1 (EuclideanSpace.single j (1 : ℝ))) := by
    funext p
    have hz : p.2 = ∑ j : Fin d, (p.2 j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul (δ p.1) (p.2 j) _
  rw [hdecomp]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hproj : Measurable (fun p : Y × EuclideanSpace ℝ (Fin d) ↦ p.2 j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).measurable.comp measurable_snd
  exact hproj.smul
    ((hδ.apply_continuousLinearMap (EuclideanSpace.single j (1 : ℝ))).comp measurable_fst)

private lemma measurable_kernel_averagedLinear {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν] :
    Measurable (fun y : Y ↦ (ν.map (δ y)).restrict ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hΦ := measurable_uncurry_clm hδ
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have ht : MeasurableSet (s ∩ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) :=
    hs.inter (measurableSet_singleton 0).compl
  have heq : (fun y : Y ↦ ((ν.map (δ y)).restrict {0}ᶜ) s) =
      fun y ↦ ν (Prod.mk y ⁻¹' ((fun p : Y × EuclideanSpace ℝ (Fin d) ↦ δ p.1 p.2) ⁻¹'
        (s ∩ {0}ᶜ))) := by
    funext y
    rw [Measure.restrict_apply hs, Measure.map_apply (δ y).measurable ht]; rfl
  rw [heq]
  exact measurable_measure_prodMk_left (hΦ ht)

@[simp, grind =]
theorem averagedLinearLevyMeasure_singleton_zero {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν] :
    averagedLinearLevyMeasure μ δ ν {0} = 0 := by
  rw [averagedLinearLevyMeasure_def, Measure.bind_apply (measurableSet_singleton 0)
    (measurable_kernel_averagedLinear hδ ν).aemeasurable]
  simp

/-- On every measurable set $B \subseteq \mathbb{R}^d$ with $0 \notin B$,
`averagedLinearLevyMeasure μ δ ν B` equals $\int_Y (\nu \circ \delta(y)^{-1})(B)\,\mathrm{d}\mu(y)$.
-/
theorem averagedLinearLevyMeasure_apply_of_notMem_zero {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (h0 : 0 ∉ B) :
    averagedLinearLevyMeasure μ δ ν B = ∫⁻ y, (ν.map (δ y)) B ∂μ := by
  rw [averagedLinearLevyMeasure_def,
    Measure.bind_apply hB (measurable_kernel_averagedLinear hδ ν).aemeasurable]
  have hinter : B ∩ {0}ᶜ = B :=
    inter_eq_left.mpr fun x hx hx0 ↦ h0 (mem_singleton_iff.mp hx0 ▸ hx)
  refine lintegral_congr fun y ↦ ?_
  rw [Measure.restrict_apply hB, hinter]

/-- Averaging the linear pushforwards of a Lévy measure over a finite mixing measure with uniformly
bounded operator norms yields a Lévy measure. -/
theorem isLevyMeasure_averagedLinearLevyMeasure {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y) [IsFiniteMeasure μ]
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) {C_δ : ℝ} (hδ_bound : ∀ y, ‖δ y‖ ≤ C_δ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν) :
    IsLevyMeasure (averagedLinearLevyMeasure μ δ ν) := by
  have := hν.sigmaFinite
  refine ⟨averagedLinearLevyMeasure_singleton_zero μ hδ ν, ?_⟩
  set M : ℝ := max C_δ 1
  have hmeas_w : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (min (‖x‖ ^ 2) 1)) :=
    ((continuous_norm.pow 2).min continuous_const).measurable.ennreal_ofReal
  rw [averagedLinearLevyMeasure_def,
    Measure.lintegral_bind (measurable_kernel_averagedLinear hδ ν).aemeasurable
      hmeas_w.aemeasurable]
  calc
    ∫⁻ y, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(ν.map (δ y)).restrict {0}ᶜ ∂μ
        ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(ν.map (δ y)) ∂μ :=
          lintegral_mono fun y ↦ setLIntegral_le_lintegral _ _
    _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (min (‖δ y z‖ ^ 2) 1) ∂ν ∂μ :=
          lintegral_congr fun y ↦ lintegral_map hmeas_w (δ y).measurable
    _ ≤ ∫⁻ _, (ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν) ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [← lintegral_const_mul _ hmeas_w]
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg M)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hnorm : ‖δ y z‖ ≤ M * ‖z‖ :=
            ((δ y).le_opNorm z).trans
              (mul_le_mul_of_nonneg_right ((hδ_bound y).trans (le_max_left _ _)) (norm_nonneg z))
          rw [mul_min_of_nonneg _ _ (sq_nonneg M), mul_one]
          exact min_le_min ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ _))
            (by nlinarith [le_max_right C_δ (1 : ℝ)])
    _ = (ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν) * μ Set.univ :=
          lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2)
          (measure_lt_top μ Set.univ)

/-- Reflection symmetry of `averagedLinearLevyMeasure μ δ ν` whenever $\nu$ is reflection-symmetric.
-/
theorem map_neg_averagedLinearLevyMeasure {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) {ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    (hsymm : ν.map Neg.neg = ν) :
    (averagedLinearLevyMeasure μ δ ν).map Neg.neg = averagedLinearLevyMeasure μ δ ν := by
  rw [averagedLinearLevyMeasure_def,
    Measure.map_bind (measurable_kernel_averagedLinear hδ ν).aemeasurable
      measurable_neg.aemeasurable]
  congr 1; funext y; ext s hs
  have hneg : Measurable (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    measurable_neg
  rw [Measure.map_apply hneg hs, Measure.restrict_apply (hneg hs), Measure.restrict_apply hs,
    Measure.map_apply (δ y).measurable ((hneg hs).inter (measurableSet_singleton 0).compl),
    ← hsymm, Measure.map_apply (δ y).measurable (hs.inter (measurableSet_singleton 0).compl),
    Measure.map_apply hneg ((δ y).measurable (hs.inter (measurableSet_singleton 0).compl))]
  congr 1; ext z; simp [map_neg, neg_eq_zero]

/-- $\alpha$-dilation scaling of `averagedLinearLevyMeasure` when the base jump measure is
`isotropicStableLevyMeasure d α c`: for $a > 0$ and any set $B \subseteq \mathbb{R}^d$,
$\bar{\nu}(a \cdot B) = a^{-\alpha}\,\bar{\nu}(B)$. -/
theorem averagedLinearLevyMeasure_smul_set {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (α c : ℝ) {a : ℝ} (ha : 0 < a)
    (B : Set (EuclideanSpace ℝ (Fin d))) :
    averagedLinearLevyMeasure μ δ (isotropicStableLevyMeasure d α c) (a • B) =
      ENNReal.ofReal (a ^ (-α)) *
        averagedLinearLevyMeasure μ δ (isotropicStableLevyMeasure d α c) B := by
  set ν := isotropicStableLevyMeasure d α c
  have hk : Measurable (fun y : Y ↦ (ν.map (δ y)).restrict {0}ᶜ) :=
    measurable_kernel_averagedLinear hδ ν
  let φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hmap_eq : (averagedLinearLevyMeasure μ δ ν).map φ =
      ENNReal.ofReal (a ^ (-α)) • averagedLinearLevyMeasure μ δ ν := by
    rw [averagedLinearLevyMeasure_def,
      Measure.map_bind hk.aemeasurable φ.continuous.measurable.aemeasurable]
    have hky : ∀ y : Y, ((ν.map (δ y)).restrict {0}ᶜ).map φ =
        ENNReal.ofReal (a ^ (-α)) • (ν.map (δ y)).restrict {0}ᶜ := fun y ↦ by
      ext s hs
      have hφs : MeasurableSet (φ ⁻¹' s) := φ.continuous.measurable hs
      rw [φ.measurableEmbedding.map_apply, smul_apply, smul_eq_mul,
        Measure.restrict_apply hφs, Measure.restrict_apply hs,
        Measure.map_apply (δ y).measurable (hφs.inter (measurableSet_singleton 0).compl),
        Measure.map_apply (δ y).measurable (hs.inter (measurableSet_singleton 0).compl)]
      have hpre : (δ y) ⁻¹' (φ ⁻¹' s ∩ {0}ᶜ) = a • ((δ y) ⁻¹' (s ∩ {0}ᶜ)) := by
        ext z
        simp only [φ, Homeomorph.smulOfNeZero_apply, mem_preimage, mem_inter_iff, mem_compl_iff,
          mem_singleton_iff, mem_smul_set_iff_inv_smul_mem₀ ha.ne', map_smul]
        exact and_congr_right' (not_congr
          (smul_eq_zero_iff_right (inv_ne_zero ha.ne')).symm)
      rw [hpre, isotropicStableLevyMeasure_smul_set d α c ha]
    simp_rw [hky]
    ext s hs
    have hsmul_meas : Measurable (fun y : Y ↦
        ENNReal.ofReal (a ^ (-α)) • (ν.map (δ y)).restrict {0}ᶜ) :=
      Measure.measurable_of_measurable_coe _ fun t ht ↦ by
        simp_rw [smul_apply, smul_eq_mul]
        exact ((Measure.measurable_coe ht).comp hk).const_mul _
    rw [Measure.bind_apply hs hsmul_meas.aemeasurable, smul_apply, smul_eq_mul,
      Measure.bind_apply hs hk.aemeasurable]
    simp_rw [smul_apply, smul_eq_mul]
    exact lintegral_const_mul _ ((Measure.measurable_coe hs).comp hk)
  have happ := congrArg (fun M : Measure (EuclideanSpace ℝ (Fin d)) ↦ M B) hmap_eq
  rw [φ.measurableEmbedding.map_apply, smul_apply, smul_eq_mul] at happ
  have hpre : φ ⁻¹' B = a • B := by
    ext z; simp [φ, Homeomorph.smulOfNeZero_apply, mem_smul_set_iff_inv_smul_mem₀ ha.ne']
  rwa [hpre] at happ

private lemma integral_restrict_compl_zero_map_clm {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → F} (hgm : StronglyMeasurable g) (hg0 : g 0 = 0) :
    ∫ x, g x ∂((ν.map L).restrict {0}ᶜ) = ∫ z, g (L z) ∂ν := by
  have hint_zero : IntegrableOn g {0} (ν.map L) :=
    integrableOn_zero.congr_fun (fun x hx ↦ by rw [mem_singleton_iff.mp hx, hg0])
      (measurableSet_singleton 0)
  by_cases hint : Integrable g ((ν.map L).restrict {0}ᶜ)
  · have hint_full : Integrable g (ν.map L) := by
      rw [← integrableOn_univ, ← union_compl_self ({0} : Set (EuclideanSpace ℝ (Fin d)))]
      exact hint_zero.union hint
    have hsplit := integral_add_compl (measurableSet_singleton 0) hint_full
    have h0_int : ∫ x in ({0} : Set (EuclideanSpace ℝ (Fin d))), g x ∂(ν.map L) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [mem_singleton_iff.mp hx, hg0]
    rw [h0_int, zero_add] at hsplit
    rw [hsplit, integral_map L.measurable.aemeasurable hgm.aestronglyMeasurable]
  · have hnot_map : ¬ Integrable g (ν.map L) := fun hf ↦ hint hf.integrableOn
    have hnot_comp : ¬ Integrable (fun z ↦ g (L z)) ν := fun hf ↦
      hnot_map ((integrable_map_measure hgm.aestronglyMeasurable L.measurable.aemeasurable).mpr hf)
    rw [integral_undef hint, integral_undef hnot_comp]

/-- Bochner integral disintegration against `averagedLinearLevyMeasure μ δ ν` for any integrable
observable $g : \mathbb{R}^d \to F$. -/
theorem integral_averagedLinearLevyMeasure {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν]
    {g : EuclideanSpace ℝ (Fin d) → F}
    (hg : Integrable g (averagedLinearLevyMeasure μ δ ν)) :
    ∫ x, g x ∂averagedLinearLevyMeasure μ δ ν =
      ∫ y, (∫ x in {0}ᶜ, g x ∂(ν.map (δ y))) ∂μ :=
  Measure.integral_bind (measurable_kernel_averagedLinear hδ ν).aemeasurable hg

/-- Bochner integral disintegration against `averagedLinearLevyMeasure μ δ ν` for strongly
measurable observables vanishing at the origin. -/
theorem integral_averagedLinearLevyMeasure_of_map_zero {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Y)
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν]
    {g : EuclideanSpace ℝ (Fin d) → F} (hgm : StronglyMeasurable g) (hg0 : g 0 = 0)
    (hg : Integrable g (averagedLinearLevyMeasure μ δ ν)) :
    ∫ x, g x ∂averagedLinearLevyMeasure μ δ ν =
      ∫ y, (∫ z, g (δ y z) ∂ν) ∂μ := by
  rw [integral_averagedLinearLevyMeasure μ hδ ν hg]
  congr 1; funext y
  exact integral_restrict_compl_zero_map_clm ν (δ y) hgm hg0

/-- Disintegration of the symmetric cosine exponent of `averagedLinearLevyMeasure μ δ ν` in terms
of the Hilbert-space adjoints $\delta(y)^*$:
$\Psi^{\mathrm{cos}}_{\bar{\nu}}(\xi) =
\int_Y \Psi^{\mathrm{cos}}_\nu(\delta(y)^* \xi)\,\mathrm{d}\mu(y)$. -/
theorem symmetricCosineExponent_averagedLinearLevyMeasure {Y : Type*} [MeasurableSpace Y] {d : ℕ}
    (μ : Measure Y) [IsFiniteMeasure μ]
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) {C_δ : ℝ} (hδ_bound : ∀ y, ‖δ y‖ ≤ C_δ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    symmetricCosineExponent (averagedLinearLevyMeasure μ δ ν) ξ =
      ∫ y, symmetricCosineExponent ν ((δ y).adjoint ξ) ∂μ := by
  have := hν.sigmaFinite
  have hν_avg := isLevyMeasure_averagedLinearLevyMeasure μ hδ hδ_bound hν
  have hg_int := integrable_cos_sub_one_of_isLevyMeasure hν_avg ξ
  have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪ξ, x⟫_ℝ - 1) :=
    (Real.continuous_cos.comp (continuous_const.inner continuous_id)).sub continuous_const
  rw [symmetricCosineExponent_def,
    integral_averagedLinearLevyMeasure_of_map_zero μ hδ ν hg_cont.stronglyMeasurable
      (by simp) hg_int]
  congr 1; funext y
  rw [symmetricCosineExponent_def]
  congr 1; funext z
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- **Adjoint coercivity on $\mathbb{R}^d$**: if $A : \mathbb{R}^d \to \mathbb{R}^d$ satisfies
$\|A u\| \ge c_\delta > 0$ for every unit vector $\|u\| = 1$, then
$\|A^* \xi\| \ge c_\delta\,\|\xi\|$ for every $\xi \in \mathbb{R}^d$. -/
theorem norm_adjoint_ge_of_sphere_ge {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {c_δ : ℝ} (hc_δ : 0 < c_δ)
    (hA : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → c_δ ≤ ‖A u‖)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    c_δ * ‖ξ‖ ≤ ‖A.adjoint ξ‖ := by
  have hlow : ∀ z : EuclideanSpace ℝ (Fin d), c_δ * ‖z‖ ≤ ‖A z‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn), inv_mul_cancel₀ hzn.ne']
      have h1 := hA (‖z‖⁻¹ • z) hu
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn)] at h1
      linarith [(le_inv_mul_iff₀ hzn).mp h1]
  have hinj : Function.Injective A.toLinearMap := by
    intro x y hxy
    have hsub : A (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    have h0 : c_δ * ‖x - y‖ ≤ 0 := by simpa [hsub] using hlow (x - y)
    have hnorm0 : ‖x - y‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hc_δ) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  by_cases hξ : ξ = 0
  · simp [hξ]
  · obtain ⟨z, hz⟩ : ∃ z, A z = ξ := LinearMap.surjective_of_injective hinj ξ
    have hz_ne : z ≠ 0 := fun h0 ↦ hξ (by rw [← hz, h0, map_zero])
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hcz : c_δ * ‖z‖ ≤ ‖ξ‖ := by rw [← hz]; exact hlow z
    have hsq : ‖ξ‖ ^ 2 ≤ ‖A.adjoint ξ‖ * ‖z‖ := by
      calc
        ‖ξ‖ ^ 2 = ⟪ξ, ξ⟫_ℝ := (real_inner_self_eq_norm_sq ξ).symm
        _ = ⟪ξ, A z⟫_ℝ := by rw [hz]
        _ = ⟪A.adjoint ξ, z⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left A z ξ).symm
        _ ≤ ‖A.adjoint ξ‖ * ‖z‖ := real_inner_le_norm _ _
    have hmul : (c_δ * ‖ξ‖) * ‖z‖ ≤ ‖A.adjoint ξ‖ * ‖z‖ := by
      calc
        (c_δ * ‖ξ‖) * ‖z‖ = (c_δ * ‖z‖) * ‖ξ‖ := by ring
        _ ≤ ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right hcz (norm_nonneg ξ)
        _ = ‖ξ‖ ^ 2 := (sq ‖ξ‖).symm
        _ ≤ ‖A.adjoint ξ‖ * ‖z‖ := hsq
    exact le_of_mul_le_mul_right hmul hzn

/-- Explicit uniform fractional-order lower bound on the negated symmetric cosine exponent of an
averaged isotropic $\alpha$-stable Lévy measure under uniform sphere coercivity. -/
theorem neg_symmetricCosineExponent_averagedLinearLevyMeasure_ge {Y : Type*} [MeasurableSpace Y]
    {d : ℕ} {α c : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) {c_δ C_δ : ℝ} (hc_δ : 0 < c_δ)
    (hδ_upper : ∀ y, ‖δ y‖ ≤ C_δ)
    (hδ_lower : ∀ y u, ‖u‖ = 1 → c_δ ≤ ‖δ y u‖)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    isotropicCosineConst d α c * c_δ ^ α * ‖ξ‖ ^ α ≤
      -symmetricCosineExponent
        (averagedLinearLevyMeasure μ δ (isotropicStableLevyMeasure d α c)) ξ := by
  set ν := isotropicStableLevyMeasure d α c
  have hν : IsLevyMeasure ν := isLevyMeasure_isotropicStableLevyMeasure d c hα0 hα2
  have hν_avg := isLevyMeasure_averagedLinearLevyMeasure μ hδ hδ_upper hν
  have hg_int := integrable_cos_sub_one_of_isLevyMeasure hν_avg ξ
  have hg_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos ⟪ξ, x⟫_ℝ - 1) :=
    (Real.continuous_cos.comp (continuous_const.inner continuous_id)).sub continuous_const
  have hint_bind : Integrable
      (fun y : Y ↦ ∫ x, (Real.cos ⟪ξ, x⟫_ℝ - 1) ∂((ν.map (δ y)).restrict {0}ᶜ)) μ :=
    Measure.integrable_integral_bind (measurable_kernel_averagedLinear hδ ν) hg_int
  have hcomp_eq : (fun y : Y ↦ ∫ x, (Real.cos ⟪ξ, x⟫_ℝ - 1) ∂((ν.map (δ y)).restrict {0}ᶜ)) =
      fun y ↦ symmetricCosineExponent ν ((δ y).adjoint ξ) := by
    funext y
    rw [show ∫ x, (Real.cos ⟪ξ, x⟫_ℝ - 1) ∂((ν.map (δ y)).restrict {0}ᶜ) =
        ∫ z, (Real.cos ⟪ξ, δ y z⟫_ℝ - 1) ∂ν from
      integral_restrict_compl_zero_map_clm ν (δ y) hg_cont.stronglyMeasurable (by simp),
      symmetricCosineExponent_def]
    congr 1; funext z
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hcomp_eq] at hint_bind
  rw [symmetricCosineExponent_averagedLinearLevyMeasure μ hδ hδ_upper hν ξ, ← integral_neg]
  have hpt : ∀ y : Y,
      isotropicCosineConst d α c * c_δ ^ α * ‖ξ‖ ^ α ≤
        -symmetricCosineExponent ν ((δ y).adjoint ξ) := fun y ↦ by
    rw [symmetricCosineExponent_isotropicStableLevyMeasure d hα0 c ((δ y).adjoint ξ),
      neg_mul, neg_neg]
    have hadj := norm_adjoint_ge_of_sphere_ge (δ y) hc_δ (hδ_lower y) ξ
    have hrpow : c_δ ^ α * ‖ξ‖ ^ α ≤ ‖(δ y).adjoint ξ‖ ^ α := by
      rw [← Real.mul_rpow hc_δ.le (norm_nonneg ξ)]
      exact Real.rpow_le_rpow (mul_nonneg hc_δ.le (norm_nonneg ξ)) hadj hα0.le
    calc
      isotropicCosineConst d α c * c_δ ^ α * ‖ξ‖ ^ α
          = isotropicCosineConst d α c * (c_δ ^ α * ‖ξ‖ ^ α) := by ring
      _ ≤ isotropicCosineConst d α c * ‖(δ y).adjoint ξ‖ ^ α :=
          mul_le_mul_of_nonneg_left hrpow (isotropicCosineConst_nonneg d α c)
  calc
    isotropicCosineConst d α c * c_δ ^ α * ‖ξ‖ ^ α
        = ∫ _ : Y, (isotropicCosineConst d α c * c_δ ^ α * ‖ξ‖ ^ α) ∂μ := by simp
    _ ≤ ∫ y : Y, -symmetricCosineExponent ν ((δ y).adjoint ξ) ∂μ :=
        integral_mono (integrable_const _) hint_bind.neg hpt

/-- **Strict non-degeneracy of the averaged isotropic $\alpha$-stable Lévy measure**: for $d \ge 1$,
$0 < \alpha < 2$, $c > 0$, a probability measure $\mu$ on $Y$, and a measurable family $\delta$ of
bounded linear operators uniformly coercive on the unit sphere, there exists $\gamma > 0$ such that
$-\Psi^{\mathrm{cos}}_{\bar{\nu}}(\xi) \ge \gamma\,\|\xi\|^\alpha$ for all $\xi \in \mathbb{R}^d$.
-/
theorem exists_pos_neg_symmetricCosineExponent_averagedLinearLevyMeasure_ge
    {Y : Type*} [MeasurableSpace Y] {d : ℕ} (hd : 1 ≤ d) {α c : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hc : 0 < c)
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {δ : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hδ : Measurable δ) {c_δ C_δ : ℝ} (hc_δ : 0 < c_δ)
    (hδ_upper : ∀ y, ‖δ y‖ ≤ C_δ)
    (hδ_lower : ∀ y u, ‖u‖ = 1 → c_δ ≤ ‖δ y u‖) :
    ∃ γ > 0, ∀ ξ : EuclideanSpace ℝ (Fin d),
      γ * ‖ξ‖ ^ α ≤
        -symmetricCosineExponent
          (averagedLinearLevyMeasure μ δ (isotropicStableLevyMeasure d α c)) ξ :=
  ⟨isotropicCosineConst d α c * c_δ ^ α,
    mul_pos (isotropicCosineConst_pos hd hα0 hα2 hc) (Real.rpow_pos_of_pos hc_δ α),
    neg_symmetricCosineExponent_averagedLinearLevyMeasure_ge hα0 hα2 μ hδ hc_δ hδ_upper hδ_lower⟩

end AveragedLinearLevyMeasure

end PaperLib.ProbabilityTheory
