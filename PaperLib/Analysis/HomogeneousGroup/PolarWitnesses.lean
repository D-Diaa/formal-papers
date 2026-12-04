module

public import PaperLib.Analysis.HomogeneousGroup.Polar
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Concrete Polar Quasi-Norms, Euclidean and Heisenberg Witnesses, and Sharpness

This module instantiates `QuasiNorm` and `QuasiNorm.surfaceMeasure` on the canonical coordinate
gauge `canonicalQuasiNorm`, general $d$-dimensional Euclidean spaces `Multiplicative (Fin d → ℝ)`,
the one-dimensional real line `Multiplicative ℝ` ($Q = 1$, $\sigma = \delta_1 + \delta_{-1}$,
$|\mathfrak{S}| = 2$), and the non-abelian first Heisenberg group `TauCeti.HeisenbergGroup ℝ`
($Q = 4$, both Korányi–Cygan `koranyiQuasiNorm` and balanced box `heisenbergBoxQuasiNorm` with
explicit six-face Radon surface measure `heisenbergBoxSurfaceMeasure` of surface area $32$),
together with separation and hypothesis-sharpness counterexamples.

## Main declarations

- `HomogeneousGroup.canonicalQuasiNorm`: canonical symmetric coordinate quasi-norm `homNorm` bundled
  as a `QuasiNorm`.
- `HomogeneousGroup.euclideanQuasiNorm`,
  `HomogeneousGroup.euclideanQuasiNorm_two_ne_canonical`: Euclidean $\ell^2$ quasi-norm on
  `Multiplicative (Fin d → ℝ)` and non-coincidence with `canonicalQuasiNorm` in dimension $2$.
- `HomogeneousGroup.instSmoothHomogeneousGroupMultiplicativeReal`,
  `HomogeneousGroup.absQuasiNorm`, `HomogeneousGroup.absQuasiNorm_surfaceMeasure_eq`,
  `HomogeneousGroup.absQuasiNorm_sphereArea`: Euclidean line `Multiplicative ℝ` with $Q = 1$, Haar
  measure `volume`, surface measure $\delta_1 + \delta_{-1}$, and sphere area $2$.
- `HomogeneousGroup.heisenberg_exists_mul_ne_mul_comm`,
  `HomogeneousGroup.koranyiQuasiNorm`, `HomogeneousGroup.heisenbergBoxQuasiNorm`,
  `HomogeneousGroup.heisenbergBoxQuasiNorm_ne_koranyiQuasiNorm`,
  `HomogeneousGroup.heisenbergBoxSurfaceMeasure`,
  `HomogeneousGroup.heisenbergBoxQuasiNorm_surfaceMeasure_eq`,
  `HomogeneousGroup.heisenbergBoxQuasiNorm_sphereArea`,
  `HomogeneousGroup.toKoranyiHomeomorph`,
  `HomogeneousGroup.instProperSpaceWithKoranyiMetric`: non-abelian Heisenberg group
  `TauCeti.HeisenbergGroup ℝ` ($Q = 4$), Korányi and balanced box quasi-norms, six-face Radon
  surface measure, exact sphere area $32$, and scoped `ProperSpace` / Borel structures on
  `TauCeti.HeisenbergGroup.WithKoranyiMetric`.
- `HomogeneousGroup.haarMeasure_singleton_one_multiplicative_fin_zero`,
  `HomogeneousGroup.surfaceMeasure_multiplicative_fin_zero`,
  `HomogeneousGroup.heisenberg_unbalancedBox_inv_ne`: sharpness of nontriviality and inversion
  symmetry.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HomogeneousGroup

/-! ### Canonical Coordinate Gauge and General Euclidean Quasi-Norms -/

section CanonicalAndEuclidean

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

/-- The canonical symmetric homogeneous gauge `homNorm` bundled as a `QuasiNorm G`. -/
noncomputable def canonicalQuasiNorm : QuasiNorm G where
  toFun := homNorm
  continuous' := continuous_homNorm
  nonneg' := homNorm_nonneg
  inv' := homNorm_inv
  dilation_pos' hr x := homNorm_dilation hr.le x
  eq_zero_of' h := homNorm_eq_zero_iff.mp h

@[simp, grind =]
theorem canonicalQuasiNorm_apply (x : G) : canonicalQuasiNorm G x = homNorm x := rfl

/-- On any homogeneous group, the open unit-ball sets of `canonicalQuasiNorm G` coincide with
`homBall 1`. -/
@[simp]
theorem canonicalQuasiNorm_openBall (r : ℝ) :
    (canonicalQuasiNorm G).openBall r = homBall (1 : G) r := by
  ext x; simp [homDist_one_left]

/-- The standard Euclidean $\ell^2$ norm $\bigl(\sum_i x_i^2\bigr)^{1/2}$ on
`Multiplicative (Fin d → ℝ)`, bundled as a `QuasiNorm`. -/
noncomputable def euclideanQuasiNorm (d : ℕ) : QuasiNorm (Multiplicative (Fin d → ℝ)) where
  toFun x := √(∑ i : Fin d, (x.toAdd i) ^ 2)
  continuous' := by
    have htoAdd : Continuous (Multiplicative.toAdd : Multiplicative (Fin d → ℝ) → Fin d → ℝ) :=
      continuous_id
    have hterm : ∀ i : Fin d,
        Continuous (fun x : Multiplicative (Fin d → ℝ) ↦ (x.toAdd i) ^ 2) :=
      fun i ↦ ((continuous_apply i).comp htoAdd).pow 2
    exact (by fun_prop : Continuous (fun x : Multiplicative (Fin d → ℝ) ↦
      ∑ i : Fin d, (x.toAdd i) ^ 2)).sqrt
  nonneg' _ := Real.sqrt_nonneg _
  inv' x := by simp
  dilation_pos' {r} hr x := by
    have hsum : (∑ i : Fin d, (dilation r x).toAdd i ^ 2) =
        r ^ 2 * ∑ i : Fin d, x.toAdd i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (r ^ (1 : ℝ) * x.toAdd i) ^ 2 = r ^ 2 * x.toAdd i ^ 2
      rw [Real.rpow_one, mul_pow]
    rw [hsum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  eq_zero_of' {x} h := by
    have hsum0 : ∑ i : Fin d, x.toAdd i ^ 2 = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin d)), x.toAdd i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    apply Multiplicative.toAdd.injective
    ext i
    exact sq_eq_zero_iff.mp (hi i (Finset.mem_univ i))

@[simp, grind =]
theorem euclideanQuasiNorm_apply {d : ℕ} (x : Multiplicative (Fin d → ℝ)) :
    euclideanQuasiNorm d x = √(∑ i : Fin d, (x.toAdd i) ^ 2) := rfl

/-- In dimension $2$, `euclideanQuasiNorm 2` differs from `canonicalQuasiNorm` at `(3, 4)`. -/
theorem euclideanQuasiNorm_two_ne_canonical :
    euclideanQuasiNorm 2 ≠ canonicalQuasiNorm (Multiplicative (Fin 2 → ℝ)) := by
  intro h
  let x : Multiplicative (Fin 2 → ℝ) := Multiplicative.ofAdd ![3, 4]
  have hval := congrFun (congrArg DFunLike.coe h) x
  have he : euclideanQuasiNorm 2 x = 5 := by
    rw [euclideanQuasiNorm_apply, Fin.sum_univ_two]
    have h0 : x.toAdd 0 = 3 := rfl
    have h1 : x.toAdd 1 = 4 := rfl
    rw [h0, h1, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : canonicalQuasiNorm (Multiplicative (Fin 2 → ℝ)) x = 7 := by
    have h0 : x.toAdd 0 = 3 := rfl
    have h1 : x.toAdd 1 = 4 := rfl
    have hraw : rawHomNorm x = 7 := by
      rw [rawHomNorm_def]
      change ∑ i : Fin 2, |x.toAdd i| ^ (1 : ℝ)⁻¹ = 7
      rw [Fin.sum_univ_two, h0, h1]
      norm_num
    have hraw_inv : rawHomNorm x⁻¹ = 7 := by
      rw [rawHomNorm_def]
      change ∑ i : Fin 2, |x⁻¹.toAdd i| ^ (1 : ℝ)⁻¹ = 7
      rw [Fin.sum_univ_two, toAdd_inv, Pi.neg_apply, Pi.neg_apply, h0, h1]
      norm_num
    rw [canonicalQuasiNorm_apply, homNorm_def, hraw, hraw_inv]
    norm_num
  linarith

end CanonicalAndEuclidean

/-! ### One-Dimensional Euclidean Witness: `Multiplicative ℝ` -/

section RealLineWitness

/-- Coordinate homeomorphism `Multiplicative ℝ ≃ₜ (Fin 1 → ℝ)`. -/
def multiplicativeRealCoords : Multiplicative ℝ ≃ₜ (Fin 1 → ℝ) where
  toFun x _ := x.toAdd
  invFun u := Multiplicative.ofAdd (u 0)
  left_inv _ := rfl
  right_inv u := by ext i; fin_cases i; rfl
  continuous_toFun := continuous_pi fun _ ↦ continuous_id
  continuous_invFun := continuous_apply 0

@[simp, grind =]
theorem multiplicativeRealCoords_apply (x : Multiplicative ℝ) :
    multiplicativeRealCoords x = fun _ ↦ x.toAdd := rfl

@[simp, grind =]
theorem multiplicativeRealCoords_symm_apply (u : Fin 1 → ℝ) :
    multiplicativeRealCoords.symm u = Multiplicative.ofAdd (u 0) := rfl

private theorem map_multiplicativeRealCoords_symm_volume :
    Measure.map multiplicativeRealCoords.symm (volume : Measure (Fin 1 → ℝ)) =
      (volume : Measure ℝ) :=
  (volume_preserving_funUnique (Fin 1) ℝ).map_eq

/-- The multiplicative real line `Multiplicative ℝ` is a smooth homogeneous group of topological
dimension $1$, weight $1$, homogeneous dimension $1$, and Haar measure `volume`. -/
instance instSmoothHomogeneousGroupMultiplicativeReal :
    SmoothHomogeneousGroup (Multiplicative ℝ) where
  dim := 1
  coords := multiplicativeRealCoords
  coords_one := rfl
  weights := fun _ ↦ 1
  weights_pos _ := zero_lt_one
  dilation_mul_raw {r} _ x y := by
    apply Multiplicative.toAdd.injective
    change r ^ (1 : ℝ) * x.toAdd + r ^ (1 : ℝ) * y.toAdd = r ^ (1 : ℝ) * (x.toAdd + y.toAdd)
    ring
  isLeftInvariant_haarMeasure := by
    rw [map_multiplicativeRealCoords_symm_volume]
    exact TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure ℝ)
  isRightInvariant_haarMeasure := by
    rw [map_multiplicativeRealCoords_symm_volume]
    exact ⟨fun g ↦
      (inferInstance : (volume : Measure ℝ).IsAddRightInvariant).map_add_right_eq_self g⟩
  contDiff_mul_coords := contDiff_pi.mpr fun _ ↦
    ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp contDiff_fst).add
      ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp contDiff_snd)
  contDiff_inv_coords := contDiff_pi.mpr fun _ ↦
    (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).neg

@[simp]
theorem dim_multiplicative_real : dim (Multiplicative ℝ) = 1 := rfl

@[simp]
theorem homDim_multiplicative_real : homDim (Multiplicative ℝ) = 1 := by
  change ∑ _ : Fin 1, (1 : ℝ) = 1
  simp

/-- `Multiplicative ℝ` is nontrivial. -/
theorem nontrivial_multiplicative_real : Nontrivial (Multiplicative ℝ) :=
  dim_pos_iff_nontrivial.mp (by rw [dim_multiplicative_real]; exact zero_lt_one)

/-- The homogeneous Haar measure on `Multiplicative ℝ` coincides with Lebesgue measure `volume`. -/
theorem haarMeasure_multiplicative_real :
    haarMeasure (Multiplicative ℝ) = (volume : Measure ℝ) :=
  map_multiplicativeRealCoords_symm_volume

@[simp]
theorem dilation_multiplicative_real (r : ℝ) (x : Multiplicative ℝ) :
    dilation r x = Multiplicative.ofAdd (r * x.toAdd) := by
  change Multiplicative.ofAdd (r ^ (1 : ℝ) * x.toAdd) = Multiplicative.ofAdd (r * x.toAdd)
  rw [Real.rpow_one]

/-- The absolute-value quasi-norm $x \mapsto |x|$ on `Multiplicative ℝ`. -/
noncomputable def absQuasiNorm : QuasiNorm (Multiplicative ℝ) where
  toFun x := |x.toAdd|
  continuous' :=
    continuous_abs.comp (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ))
  nonneg' x := abs_nonneg x.toAdd
  inv' x := abs_neg x.toAdd
  dilation_pos' hr x := by rw [dilation_multiplicative_real, toAdd_ofAdd, abs_mul, abs_of_pos hr]
  eq_zero_of' h := Multiplicative.toAdd.injective (abs_eq_zero.mp h)

@[simp, grind =]
theorem absQuasiNorm_apply (x : Multiplicative ℝ) : absQuasiNorm x = |x.toAdd| := rfl

@[simp]
theorem absQuasiNorm_unitSphere :
    absQuasiNorm.unitSphere = {Multiplicative.ofAdd (1 : ℝ), Multiplicative.ofAdd (-1 : ℝ)} := by
  ext x
  simp only [QuasiNorm.mem_unitSphere_iff, absQuasiNorm_apply, abs_eq zero_le_one,
    mem_insert_iff, mem_singleton_iff, Multiplicative.ext_iff, toAdd_ofAdd]

@[simp]
theorem absQuasiNorm_openBall (r : ℝ) :
    absQuasiNorm.openBall r = Multiplicative.toAdd ⁻¹' Ioo (-r) r := by
  ext x; simp [abs_lt]

private lemma setLIntegral_Ioi_neg_real (f : ℝ → ENNReal) :
    ∫⁻ r in Ioi (0 : ℝ), f (-r) = ∫⁻ x in Iio (0 : ℝ), f x := by
  have himg : (fun r : ℝ ↦ -r) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x
    exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ neg_lt_zero.mpr hr, fun hx ↦ ⟨-x, neg_pos.mpr hx, neg_neg x⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun r : ℝ ↦ -r) (f' := fun _ ↦ -1) measurableSet_Ioi
    (fun r _ ↦ (hasDerivAt_id r).neg.hasDerivWithinAt) neg_injective.injOn f
  rw [himg] at h; rw [h]; simp

/-- On `Multiplicative ℝ` with `absQuasiNorm`, the unique Folland–Stein Radon surface measure is
$\delta_1 + \delta_{-1}$. -/
theorem absQuasiNorm_surfaceMeasure_eq :
    absQuasiNorm.surfaceMeasure =
      Measure.dirac (Multiplicative.ofAdd (1 : ℝ)) +
        Measure.dirac (Multiplicative.ofAdd (-1 : ℝ)) := by
  have _ : Nontrivial (Multiplicative ℝ) := nontrivial_multiplicative_real
  let σ₀ : Measure (Multiplicative ℝ) :=
    Measure.dirac (Multiplicative.ofAdd (1 : ℝ)) +
      Measure.dirac (Multiplicative.ofAdd (-1 : ℝ))
  have hσ₀_compl : σ₀ absQuasiNorm.unitSphereᶜ = 0 := by simp [σ₀]
  have hpol₀ : ∀ ⦃f : Multiplicative ℝ → ENNReal⦄, Measurable f →
      ∫⁻ x, f x ∂haarMeasure (Multiplicative ℝ) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (homDim (Multiplicative ℝ) - 1)) *
          ∫⁻ y, f (dilation r y) ∂σ₀ := by
    intro f hf
    have hofAdd_meas : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) :=
      (continuous_id : Continuous (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)).measurable
    have htoAdd_meas : Measurable (Multiplicative.toAdd : Multiplicative ℝ → ℝ) :=
      (continuous_id : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ)).measurable
    have hfm : Measurable (fun x : ℝ ↦ f (Multiplicative.ofAdd x)) := hf.comp hofAdd_meas
    have hpol : ∫⁻ x : ℝ, f (Multiplicative.ofAdd x) =
        ∫⁻ r in Ioi (0 : ℝ), (f (Multiplicative.ofAdd r) + f (Multiplicative.ofAdd (-r))) := by
      calc ∫⁻ x : ℝ, f (Multiplicative.ofAdd x)
        _ = (∫⁻ x in Ioi (0 : ℝ), f (Multiplicative.ofAdd x)) +
              ∫⁻ x in (Ioi (0 : ℝ))ᶜ, f (Multiplicative.ofAdd x) :=
            (lintegral_add_compl _ measurableSet_Ioi).symm
        _ = (∫⁻ r in Ioi (0 : ℝ), f (Multiplicative.ofAdd r)) +
              ∫⁻ r in Ioi (0 : ℝ), f (Multiplicative.ofAdd (-r)) := by
            rw [compl_Ioi, ← Measure.restrict_congr_set Iio_ae_eq_Iic,
              setLIntegral_Ioi_neg_real (fun x : ℝ ↦ f (Multiplicative.ofAdd x))]
        _ = ∫⁻ r in Ioi (0 : ℝ), (f (Multiplicative.ofAdd r) + f (Multiplicative.ofAdd (-r))) :=
            (lintegral_add_left hfm _).symm
    rw [haarMeasure_multiplicative_real]
    change ∫⁻ x : ℝ, f (Multiplicative.ofAdd x) = _
    rw [hpol]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have h_meas : Measurable (fun y : Multiplicative ℝ ↦ f (Multiplicative.ofAdd (r * y.toAdd))) :=
      hf.comp (hofAdd_meas.comp (measurable_const.mul htoAdd_meas))
    rw [homDim_multiplicative_real, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    simp only [σ₀, lintegral_add_measure, dilation_multiplicative_real,
      lintegral_dirac' _ h_meas, toAdd_ofAdd, mul_one, mul_neg]
  exact QuasiNorm.surfaceMeasure_unique_of_lintegral_eq_polar absQuasiNorm
    (haarMeasure (Multiplicative ℝ)) absQuasiNorm.surfaceMeasure σ₀
    absQuasiNorm.surfaceMeasure_compl_unitSphere hσ₀_compl
    (fun _ hf ↦ absQuasiNorm.lintegral_eq_polar hf) hpol₀

/-- The unit sphere surface area of `Multiplicative ℝ` with `absQuasiNorm` is $2$. -/
@[simp]
theorem absQuasiNorm_sphereArea : absQuasiNorm.sphereArea = 2 := by
  rw [QuasiNorm.sphereArea_def, absQuasiNorm_surfaceMeasure_eq]
  simp only [add_apply, Measure.dirac_apply_of_mem (mem_univ _),
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.one_ne_top, ENNReal.toReal_one]
  norm_num

end RealLineWitness

/-! ### Non-Abelian Heisenberg Witness: `TauCeti.HeisenbergGroup ℝ` -/

section HeisenbergWitness

/-- `TauCeti.HeisenbergGroup ℝ` is genuinely non-abelian: there exist $p, q$ with
$p q \ne q p$. -/
theorem heisenberg_exists_mul_ne_mul_comm :
    ∃ p q : TauCeti.HeisenbergGroup ℝ, p * q ≠ q * p := by
  refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h ↦ ?_⟩
  have hz := congrArg TauCeti.HeisenbergGroup.z h
  norm_num [TauCeti.HeisenbergGroup.mul_z] at hz

/-- The **Korányi–Cygan homogeneous quasi-norm** on `TauCeti.HeisenbergGroup ℝ`. -/
noncomputable def koranyiQuasiNorm : QuasiNorm (TauCeti.HeisenbergGroup ℝ) where
  toFun := TauCeti.HeisenbergGroup.koranyiNorm
  continuous' := by
    have hbz : Continuous (TauCeti.HeisenbergGroup.balancedZ : TauCeti.HeisenbergGroup ℝ → ℝ) :=
      TauCeti.HeisenbergGroup.continuous_z.sub
        ((TauCeti.HeisenbergGroup.continuous_x.mul TauCeti.HeisenbergGroup.continuous_y).div_const
          2)
    change Continuous fun p : TauCeti.HeisenbergGroup ℝ ↦
      √(√((p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * TauCeti.HeisenbergGroup.balancedZ p ^ 2))
    exact (((TauCeti.HeisenbergGroup.continuous_x.pow 2).add
      (TauCeti.HeisenbergGroup.continuous_y.pow 2)).pow 2 |>.add
      (continuous_const.mul (hbz.pow 2))).sqrt.sqrt
  nonneg' := TauCeti.HeisenbergGroup.koranyiNorm_nonneg
  inv' := TauCeti.HeisenbergGroup.koranyiNorm_inv
  dilation_pos' hr p := by
    rw [heisenberg_dilation_eq_koranyi, TauCeti.HeisenbergGroup.koranyiNorm_dilation, abs_of_pos hr]
  eq_zero_of' h := TauCeti.HeisenbergGroup.koranyiNorm_eq_zero_iff.mp h

@[simp, grind =]
theorem koranyiQuasiNorm_apply (p : TauCeti.HeisenbergGroup ℝ) :
    koranyiQuasiNorm p = TauCeti.HeisenbergGroup.koranyiNorm p := rfl

/-- The balanced **Heisenberg box quasi-norm**
$\|(x, y, z)\|_{\mathrm{box}} := \max(|x|, |y|, \sqrt{|z - \tfrac{1}{2}xy|})$ on
`TauCeti.HeisenbergGroup ℝ`. -/
noncomputable def heisenbergBoxQuasiNorm : QuasiNorm (TauCeti.HeisenbergGroup ℝ) where
  toFun p := max (max |p.x| |p.y|) √|TauCeti.HeisenbergGroup.balancedZ p|
  continuous' :=
    let hbz : Continuous (TauCeti.HeisenbergGroup.balancedZ : TauCeti.HeisenbergGroup ℝ → ℝ) :=
      TauCeti.HeisenbergGroup.continuous_z.sub
        ((TauCeti.HeisenbergGroup.continuous_x.mul TauCeti.HeisenbergGroup.continuous_y).div_const
          2)
    (TauCeti.HeisenbergGroup.continuous_x.abs.max
      TauCeti.HeisenbergGroup.continuous_y.abs).max hbz.abs.sqrt
  nonneg' _ := le_max_of_le_right (Real.sqrt_nonneg _)
  inv' p := by simp
  dilation_pos' {r} hr p := by
    rw [heisenberg_dilation_eq_koranyi]
    have hbz : |TauCeti.HeisenbergGroup.balancedZ (TauCeti.HeisenbergGroup.dilation r p)| =
        r ^ 2 * |TauCeti.HeisenbergGroup.balancedZ p| := by
      rw [TauCeti.HeisenbergGroup.balancedZ_dilation, abs_mul, abs_of_nonneg (sq_nonneg r)]
    rw [TauCeti.HeisenbergGroup.dilation_x, TauCeti.HeisenbergGroup.dilation_y, abs_mul, abs_mul,
      abs_of_pos hr, hbz, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le,
      ← mul_max_of_nonneg _ _ hr.le, ← mul_max_of_nonneg _ _ hr.le]
  eq_zero_of' {p} h := by
    have hxy : max |p.x| |p.y| ≤ 0 := (le_max_left _ _).trans_eq h
    have hx : p.x = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hxy) (abs_nonneg _))
    have hy : p.y = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hxy) (abs_nonneg _))
    have hbz0 : TauCeti.HeisenbergGroup.balancedZ p = 0 :=
      abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp
        (le_antisymm ((le_max_right _ _).trans_eq h) (Real.sqrt_nonneg _)))
    have hz : p.z = 0 := by simpa [TauCeti.HeisenbergGroup.balancedZ_def, hx, hy] using hbz0
    ext <;> simp [hx, hy, hz]

@[simp, grind =]
theorem heisenbergBoxQuasiNorm_apply (p : TauCeti.HeisenbergGroup ℝ) :
    heisenbergBoxQuasiNorm p =
      max (max |p.x| |p.y|) √|TauCeti.HeisenbergGroup.balancedZ p| := rfl

/-- `heisenbergBoxQuasiNorm` is distinct from `koranyiQuasiNorm` at `(1, 1, 1/2)`. -/
theorem heisenbergBoxQuasiNorm_ne_koranyiQuasiNorm :
    heisenbergBoxQuasiNorm ≠ koranyiQuasiNorm := by
  intro h
  let p : TauCeti.HeisenbergGroup ℝ := ⟨1, 1, 1 / 2⟩
  have hval := congrFun (congrArg DFunLike.coe h) p
  have hbz : TauCeti.HeisenbergGroup.balancedZ p = 0 := by
    simp [p, TauCeti.HeisenbergGroup.balancedZ_def]
  have hbox : heisenbergBoxQuasiNorm p = 1 := by
    rw [heisenbergBoxQuasiNorm_apply, hbz]
    simp [p]
  have hkor : koranyiQuasiNorm p = √2 := by
    rw [koranyiQuasiNorm_apply, TauCeti.HeisenbergGroup.koranyiNorm_def, hbz]
    have hx : p.x = 1 := rfl
    have hy : p.y = 1 := rfl
    rw [hx, hy]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have h1lt : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Balanced coordinate homeomorphism `TauCeti.HeisenbergGroup ℝ ≃ₜ (ℝ × ℝ × ℝ)` mapping
`p ↦ (p.x, p.y, balancedZ p)`. -/
noncomputable def heisenbergBalancedEquiv : TauCeti.HeisenbergGroup ℝ ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (p.x, p.y, TauCeti.HeisenbergGroup.balancedZ p)
  invFun a := ⟨a.1, a.2.1, a.2.2 + a.1 * a.2.1 / 2⟩
  left_inv p := by
    ext <;> [rfl; rfl; (dsimp only; rw [TauCeti.HeisenbergGroup.balancedZ_def]; ring)]
  right_inv a := by ext <;> simp [TauCeti.HeisenbergGroup.balancedZ_def]
  continuous_toFun :=
    let hbz : Continuous (TauCeti.HeisenbergGroup.balancedZ : TauCeti.HeisenbergGroup ℝ → ℝ) :=
      TauCeti.HeisenbergGroup.continuous_z.sub
        ((TauCeti.HeisenbergGroup.continuous_x.mul TauCeti.HeisenbergGroup.continuous_y).div_const
          2)
    TauCeti.HeisenbergGroup.continuous_x.prodMk (TauCeti.HeisenbergGroup.continuous_y.prodMk hbz)
  continuous_invFun := TauCeti.HeisenbergGroup.continuous_iff.mpr
    ⟨continuous_fst, continuous_fst.comp continuous_snd,
      (continuous_snd.comp continuous_snd).add
        ((continuous_fst.mul (continuous_fst.comp continuous_snd)).div_const 2)⟩

@[simp, grind =]
theorem heisenbergBalancedEquiv_apply (p : TauCeti.HeisenbergGroup ℝ) :
    heisenbergBalancedEquiv p = (p.x, p.y, TauCeti.HeisenbergGroup.balancedZ p) := rfl

@[simp, grind =]
theorem heisenbergBalancedEquiv_symm_apply (a : ℝ × ℝ × ℝ) :
    heisenbergBalancedEquiv.symm a = ⟨a.1, a.2.1, a.2.2 + a.1 * a.2.1 / 2⟩ := rfl

private lemma heisenberg_dilation_symm_balanced (r : ℝ) (a : ℝ × ℝ × ℝ) :
    dilation r (heisenbergBalancedEquiv.symm a) =
      heisenbergBalancedEquiv.symm (r * a.1, r * a.2.1, r ^ 2 * a.2.2) := by
  rw [heisenberg_dilation_eq_koranyi]
  ext <;> [simp; simp; (simp only [TauCeti.HeisenbergGroup.dilation_z,
    heisenbergBalancedEquiv_symm_apply]; ring)]

private lemma map_heisenbergBalancedEquiv_symm_volume :
    Measure.map heisenbergBalancedEquiv.symm (volume : Measure (ℝ × ℝ × ℝ)) =
      haarMeasure (TauCeti.HeisenbergGroup ℝ) := by
  rw [heisenberg_haarMeasure_eq, TauCeti.HeisenbergGroup.haarMeasure_def]
  let T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun a ↦ (a.1, a.2.1, a.2.2 + a.1 * a.2.1 / 2)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add
        ((measurable_fst.mul (measurable_fst.comp measurable_snd)).div_const 2)))
  have hcomp : (heisenbergBalancedEquiv.symm : ℝ × ℝ × ℝ → TauCeti.HeisenbergGroup ℝ) =
      (TauCeti.HeisenbergGroup.homeomorphProd (R := ℝ)).symm ∘ T := by
    ext a <;> simp [T, TauCeti.HeisenbergGroup.homeomorphProd_symm_apply]
  rw [hcomp, ← Measure.map_map
    (TauCeti.HeisenbergGroup.homeomorphProd (R := ℝ)).symm.continuous.measurable hT_meas]
  congr 1
  ext s hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) hT_meas]
  set g : ℝ × ℝ × ℝ → ENNReal := s.indicator 1
  have hg : Measurable g := measurable_one.indicator hs
  rw [Measure.volume_eq_prod,
    lintegral_prod (fun p : ℝ × ℝ × ℝ ↦ g (T p)) (hg.comp hT_meas).aemeasurable,
    lintegral_prod g hg.aemeasurable]
  refine lintegral_congr fun x₁ ↦ ?_
  have hm : Measurable (fun q : ℝ × ℝ ↦ g (T (x₁, q))) :=
    (hg.comp hT_meas).comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod (fun q : ℝ × ℝ ↦ g (T (x₁, q))) hm.aemeasurable,
    lintegral_prod (fun q : ℝ × ℝ ↦ g (x₁, q))
      (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  refine lintegral_congr fun x₂ ↦ ?_
  exact lintegral_add_right_eq_self (fun x₃ : ℝ ↦ g (x₁, x₂, x₃)) (x₁ * x₂ / 2)

/-- Explicit six-face Radon surface measure on the unit quasi-sphere of `heisenbergBoxQuasiNorm`
on `TauCeti.HeisenbergGroup ℝ`, carrying weight $1$ on the four horizontal faces and weight $2$
on the two central faces. -/
noncomputable def heisenbergBoxSurfaceMeasure : Measure (TauCeti.HeisenbergGroup ℝ) :=
  let m : Measure (ℝ × ℝ) := volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
  Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (1, q.1, q.2)) m +
    Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (-1, q.1, q.2)) m +
    Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, 1, q.2)) m +
    Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, -1, q.2)) m +
    (2 : ENNReal) • Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, q.2, 1)) m +
    (2 : ENNReal) • Measure.map (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, q.2, -1)) m

private lemma measurable_face₁ (s : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (s, q.1, q.2)) :=
  heisenbergBalancedEquiv.symm.continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

private lemma measurable_face₂ (s : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, s, q.2)) :=
  heisenbergBalancedEquiv.symm.continuous.measurable.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

private lemma measurable_face₃ (s : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ heisenbergBalancedEquiv.symm (q.1, q.2, s)) :=
  heisenbergBalancedEquiv.symm.continuous.measurable.comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

private lemma map_face_compl_unitSphere {φ : ℝ × ℝ → TauCeti.HeisenbergGroup ℝ} (hφ : Measurable φ)
    (hmem : ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, heisenbergBoxQuasiNorm (φ q) = 1) :
    Measure.map φ (volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1))
      heisenbergBoxQuasiNorm.unitSphereᶜ = 0 := by
  have hmeas := heisenbergBoxQuasiNorm.measurableSet_unitSphere.compl
  rw [Measure.map_apply hφ hmeas, Measure.restrict_apply (hmeas.preimage hφ),
    show φ ⁻¹' heisenbergBoxQuasiNorm.unitSphereᶜ ∩ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) = ∅ by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, QuasiNorm.mem_unitSphere_iff,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hne hq ↦ hne (hmem q hq),
    measure_empty]

private lemma heisenbergBoxSurfaceMeasure_compl_unitSphere :
    heisenbergBoxSurfaceMeasure heisenbergBoxQuasiNorm.unitSphereᶜ = 0 := by
  have hsq : ∀ {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 → √|y| ≤ 1 := fun hy ↦
    (Real.sqrt_le_sqrt (abs_lt.mpr hy).le).trans_eq Real.sqrt_one
  have hf₁ : ∀ {s : ℝ}, |s| = 1 → ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      heisenbergBoxQuasiNorm (heisenbergBalancedEquiv.symm (s, q.1, q.2)) = 1 :=
    fun {s} hs q hq ↦ by
      have hbz : TauCeti.HeisenbergGroup.balancedZ (heisenbergBalancedEquiv.symm (s, q.1, q.2)) =
          q.2 := by simp [TauCeti.HeisenbergGroup.balancedZ_def]
      rw [heisenbergBoxQuasiNorm_apply, hbz]
      simp only [heisenbergBalancedEquiv_symm_apply]
      rw [hs, max_eq_left (abs_lt.mpr hq.1).le, max_eq_left (hsq hq.2)]
  have hf₂ : ∀ {s : ℝ}, |s| = 1 → ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      heisenbergBoxQuasiNorm (heisenbergBalancedEquiv.symm (q.1, s, q.2)) = 1 :=
    fun {s} hs q hq ↦ by
      have hbz : TauCeti.HeisenbergGroup.balancedZ (heisenbergBalancedEquiv.symm (q.1, s, q.2)) =
          q.2 := by simp [TauCeti.HeisenbergGroup.balancedZ_def]
      rw [heisenbergBoxQuasiNorm_apply, hbz]
      simp only [heisenbergBalancedEquiv_symm_apply]
      rw [hs, max_eq_right (abs_lt.mpr hq.1).le, max_eq_left (hsq hq.2)]
  have hf₃ : ∀ {s : ℝ}, |s| = 1 → ∀ q ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      heisenbergBoxQuasiNorm (heisenbergBalancedEquiv.symm (q.1, q.2, s)) = 1 :=
    fun {s} hs q hq ↦ by
      have hbz : TauCeti.HeisenbergGroup.balancedZ (heisenbergBalancedEquiv.symm (q.1, q.2, s)) =
          s := by simp [TauCeti.HeisenbergGroup.balancedZ_def]
      rw [heisenbergBoxQuasiNorm_apply, hbz]
      simp only [heisenbergBalancedEquiv_symm_apply]
      rw [hs, Real.sqrt_one]
      exact max_eq_right (max_le (abs_lt.mpr hq.1).le (abs_lt.mpr hq.2).le)
  have h1 : |(1 : ℝ)| = 1 := by norm_num
  have hm1 : |(-1 : ℝ)| = 1 := by norm_num
  simp only [heisenbergBoxSurfaceMeasure, add_apply, smul_apply, smul_eq_mul,
    map_face_compl_unitSphere (measurable_face₁ 1) (hf₁ h1),
    map_face_compl_unitSphere (measurable_face₁ (-1)) (hf₁ hm1),
    map_face_compl_unitSphere (measurable_face₂ 1) (hf₂ h1),
    map_face_compl_unitSphere (measurable_face₂ (-1)) (hf₂ hm1),
    map_face_compl_unitSphere (measurable_face₃ 1) (hf₃ h1),
    map_face_compl_unitSphere (measurable_face₃ (-1)) (hf₃ hm1), mul_zero, add_zero]

private def sector₁ (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < s * p.1 ∧ |p.2.1| < |p.1| ∧ |p.2.2| < p.1 ^ 2}

private def sector₂ (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < s * p.2.1 ∧ |p.1| < |p.2.1| ∧ |p.2.2| < p.2.1 ^ 2}

private def sector₃ (s : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < s * p.2.2 ∧ p.1 ^ 2 < |p.2.2| ∧ p.2.1 ^ 2 < |p.2.2|}

private lemma measurableSet_sector₁ (s : ℝ) : MeasurableSet (sector₁ s) :=
  ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
    ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_fst.abs).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs (continuous_fst.pow 2)))).measurableSet

private lemma measurableSet_sector₂ (s : ℝ) : MeasurableSet (sector₂ s) :=
  ((isOpen_lt continuous_const
      (continuous_const.mul (continuous_fst.comp continuous_snd))).inter
    ((isOpen_lt continuous_fst.abs (continuous_fst.comp continuous_snd).abs).inter
      (isOpen_lt (continuous_snd.comp continuous_snd).abs
        ((continuous_fst.comp continuous_snd).pow 2)))).measurableSet

private lemma measurableSet_sector₃ (s : ℝ) : MeasurableSet (sector₃ s) :=
  ((isOpen_lt continuous_const
      (continuous_const.mul (continuous_snd.comp continuous_snd))).inter
    ((isOpen_lt (continuous_fst.pow 2) (continuous_snd.comp continuous_snd).abs).inter
      (isOpen_lt ((continuous_fst.comp continuous_snd).pow 2)
        (continuous_snd.comp continuous_snd).abs))).measurableSet

private lemma volume_eq_zero_snd_fst {h : ℝ → ℝ} (hh : Measurable h) :
    volume ({p : ℝ × ℝ × ℝ | p.2.1 = h p.1}) = 0 := by
  set S : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = h p.1}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) (hh.comp measurable_fst)
  rw [← lintegral_indicator_one hS, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_one.indicator hS).aemeasurable]
  have hzero : ∀ x₁ : ℝ, ∫⁻ q : ℝ × ℝ, S.indicator 1 (x₁, q) = 0 := fun x₁ ↦ by
    rw [show (fun q : ℝ × ℝ ↦ S.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (x₁, q)) =
        (({h x₁} : Set ℝ) ×ˢ (univ : Set ℝ)).indicator 1 by
        ext ⟨x₂, _⟩; by_cases hx : x₂ = h x₁ <;> simp [S, hx],
      lintegral_indicator_one ((measurableSet_singleton _).prod MeasurableSet.univ),
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  simp [hzero]

private lemma volume_eq_zero_snd_snd {h : ℝ × ℝ → ℝ} (hh : Measurable h) :
    volume ({p : ℝ × ℝ × ℝ | p.2.2 = h (p.1, p.2.1)}) = 0 := by
  set S : Set (ℝ × ℝ × ℝ) := {p | p.2.2 = h (p.1, p.2.1)}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun (measurable_snd.comp measurable_snd)
      (hh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  rw [← lintegral_indicator_one hS, Measure.volume_eq_prod,
    lintegral_prod _ (measurable_one.indicator hS).aemeasurable]
  have hzero : ∀ x₁ : ℝ, ∫⁻ q : ℝ × ℝ, S.indicator 1 (x₁, q) = 0 := fun x₁ ↦ by
    have hm : Measurable (fun q : ℝ × ℝ ↦ S.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (x₁, q)) :=
      (measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id)
    rw [Measure.volume_eq_prod,
      lintegral_prod (fun q : ℝ × ℝ ↦ S.indicator 1 (x₁, q)) hm.aemeasurable]
    have hinner : ∀ x₂ : ℝ, ∫⁻ x₃ : ℝ, S.indicator 1 (x₁, x₂, x₃) = 0 := fun x₂ ↦ by
      rw [show (fun x₃ : ℝ ↦ S.indicator (1 : ℝ × ℝ × ℝ → ENNReal) (x₁, x₂, x₃)) =
          ({h (x₁, x₂)} : Set ℝ).indicator 1 by
          ext x₃; by_cases hx : x₃ = h (x₁, x₂) <;> simp [S, hx],
        lintegral_indicator_one (measurableSet_singleton _), Real.volume_singleton]
    simp [hinner]
  simp [hzero]

private lemma volume_compl_sectors_eq_zero :
    volume (sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1 ∪ sector₂ (-1) ∪
      sector₃ 1 ∪ sector₃ (-1))ᶜ = 0 := by
  set N : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 = 0} ∪ {p | p.2.1 = 0} ∪ {p | p.2.1 = p.1} ∪ {p | p.2.1 = -p.1} ∪
    {p | p.2.2 = 0} ∪ {p | p.2.2 = p.1 ^ 2} ∪ {p | p.2.2 = -(p.1 ^ 2)} ∪
    {p | p.2.2 = p.2.1 ^ 2} ∪ {p | p.2.2 = -(p.2.1 ^ 2)}
  have hsub : (sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1 ∪ sector₂ (-1) ∪
      sector₃ 1 ∪ sector₃ (-1))ᶜ ⊆ N := by
    intro p hp; by_contra hpN
    simp only [N, mem_union, mem_ofPred_eq, not_or] at hpN
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h12p⟩, h12n⟩, h3⟩, h31p⟩, h31n⟩, h32p⟩, h32n⟩ := hpN
    have hab : |p.1| ≠ |p.2.1| := fun h ↦
      (abs_eq_abs.mp h).elim (fun e ↦ h12p e.symm) (fun e ↦ h12n (by linarith))
    have hac : p.1 ^ 2 ≠ |p.2.2| := fun h ↦ (eq_or_eq_neg_of_abs_eq h.symm).elim h31p h31n
    have hbc : p.2.1 ^ 2 ≠ |p.2.2| := fun h ↦ (eq_or_eq_neg_of_abs_eq h.symm).elim h32p h32n
    apply hp
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hlt2 : p.1 ^ 2 < p.2.1 ^ 2 := by
        rw [← sq_abs p.1, ← sq_abs p.2.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.1]) hlt
      rcases lt_or_gt_of_ne hbc with h23 | h32
      · rcases lt_or_gt_of_ne h3 with _ | _
        · exact Or.inr ⟨by linarith, hlt2.trans h23, h23⟩
        · exact Or.inl (Or.inr ⟨by linarith, hlt2.trans h23, h23⟩)
      · rcases lt_or_gt_of_ne h2 with _ | _
        · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hlt, h32⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hlt, h32⟩)))
    · have hgt2 : p.2.1 ^ 2 < p.1 ^ 2 := by
        rw [← sq_abs p.1, ← sq_abs p.2.1]; exact sq_lt_sq' (by linarith [abs_nonneg p.2.1]) hgt
      rcases lt_or_gt_of_ne hac with h13 | h31
      · rcases lt_or_gt_of_ne h3 with _ | _
        · exact Or.inr ⟨by linarith, h13, hgt2.trans h13⟩
        · exact Or.inl (Or.inr ⟨by linarith, h13, hgt2.trans h13⟩)
      · rcases lt_or_gt_of_ne h1 with _ | _
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hgt, h31⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith, hgt, h31⟩))))
  refine measure_mono_null hsub ?_
  have h01 : volume ({p : ℝ × ℝ × ℝ | p.1 = 0}) = 0 := by
    rw [show {p : ℝ × ℝ × ℝ | p.1 = 0} = ({(0 : ℝ)} : Set ℝ) ×ˢ univ by ext p; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null (measure_union_null (measure_union_null h01
      (volume_eq_zero_snd_fst (h := fun _ ↦ (0 : ℝ)) measurable_const))
      (volume_eq_zero_snd_fst (h := id) measurable_id))
      (volume_eq_zero_snd_fst (h := fun x ↦ -x) measurable_neg))
      (volume_eq_zero_snd_snd (h := fun _ ↦ (0 : ℝ)) measurable_const))
      (volume_eq_zero_snd_snd (h := fun q ↦ q.1 ^ 2) (measurable_fst.pow_const 2)))
      (volume_eq_zero_snd_snd (h := fun q ↦ -(q.1 ^ 2)) (measurable_fst.pow_const 2).neg))
      (volume_eq_zero_snd_snd (h := fun q ↦ q.2 ^ 2) (measurable_snd.pow_const 2)))
      (volume_eq_zero_snd_snd (h := fun q ↦ -(q.2 ^ 2)) (measurable_snd.pow_const 2).neg)

private lemma setLIntegral_Ioo_neg_self {a : ℝ} (ha : 0 < a) (h : ℝ → ENNReal) :
    ∫⁻ y in Ioo (-a) a, h y = ENNReal.ofReal a * ∫⁻ u in Ioo (-1 : ℝ) 1, h (a * u) := by
  have himg : (fun u : ℝ ↦ a * u) '' Ioo (-1 : ℝ) 1 = Ioo (-a) a := by
    ext y
    refine ⟨fun ⟨u, ⟨hu1, hu2⟩, hy⟩ ↦ hy ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy1, hy2⟩ ↦
      ⟨a⁻¹ * y, ⟨by rw [inv_mul_eq_div, lt_div_iff₀ ha]; linarith,
        by rw [inv_mul_eq_div, div_lt_iff₀ ha]; linarith⟩, mul_inv_cancel_left₀ ha.ne' y⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (-1 : ℝ) 1)
    (f := fun u : ℝ ↦ a * u) (f' := fun _ ↦ a) measurableSet_Ioo
    (fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul a).hasDerivWithinAt)
    (mul_right_injective₀ ha.ne').injOn h
  rw [himg, abs_of_pos ha, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
  exact h

private lemma setLIntegral_Ioi_mul_sign {s : ℝ} (hs : s = 1 ∨ s = -1) (h : ℝ → ENNReal) :
    ∫⁻ x in {x : ℝ | 0 < s * x}, h x = ∫⁻ r in Ioi (0 : ℝ), h (s * r) := by
  rcases hs with rfl | rfl
  · simp [Ioi_def]
  · rw [show {x : ℝ | 0 < (-1 : ℝ) * x} = Iio (0 : ℝ) by ext x; simp [mem_Iio],
      ← setLIntegral_Ioi_neg_real h]; simp

private lemma setLIntegral_Ioi_sq (h : ℝ → ENNReal) :
    ∫⁻ z in Ioi (0 : ℝ), h z = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * h (r ^ 2) := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext z
    exact ⟨fun ⟨_, hr, hz⟩ ↦ hz ▸ sq_pos_of_pos hr,
      fun hz ↦ ⟨√z, Real.sqrt_pos.mpr hz, Real.sq_sqrt (le_of_lt hz)⟩⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r) measurableSet_Ioi
    (fun r _ ↦ by
      have hmul : HasDerivAt (fun x : ℝ ↦ x * x) (1 * r + r * 1) r :=
        (hasDerivAt_id' r).mul (hasDerivAt_id' r)
      simpa [sq, two_mul] using hmul.hasDerivWithinAt)
    (fun _ hr₁ _ hr₂ heq ↦ by nlinarith [mem_Ioi.mp hr₁, mem_Ioi.mp hr₂]) h
  rw [himg] at h; rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [abs_of_pos (mul_pos zero_lt_two hr)]

private lemma setLIntegral_fiber_box {s : ℝ} (hs : s = 1 ∨ s = -1)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha_pos : ∀ r > 0, 0 < a (s * r)) (hb_pos : ∀ r > 0, 0 < b (s * r))
    {g : ℝ × ℝ × ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ p in {p : ℝ × ℝ × ℝ | 0 < s * p.1 ∧ |p.2.1| < a p.1 ∧ |p.2.2| < b p.1}, g p =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (a (s * r) * b (s * r)) *
        ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
          g (s * r, a (s * r) * q.1, b (s * r) * q.2) := by
  set S : Set (ℝ × ℝ × ℝ) := {p | 0 < s * p.1 ∧ |p.2.1| < a p.1 ∧ |p.2.2| < b p.1}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).abs (ha.comp continuous_fst)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).abs
          (hb.comp continuous_fst)))).measurableSet
  have hind : Measurable (S.indicator g) := hg.indicator hS
  rw [← lintegral_indicator hS, Measure.volume_eq_prod, lintegral_prod _ hind.aemeasurable]
  have houter : (fun x₁ : ℝ ↦ ∫⁻ q : ℝ × ℝ, S.indicator g (x₁, q)) =
      {x : ℝ | 0 < s * x}.indicator (fun x₁ : ℝ ↦
        ∫⁻ x₂ in Ioo (-a x₁) (a x₁), ∫⁻ x₃ in Ioo (-b x₁) (b x₁), g (x₁, x₂, x₃)) := by
    ext x₁
    by_cases hx₁ : 0 < s * x₁
    · have hm : Measurable (fun q : ℝ × ℝ ↦ S.indicator g (x₁, q)) :=
        hind.comp (measurable_const.prodMk measurable_id)
      rw [indicator_of_mem hx₁, Measure.volume_eq_prod,
        lintegral_prod (fun q : ℝ × ℝ ↦ S.indicator g (x₁, q)) hm.aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x₂ ↦ ?_
      by_cases hx₂ : x₂ ∈ Ioo (-a x₁) (a x₁)
      · rw [indicator_of_mem hx₂, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun x₃ ↦ ?_
        by_cases hx₃ : x₃ ∈ Ioo (-b x₁) (b x₁)
        · rw [indicator_of_mem hx₃,
            indicator_of_mem (show (x₁, x₂, x₃) ∈ S from ⟨hx₁, abs_lt.mpr hx₂, abs_lt.mpr hx₃⟩)]
        · rw [indicator_of_notMem hx₃,
            indicator_of_notMem (show (x₁, x₂, x₃) ∉ S from fun hm ↦ hx₃ (abs_lt.mp hm.2.2))]
      · rw [indicator_of_notMem hx₂]
        simp [fun x₃ ↦ indicator_of_notMem (show (x₁, x₂, x₃) ∉ S from fun hm ↦
          hx₂ (abs_lt.mp hm.2.1)) g]
    · rw [indicator_of_notMem hx₁]
      simp [fun q : ℝ × ℝ ↦ indicator_of_notMem (show (x₁, q) ∉ S from fun hm ↦ hx₁ hm.1) g]
  have hmeas_sign : MeasurableSet {x : ℝ | 0 < s * x} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
  rw [houter, lintegral_indicator hmeas_sign, setLIntegral_Ioi_mul_sign hs]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have ha' := ha_pos r hr
  have hb' := hb_pos r hr
  rw [setLIntegral_Ioo_neg_self ha']
  simp_rw [setLIntegral_Ioo_neg_self hb']
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul ha'.le]
  congr 1
  have hg_sub : Measurable (fun q : ℝ × ℝ ↦ g (s * r, a (s * r) * q.1, b (s * r) * q.2)) :=
    hg.comp (measurable_const.prodMk
      ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hg_sub.aemeasurable]

private lemma setLIntegral_preimage_of_measurePreserving {e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ)}
    (he : MeasurePreserving e volume volume) {s t : Set (ℝ × ℝ × ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hpre : e ⁻¹' s = t) (g : ℝ × ℝ × ℝ → ENNReal) :
    ∫⁻ p in s, g p = ∫⁻ p in t, g (e p) := by
  rw [← lintegral_indicator hs, ← he.lintegral_comp_emb e.measurableEmbedding,
    ← lintegral_indicator ht]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ t
  · rw [indicator_of_mem hp, indicator_of_mem (show e p ∈ s by rwa [← hpre] at hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show e p ∉ s by rwa [← hpre] at hp)]

private lemma setLIntegral_sector₁ {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℝ × ℝ × ℝ → ENNReal}
    (hg : Measurable g) :
    ∫⁻ p in sector₁ s, g p =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
        ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * s, r * q.1, r ^ 2 * q.2) := by
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hssq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [show sector₁ s = {p : ℝ × ℝ × ℝ | 0 < s * p.1 ∧ |p.2.1| < |p.1| ∧ |p.2.2| < p.1 ^ 2} from
      rfl,
    setLIntegral_fiber_box hs continuous_abs (continuous_pow 2)
      (fun r hr ↦ by rw [abs_mul, hsabs, one_mul, abs_of_pos hr]; exact hr)
      (fun r hr ↦ by rw [mul_pow, hssq, one_mul]; exact sq_pos_of_pos hr) hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := hr
  rw [abs_mul, hsabs, one_mul, abs_of_pos hrpos, mul_pow, hssq, one_mul,
    show r * r ^ 2 = r ^ (4 - 1 : ℝ) by
      rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
    mul_comm s r]

private lemma setLIntegral_sector₂ {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℝ × ℝ × ℝ → ENNReal}
    (hg : Measurable g) :
    ∫⁻ p in sector₂ s, g p =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
        ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * s, r ^ 2 * q.2) := by
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc)
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).comp
      (((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).prod (MeasurePreserving.id (volume : Measure ℝ))).comp
        (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).symm)
  rw [setLIntegral_preimage_of_measurePreserving he (measurableSet_sector₂ s)
    (measurableSet_sector₁ s) (by ext ⟨_, _, _⟩; rfl),
    setLIntegral_sector₁ hs (g := fun p ↦ g (e p)) (hg.comp e.measurable)]
  rfl

private lemma setLIntegral_sector₃ {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℝ × ℝ × ℝ → ENNReal}
    (hg : Measurable g) :
    ∫⁻ p in sector₃ s, g p =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
        ((2 : ENNReal) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * q.2, r ^ 2 * s)) := by
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let e : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) := MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ).prod (volume : Measure ℝ)))
  set S' : Set (ℝ × ℝ × ℝ) :=
    {p | 0 < s * p.1 ∧ |p.2.1| < √|p.1| ∧ |p.2.2| < √|p.1|}
  have hS' : MeasurableSet S' :=
    ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_fst.abs.sqrt).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).abs
          continuous_fst.abs.sqrt))).measurableSet
  have hpre : e ⁻¹' sector₃ s = S' := by
    ext ⟨z, x₁, x₂⟩
    change 0 < s * z ∧ x₁ ^ 2 < |z| ∧ x₂ ^ 2 < |z| ↔
      0 < s * z ∧ |x₁| < √|z| ∧ |x₂| < √|z|
    rw [Real.lt_sqrt (abs_nonneg x₁), Real.lt_sqrt (abs_nonneg x₂), sq_abs, sq_abs]
  rw [setLIntegral_preimage_of_measurePreserving he (measurableSet_sector₃ s) hS' hpre,
    setLIntegral_fiber_box hs continuous_abs.sqrt continuous_abs.sqrt
      (fun r hr ↦ Real.sqrt_pos.mpr (by rw [abs_mul, hsabs, one_mul, abs_of_pos hr]; exact hr))
      (fun r hr ↦ Real.sqrt_pos.mpr (by rw [abs_mul, hsabs, one_mul, abs_of_pos hr]; exact hr))
      (g := fun p ↦ g (e p)) (hg.comp e.measurable),
    setLIntegral_Ioi_sq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hrpos : 0 < r := hr
  rw [abs_mul, hsabs, one_mul, abs_of_pos (sq_pos_of_pos hrpos), Real.sqrt_sq hrpos.le,
    ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hrpos.le),
    show ENNReal.ofReal (2 * r * (r * r)) = ENNReal.ofReal (r ^ (4 - 1 : ℝ)) * (2 : ENNReal) by
      rw [show (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (pow_nonneg hrpos.le 3)]
      congr 1; ring,
    mul_assoc, mul_comm s (r ^ 2)]
  rfl

private lemma lintegral_eq_polar_heisenbergBalanced
    {f : TauCeti.HeisenbergGroup ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂haarMeasure (TauCeti.HeisenbergGroup ℝ) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (homDim (TauCeti.HeisenbergGroup ℝ) - 1)) *
          ∫⁻ y, f (dilation r y) ∂heisenbergBoxSurfaceMeasure := by
  set g : ℝ × ℝ × ℝ → ENNReal := fun p ↦ f (heisenbergBalancedEquiv.symm p)
  have hg : Measurable g := hf.comp heisenbergBalancedEquiv.symm.continuous.measurable
  rw [← map_heisenbergBalancedEquiv_symm_volume,
    lintegral_map hf heisenbergBalancedEquiv.symm.continuous.measurable, homDim_heisenberg]
  set U := sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1 ∪ sector₂ (-1) ∪ sector₃ 1 ∪ sector₃ (-1)
  have hU : MeasurableSet U :=
    (((((measurableSet_sector₁ 1).union (measurableSet_sector₁ (-1))).union
      (measurableSet_sector₂ 1)).union (measurableSet_sector₂ (-1))).union
      (measurableSet_sector₃ 1)).union (measurableSet_sector₃ (-1))
  have hd1 : Disjoint (sector₁ 1) (sector₁ (-1)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.1]
  have hd2 : Disjoint (sector₁ 1 ∪ sector₁ (-1)) (sector₂ 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by rcases h1 with h | h <;> linarith [h.2.1, h2.2.1]
  have hd3 : Disjoint (sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1) (sector₂ (-1)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with (h | h) | h <;> linarith [h.2.1, h2.2.1, h.1, h2.1]
  have hd4 : Disjoint (sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1 ∪ sector₂ (-1)) (sector₃ 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with ((h | h) | h) | h <;> linarith [h.2.2, h2.2.1, h2.2.2]
  have hd5 : Disjoint (sector₁ 1 ∪ sector₁ (-1) ∪ sector₂ 1 ∪ sector₂ (-1) ∪ sector₃ 1)
      (sector₃ (-1)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with (((h | h) | h) | h) | h <;> linarith [h.2.2, h2.2.1, h2.2.2, h.1, h2.1]
  have hsplit : ∫⁻ p, g p =
      (∫⁻ p in sector₁ 1, g p) + (∫⁻ p in sector₁ (-1), g p) +
      (∫⁻ p in sector₂ 1, g p) + (∫⁻ p in sector₂ (-1), g p) +
      (∫⁻ p in sector₃ 1, g p) + (∫⁻ p in sector₃ (-1), g p) := by
    rw [← lintegral_add_compl g hU, setLIntegral_measure_zero Uᶜ g volume_compl_sectors_eq_zero,
      add_zero]
    simp only [U,
      lintegral_union (measurableSet_sector₃ (-1)) hd5,
      lintegral_union (measurableSet_sector₃ 1) hd4,
      lintegral_union (measurableSet_sector₂ (-1)) hd3,
      lintegral_union (measurableSet_sector₂ 1) hd2,
      lintegral_union (measurableSet_sector₁ (-1)) hd1]
  let m : Measure (ℝ × ℝ) := volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
  have hfm : ∀ {c : ENNReal} {φ : ℝ × ℝ → TauCeti.HeisenbergGroup ℝ}, Measurable φ →
      Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
        (c * ∫⁻ q, f (dilation r (φ q)) ∂m)) := fun {c φ} hφ ↦
    ((measurable_id.pow_const _).ennreal_ofReal).mul (measurable_const.mul
      ((hf.comp (measurable_dilation_prod.comp
        (measurable_fst.prodMk (hφ.comp measurable_snd)))).lintegral_prod_right'))
  let F (c : ENNReal) (φ : ℝ × ℝ → TauCeti.HeisenbergGroup ℝ) (r : ℝ) : ENNReal :=
    ENNReal.ofReal (r ^ (4 - 1 : ℝ)) * (c * ∫⁻ q, f (dilation r (φ q)) ∂m)
  have hm1 := hfm (c := 1) (measurable_face₁ 1)
  have hm2 := hfm (c := 1) (measurable_face₁ (-1))
  have hm3 := hfm (c := 1) (measurable_face₂ 1)
  have hm4 := hfm (c := 1) (measurable_face₂ (-1))
  have hm5 := hfm (c := 2) (measurable_face₃ 1)
  rw [hsplit,
    setLIntegral_sector₁ (Or.inl rfl) hg, setLIntegral_sector₁ (Or.inr rfl) hg,
    setLIntegral_sector₂ (Or.inl rfl) hg, setLIntegral_sector₂ (Or.inr rfl) hg,
    setLIntegral_sector₃ (Or.inl rfl) hg, setLIntegral_sector₃ (Or.inr rfl) hg]
  have hcast :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * 1, r * q.1, r ^ 2 * q.2)) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * (-1), r * q.1, r ^ 2 * q.2)) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * 1, r ^ 2 * q.2)) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * (-1), r ^ 2 * q.2)) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) * ((2 : ENNReal) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * q.2, r ^ 2 * 1))) +
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (4 - 1 : ℝ)) * ((2 : ENNReal) *
          ∫⁻ q in Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, g (r * q.1, r * q.2, r ^ 2 * (-1)))) =
      (∫⁻ r in Ioi (0 : ℝ), F 1 (fun q ↦ heisenbergBalancedEquiv.symm (1, q.1, q.2)) r) +
      (∫⁻ r in Ioi (0 : ℝ), F 1 (fun q ↦ heisenbergBalancedEquiv.symm (-1, q.1, q.2)) r) +
      (∫⁻ r in Ioi (0 : ℝ), F 1 (fun q ↦ heisenbergBalancedEquiv.symm (q.1, 1, q.2)) r) +
      (∫⁻ r in Ioi (0 : ℝ), F 1 (fun q ↦ heisenbergBalancedEquiv.symm (q.1, -1, q.2)) r) +
      (∫⁻ r in Ioi (0 : ℝ), F 2 (fun q ↦ heisenbergBalancedEquiv.symm (q.1, q.2, 1)) r) +
      (∫⁻ r in Ioi (0 : ℝ), F 2 (fun q ↦ heisenbergBalancedEquiv.symm (q.1, q.2, -1)) r) := by
    simp only [F, one_mul, m, g, heisenberg_dilation_symm_balanced]
  rw [hcast, ← lintegral_add_left hm1,
    ← lintegral_add_left (show Measurable (fun r ↦ F 1 _ r + F 1 _ r) from hm1.add hm2),
    ← lintegral_add_left (show Measurable (fun r ↦ F 1 _ r + F 1 _ r + F 1 _ r) from
      (hm1.add hm2).add hm3),
    ← lintegral_add_left (show Measurable (fun r ↦ F 1 _ r + F 1 _ r + F 1 _ r + F 1 _ r) from
      ((hm1.add hm2).add hm3).add hm4),
    ← lintegral_add_left (show Measurable (fun r ↦ F 1 _ r + F 1 _ r + F 1 _ r + F 1 _ r +
      F 2 _ r) from (((hm1.add hm2).add hm3).add hm4).add hm5)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hfr : Measurable (fun y : TauCeti.HeisenbergGroup ℝ ↦ f (dilation r y)) :=
    hf.comp (measurable_dilation_right r)
  simp only [heisenbergBoxSurfaceMeasure, lintegral_add_measure, lintegral_smul_measure,
    smul_eq_mul, lintegral_map hfr (measurable_face₁ 1), lintegral_map hfr (measurable_face₁ (-1)),
    lintegral_map hfr (measurable_face₂ 1), lintegral_map hfr (measurable_face₂ (-1)),
    lintegral_map hfr (measurable_face₃ 1), lintegral_map hfr (measurable_face₃ (-1)),
    mul_add, F, one_mul, m]

/-- On `TauCeti.HeisenbergGroup ℝ` with `heisenbergBoxQuasiNorm`, the unique Folland–Stein Radon
surface measure coincides with the explicit six-face measure `heisenbergBoxSurfaceMeasure`. -/
theorem heisenbergBoxQuasiNorm_surfaceMeasure_eq :
    heisenbergBoxQuasiNorm.surfaceMeasure = heisenbergBoxSurfaceMeasure := by
  have _ : Nontrivial (TauCeti.HeisenbergGroup ℝ) := nontrivial_heisenberg
  exact QuasiNorm.surfaceMeasure_unique_of_lintegral_eq_polar heisenbergBoxQuasiNorm
    (haarMeasure (TauCeti.HeisenbergGroup ℝ))
    heisenbergBoxQuasiNorm.surfaceMeasure heisenbergBoxSurfaceMeasure
    heisenbergBoxQuasiNorm.surfaceMeasure_compl_unitSphere
    heisenbergBoxSurfaceMeasure_compl_unitSphere
    (fun _ hf ↦ heisenbergBoxQuasiNorm.lintegral_eq_polar hf)
    (fun _ hf ↦ lintegral_eq_polar_heisenbergBalanced hf)

private lemma map_face_univ {φ : ℝ × ℝ → TauCeti.HeisenbergGroup ℝ} (hφ : Measurable φ) :
    Measure.map φ (volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) univ = 4 := by
  rw [Measure.map_apply hφ MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-- The unit quasi-sphere surface area of `TauCeti.HeisenbergGroup ℝ` with
`heisenbergBoxQuasiNorm` is $32$. -/
@[simp]
theorem heisenbergBoxQuasiNorm_sphereArea : heisenbergBoxQuasiNorm.sphereArea = 32 := by
  rw [QuasiNorm.sphereArea_def, heisenbergBoxQuasiNorm_surfaceMeasure_eq]
  simp only [heisenbergBoxSurfaceMeasure, add_apply, smul_apply, smul_eq_mul,
    map_face_univ (measurable_face₁ 1), map_face_univ (measurable_face₁ (-1)),
    map_face_univ (measurable_face₂ 1), map_face_univ (measurable_face₂ (-1)),
    map_face_univ (measurable_face₃ 1), map_face_univ (measurable_face₃ (-1))]
  norm_num

/-- Topological homeomorphism `TauCeti.HeisenbergGroup ℝ ≃ₜ WithKoranyiMetric` showing that the
Korányi–Cygan metric induces the standard Euclidean/manifold topology on `HeisenbergGroup ℝ`. -/
noncomputable def toKoranyiHomeomorph :
    TauCeti.HeisenbergGroup ℝ ≃ₜ TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  (TauCeti.HeisenbergGroup.homeomorphProd (R := ℝ)).trans
    TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm

@[simp, grind =]
theorem toKoranyiHomeomorph_apply (p : TauCeti.HeisenbergGroup ℝ) :
    toKoranyiHomeomorph p = TauCeti.HeisenbergGroup.toKoranyi p := by
  simp [toKoranyiHomeomorph]

@[simp, grind =]
theorem toKoranyiHomeomorph_symm_apply (p : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    toKoranyiHomeomorph.symm p = TauCeti.HeisenbergGroup.ofKoranyi p := by
  apply TauCeti.HeisenbergGroup.toKoranyi.injective
  rw [← toKoranyiHomeomorph_apply, toKoranyiHomeomorph.apply_symm_apply,
    TauCeti.HeisenbergGroup.toKoranyi_ofKoranyi]

/-- Equipped with the left-invariant Korányi–Cygan metric, `WithKoranyiMetric` is a proper metric
space (every closed metric ball is compact). -/
scoped instance instProperSpaceWithKoranyiMetric :
    ProperSpace TauCeti.HeisenbergGroup.WithKoranyiMetric where
  isCompact_closedBall p r := by
    have himg : Metric.closedBall p r =
        (fun q : TauCeti.HeisenbergGroup ℝ ↦ p * toKoranyiHomeomorph q) ''
          koranyiQuasiNorm.closedBall r := by
      ext z
      simp only [Metric.mem_closedBall, Set.mem_image, QuasiNorm.mem_closedBall_iff,
        koranyiQuasiNorm_apply, toKoranyiHomeomorph_apply]
      constructor
      · intro hz
        refine ⟨(TauCeti.HeisenbergGroup.ofKoranyi p)⁻¹ * TauCeti.HeisenbergGroup.ofKoranyi z, ?_,
          ?_⟩
        · rwa [dist_comm, TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def] at hz
        · apply TauCeti.HeisenbergGroup.ofKoranyi.injective
          simp [mul_inv_cancel_left]
      · rintro ⟨q, hq, rfl⟩
        rw [dist_comm, TauCeti.HeisenbergGroup.dist_withKoranyiMetric_def]
        simpa [inv_mul_cancel_left] using hq
    rw [himg]
    exact (koranyiQuasiNorm.isCompact_closedBall r).image
      ((TauCeti.HeisenbergGroup.isometry_mul_left p).continuous.comp toKoranyiHomeomorph.continuous)

/-- `TauCeti.HeisenbergGroup ℝ` is nontrivial as a scoped typeclass instance. -/
scoped instance instNontrivialHeisenbergReal :
    Nontrivial (TauCeti.HeisenbergGroup ℝ) := nontrivial_heisenberg

/-- Scoped Borel measurable space on `WithKoranyiMetric`. -/
noncomputable scoped instance instMeasurableSpaceWithKoranyiMetric :
    MeasurableSpace TauCeti.HeisenbergGroup.WithKoranyiMetric :=
  borel TauCeti.HeisenbergGroup.WithKoranyiMetric

/-- `WithKoranyiMetric` carries the Borel $\sigma$-algebra of the Korányi metric topology. -/
scoped instance instBorelSpaceWithKoranyiMetric :
    BorelSpace TauCeti.HeisenbergGroup.WithKoranyiMetric := ⟨rfl⟩

end HeisenbergWitness

/-! ### Hypothesis-Sharpness Counterexamples -/

section SharpnessWitnesses

/-- In dimension $0$ (`Multiplicative (Fin 0 → ℝ)`), the identity singleton has Haar measure $1$,
showing that `[Nontrivial G]` is sharp in `haarMeasure_singleton_one`. -/
theorem haarMeasure_singleton_one_multiplicative_fin_zero :
    haarMeasure (Multiplicative (Fin 0 → ℝ)) ({1} : Set (Multiplicative (Fin 0 → ℝ))) = 1 := by
  have huniv : ({1} : Set (Multiplicative (Fin 0 → ℝ))) = Set.univ := by
    ext x; simp [Subsingleton.elim x 1]
  have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ : Fin 0 ↦ (Set.univ : Set ℝ) := by
    simp
  rw [huniv, haarMeasure_def, Measure.map_apply
    (coords (G := Multiplicative (Fin 0 → ℝ))).symm.continuous.measurable MeasurableSet.univ,
    preimage_univ, hpi, volume_pi_pi]
  simp

/-- In dimension $0$, the Folland–Stein surface measure vanishes identically, showing that
`[Nontrivial G]` is sharp in `QuasiNorm.surfaceMeasure_univ_pos`. -/
theorem surfaceMeasure_multiplicative_fin_zero :
    (canonicalQuasiNorm (Multiplicative (Fin 0 → ℝ))).surfaceMeasure = 0 := by
  rw [QuasiNorm.surfaceMeasure_def, homDim_multiplicative_pi, Nat.cast_zero, ENNReal.ofReal_zero,
    zero_smul]

/-- Replacing `balancedZ p` by `p.z` in the Heisenberg box gauge breaks inversion symmetry
`QuasiNorm.inv'` at `⟨2, 2, -4⟩`. -/
theorem heisenberg_unbalancedBox_inv_ne :
    ∃ p : TauCeti.HeisenbergGroup ℝ,
      max (max |p⁻¹.x| |p⁻¹.y|) √|p⁻¹.z| ≠ max (max |p.x| |p.y|) √|p.z| := by
  refine ⟨⟨2, 2, -4⟩, fun h ↦ ?_⟩
  simp only [TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
    TauCeti.HeisenbergGroup.inv_z] at h
  norm_num at h
  have h8 : (2 : ℝ) < √8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, max_self, max_eq_right h8.le] at h
  linarith

end SharpnessWitnesses

end HomogeneousGroup
