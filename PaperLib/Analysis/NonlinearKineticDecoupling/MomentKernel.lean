module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MomentProj
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Anisotropic Bump Kernels, Convolution Freezing, and Lifted Slice Decoupling

Harmonic-analytic kernel, convolution-freezing, and coordinate-slicing infrastructure for the
Bourgain–Demeter–Guth moment-curve decoupling proof: diagonal coordinate rescaling, smooth unit
bumps and anisotropic box/Frenet-tube reproducing kernels, finite-sum Minkowski and convolution
Hölder inequalities, global convolution freezing decomposition, and lifted last-`r` slice
decoupling.

## Main declarations

- Diagonal scaling & kernels: `MeasureTheory.momentScaleEquiv`,
  `MeasureTheory.momentScaleEquiv_apply`, `MeasureTheory.momentScaleEquiv_symm_apply`,
  `MeasureTheory.adjoint_momentScaleEquiv`, `MeasureTheory.det_momentScaleEquiv`,
  `MeasureTheory.abs_det_momentScaleEquiv`, `MeasureTheory.momentUnitBump1D`,
  `MeasureTheory.schwartzProdBump`, `MeasureTheory.schwartzUnitKernel`,
  `MeasureTheory.schwartzBoxKernel`, `MeasureTheory.schwartzBoxKernel_def`,
  `MeasureTheory.momentFactorialEquiv`, `MeasureTheory.momentFrenetKernel`,
  `MeasureTheory.momentFrenetKernel_def`, `MeasureTheory.momentTubeKernel`,
  `MeasureTheory.isClosed_momentFrenetBall`, `MeasureTheory.isClosed_momentTube`,
  `MeasureTheory.tsupport_fourier_schwartzTranslate`, `MeasureTheory.eLpNorm_schwartzTranslate`,
  `MeasureTheory.tsupport_fourier_pairing_subset`.
- Minkowski & convolution bounds: `MeasureTheory.lintegral_sum_rpow_le`,
  `MeasureTheory.rpow_norm_convolution_le`, `MeasureTheory.exists_boxKernel_envelope_decomp`.
- Coordinate splitting & lifted slice decoupling: `MeasureTheory.momentSplitEquiv`,
  `MeasureTheory.momentSplitEquiv_snd`, `MeasureTheory.momentLastProj_momentSplitEquiv_symm`,
  `MeasureTheory.inner_momentSplitEquiv_symm`, `MeasureTheory.volume_preserving_momentSplitEquiv`,
  `MeasureTheory.volume_preserving_momentSplitEquiv_symm`, `MeasureTheory.schwartzLastSlice`,
  `MeasureTheory.schwartzLastSlice_apply`,
  `MeasureTheory.tsupport_fourier_schwartzLastSlice_subset`,
  `MeasureTheory.lifted_decoupling_of_slice`.
-/

@[expose] public section

namespace MeasureTheory

open Complex Real FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace Matrix Convolution Topology

/-! ### Section 1: Diagonal Scaling and Anisotropic Reproducing Kernels -/

section DiagonalAndBumpKernels

/-- Coordinatewise diagonal linear equivalence `v ↦ (d_j v_j)_j` on `ℝ^k`. -/
noncomputable def momentScaleEquiv {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 fun j ↦ d j * v j
     invFun := fun v ↦ WithLp.toLp 2 fun j ↦ (d j)⁻¹ * v j
     map_add' := fun u v ↦ by ext j; simp [mul_add]
     map_smul' := fun c v ↦ by ext j; simp; ring
     left_inv := fun v ↦ by ext j; simp [hd j]
     right_inv := fun v ↦ by ext j; simp [hd j] } :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k)).toContinuousLinearEquiv

/-- Coordinate evaluation of the diagonal scaling equivalence `momentScaleEquiv d hd`. -/
@[simp]
lemma momentScaleEquiv_apply {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0)
    (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    momentScaleEquiv d hd v j = d j * v j := rfl

/-- Coordinate evaluation of the inverse diagonal scaling `(momentScaleEquiv d hd).symm`. -/
@[simp]
lemma momentScaleEquiv_symm_apply {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0)
    (v : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    (momentScaleEquiv d hd).symm v j = (d j)⁻¹ * v j := rfl

/-- Self-adjointness of the diagonal scaling operator `momentScaleEquiv d hd`. -/
lemma adjoint_momentScaleEquiv {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0) :
    (momentScaleEquiv d hd).toContinuousLinearMap.adjoint =
      (momentScaleEquiv d hd).toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff
    (momentScaleEquiv d hd).toContinuousLinearMap
    (momentScaleEquiv d hd).toContinuousLinearMap).mpr fun x y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      ContinuousLinearEquiv.coe_coe, momentScaleEquiv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring).symm

/-- Determinant of `momentScaleEquiv d hd` equals the product `∏ j, d j`. -/
lemma det_momentScaleEquiv {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0) :
    LinearMap.det (momentScaleEquiv d hd).toLinearMap = ∏ j : Fin k, d j := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis (momentScaleEquiv d hd).toLinearMap =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hrep : ∀ v : EuclideanSpace ℝ (Fin k), b.toBasis.repr v i = v i := fun v ↦ by
      simp [b, OrthonormalBasis.coe_toBasis_repr_apply]
    rw [hrep]
    change d i * (b j : EuclideanSpace ℝ (Fin k)) i = Matrix.diagonal d i j
    by_cases hij : i = j
    · subst hij
      simp [b, Matrix.diagonal_apply_eq]
    · simp [b, EuclideanSpace.basisFun_apply, hij, Matrix.diagonal_apply_ne]
  rw [hmat, Matrix.det_diagonal]

/-- Absolute determinant of `momentScaleEquiv d hd` equals `∏ j, |d j|`. -/
lemma abs_det_momentScaleEquiv {k : ℕ} (d : Fin k → ℝ) (hd : ∀ j, d j ≠ 0) :
    |LinearMap.det (momentScaleEquiv d hd).toLinearMap| = ∏ j : Fin k, |d j| := by
  rw [det_momentScaleEquiv, Finset.abs_prod]

/-- Smooth 1D bump function equal to `1` on `[-1, 1]` and supported in `[-2, 2]`. -/
noncomputable def momentUnitBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

/-- `momentUnitBump1D` equals `1` on `[-1, 1]`. -/
lemma momentUnitBump1D_eq_one {t : ℝ} (ht : |t| ≤ 1) : momentUnitBump1D t = 1 :=
  momentUnitBump1D.one_of_mem_closedBall
    (by simpa [momentUnitBump1D, Metric.mem_closedBall, dist_zero_right] using ht)

/-- `momentUnitBump1D` vanishes outside `[-2, 2]`. -/
lemma momentUnitBump1D_eq_zero {t : ℝ} (ht : 2 < |t|) : momentUnitBump1D t = 0 :=
  momentUnitBump1D.zero_of_le_dist
    (by simpa [momentUnitBump1D, dist_zero_right] using ht.le)

/-- Tensor-product smooth bump on `ℝ^k` equal to `1` on `[-1, 1]^k` and supported in `[-2, 2]^k`. -/
noncomputable def schwartzProdBump (k : ℕ) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : EuclideanSpace ℝ (Fin k) ↦ ∏ j : Fin k, (momentUnitBump1D (ξ j) : ℂ))
    (by
      refine HasCompactSupport.of_support_subset_isCompact
        (K := {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2}) ?_ ?_
      · have hsub : {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2} =
            (WithLp.equiv 2 (Fin k → ℝ)).symm ''
              Set.univ.pi (fun _ : Fin k ↦ Set.Icc (-2 : ℝ) 2) := by
          ext ξ
          simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
            forall_true_left, ← abs_le]
          exact ⟨fun h ↦ ⟨WithLp.ofLp ξ, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
        rw [hsub]
        exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
          (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ))
      · intro ξ hξ j
        by_contra hgt
        push Not at hgt
        apply hξ
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [momentUnitBump1D_eq_zero hgt]))
    (by
      have hterm : ∀ j : Fin k, ContDiff ℝ ∞
          (fun ξ : EuclideanSpace ℝ (Fin k) ↦ (momentUnitBump1D (ξ j) : ℂ)) := fun j ↦
        Complex.ofRealCLM.contDiff.comp
          (momentUnitBump1D.contDiff.comp
            (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff)
      have hgen : ∀ s : Finset (Fin k), ContDiff ℝ ∞
          (fun ξ : EuclideanSpace ℝ (Fin k) ↦ ∏ j ∈ s, (momentUnitBump1D (ξ j) : ℂ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin k) ↦ (1 : ℂ)))
        | @insert a t ha ih =>
            have hEq : (fun ξ : EuclideanSpace ℝ (Fin k) ↦
                ∏ j ∈ insert a t, (momentUnitBump1D (ξ j) : ℂ)) =
                fun ξ ↦ (momentUnitBump1D (ξ a) : ℂ) *
                  ∏ j ∈ t, (momentUnitBump1D (ξ j) : ℂ) := by
              ext ξ
              exact Finset.prod_insert ha
            rw [hEq]
            exact (hterm a).mul ih
      exact hgen Finset.univ)

/-- Pointwise evaluation of the tensor-product bump `schwartzProdBump k`. -/
@[simp]
lemma schwartzProdBump_apply (k : ℕ) (ξ : EuclideanSpace ℝ (Fin k)) :
    schwartzProdBump k ξ = ∏ j : Fin k, (momentUnitBump1D (ξ j) : ℂ) := rfl

/-- `schwartzProdBump k` equals `1` on the unit cube `[-1, 1]^k`. -/
lemma schwartzProdBump_eq_one {k : ℕ} {ξ : EuclideanSpace ℝ (Fin k)}
    (hξ : ∀ j : Fin k, |ξ j| ≤ 1) : schwartzProdBump k ξ = 1 := by
  rw [schwartzProdBump_apply]
  exact Finset.prod_eq_one fun j _ ↦ by simp [momentUnitBump1D_eq_one (hξ j)]

/-- The topological support of `schwartzProdBump k` is contained in `[-2, 2]^k`. -/
lemma tsupport_schwartzProdBump_subset (k : ℕ) :
    tsupport (schwartzProdBump k : EuclideanSpace ℝ (Fin k) → ℂ) ⊆
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2} := by
  have hclosed : IsClosed {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2} := by
    have : {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2} =
        ⋂ j : Fin k, {ξ : EuclideanSpace ℝ (Fin k) | |ξ j| ≤ 2} := by
      ext ξ; simp
    rw [this]
    exact isClosed_iInter fun j ↦
      isClosed_le ((EuclideanSpace.proj j).continuous.abs) continuous_const
  refine closure_minimal ?_ hclosed
  intro ξ hξ j
  by_contra hgt
  push Not at hgt
  apply hξ
  rw [schwartzProdBump_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [momentUnitBump1D_eq_zero hgt])

/-- Unit-scale Fourier reproducing Schwartz kernel `K₀ = 𝓕⁻ (schwartzProdBump k)`. -/
noncomputable def schwartzUnitKernel (k : ℕ) : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  𝓕⁻ (schwartzProdBump k)

/-- The Fourier transform of `schwartzUnitKernel k` is `schwartzProdBump k`. -/
@[simp]
lemma fourier_schwartzUnitKernel (k : ℕ) :
    𝓕 (schwartzUnitKernel k) = schwartzProdBump k :=
  FourierTransform.fourier_fourierInv_eq (schwartzProdBump k)

/-- The unit reproducing kernel `schwartzUnitKernel k` has finite `L¹` norm. -/
lemma eLpNorm_schwartzUnitKernel_one_lt_top (k : ℕ) :
    eLpNorm (schwartzUnitKernel k) 1 volume < ⊤ :=
  ((schwartzUnitKernel k).memLp 1 volume).eLpNorm_lt_top

/-- Anisotropic box reproducing Schwartz kernel with Fourier transform `1` on `∏ [-R_j⁻¹, R_j⁻¹]`
and supported in `∏ [-2 R_j⁻¹, 2 R_j⁻¹]`. -/
noncomputable def schwartzBoxKernel {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  schwartzAffineFreq
    (momentScaleEquiv (fun j ↦ (R j)⁻¹) (fun j ↦ (inv_pos.mpr (hR j)).ne'))
    0 (schwartzUnitKernel k)

/-- Definitional unfolding of `schwartzBoxKernel`. -/
lemma schwartzBoxKernel_def {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j) :
    schwartzBoxKernel R hR =
      schwartzAffineFreq
        (momentScaleEquiv (fun j ↦ (R j)⁻¹) (fun j ↦ (inv_pos.mpr (hR j)).ne'))
        0 (schwartzUnitKernel k) := rfl

/-- The Fourier transform of `schwartzBoxKernel R hR` equals `1` on the box `∏ [-R_j⁻¹, R_j⁻¹]`. -/
lemma fourier_schwartzBoxKernel_eq_one {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j)
    {ξ : EuclideanSpace ℝ (Fin k)} (hξ : ∀ j : Fin k, |ξ j| ≤ (R j)⁻¹) :
    𝓕 (schwartzBoxKernel R hR) ξ = 1 := by
  rw [schwartzBoxKernel_def, fourier_schwartzAffineFreq, fourier_schwartzUnitKernel]
  refine schwartzProdBump_eq_one fun j ↦ ?_
  rw [sub_zero, momentScaleEquiv_symm_apply, inv_inv, abs_mul, abs_of_pos (hR j)]
  calc R j * |ξ j| ≤ R j * (R j)⁻¹ := mul_le_mul_of_nonneg_left (hξ j) (hR j).le
    _ = 1 := mul_inv_cancel₀ (hR j).ne'

/-- The Fourier topological support of `schwartzBoxKernel R hR` lies in `∏ [-2 R_j⁻¹, 2 R_j⁻¹]`. -/
lemma tsupport_fourier_schwartzBoxKernel_subset {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j) :
    tsupport (𝓕 (schwartzBoxKernel R hR : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 2 * (R j)⁻¹} := by
  rw [schwartzBoxKernel_def, tsupport_fourier_schwartzAffineFreq]
  rintro η ⟨ξ, hξ, rfl⟩ j
  have hξ' : |ξ j| ≤ 2 := by
    have hF : (𝓕 (schwartzUnitKernel k : EuclideanSpace ℝ (Fin k) → ℂ)) =
        (schwartzProdBump k : EuclideanSpace ℝ (Fin k) → ℂ) := by
      ext y
      rw [← SchwartzMap.fourier_coe, fourier_schwartzUnitKernel]
    rw [hF] at hξ
    exact tsupport_schwartzProdBump_subset k hξ j
  simp only [zero_add, momentScaleEquiv_apply, abs_mul, abs_inv, abs_of_pos (hR j)]
  calc (R j)⁻¹ * |ξ j| ≤ (R j)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hξ' (inv_nonneg.mpr (hR j).le)
    _ = 2 * (R j)⁻¹ := mul_comm _ _

/-- Scale invariance of the `L¹` norm of `schwartzBoxKernel R hR`. -/
lemma eLpNorm_schwartzBoxKernel_one {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j) :
    eLpNorm (schwartzBoxKernel R hR) 1 volume = eLpNorm (schwartzUnitKernel k) 1 volume := by
  rw [schwartzBoxKernel_def]
  have h := eLpNorm_schwartzAffineFreq
    (momentScaleEquiv (fun j ↦ (R j)⁻¹) (fun j ↦ (inv_pos.mpr (hR j)).ne'))
    0 (schwartzUnitKernel k) (p := 1) zero_lt_one
  simp only [ENNReal.ofReal_one, div_one, sub_self, Real.rpow_zero, one_mul] at h
  exact h

/-- Pointwise norm scaling formula for `schwartzBoxKernel R hR`. -/
lemma norm_schwartzBoxKernel_apply {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j)
    (z : EuclideanSpace ℝ (Fin k)) :
    ‖schwartzBoxKernel R hR z‖ =
      (∏ j : Fin k, (R j)⁻¹) *
        ‖schwartzUnitKernel k
          (momentScaleEquiv (fun j ↦ (R j)⁻¹) (fun j ↦ (inv_pos.mpr (hR j)).ne') z)‖ := by
  rw [schwartzBoxKernel_def, norm_schwartzAffineFreq_apply, abs_det_momentScaleEquiv,
    adjoint_momentScaleEquiv]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ abs_of_pos (inv_pos.mpr (hR j))

/-- Convolution with `schwartzBoxKernel R hR` reproduces any Schwartz function whose Fourier
support lies in `∏ [-R_j⁻¹, R_j⁻¹]`. -/
lemma schwartzBoxKernel_convolution_eq_self {k : ℕ} (R : Fin k → ℝ) (hR : ∀ j, 0 < R j)
    (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ (R j)⁻¹}) :
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (schwartzBoxKernel R hR) f = f := by
  have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (schwartzBoxKernel R hR) f) = 𝓕 f := by
    rw [SchwartzMap.fourier_convolution]
    ext ξ
    rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases h0 : 𝓕 f ξ = 0
    · simp [h0]
    · have hmem : ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) :=
        subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe])
      rw [fourier_schwartzBoxKernel_eq_one R hR (hf hmem), one_mul]
  rw [← SchwartzMap.instFourierPair.fourierInv_fourier_eq
      (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (schwartzBoxKernel R hR) f),
    hF, SchwartzMap.instFourierPair.fourierInv_fourier_eq]

/-- Factorial diagonal scaling `v ↦ ((j + 1)! * v_j)_j` mapping `[-lam, lam]^k` onto
`momentFrenetBall k lam 1 0`. -/
noncomputable def momentFactorialEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  momentScaleEquiv (fun j : Fin k ↦ ((j.1 + 1).factorial : ℝ))
    (fun _j ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Unit-scale origin-centered Frenet ball `momentFrenetBall k lam 1 0` as the factorial-scaled
image of the cube `[-lam, lam]^k`. -/
lemma momentFrenetBall_unit_zero_eq_image (k : ℕ) (lam : ℝ) :
    momentFrenetBall k lam 1 0 =
      (momentFactorialEquiv k) '' {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ lam} := by
  have hcurv0 : EuclideanSpace.momentCurve k 0 = 0 := by
    ext i
    simp
  have hderiv0 : ∀ (j : Fin k) (i : Fin k),
      iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) 0 i =
        if i = j then ((j.1 + 1).factorial : ℝ) else 0 := fun j i ↦ by
    rw [bourgainDemeterIteratedDeriv_momentCurve]
    change (((i.1 + 1).descFactorial (j.1 + 1) : ℕ) : ℝ) * (0 : ℝ) ^ (i.1 + 1 - (j.1 + 1)) = _
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    · simp only [hij, ↓reduceIte]
      by_cases hlt : i.1 < j.1
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
        simp
      · have hpos : 0 < (i.1 + 1) - (j.1 + 1) := by
          have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          omega
        rw [zero_pow hpos.ne', mul_zero]
  ext x
  simp only [mem_momentFrenetBall_iff, one_pow, mul_one, hcurv0, zero_add, Set.mem_image,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨WithLp.toLp 2 c, hc, ?_⟩
    ext i
    rw [momentFactorialEquiv, momentScaleEquiv_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single i]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hderiv0 i i, ↓reduceIte]
      ring
    · intro j _ hji
      simp [hderiv0 j i, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨fun j ↦ ξ j, hξ, ?_⟩
    ext i
    rw [momentFactorialEquiv, momentScaleEquiv_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_eq_single i]
    · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hderiv0 i i, ↓reduceIte]
      ring
    · intro j _ hji
      simp [hderiv0 j i, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Affine image of the cube `[-lam, lam]^k` under the composite factorial-affine equivalence equals
`momentFrenetBall k lam h t₀`. -/
lemma image_momentFrenetAffineEquiv (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ lam : ℝ) :
    (fun ξ ↦ EuclideanSpace.momentCurve k t₀ +
        ((momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne')) ξ) ''
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ lam} =
      momentFrenetBall k lam h t₀ := by
  have hcomp : (fun ξ ↦ EuclideanSpace.momentCurve k t₀ +
      ((momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne')) ξ) =
      (fun y ↦ EuclideanSpace.momentCurve k t₀ + momentAffineLin k t₀ h y) ∘
        (momentFactorialEquiv k) := by
    ext ξ
    rfl
  rw [hcomp, Set.image_comp, ← momentFrenetBall_unit_zero_eq_image k lam,
    image_momentFrenetBall_momentAffine t₀ hh lam 1 0, mul_one, mul_zero, add_zero]

/-- Reproducing Schwartz kernel for `momentFrenetBall k 1 h t₀`, with Fourier transform `1` on
`momentFrenetBall k 1 h t₀` and supported in `momentFrenetBall k 2 h t₀`. -/
noncomputable def momentFrenetKernel (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  schwartzAffineFreq ((momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne'))
    (EuclideanSpace.momentCurve k t₀) (schwartzUnitKernel k)

/-- Definitional unfolding of `momentFrenetKernel`. -/
lemma momentFrenetKernel_def (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    momentFrenetKernel k hh t₀ =
      schwartzAffineFreq ((momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne'))
        (EuclideanSpace.momentCurve k t₀) (schwartzUnitKernel k) := rfl

/-- Reproducing Schwartz kernel for `momentTube k 1 δ I` with Fourier support in
`momentTube k 2 δ I` and `L¹` norm equal to `‖schwartzUnitKernel k‖₁`. -/
noncomputable def momentTubeKernel (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) :=
  momentFrenetKernel k (Real.rpow_pos_of_pos hδ (1 / (k : ℝ))) ((sInf I + sSup I) / 2)

/-- The Fourier transform of `momentFrenetKernel k hh t₀` equals `1` on
`momentFrenetBall k 1 h t₀`. -/
lemma fourier_momentFrenetKernel_eq_one {k : ℕ} {h : ℝ} (hh : 0 < h) (t₀ : ℝ)
    {η : EuclideanSpace ℝ (Fin k)} (hη : η ∈ momentFrenetBall k 1 h t₀) :
    𝓕 (momentFrenetKernel k hh t₀) η = 1 := by
  rw [← image_momentFrenetAffineEquiv k hh t₀ 1] at hη
  rcases hη with ⟨ξ, hξ, rfl⟩
  rw [momentFrenetKernel_def, fourier_schwartzAffineFreq, fourier_schwartzUnitKernel,
    add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
  exact schwartzProdBump_eq_one hξ

/-- The Fourier topological support of `momentFrenetKernel k hh t₀` is contained in
`momentFrenetBall k 2 h t₀`. -/
lemma tsupport_fourier_momentFrenetKernel_subset (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    tsupport (𝓕 (momentFrenetKernel k hh t₀ : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentFrenetBall k 2 h t₀ := by
  rw [momentFrenetKernel_def, tsupport_fourier_schwartzAffineFreq,
    ← image_momentFrenetAffineEquiv k hh t₀ 2]
  refine Set.image_mono ?_
  have hF : (𝓕 (schwartzUnitKernel k : EuclideanSpace ℝ (Fin k) → ℂ)) =
      (schwartzProdBump k : EuclideanSpace ℝ (Fin k) → ℂ) := by
    ext y
    rw [← SchwartzMap.fourier_coe, fourier_schwartzUnitKernel]
  rw [hF]
  exact tsupport_schwartzProdBump_subset k

/-- Scale invariance of the `L¹` norm of `momentFrenetKernel k hh t₀`. -/
lemma eLpNorm_momentFrenetKernel_one (k : ℕ) {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    eLpNorm (momentFrenetKernel k hh t₀) 1 volume = eLpNorm (schwartzUnitKernel k) 1 volume := by
  rw [momentFrenetKernel_def]
  have h1 := eLpNorm_schwartzAffineFreq
    ((momentFactorialEquiv k).trans (momentAffineEquiv k t₀ hh.ne'))
    (EuclideanSpace.momentCurve k t₀) (schwartzUnitKernel k) (p := 1) zero_lt_one
  simp only [ENNReal.ofReal_one, div_one, sub_self, Real.rpow_zero, one_mul] at h1
  exact h1

/-- The Fourier transform of `momentTubeKernel k hδ I` equals `1` on `momentTube k 1 δ I`. -/
lemma fourier_momentTubeKernel_eq_one {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ)
    {η : EuclideanSpace ℝ (Fin k)} (hη : η ∈ momentTube k 1 δ I) :
    𝓕 (momentTubeKernel k hδ I) η = 1 := by
  rw [momentTube_eq_momentFrenetBall hδ.le] at hη
  exact fourier_momentFrenetKernel_eq_one _ _ hη

/-- The Fourier topological support of `momentTubeKernel k hδ I` lies in `momentTube k 2 δ I`. -/
lemma tsupport_fourier_momentTubeKernel_subset (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ) :
    tsupport (𝓕 (momentTubeKernel k hδ I : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      momentTube k 2 δ I := by
  rw [momentTube_eq_momentFrenetBall hδ.le]
  exact tsupport_fourier_momentFrenetKernel_subset k _ _

/-- Scale invariance of the `L¹` norm of `momentTubeKernel k hδ I`. -/
lemma eLpNorm_momentTubeKernel_one (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ) :
    eLpNorm (momentTubeKernel k hδ I) 1 volume = eLpNorm (schwartzUnitKernel k) 1 volume :=
  eLpNorm_momentFrenetKernel_one k _ _

/-- Convolution with `momentTubeKernel k hδ I` reproduces Schwartz functions with Fourier support
in `momentTube k 1 δ I`. -/
lemma momentTubeKernel_convolution_eq_self {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 1 δ I) :
    SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (momentTubeKernel k hδ I) f = f := by
  have hF : 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (momentTubeKernel k hδ I) f) = 𝓕 f := by
    rw [SchwartzMap.fourier_convolution]
    ext ξ
    rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases h0 : 𝓕 f ξ = 0
    · simp [h0]
    · have hmem : ξ ∈ tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) :=
        subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe])
      rw [fourier_momentTubeKernel_eq_one hδ I (hf hmem), one_mul]
  rw [← SchwartzMap.instFourierPair.fourierInv_fourier_eq
      (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ) (momentTubeKernel k hδ I) f),
    hF, SchwartzMap.instFourierPair.fourierInv_fourier_eq]

/-- Convolution with `momentTubeKernel k hδ I` localizes the Fourier support of any Schwartz
function into `momentTube k 2 δ I`. -/
lemma tsupport_fourier_momentTubeKernel_convolution_subset {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (I : Set ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    tsupport (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.lsmul ℂ ℂ)
      (momentTubeKernel k hδ I) g : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentTube k 2 δ I := by
  refine subset_trans ?_ (tsupport_fourier_momentTubeKernel_subset k hδ I)
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro ξ hξ
  refine subset_tsupport _ ?_
  intro hzero
  apply hξ
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← SchwartzMap.fourier_coe] at hzero
  simp [hzero]

/-- Young's `L^p` convolution inequality for `momentTubeKernel k hδ I` (`1 ≤ p`). -/
lemma eLpNorm_momentTubeKernel_convolution_le {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (I : Set ℝ)
    {g : EuclideanSpace ℝ (Fin k) → ℂ} (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm ((momentTubeKernel k hδ I : EuclideanSpace ℝ (Fin k) → ℂ)
      ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g) p volume ≤
      eLpNorm (schwartzUnitKernel k) 1 volume * eLpNorm g p volume := by
  have h := eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℂ ℂ)
    (momentTubeKernel k hδ I).continuous.aestronglyMeasurable hg hp
  refine h.trans ?_
  rw [eLpNorm_momentTubeKernel_one k hδ I]
  have hop : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ ≤ 1 := ContinuousLinearMap.opENorm_lsmul_le
  calc ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ * eLpNorm (schwartzUnitKernel k) 1 volume *
        eLpNorm g p volume
      ≤ 1 * eLpNorm (schwartzUnitKernel k) 1 volume * eLpNorm g p volume := by gcongr
    _ = eLpNorm (schwartzUnitKernel k) 1 volume * eLpNorm g p volume := by rw [one_mul]

/-- Closedness of every Frenet ball `momentFrenetBall k lam h t₀` (compact image of a box). -/
lemma isClosed_momentFrenetBall (k : ℕ) (lam h t₀ : ℝ) :
    IsClosed (momentFrenetBall k lam h t₀) := by
  have hcomp : IsCompact (momentFrenetBall k lam h t₀) := by
    let S : Set (Fin k → ℝ) :=
      Set.univ.pi fun j : Fin k ↦ Set.Icc (-(lam * h ^ (j.1 + 1))) (lam * h ^ (j.1 + 1))
    let Φ : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := fun c ↦
      EuclideanSpace.momentCurve k t₀ +
        ∑ j : Fin k, c j • iteratedDeriv (j.1 + 1) (EuclideanSpace.momentCurve k) t₀
    have hEq : momentFrenetBall k lam h t₀ = Φ '' S := by
      ext x
      simp only [mem_momentFrenetBall_iff, Set.mem_image, S, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left, ← abs_le, Φ]
      exact ⟨fun ⟨c, hc, hx⟩ ↦ ⟨c, hc, hx.symm⟩, fun ⟨c, hc, hx⟩ ↦ ⟨c, hc, hx.symm⟩⟩
    rw [hEq]
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).image ?_
    fun_prop
  exact hcomp.isClosed

/-- Closedness of every dilated Frenet tube `momentTube k lam δ I` for `0 ≤ δ`. -/
lemma isClosed_momentTube (k : ℕ) {lam δ : ℝ} (hδ : 0 ≤ δ) (I : Set ℝ) :
    IsClosed (momentTube k lam δ I) := by
  rw [momentTube_eq_momentFrenetBall hδ]
  exact isClosed_momentFrenetBall k lam _ _

/-- Physical translation preserves Fourier support. -/
lemma tsupport_fourier_schwartzTranslate {k : ℕ} (a : EuclideanSpace ℝ (Fin k))
    (φ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    tsupport (𝓕 (schwartzTranslate a φ : EuclideanSpace ℝ (Fin k) → ℂ)) =
      tsupport (𝓕 (φ : EuclideanSpace ℝ (Fin k) → ℂ)) := by
  have hF : ∀ ξ : EuclideanSpace ℝ (Fin k),
      𝓕 (schwartzTranslate a φ : EuclideanSpace ℝ (Fin k) → ℂ) ξ =
        Complex.exp (((-2 * Real.pi * inner ℝ a ξ : ℝ) : ℂ) * Complex.I) *
          𝓕 (φ : EuclideanSpace ℝ (Fin k) → ℂ) ξ := fun ξ ↦ by
    rw [Real.fourier_eq', Real.fourier_eq']
    simp only [schwartzTranslate_apply]
    rw [← integral_add_right_eq_self _ a]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin k),
        Complex.exp (((-2 * Real.pi * inner ℝ (y + a) ξ : ℝ) : ℂ) * Complex.I) •
          φ (y + a - a) =
        Complex.exp (((-2 * Real.pi * inner ℝ a ξ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • φ y) := fun y ↦ by
      rw [add_sub_cancel_right, inner_add_left, smul_eq_mul, smul_eq_mul]
      rw [show ((-2 * Real.pi * (inner ℝ y ξ + inner ℝ a ξ) : ℝ) : ℂ) * Complex.I =
          ((-2 * Real.pi * inner ℝ a ξ : ℝ) : ℂ) * Complex.I +
          ((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
      ring
    simp_rw [hpt, integral_const_mul]
  have hsupp : Function.support (𝓕 (schwartzTranslate a φ : EuclideanSpace ℝ (Fin k) → ℂ)) =
      Function.support (𝓕 (φ : EuclideanSpace ℝ (Fin k) → ℂ)) := by
    ext ξ
    simp only [Function.mem_support, hF, ne_eq, mul_eq_zero, Complex.exp_ne_zero, false_or]
  rw [tsupport, tsupport, hsupp]

/-- Translation invariance of `eLpNorm` under `schwartzTranslate a`. -/
lemma eLpNorm_schwartzTranslate {k : ℕ} (a : EuclideanSpace ℝ (Fin k))
    (f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (p : ℝ≥0∞) :
    eLpNorm (schwartzTranslate a f) p volume = eLpNorm f p volume := by
  have h : (schwartzTranslate a f : EuclideanSpace ℝ (Fin k) → ℂ) =
      (f : EuclideanSpace ℝ (Fin k) → ℂ) ∘ (fun x ↦ x - a) := by
    ext x
    simp
  rw [h]
  exact eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
    (measurePreserving_sub_right volume a)

/-- Fourier support of a pointwise product of Schwartz functions is contained in any closed set
containing the Minkowski sum of their Fourier supports. -/
lemma tsupport_fourier_pairing_subset {k : ℕ} (φ f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {A B S : Set (EuclideanSpace ℝ (Fin k))} (hS : IsClosed S)
    (hφ : tsupport (𝓕 (φ : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ A)
    (hf : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) :
    tsupport (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.lsmul ℂ ℂ) φ f :
      EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ S := by
  refine closure_minimal ?_ hS
  intro ξ hξ
  by_contra hnotS
  apply hξ
  rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_pairing_apply]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases ht : t ∈ A
  · have hsub : ξ - t ∉ B := fun hB ↦ hnotS (by simpa [add_sub_cancel] using hAB t ht (ξ - t) hB)
    have h0 : 𝓕 f (ξ - t) = 0 := by
      by_contra hne
      exact hsub (hf (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe])))
    rw [h0, mul_zero]
    rfl
  · have h0 : 𝓕 φ t = 0 := by
      by_contra hne
      exact ht (hφ (subset_tsupport _ (by rwa [← SchwartzMap.fourier_coe])))
    rw [h0, zero_mul]
    rfl

end DiagonalAndBumpKernels

/-! ### Section 2: Finite-Sum Minkowski and Convolution Hölder Bounds -/

section MinkowskiAndHolder

/-- Finite-sum Minkowski inequality in `ℝ≥0∞`: for `1 ≤ p` and `a.e.` measurable functions
`f i : α → ℝ≥0∞`,
`(∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤ ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p)`. -/
theorem lintegral_sum_rpow_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  let g : α → Fin s.card → ℝ≥0∞ := fun x j ↦ f (e j).1 x
  let gmk : α → Fin s.card → ℝ≥0∞ := fun x j ↦ (hf (e j).1 (e j).2).mk (f (e j).1) x
  have hgmk_meas : Measurable (Function.uncurry gmk) := by
    intro U hU
    have hpre : Function.uncurry gmk ⁻¹' U =
        ⋃ j : Fin s.card, ((fun x ↦ gmk x j) ⁻¹' U) ×ˢ ({j} : Set (Fin s.card)) := by
      ext ⟨x, j⟩
      simp [Function.uncurry]
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦
      ((hf (e j).1 (e j).2).measurable_mk hU).prod (measurableSet_singleton j)
  have hall : ∀ᵐ x ∂μ, ∀ j : Fin s.card, g x j = gmk x j :=
    ae_all_iff.mpr fun j ↦ (hf (e j).1 (e j).2).ae_eq_mk
  have hsum_eq : ∀ x, ∑ i ∈ s, f i x = ∑ j : Fin s.card, g x j := fun x ↦ by
    rw [← Finset.sum_attach s (fun i ↦ f i x)]
    exact Finset.sum_equiv e.symm (by simp) (fun i _ ↦ by simp [g])
  have hLHS : ∫⁻ x, (∑ i ∈ s, f i x) ^ p ∂μ =
      ∫⁻ x, (∫⁻ j : Fin s.card, gmk x j ∂Measure.count) ^ p ∂μ := by
    refine lintegral_congr_ae (hall.mono fun x hx ↦ ?_)
    dsimp only
    rw [hsum_eq x, lintegral_fintype]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hx j]
  have hRHS : ∑ i ∈ s, (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p) =
      ∫⁻ j : Fin s.card, (∫⁻ x, gmk x j ^ p ∂μ) ^ (1 / p) ∂Measure.count := by
    rw [lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [← Finset.sum_attach s (fun i ↦ (∫⁻ x, f i x ^ p ∂μ) ^ (1 / p))]
    refine Finset.sum_equiv e.symm (by simp) fun i _ ↦ ?_
    congr 1
    refine lintegral_congr_ae ?_
    have hj := (hf (e (e.symm i)).1 (e (e.symm i)).2).ae_eq_mk
    filter_upwards [hj] with x hx
    simp only [gmk, Equiv.apply_symm_apply] at hx ⊢
    rw [hx]
  rw [hLHS, hRHS]
  exact TauCeti.lintegral_Lp_lintegral_le hgmk_meas.aemeasurable hp

/-- Hölder inequality for convolution with a Schwartz kernel: for `1 ≤ s`,
`‖(φ ⋆ f) x‖ₑ ^ s ≤ ‖φ‖₁ ^ (s - 1) * ∫⁻ z, ‖φ z‖ₑ * ‖f (x - z)‖ₑ ^ s`. -/
theorem rpow_norm_convolution_le {k : ℕ} (φ f : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    {s : ℝ} (hs : 1 ≤ s) (x : EuclideanSpace ℝ (Fin k)) :
    ‖(φ ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f) x‖ₑ ^ s ≤
      eLpNorm φ 1 volume ^ (s - 1) * ∫⁻ z, ‖φ z‖ₑ * ‖f (x - z)‖ₑ ^ s := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hpt : ‖(φ ⋆[ContinuousLinearMap.lsmul ℂ ℂ] f) x‖ₑ ≤
      ∫⁻ z, ‖φ z‖ₑ * ‖f (x - z)‖ₑ := by
    refine (enorm_convolution_le_lintegral (ContinuousLinearMap.lsmul ℂ ℂ) volume x).trans ?_
    refine lintegral_mono fun z ↦ ?_
    have hop : ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ ≤ 1 :=
      ContinuousLinearMap.opENorm_lsmul_le
    calc ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ * ‖φ z‖ₑ * ‖f (x - z)‖ₑ
        ≤ 1 * ‖φ z‖ₑ * ‖f (x - z)‖ₑ := by gcongr
      _ = ‖φ z‖ₑ * ‖f (x - z)‖ₑ := by rw [one_mul]
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · simpa [sub_self] using hpt
  · have hs1 : 0 < s - 1 := sub_pos.mpr hs_gt
    let s' : ℝ := s / (s - 1)
    have hconj : s.HolderConjugate s' := Real.holderConjugate_iff.mpr ⟨hs_gt, by
      dsimp only [s']
      field_simp [hs0.ne', hs1.ne']
      ring⟩
    have hinv_add : 1 / s' + 1 / s = 1 := by
      simpa only [one_div, add_comm] using hconj.inv_add_inv_eq_one
    have hsplit : ∀ z : EuclideanSpace ℝ (Fin k),
        ‖φ z‖ₑ ^ (1 / s') * (‖φ z‖ₑ ^ (1 / s) * ‖f (x - z)‖ₑ) =
          ‖φ z‖ₑ * ‖f (x - z)‖ₑ := fun z ↦ by
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / s') (1 / s)
        (by positivity) (by positivity), hinv_add, ENNReal.rpow_one]
    have hmeas1 : AEMeasurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖φ z‖ₑ ^ (1 / s')) volume :=
      (φ.continuous.measurable.eNorm.pow_const _).aemeasurable
    have hmeas2 : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖φ z‖ₑ ^ (1 / s) * ‖f (x - z)‖ₑ) volume :=
      ((φ.continuous.measurable.eNorm.pow_const _).mul
        ((f.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm)).aemeasurable
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm hmeas1 hmeas2
    have h1 : ∀ z, (‖φ z‖ₑ ^ (1 / s')) ^ s' = ‖φ z‖ₑ := fun z ↦ by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hconj.symm.pos.ne', ENNReal.rpow_one]
    have h2 : ∀ z, (‖φ z‖ₑ ^ (1 / s) * ‖f (x - z)‖ₑ) ^ s = ‖φ z‖ₑ * ‖f (x - z)‖ₑ ^ s := fun z ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    have hhold' : ∫⁻ z, ‖φ z‖ₑ * ‖f (x - z)‖ₑ ≤
        (∫⁻ z, ‖φ z‖ₑ) ^ (1 / s') * (∫⁻ z, ‖φ z‖ₑ * ‖f (x - z)‖ₑ ^ s) ^ (1 / s) := by
      simpa only [Pi.mul_apply, hsplit, h1, h2] using hhold
    have hpow := ENNReal.rpow_le_rpow (hpt.trans hhold') hs0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
      ← eLpNorm_one_eq_lintegral_eNorm φ.continuous.aestronglyMeasurable] at hpow
    have hexp : 1 / s' * s = s - 1 := by
      dsimp only [s']
      field_simp [hs0.ne', hs1.ne']
    rwa [hexp] at hpow

end MinkowskiAndHolder

/-! ### Section 3: Global Convolution Freezing Decomposition -/

section ConvolutionFreezing

/-- Pointwise rapid-decay bound `‖K w‖ ≤ A * (1 + ‖w‖)^(-(k+1))` for any Schwartz function on
`ℝ^k`. -/
private lemma schwartz_decay_japanese {k : ℕ} (K : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : EuclideanSpace ℝ (Fin k),
      ‖K w‖ ≤ A * (1 + ‖w‖) ^ (-((k + 1 : ℕ) : ℝ)) := by
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 K
  let C₁ : ℝ := SchwartzMap.seminorm ℝ (k + 1) 0 K
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _
  have hC₁ : 0 ≤ C₁ := apply_nonneg _ _
  let A : ℝ := (2 : ℝ) ^ (k + 1) * (C₀ + C₁ + 1)
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun w ↦ ?_⟩
  have h0 : ‖K w‖ ≤ C₀ := by
    have h := SchwartzMap.le_seminorm ℝ 0 0 K w
    simpa [norm_iteratedFDeriv_zero] using h
  have h1 : ‖w‖ ^ (k + 1) * ‖K w‖ ≤ C₁ := by
    have h := SchwartzMap.le_seminorm ℝ (k + 1) 0 K w
    simpa [norm_iteratedFDeriv_zero] using h
  have hpow : (1 + ‖w‖) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * (1 + ‖w‖ ^ (k + 1)) := by
    have hmax : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by
      have := le_max_left (1 : ℝ) ‖w‖
      have := le_max_right (1 : ℝ) ‖w‖
      linarith
    calc (1 + ‖w‖) ^ (k + 1)
        ≤ (2 * max 1 ‖w‖) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hmax _
      _ = (2 : ℝ) ^ (k + 1) * (max 1 ‖w‖) ^ (k + 1) := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ (k + 1) * (1 + ‖w‖ ^ (k + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (1 : ℝ) ‖w‖ with hle | hle
          · rw [max_eq_right hle]
            linarith
          · rw [max_eq_left hle, one_pow]
            linarith [pow_nonneg (norm_nonneg w) (k + 1)]
  have hprod : (1 + ‖w‖) ^ (k + 1) * ‖K w‖ ≤ A := by
    calc (1 + ‖w‖) ^ (k + 1) * ‖K w‖
        ≤ (2 : ℝ) ^ (k + 1) * (1 + ‖w‖ ^ (k + 1)) * ‖K w‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ (k + 1) * (‖K w‖ + ‖w‖ ^ (k + 1) * ‖K w‖) := by ring
      _ ≤ (2 : ℝ) ^ (k + 1) * (C₀ + C₁ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A := rfl
  have hpos : 0 < (1 + ‖w‖) ^ (k + 1) := by positivity
  have hdiv : ‖K w‖ ≤ A * ((1 + ‖w‖) ^ (k + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hprod
  refine hdiv.trans_eq ?_
  congr 1
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- **Global convolution freezing decomposition**: for every dimension `k` and exponent `1 ≤ q`,
there exist constants `C_W, C_W1, C_η > 0` depending only on `(k, q)` such that for every
anisotropic scale vector `R : Fin k → ℝ` (`R j > 0`), there exist a continuous nonnegative
integrable weight `W` and a Schwartz envelope `η` with `tsupport (𝓕 η) ⊆ ∏ [-R_j⁻¹, R_j⁻¹]`
satisfying
- `‖schwartzBoxKernel R hR z‖ₑ ≤ C_W * ∫⁻ v, W v * (D * ‖η (z - v)‖ₑ ^ q)`,
- `∫⁻ v, W v = C_W1`, and
- `∫⁻ z, D * ‖η z‖ₑ ^ q = C_η`,
where `D = ∏ j, (R j)⁻¹`. -/
theorem exists_boxKernel_envelope_decomp (k : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    ∃ (C_W C_W1 C_η : ℝ), 0 < C_W ∧ 0 < C_W1 ∧ 0 < C_η ∧
      ∀ (R : Fin k → ℝ) (hR : ∀ j, 0 < R j),
        ∃ (W : EuclideanSpace ℝ (Fin k) → ℝ) (η : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)),
          (∀ v, 0 ≤ W v) ∧ Continuous W ∧
          (∫⁻ v, ENNReal.ofReal (W v) = ENNReal.ofReal C_W1) ∧
          (tsupport (𝓕 (η : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
            {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ (R j)⁻¹}) ∧
          (∀ z : EuclideanSpace ℝ (Fin k),
            ‖schwartzBoxKernel R hR z‖ₑ ≤
              ENNReal.ofReal C_W *
                ∫⁻ v, ENNReal.ofReal (W v) *
                  (ENNReal.ofReal (∏ j : Fin k, (R j)⁻¹) * ‖η (z - v)‖ₑ ^ q)) ∧
          (∫⁻ z, ENNReal.ofReal (∏ j : Fin k, (R j)⁻¹) * ‖η z‖ₑ ^ q = ENNReal.ofReal C_η) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- Step 1: Build unit-scale frequency envelope `η₀` and Japanese-bracket weight `W₀`.
  obtain ⟨Φ, hΦ⟩ := bourgainDemeterExistsFreqEnvelope k zero_lt_one
  let ΦS : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := hΦ.hasCompactSupport.toSchwartzMap hΦ.contDiff
  let η₀ : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := 𝓕⁻ ΦS
  have hη₀_apply : ∀ y, η₀ y = 𝓕⁻ Φ y := fun y ↦ by
    have hΦS : (ΦS : EuclideanSpace ℝ (Fin k) → ℂ) = Φ := rfl
    have h1 := congrFun (SchwartzMap.fourierInv_coe ΦS) y
    simpa [η₀, hΦS] using h1
  have hη₀_supp : tsupport (𝓕 (η₀ : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
      {ξ : EuclideanSpace ℝ (Fin k) | ∀ j : Fin k, |ξ j| ≤ 1} := by
    have hF : (𝓕 (η₀ : EuclideanSpace ℝ (Fin k) → ℂ)) = Φ := by
      ext ξ
      rw [← SchwartzMap.fourier_coe]
      change 𝓕 (𝓕⁻ ΦS) ξ = Φ ξ
      rw [FourierTransform.fourier_fourierInv_eq]
      rfl
    rw [hF]
    intro ξ hξ j
    have hball : ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 := hΦ.tsupport_subset_ball hξ
    rw [Metric.mem_ball, dist_zero_right] at hball
    exact ((PiLp.norm_apply_le ξ j).trans hball.le)
  have hη₀_ge1 : ∀ y : EuclideanSpace ℝ (Fin k), ‖y‖ < 1 → 1 ≤ ‖η₀ y‖ ^ q := fun y hy ↦ by
    have hcube : y ∈ unitFreqCube k := by
      rw [mem_unitFreqCube_iff]
      intro j
      rw [Set.mem_Icc, ← abs_le]
      exact (PiLp.norm_apply_le y j).trans hy.le
    have hge : 1 ≤ ‖η₀ y‖ := by
      rw [hη₀_apply]
      exact hΦ.one_le_norm_fourierInv y hcube
    exact Real.one_le_rpow hge hq0.le
  -- Decay bound on `schwartzUnitKernel k`.
  obtain ⟨A₀, hA₀_pos, hK₀_decay⟩ := schwartz_decay_japanese (schwartzUnitKernel k)
  let W₀ : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ (1 + ‖u‖) ^ (-((k + 1 : ℕ) : ℝ))
  have hW₀_nonneg : ∀ u, 0 ≤ W₀ u := fun u ↦ Real.rpow_nonneg (by positivity) _
  have hW₀_cont : Continuous W₀ :=
    (continuous_const.add continuous_norm).rpow_const fun u ↦
      Or.inl (by change 1 + ‖u‖ ≠ 0; linarith [norm_nonneg u])
  have hW₀_int : Integrable W₀ volume := by
    have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      simp
    simpa [W₀] using integrable_one_add_norm (E := EuclideanSpace ℝ (Fin k)) (μ := volume) hdim
  -- Positive volume of the unit ball in `ℝ^k`.
  have hvol_pos_enn : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) < ⊤ :=
    measure_ball_lt_top
  let vol1 : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal
  have hvol1_pos : 0 < vol1 := ENNReal.toReal_pos hvol_pos_enn.ne' hvol_lt_top.ne
  -- Integrability and positivity of `C_W1 = ∫ W₀` and `C_η = ∫ ‖η₀‖^q`.
  let C_W1 : ℝ := ∫ u, W₀ u
  have hC_W1_pos : 0 < C_W1 := by
    have hsub : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * vol1 ≤ ∫ u, W₀ u := by
      have hset : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1,
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) ≤
          ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, W₀ u := by
        refine setIntegral_mono_on (integrableOn_const hvol_lt_top.ne) hW₀_int.integrableOn
          measurableSet_ball fun u hu ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hu
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hset
      exact hset.trans (setIntegral_le_integral hW₀_int (Filter.Eventually.of_forall hW₀_nonneg))
    have h2pos : 0 < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) * vol1 := by positivity
    exact h2pos.trans_le hsub
  have hη₀_int : Integrable (fun u ↦ ‖η₀ u‖ ^ q) volume := by
    have hmem : MemLp η₀ (ENNReal.ofReal q) volume := η₀.memLp _ volume
    have := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le] using this
  let C_η : ℝ := ∫ u, ‖η₀ u‖ ^ q
  have hC_η_pos : 0 < C_η := by
    have hsub : vol1 ≤ ∫ u, ‖η₀ u‖ ^ q := by
      have hset : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, (1 : ℝ) ≤
          ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1, ‖η₀ u‖ ^ q := by
        refine setIntegral_mono_on (integrableOn_const hvol_lt_top.ne) hη₀_int.integrableOn
          measurableSet_ball fun u hu ↦ ?_
        rw [Metric.mem_ball, dist_zero_right] at hu
        exact hη₀_ge1 u hu
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hset
      exact hset.trans (setIntegral_le_integral hη₀_int
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
    exact hvol1_pos.trans_le hsub
  -- Unit-scale pointwise bound: `‖K₀ w‖ₑ ≤ C_W * ∫⁻ u, W₀ u * ‖η₀ (w - u)‖ₑ ^ q`.
  let C_W : ℝ := A₀ * (2 : ℝ) ^ (k + 1) / vol1
  have hC_W_pos : 0 < C_W := by positivity
  have hunit_bound : ∀ w : EuclideanSpace ℝ (Fin k),
      ‖schwartzUnitKernel k w‖ₑ ≤
        ENNReal.ofReal C_W * ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q := fun w ↦ by
    have hball_vol :
        volume (Metric.ball w 1) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) := by
      have hpre : Metric.ball w 1 =
          (fun u ↦ u + (-w)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1 := by
        ext u
        simp [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
      rw [hpre, measure_preimage_add_right]
    have hpt_ball : ∀ u ∈ Metric.ball w 1,
        ‖schwartzUnitKernel k w‖ₑ ≤
          ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
            (ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu
      have hwu : ‖w - u‖ < 1 := by rwa [norm_sub_rev]
      have hη_ge : (1 : ℝ≥0∞) ≤ ‖η₀ (w - u)‖ₑ ^ q := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
          ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hη₀_ge1 (w - u) hwu)
      have htri : 1 + ‖u‖ ≤ 2 * (1 + ‖w‖) := by
        have hnu : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := by
          simpa [add_sub_cancel] using norm_add_le w (u - w)
        have hnw : 0 ≤ ‖w‖ := norm_nonneg w
        linarith
      have hW_cmp : (1 + ‖w‖) ^ (-((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (k + 1) * W₀ u := by
        have h1 : (2 * (1 + ‖w‖)) ^ (-((k + 1 : ℕ) : ℝ)) ≤
            (1 + ‖u‖) ^ (-((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) htri (neg_nonpos.mpr (Nat.cast_nonneg _))
        rw [Real.mul_rpow (by positivity) (by positivity)] at h1
        have h2pos : 0 < (2 : ℝ) ^ (k + 1) := by positivity
        have h2inv : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) = ((2 : ℝ) ^ (k + 1))⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [h2inv] at h1
        have := mul_le_mul_of_nonneg_left h1 h2pos.le
        rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul] at this
        exact this
      have hreal : ‖schwartzUnitKernel k w‖ ≤ (A₀ * (2 : ℝ) ^ (k + 1)) * W₀ u := by
        calc ‖schwartzUnitKernel k w‖
            ≤ A₀ * (1 + ‖w‖) ^ (-((k + 1 : ℕ) : ℝ)) := hK₀_decay w
          _ ≤ A₀ * ((2 : ℝ) ^ (k + 1) * W₀ u) := mul_le_mul_of_nonneg_left hW_cmp hA₀_pos.le
          _ = (A₀ * (2 : ℝ) ^ (k + 1)) * W₀ u := by ring
      calc ‖schwartzUnitKernel k w‖ₑ
          = ENNReal.ofReal ‖schwartzUnitKernel k w‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ((A₀ * (2 : ℝ) ^ (k + 1)) * W₀ u) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) * ENNReal.ofReal (W₀ u) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) * (ENNReal.ofReal (W₀ u) * 1) := by rw [mul_one]
        _ ≤ ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
              (ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) := by gcongr
    have hmeas_int : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) :=
      (ENNReal.measurable_ofReal.comp hW₀_cont.measurable).mul
        ((η₀.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm.pow_const q)
    have hlint_ball : volume (Metric.ball w 1) * ‖schwartzUnitKernel k w‖ₑ ≤
        ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
          ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q := by
      calc volume (Metric.ball w 1) * ‖schwartzUnitKernel k w‖ₑ
          = ∫⁻ _ in Metric.ball w 1, ‖schwartzUnitKernel k w‖ₑ := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ u in Metric.ball w 1,
              ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
                (ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) :=
            setLIntegral_mono_ae (hmeas_int.const_mul _).aemeasurable
              (Filter.Eventually.of_forall hpt_ball)
        _ ≤ ∫⁻ u, ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
              (ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
              ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q :=
            lintegral_const_mul _ hmeas_int
    rw [hball_vol] at hlint_ball
    have hvol_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) = ENNReal.ofReal vol1 :=
      (ENNReal.ofReal_toReal hvol_lt_top.ne).symm
    rw [hvol_eq] at hlint_ball
    have hinv_mul : ENNReal.ofReal vol1⁻¹ * (ENNReal.ofReal vol1 * ‖schwartzUnitKernel k w‖ₑ) ≤
        ENNReal.ofReal vol1⁻¹ * (ENNReal.ofReal (A₀ * (2 : ℝ) ^ (k + 1)) *
          ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (w - u)‖ₑ ^ q) := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol1_pos.le),
      inv_mul_cancel₀ hvol1_pos.ne', ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol1_pos.le)] at hinv_mul
    refine hinv_mul.trans_eq ?_
    congr 2
    dsimp only [C_W]
    ring
  -- Step 2: Rescale to arbitrary anisotropic scales `R : Fin k → ℝ`.
  refine ⟨C_W, C_W1, C_η, hC_W_pos, hC_W1_pos, hC_η_pos, fun R hR ↦ ?_⟩
  let L_R := momentScaleEquiv (fun j ↦ (R j)⁻¹) (fun j ↦ (inv_pos.mpr (hR j)).ne')
  let D : ℝ := ∏ j : Fin k, (R j)⁻¹
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ inv_pos.mpr (hR j)
  have hdet_LR : |LinearMap.det L_R.toLinearMap| = D := by
    rw [abs_det_momentScaleEquiv]
    exact Finset.prod_congr rfl fun j _ ↦ abs_of_pos (inv_pos.mpr (hR j))
  have hmap_LR : Measure.map L_R (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ENNReal.ofReal D⁻¹ • volume := by
    rw [measure_map_continuousLinearEquiv L_R, hdet_LR]
  let W : EuclideanSpace ℝ (Fin k) → ℝ := fun v ↦ D * W₀ (L_R v)
  let η : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) := ((D⁻¹ : ℝ) : ℂ) • schwartzAffineFreq L_R 0 η₀
  have hη_norm : ∀ y : EuclideanSpace ℝ (Fin k), ‖η y‖ = ‖η₀ (L_R y)‖ := fun y ↦ by
    change ‖((D⁻¹ : ℝ) : ℂ) * schwartzAffineFreq L_R 0 η₀ y‖ = ‖η₀ (L_R y)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le),
      norm_schwartzAffineFreq_apply, hdet_LR, adjoint_momentScaleEquiv,
      ← mul_assoc, inv_mul_cancel₀ hD_pos.ne', one_mul]
    rfl
  refine ⟨W, η, fun v ↦ mul_nonneg hD_pos.le (hW₀_nonneg _),
    continuous_const.mul (hW₀_cont.comp L_R.continuous), ?_, ?_, ?_, ?_⟩
  · -- `∫⁻ v, ENNReal.ofReal (W v) = ENNReal.ofReal C_W1`.
    have hlint : ∫⁻ v, ENNReal.ofReal (W v) =
        ENNReal.ofReal D * ∫⁻ v, ENNReal.ofReal (W₀ (L_R v)) := by
      simp_rw [W, ENNReal.ofReal_mul hD_pos.le]
      exact lintegral_const_mul _
        (ENNReal.measurable_ofReal.comp (hW₀_cont.comp L_R.continuous).measurable)
    have hchg : ∫⁻ v, ENNReal.ofReal (W₀ (L_R v)) =
        ENNReal.ofReal D⁻¹ * ∫⁻ u, ENNReal.ofReal (W₀ u) := by
      have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        (ENNReal.measurable_ofReal.comp hW₀_cont.measurable) L_R.continuous.measurable
      rw [hmap_LR, lintegral_smul_measure, smul_eq_mul] at h
      exact h.symm
    rw [hlint, hchg, ← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le, mul_inv_cancel₀ hD_pos.ne',
      ENNReal.ofReal_one, one_mul,
      ← ofReal_integral_eq_lintegral_ofReal hW₀_int (Filter.Eventually.of_forall hW₀_nonneg)]
  · -- `tsupport (𝓕 η) ⊆ {ξ | ∀ j, |ξ j| ≤ (R j)⁻¹}`.
    have hF : (𝓕 (η : EuclideanSpace ℝ (Fin k) → ℂ)) =
        fun ξ ↦ ((D⁻¹ : ℝ) : ℂ) •
          𝓕 (schwartzAffineFreq L_R 0 η₀ : EuclideanSpace ℝ (Fin k) → ℂ) ξ := by
      ext ξ
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe]
      change (SchwartzMap.fourierTransformCLM ℂ
        (((D⁻¹ : ℝ) : ℂ) • schwartzAffineFreq L_R 0 η₀)) ξ = _
      rw [map_smul]
      rfl
    have hsub : tsupport (𝓕 (η : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆
        tsupport (𝓕 (schwartzAffineFreq L_R 0 η₀ : EuclideanSpace ℝ (Fin k) → ℂ)) := by
      rw [hF]
      exact tsupport_smul_subset_right _ _
    refine hsub.trans ?_
    rw [tsupport_fourier_schwartzAffineFreq]
    rintro ξ ⟨ζ, hζ, rfl⟩ j
    have hζ' := hη₀_supp hζ j
    simp only [zero_add, L_R, momentScaleEquiv_apply, abs_mul, abs_inv, abs_of_pos (hR j)]
    exact (mul_le_mul_of_nonneg_left hζ' (inv_nonneg.mpr (hR j).le)).trans_eq (mul_one _)
  · -- Pointwise kernel bound for `schwartzBoxKernel R hR z`.
    intro z
    have hK : ‖schwartzBoxKernel R hR z‖ₑ =
        ENNReal.ofReal D * ‖schwartzUnitKernel k (L_R z)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, norm_schwartzBoxKernel_apply,
        ENNReal.ofReal_mul hD_pos.le]
    rw [hK]
    have hmul_u : ENNReal.ofReal D * ‖schwartzUnitKernel k (L_R z)‖ₑ ≤
        ENNReal.ofReal D * (ENNReal.ofReal C_W *
          ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (L_R z - u)‖ₑ ^ q) := by
      have := hunit_bound (L_R z)
      gcongr
    refine hmul_u.trans_eq ?_
    have hmeas_u : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (W₀ u) * ‖η₀ (L_R z - u)‖ₑ ^ q) :=
      (ENNReal.measurable_ofReal.comp hW₀_cont.measurable).mul
        ((η₀.continuous.comp (continuous_const.sub continuous_id)).measurable.eNorm.pow_const q)
    have hchg : ∫⁻ v, ENNReal.ofReal (W₀ (L_R v)) * ‖η₀ (L_R z - L_R v)‖ₑ ^ q =
        ENNReal.ofReal D⁻¹ * ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (L_R z - u)‖ₑ ^ q := by
      have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        hmeas_u L_R.continuous.measurable
      rw [hmap_LR, lintegral_smul_measure, smul_eq_mul] at h
      exact h.symm
    have hinv_chg : ∫⁻ u, ENNReal.ofReal (W₀ u) * ‖η₀ (L_R z - u)‖ₑ ^ q =
        ENNReal.ofReal D * ∫⁻ v, ENNReal.ofReal (W₀ (L_R v)) * ‖η₀ (L_R z - L_R v)‖ₑ ^ q := by
      rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le, mul_inv_cancel₀ hD_pos.ne',
        ENNReal.ofReal_one, one_mul]
    have hmeas_v : Measurable (fun v : EuclideanSpace ℝ (Fin k) ↦
        ENNReal.ofReal (W₀ (L_R v)) * ‖η₀ (L_R z - L_R v)‖ₑ ^ q) :=
      hmeas_u.comp L_R.continuous.measurable
    rw [hinv_chg, ← mul_assoc, mul_comm (ENNReal.ofReal D) (ENNReal.ofReal C_W), mul_assoc]
    congr 1
    rw [← lintegral_const_mul _ hmeas_v, ← lintegral_const_mul _ (hmeas_v.const_mul _)]
    refine lintegral_congr fun v ↦ ?_
    have hsub : L_R (z - v) = L_R z - L_R v := map_sub L_R z v
    have hη_eq : ‖η (z - v)‖ₑ = ‖η₀ (L_R z - L_R v)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, hη_norm, hsub]
    rw [hη_eq, ENNReal.ofReal_mul hD_pos.le]
    ring
  · -- Normalization `∫⁻ z, D * ‖η z‖ₑ ^ q = C_η`.
    have hη_eq : ∀ z, ‖η z‖ₑ ^ q = ‖η₀ (L_R z)‖ₑ ^ q := fun z ↦ by
      rw [← ofReal_norm, ← ofReal_norm, hη_norm]
    simp_rw [hη_eq]
    have hmeas_z : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖η₀ (L_R z)‖ₑ ^ q) :=
      (η₀.continuous.measurable.eNorm.pow_const q).comp L_R.continuous.measurable
    change ∫⁻ z, ENNReal.ofReal D * ‖η₀ (L_R z)‖ₑ ^ q = ENNReal.ofReal C_η
    rw [lintegral_const_mul _ hmeas_z]
    have hchg : ∫⁻ z, ‖η₀ (L_R z)‖ₑ ^ q = ENNReal.ofReal D⁻¹ * ∫⁻ u, ‖η₀ u‖ₑ ^ q := by
      have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ (Fin k))))
        (η₀.continuous.measurable.eNorm.pow_const q) L_R.continuous.measurable
      rw [hmap_LR, lintegral_smul_measure, smul_eq_mul] at h
      exact h.symm
    rw [hchg, ← mul_assoc, ← ENNReal.ofReal_mul hD_pos.le, mul_inv_cancel₀ hD_pos.ne',
      ENNReal.ofReal_one, one_mul]
    have hcongr : ∫⁻ u, ‖η₀ u‖ₑ ^ q = ∫⁻ u, ENNReal.ofReal (‖η₀ u‖ ^ q) :=
      lintegral_congr fun u ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hη₀_int
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

end ConvolutionFreezing

/-! ### Section 4: Coordinate Splitting, Last-`r` Schwartz Slices, and Lifted Decoupling -/

section LiftedSliceDecoupling

/-- Coordinate splitting `ℝ^k ≃L[ℝ] ℝ^(k - r) × ℝ^r` separating the first `k - r` and last `r`
coordinates. -/
noncomputable def momentSplitEquiv (k r : ℕ) (hrk : r ≤ k) :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) :=
  ({ toFun := fun v ↦
        (WithLp.toLp 2 fun i : Fin (k - r) ↦ v ⟨i.1, by omega⟩,
         WithLp.toLp 2 fun j : Fin r ↦ v ⟨k - r + j.1, by omega⟩)
     invFun := fun p ↦
        WithLp.toLp 2 fun m : Fin k ↦
          if h : m.1 < k - r then p.1 ⟨m.1, h⟩ else p.2 ⟨m.1 - (k - r), by omega⟩
     map_add' := fun u v ↦ by
        ext i <;> rfl
     map_smul' := fun c v ↦ by
        ext i <;> rfl
     left_inv := fun v ↦ by
        ext m
        change (if h : m.1 < k - r then v ⟨m.1, by omega⟩
          else v ⟨k - r + (m.1 - (k - r)), by omega⟩) = v m
        split_ifs with h
        · rfl
        · exact congrArg v (Fin.ext (by dsimp only; omega))
     right_inv := fun ⟨u, w⟩ ↦ by
        ext i
        · change (if h : i.1 < k - r then u ⟨i.1, h⟩ else w ⟨i.1 - (k - r), by omega⟩) = u i
          simp [i.2]
        · change (if h : k - r + i.1 < k - r then u ⟨k - r + i.1, h⟩
            else w ⟨k - r + i.1 - (k - r), by omega⟩) = w i
          have hnot : ¬ (k - r + i.1 < k - r) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg w (Fin.ext (by dsimp only; omega)) } :
    EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r)).toContinuousLinearEquiv

/-- The second component of `momentSplitEquiv k r hrk v` is `momentLastProj k r hrk v`. -/
@[simp]
lemma momentSplitEquiv_snd (k r : ℕ) (hrk : r ≤ k) (v : EuclideanSpace ℝ (Fin k)) :
    (momentSplitEquiv k r hrk v).2 = momentLastProj k r hrk v := rfl

/-- Projecting the inverse coordinate splitting `(momentSplitEquiv k r hrk).symm (x', x'')` onto
the last `r` coordinates recovers `x''`. -/
@[simp]
lemma momentLastProj_momentSplitEquiv_symm (k r : ℕ) (hrk : r ≤ k)
    (x' : EuclideanSpace ℝ (Fin (k - r))) (x'' : EuclideanSpace ℝ (Fin r)) :
    momentLastProj k r hrk ((momentSplitEquiv k r hrk).symm (x', x'')) = x'' := by
  rw [← momentSplitEquiv_snd, ContinuousLinearEquiv.apply_symm_apply]

/-- Orthogonality of the coordinate splitting: inner products decompose additively across the first
`k - r` and last `r` blocks. -/
lemma inner_momentSplitEquiv_symm (k r : ℕ) (hrk : r ≤ k)
    (x' ξ' : EuclideanSpace ℝ (Fin (k - r))) (x'' ξ'' : EuclideanSpace ℝ (Fin r)) :
    inner ℝ ((momentSplitEquiv k r hrk).symm (x', x''))
      ((momentSplitEquiv k r hrk).symm (ξ', ξ'')) =
      inner ℝ x' ξ' + inner ℝ x'' ξ'' := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun m : Fin k ↦ m.1 < k - r)]
  congr 1
  · refine (Finset.sum_bij (fun (i : Fin (k - r)) _ ↦ (⟨i.1, by omega⟩ : Fin k))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun m hm ↦ ⟨⟨m.1, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ ?_)).symm
    change ξ' i * x' i =
      (if h' : i.1 < k - r then ξ' ⟨i.1, h'⟩ else ξ'' ⟨i.1 - (k - r), by omega⟩) *
      (if h' : i.1 < k - r then x' ⟨i.1, h'⟩ else x'' ⟨i.1 - (k - r), by omega⟩)
    simp [i.2]
  · refine (Finset.sum_bij (fun (j : Fin r) _ ↦ (⟨k - r + j.1, by omega⟩ : Fin k))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun m hm ↦ ⟨⟨m.1 - (k - r), by have := (Finset.mem_filter.mp hm).2; omega⟩,
        Finset.mem_univ _, Fin.ext (by have := (Finset.mem_filter.mp hm).2; dsimp only; omega)⟩)
      (fun j _ ↦ ?_)).symm
    change ξ'' j * x'' j =
      (if h' : k - r + j.1 < k - r then ξ' ⟨k - r + j.1, h'⟩
        else ξ'' ⟨k - r + j.1 - (k - r), by omega⟩) *
      (if h' : k - r + j.1 < k - r then x' ⟨k - r + j.1, h'⟩
        else x'' ⟨k - r + j.1 - (k - r), by omega⟩)
    have hnot : ¬ (k - r + j.1 < k - r) := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨k - r + j.1 - (k - r), by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
    rw [hidx]

/-- Lebesgue measure is preserved by the coordinate splitting `momentSplitEquiv k r hrk`. -/
lemma volume_preserving_momentSplitEquiv (k r : ℕ) (hrk : r ≤ k) :
    MeasurePreserving (momentSplitEquiv k r hrk) volume (volume.prod volume) := by
  let e₁ : {m : Fin k // m.1 < k - r} ≃ Fin (k - r) :=
    { toFun := fun m ↦ ⟨m.1.1, m.2⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩, i.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e₂ : {m : Fin k // ¬ m.1 < k - r} ≃ Fin r :=
    { toFun := fun m ↦ ⟨m.1.1 - (k - r), by omega⟩
      invFun := fun j ↦ ⟨⟨k - r + j.1, by omega⟩, by dsimp only; omega⟩
      left_inv := fun ⟨⟨m, hm⟩, hnot⟩ ↦
        Subtype.ext (Fin.ext (by dsimp only at hnot ⊢; omega))
      right_inv := fun ⟨j, hj⟩ ↦
        Fin.ext (by dsimp only; omega) }
  have h1 := PiLp.volume_preserving_ofLp (Fin k)
  have h2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k ↦ ℝ)
    (fun m : Fin k ↦ m.1 < k - r)
  have h3 := (volume_preserving_arrowCongr' e₁ (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id _)).prod
    (volume_preserving_arrowCongr' e₂ (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _))
  have h4 := (PiLp.volume_preserving_toLp (Fin (k - r))).prod (PiLp.volume_preserving_toLp (Fin r))
  have hcomp : ((Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) ∘
      (Prod.map (MeasurableEquiv.arrowCongr' e₁ (MeasurableEquiv.refl ℝ))
        (MeasurableEquiv.arrowCongr' e₂ (MeasurableEquiv.refl ℝ))) ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ ℝ) (fun m : Fin k ↦ m.1 < k - r)) ∘
      (@WithLp.ofLp 2 (Fin k → ℝ))) = (momentSplitEquiv k r hrk) := by
    funext v
    ext i <;> rfl
  rw [← hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

/-- Product Lebesgue measure is preserved by `(momentSplitEquiv k r hrk).symm`. -/
lemma volume_preserving_momentSplitEquiv_symm (k r : ℕ) (hrk : r ≤ k) :
    MeasurePreserving (momentSplitEquiv k r hrk).symm (volume.prod volume) volume := by
  let e := (momentSplitEquiv k r hrk).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_momentSplitEquiv k r hrk
  exact he.symm

/-- Freezing the first `k - r` coordinates of a Schwartz function on `ℝ^k` yields a Schwartz
function on `ℝ^r`. -/
noncomputable def schwartzLastSlice (k r : ℕ) (hrk : r ≤ k)
    (x' : EuclideanSpace ℝ (Fin (k - r))) :
    𝓢(EuclideanSpace ℝ (Fin k), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin r), ℂ) :=
  let ι₀ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (momentSplitEquiv k r hrk).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (k - r))) (EuclideanSpace ℝ (Fin r)))
  let c₀ : EuclideanSpace ℝ (Fin k) := (momentSplitEquiv k r hrk).symm (x', 0)
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun x'' : EuclideanSpace ℝ (Fin r) ↦ ι₀ x'' + c₀)
    (ι₀.hasTemperateGrowth.add (Function.HasTemperateGrowth.const c₀))
    (K := 1) (fun u v ↦ by
      simp only [eDist_eq_eNorm_sub, ENNReal.coe_one, one_mul]
      have hsub : (ι₀ u + c₀) - (ι₀ v + c₀) = ι₀ (u - v) := by
        rw [add_sub_add_right_eq_sub, map_sub]
      rw [hsub]
      have hnorm : ‖ι₀ (u - v)‖ = ‖u - v‖ := by
        have hsq : ‖ι₀ (u - v)‖ ^ 2 = ‖u - v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          have := inner_momentSplitEquiv_symm k r hrk 0 0 (u - v) (u - v)
          simpa [ι₀] using this
        nlinarith [norm_nonneg (ι₀ (u - v)), norm_nonneg (u - v)]
      rw [← ofReal_norm, ← ofReal_norm, hnorm])

/-- Pointwise evaluation of the last-`r` Schwartz slice `schwartzLastSlice k r hrk x' g`. -/
@[simp]
lemma schwartzLastSlice_apply (k r : ℕ) (hrk : r ≤ k)
    (x' : EuclideanSpace ℝ (Fin (k - r))) (g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ))
    (x'' : EuclideanSpace ℝ (Fin r)) :
    schwartzLastSlice k r hrk x' g x'' = g ((momentSplitEquiv k r hrk).symm (x', x'')) := by
  change g ((momentSplitEquiv k r hrk).symm (0, x'') +
    (momentSplitEquiv k r hrk).symm (x', 0)) = _
  rw [← map_add]
  simp

/-- If `S ⊆ ℝ^r` is closed and `tsupport (𝓕 g) ⊆ momentLastProj⁻¹' S`, then every last-`r` slice
`schwartzLastSlice k r hrk x' g` has Fourier support contained in `S`. -/
theorem tsupport_fourier_schwartzLastSlice_subset {k r : ℕ} (hrk : r ≤ k)
    (g : 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (x' : EuclideanSpace ℝ (Fin (k - r)))
    {S : Set (EuclideanSpace ℝ (Fin r))} (hS : IsClosed S)
    (hg : tsupport (𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ)) ⊆ momentLastProj k r hrk ⁻¹' S) :
    tsupport (𝓕 (schwartzLastSlice k r hrk x' g : EuclideanSpace ℝ (Fin r) → ℂ)) ⊆ S := by
  let e := momentSplitEquiv k r hrk
  let me := e.toHomeomorph.toMeasurableEquiv
  have hme_symm : MeasurePreserving me.symm (volume.prod volume) volume :=
    (volume_preserving_momentSplitEquiv k r hrk).symm
  have hF_coe : ∀ ξ, 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) ξ = (𝓕 g : 𝓢(_, ℂ)) ξ := fun ξ ↦
    (congrFun (SchwartzMap.fourier_coe g) ξ).symm
  let F : EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) → ℂ :=
    fun p ↦ Complex.exp (((2 * Real.pi * inner ℝ p.1 x' : ℝ) : ℂ) * Complex.I) •
      𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p)
  have hFg_int : Integrable (fun p ↦ 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p))
      (volume.prod volume) :=
    memLp_one_iff_integrable.mp <|
      (memLp_one_iff_integrable.mpr ((𝓕 g).integrable.congr (Filter.Eventually.of_forall fun ξ ↦
        (hF_coe ξ).symm))).comp_measurePreserving
        (volume_preserving_momentSplitEquiv_symm k r hrk)
  have hF_cont : Continuous F := by
    have hEq : F = fun p ↦ Complex.exp (((2 * Real.pi * inner ℝ p.1 x' : ℝ) : ℂ) * Complex.I) •
        (𝓕 g : 𝓢(_, ℂ)) (e.symm p) := funext fun p ↦ by simp [F, hF_coe]
    rw [hEq]
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_fst.inner continuous_const))).mul
        continuous_const)).smul ((𝓕 g).continuous.comp e.symm.continuous)
  have hF_int : Integrable F (volume.prod volume) := by
    refine hFg_int.norm.mono' hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let H : EuclideanSpace ℝ (Fin r) → ℂ := fun ξ'' ↦ ∫ ξ', F (ξ', ξ'')
  have hH_int : Integrable H volume := hF_int.integral_prod_right
  -- Show `𝓕⁻ H = schwartzLastSlice k r hrk x' g`.
  have hinv_H : ∀ x'' : EuclideanSpace ℝ (Fin r),
      𝓕⁻ H x'' = schwartzLastSlice k r hrk x' g x'' := fun x'' ↦ by
    rw [schwartzLastSlice_apply, Real.fourierInv_eq']
    have hinv_g : g (e.symm (x', x'')) =
        ∫ ξ, Complex.exp (((2 * Real.pi * inner ℝ ξ (e.symm (x', x'')) : ℝ) : ℂ) * Complex.I) •
          𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) ξ := by
      have h := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin k), ℂ) ↦ u (e.symm (x', x'')))
        (SchwartzMap.instFourierPair.fourierInv_fourier_eq g)
      rw [← h, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [hF_coe]
    rw [hinv_g]
    have hchg := hme_symm.integral_comp'
      (g := fun ξ ↦ Complex.exp
        (((2 * Real.pi * inner ℝ ξ (e.symm (x', x'')) : ℝ) : ℂ) * Complex.I) •
        𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) ξ)
    rw [← hchg]
    have hG_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) ↦
          Complex.exp (((2 * Real.pi * inner ℝ (e.symm p) (e.symm (x', x'')) : ℝ) : ℂ) *
            Complex.I) • 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p)) := by
      have hEq : (fun p : EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) ↦
          Complex.exp (((2 * Real.pi * inner ℝ (e.symm p) (e.symm (x', x'')) : ℝ) : ℂ) *
            Complex.I) • 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p)) =
          fun p ↦ Complex.exp
            (((2 * Real.pi * inner ℝ (e.symm p) (e.symm (x', x'')) : ℝ) : ℂ) * Complex.I) •
            (𝓕 g : 𝓢(_, ℂ)) (e.symm p) := funext fun p ↦ by simp [hF_coe]
      rw [hEq]
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (e.symm.continuous.inner continuous_const))).mul
          continuous_const)).smul ((𝓕 g).continuous.comp e.symm.continuous)
    have hG_int : Integrable
        (fun p : EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) ↦
          Complex.exp (((2 * Real.pi * inner ℝ (e.symm p) (e.symm (x', x'')) : ℝ) : ℂ) *
            Complex.I) • 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p)) (volume.prod volume) := by
      refine hFg_int.norm.mono' hG_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    change ∫ ξ'', Complex.exp (((2 * Real.pi * inner ℝ ξ'' x'' : ℝ) : ℂ) * Complex.I) • H ξ'' =
      ∫ p, Complex.exp
        (((2 * Real.pi * inner ℝ (e.symm p) (e.symm (x', x'')) : ℝ) : ℂ) * Complex.I) •
        𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm p) ∂(volume.prod volume)
    rw [integral_prod_symm _ hG_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ'' ↦ ?_)
    dsimp only [H]
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
    dsimp only [F]
    rw [inner_momentSplitEquiv_symm k r hrk ξ' x' ξ'' x'', smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hFH_int : Integrable (𝓕 H) volume := by
    have hinv_int : Integrable (𝓕⁻ H) volume := by
      have hEq : 𝓕⁻ H = (schwartzLastSlice k r hrk x' g : EuclideanSpace ℝ (Fin r) → ℂ) :=
        funext hinv_H
      rw [hEq]
      exact (schwartzLastSlice k r hrk x' g).integrable
    have hneg : 𝓕 H = (𝓕⁻ H) ∘ (fun y ↦ -y) := by
      ext y
      rw [Function.comp_apply, Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [hneg]
    exact memLp_one_iff_integrable.mp <|
      (memLp_one_iff_integrable.mpr hinv_int).comp_measurePreserving
        (Measure.measurePreserving_neg volume)
  -- For `ξ'' ∉ S`, `H` vanishes on the open set `Sᶜ`, hence `𝓕 (slice) ξ'' = H ξ'' = 0`.
  refine closure_minimal ?_ hS
  intro ξ'' hξ''
  by_contra hnotS
  have hzero_on : ∀ η'' ∈ Sᶜ, H η'' = 0 := fun η'' hη'' ↦ by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
    have hnotmem : e.symm (ξ', η'') ∉ tsupport (𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ)) := fun hm ↦ by
      have hproj := hg hm
      rw [Set.mem_preimage, momentLastProj_momentSplitEquiv_symm] at hproj
      exact hη'' hproj
    have hg0 : 𝓕 (g : EuclideanSpace ℝ (Fin k) → ℂ) (e.symm (ξ', η'')) = 0 :=
      image_eq_zero_of_notMem_tsupport hnotmem
    simp [F, hg0]
  have hHev : H =ᶠ[𝓝 ξ''] (fun _ ↦ (0 : ℂ)) :=
    Filter.eventually_of_mem (hS.isOpen_compl.mem_nhds hnotS) hzero_on
  have hHcont : ContinuousAt H ξ'' := continuousAt_const.congr hHev.symm
  have hEq : 𝓕⁻ H = (schwartzLastSlice k r hrk x' g : EuclideanSpace ℝ (Fin r) → ℂ) :=
    funext hinv_H
  apply hξ''
  rw [← hEq, hH_int.fourier_fourierInv_eq hFH_int hHcont, hzero_on ξ'' hnotS]

/-- **Lifted lower-dimensional decoupling**: if `2 ≤ q` and every last-`r` slice
`schwartzLastSlice k r hrk x' (g i)` satisfies `L^q` decoupling with constant `D`, then `g`
satisfies `L^q` decoupling on `ℝ^k` with the exact same constant `D`. -/
theorem lifted_decoupling_of_slice {k r : ℕ} (hrk : r ≤ k) {q : ℝ} (hq : 2 ≤ q)
    {ι : Type*} (P : Finset ι) (g : ι → 𝓢(EuclideanSpace ℝ (Fin k), ℂ)) (D : ℝ≥0∞)
    (hslice : ∀ x' : EuclideanSpace ℝ (Fin (k - r)),
      eLpNorm (∑ i ∈ P, schwartzLastSlice k r hrk x' (g i)) (ENNReal.ofReal q) volume ≤
        D * (∑ i ∈ P, eLpNorm (schwartzLastSlice k r hrk x' (g i))
          (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ)) :
    eLpNorm (∑ i ∈ P, g i) (ENNReal.ofReal q) volume ≤
      D * (∑ i ∈ P, eLpNorm (g i) (ENNReal.ofReal q) volume ^ 2) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q / 2 := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  -- Rewrite every `eLpNorm` in terms of `lintegral`.
  have hslice_lint : ∀ x' : EuclideanSpace ℝ (Fin (k - r)),
      ∫⁻ x'', ‖(∑ i ∈ P, g i) ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q ≤
        D ^ q * (∑ i ∈ P,
          (∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) ^
            (q / 2) := fun x' ↦ by
    have hs := hslice x'
    have hsum_sl : (∑ i ∈ P, (schwartzLastSlice k r hrk x' (g i) :
        EuclideanSpace ℝ (Fin r) → ℂ)) =
        ⇑(schwartzLastSlice k r hrk x' (∑ i ∈ P, g i)) := by
      ext x''
      rw [map_sum, Finset.sum_apply, sum_apply]
    have hLHS_sl : eLpNorm (∑ i ∈ P, schwartzLastSlice k r hrk x' (g i))
        (ENNReal.ofReal q) volume =
        (∫⁻ x'', ‖(∑ i ∈ P, g i) ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^
          (1 / q) := by
      rw [hsum_sl, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop
        (schwartzLastSlice k r hrk x' (∑ i ∈ P, g i)).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
      simp_rw [schwartzLastSlice_apply]
    have hRHS_sl : ∀ i ∈ P,
        eLpNorm (schwartzLastSlice k r hrk x' (g i)) (ENNReal.ofReal q) volume ^ 2 =
          (∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q) := by
      intro i _
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop
        (schwartzLastSlice k r hrk x' (g i)).continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show 1 / q * ((2 : ℕ) : ℝ) = 2 / q by norm_num; ring]
      simp_rw [schwartzLastSlice_apply]
    rw [hLHS_sl, Finset.sum_congr rfl hRHS_sl] at hs
    have hpow := ENNReal.rpow_le_rpow hs hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * q = q / 2 by ring] at hpow
    exact hpow
  -- Integrate `hslice_lint` over `x'` and apply Tonelli + finite-sum Minkowski in `L^(q/2)`.
  have htot_sum : (∑ i ∈ P, (g i : EuclideanSpace ℝ (Fin k) → ℂ)) = ⇑(∑ i ∈ P, g i) := by
    ext x
    simp [Finset.sum_apply]
  have hLHS_tot : ∫⁻ x, ‖(∑ i ∈ P, g i) x‖ₑ ^ q =
      ∫⁻ x', ∫⁻ x'', ‖(∑ i ∈ P, g i) ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q := by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖(∑ i ∈ P, g i) x‖ₑ ^ q) :=
      (∑ i ∈ P, g i).continuous.measurable.eNorm.pow_const q
    rw [← (volume_preserving_momentSplitEquiv_symm k r hrk).lintegral_comp hmeas]
    exact lintegral_prod _
      (hmeas.comp (momentSplitEquiv k r hrk).symm.continuous.measurable).aemeasurable
  have hRHS_tot : ∀ i ∈ P,
      ∫⁻ x, ‖g i x‖ₑ ^ q =
        ∫⁻ x', ∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q := fun i _ ↦ by
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖g i x‖ₑ ^ q) :=
      (g i).continuous.measurable.eNorm.pow_const q
    rw [← (volume_preserving_momentSplitEquiv_symm k r hrk).lintegral_comp hmeas]
    exact lintegral_prod _
      (hmeas.comp (momentSplitEquiv k r hrk).symm.continuous.measurable).aemeasurable
  have hF_meas : ∀ i ∈ P,
      AEMeasurable (fun x' : EuclideanSpace ℝ (Fin (k - r)) ↦
        (∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) volume := by
    intro i _
    have hjoint : Measurable
        (fun p : EuclideanSpace ℝ (Fin (k - r)) × EuclideanSpace ℝ (Fin r) ↦
          ‖g i ((momentSplitEquiv k r hrk).symm p)‖ₑ ^ q) :=
      ((g i).continuous.comp
        (momentSplitEquiv k r hrk).symm.continuous).measurable.eNorm.pow_const q
    exact (hjoint.lintegral_prod_right'.pow_const (2 / q)).aemeasurable
  have hmink := lintegral_sum_rpow_le P hF_meas hq2
  have hmink_pow := ENNReal.rpow_le_rpow hmink (by positivity : (0 : ℝ) ≤ q / 2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity : q / 2 ≠ 0), ENNReal.rpow_one]
    at hmink_pow
  have hsimp_inner : ∀ i ∈ P,
      (∫⁻ x', ((∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) ^
        (q / 2)) ^ (1 / (q / 2)) =
      (∫⁻ x, ‖g i x‖ₑ ^ q) ^ (2 / q) := fun i hi ↦ by
    have h1 : ∀ x', ((∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) ^
        (q / 2) = ∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q := fun x' ↦ by
      rw [← ENNReal.rpow_mul, show (2 / q) * (q / 2) = 1 by field_simp [hq0.ne'], ENNReal.rpow_one]
    simp_rw [h1]
    rw [← hRHS_tot i hi, show 1 / (q / 2) = 2 / q by field_simp [hq0.ne']]
  rw [Finset.sum_congr rfl hsimp_inner] at hmink_pow
  have hchain : ∫⁻ x, ‖(∑ i ∈ P, g i) x‖ₑ ^ q ≤
      D ^ q * (∑ i ∈ P, (∫⁻ x, ‖g i x‖ₑ ^ q) ^ (2 / q)) ^ (q / 2) := by
    calc ∫⁻ x, ‖(∑ i ∈ P, g i) x‖ₑ ^ q
        = ∫⁻ x', ∫⁻ x'', ‖(∑ i ∈ P, g i) ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q :=
          hLHS_tot
      _ ≤ ∫⁻ x', D ^ q * (∑ i ∈ P,
            (∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) ^
              (q / 2) := lintegral_mono hslice_lint
      _ = D ^ q * ∫⁻ x', (∑ i ∈ P,
            (∫⁻ x'', ‖g i ((momentSplitEquiv k r hrk).symm (x', x''))‖ₑ ^ q) ^ (2 / q)) ^
              (q / 2) :=
          lintegral_const_mul'' _ ((Finset.aemeasurable_fun_sum P hF_meas).pow_const (q / 2))
      _ ≤ D ^ q * (∑ i ∈ P, (∫⁻ x, ‖g i x‖ₑ ^ q) ^ (2 / q)) ^ (q / 2) := by gcongr
  -- Take `q`-th roots to recover `eLpNorm`.
  have hroot := ENNReal.rpow_le_rpow hchain (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul,
    show (q / 2) * (1 / q) = 1 / 2 by field_simp [hq0.ne']] at hroot
  rw [htot_sum, eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop
    (∑ i ∈ P, g i).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  refine hroot.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop (g i).continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show 1 / q * ((2 : ℕ) : ℝ) = 2 / q by norm_num; ring]

end LiftedSliceDecoupling

end MeasureTheory
