module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.UnboundedOperator.AcSpectrum
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralSeparation
public import TauCeti.Analysis.Normed.Operator.Resolvent.RealSpectrum
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Spectral distance, coercive invertibility, scalar shifts, and Lebesgue spectral parts

This module develops spectral-distance estimates, coercive invertibility criteria, scalar-shift
translation laws, simple isolated eigenvalues, and the singularly continuous spectrum (along with
open-interval projection-valued-measure characterizations of `LinearPMap.realAcSpectrum`) for
unbounded operators `T : H →ₗ.[ℂ] H` on a complex Hilbert space `H`.

## Main definitions

* `LinearPMap.realResolventSet`: real points in the resolvent set of `T`.
* `LinearPMap.spectralDist` and `LinearPMap.realSpectralDist`: metric distance from a scalar to
  `T.spectrum` and to `T.realSpectrum`.
* `LinearPMap.IsSimpleIsolatedEigenvalue`: isolated eigenvalue in the real discrete spectrum with
  one-dimensional eigenspace.
* `LinearPMap.realScSpectrum`: the singularly continuous spectrum defined via the spectral
  projection-valued measure of a self-adjoint operator (complementing `LinearPMap.realAcSpectrum`).

## Main results

* `LinearPMap.realSpectralDist_eq_spectralDist`: for self-adjoint `T`, the real and complex
  spectral distances coincide on `ℝ`.
* `LinearPMap.le_realSpectralDist_of_norm_le`, `LinearPMap.norm_resolvent_le_inv_realSpectralDist`,
  and `LinearPMap.norm_resolvent_eq_inv_realSpectralDist`: lower-bound and exact reciprocal
  distance identities for the resolvent norm of a self-adjoint operator.
* `IsSelfAdjoint.zero_mem_resolventSet_of_coercive`,
  `IsSelfAdjoint.norm_resolvent_zero_le_of_coercive`,
  `IsSelfAdjoint.isSelfAdjoint_resolvent_zero_of_coercive`, and
  `IsSelfAdjoint.bijective_of_coercive`: coercive invertibility of self-adjoint operators.
* Scalar-shift translation laws for `subScalar`, including resolvent, spectrum, point, discrete,
  non-discrete, Weyl spectra, lower bounds, spectral distances, and simple isolated eigenvalues.
* Open-interval PVM characterization, spectral inclusion, and trivial-subspace vanishing for
  `LinearPMap.realAcSpectrum`, plus closedness, spectral inclusion, and trivial-subspace
  vanishing for `LinearPMap.realScSpectrum`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal

namespace LinearPMap

section BasicDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unfolding identity for `LinearPMap.realSpectrum` over `ℂ`. -/
theorem realSpectrum_def (T : H →ₗ.[ℂ] H) :
    T.realSpectrum = {r : ℝ | (r : ℂ) ∈ T.spectrum} := by
  ext r
  exact mem_realSpectrum_iff

/-- The real resolvent set of a partial linear operator on a complex inner-product space. -/
def realResolventSet (T : H →ₗ.[ℂ] H) : Set ℝ :=
  {r : ℝ | (r : ℂ) ∈ T.resolventSet}

/-- Unfolding identity for `LinearPMap.realResolventSet`. -/
theorem realResolventSet_def (T : H →ₗ.[ℂ] H) :
    T.realResolventSet = {r : ℝ | (r : ℂ) ∈ T.resolventSet} := (rfl)

/-- Membership characterization for `LinearPMap.realResolventSet`. -/
@[simp]
theorem mem_realResolventSet_iff {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realResolventSet ↔ (r : ℂ) ∈ T.resolventSet :=
  Iff.rfl

/-- A real scalar lies in the real spectrum iff it does not lie in the real resolvent set. -/
theorem mem_realSpectrum_iff_notMem_realResolventSet {T : H →ₗ.[ℂ] H} {r : ℝ} :
    r ∈ T.realSpectrum ↔ r ∉ T.realResolventSet := by
  rw [mem_realSpectrum_iff, mem_realResolventSet_iff, mem_spectrum_iff]
  rfl

/-- The real spectrum of an operator on a complete space is closed in `ℝ`. -/
theorem isClosed_realSpectrum [CompleteSpace H] (T : H →ₗ.[ℂ] H) :
    _root_.IsClosed T.realSpectrum := by
  have heq : T.realSpectrum = Complex.ofReal ⁻¹' T.spectrum := by
    ext r
    exact mem_realSpectrum_iff
  rw [heq]
  exact T.isClosed_preimage_ofReal_spectrum

/-- The real resolvent set of an operator on a complete space is open in `ℝ`. -/
theorem isOpen_realResolventSet [CompleteSpace H] (T : H →ₗ.[ℂ] H) :
    _root_.IsOpen T.realResolventSet :=
  T.isOpen_resolventSet.preimage Complex.continuous_ofReal

/-- Metric distance from a complex scalar `z` to the spectrum of `T`. -/
def spectralDist (T : H →ₗ.[ℂ] H) (z : ℂ) : ℝ :=
  Metric.infDist z T.spectrum

/-- Unfolding identity for `LinearPMap.spectralDist`. -/
theorem spectralDist_def (T : H →ₗ.[ℂ] H) (z : ℂ) :
    T.spectralDist z = Metric.infDist z T.spectrum := (rfl)

/-- The complex spectral distance is always nonnegative. -/
theorem spectralDist_nonneg (T : H →ₗ.[ℂ] H) (z : ℂ) : 0 ≤ T.spectralDist z :=
  Metric.infDist_nonneg

/-- Metric distance from a real scalar `r` to the real spectrum of `T`. -/
def realSpectralDist (T : H →ₗ.[ℂ] H) (r : ℝ) : ℝ :=
  Metric.infDist r T.realSpectrum

/-- Unfolding identity for `LinearPMap.realSpectralDist`. -/
theorem realSpectralDist_def (T : H →ₗ.[ℂ] H) (r : ℝ) :
    T.realSpectralDist r = Metric.infDist r T.realSpectrum := (rfl)

/-- The real spectral distance is always nonnegative. -/
theorem realSpectralDist_nonneg (T : H →ₗ.[ℂ] H) (r : ℝ) : 0 ≤ T.realSpectralDist r :=
  Metric.infDist_nonneg

/-- A real resolvent point has strictly positive distance to a nonempty real spectrum. -/
theorem realSpectralDist_pos_of_mem_realResolventSet [CompleteSpace H] {T : H →ₗ.[ℂ] H} {r : ℝ}
    (hr : r ∈ T.realResolventSet) (hne : T.realSpectrum.Nonempty) :
    0 < T.realSpectralDist r := by
  rw [realSpectralDist_def, ← T.isClosed_realSpectrum.notMem_iff_infDist_pos hne]
  exact fun h ↦ (mem_realSpectrum_iff_notMem_realResolventSet.mp h) hr

/-- For a self-adjoint operator, `realSpectralDist T r` agrees with `spectralDist T (r : ℂ)`. -/
theorem realSpectralDist_eq_spectralDist [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (r : ℝ) :
    T.realSpectralDist r = T.spectralDist (r : ℂ) := by
  have hspec : T.spectrum = Complex.ofReal '' T.realSpectrum := by
    ext z
    constructor
    · intro hz
      have him : z.im = 0 := hT.spectrum_subset_im_eq_zero hz
      refine ⟨z.re, ?_, Complex.ext (by simp) (by simp [him])⟩
      rw [mem_realSpectrum_iff]
      convert hz using 1
      exact Complex.ext (by simp) (by simp [him])
    · rintro ⟨s, hs, rfl⟩
      exact mem_realSpectrum_iff.mp hs
  rw [realSpectralDist_def, spectralDist_def, hspec, Metric.infDist_image Complex.isometry_ofReal]

end BasicDefs

/-! ### Scalar-shift spectral translation API -/

section SubScalar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def kerSmulSubSubScalarEquiv (T : H →ₗ.[ℂ] H) (c z : ℂ) :
    LinearMap.ker ((T.subScalar c).smulSub z) ≃ₗ[ℂ] LinearMap.ker (T.smulSub (z + c)) where
  toFun x :=
    ⟨⟨(x.1 : H), (T.subScalar_domain c) ▸ x.1.2⟩, by
      have hx := LinearMap.mem_ker.mp x.2
      rw [smulSub_apply, subScalar_apply] at hx
      rw [LinearMap.mem_ker, smulSub_apply]
      calc
        (z + c) • (x.1 : H) - T ⟨(x.1 : H), (T.subScalar_domain c) ▸ x.1.2⟩
            = z • (x.1 : H) - (T ⟨(x.1 : H), (T.subScalar_domain c) ▸ x.1.2⟩ - c • (x.1 : H)) := by
          module
        _ = 0 := hx⟩
  invFun y :=
    ⟨⟨(y.1 : H), (T.subScalar_domain c).symm ▸ y.1.2⟩, by
      have hy := LinearMap.mem_ker.mp y.2
      rw [smulSub_apply] at hy
      rw [LinearMap.mem_ker, smulSub_apply, subScalar_apply]
      calc
        z • (y.1 : H) - (T ⟨(y.1 : H), y.1.2⟩ - c • (y.1 : H))
            = (z + c) • (y.1 : H) - T y.1 := by module
        _ = 0 := hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Shifting a formally self-adjoint operator by a real scalar preserves formal self-adjointness. -/
theorem isFormalAdjoint_subScalar {T : H →ₗ.[ℂ] H} (hT : T.IsFormalAdjoint T)
    {c : ℂ} (hc : c.im = 0) :
    (T.subScalar c).IsFormalAdjoint (T.subScalar c) := by
  intro x y
  rw [subScalar_apply, subScalar_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right,
    hT ⟨(x : H), (T.subScalar_domain c) ▸ x.2⟩ ⟨(y : H), (T.subScalar_domain c) ▸ y.2⟩]
  have hconj : (starRingEnd ℂ) c = c := Complex.conj_eq_iff_im.mpr hc
  rw [hconj]

/-- Shifting a self-adjoint operator by a real scalar preserves self-adjointness. -/
theorem isSelfAdjoint_subScalar [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℂ} (hc : c.im = 0) :
    IsSelfAdjoint (T.subScalar c) := by
  have hc_eq : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc])
  rw [hc_eq]
  exact isSelfAdjoint_subScalar_ofReal hT c.re

/-- Resolvent characterization under scalar shift `T ↦ T - c I`. -/
theorem isResolventAt_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} {R : H →L[ℂ] H} :
    IsResolventAt (T.subScalar c) z R ↔ IsResolventAt T (z + c) R :=
  TauCeti.LinearPMap.isResolventAt_subScalar_iff

/-- Translation of the resolvent set under scalar shift `T ↦ T - c I`. -/
theorem mem_resolventSet_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).resolventSet ↔ z + c ∈ T.resolventSet :=
  TauCeti.LinearPMap.mem_resolventSet_subScalar_iff

/-- Translation of the resolvent operator under scalar shift `T ↦ T - c I`. -/
theorem resolvent_subScalar {T : H →ₗ.[ℂ] H} {c z : ℂ} (hz : z + c ∈ T.resolventSet) :
    (T.subScalar c).resolvent z = T.resolvent (z + c) :=
  TauCeti.LinearPMap.resolvent_subScalar hz

/-- Translation of the spectrum under scalar shift `T ↦ T - c I`. -/
theorem mem_spectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).spectrum ↔ z + c ∈ T.spectrum := by
  simp only [mem_spectrum_iff, mem_resolventSet_subScalar_iff]

/-- Translation of the real resolvent set under a real scalar shift. -/
theorem mem_realResolventSet_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realResolventSet ↔ r + a ∈ T.realResolventSet := by
  simp only [mem_realResolventSet_iff, Complex.ofReal_add, mem_resolventSet_subScalar_iff]

/-- Translation of the real spectrum under a real scalar shift. -/
theorem mem_realSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realSpectrum ↔ r + a ∈ T.realSpectrum := by
  simp only [mem_realSpectrum_iff, mem_spectrum_subScalar_iff, RCLike.ofReal_add]
  rfl

/-- Translation of the point spectrum under scalar shift `T ↦ T - c I`. -/
theorem mem_pointSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).pointSpectrum ↔ z + c ∈ T.pointSpectrum := by
  simp only [mem_pointSpectrum_iff]
  constructor
  · rintro ⟨x, hx0, hxe⟩
    refine ⟨⟨(x : H), (T.subScalar_domain c) ▸ x.2⟩, hx0, ?_⟩
    rw [subScalar_apply] at hxe
    calc
      T ⟨(x : H), (T.subScalar_domain c) ▸ x.2⟩
          = (T ⟨(x : H), (T.subScalar_domain c) ▸ x.2⟩ - c • (x : H)) + c • (x : H) := by module
      _ = z • (x : H) + c • (x : H) := by rw [hxe]
      _ = (z + c) • (x : H) := by module
  · rintro ⟨x, hx0, hxe⟩
    refine ⟨⟨(x : H), (T.subScalar_domain c).symm ▸ x.2⟩, hx0, ?_⟩
    rw [subScalar_apply, hxe]
    module

/-- Translation of the discrete spectrum under scalar shift `T ↦ T - c I`. -/
theorem mem_discreteSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).discreteSpectrum ↔ z + c ∈ T.discreteSpectrum := by
  simp only [mem_discreteSpectrum_iff, mem_spectrum_subScalar_iff, mem_pointSpectrum_subScalar_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · constructor <;> rintro ⟨r, hr, hball⟩ <;> refine ⟨r, hr, ?_⟩
    · ext w
      have hmem := Set.ext_iff.mp hball (w - c)
      simp only [Set.mem_inter_iff, Metric.mem_ball, mem_spectrum_subScalar_iff,
        Set.mem_singleton_iff, sub_add_cancel] at hmem ⊢
      have hdist : dist (w - c) z = dist w (z + c) := by
        simp only [dist_eq_norm]
        congr 1
        ring
      have heq : w - c = z ↔ w = z + c := sub_eq_iff_eq_add
      rwa [hdist, heq] at hmem
    · ext w
      have hmem := Set.ext_iff.mp hball (w + c)
      simp only [Set.mem_inter_iff, Metric.mem_ball, mem_spectrum_subScalar_iff,
        Set.mem_singleton_iff] at hmem ⊢
      have hdist : dist (w + c) (z + c) = dist w z := by
        simp only [dist_eq_norm, add_sub_add_right_eq_sub]
      have heq : w + c = z + c ↔ w = z := add_left_inj c
      rwa [hdist, heq] at hmem
  · exact ⟨fun _ ↦ (kerSmulSubSubScalarEquiv T c z).finiteDimensional,
      fun _ ↦ (kerSmulSubSubScalarEquiv T c z).symm.finiteDimensional⟩

/-- Translation of the non-discrete spectrum under scalar shift `T ↦ T - c I`. -/
theorem mem_nonDiscreteSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).nonDiscreteSpectrum ↔ z + c ∈ T.nonDiscreteSpectrum := by
  simp only [mem_nonDiscreteSpectrum_iff, mem_spectrum_subScalar_iff,
    mem_discreteSpectrum_subScalar_iff]

/-- Translation of the Weyl spectrum under scalar shift `T ↦ T - c I`. -/
theorem mem_weylSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {c z : ℂ} :
    z ∈ (T.subScalar c).weylSpectrum ↔ z + c ∈ T.weylSpectrum := by
  simp only [mem_weylSpectrum_iff]
  constructor
  · rintro ⟨u, horth, htend⟩
    refine ⟨fun n ↦ ⟨(u n : H), (T.subScalar_domain c) ▸ (u n).2⟩, horth, ?_⟩
    convert htend using 2 with n
    rw [subScalar_apply]
    congr 1
    module
  · rintro ⟨u, horth, htend⟩
    refine ⟨fun n ↦ ⟨(u n : H), (T.subScalar_domain c).symm ▸ (u n).2⟩, horth, ?_⟩
    convert htend using 2 with n
    rw [subScalar_apply]
    congr 1
    module

/-- Translation of the real point spectrum under a real scalar shift. -/
theorem mem_realPointSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realPointSpectrum ↔ r + a ∈ T.realPointSpectrum := by
  simp only [mem_realPointSpectrum_iff, Complex.ofReal_add, mem_pointSpectrum_subScalar_iff]

/-- Translation of the real discrete spectrum under a real scalar shift. -/
theorem mem_realDiscreteSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realDiscreteSpectrum ↔ r + a ∈ T.realDiscreteSpectrum := by
  simp only [mem_realDiscreteSpectrum_iff, Complex.ofReal_add, mem_discreteSpectrum_subScalar_iff]

/-- Translation of the real non-discrete spectrum under a real scalar shift. -/
theorem mem_realNonDiscreteSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realNonDiscreteSpectrum ↔ r + a ∈ T.realNonDiscreteSpectrum := by
  simp only [mem_realNonDiscreteSpectrum_iff, Complex.ofReal_add,
    mem_nonDiscreteSpectrum_subScalar_iff]

/-- Translation of the real Weyl spectrum under a real scalar shift. -/
theorem mem_realWeylSpectrum_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    r ∈ (T.subScalar (a : ℂ)).realWeylSpectrum ↔ r + a ∈ T.realWeylSpectrum := by
  simp only [mem_realWeylSpectrum_iff, Complex.ofReal_add, mem_weylSpectrum_subScalar_iff]

/-- Lower-bound translation under a real scalar shift: `T - a I ≥ γ ↔ T ≥ γ + a`. -/
theorem hasLowerBound_subScalar_iff {T : H →ₗ.[ℂ] H} {a γ : ℝ} :
    (T.subScalar (a : ℂ)).HasLowerBound γ ↔ T.HasLowerBound (γ + a) := by
  simp only [hasLowerBound_def]
  have hinner (x : T.domain) :
      RCLike.re ⟪(x : H), T x - (a : ℂ) • (x : H)⟫_ℂ =
        RCLike.re ⟪(x : H), T x⟫_ℂ - a * ‖(x : H)‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right]
    simp [← Complex.ofReal_pow]
  constructor
  · intro h x
    have hx := h ⟨(x : H), (T.subScalar_domain (a : ℂ)).symm ▸ x.2⟩
    rw [subScalar_apply] at hx
    have hre := hinner x
    linarith
  · intro h x
    have hx := h ⟨(x : H), (T.subScalar_domain (a : ℂ)) ▸ x.2⟩
    rw [subScalar_apply]
    have hre := hinner ⟨(x : H), (T.subScalar_domain (a : ℂ)) ▸ x.2⟩
    linarith

/-- Translation of the complex spectral distance under `T ↦ T - c I`. -/
theorem spectralDist_subScalar (T : H →ₗ.[ℂ] H) (c z : ℂ) :
    (T.subScalar c).spectralDist z = T.spectralDist (z + c) := by
  have himg : (· + c) '' (T.subScalar c).spectrum = T.spectrum := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_spectrum_subScalar_iff.mp hu
    · intro hw
      refine ⟨w - c, ?_, sub_add_cancel w c⟩
      rw [mem_spectrum_subScalar_iff, sub_add_cancel]
      exact hw
  rw [spectralDist_def, spectralDist_def, ← himg, Metric.infDist_image (isometry_add_right c)]

/-- Translation of the real spectral distance under a real scalar shift. -/
theorem realSpectralDist_subScalar (T : H →ₗ.[ℂ] H) (a r : ℝ) :
    (T.subScalar (a : ℂ)).realSpectralDist r = T.realSpectralDist (r + a) := by
  have himg : (· + a) '' (T.subScalar (a : ℂ)).realSpectrum = T.realSpectrum := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_realSpectrum_subScalar_iff.mp hu
    · intro hw
      refine ⟨w - a, ?_, sub_add_cancel w a⟩
      rw [mem_realSpectrum_subScalar_iff, sub_add_cancel]
      exact hw
  rw [realSpectralDist_def, realSpectralDist_def, ← himg,
    Metric.infDist_image (isometry_add_right a)]

end SubScalar

/-! ### Spectral-distance bounds and resolvent norm identity -/

section SpectralDistanceBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `r I - T` is bounded below by `c > 0` on `T.domain`, every point of `T.realSpectrum` lies
at distance at least `c` from `r`. -/
theorem le_abs_sub_of_norm_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {r c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : T.domain, c * ‖(x : H)‖ ≤ ‖(r : ℂ) • (x : H) - T x‖)
    {s : ℝ} (hs : s ∈ T.realSpectrum) :
    c ≤ |r - s| := by
  have hr : (r : ℂ) ∈ T.resolventSet := hT.mem_resolventSet_of_norm_le hc hbound
  have hnorm : ‖T.resolvent (r : ℂ)‖ ≤ c⁻¹ := hT.norm_resolvent_le_of_norm_le hc hbound
  by_contra hlt
  push Not at hlt
  have hmul : ‖(s : ℂ) - (r : ℂ)‖ * ‖T.resolvent (r : ℂ)‖ < 1 := by
    have hsr : ‖(s : ℂ) - (r : ℂ)‖ = |r - s| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [hsr]
    calc
      |r - s| * ‖T.resolvent (r : ℂ)‖ ≤ |r - s| * c⁻¹ :=
        mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
      _ < c * c⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hc)
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hs_res : (s : ℂ) ∈ T.resolventSet :=
    TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hr hmul
  exact (T.mem_spectrum_iff (s : ℂ)).mp (mem_realSpectrum_iff.mp hs) hs_res

/-- A positive lower bound `c` on `‖r • x - T x‖` for a self-adjoint operator `T` bounds
`T.realSpectralDist r` from below whenever `T.realSpectrum` is nonempty. -/
theorem le_realSpectralDist_of_norm_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {r c : ℝ}
    (hc : 0 < c) (hbound : ∀ x : T.domain, c * ‖(x : H)‖ ≤ ‖(r : ℂ) • (x : H) - T x‖)
    (hne : T.realSpectrum.Nonempty) :
    c ≤ T.realSpectralDist r := by
  rw [realSpectralDist_def, Metric.le_infDist hne]
  intro s hs
  rw [Real.dist_eq]
  exact le_abs_sub_of_norm_le hT hc hbound hs

/-- For a self-adjoint operator `T`, the real spectral distance bounds `‖r • x - T x‖` from
below on `T.domain`. -/
theorem realSpectralDist_mul_norm_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (r : ℝ)
    (x : T.domain) :
    T.realSpectralDist r * ‖(x : H)‖ ≤ ‖(r : ℂ) • (x : H) - T x‖ := by
  set d : ℝ := T.realSpectralDist r
  have hd_nonneg : 0 ≤ d := T.realSpectralDist_nonneg r
  set S : H →ₗ.[ℂ] H := T.subScalar (r : ℂ)
  have hS : IsSelfAdjoint S := isSelfAdjoint_subScalar_ofReal hT r
  set P := S.realSpectralPVM hS
  set μ : Measure ℝ := P.diag (x : H)
  have hxS : (x : H) ∈ S.domain := (T.subScalar_domain (r : ℂ)).symm ▸ x.2
  have hnorm_eq : ‖S ⟨(x : H), hxS⟩‖ = ‖(r : ℂ) • (x : H) - T x‖ := by
    rw [subScalar_apply, norm_sub_rev]
  have hsq_eq : ‖S ⟨(x : H), hxS⟩‖ ^ 2 = ∫ t : ℝ, t ^ 2 ∂μ :=
    norm_sq_apply_eq_integral_realSpectralPVM hS ⟨(x : H), hxS⟩
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) μ :=
    (mem_domain_iff_integrable_sq_realSpectralPVM hS (x : H)).mp hxS
  have hmeas_zero : μ S.realSpectrumᶜ = 0 := by
    have hclosed : _root_.IsClosed S.realSpectrum := S.isClosed_realSpectrum
    rw [P.diag_apply_eq_zero_iff hclosed.isOpen_compl.measurableSet (x : H)]
    have hdisj : Disjoint S.realSpectrumᶜ (Complex.ofReal ⁻¹' S.spectrum) := by
      rw [Set.disjoint_left]
      intro t ht hspec
      exact ht (mem_realSpectrum_iff.mpr hspec)
    have hproj : P.proj S.realSpectrumᶜ hclosed.isOpen_compl.measurableSet = 0 :=
      realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hS hclosed.isOpen_compl.measurableSet hdisj
    rw [hproj, _root_.zero_apply]
  have hae : ∀ᵐ t ∂μ, d ^ 2 ≤ t ^ 2 := by
    have hmem : ∀ᵐ t ∂μ, t ∈ S.realSpectrum := by
      rw [ae_iff]
      exact hmeas_zero
    filter_upwards [hmem] with t ht
    have htr : t + r ∈ T.realSpectrum := mem_realSpectrum_subScalar_iff.mp ht
    have hd_le : d ≤ |t| := by
      have hdist : d ≤ dist r (t + r) := Metric.infDist_le_dist_of_mem htr
      have hreq : dist r (t + r) = |t| := by
        rw [Real.dist_eq, show r - (t + r) = -t by ring, abs_neg]
      rwa [hreq] at hdist
    have hsq : d ^ 2 ≤ |t| ^ 2 := sq_le_sq' (by linarith [abs_nonneg t]) hd_le
    simpa [sq_abs] using hsq
  have hint_le : d ^ 2 * ‖(x : H)‖ ^ 2 ≤ ‖S ⟨(x : H), hxS⟩‖ ^ 2 := by
    rw [hsq_eq]
    calc
      d ^ 2 * ‖(x : H)‖ ^ 2 = ∫ _ : ℝ, d ^ 2 ∂μ := by
        rw [integral_const, smul_eq_mul, mul_comm, P.diag_real_univ]
      _ ≤ ∫ t : ℝ, t ^ 2 ∂μ := integral_mono_ae (integrable_const _) hint_sq hae
  rw [← hnorm_eq]
  have hmul_sq : (d * ‖(x : H)‖) ^ 2 ≤ ‖S ⟨(x : H), hxS⟩‖ ^ 2 := by
    rwa [mul_pow]
  exact (sq_le_sq₀ (mul_nonneg hd_nonneg (norm_nonneg _)) (norm_nonneg _)).mp hmul_sq

/-- Resolvent-norm upper bound for a self-adjoint operator in terms of the real spectral
distance. -/
theorem norm_resolvent_le_inv_realSpectralDist {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {r : ℝ} (hr : r ∈ T.realResolventSet) (hne : T.realSpectrum.Nonempty) :
    ‖T.resolvent (r : ℂ)‖ ≤ (T.realSpectralDist r)⁻¹ :=
  hT.norm_resolvent_le_of_norm_le
    (T.realSpectralDist_pos_of_mem_realResolventSet hr hne)
    (realSpectralDist_mul_norm_le hT r)

/-- Exact reciprocal-distance formula for the resolvent norm of a self-adjoint operator at a real
resolvent point. -/
theorem norm_resolvent_eq_inv_realSpectralDist {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {r : ℝ} (hr : r ∈ T.realResolventSet) (hne : T.realSpectrum.Nonempty) :
    ‖T.resolvent (r : ℂ)‖ = (T.realSpectralDist r)⁻¹ := by
  refine le_antisymm (norm_resolvent_le_inv_realSpectralDist hT hr hne) ?_
  have hd_pos : 0 < T.realSpectralDist r := T.realSpectralDist_pos_of_mem_realResolventSet hr hne
  have hge : ∀ s ∈ T.realSpectrum, 1 ≤ |r - s| * ‖T.resolvent (r : ℂ)‖ := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have hmul : ‖(s : ℂ) - (r : ℂ)‖ * ‖T.resolvent (r : ℂ)‖ < 1 := by
      have hsr : ‖(s : ℂ) - (r : ℂ)‖ = |r - s| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rwa [hsr]
    exact (T.mem_spectrum_iff (s : ℂ)).mp (mem_realSpectrum_iff.mp hs)
      (TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one (mem_realResolventSet_iff.mp hr) hmul)
  obtain ⟨s₀, hs₀⟩ := hne
  have hR_pos : 0 < ‖T.resolvent (r : ℂ)‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖T.resolvent (r : ℂ)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have h1 := hge s₀ hs₀
    rw [h0, mul_zero] at h1
    linarith
  have hinv_le : ‖T.resolvent (r : ℂ)‖⁻¹ ≤ T.realSpectralDist r := by
    rw [realSpectralDist_def, Metric.le_infDist ⟨s₀, hs₀⟩]
    intro s hs
    rw [Real.dist_eq, inv_le_iff_one_le_mul₀' hR_pos, mul_comm]
    exact hge s hs
  exact (inv_le_comm₀ hR_pos hd_pos).mp hinv_le

end SpectralDistanceBounds

/-! ### Coercive invertibility of self-adjoint operators -/

section Coercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A coercive quadratic-form bound `c * ‖x‖^2 ≤ ‖⟪x, T x⟫‖` implies the operator lower bound
`c * ‖x‖ ≤ ‖T x‖` via Cauchy--Schwarz. -/
theorem norm_apply_ge_of_coercive {T : H →ₗ.[ℂ] H} {c : ℝ}
    (hcoerc : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ ‖⟪(x : H), T x⟫_ℂ‖) (x : T.domain) :
    c * ‖(x : H)‖ ≤ ‖T x‖ := by
  by_cases hx0 : (x : H) = 0
  · simp [hx0, norm_nonneg]
  · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
    have hcs : ‖⟪(x : H), T x⟫_ℂ‖ ≤ ‖(x : H)‖ * ‖T x‖ := norm_inner_le_norm (x : H) (T x)
    have hle : c * ‖(x : H)‖ * ‖(x : H)‖ ≤ ‖T x‖ * ‖(x : H)‖ := by
      calc
        c * ‖(x : H)‖ * ‖(x : H)‖ = c * ‖(x : H)‖ ^ 2 := by ring
        _ ≤ ‖⟪(x : H), T x⟫_ℂ‖ := hcoerc x
        _ ≤ ‖(x : H)‖ * ‖T x‖ := hcs
        _ = ‖T x‖ * ‖(x : H)‖ := mul_comm _ _
    exact le_of_mul_le_mul_right hle hpos

/-- Zero lies in the resolvent set of a coercive self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.zero_mem_resolventSet_of_coercive [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ ‖⟪(x : H), T x⟫_ℂ‖) :
    (0 : ℂ) ∈ T.resolventSet :=
  hT.mem_resolventSet_of_norm_le hc fun x ↦ by
    simpa only [zero_smul, zero_sub, norm_neg] using norm_apply_ge_of_coercive hcoerc x

/-- Norm bound `‖T.resolvent 0‖ ≤ c⁻¹` for a coercive self-adjoint operator. -/
theorem _root_.IsSelfAdjoint.norm_resolvent_zero_le_of_coercive [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ ‖⟪(x : H), T x⟫_ℂ‖) :
    ‖T.resolvent 0‖ ≤ c⁻¹ :=
  hT.norm_resolvent_le_of_norm_le hc fun x ↦ by
    simpa only [zero_smul, zero_sub, norm_neg] using norm_apply_ge_of_coercive hcoerc x

/-- The resolvent at `0` of a coercive self-adjoint operator is bounded self-adjoint. -/
theorem _root_.IsSelfAdjoint.isSelfAdjoint_resolvent_zero_of_coercive [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ ‖⟪(x : H), T x⟫_ℂ‖) :
    IsSelfAdjoint (T.resolvent 0) :=
  hT.isSelfAdjoint_resolvent (hT.zero_mem_resolventSet_of_coercive hc hcoerc) (by simp)

/-- A coercive self-adjoint operator is bijective from its domain onto `H`. -/
theorem _root_.IsSelfAdjoint.bijective_of_coercive [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ x : T.domain, c * ‖(x : H)‖ ^ 2 ≤ ‖⟪(x : H), T x⟫_ℂ‖) :
    Function.Bijective T := by
  have hbij := smul_sub_bijective (hT.zero_mem_resolventSet_of_coercive hc hcoerc)
  have hneg : (fun x : T.domain ↦ -T x) = (fun x : T.domain ↦ (0 : ℂ) • (x : H) - T x) := by
    ext x
    simp
  rw [← hneg] at hbij
  have hcomp : (fun x : T.domain ↦ T x) = Neg.neg ∘ (fun x : T.domain ↦ -T x) := by
    ext x
    simp
  change Function.Bijective (fun x : T.domain ↦ T x)
  rw [hcomp]
  exact neg_involutive.bijective.comp hbij

end Coercive

/-! ### Simple isolated eigenvalues and Lebesgue spectral parts -/

section SimpleAndLebesgue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def kerSmulSubUnitaryConjEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (z : ℂ) :
    LinearMap.ker ((unitaryConj U T).smulSub z) ≃ₗ[ℂ] LinearMap.ker (T.smulSub z) where
  toFun x :=
    ⟨⟨U.symm (x.1 : H'), (mem_unitaryConj_domain_iff (U := U) (A := T)).mp x.1.2⟩, by
      have hx := LinearMap.mem_ker.mp x.2
      rw [smulSub_apply, unitaryConj_apply] at hx
      rw [LinearMap.mem_ker, smulSub_apply]
      apply U.injective
      rw [U.map_sub, U.map_smul, U.apply_symm_apply, U.map_zero]
      exact hx⟩
  invFun y :=
    ⟨⟨U (y.1 : H), map_mem_unitaryConj_domain U T y.1⟩, by
      have hy := LinearMap.mem_ker.mp y.2
      rw [smulSub_apply] at hy
      rw [LinearMap.mem_ker, smulSub_apply, unitaryConj_apply_map, ← U.map_smul, ← U.map_sub, hy,
        U.map_zero]⟩
  map_add' x y := by
    ext
    simp
  map_smul' a x := by
    ext
    simp
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp

/-- A real number `r` is a simple isolated eigenvalue of `T` if it belongs to the real discrete
spectrum and its eigenspace has complex dimension `1`. -/
def IsSimpleIsolatedEigenvalue (T : H →ₗ.[ℂ] H) (r : ℝ) : Prop :=
  r ∈ T.realDiscreteSpectrum ∧ Module.finrank ℂ (LinearMap.ker (T.smulSub (r : ℂ))) = 1

/-- Unfolding identity for `LinearPMap.IsSimpleIsolatedEigenvalue`. -/
theorem isSimpleIsolatedEigenvalue_def (T : H →ₗ.[ℂ] H) (r : ℝ) :
    T.IsSimpleIsolatedEigenvalue r ↔
      r ∈ T.realDiscreteSpectrum ∧ Module.finrank ℂ (LinearMap.ker (T.smulSub (r : ℂ))) = 1 :=
  Iff.rfl

/-- Simple isolated eigenvalues translate by `r ↦ r + a` under `T ↦ T.subScalar (a : ℂ)`. -/
theorem isSimpleIsolatedEigenvalue_subScalar_iff {T : H →ₗ.[ℂ] H} {a r : ℝ} :
    (T.subScalar (a : ℂ)).IsSimpleIsolatedEigenvalue r ↔ T.IsSimpleIsolatedEigenvalue (r + a) := by
  simp only [isSimpleIsolatedEigenvalue_def, mem_realDiscreteSpectrum_subScalar_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Complex.ofReal_add, (kerSmulSubSubScalarEquiv T (a : ℂ) (r : ℂ)).finrank_eq]

/-- Simple isolated eigenvalues are invariant under unitary conjugation. -/
theorem isSimpleIsolatedEigenvalue_unitaryConj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (U : H ≃ₗᵢ[ℂ] H') (T : H →ₗ.[ℂ] H) (r : ℝ) :
    (unitaryConj U T).IsSimpleIsolatedEigenvalue r ↔ T.IsSimpleIsolatedEigenvalue r := by
  simp only [isSimpleIsolatedEigenvalue_def, mem_realDiscreteSpectrum_iff,
    discreteSpectrum_unitaryConj]
  refine and_congr_right fun _ ↦ ?_
  rw [(kerSmulSubUnitaryConjEquiv U T (r : ℂ)).finrank_eq]

private lemma isClosed_pvmSupport [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H)
    (Q : H →L[ℂ] H) :
    _root_.IsClosed
      {r : ℝ | ∀ ε > 0, (P.proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo).comp Q ≠ 0} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro r hr
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not] at hr
  obtain ⟨ε, hε, hzero⟩ := hr
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq] at hs
  have hsub_lt : r - ε < s := by linarith [(abs_lt.mp hs).1]
  have hlt_add : s < r + ε := by linarith [(abs_lt.mp hs).2]
  set δ : ℝ := min (s - (r - ε)) (r + ε - s)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hsubset : Set.Ioo (s - δ) (s + δ) ⊆ Set.Ioo (r - ε) (r + ε) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · linarith [ht.1, min_le_left (s - (r - ε)) (r + ε - s)]
    · linarith [ht.2, min_le_right (s - (r - ε)) (r + ε - s)]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_not]
  refine ⟨δ, hδ, ?_⟩
  have hmul : P.proj (Set.Ioo (s - δ) (s + δ)) measurableSet_Ioo =
      (P.proj (Set.Ioo (s - δ) (s + δ)) measurableSet_Ioo).comp
        (P.proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo) :=
    (P.proj_mul_eq_left_of_subset hsubset measurableSet_Ioo measurableSet_Ioo).symm
  rw [hmul, ContinuousLinearMap.comp_assoc, hzero, ContinuousLinearMap.comp_zero]

private lemma pvmSupport_subset_realSpectrum [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (Q : H →L[ℂ] H) :
    {r : ℝ | ∀ ε > 0, ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε))
      measurableSet_Ioo).comp Q ≠ 0} ⊆ T.realSpectrum := by
  intro r hr
  by_contra hnot
  have hopen : _root_.IsOpen T.realSpectrumᶜ := T.isClosed_realSpectrum.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen r hnot
  have hdisj : Disjoint (Set.Ioo (r - ε) (r + ε)) (Complex.ofReal ⁻¹' T.spectrum) := by
    rw [Set.disjoint_left]
    intro s hs hspec
    have hs_ball : s ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hball hs_ball (mem_realSpectrum_iff.mpr hspec)
  have hzero : (T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo = 0 :=
    realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hT measurableSet_Ioo hdisj
  have hne := hr ε hε
  rw [hzero, ContinuousLinearMap.zero_comp] at hne
  exact hne rfl

/-- Open-interval projection-valued-measure characterization of `LinearPMap.realAcSpectrum`:
a real point `r` lies in `T.realAcSpectrum hT` if and only if every open neighborhood
`(r - ε, r + ε)` has nonzero spectral projection on the absolutely continuous subspace. -/
@[simp]
theorem mem_realAcSpectrum_iff [CompleteSpace H] {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T}
    {r : ℝ} :
    r ∈ T.realAcSpectrum hT ↔
      ∀ ε > 0,
        ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo).comp
          (T.realSpectralPVM hT).acProjection ≠ 0 := by
  constructor
  · intro hr
    have hsub : T.realAcSpectrum hT ⊆
        {s : ℝ | ∀ ε > 0,
          ((T.realSpectralPVM hT).proj (Set.Ioo (s - ε) (s + ε)) measurableSet_Ioo).comp
            (T.realSpectralPVM hT).acProjection ≠ 0} := by
      rw [realAcSpectrum_def]
      refine closure_minimal (Set.iUnion_subset fun ψ s hs ε hε ↦ ?_)
        (isClosed_pvmSupport (T.realSpectralPVM hT) (T.realSpectralPVM hT).acProjection)
      intro hzero
      have happ :
          ((T.realSpectralPVM hT).proj (Set.Ioo (s - ε) (s + ε)) measurableSet_Ioo)
            ((T.realSpectralPVM hT).acProjection ψ) = 0 :=
        congrArg (fun f : H →L[ℂ] H ↦ f ψ) hzero
      have hdiag0 : (T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)
          (Set.Ioo (s - ε) (s + ε)) = 0 :=
        ((T.realSpectralPVM hT).diag_apply_eq_zero_iff measurableSet_Ioo _).mpr happ
      exact Measure.notMem_support_iff.mpr
        ((Filter.eventually_smallSets_subset.mpr
          (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).mono
            fun U hU ↦ measure_mono_null hU hdiag0) hs
    exact hsub hr
  · intro hr
    rw [realAcSpectrum_def, Metric.mem_closure_iff]
    intro ε hε
    have hproj_ne := hr ε hε
    obtain ⟨ψ, hψ_ne⟩ : ∃ ψ : H,
        ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo)
          ((T.realSpectralPVM hT).acProjection ψ) ≠ 0 := by
      by_contra! hall
      exact hproj_ne (ContinuousLinearMap.ext hall)
    have hball_eq : Metric.ball r ε = Set.Ioo (r - ε) (r + ε) := Real.ball_eq_Ioo r ε
    have hdiag_pos : 0 < (T.realSpectralPVM hT).diag ((T.realSpectralPVM hT).acProjection ψ)
        (Metric.ball r ε) := by
      rw [hball_eq]
      exact pos_iff_ne_zero.2 fun h0 ↦ hψ_ne
        (((T.realSpectralPVM hT).diag_apply_eq_zero_iff measurableSet_Ioo _).1 h0)
    obtain ⟨y, hy_ball, hy_supp⟩ := Measure.nonempty_inter_support_of_pos hdiag_pos
    exact ⟨y, Set.mem_iUnion.2 ⟨ψ, hy_supp⟩, by simpa [Metric.mem_ball, dist_comm] using hy_ball⟩

/-- The absolutely continuous spectrum is contained in the real spectrum. -/
theorem realAcSpectrum_subset_realSpectrum [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) :
    T.realAcSpectrum hT ⊆ T.realSpectrum :=
  fun _ hr ↦ mem_realSpectrum_iff.2 (T.realAcSpectrum_subset_preimage_spectrum hT hr)

/-- If the absolutely continuous subspace is trivial, then `realAcSpectrum` is empty. -/
theorem realAcSpectrum_eq_empty_of_absolutelyContinuousSubspace_eq_bot [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hbot : (T.realSpectralPVM hT).absolutelyContinuousSubspace = ⊥) :
    T.realAcSpectrum hT = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false, mem_realAcSpectrum_iff, not_forall, not_not]
  refine ⟨1, one_pos, ?_⟩
  have hQ : (T.realSpectralPVM hT).acProjection = 0 := by
    ext ψ
    have hmem := (T.realSpectralPVM hT).acProjection_apply_mem ψ
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using hmem
  rw [hQ, ContinuousLinearMap.comp_zero]

/-- The singularly continuous spectrum of a self-adjoint operator `T`, defined as the topological
support of the restriction of its spectral projection-valued measure to the singularly continuous
subspace. -/
def realScSpectrum [CompleteSpace H] (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) : Set ℝ :=
  {r : ℝ | ∀ ε > 0,
    ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo).comp
      (T.realSpectralPVM hT).scProjection ≠ 0}

/-- Unfolding identity for `LinearPMap.realScSpectrum`. -/
theorem realScSpectrum_def [CompleteSpace H] (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) :
    T.realScSpectrum hT =
      {r : ℝ | ∀ ε > 0,
        ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo).comp
          (T.realSpectralPVM hT).scProjection ≠ 0} := (rfl)

/-- Membership characterization for `LinearPMap.realScSpectrum`. -/
@[simp]
theorem mem_realScSpectrum_iff [CompleteSpace H] {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T}
    {r : ℝ} :
    r ∈ T.realScSpectrum hT ↔
      ∀ ε > 0,
        ((T.realSpectralPVM hT).proj (Set.Ioo (r - ε) (r + ε)) measurableSet_Ioo).comp
          (T.realSpectralPVM hT).scProjection ≠ 0 :=
  Iff.rfl

/-- The singularly continuous spectrum of a self-adjoint operator is closed in `ℝ`. -/
theorem isClosed_realScSpectrum [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    _root_.IsClosed (T.realScSpectrum hT) :=
  isClosed_pvmSupport (T.realSpectralPVM hT) (T.realSpectralPVM hT).scProjection

/-- The singularly continuous spectrum is contained in the real spectrum. -/
theorem realScSpectrum_subset_realSpectrum [CompleteSpace H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) :
    T.realScSpectrum hT ⊆ T.realSpectrum :=
  pvmSupport_subset_realSpectrum hT (T.realSpectralPVM hT).scProjection

/-- If the singularly continuous subspace is trivial, then `realScSpectrum` is empty. -/
theorem realScSpectrum_eq_empty_of_singularContinuousSubspace_eq_bot [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hbot : (T.realSpectralPVM hT).singularContinuousSubspace = ⊥) :
    T.realScSpectrum hT = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false, mem_realScSpectrum_iff, not_forall, not_not]
  refine ⟨1, one_pos, ?_⟩
  have hQ : (T.realSpectralPVM hT).scProjection = 0 := by
    ext ψ
    have hmem := (T.realSpectralPVM hT).scProjection_apply_mem ψ
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using hmem
  rw [hQ, ContinuousLinearMap.comp_zero]

end SimpleAndLebesgue

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: `1` is a simple isolated eigenvalue of `invSuccDiagPMap` on `ℓ²(ℕ, ℂ)`. -/
theorem one_isSimpleIsolatedEigenvalue_invSuccDiagPMap :
    invSuccDiagPMap.IsSimpleIsolatedEigenvalue 1 := by
  rw [isSimpleIsolatedEigenvalue_def]
  refine ⟨?_, ?_⟩
  · simpa [mem_realDiscreteSpectrum_iff] using one_mem_discreteSpectrum_invSuccDiagPMap
  let φ : LinearMap.ker (invSuccDiagPMap.smulSub (1 : ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (x.1 : lp (fun _ : ℕ ↦ ℂ) 2) 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hv : ∀ v : LinearMap.ker (invSuccDiagPMap.smulSub (1 : ℂ)), φ v = 0 → v = 0 := by
      intro v hv0
      refine Subtype.ext (Subtype.ext (lp.ext (funext fun i ↦ ?_)))
      rcases i with _ | k
      · exact hv0
      · have hv_ker := LinearMap.mem_ker.mp v.2
        rw [smulSub_apply, one_smul, invSuccDiagPMap_apply, sub_eq_zero] at hv_ker
        have hk := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (k + 1)) hv_ker
        rw [invSuccDiagCLM_apply_apply] at hk
        have hne1 : (1 / (((k + 1 : ℕ) : ℂ) + 1) : ℂ) ≠ 1 := by
          intro heq
          rw [one_div, inv_eq_one] at heq
          have hre := congrArg Complex.re heq
          simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Nat.cast_add,
            Nat.cast_one] at hre
          linarith [Nat.cast_nonneg (α := ℝ) k]
        by_contra hnz
        exact hne1 (mul_right_cancel₀ hnz (by simpa using hk.symm))
    exact sub_eq_zero.mp (hv (x - y) (sub_eq_zero.mpr hxy))
  have hφ_surj : Function.Surjective φ := by
    intro c
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) c
    have he0_ker : (⟨e0, trivial⟩ : invSuccDiagPMap.domain) ∈
        LinearMap.ker (invSuccDiagPMap.smulSub (1 : ℂ)) := by
      rw [LinearMap.mem_ker, smulSub_apply, one_smul, invSuccDiagPMap_apply, sub_eq_zero]
      refine lp.ext (funext fun i ↦ ?_)
      rw [invSuccDiagCLM_apply_apply]
      rcases i with _ | k
      · simp [e0]
      · simp [e0, lp.single_apply]
    refine ⟨⟨⟨e0, trivial⟩, he0_ker⟩, ?_⟩
    dsimp [φ, e0]
    exact lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 2 0 c
  have hequiv : LinearMap.ker (invSuccDiagPMap.smulSub (1 : ℂ)) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  simpa using hequiv.finrank_eq

/-- Negative witness: `0` is not a simple isolated eigenvalue of `invSuccDiagPMap`. -/
theorem not_zero_isSimpleIsolatedEigenvalue_invSuccDiagPMap :
    ¬ invSuccDiagPMap.IsSimpleIsolatedEigenvalue 0 := by
  intro h
  exact zero_notMem_discreteSpectrum_invSuccDiagPMap
    (by simpa [mem_realDiscreteSpectrum_iff] using h.1)

/-- Positive witness for coercive invertibility and spectral distance on `EuclideanSpace ℂ (Fin 2)`:
the identity operator is self-adjoint, coercive with constant `1`, bijective, has self-adjoint
resolvent at `0` of norm at most `1`, and satisfies `realSpectralDist 0 = 1`. -/
theorem exists_coercive_selfAdjoint_euclideanSpace :
    ∃ T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint T ∧
      (0 : ℂ) ∈ T.resolventSet ∧
      ‖T.resolvent 0‖ ≤ 1 ∧
      IsSelfAdjoint (T.resolvent 0) ∧
      Function.Bijective T ∧
      T.realSpectralDist 0 = 1 := by
  let Iclm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Iclm.toLinearMap.toPMap ⊤
  have hT : IsSelfAdjoint T := isSelfAdjoint_toPMap_top (_root_.IsSelfAdjoint.one _)
  have hcoerc : ∀ x : T.domain,
      (1 : ℝ) * ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤
        ‖⟪(x : EuclideanSpace ℂ (Fin 2)), T x⟫_ℂ‖ := by
    intro x
    have hTx : T x = (x : EuclideanSpace ℂ (Fin 2)) := rfl
    rw [hTx, one_mul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have h0_res : (0 : ℂ) ∈ T.resolventSet :=
    hT.zero_mem_resolventSet_of_coercive one_pos hcoerc
  have hnorm : ‖T.resolvent 0‖ ≤ 1 := by
    simpa using hT.norm_resolvent_zero_le_of_coercive one_pos hcoerc
  have hres_sa : IsSelfAdjoint (T.resolvent 0) :=
    hT.isSelfAdjoint_resolvent_zero_of_coercive one_pos hcoerc
  have hbij : Function.Bijective T := hT.bijective_of_coercive one_pos hcoerc
  have h1_spec : (1 : ℝ) ∈ T.realSpectrum := by
    rw [mem_realSpectrum_iff]
    refine pointSpectrum_subset_spectrum T ?_
    rw [mem_pointSpectrum_iff]
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    refine ⟨⟨e0, trivial⟩, ?_, ?_⟩
    · intro h0
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
      simp [e0] at this
    · change e0 = (1 : ℂ) • e0
      simp
  have hdist : T.realSpectralDist 0 = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        T.realSpectralDist 0 ≤ dist (0 : ℝ) 1 := Metric.infDist_le_dist_of_mem h1_spec
        _ = 1 := by norm_num
    · exact le_realSpectralDist_of_norm_le hT one_pos
        (fun x ↦ by simpa only [Complex.ofReal_zero, zero_smul, zero_sub, norm_neg] using
          norm_apply_ge_of_coercive hcoerc x)
        ⟨1, h1_spec⟩
  exact ⟨T, hT, h0_res, hnorm, hres_sa, hbij, hdist⟩

/-- Negative witness: the zero operator on `EuclideanSpace ℂ (Fin 2)` is self-adjoint, fails
coercive invertibility at `0`, and is not bijective. -/
theorem exists_noncoercive_selfAdjoint_euclideanSpace :
    ∃ T : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint T ∧ (0 : ℂ) ∉ T.resolventSet ∧ ¬ Function.Bijective T := by
  refine ⟨0, isSelfAdjoint_zero, ?_, ?_⟩
  · intro h0
    have h1 : (0 : ℂ) ∈ (0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ]
        EuclideanSpace ℂ (Fin 2)).spectrum := by
      refine pointSpectrum_subset_spectrum _ ?_
      rw [mem_pointSpectrum_iff]
      let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
      refine ⟨⟨e0, trivial⟩, ?_, ?_⟩
      · intro he
        have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he
        simp [e0] at this
      · simp
    exact ((0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ]
      EuclideanSpace ℂ (Fin 2)).mem_spectrum_iff 0).mp h1 h0
  · intro hbij
    let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    have hneq : (⟨e0, trivial⟩ : (0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ]
        EuclideanSpace ℂ (Fin 2)).domain) ≠ 0 := by
      intro he
      have := congrArg (fun v : (0 : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ]
          EuclideanSpace ℂ (Fin 2)).domain ↦ (v : EuclideanSpace ℂ (Fin 2)) 0) he
      simp [e0] at this
    exact hneq (hbij.1 (by simp))

end Witnesses

end LinearPMap

end
