module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BesselInterp

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Cylindrical Plancherel Disintegration and Agmon Product Waves

This module establishes the cylindrical Fourier-Plancherel disintegration on
`TauCeti.CoordinateSpace (n + 1)` into slices along the first real coordinate and provides
parameter-dependent Sobolev norms `paramSobolevNormSq` and Agmon product waves `prodWave` with
uniform $\zeta$-parameterized norm bounds.

## Main declarations

- `Microlocal.consCoord`, `Microlocal.tailCoord`, `Microlocal.consCoordMeasEquiv`
- `Microlocal.sliceSchwartz`, `Microlocal.partialFourierX`, `Microlocal.paramSobolevNormSq`
- `Microlocal.norm_toBessel_sq_eq_integral_paramSobolevNormSq`
- `Microlocal.prodSchwartz`, `Microlocal.modulateSchwartz`, `Microlocal.prodWave`
- `Microlocal.exists_agmon_norm_bounds`
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Filter Set Topology
open scoped ContDiff SchwartzMap BesselPotentialSpace RealInnerProductSpace LineDeriv ENNReal

namespace Microlocal

/-! ### Section 4: Cylindrical Plancherel Disintegration and Agmon Product Waves -/

section CylindricalFourier

variable {n : ℕ}

private lemma inner_single_one {d : ℕ} (ξ : TauCeti.CoordinateSpace d) (j : Fin d) :
    ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫ = ξ j := by
  simp [EuclideanSpace.inner_single_right]

/-- Coordinate concatenation `ℝ × CoordinateSpace n → CoordinateSpace (n + 1)` placing the real
variable in slot `0`. -/
def consCoord (x : ℝ) (y : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace (n + 1) :=
  WithLp.toLp 2 (Fin.cons x y.ofLp)

/-- Tail projection `CoordinateSpace (n + 1) → CoordinateSpace n` dropping slot `0`. -/
def tailCoord (p : TauCeti.CoordinateSpace (n + 1)) : TauCeti.CoordinateSpace n :=
  WithLp.toLp 2 (fun i : Fin n ↦ p i.succ)

@[simp]
lemma consCoord_zero (x : ℝ) (y : TauCeti.CoordinateSpace n) :
    consCoord x y 0 = x := by
  rfl

@[simp]
lemma consCoord_succ (x : ℝ) (y : TauCeti.CoordinateSpace n) (i : Fin n) :
    consCoord x y i.succ = y i := by
  rfl

@[simp]
lemma tailCoord_apply (p : TauCeti.CoordinateSpace (n + 1)) (i : Fin n) :
    tailCoord p i = p i.succ := by
  rfl

@[simp]
lemma tailCoord_consCoord (x : ℝ) (y : TauCeti.CoordinateSpace n) :
    tailCoord (consCoord x y) = y := by
  ext i
  rfl

@[simp]
lemma consCoord_head_tail (p : TauCeti.CoordinateSpace (n + 1)) :
    consCoord (p 0) (tailCoord p) = p := by
  ext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

lemma norm_consCoord_sq (x : ℝ) (y : TauCeti.CoordinateSpace n) :
    ‖consCoord x y‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [consCoord_zero, consCoord_succ, Real.norm_eq_abs, sq_abs]

lemma inner_consCoord (x₁ x₂ : ℝ) (y₁ y₂ : TauCeti.CoordinateSpace n) :
    ⟪consCoord x₁ y₁, consCoord x₂ y₂⟫ = x₁ * x₂ + ⟪y₁, y₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_succ,
    consCoord_zero, consCoord_succ]
  ring

/-- Volume-preserving measurable equivalence `ℝ × CoordinateSpace n ≃ᵐ CoordinateSpace (n + 1)`. -/
def consCoordMeasEquiv (n : ℕ) :
    ℝ × TauCeti.CoordinateSpace n ≃ᵐ TauCeti.CoordinateSpace (n + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

lemma consCoordMeasEquiv_apply (x : ℝ) (y : TauCeti.CoordinateSpace n) :
    consCoordMeasEquiv n (x, y) = consCoord x y := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;>
    simp [consCoordMeasEquiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr]

lemma measurePreserving_consCoordMeasEquiv (n : ℕ) :
    MeasurePreserving (consCoordMeasEquiv n) volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)))

/-- Continuous linear map embedding `CoordinateSpace n` into slot `1..n` of
`CoordinateSpace (n + 1)`. -/
private def tailEmbedCLM (n : ℕ) :
    TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := consCoord 0
      map_add' := fun y₁ y₂ ↦ by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
      map_smul' := fun c y ↦ by
        ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i }

private lemma norm_tailEmbedCLM_le (n : ℕ) : ‖tailEmbedCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  have hsq : ‖tailEmbedCLM n y‖ ^ 2 = ‖y‖ ^ 2 := by
    change ‖consCoord 0 y‖ ^ 2 = ‖y‖ ^ 2
    rw [norm_consCoord_sq, zero_pow two_ne_zero, zero_add]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le

/-- Slicing a Schwartz function $v \in \mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$ at fixed first
coordinate $\zeta \in \mathbb{R}$ yields a Schwartz function in
$\mathcal{S}(\mathbb{R}^n, \mathbb{C})$. -/
def sliceSchwartz (ζ : ℝ) (v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    𝓢(TauCeti.CoordinateSpace n, ℂ) where
  toFun η := v (consCoord ζ η)
  smooth' := by
    have haff : (fun η ↦ consCoord ζ η) = fun η ↦ consCoord ζ 0 + tailEmbedCLM n η := by
      funext η; ext i; refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
    rw [show (fun η ↦ v (consCoord ζ η)) = v ∘ (fun η ↦ consCoord ζ 0 + tailEmbedCLM n η) by
      funext η; dsimp only [Function.comp_apply]; rw [← congrFun haff η]]
    exact v.smooth'.comp (contDiff_const.add (tailEmbedCLM n).contDiff)
  decay' k m := by
    obtain ⟨C, hC⟩ := v.decay' k m
    refine ⟨max C 0, fun η ↦ ?_⟩
    have haff : (fun y ↦ v (consCoord ζ y)) =
        (fun z ↦ v (consCoord ζ 0 + z)) ∘ tailEmbedCLM n := by
      funext y
      congr 1
      ext i; refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
    have hd_comp : ‖iteratedFDeriv ℝ m (fun y ↦ v (consCoord ζ y)) η‖ ≤
        ‖iteratedFDeriv ℝ m v (consCoord ζ η)‖ := by
      rw [haff]
      have hf_sm : ContDiff ℝ ∞ (fun z : TauCeti.CoordinateSpace (n + 1) ↦ v (consCoord ζ 0 + z)) :=
        v.smooth'.comp (contDiff_const.add contDiff_id)
      have h1 := (tailEmbedCLM n).norm_iteratedFDeriv_comp_right_le (i := m) hf_sm η
        (by exact_mod_cast le_top)
      have h2 : iteratedFDeriv ℝ m (fun z ↦ v (consCoord ζ 0 + z)) (tailEmbedCLM n η) =
          iteratedFDeriv ℝ m v (consCoord ζ 0 + tailEmbedCLM n η) :=
        iteratedFDeriv_comp_add_left m (consCoord ζ 0) (tailEmbedCLM n η)
      have h3 : consCoord ζ 0 + tailEmbedCLM n η = consCoord ζ η := by
        ext i; refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
      rw [h2, h3] at h1
      calc ‖iteratedFDeriv ℝ m ((fun z ↦ v (consCoord ζ 0 + z)) ∘ tailEmbedCLM n) η‖
          ≤ ‖iteratedFDeriv ℝ m v (consCoord ζ η)‖ * ‖tailEmbedCLM n‖ ^ m := h1
        _ ≤ ‖iteratedFDeriv ℝ m v (consCoord ζ η)‖ * 1 ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_tailEmbedCLM_le n) m)
              (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ m v (consCoord ζ η)‖ := by simp
    have hη_le : ‖η‖ ≤ ‖consCoord ζ η‖ := by
      have hsq : ‖η‖ ^ 2 ≤ ‖consCoord ζ η‖ ^ 2 := by
        rw [norm_consCoord_sq]; nlinarith [sq_nonneg ζ]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    calc ‖η‖ ^ k * ‖iteratedFDeriv ℝ m (fun y ↦ v (consCoord ζ y)) η‖
        ≤ ‖consCoord ζ η‖ ^ k * ‖iteratedFDeriv ℝ m v (consCoord ζ η)‖ :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hη_le k) hd_comp (norm_nonneg _)
            (pow_nonneg (norm_nonneg _) _)
      _ ≤ C := hC (consCoord ζ η)
      _ ≤ max C 0 := le_max_left _ _

@[simp]
lemma sliceSchwartz_apply (ζ : ℝ) (v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (η : TauCeti.CoordinateSpace n) :
    sliceSchwartz ζ v η = v (consCoord ζ η) := by
  rfl

/-- Partial Fourier transform in the first (cylindrical) coordinate $x \in \mathbb{R}$, defined via
Fourier slice inversion so it automatically maps $\mathcal{S}(\mathbb{R}^{n+1}) \to
\mathcal{S}(\mathbb{R}^n)$. -/
def partialFourierX (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) :
    𝓢(TauCeti.CoordinateSpace n, ℂ) :=
  𝓕⁻ (sliceSchwartz ζ (𝓕 u))

@[simp]
lemma fourier_partialFourierX (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ)
    (η : TauCeti.CoordinateSpace n) :
    𝓕 (partialFourierX u ζ) η = 𝓕 u (consCoord ζ η) := by
  rw [partialFourierX, fourier_fourierInv_eq, sliceSchwartz_apply]

/-- Parameter-dependent Sobolev norm squared on $\mathbb{R}^n$:
$\|g\|_{s, \zeta}^2 = \int_{\mathbb{R}^n} (1 + \zeta^2 + \|\eta\|^2)^s |\widehat{g}(\eta)|^2 d\eta$.
-/
def paramSobolevNormSq (s ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) : ℝ :=
  ∫ η : TauCeti.CoordinateSpace n, (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2

lemma paramSobolevNormSq_def (s ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    paramSobolevNormSq s ζ g =
      ∫ η : TauCeti.CoordinateSpace n, (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2 := by
  rfl

lemma continuous_tailCoord (n : ℕ) : Continuous (tailCoord (n := n)) := by
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ i.succ)

lemma paramSobolevNormSq_nonneg (s ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    0 ≤ paramSobolevNormSq s ζ g :=
  integral_nonneg fun _ ↦ by positivity

lemma integrable_paramSobolevIntegrand (s ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2) volume := by
  have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s g 2
  have hint : Integrable (fun η : TauCeti.CoordinateSpace n ↦
      (1 + ‖η‖ ^ 2) ^ s * ‖𝓕 g η‖ ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    refine h1.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  have hcomp : ∀ η : TauCeti.CoordinateSpace n,
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s ≤ (1 + ζ ^ 2) ^ |s| * (1 + ‖η‖ ^ 2) ^ s := by
    intro η
    have h1 : 1 + ‖η‖ ^ 2 ≤ 1 + ζ ^ 2 + ‖η‖ ^ 2 := by nlinarith
    have h2 : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ (1 + ζ ^ 2) * (1 + ‖η‖ ^ 2) := by
      nlinarith [sq_nonneg ζ, sq_nonneg ‖η‖]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h2 hs
    · rw [abs_of_neg hs]
      have h3 : (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖η‖ ^ 2) ^ s :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le
      have h4 : (1 : ℝ) ≤ (1 + ζ ^ 2) ^ (-s) :=
        Real.one_le_rpow (by nlinarith) (by linarith)
      nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2) s]
  refine (hint.const_mul ((1 + ζ ^ 2) ^ |s|)).mono' ?_ (.of_forall fun η ↦ ?_)
  · exact (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun η ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ζ ^ 2 + ‖η‖ ^ 2))).mul
      ((𝓕 g).continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcomp η) (sq_nonneg _)

/-- **Exact Plancherel disintegration** of the $H^s(\mathbb{R}^{n+1})$ norm into parameter-dependent
norms on $\mathbb{R}^n$. -/
theorem norm_toBessel_sq_eq_integral_paramSobolevNormSq (s : ℝ)
    (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ∫ ζ : ℝ, paramSobolevNormSq s ζ (partialFourierX u ζ) := by
  have hnorm_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ^ 2 =
      ∫ ξ : TauCeti.CoordinateSpace (n + 1), (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2 := by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM,
      ← Lp.norm_toLp _ hL2, norm_L2_sq_eq_integral]
    refine integral_congr_ae (hL2.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only
    rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hnorm_eq, ← (measurePreserving_consCoordMeasEquiv n).integral_comp
    (consCoordMeasEquiv n).measurableEmbedding
    (fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2)]
  have hint_prod : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
      (1 + ‖consCoordMeasEquiv n p‖ ^ 2) ^ s * ‖𝓕 u (consCoordMeasEquiv n p)‖ ^ 2)
      (volume.prod volume) := by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun ξ : TauCeti.CoordinateSpace (n + 1) ↦
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 u ξ‖ ^ 2) volume :=
      h1.congr (.of_forall fun ξ ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 2
        ring)
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
      (consCoordMeasEquiv n).measurableEmbedding |>.mpr h2
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  rw [consCoordMeasEquiv_apply, norm_consCoord_sq, fourier_partialFourierX, add_assoc]

/-- **Spectral order gain in $\zeta$**: for $r \le s$,
$\|g\|_{r, \zeta}^2 \le (1 + \zeta^2)^{r - s} \|g\|_{s, \zeta}^2$. -/
lemma paramSobolevNormSq_le_of_le {r s : ℝ} (hrs : r ≤ s) (ζ : ℝ)
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    paramSobolevNormSq r ζ g ≤ (1 + ζ ^ 2) ^ (r - s) * paramSobolevNormSq s ζ g := by
  rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
  refine integral_mono (integrable_paramSobolevIntegrand r ζ g)
    ((integrable_paramSobolevIntegrand s ζ g).const_mul _) fun η ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h1 : (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ r =
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ (r - s) * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by
    rw [← Real.rpow_add (by positivity), sub_add_cancel]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ‖η‖]) (by linarith)

lemma paramSobolevNormSq_zero (s : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    paramSobolevNormSq s 0 g = ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 g‖ ^ 2 := by
  have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s g 2
  rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, ← Lp.norm_toLp _ hL2, norm_L2_sq_eq_integral,
    paramSobolevNormSq]
  refine integral_congr_ae (hL2.coeFn_toLp.mono fun η hη ↦ ?_)
  dsimp only
  rw [hη, zero_pow two_ne_zero, add_zero, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow,
    ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
  congr 2
  ring

/-- Equivalence of `paramSobolevNormSq s ζ g` with `‖g‖_{H^s}^2` on bounded $\zeta$-intervals. -/
lemma paramSobolevNormSq_equiv_bounded (s : ℝ) {ζ M : ℝ} (hζ : |ζ| ≤ M)
    (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    (1 + M ^ 2) ^ (-|s|) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 g‖ ^ 2 ≤
      paramSobolevNormSq s ζ g ∧
    paramSobolevNormSq s ζ g ≤
      (1 + M ^ 2) ^ |s| * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 g‖ ^ 2 := by
  have hζM : ζ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs ζ]
    exact pow_le_pow_left₀ (abs_nonneg _) hζ 2
  have hlow : ∀ η : TauCeti.CoordinateSpace n,
      (1 + M ^ 2) ^ (-|s|) * (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by
    intro η
    have h1 : 1 + ‖η‖ ^ 2 ≤ 1 + ζ ^ 2 + ‖η‖ ^ 2 := by nlinarith
    have h2 : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ (1 + M ^ 2) * (1 + ‖η‖ ^ 2) := by
      nlinarith [sq_nonneg ‖η‖]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      have h3 : (1 + M ^ 2) ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith)
        (by linarith)
      have h4 : (1 + ‖η‖ ^ 2) ^ s ≤ (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s :=
        Real.rpow_le_rpow (by positivity) h1 hs
      nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2) s]
    · rw [abs_of_neg hs, neg_neg, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le
  have hupp : ∀ η : TauCeti.CoordinateSpace n,
      (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s ≤ (1 + M ^ 2) ^ |s| * (1 + ‖η‖ ^ 2) ^ s := by
    intro η
    have h1 : 1 + ‖η‖ ^ 2 ≤ 1 + ζ ^ 2 + ‖η‖ ^ 2 := by nlinarith
    have h2 : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ (1 + M ^ 2) * (1 + ‖η‖ ^ 2) := by
      nlinarith [sq_nonneg ‖η‖]
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) h2 hs
    · rw [abs_of_neg hs]
      have h3 : (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s ≤ (1 + ‖η‖ ^ 2) ^ s :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le
      have h4 : (1 : ℝ) ≤ (1 + M ^ 2) ^ (-s) := Real.one_le_rpow (by nlinarith) (by linarith)
      nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2) s]
  rw [← paramSobolevNormSq_zero]
  constructor
  · rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
    refine integral_mono ((integrable_paramSobolevIntegrand s 0 g).const_mul _)
      (integrable_paramSobolevIntegrand s ζ g) fun η ↦ ?_
    rw [zero_pow two_ne_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlow η) (sq_nonneg _)
  · rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
    refine integral_mono (integrable_paramSobolevIntegrand s ζ g)
      ((integrable_paramSobolevIntegrand s 0 g).const_mul _) fun η ↦ ?_
    rw [zero_pow two_ne_zero, add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hupp η) (sq_nonneg _)

/-- Partial Fourier transform turns $\partial_{x_0}$ into multiplication by $2\pi i \zeta$. -/
lemma partialFourierX_lineDerivOp_zero (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ) :
    partialFourierX (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} u) ζ =
      (2 * π * Complex.I * (ζ : ℂ)) • partialFourierX u ζ := by
  have hF : 𝓕 (partialFourierX (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} u) ζ) =
      𝓕 ((2 * π * Complex.I * (ζ : ℂ)) • partialFourierX u ζ) := by
    ext η
    rw [fourier_partialFourierX, SchwartzMap.fourier_lineDerivOp_apply,
      FourierTransform.fourier_smul, smul_apply, fourier_partialFourierX,
      inner_single_one, consCoord_zero]
  have h1 : 𝓕⁻ (𝓕 (partialFourierX (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} u) ζ)) =
      partialFourierX (∂_{EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)} u) ζ :=
    FourierPair.fourierInv_fourier_eq _
  have h2 : 𝓕⁻ (𝓕 ((2 * π * Complex.I * (ζ : ℂ)) • partialFourierX u ζ)) =
      (2 * π * Complex.I * (ζ : ℂ)) • partialFourierX u ζ :=
    FourierPair.fourierInv_fourier_eq _
  rw [← h1, hF, h2]

/-- Partial Fourier transform commutes with tangential derivatives $\partial_{y_j}$. -/
lemma partialFourierX_lineDerivOp_succ (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ)
    (j : Fin n) :
    partialFourierX (∂_{EuclideanSpace.single j.succ (1 : ℝ)} u) ζ =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (partialFourierX u ζ) := by
  have hF : 𝓕 (partialFourierX (∂_{EuclideanSpace.single j.succ (1 : ℝ)} u) ζ) =
      𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} (partialFourierX u ζ)) := by
    ext η
    rw [fourier_partialFourierX, SchwartzMap.fourier_lineDerivOp_apply,
      SchwartzMap.fourier_lineDerivOp_apply, fourier_partialFourierX,
      inner_single_one, inner_single_one, consCoord_succ]
  have h1 : 𝓕⁻ (𝓕 (partialFourierX (∂_{EuclideanSpace.single j.succ (1 : ℝ)} u) ζ)) =
      partialFourierX (∂_{EuclideanSpace.single j.succ (1 : ℝ)} u) ζ :=
    FourierPair.fourierInv_fourier_eq _
  have h2 : 𝓕⁻ (𝓕 (∂_{EuclideanSpace.single j (1 : ℝ)} (partialFourierX u ζ))) =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (partialFourierX u ζ) :=
    FourierPair.fourierInv_fourier_eq _
  rw [← h1, hF, h2]

/-- Pointwise integral formula for `partialFourierX`. -/
lemma partialFourierX_apply (u : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) (ζ : ℝ)
    (y : TauCeti.CoordinateSpace n) :
    partialFourierX u ζ y = ∫ x : ℝ, 𝐞 (-(x * ζ)) • u (consCoord x y) := by
  let g : TauCeti.CoordinateSpace n → ℂ := fun y' ↦ ∫ x : ℝ, 𝐞 (-(x * ζ)) • u (consCoord x y')
  have hu_prod : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
      u (consCoordMeasEquiv n p)) volume :=
    (measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
      (consCoordMeasEquiv n).measurableEmbedding |>.mpr u.integrable
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
        𝐞 (-(p.1 * ζ)) • u (consCoord p.1 p.2)) volume := by
      refine hu_prod.norm.mono' ?_ (.of_forall fun p ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        have hcons : Continuous (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) := by
          have : (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) =
              fun p ↦ consCoord p.1 0 + tailEmbedCLM n p.2 := by
            funext p; ext i
            refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
          rw [this]
          refine Continuous.add ?_ ((tailEmbedCLM n).continuous.comp continuous_snd)
          have h0 : (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 0) =
              fun p ↦ p.1 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
            funext p; ext i
            refine Fin.cases (by simp) (fun j ↦ by simp) i
          rw [h0]
          exact continuous_fst.smul continuous_const
        exact (Real.continuous_fourierChar.comp (continuous_fst.mul continuous_const).neg).smul
          (u.continuous.comp hcons)
      · rw [Circle.norm_smul, consCoordMeasEquiv_apply]
    rw [Measure.volume_eq_prod] at h1
    simpa only [g] using h1.integral_prod_right
  have hg_cont : Continuous g := by
    have hcons : Continuous (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) := by
      have : (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) =
          fun p ↦ p.1 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) + tailEmbedCLM n p.2 := by
        funext p; ext i
        refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
      rw [this]
      exact (continuous_fst.smul continuous_const).add
        ((tailEmbedCLM n).continuous.comp continuous_snd)
    obtain ⟨C, hC⟩ := u.decay' 2 0
    obtain ⟨C0, hC0⟩ := u.decay' 0 0
    have hbd : ∀ y' x, ‖𝐞 (-(x * ζ)) • u (consCoord x y')‖ ≤
        (max C0 0 + max C 0) * (1 + x ^ 2)⁻¹ := by
      intro y' x
      rw [Circle.norm_smul]
      have h0 : ‖u (consCoord x y')‖ ≤ max C0 0 := by
        have := hC0 (consCoord x y')
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      have h2 : x ^ 2 * ‖u (consCoord x y')‖ ≤ max C 0 := by
        have hxle : x ^ 2 ≤ ‖consCoord x y'‖ ^ 2 := by
          rw [norm_consCoord_sq]; nlinarith [sq_nonneg ‖y'‖]
        have := hC (consCoord x y')
        rw [norm_iteratedFDeriv_zero] at this
        exact (mul_le_mul_of_nonneg_right hxle (norm_nonneg _)).trans
          (this.trans (le_max_left _ _))
      have hsum : (1 + x ^ 2) * ‖u (consCoord x y')‖ ≤ max C0 0 + max C 0 := by linarith
      exact (le_mul_inv_iff₀ (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr (by linarith)
    have hbd_int : Integrable (fun x : ℝ ↦ (max C0 0 + max C 0) * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine continuous_of_dominated (fun y' ↦ ?_) (fun y' ↦ .of_forall fun x ↦ hbd y' x) hbd_int
      (.of_forall fun x ↦ ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.mul continuous_const).neg).smul
        (u.continuous.comp
          (hcons.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · exact continuous_const.smul
        (u.continuous.comp (hcons.comp (continuous_const.prodMk continuous_id)))
  have hF_eq : 𝓕 g = 𝓕 (partialFourierX u ζ) := by
    funext η
    rw [fourier_partialFourierX, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
    rw [← (measurePreserving_consCoordMeasEquiv n).integral_comp
      (consCoordMeasEquiv n).measurableEmbedding
      (fun p ↦ 𝐞 (-⟪p, consCoord ζ η⟫) • u p)]
    have hint_fub : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
        𝐞 (-⟪consCoordMeasEquiv n p, consCoord ζ η⟫) • u (consCoordMeasEquiv n p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine hu_prod.norm.mono' ?_ (.of_forall fun p ↦ by rw [Circle.norm_smul])
      refine Continuous.aestronglyMeasurable ?_
      have hcons : Continuous (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) := by
        have : (fun p : ℝ × TauCeti.CoordinateSpace n ↦ consCoord p.1 p.2) =
            fun p ↦ p.1 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) + tailEmbedCLM n p.2 := by
          funext p; ext i
          refine Fin.cases (by simp [tailEmbedCLM]) (fun j ↦ by simp [tailEmbedCLM]) i
        rw [this]
        exact (continuous_fst.smul continuous_const).add
          ((tailEmbedCLM n).continuous.comp continuous_snd)
      have heq_m : (consCoordMeasEquiv n : ℝ × TauCeti.CoordinateSpace n →
          TauCeti.CoordinateSpace (n + 1)) = fun p ↦ consCoord p.1 p.2 :=
        funext fun p ↦ consCoordMeasEquiv_apply p.1 p.2
      rw [heq_m]
      exact (Real.continuous_fourierChar.comp (hcons.inner continuous_const).neg).smul
        (u.continuous.comp hcons)
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_fub]
    refine integral_congr_ae (.of_forall fun y' ↦ ?_)
    dsimp only [g]
    rw [Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [consCoordMeasEquiv_apply, inner_consCoord, neg_add, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.smul_def, Circle.coe_mul]
    simp only [smul_eq_mul]
    ring
  have hae : (partialFourierX u ζ : TauCeti.CoordinateSpace n → ℂ) =ᵐ[volume] g := by
    have hF_L1 : 𝓕 g = 𝓕 (partialFourierX u ζ : TauCeti.CoordinateSpace n → ℂ) := by
      simpa [SchwartzMap.fourier_coe] using hF_eq
    have h1 := Continuous.fourierInv_fourier_eq (partialFourierX u ζ).continuous
      (partialFourierX u ζ).integrable (𝓕 (partialFourierX u ζ)).integrable
    have h2 := Continuous.fourierInv_fourier_eq hg_cont hg_int
      (by rw [hF_L1, ← SchwartzMap.fourier_coe]; exact (𝓕 (partialFourierX u ζ)).integrable)
    have heq : (partialFourierX u ζ : TauCeti.CoordinateSpace n → ℂ) = g := by
      rw [← h1, ← hF_L1, h2]
    exact .of_forall (congrFun heq)
  exact congrFun (((partialFourierX u ζ).continuous.ae_eq_iff_eq volume hg_cont).mp hae) y

/-- Product Schwartz function `(x, y) ↦ ψ x * g y` on `CoordinateSpace (n + 1)`. -/
def prodSchwartz (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) where
  toFun p := ψ (p 0) * g (tailCoord p)
  smooth' := by
    let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let pt : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace n :=
      LinearMap.toContinuousLinearMap
        { toFun := tailCoord
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl }
    exact (ψ.smooth'.comp p0.contDiff).mul (g.smooth'.comp pt.contDiff)
  decay' k m := by
    let p0 : TauCeti.CoordinateSpace (n + 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let pt : TauCeti.CoordinateSpace (n + 1) →L[ℝ] TauCeti.CoordinateSpace n :=
      LinearMap.toContinuousLinearMap
        { toFun := tailCoord
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl }
    have hp0_le : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le p 0
    have hpt_le : ‖pt‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      rw [one_mul]
      have hsq : ‖tailCoord p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        have := norm_consCoord_sq (p 0) (tailCoord p)
        rw [consCoord_head_tail] at this
        nlinarith [sq_nonneg (p 0)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
    have hψ_bd : ∀ a b : ℕ, ∃ C, 0 ≤ C ∧ ∀ x : ℝ, ‖x‖ ^ a * ‖iteratedFDeriv ℝ b ψ x‖ ≤ C :=
      fun a b ↦ let ⟨C, hC⟩ := ψ.decay' a b; ⟨max C 0, le_max_right _ _, fun x ↦
        (hC x).trans (le_max_left _ _)⟩
    have hg_bd : ∀ a b : ℕ, ∃ C, 0 ≤ C ∧
        ∀ y : TauCeti.CoordinateSpace n, ‖y‖ ^ a * ‖iteratedFDeriv ℝ b g y‖ ≤ C :=
      fun a b ↦ let ⟨C, hC⟩ := g.decay' a b; ⟨max C 0, le_max_right _ _, fun y ↦
        (hC y).trans (le_max_left _ _)⟩
    choose A hA0 hA using hψ_bd
    choose B hB0 hB using hg_bd
    let M : ℝ := 2 ^ k * ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (A k i * B 0 (m - i) + A 0 i * B k (m - i))
    refine ⟨M, fun p ↦ ?_⟩
    have hleib := norm_iteratedFDeriv_mul_le (n := m) (𝕜 := ℝ)
      (ψ.smooth'.comp p0.contDiff) (g.smooth'.comp pt.contDiff) p (by exact_mod_cast le_top)
    have hnorm_p : ‖p‖ ^ k ≤ 2 ^ k * (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) := by
      have h1 : ‖p‖ ≤ ‖p 0‖ + ‖tailCoord p‖ := by
        have hsq : ‖p‖ ^ 2 ≤ (‖p 0‖ + ‖tailCoord p‖) ^ 2 := by
          have := norm_consCoord_sq (p 0) (tailCoord p)
          rw [consCoord_head_tail] at this
          rw [Real.norm_eq_abs, add_sq, sq_abs]
          nlinarith [abs_nonneg (p 0), norm_nonneg (tailCoord p)]
        exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
      have h2 : ‖p 0‖ + ‖tailCoord p‖ ≤ 2 * max ‖p 0‖ ‖tailCoord p‖ := by
        linarith [le_max_left ‖p 0‖ ‖tailCoord p‖, le_max_right ‖p 0‖ ‖tailCoord p‖]
      calc ‖p‖ ^ k ≤ (2 * max ‖p 0‖ ‖tailCoord p‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) k
        _ = 2 ^ k * (max ‖p 0‖ ‖tailCoord p‖) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total ‖p 0‖ ‖tailCoord p‖ with hle | hle
            · rw [max_eq_right hle]; linarith [pow_nonneg (norm_nonneg (p 0)) k]
            · rw [max_eq_left hle]; linarith [pow_nonneg (norm_nonneg (tailCoord p)) k]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) *
          (‖iteratedFDeriv ℝ i (ψ ∘ p0) p‖ * ‖iteratedFDeriv ℝ (m - i) (g ∘ pt) p‖) ≤
          A k i * B 0 (m - i) + A 0 i * B k (m - i) := by
      intro i _
      have hd1 : ‖iteratedFDeriv ℝ i (ψ ∘ p0) p‖ ≤ ‖iteratedFDeriv ℝ i ψ (p 0)‖ := by
        have h := p0.norm_iteratedFDeriv_comp_right_le (i := i) ψ.smooth' p (by simp)
        exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hp0_le))
      have hd2 : ‖iteratedFDeriv ℝ (m - i) (g ∘ pt) p‖ ≤
          ‖iteratedFDeriv ℝ (m - i) g (tailCoord p)‖ := by
        have h := pt.norm_iteratedFDeriv_comp_right_le (i := m - i) g.smooth' p (by simp)
        exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hpt_le))
      have hprod := mul_le_mul hd1 hd2 (norm_nonneg _) (norm_nonneg _)
      have h1 := hA k i (p 0)
      have h2 := hB 0 (m - i) (tailCoord p); simp only [pow_zero, one_mul] at h2
      have h3 := hA 0 i (p 0); simp only [pow_zero, one_mul] at h3
      have h4 := hB k (m - i) (tailCoord p)
      calc (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) *
            (‖iteratedFDeriv ℝ i (ψ ∘ p0) p‖ * ‖iteratedFDeriv ℝ (m - i) (g ∘ pt) p‖)
          ≤ (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) *
            (‖iteratedFDeriv ℝ i ψ (p 0)‖ * ‖iteratedFDeriv ℝ (m - i) g (tailCoord p)‖) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (‖p 0‖ ^ k * ‖iteratedFDeriv ℝ i ψ (p 0)‖) *
              ‖iteratedFDeriv ℝ (m - i) g (tailCoord p)‖ +
            ‖iteratedFDeriv ℝ i ψ (p 0)‖ *
              (‖tailCoord p‖ ^ k * ‖iteratedFDeriv ℝ (m - i) g (tailCoord p)‖) := by
            ring
        _ ≤ A k i * B 0 (m - i) + A 0 i * B k (m - i) :=
            add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (hA0 k i))
              (mul_le_mul h3 h4 (by positivity) (hA0 0 i))
    calc ‖p‖ ^ k * ‖iteratedFDeriv ℝ m (fun q ↦ ψ (q 0) * g (tailCoord q)) p‖
        ≤ (2 ^ k * (‖p 0‖ ^ k + ‖tailCoord p‖ ^ k)) *
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (ψ ∘ p0) p‖ * ‖iteratedFDeriv ℝ (m - i) (g ∘ pt) p‖ :=
          mul_le_mul hnorm_p hleib (norm_nonneg _) (by positivity)
      _ = 2 ^ k * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ((‖p 0‖ ^ k + ‖tailCoord p‖ ^ k) *
              (‖iteratedFDeriv ℝ i (ψ ∘ p0) p‖ * ‖iteratedFDeriv ℝ (m - i) (g ∘ pt) p‖)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hterm i hi) (by positivity))
            (by positivity)

@[simp]
lemma prodSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (p : TauCeti.CoordinateSpace (n + 1)) :
    prodSchwartz ψ g p = ψ (p 0) * g (tailCoord p) := by
  rfl

lemma fourier_prodSchwartz (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (τ : ℝ) (η : TauCeti.CoordinateSpace n) :
    𝓕 (prodSchwartz ψ g) (consCoord τ η) = 𝓕 ψ τ * 𝓕 g η := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  rw [← (measurePreserving_consCoordMeasEquiv n).integral_comp
    (consCoordMeasEquiv n).measurableEmbedding
    (fun p ↦ 𝐞 (-⟪p, consCoord τ η⟫) • prodSchwartz ψ g p)]
  have heq : (fun p : ℝ × TauCeti.CoordinateSpace n ↦
      𝐞 (-⟪consCoordMeasEquiv n p, consCoord τ η⟫) • prodSchwartz ψ g (consCoordMeasEquiv n p)) =
      fun p ↦ (𝐞 (-(p.1 * τ)) • ψ p.1) * (𝐞 (-⟪p.2, η⟫) • g p.2) := by
    funext ⟨x, y⟩
    rw [consCoordMeasEquiv_apply, inner_consCoord, neg_add, AddChar.map_add_eq_mul,
      prodSchwartz_apply, consCoord_zero, tailCoord_consCoord, Circle.smul_def, Circle.smul_def,
      Circle.smul_def, Circle.coe_mul]
    simp only [smul_eq_mul]
    ring
  rw [heq, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (f := fun x : ℝ ↦ 𝐞 (-(x * τ)) • ψ x)
      (g := fun y : TauCeti.CoordinateSpace n ↦ 𝐞 (-⟪y, η⟫) • g y)]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Modulated 1D Schwartz wave `x ↦ 𝐞 (ζ * x) • ψ x`. -/
def modulateSchwartz (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (𝐞 (ζ * x) : ℂ)) ψ

private lemma hasTemperateGrowth_fourierChar_mul (ζ : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (𝐞 (ζ * x) : ℂ)) := by
  have heq : (fun x : ℝ ↦ (𝐞 (ζ * x) : ℂ)) =
      fun x : ℝ ↦ Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ)) := by
    funext x
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  rw [heq]
  have hsm : ContDiff ℝ ∞ (fun x : ℝ ↦ Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine ⟨hsm, fun m ↦ ⟨0, ‖(2 * π * Complex.I * (ζ : ℂ)) ^ m‖, fun x ↦ ?_⟩⟩
  rw [pow_zero, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hderiv : iteratedDeriv m
      (fun y : ℝ ↦ Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (y : ℂ))) x =
      (2 * π * Complex.I * (ζ : ℂ)) ^ m *
        Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ)) := by
    induction m generalizing x with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv m _ = _ from funext ih, deriv_const_mul_field]
      have hd : HasDerivAt (fun y : ℝ ↦ Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (y : ℂ)))
          (Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ)) *
            (2 * π * Complex.I * (ζ : ℂ))) x := by
        have h1 : HasDerivAt (fun y : ℝ ↦ (2 * π * Complex.I * (ζ : ℂ)) * (y : ℂ))
            (2 * π * Complex.I * (ζ : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
            (2 * π * Complex.I * (ζ : ℂ))
        exact h1.cexp
      rw [hd.deriv, pow_succ]
      ring
  rw [hderiv, norm_mul]
  have hnorm1 : ‖Complex.exp ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((2 * π * Complex.I * (ζ : ℂ)) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  rw [hnorm1, mul_one]

@[simp]
lemma modulateSchwartz_apply (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    modulateSchwartz ζ ψ x = 𝐞 (ζ * x) • ψ x := by
  rw [modulateSchwartz, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_mul ζ),
    Circle.smul_def]

lemma fourier_modulateSchwartz (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (τ : ℝ) :
    𝓕 (modulateSchwartz ζ ψ) τ = 𝓕 ψ (τ - ζ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [modulateSchwartz_apply, RCLike.inner_apply, RCLike.inner_apply, conj_trivial,
    smul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Agmon cylindrical product wave `(x, y) ↦ 𝐞 (ζ * x) • ψ x * g y` in
$\mathcal{S}(\mathbb{R}^{n+1}, \mathbb{C})$. -/
def prodWave (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  prodSchwartz (modulateSchwartz ζ ψ) g

@[simp]
lemma prodWave_apply (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (p : TauCeti.CoordinateSpace (n + 1)) :
    prodWave ζ ψ g p = (𝐞 (ζ * p 0) • ψ (p 0)) * g (tailCoord p) := by
  simp [prodWave]

lemma fourier_prodWave (ζ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ))
    (τ : ℝ) (η : TauCeti.CoordinateSpace n) :
    𝓕 (prodWave ζ ψ g) (consCoord τ η) = 𝓕 ψ (τ - ζ) * 𝓕 g η := by
  rw [prodWave, fourier_prodSchwartz, fourier_modulateSchwartz]

/-- Elementary Peetre inequality for the cylindrical weight `1 + ζ^2 + ‖η‖^2`. -/
private lemma cyl_peetre_le (ζ θ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    1 + (ζ + θ) ^ 2 + r ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + r) := by
  nlinarith [sq_nonneg (ζ - θ), sq_nonneg (ζ * θ), mul_nonneg (sq_nonneg θ) hr]

/-- **Agmon product-wave norm equivalence**: for any nonzero $\psi \in \mathcal{S}(\mathbb{R},
\mathbb{C})$ and any $s \in \mathbb{R}$, there exist $0 < c_1 \le c_2$ (independent of $\zeta$ and
$g$) such that $c_1 \|g\|_{s, \zeta}^2 \le \|\mathrm{prodWave}\ \zeta\ \psi\ g\|_{H^s}^2 \le
c_2 \|g\|_{s, \zeta}^2$. -/
theorem exists_agmon_norm_bounds (s : ℝ) {ψ : 𝓢(ℝ, ℂ)} (hψ : ψ ≠ 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ζ : ℝ) (g : 𝓢(TauCeti.CoordinateSpace n, ℂ)),
        c₁ * paramSobolevNormSq s ζ g ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ ψ g)‖ ^ 2 ∧
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ ψ g)‖ ^ 2 ≤
          c₂ * paramSobolevNormSq s ζ g := by
  have hint_pos : Integrable (fun θ : ℝ ↦ (2 * (1 + θ ^ 2)) ^ |s| * ‖𝓕 ψ θ‖ ^ 2) volume := by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier |s| ψ 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun θ : ℝ ↦ (1 + θ ^ 2) ^ |s| * ‖𝓕 ψ θ‖ ^ 2) volume :=
      h1.congr (.of_forall fun θ ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖θ‖ ^ 2) ^ (|s| / 2)) 2, ← Real.rpow_mul (by positivity),
          Real.norm_eq_abs, sq_abs]
        congr 2
        ring)
    refine (h2.const_mul (2 ^ |s|)).congr (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ 1 + θ ^ 2), mul_assoc]
  have hint_neg : Integrable (fun θ : ℝ ↦ (2 * (1 + θ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ‖ ^ 2) volume := by
    refine hint_pos.mono' ?_ (.of_forall fun θ ↦ ?_)
    · exact (((continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const fun θ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + θ ^ 2)))).mul
        ((𝓕 ψ).continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg θ])
        (by linarith [abs_nonneg s])
  have hFψ_ne : ∃ θ₀ : ℝ, 𝓕 ψ θ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hF0 : 𝓕 ψ = 0 := by ext θ; exact hall θ
    have hψ0 : ψ = 0 := by
      have h1 : 𝓕⁻ (𝓕 ψ) = ψ := FourierPair.fourierInv_fourier_eq ψ
      have h2 : 𝓕⁻ (𝓕 (0 : 𝓢(ℝ, ℂ))) = 0 := FourierPair.fourierInv_fourier_eq 0
      have hF0' : 𝓕 (0 : 𝓢(ℝ, ℂ)) = 0 := FourierTransform.fourier_zero
      calc ψ = 𝓕⁻ (𝓕 ψ) := h1.symm
        _ = 𝓕⁻ (𝓕 (0 : 𝓢(ℝ, ℂ))) := congrArg 𝓕⁻ (hF0.trans hF0'.symm)
        _ = 0 := h2
    exact hψ hψ0
  have hc₁_pos : 0 < ∫ θ : ℝ, (2 * (1 + θ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ‖ ^ 2 := by
    obtain ⟨θ₀, hθ₀⟩ := hFψ_ne
    have hcont : Continuous (fun θ : ℝ ↦ (2 * (1 + θ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ‖ ^ 2) :=
      ((continuous_const.mul (continuous_const.add (continuous_pow 2))).rpow_const fun θ ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 2 * (1 + θ ^ 2)))).mul
        ((𝓕 ψ).continuous.norm.pow 2)
    have hpos₀ : 0 < (2 * (1 + θ₀ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ₀‖ ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (sq_pos_of_pos (norm_pos_iff.mpr hθ₀))
    exact (integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint_neg).mpr <|
      (hcont.isOpen_support.measure_pos volume ⟨θ₀, hpos₀.ne'⟩)
  let c₁ : ℝ := ∫ θ : ℝ, (2 * (1 + θ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ‖ ^ 2
  let c₂ : ℝ := ∫ θ : ℝ, (2 * (1 + θ ^ 2)) ^ |s| * ‖𝓕 ψ θ‖ ^ 2
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁_pos <|
    integral_mono hint_neg hint_pos fun θ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg θ]) (by linarith [abs_nonneg s]))
      (sq_nonneg _)
  refine ⟨c₁, c₂, hc₁_pos, hc₂_pos, fun ζ g ↦ ?_⟩
  have hdis := norm_toBessel_sq_eq_integral_paramSobolevNormSq s (prodWave ζ ψ g)
  have hfactor : ∀ τ : ℝ, paramSobolevNormSq s τ (partialFourierX (prodWave ζ ψ g) τ) =
      ‖𝓕 ψ (τ - ζ)‖ ^ 2 * paramSobolevNormSq s τ g := by
    intro τ
    rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [fourier_partialFourierX, fourier_prodWave, norm_mul, mul_pow]
    ring
  have hshift : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (prodWave ζ ψ g)‖ ^ 2 =
      ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g := by
    rw [hdis]
    simp_rw [hfactor]
    simpa [sub_eq_add_neg] using
      MeasureTheory.integral_sub_right_eq_self
        (fun τ : ℝ ↦ ‖𝓕 ψ τ‖ ^ 2 * paramSobolevNormSq s (τ + ζ) g) ζ
  have hpeetre : ∀ θ : ℝ,
      (2 * (1 + θ ^ 2)) ^ (-|s|) * paramSobolevNormSq s ζ g ≤
        paramSobolevNormSq s (θ + ζ) g ∧
      paramSobolevNormSq s (θ + ζ) g ≤
        (2 * (1 + θ ^ 2)) ^ |s| * paramSobolevNormSq s ζ g := by
    intro θ
    have hpt1 : ∀ η : TauCeti.CoordinateSpace n,
        (2 * (1 + θ ^ 2)) ^ (-|s|) * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s ≤
          (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) ^ s := by
      intro η
      have h1 : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_comm, neg_sq] using cyl_peetre_le (θ + ζ) (-θ) (sq_nonneg ‖η‖)
      have h2 : 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_comm] using cyl_peetre_le ζ θ (sq_nonneg ‖η‖)
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs, Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) h1 hs
      · rw [abs_of_neg hs, neg_neg, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 hs.le
    have hpt2 : ∀ η : TauCeti.CoordinateSpace n,
        (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) ^ s ≤
          (2 * (1 + θ ^ 2)) ^ |s| * (1 + ζ ^ 2 + ‖η‖ ^ 2) ^ s := by
      intro η
      have h1 : 1 + ζ ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_comm, neg_sq] using cyl_peetre_le (θ + ζ) (-θ) (sq_nonneg ‖η‖)
      have h2 : 1 + (θ + ζ) ^ 2 + ‖η‖ ^ 2 ≤ 2 * (1 + θ ^ 2) * (1 + ζ ^ 2 + ‖η‖ ^ 2) := by
        simpa [add_comm] using cyl_peetre_le ζ θ (sq_nonneg ‖η‖)
      rcases le_or_gt 0 s with hs | hs
      · rw [abs_of_nonneg hs, ← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) h2 hs
      · rw [abs_of_neg hs]
        have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs.le
        rw [Real.mul_rpow (by positivity) (by positivity)] at h3
        have hmul := mul_le_mul_of_nonneg_left h3
          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * (1 + θ ^ 2)) (-s)).le
        rw [← mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
          one_mul] at hmul
        exact hmul
    constructor
    · rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
      refine integral_mono ((integrable_paramSobolevIntegrand s ζ g).const_mul _)
        (integrable_paramSobolevIntegrand s (θ + ζ) g) fun η ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt1 η) (sq_nonneg _)
    · rw [paramSobolevNormSq, paramSobolevNormSq, ← integral_const_mul]
      refine integral_mono (integrable_paramSobolevIntegrand s (θ + ζ) g)
        ((integrable_paramSobolevIntegrand s ζ g).const_mul _) fun η ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt2 η) (sq_nonneg _)
  have hint_mid : Integrable (fun θ : ℝ ↦ ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g) volume := by
    have hL2 := SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s (prodWave ζ ψ g) 2
    have h1 := (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).mp hL2
    have h2 : Integrable (fun ξ : TauCeti.CoordinateSpace (n + 1) ↦
        (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (prodWave ζ ψ g) ξ‖ ^ 2) volume :=
      h1.congr (.of_forall fun ξ ↦ by
        dsimp only
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2, ← Real.rpow_mul (by positivity)]
        congr 2; ring)
    have h3 : Integrable (fun p : ℝ × TauCeti.CoordinateSpace n ↦
        (1 + ‖consCoordMeasEquiv n p‖ ^ 2) ^ s *
          ‖𝓕 (prodWave ζ ψ g) (consCoordMeasEquiv n p)‖ ^ 2) volume :=
      (measurePreserving_consCoordMeasEquiv n).integrable_comp_emb
        (consCoordMeasEquiv n).measurableEmbedding |>.mpr h2
    have h4 : Integrable (fun τ : ℝ ↦ ‖𝓕 ψ (τ - ζ)‖ ^ 2 * paramSobolevNormSq s τ g) volume := by
      rw [Measure.volume_eq_prod] at h3
      refine h3.integral_prod_left.congr (.of_forall fun τ ↦ ?_)
      dsimp only
      rw [← hfactor τ, paramSobolevNormSq]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      rw [consCoordMeasEquiv_apply, norm_consCoord_sq, fourier_partialFourierX, add_assoc]
    simpa [add_sub_cancel_right] using h4.comp_add_right ζ
  rw [hshift]
  constructor
  · calc c₁ * paramSobolevNormSq s ζ g
        = ∫ θ : ℝ, ((2 * (1 + θ ^ 2)) ^ (-|s|) * ‖𝓕 ψ θ‖ ^ 2) * paramSobolevNormSq s ζ g := by
          rw [integral_mul_const]
      _ ≤ ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g := by
          refine integral_mono (hint_neg.mul_const _) hint_mid fun θ ↦ ?_
          have := mul_le_mul_of_nonneg_left (hpeetre θ).1 (sq_nonneg ‖𝓕 ψ θ‖)
          linarith
  · calc ∫ θ : ℝ, ‖𝓕 ψ θ‖ ^ 2 * paramSobolevNormSq s (θ + ζ) g
        ≤ ∫ θ : ℝ, ((2 * (1 + θ ^ 2)) ^ |s| * ‖𝓕 ψ θ‖ ^ 2) * paramSobolevNormSq s ζ g := by
          refine integral_mono hint_mid (hint_pos.mul_const _) fun θ ↦ ?_
          have := mul_le_mul_of_nonneg_left (hpeetre θ).2 (sq_nonneg ‖𝓕 ψ θ‖)
          linarith
      _ = c₂ * paramSobolevNormSq s ζ g := by rw [integral_mul_const]

end CylindricalFourier

end Microlocal

end
