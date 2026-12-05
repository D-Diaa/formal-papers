module

public import PaperLib.Analysis.Fourier.BesicovitchAlmostPeriodic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.Topology.ContinuousMap.CompactlySupported

/-!
# Locally Finite Complex Radon Measures and Translation Boundedness

Develops locally finite complex Radon measures `MeasureTheory.RadonComplexMeasure G` as
real-linear functionals on `C_c(G, ℝ)` with order-bounded real and imaginary parts, together with
their complex integration functional `integralC`, Jordan decomposition into four regular measures,
the Riesz–Markov–Kakutani total variation measure `totalVariation`, the vague topology, group
translation action, convolution `measureConvolution` with `C_c(G, ℂ)`, and the equivalence between
convolution boundedness (`IsTranslationBounded`) and uniform local total variation bounds
`translationBound` (`isTranslationBounded_iff_exists_open_translationBound_lt_top` and
`isTranslationBounded_iff_forall_open_isCompact_closure_translationBound_lt_top`).

## Main declarations

- **Complex Radon measures & operations**: `MeasureTheory.RadonComplexMeasure`, `.re`, `.im`,
  `.ofRealLinear`, `.mkOfCompactBound`, `.exists_compact_bound`, `.ofMeasure`, `.dirac`,
  `.integralC`, `.rePosMeasure`, `.reNegMeasure`, `.imPosMeasure`, `.imNegMeasure`,
  `.totalVarFunctional`, `.totalVariation`.
- **Vague topology, translations & convolution**:
  `MeasureTheory.RadonComplexMeasure.instTopologicalSpace`,
  `MeasureTheory.RadonComplexMeasure.continuous_iff_vague`,
  `MeasureTheory.RadonComplexMeasure.tendsto_iff_vague`,
  `MeasureTheory.RadonComplexMeasure.continuous_integralC`, `MeasureTheory.leftShiftCc`,
  `MeasureTheory.reflectCc`, `MeasureTheory.RadonComplexMeasure.instMulActionGroup`,
  `MeasureTheory.RadonComplexMeasure.smul_totalVariation`, `MeasureTheory.measureConvolution`,
  `MeasureTheory.evalConv`.
- **Translation boundedness**: `MeasureTheory.translationBound`,
  `MeasureTheory.IsTranslationBounded`,
  `MeasureTheory.isTranslationBounded_iff_exists_open_translationBound_lt_top`,
  `MeasureTheory.isTranslationBounded_iff_forall_open_isCompact_closure_translationBound_lt_top`.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### 1. Locally finite complex Radon measures -/

/-- A locally finite complex Radon measure on a topological space `G`, represented as an
`ℝ`-linear functional on `C_c(G, ℝ)` whose real and imaginary parts are order bounded on every
order interval `[0, f]`. -/
@[ext]
structure RadonComplexMeasure (G : Type*) [TopologicalSpace G] where
  /-- The underlying `ℝ`-linear functional on `C_c(G, ℝ)`. -/
  toFun : C_c(G, ℝ) →ₗ[ℝ] ℂ
  /-- Order boundedness of the real part on `[0, f]`. -/
  orderBounded_re : ∀ f : C_c(G, ℝ), BddAbove ((fun g ↦ (toFun g).re) '' Icc 0 f)
  /-- Order boundedness of the imaginary part on `[0, f]`. -/
  orderBounded_im : ∀ f : C_c(G, ℝ), BddAbove ((fun g ↦ (toFun g).im) '' Icc 0 f)

section BasicRadon

variable {G : Type*} [TopologicalSpace G]

private lemma bddAbove_Icc_add {Λ₁ Λ₂ : C_c(G, ℝ) → ℝ}
    (h₁ : ∀ f : C_c(G, ℝ), BddAbove (Λ₁ '' Icc 0 f))
    (h₂ : ∀ f : C_c(G, ℝ), BddAbove (Λ₂ '' Icc 0 f)) (f : C_c(G, ℝ)) :
    BddAbove ((fun g ↦ Λ₁ g + Λ₂ g) '' Icc 0 f) := by
  obtain ⟨M₁, hM₁⟩ := h₁ f; obtain ⟨M₂, hM₂⟩ := h₂ f
  exact ⟨M₁ + M₂, by rintro _ ⟨g, hg, rfl⟩; exact add_le_add (hM₁ ⟨g, hg, rfl⟩) (hM₂ ⟨g, hg, rfl⟩)⟩

private lemma bddAbove_Icc_neg {Λ : C_c(G, ℝ) →ₗ[ℝ] ℝ}
    (hΛ : ∀ f : C_c(G, ℝ), BddAbove (Λ '' Icc 0 f)) (f : C_c(G, ℝ)) :
    BddAbove ((fun g ↦ -Λ g) '' Icc 0 f) := by
  obtain ⟨M, hM⟩ := hΛ f; refine ⟨M - Λ f, ?_⟩; rintro _ ⟨g, hg, rfl⟩
  have hle : Λ (f - g) ≤ M := hM ⟨f - g, ⟨sub_nonneg.mpr hg.2, sub_le_self f hg.1⟩, rfl⟩
  rw [LinearMap.map_sub] at hle; linarith

private lemma bddAbove_Icc_smul_real {Λ : C_c(G, ℝ) →ₗ[ℝ] ℝ}
    (hΛ : ∀ f : C_c(G, ℝ), BddAbove (Λ '' Icc 0 f)) (c : ℝ) (f : C_c(G, ℝ)) :
    BddAbove ((fun g ↦ c * Λ g) '' Icc 0 f) := by
  rcases le_total 0 c with hc | hc
  · obtain ⟨M, hM⟩ := hΛ f
    exact ⟨c * M, by rintro _ ⟨g, hg, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨g, hg, rfl⟩) hc⟩
  · obtain ⟨M, hM⟩ := bddAbove_Icc_neg hΛ f; refine ⟨(-c) * M, ?_⟩; rintro _ ⟨g, hg, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (hM ⟨g, hg, rfl⟩) (neg_nonneg.mpr hc)]

private lemma bddAbove_Icc_sub {Λ₁ Λ₂ : C_c(G, ℝ) →ₗ[ℝ] ℝ}
    (h₁ : ∀ f : C_c(G, ℝ), BddAbove (Λ₁ '' Icc 0 f))
    (h₂ : ∀ f : C_c(G, ℝ), BddAbove (Λ₂ '' Icc 0 f)) (f : C_c(G, ℝ)) :
    BddAbove ((fun g ↦ Λ₁ g - Λ₂ g) '' Icc 0 f) := by
  simpa [sub_eq_add_neg] using bddAbove_Icc_add h₁ (bddAbove_Icc_neg h₂) f

/-- The real part functional `C_c(G, ℝ) →ₗ[ℝ] ℝ` of a complex Radon measure. -/
def RadonComplexMeasure.re (μ : RadonComplexMeasure G) : C_c(G, ℝ) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp μ.toFun

theorem RadonComplexMeasure.re_def (μ : RadonComplexMeasure G) :
    μ.re = Complex.reCLM.toLinearMap.comp μ.toFun := by dsimp [RadonComplexMeasure.re]

@[simp, grind =] theorem RadonComplexMeasure.re_apply (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : μ.re f = (μ.toFun f).re := by dsimp [RadonComplexMeasure.re]

/-- The imaginary part functional `C_c(G, ℝ) →ₗ[ℝ] ℝ` of a complex Radon measure. -/
def RadonComplexMeasure.im (μ : RadonComplexMeasure G) : C_c(G, ℝ) →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp μ.toFun

theorem RadonComplexMeasure.im_def (μ : RadonComplexMeasure G) :
    μ.im = Complex.imCLM.toLinearMap.comp μ.toFun := by dsimp [RadonComplexMeasure.im]

@[simp, grind =] theorem RadonComplexMeasure.im_apply (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : μ.im f = (μ.toFun f).im := by dsimp [RadonComplexMeasure.im]

/-- Construct a `RadonComplexMeasure` from order-bounded real and imaginary parts. -/
def RadonComplexMeasure.ofRealLinear (Λr Λi : C_c(G, ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ f : C_c(G, ℝ), BddAbove (Λr '' Icc 0 f))
    (hi : ∀ f : C_c(G, ℝ), BddAbove (Λi '' Icc 0 f)) : RadonComplexMeasure G where
  toFun := { toFun := fun f ↦ ⟨Λr f, Λi f⟩, map_add' := fun _ _ ↦ Complex.ext (by simp) (by simp),
             map_smul' := fun _ _ ↦ Complex.ext (by simp) (by simp) }
  orderBounded_re := hr
  orderBounded_im := hi

theorem RadonComplexMeasure.ofRealLinear_def (Λr Λi : C_c(G, ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ f : C_c(G, ℝ), BddAbove (Λr '' Icc 0 f))
    (hi : ∀ f : C_c(G, ℝ), BddAbove (Λi '' Icc 0 f)) :
    (RadonComplexMeasure.ofRealLinear Λr Λi hr hi).toFun =
      { toFun := fun f ↦ ⟨Λr f, Λi f⟩, map_add' := fun _ _ ↦ Complex.ext (by simp) (by simp),
        map_smul' := fun _ _ ↦ Complex.ext (by simp) (by simp) } := by
  dsimp [RadonComplexMeasure.ofRealLinear]

@[simp, grind =] theorem RadonComplexMeasure.ofRealLinear_apply (Λr Λi : C_c(G, ℝ) →ₗ[ℝ] ℝ)
    (hr : ∀ f : C_c(G, ℝ), BddAbove (Λr '' Icc 0 f))
    (hi : ∀ f : C_c(G, ℝ), BddAbove (Λi '' Icc 0 f)) (f : C_c(G, ℝ)) :
    (RadonComplexMeasure.ofRealLinear Λr Λi hr hi).toFun f = ⟨Λr f, Λi f⟩ := by
  dsimp [RadonComplexMeasure.ofRealLinear]

instance : Zero (RadonComplexMeasure G) where
  zero := { toFun := 0, orderBounded_re := fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
            orderBounded_im := fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩ }

instance : Add (RadonComplexMeasure G) where
  add μ ν :=
    { toFun := μ.toFun + ν.toFun
      orderBounded_re := fun f ↦ by exact bddAbove_Icc_add μ.orderBounded_re ν.orderBounded_re f
      orderBounded_im := fun f ↦ by exact bddAbove_Icc_add μ.orderBounded_im ν.orderBounded_im f }

instance : Neg (RadonComplexMeasure G) where
  neg μ :=
    { toFun := -μ.toFun
      orderBounded_re := fun f ↦ by exact bddAbove_Icc_neg (Λ := μ.re) μ.orderBounded_re f
      orderBounded_im := fun f ↦ by exact bddAbove_Icc_neg (Λ := μ.im) μ.orderBounded_im f }

instance : Sub (RadonComplexMeasure G) where
  sub μ ν :=
    { toFun := μ.toFun - ν.toFun
      orderBounded_re := fun f ↦ by
        exact bddAbove_Icc_sub (Λ₁ := μ.re) (Λ₂ := ν.re) μ.orderBounded_re ν.orderBounded_re f
      orderBounded_im := fun f ↦ by
        exact bddAbove_Icc_sub (Λ₁ := μ.im) (Λ₂ := ν.im) μ.orderBounded_im ν.orderBounded_im f }

instance : SMul ℂ (RadonComplexMeasure G) where
  smul c μ :=
    { toFun := { toFun := fun f ↦ c * μ.toFun f, map_add' := fun _ _ ↦ by simp [mul_add]
                 map_smul' := fun r f ↦ by
                   simp only [LinearMap.map_smul, RingHom.id_apply]
                   change c * ((r : ℂ) * μ.toFun f) = (r : ℂ) * (c * μ.toFun f); ring }
      orderBounded_re := fun f ↦ by
        simpa [Complex.mul_re, neg_mul, sub_eq_add_neg] using bddAbove_Icc_add
          (bddAbove_Icc_smul_real (Λ := μ.re) μ.orderBounded_re c.re)
          (bddAbove_Icc_smul_real (Λ := μ.im) μ.orderBounded_im (-c.im)) f
      orderBounded_im := fun f ↦ by
        simpa [Complex.mul_im, add_comm] using bddAbove_Icc_add
          (bddAbove_Icc_smul_real (Λ := μ.re) μ.orderBounded_re c.im)
          (bddAbove_Icc_smul_real (Λ := μ.im) μ.orderBounded_im c.re) f }

instance : Star (RadonComplexMeasure G) where
  star μ :=
    { toFun := { toFun := fun f ↦ star (μ.toFun f), map_add' := fun _ _ ↦ by simp,
                 map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
      orderBounded_re := fun f ↦ by simpa using μ.orderBounded_re f
      orderBounded_im := fun f ↦ by simpa using bddAbove_Icc_neg (Λ := μ.im) μ.orderBounded_im f }

@[simp, grind =] theorem RadonComplexMeasure.toFun_zero (f : C_c(G, ℝ)) :
    (0 : RadonComplexMeasure G).toFun f = 0 := rfl

@[simp, grind =] theorem RadonComplexMeasure.toFun_add (μ ν : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (μ + ν).toFun f = μ.toFun f + ν.toFun f := rfl

@[simp, grind =] theorem RadonComplexMeasure.toFun_neg (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (-μ).toFun f = -μ.toFun f := rfl

@[simp, grind =] theorem RadonComplexMeasure.toFun_sub (μ ν : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (μ - ν).toFun f = μ.toFun f - ν.toFun f := rfl

@[simp, grind =] theorem RadonComplexMeasure.toFun_smul (c : ℂ) (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (c • μ).toFun f = c * μ.toFun f := rfl

@[simp, grind =] theorem RadonComplexMeasure.toFun_star (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (star μ).toFun f = star (μ.toFun f) := rfl

instance : AddCommGroup (RadonComplexMeasure G) where
  add_assoc _ _ _ := by ext f; simp [add_assoc]
  zero_add _ := by ext f; simp
  add_zero _ := by ext f; simp
  nsmul n μ := (n : ℂ) • μ
  nsmul_zero μ := by ext f; change (((0 : ℕ) : ℂ) • μ).toFun f = 0; simp
  nsmul_succ n μ := by
    ext f; change (((n + 1 : ℕ) : ℂ) • μ).toFun f = (((n : ℂ) • μ) + μ).toFun f; simp [add_mul]
  zsmul n μ := (n : ℂ) • μ
  zsmul_zero' μ := by ext f; change (((0 : ℤ) : ℂ) • μ).toFun f = 0; simp
  zsmul_succ' n μ := by
    ext f; change (((Int.ofNat n.succ : ℤ) : ℂ) • μ).toFun f =
      ((((n : ℤ) : ℂ) • μ) + μ).toFun f; simp [add_mul]
  zsmul_neg' n μ := by
    ext f; change (((Int.negSucc n : ℤ) : ℂ) • μ).toFun f =
      (-((((n + 1 : ℕ) : ℤ) : ℂ) • μ)).toFun f; simp [add_mul]
  neg_add_cancel _ := by ext f; simp
  add_comm _ _ := by ext f; simp [add_comm]
  sub_eq_add_neg _ _ := by ext f; simp [sub_eq_add_neg]

instance : Module ℂ (RadonComplexMeasure G) where
  one_smul _ := by ext f; simp
  mul_smul _ _ _ := by ext f; simp [mul_assoc]
  smul_zero _ := by ext f; simp
  smul_add _ _ _ := by ext f; simp [mul_add]
  add_smul _ _ _ := by ext f; simp [add_mul]
  zero_smul _ := by ext f; simp

instance : InvolutiveStar (RadonComplexMeasure G) := ⟨fun _ ↦ by ext f; simp⟩

instance : StarAddMonoid (RadonComplexMeasure G) := ⟨fun _ _ ↦ by ext f; simp⟩

instance : StarModule ℂ (RadonComplexMeasure G) := ⟨fun _ _ ↦ by ext f; simp⟩

private lemma tsupport_smul_cc {α : Type*} [TopologicalSpace α] (c : ℝ) (f : C_c(α, ℝ)) :
    tsupport ((c • f : C_c(α, ℝ)) : α → ℝ) ⊆ tsupport (f : α → ℝ) :=
  tsupport_smul_subset_right (fun _ ↦ c) f

private lemma mkOfCompactBound_norm_le (Λ : C_c(G, ℝ) →ₗ[ℝ] ℂ)
    (hΛ : ∀ K : Set G, IsCompact K → ∃ C : ℝ, ∀ f : C_c(G, ℝ),
      tsupport (f : G → ℝ) ⊆ K → (∀ x, |f x| ≤ 1) → ‖Λ f‖ ≤ C)
    (f : C_c(G, ℝ)) : ∃ B : ℝ, ∀ g ∈ Icc (0 : C_c(G, ℝ)) f, ‖Λ g‖ ≤ B := by
  obtain ⟨C, hC⟩ := hΛ (tsupport (f : G → ℝ)) f.hasCompactSupport
  let M : ℝ := ‖f.toBoundedContinuousFunction‖ + 1; have hM : 0 < M := by positivity
  refine ⟨M * max C 0, fun g hg ↦ ?_⟩
  have hsupp : tsupport (g : G → ℝ) ⊆ tsupport (f : G → ℝ) :=
    closure_minimal (Function.support_subset_iff.mpr fun x hgx ↦ subset_closure fun hfx ↦
      hgx (le_antisymm ((hg.2 x).trans_eq hfx) (hg.1 x))) isClosed_closure
  have hnorm : ∀ x, |(M⁻¹ • g) x| ≤ 1 := fun x ↦ by
    rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM, mul_one]
    have hgx : |g x| ≤ |f x| := by
      rw [abs_of_nonneg (hg.1 x), abs_of_nonneg ((hg.1 x).trans (hg.2 x))]; exact hg.2 x
    exact hgx.trans ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans (by simp [M]))
  have hle := hC (M⁻¹ • g) ((tsupport_smul_cc _ _).trans hsupp) hnorm
  rw [Λ.map_smul, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hM), inv_mul_le_iff₀ hM] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (le_max_left C 0) hM.le)

/-- Construct a `RadonComplexMeasure` from a `ℂ`-valued linear functional on `C_c(G, ℝ)` that is
sup-norm bounded on every compact support. -/
def RadonComplexMeasure.mkOfCompactBound (Λ : C_c(G, ℝ) →ₗ[ℝ] ℂ)
    (hΛ : ∀ K : Set G, IsCompact K → ∃ C : ℝ, ∀ f : C_c(G, ℝ),
      tsupport (f : G → ℝ) ⊆ K → (∀ x, |f x| ≤ 1) → ‖Λ f‖ ≤ C) :
    RadonComplexMeasure G where
  toFun := Λ
  orderBounded_re := fun f ↦ by
    obtain ⟨B, hB⟩ := mkOfCompactBound_norm_le Λ hΛ f
    exact ⟨B, by rintro _ ⟨g, hg, rfl⟩; exact (Complex.re_le_norm (Λ g)).trans (hB g hg)⟩
  orderBounded_im := fun f ↦ by
    obtain ⟨B, hB⟩ := mkOfCompactBound_norm_le Λ hΛ f
    exact ⟨B, by rintro _ ⟨g, hg, rfl⟩; exact (Complex.im_le_norm (Λ g)).trans (hB g hg)⟩

@[simp, grind =] theorem RadonComplexMeasure.mkOfCompactBound_toFun (Λ : C_c(G, ℝ) →ₗ[ℝ] ℂ)
    (hΛ : ∀ K : Set G, IsCompact K → ∃ C : ℝ, ∀ f : C_c(G, ℝ),
      tsupport (f : G → ℝ) ⊆ K → (∀ x, |f x| ≤ 1) → ‖Λ f‖ ≤ C) :
    (RadonComplexMeasure.mkOfCompactBound Λ hΛ).toFun = Λ := by
  dsimp [RadonComplexMeasure.mkOfCompactBound]

/-- Every complex Radon measure on a locally compact Hausdorff space is sup-norm bounded on each
compact support. -/
theorem RadonComplexMeasure.exists_compact_bound [T2Space G] [LocallyCompactSpace G]
    (μ : RadonComplexMeasure G) {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : C_c(G, ℝ), tsupport (f : G → ℝ) ⊆ K →
      (∀ x, |f x| ≤ 1) → ‖μ.toFun f‖ ≤ C := by
  obtain ⟨χ0, hχ1, hχ2, _, hχ3⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  let χ : C_c(G, ℝ) := ⟨χ0, hasCompactSupport_def.mpr hχ2⟩
  obtain ⟨Mr, hMr⟩ := μ.orderBounded_re χ
  obtain ⟨Nr, hNr⟩ := bddAbove_Icc_neg (Λ := μ.re) μ.orderBounded_re χ
  obtain ⟨Mi, hMi⟩ := μ.orderBounded_im χ
  obtain ⟨Ni, hNi⟩ := bddAbove_Icc_neg (Λ := μ.im) μ.orderBounded_im χ
  refine ⟨2 * (max Mr 0 + max Nr 0 + max Mi 0 + max Ni 0), by positivity, fun f hf hfnorm ↦ ?_⟩
  have hle_chi : ∀ u : C_c(G, ℝ), tsupport (u : G → ℝ) ⊆ K → (∀ x, |u x| ≤ 1) →
      u.nnrealPart.toReal ≤ χ := fun u hu hunorm ↦ le_def.2 fun x ↦ by
    by_cases hx : x ∈ K
    · rw [toReal_apply, nnrealPart_apply, show χ x = 1 from hχ1 hx, Real.coe_toNNReal']
      exact max_le ((le_abs_self (u x)).trans (hunorm x)) zero_le_one
    · rw [show u.nnrealPart.toReal x = 0 by
        simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hu h))]]; exact (hχ3 x).1
  have hbound : ∀ g : C_c(G, ℝ), 0 ≤ g → g ≤ χ → ‖μ.toFun g‖ ≤
      max Mr 0 + max Nr 0 + max Mi 0 + max Ni 0 := fun g hg0 hgχ ↦ by
    have hr1 : (μ.toFun g).re ≤ max Mr 0 := (hMr ⟨g, ⟨hg0, hgχ⟩, rfl⟩).trans (le_max_left _ _)
    have hr2 : -(μ.toFun g).re ≤ max Nr 0 := by
      have h := (hNr ⟨g, ⟨hg0, hgχ⟩, rfl⟩).trans (le_max_left Nr 0)
      dsimp only at h; rwa [RadonComplexMeasure.re_apply] at h
    have hi1 : (μ.toFun g).im ≤ max Mi 0 := (hMi ⟨g, ⟨hg0, hgχ⟩, rfl⟩).trans (le_max_left _ _)
    have hi2 : -(μ.toFun g).im ≤ max Ni 0 := by
      have h := (hNi ⟨g, ⟨hg0, hgχ⟩, rfl⟩).trans (le_max_left Ni 0)
      dsimp only at h; rwa [RadonComplexMeasure.im_apply] at h
    have habs_re : |(μ.toFun g).re| ≤ max Mr 0 + max Nr 0 :=
      abs_le.mpr ⟨by linarith [hr2, le_max_right Mr 0], by linarith [hr1, le_max_right Nr 0]⟩
    have habs_im : |(μ.toFun g).im| ≤ max Mi 0 + max Ni 0 :=
      abs_le.mpr ⟨by linarith [hi2, le_max_right Mi 0], by linarith [hi1, le_max_right Ni 0]⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      ((add_le_add habs_re habs_im).trans_eq (by ring))
  rw [← nnrealPart_sub_nnrealPart_neg f, μ.toFun.map_sub]
  have h1 := hbound f.nnrealPart.toReal toReal_nonneg (hle_chi f hf hfnorm)
  have h2 := hbound (-f).nnrealPart.toReal toReal_nonneg (hle_chi (-f)
    ((closure_minimal (Function.support_subset_iff.mpr fun x hx ↦ subset_closure (by
      simpa using hx)) isClosed_closure).trans hf) fun x ↦ by simpa using hfnorm x)
  exact (norm_sub_le _ _).trans (by linarith)

/-- Embed a locally finite nonnegative Borel measure as a complex Radon measure. -/
def RadonComplexMeasure.ofMeasure [MeasurableSpace G] [OpensMeasurableSpace G]
    (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ] : RadonComplexMeasure G where
  toFun :=
    { toFun := fun f ↦ ((∫ x, f x ∂ρ : ℝ) : ℂ)
      map_add' := fun f g ↦ by
        simp only [CompactlySupportedContinuousMap.add_apply]
        rw [integral_add f.integrable g.integrable, Complex.ofReal_add]
      map_smul' := fun c f ↦ by
        simp only [CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply]
        rw [integral_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul] }
  orderBounded_re := fun f ↦ ⟨∫ x, f x ∂ρ, by
    rintro _ ⟨g, hg, rfl⟩
    simpa using integral_mono g.integrable f.integrable (le_def.1 hg.2)⟩
  orderBounded_im := fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩

@[simp, grind =] theorem RadonComplexMeasure.ofMeasure_apply [MeasurableSpace G]
    [OpensMeasurableSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ] (f : C_c(G, ℝ)) :
    (RadonComplexMeasure.ofMeasure ρ).toFun f = ((∫ x, f x ∂ρ : ℝ) : ℂ) := by
  dsimp [RadonComplexMeasure.ofMeasure]

/-- The Dirac complex Radon measure at a point `x : G`. -/
def RadonComplexMeasure.dirac (x : G) : RadonComplexMeasure G where
  toFun := { toFun := fun f ↦ (f x : ℂ), map_add' := fun _ _ ↦ by simp,
             map_smul' := fun _ _ ↦ by simp [Complex.real_smul] }
  orderBounded_re := fun f ↦ ⟨f x, by rintro _ ⟨g, hg, rfl⟩; simpa using hg.2 x⟩
  orderBounded_im := fun _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩

@[simp, grind =] theorem RadonComplexMeasure.dirac_apply (x : G) (f : C_c(G, ℝ)) :
    (RadonComplexMeasure.dirac x).toFun f = (f x : ℂ) := by dsimp [RadonComplexMeasure.dirac]

theorem RadonComplexMeasure.ofMeasure_dirac [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableSingletonClass G] (x : G) :
    RadonComplexMeasure.ofMeasure (Measure.dirac x) = RadonComplexMeasure.dirac x := by ext f; simp

/-! ### 2. Complex integration on `C_c(G, ℂ)` and total variation -/

private def reProjMap : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩

private def imProjMap : C(ℂ, ℝ) := ⟨Complex.im, Complex.continuous_im⟩

private def ofRealContMap : C(ℝ, ℂ) := ⟨Complex.ofReal, Complex.continuous_ofReal⟩

/-- Embed a real-valued `f : C_c(G, ℝ)` into `C_c(G, ℂ)`. -/
def ofRealCc (f : C_c(G, ℝ)) : C_c(G, ℂ) := f.compLeft ofRealContMap

@[simp, grind =] theorem ofRealCc_apply (f : C_c(G, ℝ)) (x : G) : ofRealCc f x = (f x : ℂ) :=
  compLeft_apply rfl f x

/-- Integration of `f : C_c(G, ℂ)` against a complex Radon measure `μ`. -/
def RadonComplexMeasure.integralC (μ : RadonComplexMeasure G) (f : C_c(G, ℂ)) : ℂ :=
  μ.toFun (f.compLeft reProjMap) + Complex.I * μ.toFun (f.compLeft imProjMap)

theorem RadonComplexMeasure.integralC_def (μ : RadonComplexMeasure G) (f : C_c(G, ℂ)) :
    μ.integralC f = μ.toFun (f.compLeft ⟨Complex.re, Complex.continuous_re⟩) +
      Complex.I * μ.toFun (f.compLeft ⟨Complex.im, Complex.continuous_im⟩) := by
  dsimp [RadonComplexMeasure.integralC, reProjMap, imProjMap]

@[simp, grind =] theorem RadonComplexMeasure.integralC_ofRealCc (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : μ.integralC (ofRealCc f) = μ.toFun f := by
  dsimp [RadonComplexMeasure.integralC]
  rw [show (ofRealCc f).compLeft reProjMap = f from by ext x; simp [reProjMap, compLeft_apply],
    show (ofRealCc f).compLeft imProjMap = 0 from by ext x; simp [imProjMap, compLeft_apply],
    μ.toFun.map_zero, mul_zero, add_zero]

@[simp, grind =] theorem RadonComplexMeasure.integralC_zero (μ : RadonComplexMeasure G) :
    μ.integralC 0 = 0 := by
  dsimp [RadonComplexMeasure.integralC]
  rw [show (0 : C_c(G, ℂ)).compLeft reProjMap = 0 from by ext x; simp [reProjMap, compLeft_apply],
    show (0 : C_c(G, ℂ)).compLeft imProjMap = 0 from by ext x; simp [imProjMap, compLeft_apply],
    μ.toFun.map_zero, mul_zero, add_zero]

theorem RadonComplexMeasure.integralC_add (μ : RadonComplexMeasure G) (f g : C_c(G, ℂ)) :
    μ.integralC (f + g) = μ.integralC f + μ.integralC g := by
  dsimp [RadonComplexMeasure.integralC]
  rw [show (f + g).compLeft reProjMap = f.compLeft reProjMap + g.compLeft reProjMap from by
      ext x; simp [reProjMap, compLeft_apply],
    show (f + g).compLeft imProjMap = f.compLeft imProjMap + g.compLeft imProjMap from by
      ext x; simp [imProjMap, compLeft_apply],
    μ.toFun.map_add, μ.toFun.map_add]; ring

theorem RadonComplexMeasure.integralC_smul (μ : RadonComplexMeasure G) (c : ℂ) (f : C_c(G, ℂ)) :
    μ.integralC (c • f) = c * μ.integralC f := by
  dsimp [RadonComplexMeasure.integralC]
  rw [show (c • f).compLeft reProjMap =
      c.re • f.compLeft reProjMap - c.im • f.compLeft imProjMap from by
      ext x; simp [reProjMap, imProjMap, compLeft_apply, Complex.mul_re],
    show (c • f).compLeft imProjMap =
      c.re • f.compLeft imProjMap + c.im • f.compLeft reProjMap from by
      ext x; simp [reProjMap, imProjMap, compLeft_apply, Complex.mul_im],
    μ.toFun.map_sub, μ.toFun.map_add, μ.toFun.map_smul, μ.toFun.map_smul, μ.toFun.map_smul,
    μ.toFun.map_smul]
  simp only [Complex.real_smul]; conv_rhs => rw [← Complex.re_add_im c]
  ring_nf; rw [Complex.I_sq]; ring

@[simp] theorem RadonComplexMeasure.integralC_neg (μ : RadonComplexMeasure G) (f : C_c(G, ℂ)) :
    μ.integralC (-f) = -μ.integralC f := by
  rw [← neg_one_smul ℂ f, μ.integralC_smul, neg_one_mul]

theorem RadonComplexMeasure.integralC_sub (μ : RadonComplexMeasure G) (f g : C_c(G, ℂ)) :
    μ.integralC (f - g) = μ.integralC f - μ.integralC g := by
  rw [sub_eq_add_neg, μ.integralC_add, μ.integralC_neg, sub_eq_add_neg]

@[simp] theorem RadonComplexMeasure.integralC_dirac (x : G) (f : C_c(G, ℂ)) :
    (RadonComplexMeasure.dirac x).integralC f = f x := by
  dsimp [RadonComplexMeasure.integralC]
  rw [RadonComplexMeasure.dirac_apply, RadonComplexMeasure.dirac_apply,
    compLeft_apply rfl f x, compLeft_apply rfl f x, mul_comm Complex.I]
  exact Complex.re_add_im (f x)

@[simp] theorem RadonComplexMeasure.integralC_ofMeasure [MeasurableSpace G]
    [OpensMeasurableSpace G] (ρ : Measure G) [IsFiniteMeasureOnCompacts ρ] (f : C_c(G, ℂ)) :
    (RadonComplexMeasure.ofMeasure ρ).integralC f = ∫ x, f x ∂ρ := by
  dsimp [RadonComplexMeasure.integralC]; simp only [RadonComplexMeasure.ofMeasure_apply]
  rw [show (fun x ↦ (f.compLeft reProjMap) x) = fun x ↦ Complex.reCLM (f x) from by
      ext x; simp [reProjMap, compLeft_apply],
    show (fun x ↦ (f.compLeft imProjMap) x) = fun x ↦ Complex.imCLM (f x) from by
      ext x; simp [imProjMap, compLeft_apply],
    Complex.reCLM.integral_comp_comm f.integrable,
    Complex.imCLM.integral_comp_comm f.integrable, mul_comm Complex.I]
  exact Complex.re_add_im (∫ x, f x ∂ρ)

theorem RadonComplexMeasure.integralC_add_measure (μ ν : RadonComplexMeasure G) (f : C_c(G, ℂ)) :
    (μ + ν).integralC f = μ.integralC f + ν.integralC f := by
  dsimp [RadonComplexMeasure.integralC]; ring

theorem RadonComplexMeasure.integralC_neg_measure (μ : RadonComplexMeasure G) (f : C_c(G, ℂ)) :
    (-μ).integralC f = -μ.integralC f := by
  dsimp [RadonComplexMeasure.integralC]; ring

theorem RadonComplexMeasure.integralC_smul_measure (c : ℂ) (μ : RadonComplexMeasure G)
    (f : C_c(G, ℂ)) : (c • μ).integralC f = c * μ.integralC f := by
  dsimp [RadonComplexMeasure.integralC]; ring

theorem RadonComplexMeasure.integralC_star_measure (μ : RadonComplexMeasure G) (f : C_c(G, ℂ)) :
    (star μ).integralC f = star (μ.integralC (star f)) := by
  dsimp [RadonComplexMeasure.integralC]
  rw [show (star f).compLeft reProjMap = f.compLeft reProjMap from by
      ext x; simp [reProjMap, compLeft_apply],
    show (star f).compLeft imProjMap = -(f.compLeft imProjMap) from by
      ext x; simp [imProjMap, compLeft_apply],
    μ.toFun.map_neg, map_add, map_mul, map_neg]; simp [mul_neg]

section JordanMeasures

variable [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The positive real Jordan component of `μ`. -/
def RadonComplexMeasure.rePosMeasure (μ : RadonComplexMeasure G) : Measure G :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.posPart μ.re μ.orderBounded_re)

/-- The negative real Jordan component of `μ`. -/
def RadonComplexMeasure.reNegMeasure (μ : RadonComplexMeasure G) : Measure G :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.negPart μ.re μ.orderBounded_re)

/-- The positive imaginary Jordan component of `μ`. -/
def RadonComplexMeasure.imPosMeasure (μ : RadonComplexMeasure G) : Measure G :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.posPart μ.im μ.orderBounded_im)

/-- The negative imaginary Jordan component of `μ`. -/
def RadonComplexMeasure.imNegMeasure (μ : RadonComplexMeasure G) : Measure G :=
  RealRMK.rieszMeasure (TauCeti.RealRMK.negPart μ.im μ.orderBounded_im)

theorem RadonComplexMeasure.toFun_eq_jordan (μ : RadonComplexMeasure G) (f : C_c(G, ℝ)) :
    μ.toFun f =
      ((∫ x, f x ∂μ.rePosMeasure - ∫ x, f x ∂μ.reNegMeasure : ℝ) : ℂ) +
        Complex.I * ((∫ x, f x ∂μ.imPosMeasure - ∫ x, f x ∂μ.imNegMeasure : ℝ) : ℂ) := by
  have hre : ∫ x, f x ∂μ.rePosMeasure - ∫ x, f x ∂μ.reNegMeasure = (μ.toFun f).re := by
    rw [← RadonComplexMeasure.re_apply]
    exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
      μ.orderBounded_re f
  have him : ∫ x, f x ∂μ.imPosMeasure - ∫ x, f x ∂μ.imNegMeasure = (μ.toFun f).im := by
    rw [← RadonComplexMeasure.im_apply]
    exact TauCeti.RealRMK.integral_rieszMeasure_posPart_sub_integral_rieszMeasure_negPart
      μ.orderBounded_im f
  rw [hre, him, mul_comm Complex.I]; exact (Complex.re_add_im (μ.toFun f)).symm

end JordanMeasures

private def totalVarAux (μ : RadonComplexMeasure G) (f : C_c(G, ℝ≥0)) : ℝ :=
  ⨆ g : { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x }, (μ.integralC g).re

private lemma bddAbove_totalVarAux (μ : RadonComplexMeasure G) (f : C_c(G, ℝ≥0)) :
    BddAbove (range fun g : { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x } ↦ (μ.integralC g.1).re) := by
  obtain ⟨Mr, hMr⟩ := μ.orderBounded_re (2 • f.toReal)
  obtain ⟨Mi, hMi⟩ := μ.orderBounded_im (2 • f.toReal)
  refine ⟨Mr - (μ.toFun f.toReal).re + Mi - (μ.toFun f.toReal).im, ?_⟩
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  have hre := hMr ⟨f.toReal + g.compLeft reProjMap, ⟨le_def.2 fun x ↦ by
    have := (abs_le.mp ((Complex.abs_re_le_norm (g x)).trans (hg x))).1
    simp [reProjMap, compLeft_apply]; linarith, le_def.2 fun x ↦ by
    have := (Complex.re_le_norm (g x)).trans (hg x)
    simp [reProjMap, compLeft_apply, two_smul]; linarith⟩, rfl⟩
  have him := hMi ⟨f.toReal - g.compLeft imProjMap, ⟨le_def.2 fun x ↦ by
    have := (Complex.im_le_norm (g x)).trans (hg x)
    simp [imProjMap, compLeft_apply]; linarith, le_def.2 fun x ↦ by
    have := neg_le.mp (abs_le.mp ((Complex.abs_im_le_norm (g x)).trans (hg x))).1
    simp [imProjMap, compLeft_apply, two_smul]; linarith⟩, rfl⟩
  simp only [μ.toFun.map_add, μ.toFun.map_sub, Complex.add_re, Complex.sub_im] at hre him
  dsimp [RadonComplexMeasure.integralC]; simp only [Complex.I_mul_re]; linarith

private lemma apply_le_totalVarAux (μ : RadonComplexMeasure G) {f : C_c(G, ℝ≥0)}
    {g : C_c(G, ℂ)} (hg : ∀ x, ‖g x‖ ≤ f x) : (μ.integralC g).re ≤ totalVarAux μ f :=
  le_ciSup (bddAbove_totalVarAux μ f) ⟨g, hg⟩

private lemma totalVarAux_le (μ : RadonComplexMeasure G) {f : C_c(G, ℝ≥0)} {c : ℝ}
    (hc : ∀ g : C_c(G, ℂ), (∀ x, ‖g x‖ ≤ f x) → (μ.integralC g).re ≤ c) :
    totalVarAux μ f ≤ c := by
  have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x } := ⟨⟨0, fun x ↦ by simp⟩⟩
  exact ciSup_le fun g ↦ hc g.1 g.2

private lemma totalVarAux_nonneg (μ : RadonComplexMeasure G) (f : C_c(G, ℝ≥0)) :
    0 ≤ totalVarAux μ f := by simpa using apply_le_totalVarAux μ (f := f) (g := 0) (fun _ ↦ by simp)

private def splitPart (f₁ f₂ : C_c(G, ℝ≥0)) (g : C_c(G, ℂ))
    (hg : ∀ x, ‖g x‖ ≤ (f₁ x : ℝ) + f₂ x) : C_c(G, ℂ) where
  toFun x := if (f₁ x : ℝ) + f₂ x = 0 then 0 else ((f₁ x : ℝ) / ((f₁ x : ℝ) + f₂ x)) • g x
  continuous_toFun := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    have hf1 : Continuous fun x ↦ (f₁ x : ℝ) := NNReal.continuous_coe.comp (map_continuous f₁)
    have hf_s : Continuous fun x ↦ (f₁ x : ℝ) + f₂ x :=
      hf1.add (NNReal.continuous_coe.comp (map_continuous f₂))
    by_cases h0 : (f₁ x₀ : ℝ) + f₂ x₀ = 0
    · have hf10 : (f₁ x₀ : ℝ) = 0 := by
        linarith [NNReal.coe_nonneg (f₁ x₀), NNReal.coe_nonneg (f₂ x₀)]
      rw [ContinuousAt, ite_eq_left_iff.mpr (fun _ ↦ by simp [h0]),
        tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
        (by simpa [hf10] using (hf1.continuousAt (x := x₀)).tendsto)
      split_ifs with hx
      · simp
      · have hs : 0 < (f₁ x : ℝ) + f₂ x :=
          lt_of_le_of_ne (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Ne.symm hx)
        rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hs.le), div_mul_eq_mul_div,
          div_le_iff₀ hs]
        exact mul_le_mul_of_nonneg_left (hg x) (NNReal.coe_nonneg _)
    · exact ((hf1.continuousAt.div hf_s.continuousAt h0).smul (map_continuous g).continuousAt).congr
        ((hf_s.continuousAt.eventually_ne h0).mono fun x hx ↦ by simp [hx])
  hasCompactSupport' := g.hasCompactSupport.mono fun x hx ↦ by
    simp only [Function.mem_support, ne_eq] at hx ⊢
    exact fun hg0 ↦ hx (by split_ifs <;> simp [hg0])

private lemma splitPart_norm_le {f₁ f₂ : C_c(G, ℝ≥0)} {g : C_c(G, ℂ)}
    (hg : ∀ x, ‖g x‖ ≤ (f₁ x : ℝ) + f₂ x) (x : G) : ‖splitPart f₁ f₂ g hg x‖ ≤ f₁ x := by
  dsimp [splitPart]; split_ifs with hx
  · simp
  · have hs : 0 < (f₁ x : ℝ) + f₂ x :=
      lt_of_le_of_ne (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Ne.symm hx)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hs.le), div_mul_eq_mul_div, div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left (hg x) (NNReal.coe_nonneg _)

private lemma splitPart_add_symm {f₁ f₂ : C_c(G, ℝ≥0)} {g : C_c(G, ℂ)}
    (hg : ∀ x, ‖g x‖ ≤ (f₁ x : ℝ) + f₂ x) :
    splitPart f₁ f₂ g hg + splitPart f₂ f₁ g (fun x ↦ by simpa [add_comm] using hg x) = g := by
  ext x; dsimp [splitPart]; split_ifs with h1 h2 h3
  · simp [norm_le_zero_iff.mp ((hg x).trans_eq h1)]
  · exact absurd (by simpa [add_comm] using h1) h2
  · exact absurd (by simpa [add_comm] using h3) h1
  · rw [← add_mul, ← Complex.ofReal_add, add_comm (f₂ x : ℝ) (f₁ x : ℝ),
      ← add_div, div_self h1, Complex.ofReal_one, one_mul]

private lemma totalVarAux_add (μ : RadonComplexMeasure G) (f₁ f₂ : C_c(G, ℝ≥0)) :
    totalVarAux μ (f₁ + f₂) = totalVarAux μ f₁ + totalVarAux μ f₂ := by
  refine le_antisymm (totalVarAux_le μ fun g hg ↦ ?_) ?_
  · have hg' : ∀ x, ‖g x‖ ≤ (f₁ x : ℝ) + f₂ x := fun x ↦ by simpa using hg x
    have hg'' : ∀ x, ‖g x‖ ≤ (f₂ x : ℝ) + f₁ x := fun x ↦ by simpa [add_comm] using hg x
    rw [← splitPart_add_symm hg', μ.integralC_add, Complex.add_re]
    exact add_le_add (apply_le_totalVarAux μ (splitPart_norm_le hg'))
      (apply_le_totalVarAux μ (splitPart_norm_le hg''))
  · rw [← le_sub_iff_add_le]; refine totalVarAux_le μ fun g₁ hg₁ ↦ ?_; rw [le_sub_comm]
    refine totalVarAux_le μ fun g₂ hg₂ ↦ ?_
    rw [le_sub_iff_add_le', ← Complex.add_re, ← μ.integralC_add]
    exact apply_le_totalVarAux μ fun x ↦
      (norm_add_le (g₁ x) (g₂ x)).trans (by simpa using add_le_add (hg₁ x) (hg₂ x))

private lemma totalVarAux_smul (μ : RadonComplexMeasure G) (c : ℝ≥0) (f : C_c(G, ℝ≥0)) :
    totalVarAux μ (c • f) = c * totalVarAux μ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine le_antisymm (totalVarAux_le μ fun g hg ↦ ?_) (by simpa using totalVarAux_nonneg μ 0)
    have hg0 : g = 0 := by ext x; exact norm_le_zero_iff.mp (by simpa using hg x)
    simp [hg0]
  have hc0 : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  refine le_antisymm (totalVarAux_le μ fun g hg ↦ ?_) ?_
  · have hg' : ∀ x, ‖((c : ℂ)⁻¹ • g) x‖ ≤ f x := fun x ↦ by
      rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, inv_mul_le_iff₀ hc0]
      simpa using hg x
    have hre : (μ.integralC g).re = c * (μ.integralC ((c : ℂ)⁻¹ • g)).re := by
      conv_lhs => rw [← show (c : ℂ) • ((c : ℂ)⁻¹ • g) = g by
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc0.ne'), one_smul]]
      rw [μ.integralC_smul, Complex.re_ofReal_mul]
    rw [hre]; exact mul_le_mul_of_nonneg_left (apply_le_totalVarAux μ hg') hc0.le
  · rw [← le_div_iff₀' hc0]; refine totalVarAux_le μ fun g hg ↦ ?_; rw [le_div_iff₀' hc0]
    rw [show (c : ℝ) * (μ.integralC g).re = (μ.integralC ((c : ℂ) • g)).re by
      rw [μ.integralC_smul, Complex.re_ofReal_mul]]
    refine apply_le_totalVarAux μ fun x ↦ ?_
    rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc0]
    simpa only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, NNReal.coe_mul] using
      mul_le_mul_of_nonneg_left (hg x) hc0.le

private def totalVarNNReal (μ : RadonComplexMeasure G) : C_c(G, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := ⟨totalVarAux μ f, totalVarAux_nonneg μ f⟩
  map_add' f₁ f₂ := NNReal.eq (totalVarAux_add μ f₁ f₂)
  map_smul' c f := NNReal.eq (totalVarAux_smul μ c f)

/-- The positive linear total variation functional `C_c(G, ℝ) →ₚ[ℝ] ℝ` of a complex Radon
measure `μ`. -/
def RadonComplexMeasure.totalVarFunctional (μ : RadonComplexMeasure G) : C_c(G, ℝ) →ₚ[ℝ] ℝ :=
  toRealPositiveLinear (totalVarNNReal μ)

private lemma bddAbove_totalVar_of_nonneg (μ : RadonComplexMeasure G) {f : C_c(G, ℝ)}
    (hf : 0 ≤ f) :
    BddAbove (range fun g : { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x } ↦ (μ.integralC g.1).re) := by
  obtain ⟨M, hM⟩ := bddAbove_totalVarAux μ f.nnrealPart
  exact ⟨M, by rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hM ⟨⟨g, fun x ↦ (hg x).trans_eq (by
    rw [nnrealPart_apply, Real.coe_toNNReal _ (le_def.1 hf x)])⟩, rfl⟩⟩

theorem RadonComplexMeasure.totalVarFunctional_apply_of_nonneg (μ : RadonComplexMeasure G)
    {f : C_c(G, ℝ)} (hf : 0 ≤ f) :
    μ.totalVarFunctional f = ⨆ g : { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x }, (μ.integralC g).re := by
  dsimp [RadonComplexMeasure.totalVarFunctional]
  rw [toRealPositiveLinear_apply, nnrealPart_neg_eq_zero_of_nonneg hf, map_zero, NNReal.coe_zero,
    sub_zero]; dsimp [totalVarNNReal, totalVarAux]
  have hnn : ∀ x, 0 ≤ f x := fun x ↦ le_def.1 hf x
  have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ (f.nnrealPart x : ℝ) } :=
    ⟨⟨0, fun x ↦ by simp⟩⟩
  have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ f x } := ⟨⟨0, fun x ↦ by simp [hnn x]⟩⟩
  exact le_antisymm
    (ciSup_le fun g ↦ le_ciSup (bddAbove_totalVar_of_nonneg μ hf)
      ⟨g.1, fun x ↦ by simpa [nnrealPart_apply, hnn x] using g.2 x⟩)
    (ciSup_le fun g ↦ le_ciSup (bddAbove_totalVarAux μ f.nnrealPart)
      ⟨g.1, fun x ↦ by simpa [nnrealPart_apply, hnn x] using g.2 x⟩)

theorem RadonComplexMeasure.norm_integralC_le_totalVarFunctional (μ : RadonComplexMeasure G)
    (g : C_c(G, ℂ)) :
    ‖μ.integralC g‖ ≤ μ.totalVarFunctional (g.compLeft ⟨norm, continuous_norm⟩) := by
  have hnn : 0 ≤ g.compLeft ⟨norm, continuous_norm⟩ := fun x ↦ by simp [compLeft_apply]
  rw [μ.totalVarFunctional_apply_of_nonneg hnn]
  rcases eq_or_ne (μ.integralC g) 0 with h0 | h0
  · simpa [h0] using le_ciSup_of_le (bddAbove_totalVar_of_nonneg μ hnn)
      ⟨0, fun x ↦ by simp [compLeft_apply]⟩ (by simp)
  · let u : ℂ := star (μ.integralC g) / (‖μ.integralC g‖ : ℂ)
    have hnorm0 : ‖μ.integralC g‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    have hu : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h0), div_self hnorm0]
    have hre : (μ.integralC (u • g)).re = ‖μ.integralC g‖ := by
      rw [μ.integralC_smul, show u * μ.integralC g = (‖μ.integralC g‖ : ℂ) by
        dsimp [u]; rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm0)],
        Complex.ofReal_re]
    exact hre.symm.le.trans (le_ciSup (bddAbove_totalVar_of_nonneg μ hnn) ⟨u • g, fun x ↦ by
      rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, norm_mul, hu, one_mul,
        compLeft_apply norm_zero g x]; exact le_rfl⟩)

section TotalVariationMeasure
variable [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
private lemma regular_dirac (x : G) : (Measure.dirac x).Regular where
  outerRegular s hs r hr := by
    by_cases hx : x ∈ s
    · exact ⟨univ, subset_univ s, isOpen_univ, by
        simpa [Measure.dirac_apply' x hs, Measure.dirac_apply' x MeasurableSet.univ, hx] using hr⟩
    · exact ⟨{x}ᶜ, fun y hy hxy ↦ hx (hxy ▸ hy), isClosed_singleton.isOpen_compl, by
        simpa [Measure.dirac_apply' x hs,
          Measure.dirac_apply' x isClosed_singleton.measurableSet.compl, hx] using hr⟩
  innerRegular U hU r hr := by
    have hxU : x ∈ U := by
      by_contra hxU; rw [Measure.dirac_apply' x hU.measurableSet] at hr; simp [hxU] at hr
    refine ⟨{x}, Set.singleton_subset_iff.mpr hxU, isCompact_singleton, ?_⟩
    rw [Measure.dirac_apply' x hU.measurableSet] at hr
    rw [Measure.dirac_apply' x isClosed_singleton.measurableSet]; simpa [hxU] using hr

/-- The total variation measure `|μ| : Measure G` of a complex Radon measure `μ` on a locally
compact Hausdorff Borel space. -/
def RadonComplexMeasure.totalVariation (μ : RadonComplexMeasure G) : Measure G :=
  RealRMK.rieszMeasure μ.totalVarFunctional

theorem RadonComplexMeasure.totalVariation_def (μ : RadonComplexMeasure G) :
    μ.totalVariation = RealRMK.rieszMeasure μ.totalVarFunctional := by
  dsimp [RadonComplexMeasure.totalVariation]

instance RadonComplexMeasure.instRegularTotalVariation (μ : RadonComplexMeasure G) :
    μ.totalVariation.Regular := by rw [RadonComplexMeasure.totalVariation_def]; infer_instance

@[simp] theorem RadonComplexMeasure.integral_totalVariation (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : ∫ x, f x ∂μ.totalVariation = μ.totalVarFunctional f := by
  rw [RadonComplexMeasure.totalVariation_def, RealRMK.integral_rieszMeasure]

theorem RadonComplexMeasure.norm_integralC_le_integral_totalVariation (μ : RadonComplexMeasure G)
    (g : C_c(G, ℂ)) : ‖μ.integralC g‖ ≤ ∫ x, ‖g x‖ ∂μ.totalVariation := by
  calc ‖μ.integralC g‖ ≤ μ.totalVarFunctional (g.compLeft ⟨norm, continuous_norm⟩) :=
      μ.norm_integralC_le_totalVarFunctional g
    _ = ∫ x, (g.compLeft ⟨norm, continuous_norm⟩) x ∂μ.totalVariation :=
      (μ.integral_totalVariation _).symm
    _ = ∫ x, ‖g x‖ ∂μ.totalVariation :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ compLeft_apply norm_zero g x)

theorem RadonComplexMeasure.norm_toFun_le_integral_totalVariation (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : ‖μ.toFun f‖ ≤ ∫ x, |f x| ∂μ.totalVariation := by
  simpa [ofRealCc_apply] using μ.norm_integralC_le_integral_totalVariation (ofRealCc f)

theorem RadonComplexMeasure.totalVariation_ofMeasure (ρ : Measure G) [ρ.Regular] :
    (RadonComplexMeasure.ofMeasure ρ).totalVariation = ρ := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  rw [RadonComplexMeasure.integral_totalVariation]
  suffices h : ∀ p : C_c(G, ℝ), 0 ≤ p → (RadonComplexMeasure.ofMeasure ρ).totalVarFunctional p =
      ∫ x, p x ∂ρ by
    rw [← nnrealPart_sub_nnrealPart_neg f, map_sub,
      h f.nnrealPart.toReal toReal_nonneg, h (-f).nnrealPart.toReal toReal_nonneg,
      ← integral_sub f.nnrealPart.toReal.integrable (-f).nnrealPart.toReal.integrable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [CompactlySupportedContinuousMap.sub_apply])
  intro p hp; rw [RadonComplexMeasure.totalVarFunctional_apply_of_nonneg _ hp]
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ le_def.1 hp x
  have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ p x } := ⟨⟨0, fun x ↦ by simp [hp_nn x]⟩⟩
  refine le_antisymm (ciSup_le fun g ↦ ?_) ?_
  · rw [RadonComplexMeasure.integralC_ofMeasure]
    exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
      (integral_mono g.1.integrable.norm p.integrable g.2))
  · simpa [RadonComplexMeasure.integralC_ofRealCc, integral_ofReal] using
      le_ciSup (bddAbove_totalVar_of_nonneg (RadonComplexMeasure.ofMeasure ρ) hp)
        ⟨ofRealCc p, fun x ↦ by simp [Real.norm_of_nonneg (hp_nn x)]⟩

theorem RadonComplexMeasure.totalVariation_dirac (x : G) :
    (RadonComplexMeasure.dirac x).totalVariation = Measure.dirac x := by
  have _ : (Measure.dirac x).Regular := regular_dirac x
  rw [← RadonComplexMeasure.ofMeasure_dirac x]
  exact RadonComplexMeasure.totalVariation_ofMeasure (Measure.dirac x)

theorem RadonComplexMeasure.totalVariation_measure_isOpen_le_iff (μ : RadonComplexMeasure G)
    {V : Set G} (hV : IsOpen V) (C : ℝ≥0) :
    μ.totalVariation V ≤ C ↔
      ∀ g : C_c(G, ℂ), tsupport (g : G → ℂ) ⊆ V → (∀ x, ‖g x‖ ≤ 1) → ‖μ.integralC g‖ ≤ C := by
  constructor
  · intro hμV g hgV hgnorm
    have hlt : μ.totalVariation V < ⊤ := hμV.trans_lt ENNReal.coe_lt_top
    have hint : Integrable (V.indicator (fun _ ↦ (1 : ℝ))) μ.totalVariation :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hlt.ne)).integrable_indicator hV.measurableSet
    have hle : ∀ x, ‖g x‖ ≤ V.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ V <;>
        [simp [hx, hgnorm x]; simp [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgV h))]]
    calc ‖μ.integralC g‖ ≤ ∫ x, ‖g x‖ ∂μ.totalVariation :=
        μ.norm_integralC_le_integral_totalVariation g
      _ ≤ ∫ x, V.indicator (fun _ ↦ (1 : ℝ)) x ∂μ.totalVariation :=
        integral_mono g.integrable.norm hint hle
      _ = (μ.totalVariation V).toReal := by
        rw [show V.indicator (fun _ ↦ (1 : ℝ)) = V.indicator 1 from rfl,
          integral_indicator_one hV.measurableSet, Measure.real]
      _ ≤ C := (ENNReal.toReal_le_toReal hlt.ne ENNReal.coe_ne_top).mpr hμV
  · intro hbound; rw [hV.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKV ↦ iSup_le fun hK ↦ ?_
    obtain ⟨χ0, hχ1, hχ2, hχ3, hχ4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    let χ : C_c(G, ℝ) := ⟨χ0, hasCompactSupport_def.mpr hχ2⟩
    have hχnn : 0 ≤ χ := fun x ↦ (hχ4 x).1
    have hK_le : μ.totalVariation K ≤ ENNReal.ofReal (μ.totalVarFunctional χ) := by
      rw [RadonComplexMeasure.totalVariation_def]
      exact RealRMK.rieszMeasure_le_of_eq_one μ.totalVarFunctional hχnn hK hχ1
    refine hK_le.trans (ENNReal.ofReal_le_of_le_toReal ?_)
    rw [μ.totalVarFunctional_apply_of_nonneg hχnn]
    have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ χ x } :=
      ⟨⟨0, fun x ↦ by simpa using le_def.1 hχnn x⟩⟩
    refine ciSup_le fun ⟨g, hgχ⟩ ↦ ?_
    have hgV : tsupport (g : G → ℂ) ⊆ V := (closure_minimal (Function.support_subset_iff.mpr
      fun x hgx ↦ by
        by_contra hx0
        exact hgx (norm_le_zero_iff.mp ((hgχ x).trans_eq (image_eq_zero_of_notMem_tsupport hx0))))
      isClosed_closure).trans hχ3
    exact (Complex.re_le_norm (μ.integralC g)).trans (hbound g hgV fun x ↦ (hgχ x).trans (hχ4 x).2)

end TotalVariationMeasure

end BasicRadon

/-! ### 3. Vague topology -/

section VagueTopology

variable {G : Type*} [TopologicalSpace G]

instance RadonComplexMeasure.instTopologicalSpace : TopologicalSpace (RadonComplexMeasure G) :=
  TopologicalSpace.induced (fun μ f ↦ μ.toFun f) Pi.topologicalSpace

theorem RadonComplexMeasure.continuous_iff_vague {α : Type*} [TopologicalSpace α]
    (F : α → RadonComplexMeasure G) :
    Continuous F ↔ ∀ f : C_c(G, ℝ), Continuous fun a ↦ (F a).toFun f := by
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

private lemma continuous_eval_vague (f : C_c(G, ℝ)) :
    Continuous fun μ : RadonComplexMeasure G ↦ μ.toFun f :=
  (RadonComplexMeasure.continuous_iff_vague id).mp continuous_id f

theorem RadonComplexMeasure.tendsto_iff_vague {α : Type*} {l : Filter α}
    (F : α → RadonComplexMeasure G) (μ : RadonComplexMeasure G) :
    Tendsto F l (𝓝 μ) ↔ ∀ f : C_c(G, ℝ), Tendsto (fun a ↦ (F a).toFun f) l (𝓝 (μ.toFun f)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; rfl

theorem RadonComplexMeasure.continuous_integralC (g : C_c(G, ℂ)) :
    Continuous fun μ : RadonComplexMeasure G ↦ μ.integralC g :=
  (continuous_eval_vague (g.compLeft reProjMap)).add
    (continuous_const.mul (continuous_eval_vague (g.compLeft imProjMap)))

instance RadonComplexMeasure.instT2Space : T2Space (RadonComplexMeasure G) :=
  (Topology.IsEmbedding.mk (Topology.IsInducing.induced _) fun _ _ h ↦
    RadonComplexMeasure.ext (LinearMap.ext (congrFun h))).t2Space

instance RadonComplexMeasure.instContinuousAdd : ContinuousAdd (RadonComplexMeasure G) where
  continuous_add := (RadonComplexMeasure.continuous_iff_vague _).mpr fun f ↦ by
    simp only [RadonComplexMeasure.toFun_add]
    exact ((continuous_eval_vague f).comp continuous_fst).add
      ((continuous_eval_vague f).comp continuous_snd)

instance RadonComplexMeasure.instContinuousNeg : ContinuousNeg (RadonComplexMeasure G) where
  continuous_neg := (RadonComplexMeasure.continuous_iff_vague _).mpr fun f ↦ by
    simp only [RadonComplexMeasure.toFun_neg]; exact (continuous_eval_vague f).neg

instance RadonComplexMeasure.instContinuousSMulComplex :
    ContinuousSMul ℂ (RadonComplexMeasure G) where
  continuous_smul := (RadonComplexMeasure.continuous_iff_vague _).mpr fun f ↦ by
    simp only [RadonComplexMeasure.toFun_smul]
    exact continuous_fst.mul ((continuous_eval_vague f).comp continuous_snd)

end VagueTopology

/-! ### 4. Group translation action and convolution with `C_c(G, ℂ)` -/

section TranslationAndConvolution

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation of a compactly supported continuous map: `leftShiftCc t f s = f (t⁻¹ * s)`. -/
def leftShiftCc {E : Type*} [TopologicalSpace E] [Zero E] (t : G) (f : C_c(G, E)) :
    C_c(G, E) where
  toFun s := f (t⁻¹ * s)
  continuous_toFun := (map_continuous f).comp (continuous_const.mul continuous_id)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft t⁻¹)

@[simp, grind =] theorem leftShiftCc_apply {E : Type*} [TopologicalSpace E] [Zero E] (t : G)
    (f : C_c(G, E)) (s : G) : leftShiftCc t f s = f (t⁻¹ * s) := by dsimp [leftShiftCc]; rfl

@[simp] theorem leftShiftCc_zero {E : Type*} [TopologicalSpace E] [AddCommMonoid E] (t : G) :
    leftShiftCc t (0 : C_c(G, E)) = 0 := by ext s; simp

@[simp] theorem leftShiftCc_add {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] (t : G) (f g : C_c(G, E)) :
    leftShiftCc t (f + g) = leftShiftCc t f + leftShiftCc t g := by ext s; simp

@[simp] theorem leftShiftCc_sub {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] (t : G) (f g : C_c(G, E)) :
    leftShiftCc t (f - g) = leftShiftCc t f - leftShiftCc t g := by ext s; simp

@[simp] theorem leftShiftCc_smul {𝕜 E : Type*} [Semiring 𝕜] [TopologicalSpace E]
    [AddCommMonoid E] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] (t : G) (c : 𝕜) (f : C_c(G, E)) :
    leftShiftCc t (c • f) = c • leftShiftCc t f := by ext s; simp

@[simp] theorem leftShiftCc_one {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(G, E)) :
    leftShiftCc (1 : G) f = f := by ext s; simp

theorem leftShiftCc_mul {E : Type*} [TopologicalSpace E] [Zero E] (t₁ t₂ : G) (f : C_c(G, E)) :
    leftShiftCc (t₁ * t₂) f = leftShiftCc t₁ (leftShiftCc t₂ f) := by
  ext s; simp [mul_inv_rev, mul_assoc]

private lemma leftShiftCc_compLeft {E F : Type*} [TopologicalSpace E] [Zero E]
    [TopologicalSpace F] [Zero F] (φ : C(E, F)) {hφ : φ 0 = 0} (t : G) (f : C_c(G, E)) :
    (leftShiftCc t f).compLeft φ = leftShiftCc t (f.compLeft φ) := by
  ext s; simp [compLeft_apply hφ]

/-- Reflection of a compactly supported continuous function: `reflectCc f s = f s⁻¹`. -/
def reflectCc {E : Type*} [TopologicalSpace E] [Zero E] (f : C_c(G, E)) : C_c(G, E) where
  toFun s := f s⁻¹
  continuous_toFun := (map_continuous f).comp continuous_inv
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)

@[simp, grind =] theorem reflectCc_apply {E : Type*} [TopologicalSpace E] [Zero E]
    (f : C_c(G, E)) (s : G) : reflectCc f s = f s⁻¹ := by dsimp [reflectCc]; rfl

private lemma orderBounded_leftShift {Λ : C_c(G, ℝ) →ₗ[ℝ] ℝ}
    (hΛ : ∀ f : C_c(G, ℝ), BddAbove (Λ '' Icc 0 f))
    (t : G) (f : C_c(G, ℝ)) : BddAbove ((fun g ↦ Λ (leftShiftCc t g)) '' Icc 0 f) := by
  obtain ⟨M, hM⟩ := hΛ (leftShiftCc t f)
  exact ⟨M, by rintro _ ⟨g, hg, rfl⟩; exact hM ⟨leftShiftCc t g,
    ⟨fun x ↦ by simpa using hg.1 (t⁻¹ * x), fun x ↦ by simpa using hg.2 (t⁻¹ * x)⟩, rfl⟩⟩

instance RadonComplexMeasure.instSMulGroup : SMul G (RadonComplexMeasure G) where
  smul t μ :=
    { toFun := { toFun := fun f ↦ μ.toFun (leftShiftCc t f)
                 map_add' := fun _ _ ↦ by simp only [leftShiftCc_add, μ.toFun.map_add]
                 map_smul' := fun _ _ ↦ by
                   simp only [leftShiftCc_smul, μ.toFun.map_smul, RingHom.id_apply] }
      orderBounded_re := fun f ↦ by exact orderBounded_leftShift (Λ := μ.re) μ.orderBounded_re t f
      orderBounded_im := fun f ↦ by exact orderBounded_leftShift (Λ := μ.im) μ.orderBounded_im t f }

@[simp, grind =] theorem RadonComplexMeasure.smul_toFun (t : G) (μ : RadonComplexMeasure G)
    (f : C_c(G, ℝ)) : (t • μ).toFun f = μ.toFun (leftShiftCc t f) := by
  dsimp [HSMul.hSMul, SMul.smul]

instance RadonComplexMeasure.instMulActionGroup : MulAction G (RadonComplexMeasure G) where
  one_smul _ := by ext f; simp
  mul_smul t₁ t₂ _ := by ext f; simp [leftShiftCc_mul, mul_comm t₁ t₂]

theorem RadonComplexMeasure.smul_integralC (t : G) (μ : RadonComplexMeasure G) (g : C_c(G, ℂ)) :
    (t • μ).integralC g = μ.integralC (leftShiftCc t g) := by
  dsimp [RadonComplexMeasure.integralC]
  rw [RadonComplexMeasure.smul_toFun, RadonComplexMeasure.smul_toFun,
    leftShiftCc_compLeft reProjMap (hφ := Complex.zero_re),
    leftShiftCc_compLeft imProjMap (hφ := Complex.zero_im)]

@[simp] theorem RadonComplexMeasure.smul_dirac (t x : G) :
    t • RadonComplexMeasure.dirac x = RadonComplexMeasure.dirac (t⁻¹ * x) := by ext f; simp

instance RadonComplexMeasure.instContinuousConstSMulGroup :
    ContinuousConstSMul G (RadonComplexMeasure G) where
  continuous_const_smul t := (RadonComplexMeasure.continuous_iff_vague _).mpr fun f ↦ by
    simpa only [RadonComplexMeasure.smul_toFun] using continuous_eval_vague (leftShiftCc t f)

theorem RadonComplexMeasure.smul_totalVariation [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (t : G) (μ : RadonComplexMeasure G) :
    (t • μ).totalVariation = Measure.map (fun s ↦ t⁻¹ * s) μ.totalVariation := by
  let ρ : Measure G := Measure.map (fun s ↦ t⁻¹ * s) μ.totalVariation
  have _ : ρ.Regular := Measure.Regular.map (Homeomorph.mulLeft t⁻¹)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  rw [RadonComplexMeasure.integral_totalVariation]
  have hshift : ∀ p : C_c(G, ℝ), 0 ≤ p → (t • μ).totalVarFunctional p = ∫ x, p x ∂ρ := by
    intro p hp; have hpt : 0 ≤ leftShiftCc t p := fun x ↦ by simpa using le_def.1 hp (t⁻¹ * x)
    have hfun : (t • μ).totalVarFunctional p = μ.totalVarFunctional (leftShiftCc t p) := by
      rw [RadonComplexMeasure.totalVarFunctional_apply_of_nonneg _ hp,
        RadonComplexMeasure.totalVarFunctional_apply_of_nonneg _ hpt]
      have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ p x } :=
        ⟨⟨0, fun x ↦ by simpa using le_def.1 hp x⟩⟩
      have _ : Nonempty { g : C_c(G, ℂ) // ∀ x, ‖g x‖ ≤ leftShiftCc t p x } :=
        ⟨⟨0, fun x ↦ by simpa using le_def.1 hpt x⟩⟩
      refine le_antisymm (ciSup_le fun ⟨g, hg⟩ ↦ ?_) (ciSup_le fun ⟨g, hg⟩ ↦ ?_)
      · rw [RadonComplexMeasure.smul_integralC]
        exact le_ciSup (bddAbove_totalVar_of_nonneg μ hpt)
          ⟨leftShiftCc t g, fun x ↦ by simpa using hg (t⁻¹ * x)⟩
      · have hinv : leftShiftCc t (leftShiftCc t⁻¹ g) = g := by
          rw [← leftShiftCc_mul, mul_inv_cancel, leftShiftCc_one]
        simpa [RadonComplexMeasure.smul_integralC, hinv] using le_ciSup
          (bddAbove_totalVar_of_nonneg (t • μ) hp)
          ⟨leftShiftCc t⁻¹ g, fun x ↦ by simpa using hg (t * x)⟩
    rw [hfun, ← μ.integral_totalVariation (leftShiftCc t p)]
    exact (integral_map (continuous_const_mul t⁻¹).aemeasurable
      p.continuous.aestronglyMeasurable).symm
  rw [← nnrealPart_sub_nnrealPart_neg f, map_sub,
    hshift f.nnrealPart.toReal toReal_nonneg, hshift (-f).nnrealPart.toReal toReal_nonneg,
    ← integral_sub f.nnrealPart.toReal.integrable (-f).nnrealPart.toReal.integrable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [CompactlySupportedContinuousMap.sub_apply])

theorem RadonComplexMeasure.smul_totalVariation_apply [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (t : G) (μ : RadonComplexMeasure G) (s : Set G) :
    (t • μ).totalVariation s = μ.totalVariation ((t * ·) '' s) := by
  rw [RadonComplexMeasure.smul_totalVariation,
    show (fun s ↦ t⁻¹ * s) = ⇑(Homeomorph.mulLeft t⁻¹).toMeasurableEquiv from rfl,
    (Homeomorph.mulLeft t⁻¹).toMeasurableEquiv.map_apply s]
  congr 1; ext x; change t⁻¹ * x ∈ s ↔ x ∈ (t * ·) '' s
  exact ⟨fun hx ↦ ⟨t⁻¹ * x, hx, by simp⟩, fun ⟨u, hu, hux⟩ ↦ by subst hux; simpa using hu⟩

/-- Convolution of a complex Radon measure `μ` with `φ : C_c(G, ℂ)`:
`(μ * φ)(t) = ∫ s, φ (t * s⁻¹) dμ(s)`. -/
def measureConvolution (μ : RadonComplexMeasure G) (φ : C_c(G, ℂ)) (t : G) : ℂ :=
  μ.integralC (leftShiftCc t (reflectCc φ))

theorem measureConvolution_def (μ : RadonComplexMeasure G) (φ : C_c(G, ℂ)) (t : G) :
    measureConvolution μ φ t = μ.integralC (leftShiftCc t (reflectCc φ)) := by
  dsimp [measureConvolution]

@[simp, grind =] theorem measureConvolution_apply (μ : RadonComplexMeasure G) (φ : C_c(G, ℂ))
    (t : G) : measureConvolution μ φ t = μ.integralC (leftShiftCc t (reflectCc φ)) := by
  dsimp [measureConvolution]

/-- Evaluation at the identity `ν ↦ (ν * φ)(1) = ∫ φ (s⁻¹) dν(s)`. -/
def evalConv (φ : C_c(G, ℂ)) (μ : RadonComplexMeasure G) : ℂ := measureConvolution μ φ 1

theorem evalConv_def (φ : C_c(G, ℂ)) (μ : RadonComplexMeasure G) :
    evalConv φ μ = μ.integralC (reflectCc φ) := by dsimp [evalConv, measureConvolution]; simp

@[simp, grind =] theorem evalConv_smul (φ : C_c(G, ℂ)) (t : G) (μ : RadonComplexMeasure G) :
    evalConv φ (t • μ) = measureConvolution μ φ t := by
  rw [evalConv_def, RadonComplexMeasure.smul_integralC, measureConvolution_def]

theorem continuous_evalConv (φ : C_c(G, ℂ)) : Continuous (evalConv φ) := by
  simpa [funext (evalConv_def φ)] using RadonComplexMeasure.continuous_integralC (reflectCc φ)

end TranslationAndConvolution

/-! ### 5. Translation boundedness and vague compactness of `M_{C,U}` -/

section TranslationBounded

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The uniform translation variation bound `sup_{t ∈ G} |μ|(t * U)` of `μ` along `U`. -/
def translationBound (μ : RadonComplexMeasure G) (U : Set G) : ℝ≥0∞ :=
  ⨆ t : G, μ.totalVariation ((t * ·) '' U)

omit [IsTopologicalGroup G] in
theorem translationBound_def (μ : RadonComplexMeasure G) (U : Set G) :
    translationBound μ U = ⨆ t : G, μ.totalVariation ((t * ·) '' U) := by
  dsimp [translationBound]

@[simp]
theorem translationBound_smul (t : G) (μ : RadonComplexMeasure G) (U : Set G) :
    translationBound (t • μ) U = translationBound μ U := by
  rw [translationBound_def, translationBound_def]
  simp_rw [RadonComplexMeasure.smul_totalVariation_apply]
  have heq : ∀ r : G, (t * ·) '' ((r * ·) '' U) = ((t * r) * ·) '' U := fun r ↦ by
    ext x; simp only [mem_image]
    exact ⟨fun ⟨y, ⟨u, hu, hy⟩, hx⟩ ↦ ⟨u, hu, by rw [← hx, ← hy, mul_assoc]⟩,
      fun ⟨u, hu, hx⟩ ↦ ⟨r * u, ⟨u, hu, rfl⟩, by rw [← hx, mul_assoc]⟩⟩
  simp_rw [heq]
  exact le_antisymm
    (iSup_le fun r ↦ le_iSup (fun s : G ↦ μ.totalVariation ((s * ·) '' U)) (t * r))
    (iSup_le fun s ↦ le_iSup_of_le (t⁻¹ * s) (by simp [mul_inv_cancel_left]))

/-- A complex Radon measure `μ` is translation bounded if `μ * φ` is bounded for all
`φ : C_c(G, ℂ)`. -/
def IsTranslationBounded (μ : RadonComplexMeasure G) : Prop :=
  ∀ φ : C_c(G, ℂ), ∃ M : ℝ, ∀ t : G, ‖measureConvolution μ φ t‖ ≤ M

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem isTranslationBounded_def (μ : RadonComplexMeasure G) :
    IsTranslationBounded μ =
      (∀ φ : C_c(G, ℂ), ∃ M : ℝ, ∀ t : G, ‖measureConvolution μ φ t‖ ≤ M) := by
  dsimp [IsTranslationBounded]

omit [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_finset_translate_cover {U K : Set G} (hU : IsOpen U) (hUne : U.Nonempty)
    (hK : IsCompact K) : ∃ s : Finset G, K ⊆ ⋃ t ∈ s, (t * ·) '' U := by
  obtain ⟨u₀, hu₀⟩ := hUne
  exact hK.elim_finite_subcover (fun t : G ↦ (t * ·) '' U)
    (fun t ↦ (Homeomorph.mulLeft t).isOpenMap U hU) fun x _ ↦
      mem_iUnion.mpr ⟨x * u₀⁻¹, u₀, hu₀, by simp⟩

omit [IsTopologicalGroup G] in
private lemma totalVariation_le_of_cover {μ : RadonComplexMeasure G} {U K : Set G}
    {s : Finset G} (hs : K ⊆ ⋃ t ∈ s, (t * ·) '' U) {C : ℝ≥0}
    (hbd : translationBound μ U ≤ C) : μ.totalVariation K ≤ s.card * (C : ℝ≥0∞) := by
  refine (measure_mono hs).trans ((measure_biUnion_finset_le s _).trans ?_)
  refine (Finset.sum_le_sum fun t _ ↦ (le_iSup (fun r : G ↦
    μ.totalVariation ((r * ·) '' U)) t).trans hbd).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]

omit [IsTopologicalGroup G] in
private lemma norm_integralC_le_of_cover {μ : RadonComplexMeasure G} {U K : Set G}
    (hK : IsCompact K) {s : Finset G} (hs : K ⊆ ⋃ t ∈ s, (t * ·) '' U) {C : ℝ≥0}
    (hbd : translationBound μ U ≤ C) {g : C_c(G, ℂ)} (hg : tsupport (g : G → ℂ) ⊆ K) :
    ‖μ.integralC g‖ ≤ (s.card : ℝ) * C * ‖g.toBoundedContinuousFunction‖ := by
  have hμK := totalVariation_le_of_cover hs hbd
  have hlt : μ.totalVariation K < ⊤ :=
    hμK.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)
  let B : ℝ := ‖g.toBoundedContinuousFunction‖
  have hint : Integrable (K.indicator fun _ ↦ B) μ.totalVariation :=
    (integrableOn_const (C := B) (hs := hlt.ne)).integrable_indicator hK.isClosed.measurableSet
  have hle : ∀ x, ‖g x‖ ≤ K.indicator (fun _ ↦ B) x := fun x ↦ by
    by_cases hx : x ∈ K
    · simpa [hx, B] using g.toBoundedContinuousFunction.norm_coe_le_norm x
    · simp [hx, image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hg h))]
  calc ‖μ.integralC g‖ ≤ ∫ x, ‖g x‖ ∂μ.totalVariation :=
      μ.norm_integralC_le_integral_totalVariation g
    _ ≤ ∫ x, K.indicator (fun _ ↦ B) x ∂μ.totalVariation :=
      integral_mono g.integrable.norm hint hle
    _ = (μ.totalVariation K).toReal * B := by
      rw [integral_indicator hK.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real]
    _ ≤ ((s.card : ℝ) * C) * B := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal hlt.ne
        (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)).mpr hμK

omit [IsTopologicalGroup G] in
private lemma norm_toFun_le_of_cover_norm {μ : RadonComplexMeasure G} {U K : Set G}
    (hK : IsCompact K) {s : Finset G} (hs : K ⊆ ⋃ t ∈ s, (t * ·) '' U) {C : ℝ≥0}
    (hbd : translationBound μ U ≤ C) {f : C_c(G, ℝ)} (hf : tsupport (f : G → ℝ) ⊆ K) :
    ‖μ.toFun f‖ ≤ (s.card : ℝ) * C * ‖f.toBoundedContinuousFunction‖ := by
  have hsupp : tsupport (ofRealCc f : G → ℂ) ⊆ K :=
    (closure_minimal (Function.support_subset_iff.mpr fun x hx ↦ subset_closure fun hf0 ↦
      hx (by simp [ofRealCc_apply, hf0])) isClosed_closure).trans hf
  have hB : ‖(ofRealCc f).toBoundedContinuousFunction‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
      simpa [ofRealCc_apply] using f.toBoundedContinuousFunction.norm_coe_le_norm x
  rw [← μ.integralC_ofRealCc]
  exact (norm_integralC_le_of_cover hK hs hbd hsupp).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

private lemma isTranslationBounded_of_open_translationBound_lt_top {μ : RadonComplexMeasure G}
    {U : Set G} (hU : IsOpen U) (hUne : U.Nonempty) (hbd : translationBound μ U < ⊤) :
    IsTranslationBounded μ := by
  classical
  let C : ℝ≥0 := (translationBound μ U).toNNReal
  have hC : translationBound μ U ≤ C := by rw [ENNReal.coe_toNNReal hbd.ne]
  intro φ; obtain ⟨s, hs⟩ := exists_finset_translate_cover hU hUne (reflectCc φ).hasCompactSupport
  refine ⟨(s.card : ℝ) * C * ‖φ.toBoundedContinuousFunction‖, fun t ↦ ?_⟩
  let g := leftShiftCc t (reflectCc φ)
  have hsupp : tsupport (g : G → ℂ) ⊆ (t * ·) '' tsupport ((reflectCc φ) : G → ℂ) :=
    closure_minimal (Function.support_subset_iff.mpr fun x hx ↦
      ⟨t⁻¹ * x, subset_closure (by simpa [g] using hx), by simp⟩)
      ((Homeomorph.mulLeft t).isClosedMap _ isClosed_closure)
  have hcover : (t * ·) '' tsupport ((reflectCc φ) : G → ℂ) ⊆
      ⋃ r ∈ s.image (t * ·), (r * ·) '' U := by
    rintro _ ⟨y, hy, rfl⟩; obtain ⟨r, hrs, u, hu, rfl⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion₂.mpr ⟨t * r, Finset.mem_image_of_mem _ hrs, u, hu, by simp [mul_assoc]⟩
  have hgB : ‖g.toBoundedContinuousFunction‖ ≤ ‖φ.toBoundedContinuousFunction‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x ↦ by
      simpa [g] using φ.toBoundedContinuousFunction.norm_coe_le_norm (t⁻¹ * x)⁻¹
  have hcard : ((s.image (t * ·)).card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_image_le
  calc ‖measureConvolution μ φ t‖ = ‖μ.integralC g‖ := rfl
    _ ≤ ((s.image (t * ·)).card : ℝ) * C * ‖g.toBoundedContinuousFunction‖ :=
      norm_integralC_le_of_cover ((reflectCc φ).hasCompactSupport.image (continuous_const_mul t))
        hcover hC hsupp
    _ ≤ (s.card : ℝ) * C * ‖φ.toBoundedContinuousFunction‖ := by gcongr

private def vanishOutsideSubmodule (V K : Set G) : Submodule ℝ (K →ᵇ ℝ) where
  carrier := { f : K →ᵇ ℝ | ∀ x : K, (x : G) ∉ V → f x = 0 }
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := by simp
  smul_mem' _ _ ha x hx := by simp [ha x hx]

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [CommGroup G]
  [IsTopologicalGroup G] [T2Space G] in
private lemma isClosed_vanishOutsideSubmodule (V K : Set G) :
    IsClosed (vanishOutsideSubmodule V K : Set (K →ᵇ ℝ)) := by
  rw [show (vanishOutsideSubmodule V K : Set (K →ᵇ ℝ)) =
      ⋂ x : { x : K // (x : G) ∉ V }, { f : K →ᵇ ℝ | f x.1 = 0 } by
    ext f; simp [vanishOutsideSubmodule]]
  exact isClosed_iInter fun x ↦ isClosed_eq
    ((continuous_apply x.1).comp BoundedContinuousFunction.continuous_coe) continuous_const

omit [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [CommGroup G]
  [IsTopologicalGroup G] [T2Space G] in
private noncomputable def extendVanishCc {V K : Set G} (hV : IsOpen V) (hVK : V ⊆ K)
    (hK : IsCompact K) (f : vanishOutsideSubmodule V K) : C_c(G, ℝ) where
  toFun x := by classical exact if hx : x ∈ K then f.1 ⟨x, hx⟩ else 0
  continuous_toFun := by
    classical
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    by_cases hxK : x₀ ∈ K
    · by_cases hxV : x₀ ∈ V
      · have hsub : Continuous (fun z : V ↦ f.1 ⟨z.1, hVK z.2⟩) :=
          f.1.continuous.comp (Continuous.subtype_mk continuous_subtype_val fun z ↦ hVK z.2)
        exact (continuousOn_iff_continuous_domRestrict.mpr (hsub.congr fun z ↦ by
          simp [Set.domRestrict, hVK z.2])).continuousAt (hV.mem_nhds hxV)
      · have hf0 : f.1 ⟨x₀, hxK⟩ = 0 := f.2 ⟨x₀, hxK⟩ hxV
        rw [ContinuousAt, dite_eq_left hxK, hf0, Metric.tendsto_nhds]; intro ε hε
        have hsub : ∀ᶠ y : K in 𝓝 ⟨x₀, hxK⟩, dist (f.1 y) 0 < ε := Metric.tendsto_nhds.mp
          (by simpa [hf0] using (f.1.continuous.continuousAt (x := ⟨x₀, hxK⟩)).tendsto) ε hε
        rw [nhds_subtype, Filter.eventually_comap] at hsub
        filter_upwards [hsub] with x hx
        by_cases hx' : x ∈ K <;> [simpa [hx'] using hx ⟨x, hx'⟩ rfl; simpa [hx'] using hε]
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun x hx ↦ by
          dsimp only; split_ifs with hx' <;> [exact absurd hx' hx; rfl])
  hasCompactSupport' := by
    classical
    exact HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ by
      by_contra hxK; simp [hxK] at hx

private lemma tsupport_compLeft_subset {α E F : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [TopologicalSpace F] [Zero E] [Zero F] (φ : C(E, F)) (hφ : φ 0 = 0) (g : C_c(α, E)) :
    tsupport (g.compLeft φ : α → F) ⊆ tsupport (g : α → E) :=
  closure_minimal (Function.support_subset_iff.mpr fun x hx ↦ subset_closure fun hgx ↦
    hx (by simp [compLeft_apply hφ, hgx, hφ])) isClosed_closure

private lemma isTranslationBounded_implies_open_lt_top {μ : RadonComplexMeasure G}
    (hμ : IsTranslationBounded μ) :
    ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U) ∧ translationBound μ U < ⊤ := by
  classical
  obtain ⟨L, hL_comp, hL_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := interior L; have hV_open : IsOpen V := isOpen_interior
  have h1V : (1 : G) ∈ V := mem_interior_iff_mem_nhds.mpr hL_nhds
  let K : Set G := closure V
  have hK_comp : IsCompact K := hL_comp.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hL_comp.isClosed)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hVK : V ⊆ K := subset_closure
  let E := vanishOutsideSubmodule V K
  have : CompleteSpace E := (isClosed_vanishOutsideSubmodule V K).completeSpace_coe
  let extLin : E →ₗ[ℝ] C_c(G, ℝ) :=
    { toFun := extendVanishCc hV_open hVK hK_comp
      map_add' := fun _ _ ↦ by ext x; dsimp [extendVanishCc]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext x; dsimp [extendVanishCc]; split_ifs <;> simp }
  have hext_supp : ∀ e : E, tsupport (extLin e : G → ℝ) ⊆ K := fun _ ↦
    closure_minimal (Function.support_subset_iff.mpr fun x hx ↦ by
      by_contra hxK; exact hx (by dsimp [extLin, extendVanishCc]; simp [hxK])) hK_comp.isClosed
  let T : G → E →L[ℝ] ℂ := fun t ↦ by
    let Ct : ℝ := Classical.choose ((t • μ).exists_compact_bound hK_comp)
    have hCt := Classical.choose_spec ((t • μ).exists_compact_bound hK_comp)
    refine ((t • μ).toFun.comp extLin).mkContinuous Ct fun e ↦ ?_
    rcases eq_or_ne ‖e‖ 0 with hn | hn
    · rw [norm_eq_zero.mp hn, LinearMap.map_zero, norm_zero, norm_zero, mul_zero]
    · have hpos : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg e) (Ne.symm hn)
      have h1 : ∀ x, |(‖e‖⁻¹ • extLin e) x| ≤ 1 := fun x ↦ by
        rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
        dsimp [extLin, extendVanishCc]; split_ifs with hx
        exacts [(e.1.norm_coe_le_norm ⟨x, hx⟩ : ‖e.1 ⟨x, hx⟩‖ ≤ ‖e.1‖), by simp [norm_nonneg]]
      have hbd := hCt.2 _ ((tsupport_smul_cc _ _).trans (hext_supp e)) h1
      rw [LinearMap.map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_le_iff₀ hpos] at hbd
      exact hbd.trans_eq (mul_comm _ _)
  have hpoint : ∀ e : E, ∃ M : ℝ, ∀ t : G, ‖T t e‖ ≤ M := fun e ↦ by
    obtain ⟨M, hM⟩ := hμ (reflectCc (ofRealCc (extLin e)))
    refine ⟨M, fun t ↦ ?_⟩
    have heq : T t e = measureConvolution μ (reflectCc (ofRealCc (extLin e))) t := by
      change (t • μ).toFun (extLin e) = _
      rw [measureConvolution_def, RadonComplexMeasure.smul_toFun,
        ← RadonComplexMeasure.integralC_ofRealCc]; congr 1; ext s; simp
    rw [heq]; exact hM t
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus (g := T) hpoint
  obtain ⟨L', hL'_comp, h1L', hL'V⟩ := exists_compact_between isCompact_singleton hV_open
    (singleton_subset_iff.mpr h1V)
  let U : Set G := interior L'; have hU_open : IsOpen U := isOpen_interior
  refine ⟨U, hU_open, ⟨1, h1L' (mem_singleton 1)⟩, hL'_comp.of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset hL'_comp.isClosed), ?_⟩
  let C₀ : ℝ≥0 := (2 * max M₀ 0).toNNReal
  have hball : ∀ t : G, (t • μ).totalVariation U ≤ C₀ := fun t ↦ by
    rw [RadonComplexMeasure.totalVariation_measure_isOpen_le_iff _ hU_open]; intro g hgU hgnorm
    have hUV : U ⊆ V := interior_subset.trans hL'V
    have hmk : ∀ u : C_c(G, ℝ), tsupport (u : G → ℝ) ⊆ U → (∀ x, |u x| ≤ 1) →
        ‖(t • μ).toFun u‖ ≤ max M₀ 0 := fun u huU hunorm ↦ by
      let fK : K →ᵇ ℝ :=
        { toFun := fun x ↦ u x.1, continuous_toFun := u.continuous.comp continuous_subtype_val
          map_bounded' := ⟨2, fun x y ↦ by
            rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hunorm x.1, hunorm y.1])⟩ }
      let e : E := ⟨fK, fun x hxV ↦
        show u x.1 = 0 from image_eq_zero_of_notMem_tsupport fun hx ↦ hxV (hUV (huU hx))⟩
      have he_eq : extLin e = u := by
        ext x; dsimp [extLin, extendVanishCc, e, fK]; split_ifs with hx
        exacts [rfl, (image_eq_zero_of_notMem_tsupport fun h ↦ hx (hVK (hUV (huU h)))).symm]
      have he_norm : ‖e‖ ≤ 1 := (BoundedContinuousFunction.norm_le (α := K) (β := ℝ)
        zero_le_one).mpr fun x ↦ by simpa [e, fK, Real.norm_eq_abs] using hunorm x.1
      rw [show (t • μ).toFun u = T t e by rw [← he_eq]; rfl]
      exact ((T t).le_opNorm e).trans ((mul_le_mul ((hM₀ t).trans (le_max_left M₀ 0)) he_norm
        (norm_nonneg e) (le_max_right M₀ 0)).trans_eq (mul_one _))
    have hre := hmk (g.compLeft reProjMap)
      ((tsupport_compLeft_subset reProjMap Complex.zero_re g).trans hgU) fun x ↦ by
        simpa [reProjMap, compLeft_apply] using ((Complex.abs_re_le_norm (g x)).trans (hgnorm x))
    have him := hmk (g.compLeft imProjMap)
      ((tsupport_compLeft_subset imProjMap Complex.zero_im g).trans hgU) fun x ↦ by
        simpa [imProjMap, compLeft_apply] using ((Complex.abs_im_le_norm (g x)).trans (hgnorm x))
    dsimp [RadonComplexMeasure.integralC]
    calc ‖(t • μ).toFun (g.compLeft reProjMap) + Complex.I * (t • μ).toFun (g.compLeft imProjMap)‖
        ≤ ‖(t • μ).toFun (g.compLeft reProjMap)‖ +
          ‖Complex.I * (t • μ).toFun (g.compLeft imProjMap)‖ := norm_add_le _ _
      _ = ‖(t • μ).toFun (g.compLeft reProjMap)‖ + ‖(t • μ).toFun (g.compLeft imProjMap)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2 * max M₀ 0 := by linarith
      _ ≤ C₀ := by simp [C₀]
  exact (iSup_le fun t ↦ by
    rw [← RadonComplexMeasure.smul_totalVariation_apply]; exact hball t).trans_lt ENNReal.coe_lt_top

/-- Uniform linear bound on `‖(t • μ).toFun f‖` over all measures `μ` satisfying
`translationBound μ U ≤ C`, all `t : G`, and all `f : C_c(G, ℝ)` supported in a compact set `K`. -/
theorem RadonComplexMeasure.exists_bound_toFun_of_translationBound {U K : Set G} (hU : IsOpen U)
    (hUne : U.Nonempty) (hK : IsCompact K) (C : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (μ : RadonComplexMeasure G), translationBound μ U ≤ C →
      ∀ (t : G) (f : C_c(G, ℝ)), tsupport (f : G → ℝ) ⊆ K →
        ‖(t • μ).toFun f‖ ≤ M * ‖f.toBoundedContinuousFunction‖ := by
  obtain ⟨s, hs⟩ := exists_finset_translate_cover hU hUne hK
  refine ⟨(s.card : ℝ) * C, by positivity, fun μ hbd t f hf ↦ ?_⟩
  have hbd' : translationBound (t • μ) U ≤ C := (translationBound_smul t μ U).symm ▸ hbd
  exact norm_toFun_le_of_cover_norm hK hs hbd' hf

/-- A translation bounded complex Radon measure has finite uniform translation variation bound on
every compact set `K`. -/
theorem IsTranslationBounded.translationBound_lt_top_of_isCompact {μ : RadonComplexMeasure G}
    (hμ : IsTranslationBounded μ) {K : Set G} (hK : IsCompact K) :
    translationBound μ K < ⊤ := by
  classical
  obtain ⟨U, hU, hUne, _, hUbd⟩ := isTranslationBounded_implies_open_lt_top hμ
  let C : ℝ≥0 := (translationBound μ U).toNNReal
  have hC : translationBound μ U ≤ C := by rw [ENNReal.coe_toNNReal hUbd.ne]
  obtain ⟨s, hs⟩ := exists_finset_translate_cover hU hUne hK
  have hle : translationBound μ K ≤ (s.card : ℝ≥0∞) * C := by
    rw [translationBound_def]
    refine iSup_le fun t ↦ ?_
    have hcov : (t * ·) '' K ⊆ ⋃ r ∈ s.image (t * ·), (r * ·) '' U := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hrs, u, hu, rfl⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion₂.mpr ⟨t * r, Finset.mem_image_of_mem _ hrs, u, hu, by simp [mul_assoc]⟩
    have hcard : ((s.image (t * ·)).card : ℝ≥0∞) ≤ s.card := by
      exact_mod_cast Finset.card_image_le
    exact (totalVariation_le_of_cover hcov hC).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  exact hle.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.coe_lt_top)

/-- A translation bounded complex Radon measure has finite uniform translation variation bound on
every set with compact closure. -/
theorem IsTranslationBounded.translationBound_lt_top_of_isCompact_closure
    {μ : RadonComplexMeasure G} (hμ : IsTranslationBounded μ) {V : Set G}
    (hV : IsCompact (closure V)) : translationBound μ V < ⊤ := by
  have hle : translationBound μ V ≤ translationBound μ (closure V) := by
    rw [translationBound_def, translationBound_def]
    exact iSup_mono fun t ↦ measure_mono (image_mono subset_closure)
  exact hle.trans_lt (hμ.translationBound_lt_top_of_isCompact hV)

/-- A complex Radon measure is translation bounded if and only if its translation variation bound
is finite on some nonempty open set. -/
theorem isTranslationBounded_iff_exists_open_translationBound_lt_top (μ : RadonComplexMeasure G) :
    IsTranslationBounded μ ↔
      ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ translationBound μ U < ⊤ :=
  ⟨fun hμ ↦ let ⟨U, hU, hUne, _, hbd⟩ := isTranslationBounded_implies_open_lt_top hμ
    ⟨U, hU, hUne, hbd⟩,
   fun ⟨_, hU, hUne, hbd⟩ ↦ isTranslationBounded_of_open_translationBound_lt_top hU hUne hbd⟩

/-- A complex Radon measure is translation bounded if and only if its translation variation bound
is finite on every open set with compact closure. -/
theorem isTranslationBounded_iff_forall_open_isCompact_closure_translationBound_lt_top
    (μ : RadonComplexMeasure G) :
    IsTranslationBounded μ ↔
      ∀ U : Set G, IsOpen U → IsCompact (closure U) → translationBound μ U < ⊤ := by
  refine ⟨fun hμ _ _ hU ↦ hμ.translationBound_lt_top_of_isCompact_closure hU, fun h ↦ ?_⟩
  obtain ⟨L, hL_comp, hL_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hU_comp : IsCompact (closure (interior L)) :=
    hL_comp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL_comp.isClosed)
  exact isTranslationBounded_of_open_translationBound_lt_top isOpen_interior
    ⟨1, mem_interior_iff_mem_nhds.mpr hL_nhds⟩ (h (interior L) isOpen_interior hU_comp)

end TranslationBounded

end MeasureTheory
