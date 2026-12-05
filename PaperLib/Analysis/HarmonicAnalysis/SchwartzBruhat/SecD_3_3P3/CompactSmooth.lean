/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.RapidDecaySeq
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Analysis.LocallyConvex.ContinuousOfBounded
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.ContinuousInv

/-!
# Bruhat Smooth Functions `CompactSmoothSub K Γ`

Fourier synthesis `fourierSynth`, character orthogonality against any Borel probability Haar
measure, injectivity of Fourier synthesis, the Fréchet space `CompactSmoothSub K Γ`
($C^\infty_\Gamma(K)$), the inverted Fourier isomorphism `compactInvFourierCLE`, point
evaluation, supremum bounds, left translation `CompactSmoothSub.leftTranslateCLM`, and
functorial inclusion `CompactSmoothSub.monoCLM`.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.fourierSynth`,
  `HarmonicAnalysis.SchwartzBruhat.integral_fourierSynth_mul_char`,
  `HarmonicAnalysis.SchwartzBruhat.injective_fourierSynth`.
* `HarmonicAnalysis.SchwartzBruhat.CompactSmoothSub`,
  `CompactSmoothSub.seminorm`, `CompactSmoothSub.withSeminorms`,
  `CompactSmoothSub.instIsFrechetSpace`, `CompactSmoothSub.evalCLM`,
  `CompactSmoothSub.supNorm_le_seminorm`, `CompactSmoothSub.leftTranslateCLM`,
  `CompactSmoothSub.monoCLM`.
* `HarmonicAnalysis.SchwartzBruhat.compactInvFourierCLE`,
  `compactInvFourierCLE_apply_eq_integral`, `integral_mul_char_eq_zero_of_notMem`.

## Source correspondence

Self-contained spectral smooth-function stage infrastructure for Bruhat's Schwartz–Bruhat spaces
on compact abelian groups.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators NNReal Pointwise Real Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Bruhat smooth functions `CompactSmoothSub K Γ` -/

section CompactSmooth

variable (K : Type*) [CommGroup K] [TopologicalSpace K]
variable (Γ : Subgroup (PontryaginDual K)) [Group.FG Γ]

/-- **Fourier synthesis** of `a : RapidDecaySeq Γ` on a compact Hausdorff abelian group `K`. -/
def fourierSynth (a : RapidDecaySeq Γ) (x : K) : ℂ := ∑' γ : Γ, a γ * star (γ.1 x : ℂ)

theorem fourierSynth_def (a : RapidDecaySeq Γ) (x : K) :
    fourierSynth K Γ a x = ∑' γ : Γ, a γ * star (γ.1 x : ℂ) := rfl

private lemma summable_fourierSynth_term (a : RapidDecaySeq Γ) (x : K) :
    Summable (fun γ : Γ ↦ a γ * star (γ.1 x : ℂ)) :=
  Summable.of_norm (a.summable_norm.congr fun γ ↦ by
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one])

/-- Uniform pointwise bound `‖fourierSynth K Γ a x‖ ≤ ∑' γ : Γ, ‖a γ‖`. -/
theorem norm_fourierSynth_le (a : RapidDecaySeq Γ) (x : K) :
    ‖fourierSynth K Γ a x‖ ≤ ∑' γ : Γ, ‖a γ‖ :=
  (norm_tsum_le_tsum_norm (a.summable_norm.congr fun γ ↦ by
    rw [norm_mul, norm_star, Circle.norm_coe, mul_one])).trans_eq <|
    tsum_congr fun γ ↦ by rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

/-- Fourier synthesis produces a continuous function on `K`. -/
theorem continuous_fourierSynth (a : RapidDecaySeq Γ) : Continuous (fourierSynth K Γ a) :=
  continuous_tsum (u := fun γ : Γ ↦ ‖a γ‖)
    (fun γ ↦ continuous_const.mul (continuous_star.comp
      ((continuous_induced_dom (f := ((↑) : Circle → ℂ))).comp (map_continuous γ.1))))
    a.summable_norm fun γ x ↦ by rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

@[simp] theorem fourierSynth_zero (x : K) : fourierSynth K Γ 0 x = 0 := by simp [fourierSynth]

theorem fourierSynth_add (a b : RapidDecaySeq Γ) (x : K) :
    fourierSynth K Γ (a + b) x = fourierSynth K Γ a x + fourierSynth K Γ b x := by
  simp only [fourierSynth, RapidDecaySeq.add_apply, add_mul]
  exact (summable_fourierSynth_term K Γ a x).tsum_add (summable_fourierSynth_term K Γ b x)

theorem fourierSynth_smul (z : ℂ) (a : RapidDecaySeq Γ) (x : K) :
    fourierSynth K Γ (z • a) x = z * fourierSynth K Γ a x := by
  simp only [fourierSynth, RapidDecaySeq.smul_apply, smul_eq_mul, mul_assoc]; exact tsum_mul_left

variable [IsTopologicalGroup K]

/-- Orthogonality of `ψ : PontryaginDual K` against any Borel probability Haar measure `μ`. -/
theorem integral_pontryaginDual_eq_ite [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (ψ : PontryaginDual K) :
    ∫ x : K, (ψ x : ℂ) ∂μ = by classical exact if ψ = 1 then 1 else 0 := by
  classical
  by_cases hψ : ψ = 1
  · subst hψ
    simp only [ite_true, PontryaginDual.one_apply, Circle.coe_one, integral_const,
      probReal_univ, one_smul]
  · simp only [hψ, ite_false]
    have hex : ∃ y : K, (ψ y : ℂ) ≠ 1 := by
      by_contra hall; push Not at hall
      exact hψ (PontryaginDual.ext fun y ↦ Circle.ext (hall y))
    obtain ⟨y, hy⟩ := hex
    have hshift : (∫ x : K, (ψ x : ℂ) ∂μ) = (ψ y : ℂ) * ∫ x : K, (ψ x : ℂ) ∂μ := by
      calc (∫ x : K, (ψ x : ℂ) ∂μ)
          = ∫ x : K, (ψ (y * x) : ℂ) ∂μ := (integral_mul_left_eq_self _ y).symm
        _ = ∫ x : K, (ψ y : ℂ) * (ψ x : ℂ) ∂μ := by
            congr 1; funext x; rw [map_mul, Circle.coe_mul]
        _ = (ψ y : ℂ) * ∫ x : K, (ψ x : ℂ) ∂μ := integral_const_mul _ _
    exact (mul_eq_zero.mp (by linear_combination -hshift :
      ((ψ y : ℂ) - 1) * ∫ x : K, (ψ x : ℂ) ∂μ = 0)).resolve_left (sub_ne_zero.mpr hy)

variable [CompactSpace K]

/-- **Character orthogonality for Fourier synthesis** under any Borel probability Haar measure. -/
theorem integral_fourierSynth_mul_char [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (a : RapidDecaySeq Γ) (χ : PontryaginDual K) :
    ∫ x : K, fourierSynth K Γ a x * (χ x : ℂ) ∂μ =
      by classical exact if hχ : χ ∈ Γ then a ⟨χ, hχ⟩ else 0 := by
  classical
  have _ : Countable Γ := countable_of_fg Γ
  have hmul : (fun x : K ↦ fourierSynth K Γ a x * (χ x : ℂ)) =
      fun x : K ↦ ∑' γ : Γ, a γ * (star (γ.1 x : ℂ) * (χ x : ℂ)) :=
    funext fun x ↦ by rw [fourierSynth, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  rw [hmul]
  have hf_int (γ : Γ) : Integrable (fun x : K ↦ a γ * (star (γ.1 x : ℂ) * (χ x : ℂ))) μ :=
    (continuous_const.mul ((continuous_star.comp
      ((continuous_induced_dom (f := ((↑) : Circle → ℂ))).comp (map_continuous γ.1))).mul
      ((continuous_induced_dom (f := ((↑) : Circle → ℂ))).comp (map_continuous χ))))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hnorm_sum : Summable fun γ : Γ ↦ ∫ x : K, ‖a γ * (star (γ.1 x : ℂ) * (χ x : ℂ))‖ ∂μ :=
    a.summable_norm.congr fun γ ↦ by
      have hc : (fun x : K ↦ ‖a γ * (star (γ.1 x : ℂ) * (χ x : ℂ))‖) = fun _ ↦ ‖a γ‖ :=
        funext fun x ↦ by
          rw [norm_mul, norm_mul, norm_star, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
      rw [hc, integral_const, probReal_univ, one_smul]
  rw [← integral_tsum_of_summable_integral_norm hf_int hnorm_sum]
  have hterm (γ : Γ) :
      ∫ x : K, a γ * (star (γ.1 x : ℂ) * (χ x : ℂ)) ∂μ = if γ.1 = χ then a γ else 0 := by
    rw [integral_const_mul]
    have hchar : (fun x : K ↦ star (γ.1 x : ℂ) * (χ x : ℂ)) = fun x : K ↦ ((γ.1⁻¹ * χ) x : ℂ) :=
      funext fun x ↦ by
        change (starRingEnd ℂ) (γ.1 x : ℂ) * (χ x : ℂ) = (((γ.1 x)⁻¹ * χ x : Circle) : ℂ)
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj]
    rw [hchar, integral_pontryaginDual_eq_ite K μ (γ.1⁻¹ * χ)]
    by_cases h : γ.1 = χ
    · simp [h]
    · simp [h, show γ.1⁻¹ * χ ≠ 1 from fun heq ↦ h (inv_mul_eq_one.mp heq)]
  simp_rw [hterm]
  by_cases hχ : χ ∈ Γ
  · simp only [hχ, dite_true]
    rw [tsum_eq_single (⟨χ, hχ⟩ : Γ)]
    · simp
    · intro γ hγ; simp [show γ.1 ≠ χ from fun h ↦ hγ (Subtype.ext h)]
  · simp only [hχ, dite_false]
    rw [tsum_congr fun γ : Γ ↦ show (if γ.1 = χ then a γ else 0) = 0 by
      simp [show γ.1 ≠ χ from fun h ↦ hχ (h ▸ γ.2)], tsum_zero]

/-- Fourier synthesis `fourierSynth K Γ` is injective on `RapidDecaySeq Γ`. -/
theorem injective_fourierSynth : Function.Injective (fourierSynth K Γ) := by
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts K :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩
  let μ : Measure K := Measure.haarMeasure K₀
  have _ : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  intro a b hab
  refine DFunLike.ext _ _ fun γ ↦ ?_
  have ha := integral_fourierSynth_mul_char K Γ μ a γ.1
  have hb := integral_fourierSynth_mul_char K Γ μ b γ.1
  have hfun : (fun x : K ↦ fourierSynth K Γ a x * (γ.1 x : ℂ)) =
      fun x : K ↦ fourierSynth K Γ b x * (γ.1 x : ℂ) := funext fun x ↦ by rw [congrFun hab x]
  rw [hfun] at ha
  classical simpa [γ.2] using ha.symm.trans hb

/-- The **Bruhat space of $\Gamma$-smooth functions** $C^\infty_\Gamma(K)$ on a compact Hausdorff
abelian group `K` relative to a finitely generated dual subgroup `Γ ≤ PontryaginDual K`. -/
@[ext]
structure CompactSmoothSub where
  /-- The underlying function `K → ℂ`. -/
  toFun : K → ℂ
  /-- Spectral representation as a rapidly decreasing Fourier series on `Γ`. -/
  exists_coeff : ∃ a : RapidDecaySeq Γ, ∀ x : K, toFun x = fourierSynth K Γ a x

end CompactSmooth

namespace CompactSmoothSub

variable {K : Type*} [CommGroup K] [TopologicalSpace K]
variable {Γ : Subgroup (PontryaginDual K)} [Group.FG Γ]

instance instFunLike : FunLike (CompactSmoothSub K Γ) K ℂ where
  coe := CompactSmoothSub.toFun; coe_injective := fun _ _ h ↦ CompactSmoothSub.ext h

@[simp] theorem coe_mk (f : K → ℂ)
    (hf : ∃ a : RapidDecaySeq Γ, ∀ x : K, f x = fourierSynth K Γ a x) :
    ⇑(CompactSmoothSub.mk f hf : CompactSmoothSub K Γ) = f := rfl

/-- The unique rapidly decreasing coefficient sequence of `h : CompactSmoothSub K Γ`. -/
def coeff (h : CompactSmoothSub K Γ) : RapidDecaySeq Γ := h.exists_coeff.choose

theorem fourierSynth_coeff (h : CompactSmoothSub K Γ) (x : K) :
    fourierSynth K Γ h.coeff x = h x := (h.exists_coeff.choose_spec x).symm

theorem continuous (h : CompactSmoothSub K Γ) : Continuous h :=
  (continuous_fourierSynth K Γ h.coeff).congr (fourierSynth_coeff h)

/-- Constructor from a rapidly decreasing coefficient sequence `a : RapidDecaySeq Γ`. -/
def ofCoeff (a : RapidDecaySeq Γ) : CompactSmoothSub K Γ := ⟨fourierSynth K Γ a, ⟨a, fun _ ↦ rfl⟩⟩

@[simp] theorem ofCoeff_apply (a : RapidDecaySeq Γ) (x : K) :
    ofCoeff (K := K) (Γ := Γ) a x = fourierSynth K Γ a x := rfl

@[simp] theorem ofCoeff_coeff (h : CompactSmoothSub K Γ) : ofCoeff h.coeff = h :=
  DFunLike.ext _ _ (fourierSynth_coeff h)

instance instZero : Zero (CompactSmoothSub K Γ) where zero := ⟨0, ⟨0, fun _ ↦ by simp⟩⟩

instance instAdd : Add (CompactSmoothSub K Γ) where
  add f g := ⟨f + g, ⟨f.coeff + g.coeff, fun _ ↦ by
    simp only [Pi.add_apply, fourierSynth_add, fourierSynth_coeff]⟩⟩

instance instNeg : Neg (CompactSmoothSub K Γ) where
  neg f := ⟨-f, ⟨-f.coeff, fun x ↦ by
    have hneg : (-f.coeff : RapidDecaySeq Γ) = (-1 : ℂ) • f.coeff := by ext _; simp
    rw [Pi.neg_apply, hneg, fourierSynth_smul, fourierSynth_coeff]; ring⟩⟩

instance instSub : Sub (CompactSmoothSub K Γ) where
  sub f g := ⟨f - g, ⟨f.coeff - g.coeff, fun x ↦ by
    have hsub : (f.coeff - g.coeff : RapidDecaySeq Γ) = f.coeff + (-1 : ℂ) • g.coeff := by
      ext _; simp [sub_eq_add_neg]
    rw [Pi.sub_apply, hsub, fourierSynth_add, fourierSynth_smul, fourierSynth_coeff,
      fourierSynth_coeff]; ring⟩⟩

instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (CompactSmoothSub K Γ) where
  smul r f := ⟨fun x ↦ r • f x, ⟨r • f.coeff, fun x ↦ by
    have hsm : (r • f.coeff : RapidDecaySeq Γ) = (r • (1 : ℂ)) • f.coeff := by ext _; simp
    rw [hsm, fourierSynth_smul, fourierSynth_coeff, smul_mul_assoc, one_mul]⟩⟩

instance instSMulInt : SMul ℤ (CompactSmoothSub K Γ) where
  smul n f := ⟨fun x ↦ n • f x, ⟨n • f.coeff, fun x ↦ by
    have hsm : (n • f.coeff : RapidDecaySeq Γ) = (n : ℂ) • f.coeff := by
      ext _; change n • f.coeff _ = (n : ℂ) * f.coeff _; exact zsmul_eq_mul _ _
    rw [hsm, fourierSynth_smul, fourierSynth_coeff, zsmul_eq_mul]⟩⟩

@[simp] theorem zero_apply (x : K) : (0 : CompactSmoothSub K Γ) x = 0 := rfl

@[simp] theorem add_apply (f g : CompactSmoothSub K Γ) (x : K) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : CompactSmoothSub K Γ) (x : K) : (-f) x = -(f x) := rfl

@[simp] theorem sub_apply (f g : CompactSmoothSub K Γ) (x : K) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (f : CompactSmoothSub K Γ) (x : K) : (r • f) x = r • f x := rfl

instance instAddCommGroup : AddCommGroup (CompactSmoothSub K Γ) :=
  Function.Injective.addCommGroup (fun f : CompactSmoothSub K Γ ↦ (f : K → ℂ))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (CompactSmoothSub K Γ) :=
  Function.Injective.module R
    { toFun := fun f : CompactSmoothSub K Γ ↦ (f : K → ℂ),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl } DFunLike.coe_injective (fun _ _ ↦ rfl)

instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ (CompactSmoothSub K Γ) where
  smul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [smul_assoc]

variable [IsTopologicalGroup K] [CompactSpace K]

theorem coeff_eq_of_eq_fourierSynth {h : CompactSmoothSub K Γ} {a : RapidDecaySeq Γ}
    (ha : ∀ x : K, h x = fourierSynth K Γ a x) : h.coeff = a :=
  injective_fourierSynth K Γ (funext fun x ↦ (fourierSynth_coeff h x).trans (ha x))

@[simp] theorem coeff_ofCoeff (a : RapidDecaySeq Γ) :
    (ofCoeff (K := K) (Γ := Γ) a).coeff = a := coeff_eq_of_eq_fourierSynth fun _ ↦ rfl

/-- The `ℂ`-linear equivalence `CompactSmoothSub K Γ ≃ₗ[ℂ] RapidDecaySeq Γ`. -/
def coeffLinearEquiv : CompactSmoothSub K Γ ≃ₗ[ℂ] RapidDecaySeq Γ where
  toFun := coeff; invFun := ofCoeff; left_inv := ofCoeff_coeff; right_inv := coeff_ofCoeff
  map_add' f g := coeff_eq_of_eq_fourierSynth fun _ ↦ by
    simp only [add_apply, fourierSynth_add, fourierSynth_coeff]
  map_smul' z f := coeff_eq_of_eq_fourierSynth fun _ ↦ by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply, fourierSynth_smul, fourierSynth_coeff]

/-- Spectral seminorms on `CompactSmoothSub K Γ`, transported from `RapidDecaySeq.seminorm`. -/
def seminorm (k : ℕ) : Seminorm ℂ (CompactSmoothSub K Γ) :=
  (RapidDecaySeq.seminorm k).comp coeffLinearEquiv.toLinearMap

@[simp] theorem seminorm_apply (k : ℕ) (h : CompactSmoothSub K Γ) :
    seminorm k h = RapidDecaySeq.seminorm k h.coeff := rfl

instance instUniformSpace : UniformSpace (CompactSmoothSub K Γ) :=
  UniformSpace.comap coeff inferInstance

instance instIsUniformAddGroup : IsUniformAddGroup (CompactSmoothSub K Γ) :=
  IsUniformAddGroup.comap coeffLinearEquiv.toAddMonoidHom

private def coeffUniformEquiv : CompactSmoothSub K Γ ≃ᵤ RapidDecaySeq Γ where
  toEquiv := coeffLinearEquiv.toEquiv
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' <| by
    have hid : coeff ∘ (ofCoeff (K := K) (Γ := Γ)) = id := funext coeff_ofCoeff
    change UniformContinuous (coeff ∘ ofCoeff (K := K) (Γ := Γ))
    rw [hid]; exact uniformContinuous_id

theorem withSeminorms : WithSeminorms (seminorm (K := K) (Γ := Γ)) :=
  coeffLinearEquiv.toLinearMap.withSeminorms_induced RapidDecaySeq.withSeminorms

instance instContinuousSMulComplex : ContinuousSMul ℂ (CompactSmoothSub K Γ) :=
  withSeminorms.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (CompactSmoothSub K Γ) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (CompactSmoothSub K Γ) :=
  withSeminorms.toLocallyConvexSpace

open scoped ComplexOrder in
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (CompactSmoothSub K Γ) :=
  LocallyConvexSpace.of_real

instance instT2Space : T2Space (CompactSmoothSub K Γ) :=
  (coeffUniformEquiv (K := K) (Γ := Γ)).isUniformEmbedding.isEmbedding.t2Space

instance instCompleteSpace : CompleteSpace (CompactSmoothSub K Γ) :=
  (coeffUniformEquiv (K := K) (Γ := Γ)).completeSpace_iff.mpr inferInstance

instance instIsFrechetSpace : IsFrechetSpace ℂ (CompactSmoothSub K Γ) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

end CompactSmoothSub

section CompactInvFourier

variable (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable (Γ : Subgroup (PontryaginDual K)) [Group.FG Γ]

/-- **Inverted Fourier isomorphism** `CompactSmoothSub K Γ ≃L[ℂ] RapidDecaySeq Γ`. -/
def compactInvFourierCLE : CompactSmoothSub K Γ ≃L[ℂ] RapidDecaySeq Γ where
  toLinearEquiv := CompactSmoothSub.coeffLinearEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <| by
    have hid : CompactSmoothSub.coeff ∘ (CompactSmoothSub.ofCoeff (K := K) (Γ := Γ)) = id :=
      funext CompactSmoothSub.coeff_ofCoeff
    change Continuous (CompactSmoothSub.coeff ∘ CompactSmoothSub.ofCoeff (K := K) (Γ := Γ))
    rw [hid]; exact continuous_id

@[simp] theorem compactInvFourierCLE_apply (h : CompactSmoothSub K Γ) :
    compactInvFourierCLE K Γ h = h.coeff := rfl

@[simp] theorem compactInvFourierCLE_symm_apply (a : RapidDecaySeq Γ) :
    (compactInvFourierCLE K Γ).symm a = CompactSmoothSub.ofCoeff a := rfl

/-- Under any Borel probability Haar measure `μ` on `K`, `(compactInvFourierCLE K Γ h) γ` equals
the Fourier integral `∫ x, h x * (γ.1 x : ℂ) ∂μ`. -/
theorem compactInvFourierCLE_apply_eq_integral [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (h : CompactSmoothSub K Γ) (γ : Γ) :
    (compactInvFourierCLE K Γ h) γ = ∫ x : K, h x * (γ.1 x : ℂ) ∂μ := by
  have heq : (fun x : K ↦ h x * (γ.1 x : ℂ)) =
      fun x : K ↦ fourierSynth K Γ h.coeff x * (γ.1 x : ℂ) :=
    funext fun x ↦ by rw [h.fourierSynth_coeff]
  rw [heq, integral_fourierSynth_mul_char K Γ μ h.coeff γ.1]
  classical simp [γ.2]

/-- Every character `χ ∉ Γ` is orthogonal to every `h : CompactSmoothSub K Γ`. -/
theorem integral_mul_char_eq_zero_of_notMem [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (h : CompactSmoothSub K Γ) {χ : PontryaginDual K} (hχ : χ ∉ Γ) :
    ∫ x : K, h x * (χ x : ℂ) ∂μ = 0 := by
  have heq : (fun x : K ↦ h x * (χ x : ℂ)) =
      fun x : K ↦ fourierSynth K Γ h.coeff x * (χ x : ℂ) :=
    funext fun x ↦ by rw [h.fourierSynth_coeff]
  rw [heq, integral_fourierSynth_mul_char K Γ μ h.coeff χ]
  classical simp [hχ]

/-- Supremum bound: `∃ d C, 0 ≤ C ∧ ∀ h x, ‖h x‖ ≤ C * CompactSmoothSub.seminorm d h`. -/
theorem CompactSmoothSub.supNorm_le_seminorm :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (h : CompactSmoothSub K Γ) (x : K), ‖h x‖ ≤ C * CompactSmoothSub.seminorm d h := by
  obtain ⟨d, C, hC0, hC⟩ := RapidDecaySeq.exists_tsum_norm_le_seminorm Γ
  refine ⟨d, C, hC0, fun h x ↦ ?_⟩
  rw [← h.fourierSynth_coeff x]
  exact (norm_fourierSynth_le K Γ h.coeff x).trans (hC h.coeff).2

end CompactInvFourier

namespace CompactSmoothSub

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable {Γ : Subgroup (PontryaginDual K)} [Group.FG Γ]

/-- Point evaluation `h ↦ h x` as a continuous linear functional `CompactSmoothSub K Γ →L[ℂ] ℂ`. -/
def evalCLM (x : K) : CompactSmoothSub K Γ →L[ℂ] ℂ :=
  let hS := supNorm_le_seminorm K Γ
  let f : CompactSmoothSub K Γ →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ h x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := withSeminorms.continuous_normedSpace_rng ℂ f
      ⟨{hS.choose}, hS.choose_spec.choose.toNNReal, fun h ↦ by
        simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
          FunLike.coe_smul, NNReal.smul_def, Real.coe_toNNReal _ hS.choose_spec.choose_spec.1,
          f, LinearMap.coe_mk, AddHom.coe_mk]
        exact hS.choose_spec.choose_spec.2 h x⟩ }

@[simp] theorem evalCLM_apply (x : K) (h : CompactSmoothSub K Γ) : evalCLM x h = h x := rfl

/-- **Left translation** `(leftTranslateCLM k₀ h) x = h (k₀⁻¹ * x)` on `CompactSmoothSub K Γ`. -/
def leftTranslateCLM (k₀ : K) : CompactSmoothSub K Γ →L[ℂ] CompactSmoothSub K Γ :=
  let modSeq : RapidDecaySeq Γ →L[ℂ] RapidDecaySeq Γ :=
    let f : RapidDecaySeq Γ →ₗ[ℂ] RapidDecaySeq Γ :=
      { toFun := fun a ↦
          ⟨fun γ ↦ (γ.1 k₀ : ℂ) * a γ, fun k ↦ ⟨RapidDecaySeq.seminorm k a, fun γ ↦ by
            rw [norm_mul, Circle.norm_coe, one_mul]
            exact RapidDecaySeq.weight_mul_norm_le_seminorm k a γ⟩⟩
        map_add' := fun a b ↦ DFunLike.ext _ _ fun γ ↦ by
          change (γ.1 k₀ : ℂ) * (a γ + b γ) = (γ.1 k₀ : ℂ) * a γ + (γ.1 k₀ : ℂ) * b γ; ring
        map_smul' := fun z a ↦ DFunLike.ext _ _ fun γ ↦ by
          change (γ.1 k₀ : ℂ) * (z * a γ) = z * ((γ.1 k₀ : ℂ) * a γ); ring }
    { __ := f
      cont := WithSeminorms.continuous_of_isBounded RapidDecaySeq.withSeminorms
        RapidDecaySeq.withSeminorms f fun k ↦ ⟨{k}, 1, fun a ↦ by
          simp only [Seminorm.comp_apply, Finset.sup_singleton, one_smul]
          refine (RapidDecaySeq.seminorm_le_iff k (f a)).mpr fun γ ↦ ?_
          change (1 + (fgWordLen Γ γ : ℝ)) ^ k * ‖(γ.1 k₀ : ℂ) * a γ‖ ≤ RapidDecaySeq.seminorm k a
          rw [norm_mul, Circle.norm_coe, one_mul]
          exact RapidDecaySeq.weight_mul_norm_le_seminorm k a γ⟩ }
  ((compactInvFourierCLE K Γ).symm.toContinuousLinearMap.comp modSeq).comp
    (compactInvFourierCLE K Γ).toContinuousLinearMap

@[simp] theorem leftTranslateCLM_apply (k₀ : K) (h : CompactSmoothSub K Γ) (x : K) :
    leftTranslateCLM k₀ h x = h (k₀⁻¹ * x) := by
  rw [← h.fourierSynth_coeff (k₀⁻¹ * x)]
  change fourierSynth K Γ _ x = fourierSynth K Γ h.coeff (k₀⁻¹ * x)
  unfold fourierSynth
  refine tsum_congr fun γ ↦ ?_
  have hchar : (γ.1 k₀ : ℂ) * star (γ.1 x : ℂ) = star (γ.1 (k₀⁻¹ * x) : ℂ) := by
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def,
      map_mul, Complex.conj_conj]
  change ((γ.1 k₀ : ℂ) * h.coeff γ) * star (γ.1 x : ℂ) = h.coeff γ * star (γ.1 (k₀⁻¹ * x) : ℂ)
  rw [← hchar]; ring

@[simp] theorem leftTranslateCLM_coeff (k₀ : K) (h : CompactSmoothSub K Γ) (γ : Γ) :
    (leftTranslateCLM k₀ h).coeff γ = (γ.1 k₀ : ℂ) * h.coeff γ := by
  simp [leftTranslateCLM]

theorem compactInvFourierCLE_leftTranslateCLM (k₀ : K) (h : CompactSmoothSub K Γ) (γ : Γ) :
    compactInvFourierCLE K Γ (leftTranslateCLM k₀ h) γ =
      (γ.1 k₀ : ℂ) * compactInvFourierCLE K Γ h γ := by simp [leftTranslateCLM]

/-- **Functorial inclusion** `CompactSmoothSub K Γ₁ →L[ℂ] CompactSmoothSub K Γ₂` for `Γ₁ ≤ Γ₂`. -/
def monoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) :
    CompactSmoothSub K Γ₁ →L[ℂ] CompactSmoothSub K Γ₂ :=
  ((compactInvFourierCLE K Γ₂).symm.toContinuousLinearMap.comp
    (RapidDecaySeq.extendByZeroCLM h)).comp (compactInvFourierCLE K Γ₁).toContinuousLinearMap

@[simp] theorem monoCLM_apply {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) (f : CompactSmoothSub K Γ₁) (x : K) : monoCLM h f x = f x := by
  rw [← f.fourierSynth_coeff x]
  change fourierSynth K Γ₂ (RapidDecaySeq.extendByZeroCLM h f.coeff) x =
    fourierSynth K Γ₁ f.coeff x
  unfold fourierSynth
  let emb : Γ₁ ↪ Γ₂ := ⟨Subgroup.inclusion h, Subgroup.inclusion_injective h⟩
  have hsupp : Function.support (fun γ : Γ₂ ↦
      RapidDecaySeq.extendByZeroCLM h f.coeff γ * star (γ.1 x : ℂ)) ⊆ Set.range emb := by
    intro γ hγ; by_contra hnot
    have hnotmem : γ.1 ∉ Γ₁ := fun hmem ↦ hnot ⟨⟨γ.1, hmem⟩, Subtype.ext rfl⟩
    exact hγ (by simp [RapidDecaySeq.extendByZeroCLM_apply_notMem h f.coeff hnotmem])
  rw [← tsum_subtype_eq_of_support_subset hsupp,
    ← Equiv.tsum_eq (Equiv.ofInjective emb emb.injective)]
  refine tsum_congr fun γ ↦ ?_
  change RapidDecaySeq.extendByZeroCLM h f.coeff ⟨γ.1, h γ.2⟩ * star (γ.1 x : ℂ) =
    f.coeff γ * star (γ.1 x : ℂ)
  rw [RapidDecaySeq.extendByZeroCLM_apply_mem]

theorem monoCLM_injective {Γ₁ Γ₂ : Subgroup (PontryaginDual K)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) : Function.Injective (monoCLM h) := fun _ _ hfg ↦
  DFunLike.ext _ _ fun x ↦ by
    simpa only [monoCLM_apply] using congrArg (fun u : CompactSmoothSub K Γ₂ ↦ u x) hfg

end CompactSmoothSub

end HarmonicAnalysis.SchwartzBruhat
