/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scalar-Polymorphic Zero-Boundary Sobolev Space and Anti-Dual Gelfand Triple

Constructs the scalar-polymorphic zero-boundary Hilbert Sobolev space `H¹₀(Ω; 𝕂)` over any
`[RCLike 𝕂]` (`ℝ` or `ℂ`) on an open subset `Ω ⊆ ℝⁿ`, its `ℓ²`-vector counterpart
`H¹₀(Ω; 𝕂ⁿ)`, the weak divergence operator `div : H¹₀(Ω; 𝕂ⁿ) → L²(Ω; 𝕂)`, the continuous
conjugate-linear anti-dual space `H⁻¹(Ω; 𝕂) := H¹₀(Ω; 𝕂) →L⋆[𝕂] 𝕂` in the Gelfand triple
`H¹₀(Ω; 𝕂) ⊆ L²(Ω; 𝕂) ⊆ H⁻¹(Ω; 𝕂)`, the injective Gelfand and distributional embeddings,
the weak gradient `grad : L²(Ω; 𝕂) → H⁻¹(Ω; 𝕂)ⁿ`, and the real-scalar isometric bridge to
`TauCeti.W1p0 volume Ω 2`, proved under standard Lean axioms.

## Main declarations

* `MeasureTheory.SobolevJetL2`, `MeasureTheory.testFunLp2`, `MeasureTheory.sobolevJetOfTest`,
  `MeasureTheory.sobolevH10Submodule`, `MeasureTheory.SobolevH10`: `L²` jet space and closed
  subspace `H¹₀(Ω; 𝕂)`.
* `MeasureTheory.SobolevH10.ofTestCLM`, `MeasureTheory.SobolevH10.ofRealTestCLM`,
  `MeasureTheory.SobolevH10.valueL`, `MeasureTheory.SobolevH10.partialDerivL`,
  `MeasureTheory.SobolevH10.extendByZeroₗᵢ`, `MeasureTheory.SobolevH10.extendByZeroL`.
* `MeasureTheory.SobolevH10.rePartL`, `MeasureTheory.SobolevH10.imPartL`,
  `MeasureTheory.SobolevH10.ofRealW1p0L`, `MeasureTheory.SobolevH10.equivW1p0Real`.
* `MeasureTheory.SobolevH10Vec`, `MeasureTheory.sobolevDivH10L`,
  `MeasureTheory.SobolevHMinus1`, `MeasureTheory.sobolevGelfandL`,
  `MeasureTheory.SobolevHMinus1.toDistribution`, `MeasureTheory.sobolevHMinus1PartialL`,
  `MeasureTheory.sobolevHMinus1GradL`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped CompactConvergenceCLM ContDiff Distributions ENNReal Gradient InnerProductSpace
  LineDeriv NNReal Topology

section JetAndH10

variable (𝕂 : Type*) [RCLike 𝕂] {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))

/-- First-order `L²` Sobolev jet space `L²(Ω; 𝕂) ×_2 (Fin n →_2 L²(Ω; 𝕂))`. -/
abbrev SobolevJetL2 : Type _ :=
  WithLp 2
    (Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ×
      PiLp 2 (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))

variable {𝕂 Ω}

private def basisCoord (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single j (1 : ℝ)

private lemma basisCoord_eq (j : Fin n) : basisCoord j = EuclideanSpace.single j (1 : ℝ) := rfl

private lemma prodLp_ext {A B : Type*} {x y : WithLp 2 (A × B)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.ofLp_injective 2) (Prod.ext h1 h2)

/-- Continuous `𝕂`-linear embedding of `𝓓(Ω, 𝕂)` into `L²(Ω; 𝕂)`. -/
def testFunLp2 :
    𝓓(Ω, 𝕂) →L[𝕂] Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  { toFun := TestFunction.ambientToLp 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
    map_add' := map_add _
    map_smul' := fun c φ ↦ by
      apply Lp.ext_iff.mpr
      filter_upwards [TestFunction.coeFn_ambientToLp (p := 2)
          (ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (c • φ),
        Lp.coeFn_smul c (TestFunction.ambientToLp 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) φ),
        TestFunction.coeFn_ambientToLp (p := 2)
          (ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) φ] with x h1 h2 h3
      rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; rfl
    cont := (TestFunction.ambientToLp 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).continuous }

/-- `testFunLp2 φ` agrees almost everywhere on `Ω` with `φ`. -/
theorem testFunLp2_apply_ae (φ : 𝓓(Ω, 𝕂)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      testFunLp2 φ x = φ x :=
  TestFunction.coeFn_ambientToLp φ

private lemma testFunLp2_postcomp_ofReal (φ : 𝓓(Ω, ℝ)) :
    testFunLp2 (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (TauCeti.testFunctionLp 2 φ) := by
  apply Lp.ext_iff.mpr
  filter_upwards [testFunLp2_apply_ae
      (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ),
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL (TauCeti.testFunctionLp (mu := volume) 2 φ),
    TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ] with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.postcompCLM_apply, Function.comp_apply, RCLike.ofRealCLM_apply]

private lemma denseRange_ofTestFunction_w1p0 :
    DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
      (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume Ω 2)) := by
  intro u
  rw [closure_subtype]
  have hu : (u : TauCeti.W1p volume Ω 2) ∈
      (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) := u.2
  rw [TauCeti.coe_w1p0Submodule] at hu
  simpa [← Set.range_comp, Function.comp_def] using hu

private lemma denseRange_real_testFunctionLp2 :
    DenseRange (TauCeti.testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2) := by
  refine (TauCeti.W1p0.denseRange_valueL_two.comp denseRange_ofTestFunction_w1p0
    TauCeti.W1p0.valueL.continuous).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, by
    rw [TauCeti.testFunctionLpₗ_apply, Function.comp_apply, TauCeti.W1p0.valueL_apply,
      TauCeti.W1p.value_ofTestFunctionₗ]⟩

private lemma integral_lineDeriv_test_eq_zero {U : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(U, 𝕂)) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → 𝕂) x v = 0 := by
  let reφ : 𝓓(U, ℝ) := TestFunction.postcompCLM (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) φ
  let imφ : 𝓓(U, ℝ) := TestFunction.postcompCLM (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) φ
  let dre : 𝓓(U, ℝ) := ∂_{v} reφ
  let dim : 𝓓(U, ℝ) := ∂_{v} imφ
  have hre : ∫ x : EuclideanSpace ℝ (Fin n), (dre : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    simp_rw [dre, TestFunction.lineDerivOp_apply]
    exact TestFunction.integral_lineDeriv_eq_zero reφ v
  have him : ∫ x : EuclideanSpace ℝ (Fin n), (dim : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    simp_rw [dim, TestFunction.lineDerivOp_apply]
    exact TestFunction.integral_lineDeriv_eq_zero imφ v
  have hlin (x : EuclideanSpace ℝ (Fin n)) :
      lineDeriv ℝ (φ : _ → 𝕂) x v =
        (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (dre x) +
          (RCLike.I : 𝕂) * (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (dim x) := by
    have hdre : dre = TestFunction.postcompCLM (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (∂_{v} φ) :=
      TestFunction.lineDerivCLM_postcompCLM (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) v φ
    have hdim : dim = TestFunction.postcompCLM (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (∂_{v} φ) :=
      TestFunction.lineDerivCLM_postcompCLM (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) v φ
    rw [← TestFunction.lineDerivOp_apply φ v x, hdre, hdim]
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, RCLike.ofRealCLM_apply,
      RCLike.reCLM_apply, RCLike.imCLM_apply, mul_comm (RCLike.I : 𝕂)]
    exact (RCLike.re_add_im _).symm
  simp_rw [hlin]
  have hint_re0 : Integrable (dre : EuclideanSpace ℝ (Fin n) → ℝ) :=
    dre.continuous.integrable_of_hasCompactSupport dre.hasCompactSupport
  have hint_im0 : Integrable (dim : EuclideanSpace ℝ (Fin n) → ℝ) :=
    dim.continuous.integrable_of_hasCompactSupport dim.hasCompactSupport
  have hint_re : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (dre x)) :=
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).integrable_comp hint_re0
  have hint_im : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (RCLike.I : 𝕂) * (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (dim x)) :=
    ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).integrable_comp hint_im0).const_mul _
  rw [integral_add hint_re hint_im, integral_const_mul,
    ContinuousLinearMap.integral_comp_comm _ hint_re0,
    ContinuousLinearMap.integral_comp_comm _ hint_im0, hre, him, map_zero, mul_zero, add_zero]

/-- Smooth compactly supported `𝕂`-valued test functions are dense in `L²(Ω; 𝕂)`. -/
theorem denseRange_testFunLp2 :
    DenseRange (testFunLp2 (𝕂 := 𝕂) (Ω := Ω)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let ofR : Lp ℝ 2 μ →L[ℝ] Lp 𝕂 2 μ := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 μ
  let combine : Lp ℝ 2 μ × Lp ℝ 2 μ → Lp 𝕂 2 μ := fun p ↦ ofR p.1 + (RCLike.I : 𝕂) • ofR p.2
  have hcont : Continuous combine :=
    (ofR.continuous.comp continuous_fst).add
      ((ofR.continuous.comp continuous_snd).const_smul (RCLike.I : 𝕂))
  have hsurj : Function.Surjective combine := fun f ↦ by
    refine ⟨((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f,
      (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f), ?_⟩
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_add
        (ofR ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f))
        ((RCLike.I : 𝕂) • ofR ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f)),
      Lp.coeFn_smul (RCLike.I : 𝕂) (ofR ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f)),
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f),
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ f),
      (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL f,
      (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL f] with x hadd hsmul ho1 ho2 hr hi
    change combine _ x = f x
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, ho1, ho2, hr, hi]
    simp only [RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.imCLM_apply, smul_eq_mul,
      mul_comm (RCLike.I : 𝕂)]
    exact RCLike.re_add_im (f x)
  have hprod : DenseRange (Prod.map
      (TauCeti.testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)
      (TauCeti.testFunctionLpₗ (volume : Measure (EuclideanSpace ℝ (Fin n))) Ω 2)) :=
    denseRange_real_testFunctionLp2.prodMap denseRange_real_testFunctionLp2
  refine (hsurj.denseRange.comp hprod hcont).mono ?_
  rintro _ ⟨⟨φ₁, φ₂⟩, rfl⟩
  let ψ : 𝓓(Ω, 𝕂) :=
    TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ₁ +
      (RCLike.I : 𝕂) • TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ₂
  refine ⟨ψ, ?_⟩
  simp only [ψ, combine, Function.comp_apply, Prod.map_apply, map_add, map_smul,
    testFunLp2_postcomp_ofReal, TauCeti.testFunctionLpₗ_apply]
  rfl

private lemma integral_real_test_smul_eq_inner (φ : 𝓓(Ω, ℝ))
    (g : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), φ x • g x) =
      ⟪testFunLp2 (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ), g⟫_𝕂 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testFunLp2_apply_ae
    (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ)] with x hx
  rw [hx, RCLike.inner_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
    RCLike.ofRealCLM_apply, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, mul_comm]

private lemma lp_coeFn_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, f i : Lp E 2 μ) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx1, Pi.add_apply, hx2]

private lemma integrable_finset_sum_real {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

variable (𝕂 Ω) in
/-- Continuous `𝕂`-linear first-order `L²` jet of a smooth test function `φ ∈ 𝓓(Ω, 𝕂)`. -/
def sobolevJetOfTest : 𝓓(Ω, 𝕂) →L[𝕂] SobolevJetL2 𝕂 Ω where
  toFun φ :=
    WithLp.toLp 2 (testFunLp2 φ,
      WithLp.toLp 2 (fun j : Fin n ↦ testFunLp2 (∂_{basisCoord j} φ)))
  map_add' φ ψ := by
    refine prodLp_ext (by simp [map_add]) ?_
    ext j
    have hadd : ∂_{basisCoord j} (φ + ψ) = ∂_{basisCoord j} φ + ∂_{basisCoord j} ψ :=
      map_add (TestFunction.lineDerivCLM ℝ (basisCoord j)) φ ψ
    simp [hadd]
  map_smul' c φ := by
    refine prodLp_ext (by simp [map_smul]) (PiLp.ext fun j ↦ ?_)
    have hsmul : ∂_{basisCoord j} (c • φ) = c • ∂_{basisCoord j} φ := by
      rw [TestFunction.lineDerivOp_eq_lineDerivCLM 𝕂, TestFunction.lineDerivOp_eq_lineDerivCLM 𝕂]
      exact map_smul (TestFunction.lineDerivCLM 𝕂 (basisCoord j)) c φ
    simp [hsmul]
  cont := by
    refine (WithLp.prod_continuous_toLp 2 _ _).comp (testFunLp2.continuous.prodMk ?_)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦
        testFunLp2.continuous.comp (TestFunction.lineDerivCLM ℝ (basisCoord j)).continuous)

@[simp]
theorem sobolevJetOfTest_fst (φ : 𝓓(Ω, 𝕂)) :
    (sobolevJetOfTest 𝕂 Ω φ).fst = testFunLp2 φ := by rfl

@[simp]
theorem sobolevJetOfTest_snd_apply (φ : 𝓓(Ω, 𝕂)) (j : Fin n) :
    (sobolevJetOfTest 𝕂 Ω φ).snd j = testFunLp2 (∂_{EuclideanSpace.single j (1 : ℝ)} φ) := by rfl

variable (𝕂 Ω) in
/-- Closed `𝕂`-submodule of `SobolevJetL2 𝕂 Ω` spanned by smooth compactly supported test jets. -/
def sobolevH10Submodule : Submodule 𝕂 (SobolevJetL2 𝕂 Ω) :=
  (LinearMap.range (sobolevJetOfTest 𝕂 Ω).toLinearMap).topologicalClosure

/-- `sobolevH10Submodule 𝕂 Ω` is a closed subset of `SobolevJetL2 𝕂 Ω`. -/
theorem isClosed_sobolevH10Submodule :
    IsClosed (sobolevH10Submodule 𝕂 Ω : Set (SobolevJetL2 𝕂 Ω)) :=
  Submodule.isClosed_topologicalClosure _

/-- `sobolevH10Submodule 𝕂 Ω` is complete. -/
instance instCompleteSpaceSobolevH10Submodule :
    CompleteSpace (sobolevH10Submodule 𝕂 Ω) :=
  (isClosed_sobolevH10Submodule (𝕂 := 𝕂) (Ω := Ω)).completeSpace_coe

variable (𝕂 Ω) in
/-- Zero-boundary Hilbert Sobolev space `H¹₀(Ω; 𝕂)` over `[RCLike 𝕂]`. -/
abbrev SobolevH10 : Type _ := sobolevH10Submodule 𝕂 Ω

namespace SobolevH10

/-- Continuous `𝕂`-linear embedding of `𝓓(Ω, 𝕂)` into `H¹₀(Ω; 𝕂)`. -/
def ofTestCLM : 𝓓(Ω, 𝕂) →L[𝕂] SobolevH10 𝕂 Ω :=
  (sobolevJetOfTest 𝕂 Ω).codRestrict (sobolevH10Submodule 𝕂 Ω) fun φ ↦
    subset_closure ⟨φ, rfl⟩

@[simp]
theorem coe_ofTestCLM (φ : 𝓓(Ω, 𝕂)) :
    (ofTestCLM φ : SobolevJetL2 𝕂 Ω) = sobolevJetOfTest 𝕂 Ω φ := by rfl

/-- Continuous `ℝ`-linear embedding of real test functions `𝓓(Ω, ℝ)` into `H¹₀(Ω; 𝕂)`. -/
def ofRealTestCLM : 𝓓(Ω, ℝ) →L[ℝ] SobolevH10 𝕂 Ω :=
  ((ofTestCLM (𝕂 := 𝕂) (Ω := Ω)).restrictScalars ℝ).comp
    (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂))

@[simp]
theorem ofRealTestCLM_apply (φ : 𝓓(Ω, ℝ)) :
    ofRealTestCLM (𝕂 := 𝕂) φ =
      ofTestCLM (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ) := by rfl

/-- `ofTestCLM` has dense range in `H¹₀(Ω; 𝕂)`. -/
theorem denseRange_ofTestCLM :
    DenseRange (ofTestCLM (𝕂 := 𝕂) (Ω := Ω)) := by
  intro u
  rw [closure_subtype]
  have hu : (u : SobolevJetL2 𝕂 Ω) ∈
      closure (Set.range (sobolevJetOfTest 𝕂 Ω).toLinearMap) := u.2
  simpa [← Set.range_comp, Function.comp_def] using hu

/-- Continuous `𝕂`-linear value projection `H¹₀(Ω; 𝕂) →L[𝕂] L²(Ω; 𝕂)`. -/
def valueL :
    SobolevH10 𝕂 Ω →L[𝕂] Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (WithLp.fstL 2 𝕂 _ _).comp (sobolevH10Submodule 𝕂 Ω).subtypeL

@[simp]
theorem valueL_apply_coe (u : SobolevH10 𝕂 Ω) :
    valueL u = (u : SobolevJetL2 𝕂 Ω).fst := by rfl

theorem valueL_ofTestCLM (φ : 𝓓(Ω, 𝕂)) :
    valueL (ofTestCLM φ) = testFunLp2 φ := by rfl

/-- Continuous `𝕂`-linear `j`-th weak partial derivative `∂_j : H¹₀(Ω; 𝕂) →L[𝕂] L²(Ω; 𝕂)`. -/
def partialDerivL (j : Fin n) :
    SobolevH10 𝕂 Ω →L[𝕂] Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (PiLp.proj (𝕜 := 𝕂) 2
      (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) j).comp
    ((WithLp.sndL 2 𝕂 _ _).comp (sobolevH10Submodule 𝕂 Ω).subtypeL)

@[simp]
theorem partialDerivL_apply_coe (j : Fin n) (u : SobolevH10 𝕂 Ω) :
    partialDerivL j u = (u : SobolevJetL2 𝕂 Ω).snd j := by rfl

theorem partialDerivL_ofTestCLM (j : Fin n) (φ : 𝓓(Ω, 𝕂)) :
    partialDerivL j (ofTestCLM φ) = testFunLp2 (∂_{EuclideanSpace.single j (1 : ℝ)} φ) := by rfl

/-- Squared `H¹₀(Ω; 𝕂)` norm equals value `L²` norm squared plus sum of partial derivative `L²`
norms squared. -/
theorem norm_sq_eq (u : SobolevH10 𝕂 Ω) :
    ‖u‖ ^ 2 = ‖valueL u‖ ^ 2 + ∑ j : Fin n, ‖partialDerivL j u‖ ^ 2 := by
  change ‖(u : SobolevJetL2 𝕂 Ω)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  rfl

/-- Extensionality on `H¹₀(Ω; 𝕂)` via value and weak partial derivatives. -/
theorem ext_jet {u v : SobolevH10 𝕂 Ω} (hval : valueL u = valueL v)
    (hpart : ∀ j : Fin n, partialDerivL j u = partialDerivL j v) : u = v :=
  Subtype.ext (prodLp_ext hval (PiLp.ext hpart))

/-- Weak differentiation identity against real test functions `ψ ∈ 𝓓(Ω, ℝ)`. -/
theorem integral_mul_partialDerivL (u : SobolevH10 𝕂 Ω) (ψ : 𝓓(Ω, ℝ)) (j : Fin n) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x • partialDerivL j u x =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((∂_{EuclideanSpace.single j (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x) • valueL u x := by
  rw [← basisCoord_eq j, integral_real_test_smul_eq_inner ψ (partialDerivL j u),
    integral_real_test_smul_eq_inner (∂_{basisCoord j} ψ) (valueL u)]
  let ψK : 𝓓(Ω, 𝕂) := TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) ψ
  let dψK : 𝓓(Ω, 𝕂) :=
    TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (∂_{basisCoord j} ψ)
  let S : Set (SobolevJetL2 𝕂 Ω) :=
    {J | ⟪testFunLp2 ψK, J.snd j⟫_𝕂 = -⟪testFunLp2 dψK, J.fst⟫_𝕂}
  have hS : IsClosed S :=
    isClosed_eq
      ((innerSL 𝕂 (testFunLp2 ψK)).continuous.comp
        ((PiLp.proj (𝕜 := 𝕂) 2 _ j).continuous.comp (WithLp.sndL 2 𝕂 _ _).continuous))
      (((innerSL 𝕂 (testFunLp2 dψK)).continuous.comp (WithLp.fstL 2 𝕂 _ _).continuous).neg)
  refine hS.closure_subset_iff.mpr ?_ u.2
  rintro _ ⟨φ, rfl⟩
  let dφ : 𝓓(Ω, 𝕂) := ∂_{basisCoord j} φ
  change ⟪testFunLp2 ψK, testFunLp2 dφ⟫_𝕂 = -⟪testFunLp2 dψK, testFunLp2 φ⟫_𝕂
  rw [← integral_real_test_smul_eq_inner ψ (testFunLp2 dφ),
    ← integral_real_test_smul_eq_inner (∂_{basisCoord j} ψ) (testFunLp2 φ)]
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x • testFunLp2 dφ x) =
      ∫ x : EuclideanSpace ℝ (Fin n), ψ x • (dφ x : 𝕂) := by
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)
        simp [h0])
    filter_upwards [testFunLp2_apply_ae dφ] with x hx
    rw [hx]
  have h2 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)) x) • testFunLp2 φ x) =
      ∫ x : EuclideanSpace ℝ (Fin n), ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)) x) • (φ x : 𝕂) := by
    refine (integral_congr_ae ?_).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have h0 : (∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hx ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)).tsupport_subset hm)
        simp [h0])
    filter_upwards [testFunLp2_apply_ae φ] with x hx
    rw [hx]
  rw [h1, h2]
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ x • (φ x : 𝕂)) :=
    ψ.hasCompactSupport.smul_right
  let prodTest : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), 𝕂) :=
    ⟨fun x ↦ ψ x • φ x, ψ.contDiff.smul φ.contDiff, hsupp, subset_univ _⟩
  have hzero : ∫ x : EuclideanSpace ℝ (Fin n),
      lineDeriv ℝ (prodTest : EuclideanSpace ℝ (Fin n) → 𝕂) x (basisCoord j) = 0 :=
    integral_lineDeriv_test_eq_zero prodTest (basisCoord j)
  have hleib (x : EuclideanSpace ℝ (Fin n)) :
      lineDeriv ℝ (prodTest : _ → 𝕂) x (basisCoord j) =
        ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)) x) • (φ x : 𝕂) + ψ x • (dφ x : 𝕂) := by
    have hdψ : HasFDerivAt (ψ : _ → ℝ) (fderiv ℝ (ψ : _ → ℝ) x) x :=
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdφ : HasFDerivAt (φ : _ → 𝕂) (fderiv ℝ (φ : _ → 𝕂) x) x :=
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    have hdsmul : HasFDerivAt (prodTest : _ → 𝕂) _ x := hdψ.smul hdφ
    rw [(hdsmul.hasLineDerivAt (basisCoord j)).lineDeriv]
    simp only [dφ, add_apply, ContinuousLinearMap.smulRight_apply, TestFunction.lineDerivOp_apply]
    change ψ x • fderiv ℝ (φ : _ → 𝕂) x (basisCoord j) +
        fderiv ℝ (ψ : _ → ℝ) x (basisCoord j) • (φ x : 𝕂) =
      lineDeriv ℝ (ψ : _ → ℝ) x (basisCoord j) • (φ x : 𝕂) +
        ψ x • lineDeriv ℝ (φ : _ → 𝕂) x (basisCoord j)
    rw [← (hdψ.hasLineDerivAt (basisCoord j)).lineDeriv,
      ← (hdφ.hasLineDerivAt (basisCoord j)).lineDeriv, add_comm]
  simp_rw [hleib] at hzero
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)) x) • (φ x : 𝕂)) :=
    ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)).continuous.smul φ.continuous).integrable_of_hasCompactSupport
      ((∂_{basisCoord j} ψ : 𝓓(Ω, ℝ)).hasCompactSupport.smul_right)
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ x • (dφ x : 𝕂)) :=
    (ψ.continuous.smul dφ.continuous).integrable_of_hasCompactSupport
      (ψ.hasCompactSupport.smul_right)
  rw [integral_add hi1 hi2, add_eq_zero_iff_eq_neg'] at hzero
  exact hzero

/-- The value projection `H¹₀(Ω; 𝕂) →L[𝕂] L²(Ω; 𝕂)` is injective. -/
theorem valueL_injective :
    Function.Injective (valueL (𝕂 := 𝕂) (Ω := Ω)) := by
  intro u v huv
  have hsub : valueL (u - v) = 0 := by rw [map_sub, huv, sub_self]
  suffices h0 : u - v = 0 by exact sub_eq_zero.mp h0
  set w := u - v
  refine ext_jet (hsub.trans (map_zero valueL).symm) fun j ↦ ?_
  rw [map_zero]
  have hint0 : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x • partialDerivL j w x = 0 := by
    intro ψ
    rw [integral_mul_partialDerivL w ψ j, hsub]
    have h0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((∂_{EuclideanSpace.single j (1 : ℝ)} ψ : 𝓓(Ω, ℝ)) x) •
          (0 : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x = 0 := by
      filter_upwards [Lp.coeFn_zero 𝕂 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
      rw [hx, Pi.zero_apply, smul_zero]
    rw [integral_congr_ae h0, integral_zero, neg_zero]
  have hloc : LocallyIntegrableOn (partialDerivL j w : EuclideanSpace ℝ (Fin n) → 𝕂)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    Lp.locallyIntegrableOn (partialDerivL j w) one_le_two
  have hdist : Distribution.ofFun Ω (partialDerivL j w : _ → 𝕂) volume ⊤ = 0 := by
    ext ψ
    rw [Distribution.ofFun_apply hloc]
    have heq : (∫ x, ψ x • partialDerivL j w x) =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ψ x • partialDerivL j w x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hψ0 : ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)
        simp [hψ0]).symm
    rw [heq, hint0 ψ]; rfl
  have hae := Distribution.ofFun_injective (n := ⊤) hloc (locallyIntegrableOn_const 0)
    (hdist.trans Distribution.ofFun_zero.symm)
  exact Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero 𝕂 2 _).symm)

/-- `valueL` has dense range in `L²(Ω; 𝕂)`. -/
theorem denseRange_valueL :
    DenseRange (valueL (𝕂 := 𝕂) (Ω := Ω)) :=
  denseRange_testFunLp2.mono (by rintro _ ⟨φ, rfl⟩; exact ⟨ofTestCLM φ, rfl⟩)

/-! ### Zero-extension `H¹₀(Ω₁; 𝕂) →ₗᵢ[𝕂] H¹₀(Ω₂; 𝕂)` -/

section ExtendByZero

variable {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}

private def jetExtendByZeroₗᵢ (h : Ω₁ ≤ Ω₂) :
    SobolevJetL2 𝕂 Ω₁ →ₗᵢ[𝕂] SobolevJetL2 𝕂 Ω₂ where
  toFun J :=
    WithLp.toLp 2
      (TauCeti.extendByZeroLpₗᵢ 𝕂 volume Ω₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr h) J.fst,
        WithLp.toLp 2 fun j ↦
          TauCeti.extendByZeroLpₗᵢ 𝕂 volume Ω₁.isOpen.measurableSet.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr h) (J.snd j))
  map_add' J₁ J₂ := by
    refine prodLp_ext (by simp [map_add]) (PiLp.ext fun j ↦ by simp [map_add])
  map_smul' c J := by
    refine prodLp_ext (by simp [map_smul]) (PiLp.ext fun j ↦ by simp [map_smul])
  norm_map' J := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply, LinearIsometry.norm_map]

private lemma jetExtendByZeroₗᵢ_sobolevJetOfTest (h : Ω₁ ≤ Ω₂) (φ : 𝓓(Ω₁, 𝕂)) :
    jetExtendByZeroₗᵢ h (sobolevJetOfTest 𝕂 Ω₁ φ) =
      sobolevJetOfTest 𝕂 Ω₂ (TestFunction.monoCLM 𝕂 φ) := by
  have hmono_apply (ψ : 𝓓(Ω₁, 𝕂)) (x : EuclideanSpace ℝ (Fin n)) :
      (TestFunction.monoCLM 𝕂 ψ : 𝓓(Ω₂, 𝕂)) x = ψ x := by
    have hm := congrFun (TestFunction.monoCLM_apply (𝕜 := 𝕂) (Ω₁ := Ω₁) (Ω₂ := Ω₂)
      (n₁ := ⊤) (n₂ := ⊤) ψ) x
    simp only [le_rfl, h, and_self, ↓reduceIte] at hm
    exact hm
  have hlp (ψ : 𝓓(Ω₁, 𝕂)) :
      TauCeti.extendByZeroLpₗᵢ 𝕂 volume Ω₁.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr h) (testFunLp2 ψ) =
        testFunLp2 (TestFunction.monoCLM 𝕂 ψ : 𝓓(Ω₂, 𝕂)) := by
    refine TauCeti.extendByZeroLpₗᵢ_eq_of_ae_eq 𝕂 Ω₁.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr h) ((subset_tsupport _).trans ψ.tsupport_subset)
      (testFunLp2_apply_ae ψ) ?_
    filter_upwards [testFunLp2_apply_ae (TestFunction.monoCLM 𝕂 ψ : 𝓓(Ω₂, 𝕂))] with x hx
    rw [hx, hmono_apply ψ x]
  refine prodLp_ext (hlp φ) (PiLp.ext fun j ↦ ?_)
  simp only [jetExtendByZeroₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.toLp_snd, PiLp.toLp_apply, sobolevJetOfTest_snd_apply, ← basisCoord_eq]
  rw [hlp (∂_{basisCoord j} φ)]
  congr 1
  ext x
  rw [hmono_apply]
  have heq_fn : ((TestFunction.monoCLM 𝕂 φ : 𝓓(Ω₂, 𝕂)) : _ → 𝕂) = (φ : _ → 𝕂) :=
    funext (hmono_apply φ)
  rw [TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_apply, heq_fn]

/-- Zero-extension `𝕂`-linear isometry `H¹₀(Ω₁; 𝕂) →ₗᵢ[𝕂] H¹₀(Ω₂; 𝕂)` for `Ω₁ ≤ Ω₂`. -/
def extendByZeroₗᵢ (h : Ω₁ ≤ Ω₂) :
    SobolevH10 𝕂 Ω₁ →ₗᵢ[𝕂] SobolevH10 𝕂 Ω₂ where
  toFun u :=
    ⟨jetExtendByZeroₗᵢ h u.1, by
      have hu : u.1 ∈ closure (Set.range (sobolevJetOfTest 𝕂 Ω₁).toLinearMap) := u.2
      refine closure_mono ?_
        (image_closure_subset_closure_image (jetExtendByZeroₗᵢ h).continuous ⟨u.1, hu, rfl⟩)
      rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨TestFunction.monoCLM 𝕂 φ, (jetExtendByZeroₗᵢ_sobolevJetOfTest h φ).symm⟩⟩
  map_add' u v := Subtype.ext (map_add (jetExtendByZeroₗᵢ h) u.1 v.1)
  map_smul' c u := Subtype.ext (map_smul (jetExtendByZeroₗᵢ h) c u.1)
  norm_map' u := (jetExtendByZeroₗᵢ h).norm_map u.1

/-- Bundled continuous `𝕂`-linear zero-extension `H¹₀(Ω₁; 𝕂) →L[𝕂] H¹₀(Ω₂; 𝕂)`. -/
def extendByZeroL (h : Ω₁ ≤ Ω₂) :
    SobolevH10 𝕂 Ω₁ →L[𝕂] SobolevH10 𝕂 Ω₂ :=
  (extendByZeroₗᵢ h).toContinuousLinearMap

@[simp]
theorem extendByZeroL_apply (h : Ω₁ ≤ Ω₂) (u : SobolevH10 𝕂 Ω₁) :
    extendByZeroL h u = extendByZeroₗᵢ h u := by rfl

@[simp]
theorem extendByZeroₗᵢ_ofTestCLM (h : Ω₁ ≤ Ω₂) (φ : 𝓓(Ω₁, 𝕂)) :
    extendByZeroₗᵢ h (ofTestCLM φ) = ofTestCLM (TestFunction.monoCLM 𝕂 φ) :=
  Subtype.ext (jetExtendByZeroₗᵢ_sobolevJetOfTest h φ)

theorem valueL_extendByZeroₗᵢ (h : Ω₁ ≤ Ω₂) (u : SobolevH10 𝕂 Ω₁) :
    valueL (extendByZeroₗᵢ h u) =
      TauCeti.extendByZeroLpₗᵢ 𝕂 volume Ω₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr h) (valueL u) := by rfl

theorem partialDerivL_extendByZeroₗᵢ (h : Ω₁ ≤ Ω₂) (j : Fin n) (u : SobolevH10 𝕂 Ω₁) :
    partialDerivL j (extendByZeroₗᵢ h u) =
      TauCeti.extendByZeroLpₗᵢ 𝕂 volume Ω₁.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr h) (partialDerivL j u) := by rfl

end ExtendByZero

/-! ### Real/Imaginary Splitting and Isometric Identification with `TauCeti.W1p0` -/

section RealBridge

private def euclideanVecToCoordsL :
    Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))).symm
    |>.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin n ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))

private lemma euclideanVecToCoordsL_apply
    (g : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (j : Fin n) :
    euclideanVecToCoordsL g j =
      (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g := by rfl

private def coordsToEuclideanVecL :
    PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ j : Fin n,
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
      (PiLp.proj (𝕜 := ℝ) 2
        (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) j)

private def scalarMapCoordsL (L : 𝕂 →L[ℝ] ℝ) :
    PiLp 2 (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))).symm
    |>.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin n ↦
      (L.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
        ((PiLp.proj (𝕜 := 𝕂) 2
          (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) j)
          |>.restrictScalars ℝ))

private def scalarMapJetL (L : 𝕂 →L[ℝ] ℝ) :
    SobolevJetL2 𝕂 Ω →L[ℝ] TauCeti.Sobolev1JetLp volume Ω 2 :=
  let fstMap : SobolevJetL2 𝕂 Ω →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (L.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
      ((WithLp.fstL 2 𝕂 _ _).restrictScalars ℝ)
  let sndMap : SobolevJetL2 𝕂 Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (coordsToEuclideanVecL (Ω := Ω)).comp
      ((scalarMapCoordsL (Ω := Ω) L).comp ((WithLp.sndL 2 𝕂 _ _).restrictScalars ℝ))
  (TauCeti.assembleJetLp volume Ω 2).comp (fstMap.prod sndMap)

private lemma scalarMapJetL_sobolevJetOfTest (L : 𝕂 →L[ℝ] ℝ) (φ : 𝓓(Ω, 𝕂)) :
    scalarMapJetL L (sobolevJetOfTest 𝕂 Ω φ) =
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.postcompCLM L φ) :
        TauCeti.Sobolev1JetLp volume Ω 2) := by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.postcompCLM L φ
  apply TauCeti.Sobolev1JetLp.ext
  · rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.value_assembleJetLp,
      ← TauCeti.W1p.value_coe, TauCeti.W1p.value_ofTestFunctionₗ]
    apply Lp.ext_iff.mpr
    filter_upwards [L.coeFn_compLpL (testFunLp2 φ), testFunLp2_apply_ae φ,
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x h1 h2 h3
    change (L.compLpL 2 _ (testFunLp2 φ)) x = _
    rw [h1, h2, h3, TestFunction.postcompCLM_apply, Function.comp_apply]
  · rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.gradient_assembleJetLp,
      ← TauCeti.W1p.gradient_coe, TauCeti.W1p.gradient_ofTestFunctionₗ]
    apply Lp.ext_iff.mpr
    have hgrad := TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ
    have hsum := lp_coeFn_finset_sum Finset.univ fun j : Fin n ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ)))
    have hcoord : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
          (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ)))) x =
          L ((∂_{basisCoord j} φ : 𝓓(Ω, 𝕂)) x) • basisCoord j := by
      intro j
      filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).coeFn_compLpL
          (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ))),
        L.coeFn_compLpL (testFunLp2 (∂_{basisCoord j} φ)),
        testFunLp2_apply_ae (∂_{basisCoord j} φ)] with x h1 h2 h3
      rw [h1, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, h2, h3]
    rw [← Filter.eventually_all] at hcoord
    filter_upwards [hsum, hcoord, hgrad] with x hx1 hx2 hx3
    change (coordsToEuclideanVecL (scalarMapCoordsL L ((sobolevJetOfTest 𝕂 Ω φ).snd))) x = _
    have happly : coordsToEuclideanVecL (scalarMapCoordsL L ((sobolevJetOfTest 𝕂 Ω φ).snd)) =
        ∑ j : Fin n,
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ))) := by
      simp [coordsToEuclideanVecL, scalarMapCoordsL, ← basisCoord_eq]
    rw [happly, hx1, hx3]
    ext k
    have hsum_k : (∑ j : Fin n,
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
          (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ)))) x) k =
        L ((∂_{basisCoord k} φ : 𝓓(Ω, 𝕂)) x) := by
      have heq_vec : (∑ j : Fin n,
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
            (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ)))) x) =
          ∑ j : Fin n, L ((∂_{basisCoord j} φ : 𝓓(Ω, 𝕂)) x) • basisCoord j :=
        Finset.sum_congr rfl fun j _ ↦ hx2 j
      rw [heq_vec]
      simp [basisCoord, Pi.single_apply]
    change (∑ j : Fin n,
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
          (L.compLpL 2 _ (testFunLp2 (∂_{basisCoord j} φ)))) x) k = (∇ (ψ : _ → ℝ) x) k
    rw [hsum_k]
    have hdψ : (∂_{basisCoord k} ψ : 𝓓(Ω, ℝ)) = TestFunction.postcompCLM L (∂_{basisCoord k} φ) :=
      TestFunction.lineDerivCLM_postcompCLM L (basisCoord k) φ
    have hk : (∇ (ψ : _ → ℝ) x) k = (∂_{basisCoord k} ψ : 𝓓(Ω, ℝ)) x := by
      have hsingle (v : EuclideanSpace ℝ (Fin n)) : v k = ⟪v, basisCoord k⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp [basisCoord]
      rw [hsingle, gradient, InnerProductSpace.toDual_symm_apply,
        TestFunction.lineDerivOp_apply_eq_fderiv]
    rw [hk, hdψ, TestFunction.postcompCLM_apply, Function.comp_apply]

private lemma scalarMapJetL_mem_w1pSubmodule (L : 𝕂 →L[ℝ] ℝ) (u : SobolevH10 𝕂 Ω) :
    scalarMapJetL L (u : SobolevJetL2 𝕂 Ω) ∈
      (TauCeti.w1pSubmodule volume Ω 2 : Set (TauCeti.Sobolev1JetLp volume Ω 2)) := by
  let T : SobolevH10 𝕂 Ω →L[ℝ] TauCeti.Sobolev1JetLp volume Ω 2 :=
    (scalarMapJetL (Ω := Ω) L).comp ((sobolevH10Submodule 𝕂 Ω).subtypeL.restrictScalars ℝ)
  refine (TauCeti.w1pSubmodule volume Ω 2).isClosed.closure_subset_iff.mpr ?_
    (image_closure_subset_closure_image T.continuous ⟨u, denseRange_ofTestCLM u, rfl⟩)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  simp [T, scalarMapJetL_sobolevJetOfTest]

private def scalarPartW1pL (L : 𝕂 →L[ℝ] ℝ) :
    SobolevH10 𝕂 Ω →L[ℝ] TauCeti.W1p volume Ω 2 :=
  ((scalarMapJetL (Ω := Ω) L).comp
    ((sobolevH10Submodule 𝕂 Ω).subtypeL.restrictScalars ℝ)).codRestrict
    (TauCeti.w1pSubmodule volume Ω 2).toSubmodule (scalarMapJetL_mem_w1pSubmodule L)

private lemma scalarPartW1pL_mem_w1p0Submodule (L : 𝕂 →L[ℝ] ℝ) (u : SobolevH10 𝕂 Ω) :
    scalarPartW1pL L u ∈
      (TauCeti.w1p0Submodule volume Ω 2 : Set (TauCeti.W1p volume Ω 2)) := by
  refine (TauCeti.w1p0Submodule volume Ω 2).isClosed.closure_subset_iff.mpr ?_
    (image_closure_subset_closure_image (scalarPartW1pL L).continuous
      ⟨u, denseRange_ofTestCLM u, rfl⟩)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  have heq : scalarPartW1pL L (ofTestCLM φ) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2 (TestFunction.postcompCLM L φ) :=
    Subtype.ext (scalarMapJetL_sobolevJetOfTest L φ)
  rw [heq]
  exact TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _

private def scalarPartW1p0L (L : 𝕂 →L[ℝ] ℝ) :
    SobolevH10 𝕂 Ω →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  (scalarPartW1pL L).codRestrict
    (TauCeti.w1p0Submodule volume Ω 2).toSubmodule (scalarPartW1pL_mem_w1p0Submodule L)

private lemma valueL_scalarPartW1p0L (L : 𝕂 →L[ℝ] ℝ) (u : SobolevH10 𝕂 Ω) :
    TauCeti.W1p0.valueL (scalarPartW1p0L L u) =
      L.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (valueL u) := by
  rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p.value_coe]
  change TauCeti.Sobolev1JetLp.value (scalarMapJetL L (u : SobolevJetL2 𝕂 Ω)) = _
  rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.value_assembleJetLp]
  rfl

private lemma gradient_scalarPartW1p0L (L : 𝕂 →L[ℝ] ℝ) (u : SobolevH10 𝕂 Ω) :
    TauCeti.W1p.gradient ((scalarPartW1p0L L u : TauCeti.W1p volume Ω 2)) =
      coordsToEuclideanVecL (scalarMapCoordsL L (u : SobolevJetL2 𝕂 Ω).snd) := by
  rw [TauCeti.W1p.gradient_coe]
  change TauCeti.Sobolev1JetLp.gradient (scalarMapJetL L (u : SobolevJetL2 𝕂 Ω)) = _
  rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.gradient_assembleJetLp]
  rfl

private lemma proj_coordsToEuclideanVecL
    (v : PiLp 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (j : Fin n) :
    (EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (coordsToEuclideanVecL v) = v j := by
  apply Lp.ext_iff.mpr
  have hsum := lp_coeFn_finset_sum Finset.univ fun k : Fin n ↦
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord k)).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v k)
  have hcoord : ∀ k : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord k)).compLpL 2 _ (v k)) x =
        (v k x) • basisCoord k := fun k ↦ by
    filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord k)).coeFn_compLpL
      (v k)] with x hx
    rw [hx, ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  rw [← Filter.eventually_all] at hcoord
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL (coordsToEuclideanVecL v),
    hsum, hcoord] with x hproj hx1 hx2
  have hc : coordsToEuclideanVecL v = ∑ k : Fin n,
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord k)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (v k) := by
    simp [coordsToEuclideanVecL]
  rw [hproj]
  change (coordsToEuclideanVecL v x) j = v j x
  rw [hc, hx1]
  have heq : (∑ k : Fin n,
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord k)).compLpL 2 _ (v k)) x) =
      ∑ k : Fin n, (v k x) • basisCoord k :=
    Finset.sum_congr rfl fun k _ ↦ hx2 k
  rw [heq]
  simp [basisCoord, Pi.single_apply]

/-- Continuous `ℝ`-linear real-part projection `H¹₀(Ω; 𝕂) →L[ℝ] W¹'²₀(Ω; ℝ)`. -/
def rePartL : SobolevH10 𝕂 Ω →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  scalarPartW1p0L (RCLike.reCLM : 𝕂 →L[ℝ] ℝ)

/-- Continuous `ℝ`-linear imaginary-part projection `H¹₀(Ω; 𝕂) →L[ℝ] W¹'²₀(Ω; ℝ)`. -/
def imPartL : SobolevH10 𝕂 Ω →L[ℝ] TauCeti.W1p0 volume Ω 2 :=
  scalarPartW1p0L (RCLike.imCLM : 𝕂 →L[ℝ] ℝ)

@[simp]
theorem rePartL_ofTestCLM (φ : 𝓓(Ω, 𝕂)) :
    (rePartL (ofTestCLM φ) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2
        (TestFunction.postcompCLM (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) φ) :=
  Subtype.ext (scalarMapJetL_sobolevJetOfTest (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) φ)

@[simp]
theorem imPartL_ofTestCLM (φ : 𝓓(Ω, 𝕂)) :
    (imPartL (ofTestCLM φ) : TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.ofTestFunctionₗ volume Ω 2
        (TestFunction.postcompCLM (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) φ) :=
  Subtype.ext (scalarMapJetL_sobolevJetOfTest (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) φ)

private def ofRealJetL :
    TauCeti.Sobolev1JetLp volume Ω 2 →L[ℝ] SobolevJetL2 𝕂 Ω :=
  let fstL : TauCeti.Sobolev1JetLp volume Ω 2 →L[ℝ]
      Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
      (TauCeti.Sobolev1JetLp.valueL (mu := volume) (Omega := Ω) (p := 2))
  let sndCoordsL : TauCeti.Sobolev1JetLp volume Ω 2 →L[ℝ]
      PiLp 2 (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
    (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin n ↦ Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))).symm
      |>.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j : Fin n ↦
        ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).comp
          ((PiLp.proj (𝕜 := ℝ) 2
            (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) j).comp
            ((euclideanVecToCoordsL (Ω := Ω)).comp
              (TauCeti.Sobolev1JetLp.gradientL (mu := volume) (Omega := Ω) (p := 2)))))
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (fstL.prod sndCoordsL)

private lemma ofRealJetL_fst (J : TauCeti.Sobolev1JetLp volume Ω 2) :
    (ofRealJetL (𝕂 := 𝕂) J).fst =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (TauCeti.Sobolev1JetLp.value J) := by
  simp [ofRealJetL, TauCeti.Sobolev1JetLp.valueL_apply]

private lemma ofRealJetL_snd_apply (J : TauCeti.Sobolev1JetLp volume Ω 2) (j : Fin n) :
    (ofRealJetL (𝕂 := 𝕂) J).snd j =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (TauCeti.Sobolev1JetLp.gradient J)) := by
  simp [ofRealJetL, euclideanVecToCoordsL_apply, TauCeti.Sobolev1JetLp.gradientL_apply]

private lemma norm_ofRealJetL (J : TauCeti.Sobolev1JetLp volume Ω 2) :
    ‖ofRealJetL (𝕂 := 𝕂) J‖ = ‖J‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ofRealJetL_fst,
    TauCeti.Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hnorm_ofR (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      ‖(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL g] with x hx
    rw [hx, RCLike.ofRealCLM_apply, RCLike.norm_ofReal, Real.norm_eq_abs, sq_abs]
  rw [hnorm_ofR]
  congr 1
  simp_rw [ofRealJetL_snd_apply, hnorm_ofR, ← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finset_sum_real Finset.univ fun j _ ↦
    (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2 _
      (TauCeti.Sobolev1JetLp.gradient J))).integrable_norm_pow two_ne_zero]
  refine integral_congr_ae ?_
  have hae : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (TauCeti.Sobolev1JetLp.gradient J)) x =
        TauCeti.Sobolev1JetLp.gradient J x j :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL (TauCeti.Sobolev1JetLp.gradient J)
  rw [← Filter.eventually_all] at hae
  filter_upwards [hae] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx j]

private lemma ofRealJetL_ofTestFunctionₗ (φ : 𝓓(Ω, ℝ)) :
    ofRealJetL (𝕂 := 𝕂)
        ((TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ : TauCeti.W1p volume Ω 2) :
          TauCeti.Sobolev1JetLp volume Ω 2) =
      sobolevJetOfTest 𝕂 Ω (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ) := by
  refine prodLp_ext ?_ (PiLp.ext fun j ↦ ?_)
  · simp only [ofRealJetL_fst, sobolevJetOfTest_fst, ← TauCeti.W1p.value_coe,
      TauCeti.W1p.value_ofTestFunctionₗ, testFunLp2_postcomp_ofReal]
  · simp only [ofRealJetL_snd_apply, sobolevJetOfTest_snd_apply, ← basisCoord_eq,
      ← TauCeti.W1p.gradient_coe, TauCeti.W1p.gradient_ofTestFunctionₗ]
    have hpost : (∂_{basisCoord j}
        (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ) : 𝓓(Ω, 𝕂)) =
        TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (∂_{basisCoord j} φ) :=
      TestFunction.lineDerivCLM_postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (basisCoord j) φ
    rw [hpost, testFunLp2_postcomp_ofReal]
    congr 1
    apply Lp.ext_iff.mpr
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL
        (TauCeti.gradientTestFunctionLp (mu := volume) 2 φ),
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
      TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 (∂_{basisCoord j} φ)]
      with x h1 h2 h3
    rw [h1, h2, h3]
    change (∇ (φ : _ → ℝ) x) j = (∂_{basisCoord j} φ : 𝓓(Ω, ℝ)) x
    have hsingle (v : EuclideanSpace ℝ (Fin n)) : v j = ⟪v, basisCoord j⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [basisCoord]
    rw [hsingle, gradient, InnerProductSpace.toDual_symm_apply,
      TestFunction.lineDerivOp_apply_eq_fderiv]

private lemma ofRealJetL_mem_sobolevH10Submodule (u : TauCeti.W1p0 volume Ω 2) :
    ofRealJetL (𝕂 := 𝕂) ((u : TauCeti.W1p volume Ω 2) : TauCeti.Sobolev1JetLp volume Ω 2) ∈
      sobolevH10Submodule 𝕂 Ω := by
  have hu : (u : TauCeti.W1p volume Ω 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]; exact u.2
  let f : TauCeti.W1p volume Ω 2 → SobolevJetL2 𝕂 Ω := fun v ↦
    ofRealJetL (𝕂 := 𝕂) (v : TauCeti.Sobolev1JetLp volume Ω 2)
  have hf : Continuous f :=
    (ofRealJetL (𝕂 := 𝕂)).continuous.comp
      (TauCeti.w1pSubmodule volume Ω 2).toSubmodule.subtypeL.continuous
  refine closure_mono ?_
    (image_closure_subset_closure_image hf ⟨(u : TauCeti.W1p volume Ω 2), hu, rfl⟩)
  rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
  exact ⟨TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ,
    (ofRealJetL_ofTestFunctionₗ φ).symm⟩

/-- `ℝ`-linear isometric embedding `W¹'²₀(Ω; ℝ) →ₗᵢ[ℝ] H¹₀(Ω; 𝕂)`. -/
def ofRealW1p0ₗᵢ : TauCeti.W1p0 volume Ω 2 →ₗᵢ[ℝ] SobolevH10 𝕂 Ω where
  toFun u :=
    ⟨ofRealJetL (𝕂 := 𝕂) ((u : TauCeti.W1p volume Ω 2) : TauCeti.Sobolev1JetLp volume Ω 2),
      ofRealJetL_mem_sobolevH10Submodule u⟩
  map_add' _ _ := Subtype.ext (map_add (ofRealJetL (𝕂 := 𝕂)) _ _)
  map_smul' c _ := Subtype.ext (map_smul (ofRealJetL (𝕂 := 𝕂)) c _)
  norm_map' _ := norm_ofRealJetL _

/-- Continuous `ℝ`-linear isometric embedding `W¹'²₀(Ω; ℝ) →L[ℝ] H¹₀(Ω; 𝕂)`. -/
def ofRealW1p0L : TauCeti.W1p0 volume Ω 2 →L[ℝ] SobolevH10 𝕂 Ω :=
  (ofRealW1p0ₗᵢ (𝕂 := 𝕂) (Ω := Ω)).toContinuousLinearMap

theorem ofRealW1p0L_apply (u : TauCeti.W1p0 volume Ω 2) :
    ofRealW1p0L (𝕂 := 𝕂) u = ofRealW1p0ₗᵢ u := by rfl

@[simp]
theorem ofRealW1p0ₗᵢ_ofTestFunction (φ : 𝓓(Ω, ℝ)) :
    ofRealW1p0ₗᵢ (𝕂 := 𝕂) ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ = ofRealTestCLM φ :=
  Subtype.ext (ofRealJetL_ofTestFunctionₗ φ)

theorem valueL_ofRealW1p0L (u : TauCeti.W1p0 volume Ω 2) :
    valueL (ofRealW1p0L (𝕂 := 𝕂) u) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (TauCeti.W1p0.valueL u) := by
  change (ofRealJetL (𝕂 := 𝕂)
    ((u : TauCeti.W1p volume Ω 2) : TauCeti.Sobolev1JetLp volume Ω 2)).fst = _
  rw [ofRealJetL_fst, ← TauCeti.W1p.value_coe, ← TauCeti.W1p0.valueL_apply]

theorem partialDerivL_ofRealW1p0L (j : Fin n) (u : TauCeti.W1p0 volume Ω 2) :
    partialDerivL j (ofRealW1p0L (𝕂 := 𝕂) u) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((EuclideanSpace.proj (𝕜 := ℝ) j).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))) := by
  change (ofRealJetL (𝕂 := 𝕂)
    ((u : TauCeti.W1p volume Ω 2) : TauCeti.Sobolev1JetLp volume Ω 2)).snd j = _
  rw [ofRealJetL_snd_apply, ← TauCeti.W1p.gradient_coe]

private lemma ofReal_re_add_I_smul_ofReal_im_lp
    (g : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g) +
      (RCLike.I : 𝕂) •
        (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
          ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g) = g := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let rLp := (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ g
  let iLp := (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 μ g
  apply Lp.ext_iff.mpr
  filter_upwards [Lp.coeFn_add
      ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 μ rLp)
      ((RCLike.I : 𝕂) • (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 μ iLp),
    Lp.coeFn_smul (RCLike.I : 𝕂) ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 μ iLp),
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL rLp,
    (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL iLp,
    (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL g,
    (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL g] with x hadd hsmul ho1 ho2 hr hi
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, ho1, ho2, hr, hi]
  simp only [RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.imCLM_apply, smul_eq_mul,
    mul_comm (RCLike.I : 𝕂)]
  exact RCLike.re_add_im (g x)

private lemma scalarMapCoordsL_apply (L : 𝕂 →L[ℝ] ℝ) (u : SobolevH10 𝕂 Ω) (j : Fin n) :
    scalarMapCoordsL L (u : SobolevJetL2 𝕂 Ω).snd j =
      L.compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (partialDerivL j u) := by
  simp [scalarMapCoordsL]

private lemma valueL_ofRealW1p0L_rePartL (u : SobolevH10 𝕂 Ω) :
    valueL (ofRealW1p0L (𝕂 := 𝕂) (rePartL u)) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (valueL u)) := by
  rw [valueL_ofRealW1p0L, rePartL, valueL_scalarPartW1p0L]

private lemma valueL_ofRealW1p0L_imPartL (u : SobolevH10 𝕂 Ω) :
    valueL (ofRealW1p0L (𝕂 := 𝕂) (imPartL u)) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (valueL u)) := by
  rw [valueL_ofRealW1p0L, imPartL, valueL_scalarPartW1p0L]

private lemma partialDerivL_ofRealW1p0L_rePartL (u : SobolevH10 𝕂 Ω) (j : Fin n) :
    partialDerivL j (ofRealW1p0L (𝕂 := 𝕂) (rePartL u)) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (partialDerivL j u)) := by
  rw [partialDerivL_ofRealW1p0L, rePartL, gradient_scalarPartW1p0L, proj_coordsToEuclideanVecL,
    scalarMapCoordsL_apply]

private lemma partialDerivL_ofRealW1p0L_imPartL (u : SobolevH10 𝕂 Ω) (j : Fin n) :
    partialDerivL j (ofRealW1p0L (𝕂 := 𝕂) (imPartL u)) =
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (partialDerivL j u)) := by
  rw [partialDerivL_ofRealW1p0L, imPartL, gradient_scalarPartW1p0L, proj_coordsToEuclideanVecL,
    scalarMapCoordsL_apply]

/-- Real-and-imaginary decomposition `u = ι_ℝ(Re u) + I • ι_ℝ(Im u)` in `H¹₀(Ω; 𝕂)`. -/
theorem ofRealW1p0L_rePartL_add_I_smul_imPartL (u : SobolevH10 𝕂 Ω) :
    ofRealW1p0L (𝕂 := 𝕂) (rePartL u) +
      (RCLike.I : 𝕂) • ofRealW1p0L (𝕂 := 𝕂) (imPartL u) = u :=
  ext_jet
    ((congrArg₂ (· + ·) (valueL_ofRealW1p0L_rePartL u)
      (congrArg ((RCLike.I : 𝕂) • ·) (valueL_ofRealW1p0L_imPartL u))).trans
      (ofReal_re_add_I_smul_ofReal_im_lp (valueL u)))
    (fun j ↦ (congrArg₂ (· + ·) (partialDerivL_ofRealW1p0L_rePartL u j)
      (congrArg ((RCLike.I : 𝕂) • ·) (partialDerivL_ofRealW1p0L_imPartL u j))).trans
      (ofReal_re_add_I_smul_ofReal_im_lp (partialDerivL j u)))

private lemma ofRealW1p0L_rePartL_real (u : SobolevH10 ℝ Ω) :
    ofRealW1p0L (𝕂 := ℝ) (rePartL u) = u := by
  refine ext_jet ?_ fun j ↦ ?_
  · rw [valueL_ofRealW1p0L_rePartL]
    have h := ofReal_re_add_I_smul_ofReal_im_lp (Ω := Ω) (𝕂 := ℝ) (valueL u)
    rw [RCLike.I_to_real, zero_smul, add_zero] at h
    exact h
  · rw [partialDerivL_ofRealW1p0L_rePartL]
    have h := ofReal_re_add_I_smul_ofReal_im_lp (Ω := Ω) (𝕂 := ℝ) (partialDerivL j u)
    rw [RCLike.I_to_real, zero_smul, add_zero] at h
    exact h

@[simp]
theorem rePartL_ofRealW1p0L (u : TauCeti.W1p0 volume Ω 2) :
    rePartL (ofRealW1p0L (𝕂 := 𝕂) u) = u := by
  let J : TauCeti.Sobolev1JetLp volume Ω 2 := (u : TauCeti.W1p volume Ω 2)
  have hcomp (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g) = g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(RCLike.reCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL
        ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 _ g),
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL g] with x h1 h2
    rw [h1, h2, RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.ofReal_re]
  apply Subtype.ext
  apply Subtype.ext
  apply TauCeti.Sobolev1JetLp.ext
  · change TauCeti.Sobolev1JetLp.value
      (scalarMapJetL (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J)) =
      TauCeti.Sobolev1JetLp.value J
    rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.value_assembleJetLp]
    change (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 _ (ofRealJetL (𝕂 := 𝕂) J).fst = _
    rw [ofRealJetL_fst]
    exact hcomp _
  · change TauCeti.Sobolev1JetLp.gradient
      (scalarMapJetL (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J)) =
      TauCeti.Sobolev1JetLp.gradient J
    rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.gradient_assembleJetLp]
    have hcoords : scalarMapCoordsL (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J).snd =
        euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) := by
      refine PiLp.ext fun j ↦ ?_
      change (RCLike.reCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 _ ((ofRealJetL (𝕂 := 𝕂) J).snd j) = _
      rw [ofRealJetL_snd_apply, euclideanVecToCoordsL_apply]
      exact hcomp _
    change coordsToEuclideanVecL
      (scalarMapCoordsL (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J).snd) = _
    rw [hcoords]
    apply Lp.ext_iff.mpr
    have hsum := lp_coeFn_finset_sum Finset.univ fun j : Fin n ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) j)
    have hcoord : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
          (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) j)) x =
          (TauCeti.Sobolev1JetLp.gradient J x j) • basisCoord j := fun j ↦ by
      filter_upwards [(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).coeFn_compLpL
          (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) j),
        (EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLpL
          (TauCeti.Sobolev1JetLp.gradient J)] with x h1 h2
      rw [h1, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        euclideanVecToCoordsL_apply, h2]
      rfl
    rw [← Filter.eventually_all] at hcoord
    filter_upwards [hsum, hcoord] with x hx1 hx2
    have hc : coordsToEuclideanVecL (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J)) =
        ∑ j : Fin n,
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
            (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) j) := by
      simp [coordsToEuclideanVecL]
    rw [hc, hx1]
    ext k
    have heq : (∑ j : Fin n,
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (basisCoord j)).compLpL 2 _
          (euclideanVecToCoordsL (TauCeti.Sobolev1JetLp.gradient J) j)) x) =
        ∑ j : Fin n, (TauCeti.Sobolev1JetLp.gradient J x j) • basisCoord j :=
      Finset.sum_congr rfl fun j _ ↦ hx2 j
    rw [heq]
    simp [basisCoord, Pi.single_apply]

@[simp]
theorem imPartL_ofRealW1p0L (u : TauCeti.W1p0 volume Ω 2) :
    imPartL (ofRealW1p0L (𝕂 := 𝕂) u) = 0 := by
  let J : TauCeti.Sobolev1JetLp volume Ω 2 := (u : TauCeti.W1p volume Ω 2)
  have hcomp (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
        ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) g) = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [(RCLike.imCLM : 𝕂 →L[ℝ] ℝ).coeFn_compLpL
        ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).compLpL 2 _ g),
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂).coeFn_compLpL g,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x h1 h2 h0
    rw [h1, h2, h0, Pi.zero_apply, RCLike.ofRealCLM_apply, RCLike.imCLM_apply, RCLike.ofReal_im]
  apply Subtype.ext
  apply Subtype.ext
  apply TauCeti.Sobolev1JetLp.ext
  · change TauCeti.Sobolev1JetLp.value
      (scalarMapJetL (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J)) =
      TauCeti.Sobolev1JetLp.value (0 : TauCeti.Sobolev1JetLp volume Ω 2)
    rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.value_assembleJetLp,
      ← TauCeti.Sobolev1JetLp.valueL_apply, map_zero]
    change (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 _ (ofRealJetL (𝕂 := 𝕂) J).fst = 0
    rw [ofRealJetL_fst]
    exact hcomp _
  · change TauCeti.Sobolev1JetLp.gradient
      (scalarMapJetL (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J)) =
      TauCeti.Sobolev1JetLp.gradient (0 : TauCeti.Sobolev1JetLp volume Ω 2)
    rw [scalarMapJetL, ContinuousLinearMap.comp_apply, TauCeti.gradient_assembleJetLp,
      ← TauCeti.Sobolev1JetLp.gradientL_apply, map_zero]
    have hcoords : scalarMapCoordsL (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J).snd = 0 := by
      refine PiLp.ext fun j ↦ ?_
      change (RCLike.imCLM : 𝕂 →L[ℝ] ℝ).compLpL 2 _ ((ofRealJetL (𝕂 := 𝕂) J).snd j) = 0
      rw [ofRealJetL_snd_apply]
      exact hcomp _
    change coordsToEuclideanVecL
      (scalarMapCoordsL (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (ofRealJetL (𝕂 := 𝕂) J).snd) = 0
    rw [hcoords, map_zero]

/-- Surjective `ℝ`-linear isometry `H¹₀(Ω; ℝ) ≃ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2`. -/
def equivW1p0Real : SobolevH10 ℝ Ω ≃ₗᵢ[ℝ] TauCeti.W1p0 volume Ω 2 where
  toFun := rePartL
  invFun := ofRealW1p0L (𝕂 := ℝ)
  left_inv := ofRealW1p0L_rePartL_real
  right_inv := rePartL_ofRealW1p0L
  map_add' := map_add rePartL
  map_smul' := map_smul rePartL
  norm_map' u := by
    conv_rhs => rw [← ofRealW1p0L_rePartL_real u, ofRealW1p0L_apply, LinearIsometry.norm_map]
    rfl

@[simp]
theorem equivW1p0Real_symm_apply (u : TauCeti.W1p0 volume Ω 2) :
    equivW1p0Real.symm u = ofRealW1p0L (𝕂 := ℝ) u := by rfl

@[simp]
theorem equivW1p0Real_apply (u : SobolevH10 ℝ Ω) :
    equivW1p0Real u = rePartL u := by rfl

/-- `H¹₀(Ω; 𝕂)` is nontrivial whenever `Ω` is nonempty. -/
theorem nontrivial_of_nonempty (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Nontrivial (SobolevH10 𝕂 Ω) := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := Ω) (p := 2) hne
  refine ⟨0, ofRealW1p0L (𝕂 := 𝕂) w, fun h0 ↦ hw ?_⟩
  have hw0 : w = 0 := by
    have h := congrArg (rePartL (𝕂 := 𝕂) (Ω := Ω)) h0.symm
    rw [rePartL_ofRealW1p0L, map_zero] at h
    exact h
  subst hw0
  rw [← TauCeti.W1p0.valueL_apply, map_zero]

end RealBridge

end SobolevH10

/-! ### Vector Space `H¹₀(Ω; 𝕂ⁿ)`, Weak Divergence, Anti-Dual `H⁻¹(Ω; 𝕂)`, and Weak Gradient -/

variable (𝕂 Ω) in
/-- Vector-valued zero-boundary Hilbert Sobolev space `H¹₀(Ω; 𝕂ⁿ) := Fin n →_2 H¹₀(Ω; 𝕂)`. -/
abbrev SobolevH10Vec : Type _ :=
  PiLp 2 (fun _ : Fin n ↦ SobolevH10 𝕂 Ω)

variable (𝕂 Ω) in
/-- Continuous conjugate-linear anti-dual space `H⁻¹(Ω; 𝕂) := H¹₀(Ω; 𝕂) →L⋆[𝕂] 𝕂`. -/
abbrev SobolevHMinus1 : Type _ :=
  SobolevH10 𝕂 Ω →L⋆[𝕂] 𝕂

/-- Continuous `𝕂`-linear weak divergence operator `div : H¹₀(Ω; 𝕂ⁿ) →L[𝕂] L²(Ω; 𝕂)`. -/
def sobolevDivH10L :
    SobolevH10Vec 𝕂 Ω →L[𝕂] Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  ∑ j : Fin n,
    (SobolevH10.partialDerivL j).comp
      (PiLp.proj (𝕜 := 𝕂) 2 (fun _ : Fin n ↦ SobolevH10 𝕂 Ω) j)

@[simp]
theorem sobolevDivH10L_apply (u : SobolevH10Vec 𝕂 Ω) :
    sobolevDivH10L u = ∑ j : Fin n, SobolevH10.partialDerivL j (u j) := by
  simp [sobolevDivH10L]

/-- On any finite-measure open set `Ω ⊆ ℝⁿ`, every `u ∈ H¹₀(Ω; 𝕂ⁿ)` has zero-mean divergence. -/
theorem integral_sobolevDivH10L_eq_zero
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤) (u : SobolevH10Vec 𝕂 Ω) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (sobolevDivH10L u : EuclideanSpace ℝ (Fin n) → 𝕂) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using hfin⟩
  let oneLp := Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : 𝕂)
  have hint_eq (g : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (g : _ → 𝕂) x) = ⟪oneLp, g⟫_𝕂 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : 𝕂)] with x hx
    rw [hx]; simp [RCLike.inner_apply]
  rw [hint_eq, sobolevDivH10L_apply, inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let S : Set (SobolevH10 𝕂 Ω) := {v | ⟪oneLp, SobolevH10.partialDerivL j v⟫_𝕂 = 0}
  have hS : IsClosed S :=
    isClosed_eq ((innerSL 𝕂 oneLp).continuous.comp (SobolevH10.partialDerivL j).continuous)
      continuous_const
  refine hS.closure_subset_iff.mpr ?_ (SobolevH10.denseRange_ofTestCLM (u j))
  rintro _ ⟨φ, rfl⟩
  let dφ : 𝓓(Ω, 𝕂) := ∂_{basisCoord j} φ
  change ⟪oneLp, SobolevH10.partialDerivL j (SobolevH10.ofTestCLM φ)⟫_𝕂 = 0
  rw [SobolevH10.partialDerivL_ofTestCLM, ← basisCoord_eq, ← hint_eq]
  change (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (testFunLp2 dφ : _ → 𝕂) x) = 0
  have h1 : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (testFunLp2 dφ : _ → 𝕂) x) =
      ∫ x : EuclideanSpace ℝ (Fin n), (dφ : EuclideanSpace ℝ (Fin n) → 𝕂) x := by
    refine (integral_congr_ae (testFunLp2_apply_ae dφ)).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (dφ.tsupport_subset hm))
  rw [h1]
  simp_rw [dφ, TestFunction.lineDerivOp_apply]
  exact integral_lineDeriv_test_eq_zero φ (basisCoord j)

/-- Continuous `𝕂`-linear Gelfand embedding `L²(Ω; 𝕂) →L[𝕂] H⁻¹(Ω; 𝕂)` given by
`sobolevGelfandL f u = ⟪valueL u, f⟫_𝕂`. -/
def sobolevGelfandL :
    Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[𝕂] SobolevHMinus1 𝕂 Ω :=
  ((ContinuousLinearMap.compSL (SobolevH10 𝕂 Ω)
      (Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 𝕂
      (RingHom.id 𝕂) (starRingEnd 𝕂)).flip (SobolevH10.valueL (𝕂 := 𝕂) (Ω := Ω))).comp
    (innerSLFlip 𝕂)

@[simp]
theorem sobolevGelfandL_apply
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (u : SobolevH10 𝕂 Ω) :
    sobolevGelfandL f u = ⟪SobolevH10.valueL u, f⟫_𝕂 := by rfl

namespace SobolevHMinus1

/-- `𝕂`-linear distributional embedding `H⁻¹(Ω; 𝕂) →ₗ[𝕂] 𝓓'(Ω; 𝕂)` restricting along
`SobolevH10.ofRealTestCLM`. -/
def toDistribution : SobolevHMinus1 𝕂 Ω →ₗ[𝕂] 𝓓'(Ω, 𝕂) where
  toFun ℓ :=
    { toFun := fun φ ↦ ℓ (SobolevH10.ofRealTestCLM (𝕂 := 𝕂) φ)
      map_add' := fun φ ψ ↦ by simp [map_add]
      map_smul' := fun r φ ↦ by
        simp only [RingHom.id_apply, map_smul, RCLike.real_smul_eq_coe_smul (K := 𝕂),
          ℓ.map_smulₛₗ, RCLike.conj_ofReal]
      cont := ℓ.continuous.comp (SobolevH10.ofRealTestCLM (𝕂 := 𝕂)).continuous }
  map_add' ℓ₁ ℓ₂ := by ext φ; rfl
  map_smul' c ℓ := by ext φ; rfl

@[simp]
theorem toDistribution_apply (ℓ : SobolevHMinus1 𝕂 Ω) (φ : 𝓓(Ω, ℝ)) :
    toDistribution ℓ φ = ℓ (SobolevH10.ofRealTestCLM (𝕂 := 𝕂) φ) := by rfl

/-- `toDistribution : H⁻¹(Ω; 𝕂) →ₗ[𝕂] 𝓓'(Ω; 𝕂)` is injective. -/
theorem toDistribution_injective :
    Function.Injective (toDistribution (𝕂 := 𝕂) (Ω := Ω)) := by
  intro ℓ₁ ℓ₂ h12
  have hℓ : toDistribution (ℓ₁ - ℓ₂) = 0 := by rw [map_sub, h12, sub_self]
  suffices h0 : ℓ₁ - ℓ₂ = 0 by exact sub_eq_zero.mp h0
  set ℓ := ℓ₁ - ℓ₂
  have hreal : ∀ φ : 𝓓(Ω, ℝ), ℓ (SobolevH10.ofRealTestCLM (𝕂 := 𝕂) φ) = 0 := fun φ ↦ by
    have h := DFunLike.congr_fun hℓ φ
    simpa using h
  have htest : ∀ ψ : 𝓓(Ω, 𝕂), ℓ (SobolevH10.ofTestCLM ψ) = 0 := fun ψ ↦ by
    have hdecomp : ψ =
        TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂)
            (TestFunction.postcompCLM (RCLike.reCLM : 𝕂 →L[ℝ] ℝ) ψ) +
          (RCLike.I : 𝕂) • TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂)
            (TestFunction.postcompCLM (RCLike.imCLM : 𝕂 →L[ℝ] ℝ) ψ) := by
      ext x
      change ψ x = (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) ((RCLike.reCLM : 𝕂 →L[ℝ] ℝ) (ψ x)) +
        (RCLike.I : 𝕂) * (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) ((RCLike.imCLM : 𝕂 →L[ℝ] ℝ) (ψ x))
      simp only [RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.imCLM_apply,
        mul_comm (RCLike.I : 𝕂)]
      exact (RCLike.re_add_im (ψ x)).symm
    rw [hdecomp, map_add, map_smul, map_add, ℓ.map_smulₛₗ,
      ← SobolevH10.ofRealTestCLM_apply, ← SobolevH10.ofRealTestCLM_apply,
      hreal _, hreal _, smul_zero, add_zero]
  ext u
  let S : Set (SobolevH10 𝕂 Ω) := {v | ℓ v = 0}
  have hS : IsClosed S := isClosed_eq ℓ.continuous continuous_const
  exact hS.closure_subset_iff.mpr (by rintro _ ⟨ψ, rfl⟩; exact htest ψ)
    (SobolevH10.denseRange_ofTestCLM u)

/-- `toDistribution (sobolevGelfandL f)` equals the regular distribution `Distribution.ofFun`. -/
theorem toDistribution_sobolevGelfandL
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    toDistribution (sobolevGelfandL f) =
      Distribution.ofFun Ω (f : EuclideanSpace ℝ (Fin n) → 𝕂) volume ⊤ := by
  have hloc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin n) → 𝕂)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    Lp.locallyIntegrableOn f one_le_two
  ext φ
  rw [toDistribution_apply, sobolevGelfandL_apply, SobolevH10.ofRealTestCLM_apply,
    SobolevH10.valueL_ofTestCLM, ← integral_real_test_smul_eq_inner φ f,
    Distribution.ofFun_apply hloc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
    simp [h0]

/-- `H⁻¹(Ω; 𝕂)` is nontrivial whenever `Ω` is nonempty. -/
theorem nontrivial_of_nonempty (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    Nontrivial (SobolevHMinus1 𝕂 Ω) := by
  have : Nontrivial (SobolevH10 𝕂 Ω) := SobolevH10.nontrivial_of_nonempty hne
  obtain ⟨u, hu⟩ := exists_ne (0 : SobolevH10 𝕂 Ω)
  refine ⟨0, sobolevGelfandL (SobolevH10.valueL u), fun h0 ↦ hu ?_⟩
  have hval : SobolevH10.valueL u = 0 := by
    have hdist : Distribution.ofFun Ω (SobolevH10.valueL u : _ → 𝕂) volume ⊤ = 0 := by
      rw [← toDistribution_sobolevGelfandL, ← h0, map_zero]
    exact Lp.ext_iff.mpr ((Distribution.ofFun_injective (n := ⊤)
      (Lp.locallyIntegrableOn (SobolevH10.valueL u) one_le_two) (locallyIntegrableOn_const 0)
      (hdist.trans Distribution.ofFun_zero.symm)).trans
      (Lp.coeFn_zero 𝕂 2 _).symm)
  exact SobolevH10.valueL_injective (hval.trans (map_zero SobolevH10.valueL).symm)

end SobolevHMinus1

/-- `sobolevGelfandL : L²(Ω; 𝕂) →L[𝕂] H⁻¹(Ω; 𝕂)` is injective. -/
theorem sobolevGelfandL_injective :
    Function.Injective (sobolevGelfandL (𝕂 := 𝕂) (Ω := Ω)) := by
  intro f g hfg
  have hdist : Distribution.ofFun Ω (f : _ → 𝕂) volume ⊤ =
      Distribution.ofFun Ω (g : _ → 𝕂) volume ⊤ := by
    rw [← SobolevHMinus1.toDistribution_sobolevGelfandL,
      ← SobolevHMinus1.toDistribution_sobolevGelfandL, hfg]
  exact Lp.ext_iff.mpr (Distribution.ofFun_injective (n := ⊤)
    (Lp.locallyIntegrableOn f one_le_two) (Lp.locallyIntegrableOn g one_le_two) hdist)

/-- Continuous `𝕂`-linear `j`-th weak partial derivative `∂_j : L²(Ω; 𝕂) →L[𝕂] H⁻¹(Ω; 𝕂)`. -/
def sobolevHMinus1PartialL (j : Fin n) :
    Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[𝕂] SobolevHMinus1 𝕂 Ω :=
  -(((ContinuousLinearMap.compSL (SobolevH10 𝕂 Ω)
      (Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) 𝕂
      (RingHom.id 𝕂) (starRingEnd 𝕂)).flip
      (SobolevH10.partialDerivL (𝕂 := 𝕂) (Ω := Ω) j)).comp (innerSLFlip 𝕂))

@[simp]
theorem sobolevHMinus1PartialL_apply (j : Fin n)
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (u : SobolevH10 𝕂 Ω) :
    sobolevHMinus1PartialL j f u = -⟪SobolevH10.partialDerivL j u, f⟫_𝕂 := by rfl

/-- Continuous `𝕂`-linear weak gradient `grad : L²(Ω; 𝕂) →L[𝕂] (Fin n → H⁻¹(Ω; 𝕂))`. -/
def sobolevHMinus1GradL :
    Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[𝕂]
      (Fin n → SobolevHMinus1 𝕂 Ω) :=
  ContinuousLinearMap.pi fun j : Fin n ↦ sobolevHMinus1PartialL j

@[simp]
theorem sobolevHMinus1GradL_apply
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (j : Fin n) :
    sobolevHMinus1GradL f j = sobolevHMinus1PartialL j f := by rfl

/-- Distributional compatibility: `toDistribution (sobolevHMinus1PartialL j f)` is the `j`-th
distributional partial derivative of `Distribution.ofFun Ω f`. -/
theorem SobolevHMinus1.toDistribution_sobolevHMinus1PartialL (j : Fin n)
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    SobolevHMinus1.toDistribution (sobolevHMinus1PartialL j f) =
      ∂_{EuclideanSpace.single j (1 : ℝ)}
        (Distribution.ofFun Ω (f : EuclideanSpace ℝ (Fin n) → 𝕂) volume ⊤) := by
  have hloc : LocallyIntegrableOn (f : EuclideanSpace ℝ (Fin n) → 𝕂)
      (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
    Lp.locallyIntegrableOn f one_le_two
  ext φ
  rw [SobolevHMinus1.toDistribution_apply, sobolevHMinus1PartialL_apply,
    SobolevH10.ofRealTestCLM_apply, SobolevH10.partialDerivL_ofTestCLM, ← basisCoord_eq,
    Distribution.lineDerivOp_apply_apply, map_neg, Distribution.ofFun_apply hloc, neg_inj]
  have hpost : (∂_{basisCoord j}
      (TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) φ) : 𝓓(Ω, 𝕂)) =
      TestFunction.postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (∂_{basisCoord j} φ) :=
    TestFunction.lineDerivCLM_postcompCLM (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕂) (basisCoord j) φ
  rw [hpost, ← integral_real_test_smul_eq_inner (∂_{basisCoord j} φ) f]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have h0 : (∂_{basisCoord j} φ : 𝓓(Ω, ℝ)) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hx ((∂_{basisCoord j} φ : 𝓓(Ω, ℝ)).tsupport_subset hm)
    simp [h0]

/-- Negative-adjoint identity between `sobolevHMinus1GradL` and `sobolevDivH10L`:
`∑ j, sobolevHMinus1GradL f j (u j) = -⟪sobolevDivH10L u, f⟫_𝕂`. -/
theorem sum_sobolevHMinus1PartialL_apply
    (f : Lp 𝕂 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u : SobolevH10Vec 𝕂 Ω) :
    ∑ j : Fin n, sobolevHMinus1PartialL j f (u j) = -⟪sobolevDivH10L u, f⟫_𝕂 := by
  simp [sobolevHMinus1PartialL_apply, sobolevDivH10L_apply, sum_inner]

end JetAndH10

end MeasureTheory
