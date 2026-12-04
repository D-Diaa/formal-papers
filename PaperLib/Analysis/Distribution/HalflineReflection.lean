module

public import PaperLib.Analysis.Distribution.Homogeneous.Dilation
public import PaperLib.Analysis.Distribution.PointSupport
public import PaperLib.Analysis.Wave.AcousticOperator

import PaperLib.Analysis.Distribution.Leibniz

/-!
# Half-Line Reflection Calculus and Negative Heaviside Distribution

This module develops reflection intertwining rules for test functions and distributions on `ℝ^d`
and `ℝ`, together with coordinate multiplication on point-supported Dirac derivatives at `0` and
the negative-halfline Heaviside step distribution `θ_-` on `(⊤ : Opens ℝ)`:

1. **Test-function and distributional reflection intertwining**: commutation of
   `TestFunction.reflectCLM` and `Distribution.reflectCLM` with `lineDerivOp`, `tsupport`,
   `smulLeftCLM`, `mapCLM`, `delta`, `deltaDeriv`, `deltaDerivSMul`, and regular distributions
   `ofFun`.
2. **Coordinate multiplication on Dirac derivatives at the origin**:
   `Distribution.smulLeftCLM_id_deltaDerivSMul_zero` (together with `_zero` and `_succ` forms),
   evaluating `t • δ_0^{(0)} = 0` and `t • δ_0^{(k+1)} = -(k + 1) δ_0^{(k)}` on any `Ω : Opens ℝ`.
3. **Negative-halfline Heaviside distribution**: `Distribution.heavisideNeg`, its pairing
   `heavisideNeg φ = ∫ t < 0, φ(t) dt`, the partition of unity
   `heavisideDist + heavisideNeg = 1`, `∂_1 heavisideNeg = -δ_0`, and a non-vacuity witness.

All results are proved under standard Lean axioms.

## Main declarations

* `TestFunction.reflectCLM_lineDerivOp`, `TestFunction.tsupport_reflectCLM`,
  `TestFunction.smulLeftCLM_reflectCLM`, `TestFunction.reflectCLM_smulLeftCLM`,
  `TestFunction.smulLeftCLM_id_reflectCLM`: test-function reflection identities.
* `Distribution.reflectCLM_mapCLM`, `Distribution.smulLeftCLM_reflectCLM`,
  `Distribution.reflectCLM_smulLeftCLM`, `Distribution.mapsTo_neg_top_real`,
  `Distribution.smulLeftCLM_id_reflectCLM`, `Distribution.reflectCLM_delta`,
  `Distribution.reflectCLM_deltaDeriv_zero`, `Distribution.reflectCLM_deltaDerivSMul_zero`,
  `Distribution.mapCLM_ofRealCLM_deltaDeriv`, `Distribution.reflectCLM_ofFun`: distributional
  reflection intertwining identities.
* `Distribution.smulLeftCLM_id_deltaDerivSMul_zero`,
  `Distribution.smulLeftCLM_id_deltaDerivSMul_zero_zero`,
  `Distribution.smulLeftCLM_id_deltaDerivSMul_zero_succ`: coordinate multiplication on Dirac
  derivatives at `0`.
* `Distribution.heavisideNeg`, `Distribution.heavisideNeg_def`,
  `Distribution.heavisideNeg_apply`, `Distribution.heavisideDist_add_heavisideNeg`,
  `Distribution.lineDerivOp_heavisideNeg`, `Distribution.heavisideNeg_ne_zero`: negative-halfline
  Heaviside step distribution and properties.

## Source correspondence

* Lars Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer
  (1990), Sections 3.1–3.2.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### Reflection Intertwining on Test Functions and Distributions -/

namespace TestFunction

section Reflection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- Reflecting a directional derivative of a test function negates the derivative of the reflected
test function: `reflectCLM hΩ (∂_{v} φ) = -∂_{v} (reflectCLM hΩ φ)`. -/
theorem reflectCLM_lineDerivOp (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓(Ω, F)) (v : E) :
    reflectCLM hΩ (∂_{v} φ) = -∂_{v} (reflectCLM hΩ φ) := by
  rw [lineDerivOp_reflectCLM, neg_neg]

/-- Topological support of a reflected test function:
`tsupport (reflectCLM hΩ φ) = Neg.neg ⁻¹' tsupport φ`. -/
theorem tsupport_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (φ : 𝓓^{n}(Ω, F)) :
    tsupport (reflectCLM hΩ φ : E → F) = Neg.neg ⁻¹' tsupport (φ : E → F) := by
  have hcoe : (reflectCLM hΩ φ : E → F) = (φ : E → F) ∘ (Homeomorph.neg E) := by
    ext x
    simp
  rw [hcoe, tsupport_comp_eq_preimage]
  rfl

/-- Smooth multiplication of a reflected test function intertwines with precomposing the multiplier
by negation: `g • reflectCLM hΩ φ = reflectCLM hΩ ((g ∘ Neg.neg) • φ)`. -/
theorem smulLeftCLM_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) {g : E → ℝ}
    (hg : ContDiff ℝ n g) (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLM hg (reflectCLM hΩ φ) =
      reflectCLM hΩ (smulLeftCLM (hg.comp contDiff_neg) φ) := by
  ext x
  simp

/-- Reflecting a smoothly multiplied test function pulls back the multiplier along negation:
`reflectCLM hΩ (g • φ) = (g ∘ Neg.neg) • reflectCLM hΩ φ`. -/
theorem reflectCLM_smulLeftCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) {g : E → ℝ}
    (hg : ContDiff ℝ n g) (φ : 𝓓^{n}(Ω, F)) :
    reflectCLM hΩ (smulLeftCLM hg φ) =
      smulLeftCLM (hg.comp contDiff_neg) (reflectCLM hΩ φ) := by
  ext x
  simp

end Reflection

section RealLineReflection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens ℝ} {n : ℕ∞}

/-- On the real line, coordinate multiplication `t ↦ t • ψ t` anticommutes with reflection on test
functions. -/
theorem smulLeftCLM_id_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLM contDiff_id (reflectCLM hΩ φ) = -reflectCLM hΩ (smulLeftCLM contDiff_id φ) := by
  ext t
  simp

end RealLineReflection

end TestFunction

namespace Distribution

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}
  {F F' : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
  [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']

/-- Distributional reflection commutes with continuous linear postcomposition `mapCLM`. -/
theorem reflectCLM_mapCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) (A : F →L[ℝ] F')
    (T : 𝓓'^{n}(Ω, F)) :
    reflectCLM hΩ (mapCLM A T) = mapCLM A (reflectCLM hΩ T) := by
  ext φ
  simp

/-- Smooth multiplication of a reflected distribution pulls back the multiplier along negation:
`g • reflectCLM hΩ T = reflectCLM hΩ ((g ∘ Neg.neg) • T)`. -/
theorem smulLeftCLM_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) {g : E → ℝ}
    (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM hg (reflectCLM hΩ T) =
      reflectCLM hΩ (smulLeftCLM (hg.comp contDiff_neg) T) := by
  ext φ
  rw [smulLeftCLM_apply, reflectCLM_apply, reflectCLM_apply, smulLeftCLM_apply,
    TestFunction.reflectCLM_smulLeftCLM]

/-- Reflecting a smoothly multiplied distribution pulls back the multiplier along negation:
`reflectCLM hΩ (g • T) = (g ∘ Neg.neg) • reflectCLM hΩ T`. -/
theorem reflectCLM_smulLeftCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set E) Ω) {g : E → ℝ}
    (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, F)) :
    reflectCLM hΩ (smulLeftCLM hg T) =
      smulLeftCLM (hg.comp contDiff_neg) (reflectCLM hΩ T) := by
  ext φ
  rw [reflectCLM_apply, smulLeftCLM_apply, smulLeftCLM_apply, reflectCLM_apply,
    TestFunction.smulLeftCLM_reflectCLM]

end Reflection

section RealLineReflection

variable {Ω : Opens ℝ} {n : ℕ∞} {F : Type*} [AddCommGroup F] [Module ℝ F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- The whole real line `(⊤ : Opens ℝ)` is invariant under negation. -/
theorem mapsTo_neg_top_real :
    Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ) (⊤ : Opens ℝ) :=
  fun _ _ ↦ trivial

/-- On the real line, coordinate multiplication `t ↦ t` anticommutes with distributional
reflection: `t • reflectCLM hΩ T = -reflectCLM hΩ (t • T)`. -/
theorem smulLeftCLM_id_reflectCLM (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM contDiff_id (reflectCLM hΩ T) = -reflectCLM hΩ (smulLeftCLM contDiff_id T) := by
  ext φ
  rw [smulLeftCLM_apply, neg_apply, reflectCLM_apply, reflectCLM_apply, smulLeftCLM_apply,
    TestFunction.smulLeftCLM_id_reflectCLM, map_neg, neg_neg]

/-- Reflecting a Dirac point mass at `a : ℝ` on a symmetric open set `Ω ⊆ ℝ` yields `delta (-a)`. -/
theorem reflectCLM_delta (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) (a : ℝ) :
    reflectCLM hΩ (delta a : 𝓓'^{n}(Ω, ℝ)) = delta (-a) := by
  ext φ
  simp

/-- Reflecting `deltaDeriv 0 k` on a symmetric open set `Ω ⊆ ℝ` scales by `(-1)^k`. -/
theorem reflectCLM_deltaDeriv_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) (k : ℕ) :
    reflectCLM hΩ (deltaDeriv 0 k : 𝓓'(Ω, ℝ)) = (-1 : ℝ) ^ k • deltaDeriv 0 k := by
  induction k with
  | zero => simpa using reflectCLM_delta (n := ⊤) hΩ 0
  | succ k ih =>
    rw [deltaDeriv_succ, reflectCLM_lineDerivOp, ih, LineDeriv.lineDerivOp_smul,
      lineDerivOp_one_deltaDeriv, pow_succ', neg_one_mul, neg_smul]

/-- Reflecting `deltaDerivSMul 0 k c` on a symmetric open set `Ω ⊆ ℝ` scales by `(-1)^k`. -/
theorem reflectCLM_deltaDerivSMul_zero (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) (k : ℕ) (c : F) :
    reflectCLM hΩ (deltaDerivSMul 0 k c : 𝓓'(Ω, F)) = (-1 : ℝ) ^ k • deltaDerivSMul 0 k c := by
  rw [deltaDerivSMul_def, reflectCLM_mapCLM, reflectCLM_deltaDeriv_zero, map_smul]

/-- Complexifying `deltaDeriv a k` via `mapCLM Complex.ofRealCLM` produces
`deltaDerivSMul a k (1 : ℂ)`. -/
theorem mapCLM_ofRealCLM_deltaDeriv (a : ℝ) (k : ℕ) :
    mapCLM Complex.ofRealCLM (deltaDeriv a k : 𝓓'(Ω, ℝ)) = deltaDerivSMul a k (1 : ℂ) := by
  ext φ
  simp [Complex.real_smul]

/-- Reflecting a regular distribution `ofFun Ω f volume n` on a symmetric open subset `Ω ⊆ ℝ`
produces `ofFun Ω (f ∘ Neg.neg) volume n`. -/
theorem reflectCLM_ofFun {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hΩ : Set.MapsTo Neg.neg (Ω : Set ℝ) Ω) {f : ℝ → G}
    (hf : LocallyIntegrableOn f Ω volume) :
    reflectCLM hΩ (ofFun Ω f volume n) = ofFun Ω (fun t ↦ f (-t)) volume n := by
  have hdet : |(LinearMap.det ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ))|⁻¹ = 1 := by
    change |LinearMap.det (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)|⁻¹ = 1
    rw [show (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, LinearMap.det_id]
    simp
  have hcomp := compCLMOfContinuousLinearEquiv_ofFun
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ) (hΩ.congr fun _ _ ↦ rfl) volume (n := n) hf
  rw [compCLMOfContinuousLinearEquiv_eq_smul_transportCLM, hdet, one_smul] at hcomp
  exact hcomp

/-- Coordinate multiplication `t ↦ t` annihilates the zeroth Dirac term `deltaDerivSMul 0 0 c`. -/
theorem smulLeftCLM_id_deltaDerivSMul_zero_zero (c : F) :
    smulLeftCLM contDiff_id (deltaDerivSMul (0 : ℝ) 0 c : 𝓓'(Ω, F)) = 0 := by
  rw [deltaDerivSMul_def, deltaDeriv_zero, ← mapCLM_smulLeftCLM_leibniz,
    smulLeftCLM_delta_eq_zero contDiff_id rfl, map_zero]

/-- Coordinate multiplication `t ↦ t` lowers `deltaDerivSMul 0 (k + 1) c`:
`t • deltaDerivSMul 0 (k + 1) c = -(k + 1 : ℝ) • deltaDerivSMul 0 k c`. -/
theorem smulLeftCLM_id_deltaDerivSMul_zero_succ (k : ℕ) (c : F) :
    smulLeftCLM contDiff_id (deltaDerivSMul (0 : ℝ) (k + 1) c : 𝓓'(Ω, F)) =
      -((k + 1 : ℝ) • deltaDerivSMul (0 : ℝ) k c) := by
  have hcongr : ∀ T : 𝓓'(Ω, ℝ),
      smulLeftCLM (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) id) T =
        smulLeftCLM (contDiff_id.sub contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ ↦ x - 0)
          T := by
    intro T
    ext φ
    simp [smulLeftCLM_apply]
  rw [deltaDerivSMul_def, ← mapCLM_smulLeftCLM_leibniz, deltaDeriv_def, hcongr,
    smulLeftCLM_sub_iterate_lineDerivOp_succ_delta 0 k, map_neg, map_smul, ← deltaDeriv_def,
    ← deltaDerivSMul_def]

/-- Coordinate multiplication `t ↦ t` acts on `deltaDerivSMul 0 k c` by `0` when `k = 0` and by
`-(k : ℝ) • deltaDerivSMul 0 (k - 1) c` when `k ≥ 1`. -/
theorem smulLeftCLM_id_deltaDerivSMul_zero (k : ℕ) (c : F) :
    smulLeftCLM contDiff_id (deltaDerivSMul (0 : ℝ) k c : 𝓓'(Ω, F)) =
      match k with
      | 0 => 0
      | k + 1 => -((k + 1 : ℝ) • deltaDerivSMul (0 : ℝ) k c) := by
  cases k with
  | zero => exact smulLeftCLM_id_deltaDerivSMul_zero_zero c
  | succ k => exact smulLeftCLM_id_deltaDerivSMul_zero_succ k c

end RealLineReflection

/-! ### Negative-Halfline Heaviside Distribution -/

section HeavisideNeg

/-- The negative-halfline Heaviside step distribution `θ_- : 𝓓'((⊤ : Opens ℝ), ℂ)`, defined by
reflecting `PaperLib.heavisideDist` so that `θ_-(φ) = ∫_{t < 0} φ(t) dt`. -/
def heavisideNeg : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  reflectCLM mapsTo_neg_top_real PaperLib.heavisideDist

/-- Definitional unfolding of `Distribution.heavisideNeg` as the reflection of
`PaperLib.heavisideDist`. -/
theorem heavisideNeg_def :
    heavisideNeg = reflectCLM mapsTo_neg_top_real PaperLib.heavisideDist := by
  rfl

/-- Evaluation of `Distribution.heavisideNeg` on a real test function `φ`:
`heavisideNeg φ = ∫ t in Set.Iio 0, (φ t : ℂ)`. -/
@[simp, grind =]
theorem heavisideNeg_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    heavisideNeg φ = ∫ t in Set.Iio (0 : ℝ), (φ t : ℂ) := by
  rw [heavisideNeg_def, reflectCLM_apply, PaperLib.heavisideDist_apply]
  have hind1 : ∫ t in Set.Ici (0 : ℝ), ((TestFunction.reflectCLM mapsTo_neg_top_real φ t : ℝ) : ℂ) =
      ∫ t : ℝ, (Set.Ici (0 : ℝ)).indicator (fun s ↦ (φ (-s) : ℂ)) t := by
    simp_rw [TestFunction.reflectCLM_apply]
    rw [← integral_indicator measurableSet_Ici]
  rw [hind1, ← MeasureTheory.integral_neg_eq_self]
  have hind2 : (fun t : ℝ ↦ (Set.Ici (0 : ℝ)).indicator (fun s ↦ (φ (-s) : ℂ)) (-t)) =
      (Set.Iic (0 : ℝ)).indicator (fun t ↦ (φ t : ℂ)) := by
    ext t
    by_cases ht : t ≤ 0
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
      simp [Set.indicator, ht, hnt]
    · have hnt : ¬ 0 ≤ -t := fun h ↦ ht (neg_nonneg.mp h)
      simp [Set.indicator, ht, hnt]
  rw [hind2, integral_indicator measurableSet_Iic, integral_Iic_eq_integral_Iio]

/-- The positive and negative Heaviside step distributions sum to the constant regular distribution
`1` on `ℝ`. -/
theorem heavisideDist_add_heavisideNeg :
    PaperLib.heavisideDist + heavisideNeg =
      ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℂ)) volume ⊤ := by
  ext φ
  rw [add_apply, PaperLib.heavisideDist_apply, heavisideNeg_apply,
    ofFun_apply ((locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn _)]
  have hfun : (fun x : ℝ ↦ φ x • (1 : ℂ)) = fun x : ℝ ↦ (φ x : ℂ) := by
    ext x
    simp [Complex.real_smul]
  rw [hfun]
  have hint : Integrable (fun t : ℝ ↦ (φ t : ℂ)) volume :=
    (Complex.continuous_ofReal.comp φ.continuous).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici (0 : ℝ) = Set.univ := Iio_union_Ici
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici (0 : ℝ)) := Iio_disjoint_Ici le_rfl
  rw [add_comm, ← setIntegral_union hdisj measurableSet_Ici hint.integrableOn hint.integrableOn,
    hunion, setIntegral_univ]

/-- The distributional derivative of `heavisideNeg` is `-δ_0`, written in complex coefficient form
as `-deltaDerivSMul 0 0 1`. -/
theorem lineDerivOp_heavisideNeg :
    ∂_{(1 : ℝ)} heavisideNeg = -(deltaDerivSMul (0 : ℝ) 0 (1 : ℂ)) := by
  rw [heavisideNeg_def, lineDerivOp_reflectCLM, PaperLib.lineDerivOp_heavisideDist]
  congr 1
  rw [← deltaDeriv_zero (Ω := (⊤ : Opens ℝ)) 0, mapCLM_ofRealCLM_deltaDeriv,
    reflectCLM_deltaDerivSMul_zero]
  simp

private theorem heavisideDist_ne_zero : PaperLib.heavisideDist ≠ 0 := by
  intro h0
  have hd : ∂_{(1 : ℝ)} PaperLib.heavisideDist = 0 := by
    rw [h0]
    exact LineDeriv.lineDerivOp_zero _
  rw [PaperLib.lineDerivOp_heavisideDist] at hd
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have heval := congr($hd φ)
  have hb0 : φ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  simp [hb0] at heval

/-- Non-vacuity witness: the negative-halfline Heaviside step distribution `heavisideNeg` is
nonzero. -/
theorem heavisideNeg_ne_zero : heavisideNeg ≠ 0 := by
  intro h0
  apply heavisideDist_ne_zero
  rw [← reflectCLM_reflectCLM mapsTo_neg_top_real PaperLib.heavisideDist, ← heavisideNeg_def, h0,
    map_zero]

end HeavisideNeg

end Distribution

end
