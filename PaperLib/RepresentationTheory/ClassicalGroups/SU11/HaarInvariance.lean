module

public import PaperLib.RepresentationTheory.ClassicalGroups.SU11.Haar
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Left- and Right-Invariance of Haar Measure on $\mathrm{SU}(1, 1)$

This module proves that `PaperLib.Matrix.SU11.haarMeasure` is simultaneously left-invariant and
right-invariant under group multiplication on $\mathrm{SU}(1, 1)$:

1. **Hyperboloid chart pushforward**: pushing forward across a $3$-dimensional hyperboloid chart
   $(\beta_1, \beta_2, \gamma) \in \mathbb{R}^2 \times (-\pi, \pi)$ with Jacobian
   $\frac{1}{8}\sinh \tau$ identifies `PaperLib.Matrix.SU11.haarMeasure` with the constant-density
   measure $\pi^{-2} \, d\beta_1 \, d\beta_2 \, d\gamma$.
2. **$4$-dimensional conical-shell Jacobian and bi-invariance**: lifting to the $4$-dimensional
   cone $(R, \beta_1, \beta_2, \gamma) \mapsto
   (R\sqrt{1+\beta_1^2+\beta_2^2}e^{i\gamma}, R(\beta_1 + i\beta_2))$ of Jacobian determinant
   $R^3$ shows that both left and right multiplications by any element of `PaperLib.Matrix.SU11`
   preserve `PaperLib.Matrix.SU11.haarMeasure`
   (`PaperLib.Matrix.SU11.isMulLeftInvariant_haarMeasure`,
   `PaperLib.Matrix.SU11.isMulRightInvariant_haarMeasure`).

## Main declarations

* `PaperLib.Matrix.SU11.isMulLeftInvariant_haarMeasure`:
  `IsMulLeftInvariant PaperLib.Matrix.SU11.haarMeasure`.
* `PaperLib.Matrix.SU11.isMulRightInvariant_haarMeasure`:
  `IsMulRightInvariant PaperLib.Matrix.SU11.haarMeasure`.

## References

* N. Ja. Vilenkin, *Special Functions and the Theory of Group Representations*, Transl. Math.
  Monographs **22**, Amer. Math. Soc., 1968, DOI: `10.1090/mmono/022`.
* A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton Univ. Press, 1986, DOI: `10.1515/9781400883974`.
-/

public section

open MeasureTheory Set _root_.Matrix

open scoped ENNReal

namespace PaperLib.Matrix

private noncomputable def eulerDomain : Set (ℝ × ℝ × ℝ) :=
  Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) ×ˢ
    Set.Ioo (-2 * Real.pi) (2 * Real.pi)

private noncomputable def eulerMap (p : ℝ × ℝ × ℝ) : SU11 :=
  SU11.euler p.1 p.2.1 p.2.2

private noncomputable def eulerDensity (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (8 * Real.pi ^ 2)) * Real.sinh p.1)

private theorem measurableSet_eulerDomain : MeasurableSet eulerDomain :=
  measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)

/-! ### Section 1: Hyperboloid chart and $3$-dimensional Jacobian -/

private noncomputable def hypDomain : Set (ℝ × ℝ × ℝ) :=
  Set.univ ×ˢ Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi

private theorem measurableSet_hypDomain : MeasurableSet hypDomain :=
  MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Ioo)

private noncomputable def hypMap (q : ℝ × ℝ × ℝ) : SU11 :=
  SU11.mk
    ((Real.sqrt (1 + q.1 ^ 2 + q.2.1 ^ 2) : ℂ) * Complex.exp ((q.2.2 : ℂ) * Complex.I))
    ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I)
    (by
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
        Real.mul_self_sqrt (by positivity), Complex.normSq_add_mul_I]
      ring)

private theorem continuous_hypMap : Continuous hypMap := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · change Continuous fun q : ℝ × ℝ × ℝ ↦ (hypMap q : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    simp_rw [SU11.coe_apply_zero_zero, hypMap, SU11.alpha_mk]; fun_prop
  · change Continuous fun q : ℝ × ℝ × ℝ ↦ (hypMap q : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    simp_rw [SU11.coe_apply_zero_one, hypMap, SU11.beta_mk]; fun_prop
  · change Continuous fun q : ℝ × ℝ × ℝ ↦ (hypMap q : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    simp_rw [SU11.coe_apply_one_zero, hypMap, SU11.beta_mk]; fun_prop
  · change Continuous fun q : ℝ × ℝ × ℝ ↦ (hypMap q : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    simp_rw [SU11.coe_apply_one_one, hypMap, SU11.alpha_mk]; fun_prop

private noncomputable def splitThree : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private theorem volume_preserving_splitThree :
    MeasurePreserving splitThree volume volume := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ)
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h1.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)

@[simp]
private theorem splitThree_apply (x : Fin 3 → ℝ) : splitThree x = (x 0, x 1, x 2) := rfl

@[simp]
private theorem splitThree_symm_apply (p : ℝ × ℝ × ℝ) :
    splitThree.symm p = ![p.1, p.2.1, p.2.2] := by ext i; fin_cases i <;> rfl

private noncomputable def splitFour : (Fin 4 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr splitThree)

private theorem volume_preserving_splitFour :
    MeasurePreserving splitFour volume volume := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ)
      (splitThree : (Fin 3 → ℝ) → ℝ × ℝ × ℝ)) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id volume).prod volume_preserving_splitThree
  exact h1.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0)

@[simp]
private theorem splitFour_apply (x : Fin 4 → ℝ) : splitFour x = (x 0, x 1, x 2, x 3) := rfl

@[simp]
private theorem splitFour_symm_apply (q : ℝ × ℝ × ℝ × ℝ) :
    splitFour.symm q = ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by ext i; fin_cases i <;> rfl

private theorem hasFDerivAt_pi_of_rows {n m : ℕ}
    (Φ : (Fin n → ℝ) → (Fin m → ℝ)) (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ)
    (hrows : ∀ i : Fin m, HasFDerivAt (fun y ↦ Φ y i)
      (∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) x) :
    HasFDerivAt Φ (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  convert hrows i using 1
  ext v; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private noncomputable def psiChart (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.sinh (p.1 / 2) * Real.cos ((p.2.1 - p.2.2) / 2),
    Real.sinh (p.1 / 2) * Real.sin ((p.2.1 - p.2.2) / 2),
    (p.2.1 + p.2.2) / 2 + c)

private theorem continuous_psiChart (c : ℝ) : Continuous (psiChart c) := by
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> fun_prop

private noncomputable def psiChartPi (c : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  splitThree.symm (psiChart c (splitThree x))

private noncomputable def psiJacobian (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / 2 * Real.cosh (x 0 / 2) * Real.cos ((x 1 - x 2) / 2),
      -1 / 2 * Real.sinh (x 0 / 2) * Real.sin ((x 1 - x 2) / 2),
      1 / 2 * Real.sinh (x 0 / 2) * Real.sin ((x 1 - x 2) / 2)],
    ![1 / 2 * Real.cosh (x 0 / 2) * Real.sin ((x 1 - x 2) / 2),
      1 / 2 * Real.sinh (x 0 / 2) * Real.cos ((x 1 - x 2) / 2),
      -1 / 2 * Real.sinh (x 0 / 2) * Real.cos ((x 1 - x 2) / 2)],
    ![0, 1 / 2, 1 / 2]]

private theorem hasFDerivAt_psiChartPi (c : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (psiChartPi c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (psiJacobian x))) x := by
  refine hasFDerivAt_pi_of_rows (psiChartPi c) (psiJacobian x) x fun i ↦ ?_
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) 0 x
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) 1 x
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) 2 x
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0 / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0) x := by
    simpa [div_eq_inv_mul] using hp0.const_mul (1 / 2 : ℝ)
  have hsub : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1 - y 2) / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1 -
        (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x := by
    convert (hp1.const_mul (1 / 2 : ℝ)).sub (hp2.const_mul (1 / 2 : ℝ)) using 1
    ext y; simp only [Pi.sub_apply]; ring
  have hadd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (y 1 + y 2) / 2 + c)
      ((1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1 +
        (1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x := by
    convert ((hp1.const_mul (1 / 2 : ℝ)).add (hp2.const_mul (1 / 2 : ℝ))).add_const c using 1
    ext y; simp only [Pi.add_apply]; ring
  have hsh := (Real.hasDerivAt_sinh (x 0 / 2)).comp_hasFDerivAt x h0
  have hcos := (Real.hasDerivAt_cos ((x 1 - x 2) / 2)).comp_hasFDerivAt x hsub
  have hsin := (Real.hasDerivAt_sin ((x 1 - x 2) / 2)).comp_hasFDerivAt x hsub
  fin_cases i
  · convert hsh.mul hcos using 1
    · ext y; simp [psiChartPi, psiChart]
    · ext v; simp [psiJacobian, Fin.sum_univ_three]; ring
  · convert hsh.mul hsin using 1
    · ext y; simp [psiChartPi, psiChart]
    · ext v; simp [psiJacobian, Fin.sum_univ_three]; ring
  · convert hadd using 1
    · ext y; simp [psiChartPi, psiChart]
    · ext v; simp [psiJacobian, Fin.sum_univ_three]

private theorem det_psiJacobian (x : Fin 3 → ℝ) :
    (psiJacobian x).det = (1 / 8) * Real.sinh (x 0) := by
  rw [Matrix.det_fin_three]
  simp only [psiJacobian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hcs : Real.cos ((x 1 - x 2) / 2) ^ 2 + Real.sin ((x 1 - x 2) / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hsh : Real.sinh (x 0) = 2 * Real.sinh (x 0 / 2) * Real.cosh (x 0 / 2) := by
    have h := Real.sinh_add (x 0 / 2) (x 0 / 2); ring_nf at h ⊢; exact h
  calc _ = (1 / 4) * Real.sinh (x 0 / 2) * Real.cosh (x 0 / 2) *
          (Real.cos ((x 1 - x 2) / 2) ^ 2 + Real.sin ((x 1 - x 2) / 2) ^ 2) := by ring
    _ = (1 / 8) * Real.sinh (x 0) := by rw [hcs, mul_one, hsh]; ring

private theorem hypMap_psiChart (c : ℝ) (hc : ∃ k : ℤ, c = k * (2 * Real.pi))
    (p : ℝ × ℝ × ℝ) :
    hypMap (psiChart c p) = eulerMap p := by
  obtain ⟨k, rfl⟩ := hc
  refine SU11.ext ?_ ?_
  · simp only [hypMap, psiChart, SU11.alpha_mk, eulerMap, SU11.alpha_euler]
    have hsq : 1 + (Real.sinh (p.1 / 2) * Real.cos ((p.2.1 - p.2.2) / 2)) ^ 2 +
        (Real.sinh (p.1 / 2) * Real.sin ((p.2.1 - p.2.2) / 2)) ^ 2 =
        Real.cosh (p.1 / 2) ^ 2 := by
      have hcs : Real.cos ((p.2.1 - p.2.2) / 2) ^ 2 + Real.sin ((p.2.1 - p.2.2) / 2) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      have hch := Real.cosh_sq_sub_sinh_sq (p.1 / 2)
      calc 1 + (Real.sinh (p.1 / 2) * Real.cos ((p.2.1 - p.2.2) / 2)) ^ 2 +
            (Real.sinh (p.1 / 2) * Real.sin ((p.2.1 - p.2.2) / 2)) ^ 2
          = 1 + Real.sinh (p.1 / 2) ^ 2 *
              (Real.cos ((p.2.1 - p.2.2) / 2) ^ 2 + Real.sin ((p.2.1 - p.2.2) / 2) ^ 2) := by ring
        _ = Real.cosh (p.1 / 2) ^ 2 := by rw [hcs, mul_one]; linarith
    rw [hsq, Real.sqrt_sq (Real.cosh_pos _).le, mul_comm]
    congr 1
    have hexp : (((p.2.1 + p.2.2) / 2 + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((p.2.1 + p.2.2) / 2 : ℝ) : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hexp_eq : Complex.exp ((((p.2.1 + p.2.2) / 2 : ℝ) : ℂ) * Complex.I +
        k * (2 * Real.pi * Complex.I)) =
        Complex.exp ((((p.2.1 + p.2.2) / 2 : ℝ) : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨k, rfl⟩
    rw [hexp, hexp_eq]
  · simp only [hypMap, psiChart, SU11.beta_mk, eulerMap, SU11.beta_euler]
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring

private theorem injOn_psiChart (c : ℝ) (hc : ∃ k : ℤ, c = k * (2 * Real.pi))
    {A : Set (ℝ × ℝ × ℝ)} (hA : A ⊆ eulerDomain) : Set.InjOn (psiChart c) A := by
  intro p₁ hp₁ p₂ hp₂ hp
  have h := congrArg hypMap hp
  rw [hypMap_psiChart c hc, hypMap_psiChart c hc] at h
  exact SU11.injOn_euler (hA hp₁) (hA hp₂) h

private theorem volume_prod_graph_eq_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf : Measurable f) :
    (μ.prod (volume : Measure ℝ)) {p : α × ℝ | p.2 = f p.1} = 0 := by
  set s : Set (α × ℝ) := {p | p.2 = f p.1}
  have hs : MeasurableSet s := measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hpre : ∀ a : α, Prod.mk a ⁻¹' s = {f a} := fun a ↦ by ext y; simp [s]
  rw [Measure.prod_apply hs]
  simp [hpre]

private theorem volume_triple_graph_eq_zero {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    (volume : Measure (ℝ × ℝ × ℝ)) {q : ℝ × ℝ × ℝ | q.2.2 = f (q.1, q.2.1)} = 0 := by
  set s : Set (ℝ × ℝ × ℝ) := {q | q.2.2 = f (q.1, q.2.1)}
  have hpre : s = (MeasurableEquiv.prodAssoc.symm : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) ⁻¹'
      {p : (ℝ × ℝ) × ℝ | p.2 = f p.1} := by ext ⟨a, b, c⟩; rfl
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      ℝ × ℝ × ℝ ≃ᵐ (ℝ × ℝ) × ℝ) volume volume := by
    simpa [Measure.volume_eq_prod] using
      MeasurePreserving.symm _ (measurePreserving_prodAssoc
        (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have hs' : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  rw [hpre, hassoc.measure_preimage hs'.nullMeasurableSet]
  exact volume_prod_graph_eq_zero volume hf

private theorem volume_coord_eq_zero_fin {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    (volume : Measure (Fin (n + 1) → ℝ)) {x : Fin (n + 1) → ℝ | x i = c} = 0 := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hpre : {x : Fin (n + 1) → ℝ | x i = c} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i ⁻¹'
        ({c} ×ˢ Set.univ) := by ext x; simp
  rw [hpre, hmp.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem lintegral_psiChart_image
    (c : ℝ) (hc : ∃ k : ℤ, c = k * (2 * Real.pi))
    {A : Set (ℝ × ℝ × ℝ)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ eulerDomain)
    {B : Set (ℝ × ℝ × ℝ)} (hB_meas : MeasurableSet B) :
    ∫⁻ p in A ∩ psiChart c ⁻¹' B, eulerDensity p ∂volume =
      (1 / ENNReal.ofReal (Real.pi ^ 2)) * volume (B ∩ (psiChart c '' A)) := by
  have hcont := continuous_psiChart c
  have hinj := injOn_psiChart c hc hA_sub
  have him_meas : MeasurableSet (psiChart c '' A) :=
    hA_meas.image_of_continuousOn_injOn hcont.continuousOn hinj
  set S : Set (Fin 3 → ℝ) := splitThree ⁻¹' (A ∩ psiChart c ⁻¹' B)
  have hS_meas : MeasurableSet S :=
    (hA_meas.inter (hB_meas.preimage hcont.measurable)).preimage splitThree.measurable
  have hS_inj : Set.InjOn (psiChartPi c) S := fun x₁ hx₁ x₂ hx₂ hx ↦
    splitThree.injective (hinj hx₁.1 hx₂.1 (by simpa [psiChartPi] using congrArg splitThree hx))
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Fin 3 → ℝ)) hS_meas
    (fun x _ ↦ (hasFDerivAt_psiChartPi c x).hasFDerivWithinAt) hS_inj
    (fun _ ↦ 1 / ENNReal.ofReal (Real.pi ^ 2))
  have him_eq : psiChartPi c '' S = splitThree ⁻¹' (B ∩ (psiChart c '' A)) := by
    ext y
    simp only [S, psiChartPi, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
      exact ⟨by simpa using hxB, splitThree x, hxA, rfl⟩
    · rintro ⟨hyB, p, hpA, hp_eq⟩
      refine ⟨splitThree.symm p, ⟨by simpa using hpA, by simpa [hp_eq] using hyB⟩, ?_⟩
      have h1 : (psiChart c p).1 = y 0 := by rw [hp_eq]; rfl
      have h2 : (psiChart c p).2.1 = y 1 := by rw [hp_eq]; rfl
      have h3 : (psiChart c p).2.2 = y 2 := by rw [hp_eq]; rfl
      ext i; fin_cases i <;> simp [h1, h2, h3]
  rw [him_eq, setLIntegral_const,
    volume_preserving_splitThree.measure_preimage (hB_meas.inter him_meas).nullMeasurableSet]
    at hjac
  rw [hjac]
  have hmap_lhs : ∫⁻ p in A ∩ psiChart c ⁻¹' B, eulerDensity p ∂volume =
      ∫⁻ x in S, eulerDensity (splitThree x) ∂volume := by
    conv_lhs => rw [← volume_preserving_splitThree.map_eq,
      splitThree.measurableEmbedding.restrict_map, splitThree.measurableEmbedding.lintegral_map]
  rw [hmap_lhs]
  refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
  have hx0 : 0 < x 0 := (hA_sub hx.1).1
  have hdet : |(LinearMap.toContinuousLinearMap (Matrix.toLin' (psiJacobian x))).det| =
      (1 / 8) * Real.sinh (x 0) := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', det_psiJacobian,
      abs_of_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr hx0))]
  have hpi_inv : (1 : ℝ≥0∞) / ENNReal.ofReal (Real.pi ^ 2) = ENNReal.ofReal (1 / Real.pi ^ 2) := by
    rw [one_div, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos Real.pi_pos), one_div]
  rw [hdet, hpi_inv, ← ENNReal.ofReal_mul (by positivity)]
  dsimp only [eulerDensity, splitThree_apply]
  congr 1; ring

private theorem hypDomain_ae_covered :
    volume (hypDomain \
      ((psiChart 0 '' {p ∈ eulerDomain | p.2.1 + p.2.2 < 2 * Real.pi}) ∪
       (psiChart (-2 * Real.pi) '' {p ∈ eulerDomain | 2 * Real.pi < p.2.1 + p.2.2}))) = 0 := by
  set argFn : ℝ × ℝ → ℝ := fun z ↦ Complex.arg ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
  have harg_meas : Measurable argFn :=
    Complex.measurable_arg.comp ((Complex.continuous_ofReal.comp continuous_fst).measurable.add
      ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const))
  set N₁ : Set (ℝ × ℝ × ℝ) := {q | q.2.1 = 0}
  set N₂ : Set (ℝ × ℝ × ℝ) := {q | q.2.2 = -argFn (q.1, q.2.1)}
  set N₃ : Set (ℝ × ℝ × ℝ) := {q | q.2.2 = argFn (q.1, q.2.1)}
  have hN₁ : volume N₁ = 0 := by
    have hpre : N₁ = (splitThree.symm : ℝ × ℝ × ℝ → Fin 3 → ℝ) ⁻¹'
        {x : Fin 3 → ℝ | x 1 = 0} := by ext ⟨a, b, c⟩; simp [N₁]
    rw [hpre, volume_preserving_splitThree.symm.measure_preimage
      (measurableSet_eq_fun (continuous_apply 1).measurable measurable_const).nullMeasurableSet]
    exact volume_coord_eq_zero_fin 1 0
  have hN₂ : volume N₂ = 0 := volume_triple_graph_eq_zero harg_meas.neg
  have hN₃ : volume N₃ = 0 := volume_triple_graph_eq_zero harg_meas
  have hsub : hypDomain \
      ((psiChart 0 '' {p ∈ eulerDomain | p.2.1 + p.2.2 < 2 * Real.pi}) ∪
       (psiChart (-2 * Real.pi) '' {p ∈ eulerDomain | 2 * Real.pi < p.2.1 + p.2.2})) ⊆
      N₁ ∪ N₂ ∪ N₃ := by
    rintro ⟨b₁, b₂, γ⟩ ⟨⟨_, _, hγ⟩, hnot⟩
    by_cases hb₂ : b₂ = 0
    · exact Or.inl (Or.inl hb₂)
    by_cases hsum : γ + argFn (b₁, b₂) = 0
    · exact Or.inl (Or.inr (eq_neg_of_add_eq_zero_left hsum))
    by_cases heq : γ = argFn (b₁, b₂)
    · exact Or.inr heq
    exfalso; apply hnot
    set z : ℂ := (b₁ : ℂ) + (b₂ : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := fun hz0 ↦ hb₂ (by simpa [z] using congrArg Complex.im hz0)
    set r : ℝ := ‖z‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hz_ne
    set τ : ℝ := 2 * Real.arsinh r
    have hτ_pos : 0 < τ := mul_pos two_pos (Real.arsinh_pos_iff.mpr hr_pos)
    have hsinh : Real.sinh (τ / 2) = r := by
      rw [show τ / 2 = Real.arsinh r by ring, Real.sinh_arsinh]
    set θ : ℝ := argFn (b₁, b₂)
    have hθ_lo : -Real.pi < θ := Complex.neg_pi_lt_arg z
    have hθ_hi : θ < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [hb₂]))
    have hcos : r * Real.cos θ = b₁ := by
      rw [Complex.cos_arg hz_ne, mul_div_cancel₀ _ hr_pos.ne']; dsimp only [argFn, z]; simp
    have hsin : r * Real.sin θ = b₂ := by
      rw [Complex.sin_arg, mul_div_cancel₀ _ hr_pos.ne']; dsimp only [argFn, z]; simp
    obtain ⟨hγ_lo, hγ_hi⟩ := hγ; dsimp only at hγ_lo hγ_hi
    rcases lt_or_gt_of_ne hsum with hsum_neg | hsum_pos
    · by_cases hcond : θ < γ
      · left
        refine ⟨(τ, γ + θ + 2 * Real.pi, γ - θ - 2 * Real.pi),
          ⟨⟨hτ_pos, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           by dsimp only; linarith⟩, ?_⟩
        have hsub' : ((γ + θ + 2 * Real.pi) - (γ - θ - 2 * Real.pi)) / 2 = θ + 2 * Real.pi := by
          ring
        have hadd' : ((γ + θ + 2 * Real.pi) + (γ - θ - 2 * Real.pi)) / 2 + 0 = γ := by ring
        simp only [psiChart, hsinh, hsub', hadd', Real.cos_add_two_pi, Real.sin_add_two_pi,
          hcos, hsin]
      · have hγ_lt : γ < θ := lt_of_le_of_ne (not_lt.mp hcond) heq
        right
        refine ⟨(τ, γ + θ + 2 * Real.pi, γ - θ + 2 * Real.pi),
          ⟨⟨hτ_pos, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
           by dsimp only; linarith⟩, ?_⟩
        have hsub' : ((γ + θ + 2 * Real.pi) - (γ - θ + 2 * Real.pi)) / 2 = θ := by ring
        have hadd' : ((γ + θ + 2 * Real.pi) + (γ - θ + 2 * Real.pi)) / 2 + (-2 * Real.pi) =
            γ := by ring
        simp only [psiChart, hsinh, hsub', hadd', hcos, hsin]
    · left
      refine ⟨(τ, γ + θ, γ - θ),
        ⟨⟨hτ_pos, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
         by dsimp only; linarith⟩, ?_⟩
      have hsub' : ((γ + θ) - (γ - θ)) / 2 = θ := by ring
      have hadd' : ((γ + θ) + (γ - θ)) / 2 + 0 = γ := by ring
      simp only [psiChart, hsinh, hsub', hadd', hcos, hsin]
  refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
  calc volume (N₁ ∪ N₂ ∪ N₃)
      ≤ volume (N₁ ∪ N₂) + volume N₃ := measure_union_le _ _
    _ ≤ (volume N₁ + volume N₂) + volume N₃ := by gcongr; exact measure_union_le _ _
    _ = 0 := by rw [hN₁, hN₂, hN₃, zero_add, zero_add]

private theorem haarMeasure_eq_map_hypMap :
    SU11.haarMeasure =
      Measure.map hypMap ((1 / ENNReal.ofReal (Real.pi ^ 2)) • volume.restrict hypDomain) := by
  refine Measure.ext fun S hS ↦ ?_
  have hS_eul : MeasurableSet (eulerMap ⁻¹' S) := hS.preimage SU11.continuous_euler.measurable
  rw [SU11.haarMeasure_def, Measure.map_apply SU11.continuous_euler.measurable hS,
    Measure.map_apply continuous_hypMap.measurable hS]
  change ((volume.restrict eulerDomain).withDensity eulerDensity) (eulerMap ⁻¹' S) = _
  rw [withDensity_apply _ hS_eul, Measure.restrict_restrict hS_eul]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hS.preimage continuous_hypMap.measurable)]
  set B : Set (ℝ × ℝ × ℝ) := hypMap ⁻¹' S ∩ hypDomain
  have hB_meas : MeasurableSet B :=
    (hS.preimage continuous_hypMap.measurable).inter measurableSet_hypDomain
  set E₁ : Set (ℝ × ℝ × ℝ) := {p ∈ eulerDomain | p.2.1 + p.2.2 < 2 * Real.pi}
  set E₂ : Set (ℝ × ℝ × ℝ) := {p ∈ eulerDomain | 2 * Real.pi < p.2.1 + p.2.2}
  set E₀ : Set (ℝ × ℝ × ℝ) := {p ∈ eulerDomain | p.2.1 + p.2.2 = 2 * Real.pi}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_eulerDomain.inter
    (measurableSet_lt (continuous_snd.fst.add continuous_snd.snd).measurable measurable_const)
  have hE₂_meas : MeasurableSet E₂ := measurableSet_eulerDomain.inter
    (measurableSet_lt measurable_const (continuous_snd.fst.add continuous_snd.snd).measurable)
  have hE₀_meas : MeasurableSet E₀ := measurableSet_eulerDomain.inter
    (measurableSet_eq_fun (continuous_snd.fst.add continuous_snd.snd).measurable measurable_const)
  have hE₀_vol : volume E₀ = 0 :=
    measure_mono_null (fun p (hp : p ∈ E₀) ↦ show p.2.2 = 2 * Real.pi - p.2.1 by
      change p ∈ eulerDomain ∧ p.2.1 + p.2.2 = 2 * Real.pi at hp; linarith)
      (volume_triple_graph_eq_zero (measurable_const.sub measurable_snd))
  have hunion : eulerDomain = E₁ ∪ E₂ ∪ E₀ := by
    ext p; simp only [E₁, E₂, E₀, Set.mem_union, Set.mem_ofPred_eq]
    rcases lt_trichotomy (p.2.1 + p.2.2) (2 * Real.pi) with h | h | h <;> tauto
  have hdisj₁₂ : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun p h₁ h₂ ↦ by
    change p ∈ eulerDomain ∧ p.2.1 + p.2.2 < 2 * Real.pi at h₁
    change p ∈ eulerDomain ∧ 2 * Real.pi < p.2.1 + p.2.2 at h₂
    linarith
  have hdisj₁₂₀ : Disjoint (E₁ ∪ E₂) E₀ := Set.disjoint_left.mpr fun p h₁₂ h₀ ↦ by
    change p ∈ eulerDomain ∧ p.2.1 + p.2.2 = 2 * Real.pi at h₀
    rcases h₁₂ with h₁ | h₂
    · change p ∈ eulerDomain ∧ p.2.1 + p.2.2 < 2 * Real.pi at h₁; linarith
    · change p ∈ eulerDomain ∧ 2 * Real.pi < p.2.1 + p.2.2 at h₂; linarith
  have hsplit : ∫⁻ p in eulerMap ⁻¹' S ∩ eulerDomain, eulerDensity p ∂volume =
      (∫⁻ p in E₁ ∩ psiChart 0 ⁻¹' B, eulerDensity p ∂volume) +
      (∫⁻ p in E₂ ∩ psiChart (-2 * Real.pi) ⁻¹' B, eulerDensity p ∂volume) := by
    have hset_eq : eulerMap ⁻¹' S ∩ eulerDomain =
        ((eulerMap ⁻¹' S ∩ E₁) ∪ (eulerMap ⁻¹' S ∩ E₂)) ∪ (eulerMap ⁻¹' S ∩ E₀) := by
      rw [hunion]; ext p; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hd₁₂ : Disjoint (eulerMap ⁻¹' S ∩ E₁) (eulerMap ⁻¹' S ∩ E₂) :=
      hdisj₁₂.mono inter_subset_right inter_subset_right
    have hd₁₂₀ : Disjoint (eulerMap ⁻¹' S ∩ E₁ ∪ eulerMap ⁻¹' S ∩ E₂) (eulerMap ⁻¹' S ∩ E₀) :=
      hdisj₁₂₀.mono (union_subset (inter_subset_right.trans subset_union_left)
        (inter_subset_right.trans subset_union_right)) inter_subset_right
    rw [hset_eq, lintegral_union (hS_eul.inter hE₀_meas) hd₁₂₀,
      setLIntegral_measure_zero (eulerMap ⁻¹' S ∩ E₀) eulerDensity
        (measure_mono_null inter_subset_right hE₀_vol),
      add_zero, lintegral_union (hS_eul.inter hE₂_meas) hd₁₂]
    have heq₁ : eulerMap ⁻¹' S ∩ E₁ = E₁ ∩ psiChart 0 ⁻¹' B := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, B]
      refine ⟨fun ⟨hpS, hpE⟩ ↦ ⟨hpE, ?_, ?_⟩, fun ⟨hpE, hpS, _⟩ ↦ ⟨?_, hpE⟩⟩
      · rw [hypMap_psiChart 0 ⟨0, by simp⟩ p]; exact hpS
      · rcases hpE with ⟨⟨_, ⟨hφ_lo, hφ_hi⟩, ⟨hψ_lo, hψ_hi⟩⟩, hsum⟩
        simp only [psiChart, hypDomain, Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and, add_zero]
        constructor <;> linarith
      · rw [← hypMap_psiChart 0 ⟨0, by simp⟩ p]; exact hpS
    have heq₂ : eulerMap ⁻¹' S ∩ E₂ = E₂ ∩ psiChart (-2 * Real.pi) ⁻¹' B := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, B]
      refine ⟨fun ⟨hpS, hpE⟩ ↦ ⟨hpE, ?_, ?_⟩, fun ⟨hpE, hpS, _⟩ ↦ ⟨?_, hpE⟩⟩
      · rw [hypMap_psiChart (-2 * Real.pi) ⟨-1, by ring⟩ p]; exact hpS
      · rcases hpE with ⟨⟨_, ⟨hφ_lo, hφ_hi⟩, ⟨hψ_lo, hψ_hi⟩⟩, hsum⟩
        simp only [psiChart, hypDomain, Set.mem_prod, Set.mem_univ, Set.mem_Ioo, true_and]
        constructor <;> linarith
      · rw [← hypMap_psiChart (-2 * Real.pi) ⟨-1, by ring⟩ p]; exact hpS
    rw [heq₁, heq₂]
  rw [hsplit,
    lintegral_psiChart_image 0 ⟨0, by simp⟩ hE₁_meas (fun _ h ↦ h.1) hB_meas,
    lintegral_psiChart_image (-2 * Real.pi) ⟨-1, by ring⟩ hE₂_meas (fun _ h ↦ h.1) hB_meas,
    ← mul_add]
  congr 1
  set I₁ := psiChart 0 '' E₁
  set I₂ := psiChart (-2 * Real.pi) '' E₂
  have hI₁_meas : MeasurableSet I₁ := hE₁_meas.image_of_continuousOn_injOn
    (continuous_psiChart 0).continuousOn (injOn_psiChart 0 ⟨0, by simp⟩ fun _ h ↦ h.1)
  have hI₂_meas : MeasurableSet I₂ := hE₂_meas.image_of_continuousOn_injOn
    (continuous_psiChart (-2 * Real.pi)).continuousOn
    (injOn_psiChart (-2 * Real.pi) ⟨-1, by ring⟩ fun _ h ↦ h.1)
  have hdisj_I : Disjoint (B ∩ I₁) (B ∩ I₂) := by
    refine Set.disjoint_left.mpr fun q ⟨_, p₁, hp₁, hq₁⟩ ⟨_, p₂, hp₂, hq₂⟩ ↦ ?_
    have heq : eulerMap p₁ = eulerMap p₂ := by
      rw [← hypMap_psiChart 0 ⟨0, by simp⟩ p₁, hq₁]
      rw [← hypMap_psiChart (-2 * Real.pi) ⟨-1, by ring⟩ p₂, hq₂]
    have hp_eq := SU11.injOn_euler hp₁.1 hp₂.1 heq
    subst hp_eq
    change p₁ ∈ eulerDomain ∧ p₁.2.1 + p₁.2.2 < 2 * Real.pi at hp₁
    change p₁ ∈ eulerDomain ∧ 2 * Real.pi < p₁.2.1 + p₁.2.2 at hp₂
    linarith
  rw [← measure_union hdisj_I (hB_meas.inter hI₂_meas), ← inter_union_distrib_left]
  refine measure_eq_measure_of_null_sdiff inter_subset_left ?_
  refine measure_mono_null (fun q (hq : q ∈ B \ (B ∩ (I₁ ∪ I₂))) ↦ ?_) hypDomain_ae_covered
  exact ⟨hq.1.2, fun h ↦ hq.2 ⟨hq.1, h⟩⟩

/-! ### Section 2: $4$-dimensional conical-shell Jacobian and bi-invariance -/

private theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
        A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
        A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
        A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
        A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
        A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
        A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
        A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue]
  change (-1 : ℝ) ^ 0 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 -
      A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1 +
      A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1 : ℝ) ^ 1 * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 -
      A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1 : ℝ) ^ 2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 -
      A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0 +
      A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1 : ℝ) ^ 3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 -
      A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0 +
      A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) = _
  ring

private noncomputable def conePi (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) * Real.cos (x 3),
    x 0 * Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2) * Real.sin (x 3),
    x 0 * x 1,
    x 0 * x 2]

private noncomputable def coneDomainPi : Set (Fin 4 → ℝ) :=
  {x | 0 < x 0 ∧ -Real.pi < x 3 ∧ x 3 < Real.pi}

private theorem mem_coneDomainPi_of_splitFour {x : Fin 4 → ℝ} {B : Set (ℝ × ℝ × ℝ)}
    (hB : B ⊆ hypDomain) (hx : splitFour x ∈ Set.Ioo (1 : ℝ) 2 ×ˢ B) :
    x ∈ coneDomainPi := by
  have hx0 : 1 < x 0 := hx.1.1
  exact ⟨by linarith, (hB hx.2).2.2.1, (hB hx.2).2.2.2⟩

private theorem conePi_sq_sub (x : Fin 4 → ℝ) :
    conePi x 0 ^ 2 + conePi x 1 ^ 2 - conePi x 2 ^ 2 - conePi x 3 ^ 2 = x 0 ^ 2 := by
  set s := Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)
  have hcs : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hs : s ^ 2 = 1 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  change (x 0 * s * Real.cos (x 3)) ^ 2 + (x 0 * s * Real.sin (x 3)) ^ 2 -
    (x 0 * x 1) ^ 2 - (x 0 * x 2) ^ 2 = x 0 ^ 2
  calc (x 0 * s * Real.cos (x 3)) ^ 2 + (x 0 * s * Real.sin (x 3)) ^ 2 -
        (x 0 * x 1) ^ 2 - (x 0 * x 2) ^ 2
      = x 0 ^ 2 * (s ^ 2 * (Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2) - x 1 ^ 2 - x 2 ^ 2) := by
        ring
    _ = x 0 ^ 2 := by rw [hcs, mul_one, hs]; ring

private theorem injOn_conePi : Set.InjOn conePi coneDomainPi := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx3_lo, hx3_hi⟩ := hx
  obtain ⟨hy0, hy3_lo, hy3_hi⟩ := hy
  set sx := Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)
  set sy := Real.sqrt (1 + y 1 ^ 2 + y 2 ^ 2)
  have hx0_eq : x 0 = y 0 := by
    have hsq : x 0 ^ 2 = y 0 ^ 2 := by rw [← conePi_sq_sub x, ← conePi_sq_sub y, hxy]
    nlinarith
  have hx1_eq : x 1 = y 1 := by
    have h : conePi x 2 = conePi y 2 := congrFun hxy 2
    change x 0 * x 1 = y 0 * y 1 at h; rw [hx0_eq] at h; exact mul_left_cancel₀ hy0.ne' h
  have hx2_eq : x 2 = y 2 := by
    have h : conePi x 3 = conePi y 3 := congrFun hxy 3
    change x 0 * x 2 = y 0 * y 2 at h; rw [hx0_eq] at h; exact mul_left_cancel₀ hy0.ne' h
  have hs_eq : sx = sy := by simp [sx, sy, hx1_eq, hx2_eq]
  have hden_ne : y 0 * sy ≠ 0 := mul_ne_zero hy0.ne' (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcos_eq : Real.cos (x 3) = Real.cos (y 3) := by
    have h : conePi x 0 = conePi y 0 := congrFun hxy 0
    change x 0 * sx * Real.cos (x 3) = y 0 * sy * Real.cos (y 3) at h
    rw [hx0_eq, hs_eq] at h; exact mul_left_cancel₀ hden_ne h
  have hsin_eq : Real.sin (x 3) = Real.sin (y 3) := by
    have h : conePi x 1 = conePi y 1 := congrFun hxy 1
    change x 0 * sx * Real.sin (x 3) = y 0 * sy * Real.sin (y 3) at h
    rw [hx0_eq, hs_eq] at h; exact mul_left_cancel₀ hden_ne h
  have hexp : Complex.exp ((x 3 : ℂ) * Complex.I) = Complex.exp ((y 3 : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos_eq, hsin_eq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk_real : x 3 = y 3 + k * (2 * Real.pi) := by
    have hk' := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sub_zero, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im, zero_mul] at hk'
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_zero : k = 0 := by
    have hlt : -1 < (k : ℝ) := by nlinarith
    have hgt : (k : ℝ) < 1 := by nlinarith
    have hlt_int : (-1 : ℤ) < k := by exact_mod_cast hlt
    have hgt_int : k < (1 : ℤ) := by exact_mod_cast hgt
    omega
  have hx3_eq : x 3 = y 3 := by rw [hk_real, hk_zero]; simp
  ext i; fin_cases i <;> simp [hx0_eq, hx1_eq, hx2_eq, hx3_eq]

private noncomputable def coneJacobian (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)
  ![![s * Real.cos (x 3), x 0 * (x 1 / s) * Real.cos (x 3),
      x 0 * (x 2 / s) * Real.cos (x 3), -x 0 * s * Real.sin (x 3)],
    ![s * Real.sin (x 3), x 0 * (x 1 / s) * Real.sin (x 3),
      x 0 * (x 2 / s) * Real.sin (x 3), x 0 * s * Real.cos (x 3)],
    ![x 1, x 0, 0, 0],
    ![x 2, 0, x 0, 0]]

private theorem hasFDerivAt_conePi (x : Fin 4 → ℝ) :
    HasFDerivAt conePi
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (coneJacobian x))) x := by
  refine hasFDerivAt_pi_of_rows conePi (coneJacobian x) x fun i ↦ ?_
  set s := Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)
  have hp0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 0 x
  have hp1 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 1 x
  have hp2 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 2 x
  have hp3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 3 x
  have hsq : HasFDerivAt (fun y : Fin 4 → ℝ ↦ 1 + y 1 ^ 2 + y 2 ^ 2)
      ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 1 +
        (2 * x 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 2) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).add (hp1.pow 2)).add (hp2.pow 2) using 1
    ext v; simp
  have hs := (Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt x hsq
  have hrs := hp0.mul hs
  have hcos := (Real.hasDerivAt_cos (x 3)).comp_hasFDerivAt x hp3
  have hsin := (Real.hasDerivAt_sin (x 3)).comp_hasFDerivAt x hp3
  fin_cases i
  · convert hrs.mul hcos using 1
    · ext y; simp [conePi]
    · ext v; simp [coneJacobian, Fin.sum_univ_four]; field_simp; ring
  · convert hrs.mul hsin using 1
    · ext y; simp [conePi]
    · ext v; simp [coneJacobian, Fin.sum_univ_four]; field_simp; ring
  · convert hp0.mul hp1 using 1
    · ext y; simp [conePi]
    · ext v; simp [coneJacobian, Fin.sum_univ_four]; ring
  · convert hp0.mul hp2 using 1
    · ext y; simp [conePi]
    · ext v; simp [coneJacobian, Fin.sum_univ_four]; ring

private theorem det_coneJacobian (x : Fin 4 → ℝ) :
    (coneJacobian x).det = x 0 ^ 3 := by
  set s := Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2)
  have hs2 : s ^ 2 = 1 + x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [det_fin_four]
  simp only [coneJacobian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  calc _ = x 0 ^ 3 * (s ^ 2 - x 1 ^ 2 - x 2 ^ 2) *
          (Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2) := by
        field_simp; ring
    _ = x 0 ^ 3 := by rw [hs2, hcs]; ring

private theorem lintegral_Ioo_one_two_cube :
    ∫⁻ R in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (R ^ 3) = ENNReal.ofReal (15 / 4) := by
  have hint : IntervalIntegrable (fun R : ℝ ↦ R ^ 3) volume 1 2 :=
    (continuous_pow 3).intervalIntegrable 1 2
  have hnonneg : ∀ R ∈ Set.Ioo (1 : ℝ) 2, 0 ≤ R ^ 3 := fun R hR ↦ by
    linarith [pow_pos (by linarith [hR.1] : 0 < R) 3]
  have hd : ∀ R ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt (fun t : ℝ ↦ t ^ 4 / 4) (R ^ 3) R :=
    fun R _ ↦ by convert (hasDerivAt_pow 4 R).div_const 4 using 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnonneg)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

private theorem volume_conePi_shell {B : Set (ℝ × ℝ × ℝ)}
    (hB : MeasurableSet B) (hB_sub : B ⊆ hypDomain) :
    volume (conePi '' (splitFour ⁻¹' (Set.Ioo (1 : ℝ) 2 ×ˢ B))) =
      ENNReal.ofReal (15 / 4) * volume B := by
  set S : Set (Fin 4 → ℝ) := splitFour ⁻¹' (Set.Ioo (1 : ℝ) 2 ×ˢ B)
  have hS_meas : MeasurableSet S := (measurableSet_Ioo.prod hB).preimage splitFour.measurable
  have hS_sub : S ⊆ coneDomainPi := fun _ hx ↦ mem_coneDomainPi_of_splitFour hB_sub hx
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure (Fin 4 → ℝ)) hS_meas
    (fun x _ ↦ (hasFDerivAt_conePi x).hasFDerivWithinAt)
    (injOn_conePi.mono hS_sub) (fun _ ↦ 1)
  simp only [mul_one, setLIntegral_one] at hjac
  rw [hjac]
  have hcongr : ∫⁻ x in S, ENNReal.ofReal
      |(LinearMap.toContinuousLinearMap (Matrix.toLin' (coneJacobian x))).det| ∂volume =
      ∫⁻ x in S, ENNReal.ofReal (x 0 ^ 3) ∂volume := by
    refine setLIntegral_congr_fun hS_meas fun x hx ↦ ?_
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', det_coneJacobian,
      abs_of_pos (pow_pos (hS_sub hx).1 3)]
  rw [hcongr]
  have hmap : ∫⁻ x in S, ENNReal.ofReal (x 0 ^ 3) ∂volume =
      ∫⁻ q in Set.Ioo (1 : ℝ) 2 ×ˢ B, ENNReal.ofReal (q.1 ^ 3) ∂volume :=
    volume_preserving_splitFour.setLIntegral_comp_preimage_emb splitFour.measurableEmbedding
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 3)) (Set.Ioo (1 : ℝ) 2 ×ˢ B)
  have hprod : (volume : Measure (ℝ × ℝ × ℝ × ℝ)).restrict (Set.Ioo (1 : ℝ) 2 ×ˢ B) =
      ((volume : Measure ℝ).restrict (Set.Ioo 1 2)).prod
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict B) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_meas : AEMeasurable (fun q : ℝ × ℝ × ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ 3))
      (((volume : Measure ℝ).restrict (Set.Ioo 1 2)).prod
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict B)) :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_pow 3).measurable.comp measurable_fst)).aemeasurable
  rw [hmap, hprod, lintegral_prod _ hf_meas]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 3)) :=
    ENNReal.measurable_ofReal.comp (continuous_pow 3).measurable
  rw [lintegral_mul_const _ hm, lintegral_Ioo_one_two_cube]

private noncomputable def su11ToFin4 (g : SU11) : Fin 4 → ℝ :=
  ![(SU11.alpha g).re, (SU11.alpha g).im, (SU11.beta g).re, (SU11.beta g).im]

private theorem su11ToFin4_hypMap (q : ℝ × ℝ × ℝ) :
    su11ToFin4 (hypMap q) = conePi ![1, q.1, q.2.1, q.2.2] := by
  ext i; fin_cases i <;>
    simp [su11ToFin4, hypMap, conePi, Complex.exp_ofReal_mul_I,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem conePi_smul_one (R : ℝ) (q : ℝ × ℝ × ℝ) :
    conePi ![R, q.1, q.2.1, q.2.2] = R • conePi ![1, q.1, q.2.1, q.2.2] := by
  ext i; fin_cases i <;> simp [conePi, mul_assoc]

private noncomputable def leftMat (g₀ : SU11) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a₁ := (SU11.alpha g₀).re
  let a₂ := (SU11.alpha g₀).im
  let b₁ := (SU11.beta g₀).re
  let b₂ := (SU11.beta g₀).im
  ![![a₁, -a₂, b₁, b₂], ![a₂, a₁, b₂, -b₁], ![b₁, b₂, a₁, -a₂], ![b₂, -b₁, a₂, a₁]]

private noncomputable def rightMat (g₀ : SU11) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a₁ := (SU11.alpha g₀).re
  let a₂ := (SU11.alpha g₀).im
  let b₁ := (SU11.beta g₀).re
  let b₂ := (SU11.beta g₀).im
  ![![a₁, -a₂, b₁, b₂], ![a₂, a₁, -b₂, b₁], ![b₁, -b₂, a₁, a₂], ![b₂, b₁, -a₂, a₁]]

private theorem su11_re_im_sq (g₀ : SU11) :
    (SU11.alpha g₀).re ^ 2 + (SU11.alpha g₀).im ^ 2 -
      (SU11.beta g₀).re ^ 2 - (SU11.beta g₀).im ^ 2 = 1 := by
  have h := SU11.normSq_alpha_sub_normSq_beta g₀
  simp only [Complex.normSq_apply, ← sq] at h; linarith

private theorem det_leftMat (g₀ : SU11) : (leftMat g₀).det = 1 := by
  have hsq := su11_re_im_sq g₀
  have hdet : (leftMat g₀).det =
      ((SU11.alpha g₀).re ^ 2 + (SU11.alpha g₀).im ^ 2 -
        (SU11.beta g₀).re ^ 2 - (SU11.beta g₀).im ^ 2) ^ 2 := by
    rw [det_fin_four]
    simp only [leftMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet, hsq, one_pow]

private theorem det_rightMat (g₀ : SU11) : (rightMat g₀).det = 1 := by
  have hsq := su11_re_im_sq g₀
  have hdet : (rightMat g₀).det =
      ((SU11.alpha g₀).re ^ 2 + (SU11.alpha g₀).im ^ 2 -
        (SU11.beta g₀).re ^ 2 - (SU11.beta g₀).im ^ 2) ^ 2 := by
    rw [det_fin_four]
    simp only [rightMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet, hsq, one_pow]

private theorem leftMat_mulVec (g₀ g : SU11) :
    (leftMat g₀).mulVec (su11ToFin4 g) = su11ToFin4 (g₀ * g) := by
  ext i; fin_cases i <;>
    simp [leftMat, su11ToFin4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.conj_re, Complex.conj_im] <;> ring

private theorem rightMat_mulVec (g₀ g : SU11) :
    (rightMat g₀).mulVec (su11ToFin4 g) = su11ToFin4 (g * g₀) := by
  ext i; fin_cases i <;>
    simp [rightMat, su11ToFin4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.conj_re, Complex.conj_im] <;> ring

private theorem mem_image_hypMap_of_ne (g : SU11)
    (hg : (SU11.alpha g).im ≠ 0 ∨ 0 ≤ (SU11.alpha g).re) :
    g ∈ hypMap '' hypDomain := by
  refine ⟨((SU11.beta g).re, (SU11.beta g).im, Complex.arg (SU11.alpha g)),
    ⟨trivial, trivial, Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.mpr hg.symm⟩,
    SU11.ext ?_ ?_⟩
  · simp only [hypMap, SU11.alpha_mk]
    have hsq : 1 + (SU11.beta g).re ^ 2 + (SU11.beta g).im ^ 2 = ‖SU11.alpha g‖ ^ 2 := by
      have h := SU11.normSq_alpha_sub_normSq_beta g
      rw [Complex.normSq_apply, Complex.normSq_apply] at h
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    rw [hsq, Real.sqrt_sq (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I]
  · simp [hypMap, Complex.re_add_im]

private theorem volume_preimage_hypMap_le
    (mulAction : SU11 → SU11) (hmul_meas : Measurable mulAction)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hM_det : M.det = 1)
    (hM_compat : ∀ g : SU11, M.mulVec (su11ToFin4 g) = su11ToFin4 (mulAction g))
    {A : Set SU11} (hA : MeasurableSet A) :
    SU11.haarMeasure (mulAction ⁻¹' A) ≤ SU11.haarMeasure A := by
  rw [haarMeasure_eq_map_hypMap,
    Measure.map_apply continuous_hypMap.measurable (hA.preimage hmul_meas),
    Measure.map_apply continuous_hypMap.measurable hA]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hA.preimage continuous_hypMap.measurable),
    Measure.restrict_apply ((hA.preimage hmul_meas).preimage continuous_hypMap.measurable)]
  refine mul_le_mul' le_rfl ?_
  set B : Set (ℝ × ℝ × ℝ) := hypMap ⁻¹' A ∩ hypDomain
  set B' : Set (ℝ × ℝ × ℝ) := hypMap ⁻¹' (mulAction ⁻¹' A) ∩ hypDomain
  have hB_meas : MeasurableSet B := (hA.preimage continuous_hypMap.measurable).inter
    measurableSet_hypDomain
  have hB'_meas : MeasurableSet B' :=
    ((hA.preimage hmul_meas).preimage continuous_hypMap.measurable).inter measurableSet_hypDomain
  set T : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hT_det : |T.det| = 1 := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', hM_det, abs_one]
  have hT_inj : Function.Injective T := by
    intro x y hxy
    have hmul : M.mulVec x = M.mulVec y := by simpa [T, Matrix.toLin'_apply] using hxy
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (by rw [hM_det]; exact isUnit_one)
    calc x = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (M⁻¹ * M).mulVec x := by rw [hinv]
      _ = M⁻¹.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = M⁻¹.mulVec (M.mulVec y) := by rw [hmul]
      _ = (M⁻¹ * M).mulVec y := Matrix.mulVec_mulVec y M⁻¹ M
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec y := by rw [hinv]
      _ = y := Matrix.one_mulVec y
  have hcont_cone : Continuous conePi := by
    rw [continuous_pi_iff]; intro i; fin_cases i <;> dsimp [conePi] <;> fun_prop
  set Sh := conePi '' (splitFour ⁻¹' (Set.Ioo (1 : ℝ) 2 ×ˢ B))
  set Sh' := conePi '' (splitFour ⁻¹' (Set.Ioo (1 : ℝ) 2 ×ˢ B'))
  have hSh_meas : MeasurableSet Sh := ((measurableSet_Ioo.prod hB_meas).preimage
    splitFour.measurable).image_of_continuousOn_injOn hcont_cone.continuousOn
    (injOn_conePi.mono fun _ hx ↦ mem_coneDomainPi_of_splitFour inter_subset_right hx)
  have hSh'_meas : MeasurableSet Sh' := ((measurableSet_Ioo.prod hB'_meas).preimage
    splitFour.measurable).image_of_continuousOn_injOn hcont_cone.continuousOn
    (injOn_conePi.mono fun _ hx ↦ mem_coneDomainPi_of_splitFour inter_subset_right hx)
  have hT_vol : volume (T '' Sh') = volume Sh' := by
    have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (volume : Measure (Fin 4 → ℝ)) hSh'_meas
      (fun x _ ↦ T.hasFDerivAt.hasFDerivWithinAt) hT_inj.injOn (fun _ ↦ 1)
    rw [← setLIntegral_one (⇑T '' Sh'), hjac]
    simp [hT_det]
  set Z : Set (Fin 4 → ℝ) := {z | z 1 = 0}
  have hZ_vol : volume Z = 0 := volume_coord_eq_zero_fin 1 0
  have hsub : T '' Sh' ⊆ Sh ∪ Z := by
    rintro y ⟨x, ⟨x₀, hx₀, rfl⟩, rfl⟩
    set R := x₀ 0; set b₁ := x₀ 1; set b₂ := x₀ 2; set γ := x₀ 3
    have hx₀' : x₀ = ![R, b₁, b₂, γ] := by ext i; fin_cases i <;> rfl
    have hcone : conePi x₀ = R • conePi ![1, b₁, b₂, γ] := by
      conv_lhs => rw [hx₀']
      exact conePi_smul_one R (b₁, b₂, γ)
    simp only [Set.mem_preimage, splitFour_apply, Set.mem_prod, Set.mem_Ioo] at hx₀
    rcases hx₀ with ⟨hR, hqB'⟩
    have hq_A : mulAction (hypMap (b₁, b₂, γ)) ∈ A := hqB'.1
    have hy_eq : T (conePi x₀) = R • su11ToFin4 (mulAction (hypMap (b₁, b₂, γ))) := by
      rw [hcone, map_smul, ← su11ToFin4_hypMap (b₁, b₂, γ)]
      congr 1; exact hM_compat (hypMap (b₁, b₂, γ))
    rw [hy_eq]
    set g := mulAction (hypMap (b₁, b₂, γ))
    by_cases hg : (SU11.alpha g).im ≠ 0 ∨ 0 ≤ (SU11.alpha g).re
    · left
      obtain ⟨q, hq_dom', hq_eq⟩ := mem_image_hypMap_of_ne g hg
      have hqB : q ∈ B := ⟨by simpa [hq_eq] using hq_A, hq_dom'⟩
      refine ⟨![R, q.1, q.2.1, q.2.2], ?_, ?_⟩
      · simp only [Set.mem_preimage, splitFour_apply, Set.mem_prod, Set.mem_Ioo]; exact ⟨hR, hqB⟩
      · rw [conePi_smul_one, ← su11ToFin4_hypMap, hq_eq]
    · right; push Not at hg; simp [Z, su11ToFin4, hg.1]
  have hle_shell : ENNReal.ofReal (15 / 4) * volume B' ≤
      ENNReal.ofReal (15 / 4) * volume B := by
    rw [← volume_conePi_shell hB_meas inter_subset_right,
      ← volume_conePi_shell hB'_meas inter_subset_right]
    change volume Sh' ≤ volume Sh
    rw [← hT_vol]
    calc volume (T '' Sh')
        ≤ volume (Sh ∪ Z) := measure_mono hsub
      _ ≤ volume Sh + volume Z := measure_union_le _ _
      _ = volume Sh := by rw [hZ_vol, add_zero]
  have hc0 : (ENNReal.ofReal (15 / 4) : ℝ≥0∞) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_lt_top.ne).mp hle_shell

/-- `SU11.haarMeasure` is left-invariant under group multiplication. -/
instance SU11.isMulLeftInvariant_haarMeasure :
    MeasureTheory.Measure.IsMulLeftInvariant SU11.haarMeasure := by
  rw [← forall_measure_preimage_mul_iff]
  intro g₀ A hA
  have hcont_l : Continuous (fun h : SU11 ↦ g₀ * h) := continuous_const.mul continuous_id
  have hcont_linv : Continuous (fun h : SU11 ↦ g₀⁻¹ * h) := continuous_const.mul continuous_id
  refine le_antisymm ?_ ?_
  · exact volume_preimage_hypMap_le (fun h ↦ g₀ * h) hcont_l.measurable
      (leftMat g₀) (det_leftMat g₀) (leftMat_mulVec g₀) hA
  · have hle := volume_preimage_hypMap_le (fun h ↦ g₀⁻¹ * h) hcont_linv.measurable
      (leftMat g₀⁻¹) (det_leftMat g₀⁻¹) (leftMat_mulVec g₀⁻¹) (hA.preimage hcont_l.measurable)
    have hpre : (fun h : SU11 ↦ g₀⁻¹ * h) ⁻¹' ((fun h : SU11 ↦ g₀ * h) ⁻¹' A) = A := by
      ext h; simp
    rwa [hpre] at hle

/-- `SU11.haarMeasure` is right-invariant under group multiplication. -/
instance SU11.isMulRightInvariant_haarMeasure :
    MeasureTheory.Measure.IsMulRightInvariant SU11.haarMeasure := by
  rw [← forall_measure_preimage_mul_right_iff]
  intro g₀ A hA
  have hcont_r : Continuous (fun h : SU11 ↦ h * g₀) := continuous_id.mul continuous_const
  have hcont_rinv : Continuous (fun h : SU11 ↦ h * g₀⁻¹) := continuous_id.mul continuous_const
  refine le_antisymm ?_ ?_
  · exact volume_preimage_hypMap_le (fun h ↦ h * g₀) hcont_r.measurable
      (rightMat g₀) (det_rightMat g₀) (rightMat_mulVec g₀) hA
  · have hle := volume_preimage_hypMap_le (fun h ↦ h * g₀⁻¹) hcont_rinv.measurable
      (rightMat g₀⁻¹) (det_rightMat g₀⁻¹) (rightMat_mulVec g₀⁻¹) (hA.preimage hcont_r.measurable)
    have hpre : (fun h : SU11 ↦ h * g₀⁻¹) ⁻¹' ((fun h : SU11 ↦ h * g₀) ⁻¹' A) = A := by
      ext h; simp
    rwa [hpre] at hle

end PaperLib.Matrix
