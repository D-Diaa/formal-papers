/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Cubic Box Means and Plane-Wave Orthogonality

Cubic box mean functional `MeasureTheory.boxMean` over `[0, L]^d`, asymptotic box-mean limit
predicate `MeasureTheory.TendstoBoxMean` (`L → +∞`), uniform-approximation closure, and complex
plane-wave orthogonality with explicit $O(L^{-1})$ off-resonance decay.

## Main declarations

* `MeasureTheory.boxMean`, `MeasureTheory.boxMean_def`, `MeasureTheory.boxMean_complex_eq`,
  `MeasureTheory.boxMean_zero_left`, `MeasureTheory.boxMean_zero_fn`,
  `MeasureTheory.boxMean_const`, `MeasureTheory.boxMean_congr`, `MeasureTheory.boxMean_add`,
  `MeasureTheory.boxMean_sub`, `MeasureTheory.boxMean_smul`, `MeasureTheory.boxMean_const_mul`,
  `MeasureTheory.boxMean_ofReal`, `MeasureTheory.boxMean_conj`, `MeasureTheory.boxMean_finset_sum`,
  `MeasureTheory.norm_boxMean_le`
* `MeasureTheory.TendstoBoxMean`, `MeasureTheory.tendstoBoxMean_def`,
  `MeasureTheory.tendstoBoxMean_iff`, `MeasureTheory.TendstoBoxMean.unique`,
  `MeasureTheory.tendstoBoxMean_zero`, `MeasureTheory.tendstoBoxMean_const`,
  `MeasureTheory.TendstoBoxMean.congr`, `MeasureTheory.TendstoBoxMean.add`,
  `MeasureTheory.TendstoBoxMean.const_mul`, `MeasureTheory.TendstoBoxMean.ofReal`,
  `MeasureTheory.TendstoBoxMean.conj`, `MeasureTheory.TendstoBoxMean.finset_sum`,
  `MeasureTheory.tendstoBoxMean_of_uniform_approx`
* `MeasureTheory.planeWave`, `MeasureTheory.planeWave_def`, `MeasureTheory.planeWave_apply`,
  `MeasureTheory.planeWave_zero`, `MeasureTheory.planeWave_apply_zero`,
  `MeasureTheory.norm_planeWave`, `MeasureTheory.continuous_planeWave`,
  `MeasureTheory.planeWave_add`, `MeasureTheory.planeWave_neg`,
  `MeasureTheory.planeWave_mul_conj`, `MeasureTheory.planeWave_mulVec_transpose`,
  `MeasureTheory.boxMean_planeWave_eq_prod`, `MeasureTheory.boxMean_planeWave_zero`,
  `MeasureTheory.norm_boxMean_planeWave_le`, `MeasureTheory.tendstoBoxMean_planeWave`,
  `MeasureTheory.tendstoBoxMean_planeWave_mul_conj`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Matrix Real

namespace MeasureTheory

section BoxMean

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cubic box mean `boxMean d L f = (L ^ d)⁻¹ • ∫ z in [0, L]^d, f z`. -/
def boxMean (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → E) : E :=
  (L ^ d)⁻¹ • ∫ z in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), f z

/-- Definitional unfolding of `MeasureTheory.boxMean`. -/
theorem boxMean_def (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → E) :
    boxMean d L f = (L ^ d)⁻¹ • ∫ z in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), f z := by
  rfl

theorem boxMean_complex_eq (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → ℂ) :
    boxMean d L f = ((L ^ d : ℝ) : ℂ)⁻¹ *
      ∫ z in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), f z := by
  rw [boxMean_def, Complex.real_smul, Complex.ofReal_inv]

@[simp]
theorem boxMean_zero_left [CompleteSpace E] (L : ℝ) (f : (Fin 0 → ℝ) → E) :
    boxMean 0 L f = f 0 := by
  rw [boxMean_def, pow_zero, inv_one, one_smul]
  have hpi : Set.univ.pi (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) L) = Set.univ := by
    ext x; simp
  have hfun : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  rw [hfun, hpi, setIntegral_const, Measure.real, volume_pi]
  simp

@[simp]
theorem boxMean_zero_fn (d : ℕ) (L : ℝ) :
    boxMean d L (0 : (Fin d → ℝ) → E) = 0 := by
  simp [boxMean_def]

private lemma volume_box_eq_ofReal {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)) = ENNReal.ofReal (L ^ d) := by
  rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
  simp only [sub_zero, Finset.prod_const, Finset.card_fin]
  rw [ENNReal.ofReal_pow hL]

private lemma volume_real_box_eq {d : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    volume.real (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)) = L ^ d := by
  rw [Measure.real, volume_box_eq_ofReal hL, ENNReal.toReal_ofReal (pow_nonneg hL d)]

@[simp]
theorem boxMean_const [CompleteSpace E] {d : ℕ} {L : ℝ} (hL : 0 < L) (c : E) :
    boxMean d L (fun _ ↦ c) = c := by
  rw [boxMean_def, setIntegral_const, volume_real_box_eq hL.le, smul_smul,
    inv_mul_cancel₀ (pow_pos hL d).ne', one_smul]

theorem boxMean_congr {d : ℕ} (L : ℝ) {f g : (Fin d → ℝ) → E}
    (h : ∀ z ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), f z = g z) :
    boxMean d L f = boxMean d L g := by
  rw [boxMean_def, boxMean_def,
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) h]

theorem boxMean_add {d : ℕ} (L : ℝ) {f g : (Fin d → ℝ) → E}
    (hf : IntegrableOn f (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)))
    (hg : IntegrableOn g (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L))) :
    boxMean d L (f + g) = boxMean d L f + boxMean d L g := by
  rw [boxMean_def, boxMean_def, boxMean_def, Pi.add_def, integral_add hf hg, smul_add]

theorem boxMean_sub {d : ℕ} (L : ℝ) {f g : (Fin d → ℝ) → E}
    (hf : IntegrableOn f (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)))
    (hg : IntegrableOn g (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L))) :
    boxMean d L (f - g) = boxMean d L f - boxMean d L g := by
  rw [boxMean_def, boxMean_def, boxMean_def, Pi.sub_def, integral_sub hf hg, smul_sub]

theorem boxMean_smul (d : ℕ) (L : ℝ) (c : ℝ) (f : (Fin d → ℝ) → E) :
    boxMean d L (c • f) = c • boxMean d L f := by
  rw [boxMean_def, boxMean_def, Pi.smul_def, integral_smul, smul_comm]

theorem boxMean_const_mul (d : ℕ) (L : ℝ) (c : ℂ) (f : (Fin d → ℝ) → ℂ) :
    boxMean d L (fun z ↦ c * f z) = c * boxMean d L f := by
  rw [boxMean_complex_eq, boxMean_complex_eq, integral_const_mul]
  ring

theorem boxMean_ofReal (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → ℝ) :
    boxMean d L (fun z ↦ (f z : ℂ)) = (boxMean (E := ℝ) d L f : ℂ) := by
  rw [boxMean_complex_eq, boxMean_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  congr 1
  exact integral_ofReal

theorem boxMean_conj (d : ℕ) (L : ℝ) (f : (Fin d → ℝ) → ℂ) :
    boxMean d L (fun z ↦ star (f z)) = star (boxMean d L f) := by
  rw [boxMean_complex_eq, boxMean_complex_eq]
  have hstar : (fun z ↦ star (f z)) = fun z ↦ (starRingEnd ℂ) (f z) := rfl
  rw [hstar, integral_conj, star_mul']
  simp [Complex.conj_ofReal]

theorem boxMean_finset_sum {ι : Type*} (s : Finset ι) (d : ℕ) (L : ℝ)
    (f : ι → (Fin d → ℝ) → E)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L))) :
    boxMean d L (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, boxMean d L (f i) := by
  simp only [boxMean_def, integral_finsetSum s hf, Finset.smul_sum]

/-- Uniform bound on `boxMean`: if `0 < L` and `‖f z‖ ≤ M` on `[0, L]^d`, then
`‖boxMean d L f‖ ≤ M`. -/
theorem norm_boxMean_le {d : ℕ} {L M : ℝ} (hL : 0 < L)
    {f : (Fin d → ℝ) → E}
    (hM : ∀ z ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), ‖f z‖ ≤ M) :
    ‖boxMean d L f‖ ≤ M := by
  have hlt : volume (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)) < ⊤ := by
    rw [volume_box_eq_ofReal hL.le]
    exact ENNReal.ofReal_lt_top
  rw [boxMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hL.le d))]
  calc (L ^ d)⁻¹ * ‖∫ z in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L), f z‖
      ≤ (L ^ d)⁻¹ * (M * volume.real (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L))) :=
        mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const hlt hM)
          (inv_nonneg.2 (pow_nonneg hL.le d))
    _ = (L ^ d)⁻¹ * (M * L ^ d) := by rw [volume_real_box_eq hL.le]
    _ = M := by field_simp [(pow_pos hL d).ne']

/-- Asymptotic box-mean convergence predicate `lim_{L → +∞} boxMean d L f = c`. -/
def TendstoBoxMean (d : ℕ) (f : (Fin d → ℝ) → E) (c : E) : Prop :=
  Tendsto (fun L : ℝ ↦ boxMean d L f) atTop (𝓝 c)

/-- Definitional unfolding of `MeasureTheory.TendstoBoxMean`. -/
theorem tendstoBoxMean_def (d : ℕ) (f : (Fin d → ℝ) → E) (c : E) :
    TendstoBoxMean d f c = Tendsto (fun L : ℝ ↦ boxMean d L f) atTop (𝓝 c) := by
  rfl

theorem tendstoBoxMean_iff (d : ℕ) (f : (Fin d → ℝ) → E) (c : E) :
    TendstoBoxMean d f c ↔ Tendsto (fun L : ℝ ↦ boxMean d L f) atTop (𝓝 c) :=
  Iff.rfl

theorem TendstoBoxMean.unique {d : ℕ} {f : (Fin d → ℝ) → E} {c₁ c₂ : E}
    (h₁ : TendstoBoxMean d f c₁) (h₂ : TendstoBoxMean d f c₂) : c₁ = c₂ :=
  tendsto_nhds_unique h₁ h₂

@[simp]
theorem tendstoBoxMean_zero (d : ℕ) : TendstoBoxMean d (0 : (Fin d → ℝ) → E) 0 := by
  simp only [tendstoBoxMean_def, boxMean_zero_fn, tendsto_const_nhds]

theorem tendstoBoxMean_const [CompleteSpace E] (d : ℕ) (c : E) :
    TendstoBoxMean d (fun _ ↦ c) c :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (boxMean_const hL c).symm

theorem TendstoBoxMean.congr {d : ℕ} {f g : (Fin d → ℝ) → E} {c : E}
    (hfg : ∀ z, f z = g z) (hf : TendstoBoxMean d f c) : TendstoBoxMean d g c := by
  have h : f = g := funext hfg
  subst h
  exact hf

theorem TendstoBoxMean.add {d : ℕ} {f g : (Fin d → ℝ) → E} {c₁ c₂ : E}
    (hf_int : ∀ᶠ L in atTop, IntegrableOn f (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)))
    (hg_int : ∀ᶠ L in atTop, IntegrableOn g (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)))
    (hf : TendstoBoxMean d f c₁) (hg : TendstoBoxMean d g c₂) :
    TendstoBoxMean d (f + g) (c₁ + c₂) := by
  refine (Filter.Tendsto.add hf hg).congr' ?_
  filter_upwards [hf_int, hg_int] with L hfL hgL
  exact (boxMean_add L hfL hgL).symm

theorem TendstoBoxMean.const_mul {d : ℕ} (c : ℂ) {f : (Fin d → ℝ) → ℂ} {m : ℂ}
    (hf : TendstoBoxMean d f m) : TendstoBoxMean d (fun z ↦ c * f z) (c * m) :=
  (Filter.Tendsto.const_mul c hf).congr fun L ↦ (boxMean_const_mul d L c f).symm

theorem TendstoBoxMean.ofReal {d : ℕ} {f : (Fin d → ℝ) → ℝ} {c : ℝ}
    (hf : TendstoBoxMean d f c) : TendstoBoxMean d (fun z ↦ (f z : ℂ)) (c : ℂ) :=
  (Complex.continuous_ofReal.continuousAt.tendsto.comp hf).congr fun L ↦ (boxMean_ofReal d L f).symm

theorem TendstoBoxMean.conj {d : ℕ} {f : (Fin d → ℝ) → ℂ} {c : ℂ}
    (hf : TendstoBoxMean d f c) : TendstoBoxMean d (fun z ↦ star (f z)) (star c) :=
  (continuous_star.continuousAt.tendsto.comp hf).congr fun L ↦ (boxMean_conj d L f).symm

theorem TendstoBoxMean.finset_sum {ι : Type*} (s : Finset ι) {d : ℕ}
    (f : ι → (Fin d → ℝ) → ℂ) (c : ι → ℂ) (hcont : ∀ i ∈ s, Continuous (f i))
    (hc : ∀ i ∈ s, TendstoBoxMean d (f i) (c i)) :
    TendstoBoxMean d (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, c i) := by
  refine (tendsto_finsetSum s fun i hi ↦ hc i hi).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
  symm
  exact boxMean_finset_sum s d L f fun i hi ↦
    (hcont i hi).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Box-mean convergence is closed under uniform approximation. -/
theorem tendstoBoxMean_of_uniform_approx {d : ℕ} {f : (Fin d → ℝ) → E} {c : E}
    (hf_int : ∀ L > (0 : ℝ), IntegrableOn f (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L)))
    (happrox : ∀ ε > 0, ∃ (g : (Fin d → ℝ) → E) (cg : E),
      (∀ L > (0 : ℝ), IntegrableOn g (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L))) ∧
      (∀ z, ‖f z - g z‖ ≤ ε) ∧ ‖c - cg‖ ≤ ε ∧ TendstoBoxMean d g cg) :
    TendstoBoxMean d f c := by
  rw [tendstoBoxMean_def, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨g, cg, hg_int, hfg, hcg, hg_lim⟩ := happrox (δ / 3) (by positivity)
  rw [tendstoBoxMean_def, Metric.tendsto_atTop] at hg_lim
  obtain ⟨L₀, hL₀⟩ := hg_lim (δ / 3) (by positivity)
  refine ⟨max L₀ 1, fun L hL ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right L₀ 1).trans hL)
  have h1 : dist (boxMean d L f) (boxMean d L g) ≤ δ / 3 := by
    rw [dist_eq_norm, ← boxMean_sub L (hf_int L hLpos) (hg_int L hLpos)]
    exact norm_boxMean_le hLpos fun z _ ↦ hfg z
  have h2 : dist (boxMean d L g) cg < δ / 3 := hL₀ L ((le_max_left L₀ 1).trans hL)
  have h3 : dist cg c ≤ δ / 3 := by rw [dist_comm, dist_eq_norm]; exact hcg
  calc dist (boxMean d L f) c
      ≤ dist (boxMean d L f) (boxMean d L g) + dist (boxMean d L g) c := dist_triangle _ _ _
    _ ≤ dist (boxMean d L f) (boxMean d L g) + (dist (boxMean d L g) cg + dist cg c) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < δ / 3 + (δ / 3 + δ / 3) := by linarith
    _ = δ := by ring

end BoxMean

section PlaneWave

variable {d n : ℕ}

/-- Complex plane wave `planeWave q z = exp (i ∑ i, q i * z i)` on `Fin d → ℝ`. -/
def planeWave (q z : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (z i : ℂ))

/-- Definitional unfolding of `MeasureTheory.planeWave`. -/
theorem planeWave_def (q z : Fin d → ℝ) :
    planeWave q z = Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (z i : ℂ)) := by
  rfl

theorem planeWave_apply (q z : Fin d → ℝ) :
    planeWave q z = Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (z i : ℂ)) :=
  rfl

@[simp]
theorem planeWave_zero (z : Fin d → ℝ) : planeWave (0 : Fin d → ℝ) z = 1 := by
  simp [planeWave_apply]

@[simp]
theorem planeWave_apply_zero (q : Fin d → ℝ) : planeWave q (0 : Fin d → ℝ) = 1 := by
  simp [planeWave_apply]

@[simp]
theorem norm_planeWave (q z : Fin d → ℝ) : ‖planeWave q z‖ = 1 := by
  have hre : (Complex.I * ∑ i : Fin d, (q i : ℂ) * (z i : ℂ)).re = 0 := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [planeWave_apply, Complex.norm_exp, hre, Real.exp_zero]

theorem continuous_planeWave (q : Fin d → ℝ) : Continuous (planeWave q) := by
  unfold planeWave
  fun_prop

theorem planeWave_add (q₁ q₂ z : Fin d → ℝ) :
    planeWave (q₁ + q₂) z = planeWave q₁ z * planeWave q₂ z := by
  simp only [planeWave_apply, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
    mul_add, Complex.exp_add]

theorem planeWave_neg (q z : Fin d → ℝ) : planeWave (-q) z = star (planeWave q z) := by
  simp only [planeWave_apply, Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
    mul_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

theorem planeWave_mul_conj (q₁ q₂ z : Fin d → ℝ) :
    planeWave q₁ z * star (planeWave q₂ z) = planeWave (q₁ - q₂) z := by
  rw [← planeWave_neg, ← planeWave_add, sub_eq_add_neg]

theorem planeWave_mulVec_transpose (c : ℝ) (P : Matrix (Fin d) (Fin n) ℝ) (k : Fin n → ℤ)
    (z : Fin d → ℝ) :
    Complex.exp (Complex.I * (c : ℂ) * ∑ j : Fin n, (k j : ℂ) * ((Pᵀ *ᵥ z) j : ℂ)) =
      planeWave (c • (P *ᵥ (fun j ↦ (k j : ℝ)))) z := by
  rw [planeWave_apply]
  congr 1
  have hdot : ∑ j : Fin n, (k j : ℝ) * (Pᵀ *ᵥ z) j =
      ∑ i : Fin d, (P *ᵥ (fun j ↦ (k j : ℝ))) i * z i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hdotC : ∑ j : Fin n, (k j : ℂ) * ((Pᵀ *ᵥ z) j : ℂ) =
      ∑ i : Fin d, (((P *ᵥ (fun j ↦ (k j : ℝ))) i : ℝ) : ℂ) * (z i : ℂ) := by
    exact_mod_cast hdot
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← Finset.mul_sum, mul_assoc]
  rw [hdotC]

/-- Factorized product formula for the box mean of a plane wave on `[0, L]^d`. -/
theorem boxMean_planeWave_eq_prod {L : ℝ} (hL : 0 < L) (q : Fin d → ℝ) :
    boxMean d L (planeWave q) = ((L ^ d : ℝ) : ℂ)⁻¹ *
      ∏ i : Fin d, ∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q i : ℂ) * (t : ℂ)) := by
  rw [boxMean_complex_eq]
  congr 1
  have hprod : (fun z : Fin d → ℝ ↦ planeWave q z) =
      fun z ↦ ∏ i : Fin d, Complex.exp (Complex.I * (q i : ℂ) * (z i : ℂ)) := by
    funext z
    simp only [planeWave_apply, Finset.mul_sum, Complex.exp_sum, mul_assoc]
  rw [hprod, volume_pi, Measure.restrict_pi_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (E := fun _ : Fin d ↦ ℝ)
      (μ := fun _ : Fin d ↦ volume.restrict (Set.Icc 0 L))
      (fun i t ↦ Complex.exp (Complex.I * (q i : ℂ) * (t : ℂ)))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hL.le]

theorem boxMean_planeWave_zero {L : ℝ} (hL : 0 < L) :
    boxMean d L (planeWave (0 : Fin d → ℝ)) = 1 := by
  rw [show planeWave (0 : Fin d → ℝ) = fun _ ↦ 1 from funext planeWave_zero]
  exact boxMean_const hL 1

/-- Quantitative $O(L^{-1})$ off-resonance decay for `boxMean d L (planeWave q)` when
`q i ≠ 0`. -/
theorem norm_boxMean_planeWave_le {L : ℝ} (hL : 0 < L) {q : Fin d → ℝ} {i : Fin d}
    (hi : q i ≠ 0) :
    ‖boxMean d L (planeWave q)‖ ≤ 2 / (L * |q i|) := by
  rw [boxMean_planeWave_eq_prod hL, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hL.le d), Complex.norm_prod]
  have hi_bound : ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q i : ℂ) * (t : ℂ))‖ ≤
      2 / |q i| := by
    have hne : Complex.I * (q i : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hi)
    have hint : ∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q i : ℂ) * (t : ℂ)) =
        (Complex.exp (Complex.I * (q i : ℂ) * (L : ℂ)) - 1) / (Complex.I * (q i : ℂ)) := by
      simpa using integral_exp_mul_complex (a := (0 : ℝ)) (b := L) hne
    rw [hint, norm_div, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    calc ‖Complex.exp (Complex.I * (q i : ℂ) * (L : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (q i : ℂ) * (L : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
          have hre : (Complex.I * (q i : ℂ) * (L : ℂ)).re = 0 := by
            rw [mul_assoc, ← Complex.ofReal_mul]; simp
          rw [Complex.norm_exp, hre, Real.exp_zero, norm_one]; norm_num
  have hother (j : Fin d) :
      ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q j : ℂ) * (t : ℂ))‖ ≤ L := by
    calc ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q j : ℂ) * (t : ℂ))‖
        ≤ 1 * |L - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
          have hre : (Complex.I * (q j : ℂ) * (t : ℂ)).re = 0 := by
            rw [mul_assoc, ← Complex.ofReal_mul]; simp
          rw [Complex.norm_exp, hre, Real.exp_zero]
      _ = L := by rw [one_mul, sub_zero, abs_of_pos hL]
  have hprod_le : ∏ j : Fin d, ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q j : ℂ) * (t : ℂ))‖ ≤
      (2 / |q i|) * L ^ (d - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine mul_le_mul hi_bound ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have hprod_erase : ∀ (s : Finset (Fin d)),
        ∏ j ∈ s, ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q j : ℂ) * (t : ℂ))‖ ≤
          L ^ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hother a) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hL.le
    exact (hprod_erase (Finset.univ.erase i)).trans_eq (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin])
  have hd : 1 ≤ d := Fin.pos i
  calc (L ^ d)⁻¹ * ∏ j : Fin d, ‖∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (q j : ℂ) * (t : ℂ))‖
      ≤ (L ^ d)⁻¹ * ((2 / |q i|) * L ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.2 (pow_nonneg hL.le d))
    _ = 2 / (L * |q i|) := by
        have hpow : L ^ d = L * L ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
        rw [hpow]
        field_simp [hL.ne', abs_ne_zero.2 hi, (pow_pos hL (d - 1)).ne']

/-- Plane-wave box mean limit: `1` for `q = 0`, `0` for `q ≠ 0`. -/
theorem tendstoBoxMean_planeWave (d : ℕ) (q : Fin d → ℝ) :
    TendstoBoxMean d (planeWave q) (if q = 0 then 1 else 0) := by
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    rw [show planeWave (0 : Fin d → ℝ) = fun _ ↦ 1 from funext planeWave_zero]
    exact tendstoBoxMean_const d 1
  · simp only [hq, ↓reduceIte, tendstoBoxMean_def]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_id.atTop_mul_const (abs_pos.2 hi)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact norm_boxMean_planeWave_le hL hi

/-- Orthogonality of plane waves under `boxMean`: `boxMean (planeWave q₁ * star (planeWave q₂))`
converges to `1` if `q₁ = q₂` and `0` otherwise. -/
theorem tendstoBoxMean_planeWave_mul_conj (d : ℕ) (q₁ q₂ : Fin d → ℝ) :
    TendstoBoxMean d (fun z ↦ planeWave q₁ z * star (planeWave q₂ z))
      (if q₁ = q₂ then 1 else 0) := by
  have hcongr : (fun z ↦ planeWave q₁ z * star (planeWave q₂ z)) = planeWave (q₁ - q₂) :=
    funext (planeWave_mul_conj q₁ q₂)
  rw [hcongr, show (if q₁ = q₂ then (1 : ℂ) else 0) = if q₁ - q₂ = 0 then 1 else 0 by
    simp [sub_eq_zero]]
  exact tendstoBoxMean_planeWave d (q₁ - q₂)

end PlaneWave

end MeasureTheory

end
