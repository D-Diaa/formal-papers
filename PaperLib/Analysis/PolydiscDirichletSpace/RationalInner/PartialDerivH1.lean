/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.SliceBlaschke
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Partial-Derivative $H^1(\mathbb{D}^n)$ Bound and Exact Norm for Rational Inner Functions

This module proves that for any rational inner function $\phi = u \, \tilde{p}/p$ on
$\mathbb{D}^n$ with $p$ zero-free on $\mathbb{D}^n$ and `IsRelPrime p (mvPolyReflect d p)`,
every coordinate partial derivative $\partial_{z_k}\phi$ belongs to $H^1(\mathbb{D}^n)$
(`PolydiscHardy 1 n`) with exact Hardy norm $\|\partial_{z_k}\phi\|_{H^1(\mathbb{D}^n)} = d_k$.

## Main declarations

* `Complex.differentiableOn_partialDeriv_rationalInner`,
  `Complex.satisfiesPolydiscHardyBound_partialDeriv_rationalInner`,
  `Complex.partialDerivRationalInnerHardy`,
  `Complex.partialDerivRationalInnerHardy_apply`,
  `Complex.norm_partialDerivRationalInnerHardy_eq`,
  `Complex.iSup_polydiscRadialMean_partialDeriv_rationalInner_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Section 4 (cont.): Partial-Derivative $H^1(\mathbb{D}^n)$ Norm Identity -/

section PartialDerivH1

private lemma norm_fourier_one_eq_one (θ : AddCircle (1 : ℝ)) :
    ‖fourier (T := 1) (1 : ℤ) θ‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma differentiableOn_mvPoly_div {n : ℕ} (q p : MvPolynomial (Fin n) ℂ)
    (s : Set (Fin n → ℂ)) (hp_nz : ∀ z ∈ s, eval z p ≠ 0) :
    DifferentiableOn ℂ (fun z ↦ eval z q / eval z p) s := by
  have heq : (fun z ↦ eval z q / eval z p) = (fun z ↦ eval z q) * (fun z ↦ (eval z p)⁻¹) :=
    funext fun z ↦ div_eq_mul_inv _ _
  rw [heq]
  exact fun z hz ↦ ((MvPolynomial.differentiable_eval q z).mul
    ((differentiableAt_inv (hp_nz z hz)).comp z
      (MvPolynomial.differentiable_eval p z))).differentiableWithinAt

private lemma hasDerivAt_eval_update {n : ℕ} (k : Fin n) (p : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    HasDerivAt (fun s ↦ eval (Function.update z k s) p) (eval z (pderiv k p)) (z k) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [pderiv_C] using hasDerivAt_const (z k) c
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext s; simp
    · simp
  | mul_X p i hp =>
    have hXi : HasDerivAt (fun s ↦ Function.update z k s i) (if i = k then 1 else 0) (z k) := by
      rcases eq_or_ne i k with rfl | hne
      · convert hasDerivAt_id (z i) <;> simp
      · convert hasDerivAt_const (z k) (z i) <;> simp [hne]
    have hmul := hp.mul hXi
    convert hmul using 1
    · funext s; simp
    · rcases eq_or_ne i k with rfl | hne
      · simp [Function.update_eq_self]; ring
      · simp [Function.update_eq_self, hne]; ring

private lemma partialDeriv_mvPoly_eval {n : ℕ} (k : Fin n) (p : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    TauCeti.partialDeriv k (fun w ↦ eval w p) z = eval z (pderiv k p) := by
  rw [TauCeti.partialDeriv_eq_deriv_update ((MvPolynomial.differentiable_eval p) z)]
  exact (hasDerivAt_eval_update k p z).deriv

private lemma partialDeriv_rational_eq {n : ℕ} (k : Fin n) {p q : MvPolynomial (Fin n) ℂ}
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0) {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    TauCeti.partialDeriv k (fun w ↦ eval w q / eval w p) z =
      (eval z (pderiv k q) * eval z p - eval z q * eval z (pderiv k p)) / (eval z p) ^ 2 := by
  have hdiff : DifferentiableAt ℂ (fun w ↦ eval w q / eval w p) z :=
    (differentiableOn_mvPoly_div q p (unitPolydisc n) hp_nz z hz).differentiableAt
      ((isOpen_unitPolydisc _).mem_nhds hz)
  rw [TauCeti.partialDeriv_eq_deriv_update hdiff]
  have hdiv := (hasDerivAt_eval_update k q z).fun_div (hasDerivAt_eval_update k p z)
    (by simpa only [Function.update_eq_self] using hp_nz z hz)
  simpa only [Function.update_eq_self] using hdiv.deriv

private lemma norm_partialDeriv_le_of_norm_le_one {m : ℕ} (k : Fin (m + 1))
    {f : (Fin (m + 1) → ℂ) → ℂ} (hf_diff : DifferentiableOn ℂ f (unitPolydisc (m + 1)))
    (hf_le : ∀ w ∈ unitPolydisc (m + 1), ‖f w‖ ≤ 1)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) {ζ_k : ℂ} (hζk : ‖ζ_k‖ = 1)
    {w' : Fin m → ℂ} (hw' : w' ∈ unitPolydisc m) :
    ‖TauCeti.partialDeriv k f (Fin.insertNth k ((r_k : ℂ) * ζ_k) w')‖ ≤ 2 / (1 - r_k) := by
  let z_k : ℂ := (r_k : ℂ) * ζ_k
  let z : Fin (m + 1) → ℂ := Fin.insertNth k z_k w'
  have hz_mem : z ∈ unitPolydisc (m + 1) := mem_unitPolydisc_iff.mpr fun i ↦ by
    rcases eq_or_ne i k with hik | hne
    · dsimp only [z]
      rw [hik, Fin.insertNth_apply_same, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
        hζk, mul_one]; exact hrk.2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      dsimp only [z]; rw [Fin.insertNth_apply_succAbove]; exact mem_unitPolydisc_iff.mp hw' j
  have hf_at : DifferentiableAt ℂ f z :=
    hf_diff.differentiableAt ((isOpen_unitPolydisc _).mem_nhds hz_mem)
  rw [TauCeti.partialDeriv_eq_deriv_update hf_at]
  have hline_eq : (fun s : ℂ ↦ f (Function.update z k s)) = fun s ↦ f (Fin.insertNth k s w') := by
    funext s; congr 1; ext i
    rcases eq_or_ne i k with hik | hne
    · dsimp only [z]; rw [hik, Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      dsimp only [z]; rw [Function.update_of_ne hne, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove]
  have hzk_eq : z k = z_k := by
    change Fin.insertNth (α := fun _ ↦ ℂ) k z_k w' k = z_k
    exact Fin.insertNth_apply_same (α := fun _ ↦ ℂ) k z_k w'
  rw [hline_eq, hzk_eq]
  let ρ : ℝ := (1 - r_k) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hrk.2]
  have hsub : Metric.closedBall z_k ρ ⊆ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖s - z_k‖ ≤ ρ := mem_closedBall_iff_norm.mp hs
    have hzk_norm : ‖z_k‖ = r_k := by
      simp [z_k, Complex.norm_real, Real.norm_of_nonneg hrk.1, hζk]
    calc ‖s‖ = ‖(s - z_k) + z_k‖ := by ring_nf
      _ ≤ ‖s - z_k‖ + ‖z_k‖ := norm_add_le _ _
      _ ≤ ρ + r_k := add_le_add hdist hzk_norm.le
      _ = (1 + r_k) / 2 := by dsimp [ρ]; ring
      _ < 1 := by linarith [hrk.2]
  have hg_diff : DifferentiableOn ℂ (fun s ↦ f (Fin.insertNth k s w'))
      (Metric.closedBall z_k ρ) := by
    refine hf_diff.comp (differentiable_pi.mpr fun i ↦ ?_).differentiableOn fun u hu ↦
      mem_unitPolydisc_iff.mpr fun i ↦ ?_
    · rcases eq_or_ne i k with rfl | hne
      · simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp
    · rcases eq_or_ne i k with rfl | hne
      · simpa using mem_ball_zero_iff.mp (hsub hu)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using mem_unitPolydisc_iff.mp hw' j
  have hdiff_cl : DiffContOnCl ℂ (fun s ↦ f (Fin.insertNth k s w')) (Metric.ball z_k ρ) := by
    refine (hg_diff.mono ?_).diffContOnCl
    rw [closure_ball z_k hρ.ne']
  have hbd : ∀ s ∈ Metric.sphere z_k ρ, ‖f (Fin.insertNth k s w')‖ ≤ 1 := fun s hs ↦
    hf_le _ (mem_unitPolydisc_iff.mpr fun i ↦ by
      rcases eq_or_ne i k with rfl | hne
      · simpa using mem_ball_zero_iff.mp (hsub (sphere_subset_closedBall hs))
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa using mem_unitPolydisc_iff.mp hw' j)
  calc ‖deriv (fun s ↦ f (Fin.insertNth k s w')) z_k‖ ≤ 1 / ρ :=
        _root_.Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff_cl hbd
    _ = 2 / (1 - r_k) := by dsimp [ρ]; field_simp

private lemma polydiscRadialPoint_insertNth {m : ℕ} (k : Fin (m + 1)) (r_k : ℝ) (r' : Fin m → ℝ)
    (θ_k : AddCircle (1 : ℝ)) (θ' : Fin m → AddCircle (1 : ℝ)) :
    polydiscRadialPoint (Fin.insertNth k r_k r') (Fin.insertNth k θ_k θ') =
      Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
        (polydiscRadialPoint r' θ') := by
  ext i
  rcases eq_or_ne i k with rfl | hne
  · simp [polydiscRadialPoint_apply]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [polydiscRadialPoint_apply]

private lemma slice_rational_deriv_eq_deriv_blaschkeProduct {m : ℕ} (k : Fin (m + 1))
    {p q N_poly : MvPolynomial (Fin (m + 1)) ℂ} {u u₀ : Circle} {A : Multiset ℂ}
    {ζ' : Fin m → ℂ} (hN : N_poly = C (u : ℂ) * (pderiv k q * p - q * pderiv k p))
    (hp_sl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, eval (Fin.insertNth k w ζ') p ≠ 0)
    (hbl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (u : ℂ) * eval (Fin.insertNth k w ζ') q / eval (Fin.insertNth k w ζ') p =
        blaschkeProduct u₀ A w)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    eval (Fin.insertNth k w ζ') N_poly / (eval (Fin.insertNth k w ζ') p) ^ 2 =
      deriv (blaschkeProduct u₀ A) w := by
  let z : Fin (m + 1) → ℂ := Fin.insertNth k w ζ'
  have hup (s : ℂ) : Function.update z k s = Fin.insertNth k s ζ' := by
    ext i; rcases eq_or_ne i k with hik | hne
    · dsimp only [z]; rw [hik, Function.update_self, Fin.insertNth_apply_same]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      dsimp only [z]; rw [Function.update_of_ne hne, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove]
  have hzk : z k = w := by
    change Fin.insertNth (α := fun _ ↦ ℂ) k w ζ' k = w
    exact Fin.insertNth_apply_same (α := fun _ ↦ ℂ) k w ζ'
  have hq_d : HasDerivAt (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q)
      ((u : ℂ) * eval z (pderiv k q)) w := by
    have h := (hasDerivAt_eval_update k q z).const_mul (u : ℂ)
    simpa only [hup, hzk] using h
  have hp_d : HasDerivAt (fun s ↦ eval (Fin.insertNth k s ζ') p) (eval z (pderiv k p)) w := by
    have h := hasDerivAt_eval_update k p z
    simpa only [hup, hzk] using h
  have hrat_d : HasDerivAt
      (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q / eval (Fin.insertNth k s ζ') p)
      (((u : ℂ) * eval z (pderiv k q) * eval (Fin.insertNth k w ζ') p -
        (u : ℂ) * eval (Fin.insertNth k w ζ') q * eval z (pderiv k p)) /
        (eval (Fin.insertNth k w ζ') p) ^ 2) w :=
    hq_d.div hp_d (hp_sl w (ball_subset_closedBall hw))
  have hev :
      (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q / eval (Fin.insertNth k s ζ') p) =ᶠ[𝓝 w]
      blaschkeProduct u₀ A :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun s hs ↦ hbl s (ball_subset_closedBall hs)
  have hderiv_eq : deriv (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q /
      eval (Fin.insertNth k s ζ') p) w = deriv (blaschkeProduct u₀ A) w := hev.deriv_eq
  rw [← hderiv_eq, hrat_d.deriv, hN, map_mul, eval_C, map_sub, map_mul, map_mul]
  change _ = ((u : ℂ) * eval z (pderiv k q) * eval z p -
    (u : ℂ) * eval z q * eval z (pderiv k p)) / (eval z p) ^ 2
  ring

private lemma integrable_radial_slice_partialDeriv {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
      ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
        (polydiscRadialPoint (fun _ ↦ 1) pair.2))
          (C (u : ℂ) * (pderiv k (mvPolyReflect d p) * p - mvPolyReflect d p * pderiv k p)) /
        (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
          (polydiscRadialPoint (fun _ ↦ 1) pair.2)) p) ^ 2‖)
      ((@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).prod (polydiscTorusMeasure m)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let q := mvPolyReflect d p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ := C (u : ℂ) * (pderiv k q * p - q * pderiv k p)
  have hpair_cont : Continuous (fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
      Fin.insertNth (α := fun _ ↦ ℂ) k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
        (polydiscRadialPoint (fun _ ↦ 1) pair.2)) := continuous_pi fun i ↦ by
    rcases eq_or_ne i k with hik | hne
    · subst hik
      have h1 : Continuous fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
          (r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1 := by fun_prop
      simpa only [Fin.insertNth_apply_same] using h1
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      have h2 : Continuous fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
          polydiscRadialPoint (fun _ ↦ 1) pair.2 j :=
        (continuous_apply j).comp ((continuous_polydiscRadialPoint _).comp continuous_snd)
      simpa only [Fin.insertNth_apply_succAbove] using h2
  have hmeas_g : AEStronglyMeasurable
      (fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
          (polydiscRadialPoint (fun _ ↦ 1) pair.2)) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
            (polydiscRadialPoint (fun _ ↦ 1) pair.2)) p) ^ 2‖)
      ((@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).prod (polydiscTorusMeasure m)) :=
    ((N_poly.continuous_eval.comp hpair_cont).measurable.div
      ((p.continuous_eval.comp hpair_cont).pow 2).measurable).norm.aestronglyMeasurable
  refine (integrable_const (2 / (1 - r_k))).mono' hmeas_g ?_
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u)] with pair
    ⟨u₀, A, hp_sl, hA_zeros, _, hbl⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  let z_k : ℂ := (r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1
  have hzk_ball : z_k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
      norm_fourier_one_eq_one, mul_one]; exact hrk.2
  rw [slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl hzk_ball]
  let ρ : ℝ := (1 - r_k) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hrk.2]
  have hsub : Metric.closedBall z_k ρ ⊆ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    have hdist : ‖s - z_k‖ ≤ ρ := mem_closedBall_iff_norm.mp hs
    have hzk_n : ‖z_k‖ = r_k := by
      simp [z_k, Complex.norm_real, Real.norm_of_nonneg hrk.1]
    calc ‖s‖ = ‖(s - z_k) + z_k‖ := by ring_nf
      _ ≤ ‖s - z_k‖ + ‖z_k‖ := norm_add_le _ _
      _ ≤ ρ + r_k := add_le_add hdist hzk_n.le
      _ = (1 + r_k) / 2 := by dsimp [ρ]; ring
      _ < 1 := by linarith [hrk.2]
  have hdiff_cl : DiffContOnCl ℂ (blaschkeProduct u₀ A) (Metric.ball z_k ρ) := by
    refine ((differentiableOn_blaschkeProduct_closedBall u₀ hA_zeros).mono ?_).diffContOnCl
    rw [closure_ball z_k hρ.ne']; exact hsub.trans ball_subset_closedBall
  have hbd : ∀ s ∈ Metric.sphere z_k ρ, ‖blaschkeProduct u₀ A s‖ ≤ 1 := fun s hs ↦
    norm_blaschkeProduct_le_one u₀ hA_zeros (hsub (sphere_subset_closedBall hs))
  calc ‖deriv (blaschkeProduct u₀ A) z_k‖ ≤ 1 / ρ :=
        _root_.Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff_cl hbd
    _ = 2 / (1 - r_k) := by dsimp [ρ]; field_simp

private lemma tendsto_radial_slice_integral_partialDeriv {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦
      polydiscRadialMean 1
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p))
        (Fin.insertNth k r_k (fun _ ↦ t))) (𝓝[<] 1)
      (𝓝 (∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ'))
            (C (u : ℂ) * (pderiv k (mvPolyReflect d p) * p - mvPolyReflect d p * pderiv k p)) /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖
        ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ ∂polydiscTorusMeasure m)) := by
  let q := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q / eval z p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ := C (u : ℂ) * (pderiv k q * p - q * pderiv k p)
  have hderiv_eq : ∀ z ∈ unitPolydisc (m + 1),
      TauCeti.partialDeriv k φ z = eval z N_poly / (eval z p) ^ 2 := fun z hz ↦ by
    let c : ℂ := (u : ℂ)
    dsimp [φ, N_poly]
    change TauCeti.partialDeriv k (fun w ↦ c * eval w q / eval w p) z =
      eval z (C c * (pderiv k q * p - q * pderiv k p)) / (eval z p) ^ 2
    rw [show (fun w ↦ c * eval w q / eval w p) = fun w ↦ eval w (C c * q) / eval w p from
        funext fun w ↦ by simp [mul_div_assoc],
      partialDeriv_rational_eq k hp_nz hz, pderiv_C_mul]
    simp only [map_mul, map_sub, eval_C]; ring
  have hderiv_diff : DifferentiableOn ℂ (TauCeti.partialDeriv k φ) (unitPolydisc (m + 1)) := by
    refine DifferentiableOn.congr (f := fun z ↦ eval z N_poly / eval z (p ^ 2))
      (differentiableOn_mvPoly_div N_poly (p ^ 2) (unitPolydisc (m + 1)) fun z hz ↦ by
        rw [map_pow]; exact pow_ne_zero 2 (hp_nz z hz))
      (fun z hz ↦ by rw [hderiv_eq z hz, map_pow])
  have hφ_inn : IsRationalInner (m + 1) φ := isRationalInner_mvPolyReflect hd hp_nz u
  have hφ_diff : DifferentiableOn ℂ φ (unitPolydisc (m + 1)) := hφ_inn.differentiableOn
  have hφ_le : ∀ w ∈ unitPolydisc (m + 1), ‖φ w‖ ≤ 1 := fun w hw ↦ hφ_inn.norm_le_one hw
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) k).symm
  have hmp : MeasurePreserving e
      ((AddCircle.haarAddCircle (T := 1)).prod (polydiscTorusMeasure m))
      (polydiscTorusMeasure (m + 1)) := by
    rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) k).symm
  have hbound_dom : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ θ : Fin (m + 1) → AddCircle (1 : ℝ),
      ‖‖TauCeti.partialDeriv k φ
        (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ (1 : ℝ)‖ ≤
        2 / (1 - r_k) := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht θ
    rw [Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _)]
    let θ_k := θ k
    let θ' : Fin m → AddCircle (1 : ℝ) := fun j ↦ θ (k.succAbove j)
    have hθ_eq : θ = Fin.insertNth k θ_k θ' := by
      ext i; rcases eq_or_ne i k with rfl | hne
      · simp [θ_k]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [θ']
    have hrt : polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ =
        Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ t) θ') := by
      rw [hθ_eq, polydiscRadialPoint_insertNth]
    rw [hrt]
    exact norm_partialDeriv_le_of_norm_le_one k hφ_diff hφ_le hrk (norm_fourier_one_eq_one θ_k)
      (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ')
  have hmeas : ∀ᶠ t in 𝓝[<] (1 : ℝ), AEStronglyMeasurable (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
      ‖TauCeti.partialDeriv k φ
        (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ (1 : ℝ))
      (polydiscTorusMeasure (m + 1)) := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    have hcont : Continuous (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        ‖TauCeti.partialDeriv k φ
          (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ (1 : ℝ)) := by
      have hmem : ∀ θ, polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ ∈
          unitPolydisc (m + 1) := fun θ ↦ polydiscRadialPoint_mem_unitPolydisc (fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using hrk
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht) θ
      exact ((hderiv_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
        hmem).norm).rpow_const fun _ ↦ Or.inr zero_le_one
    exact hcont.aestronglyMeasurable
  have hae_good := ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u
  have hae_lim : ∀ᵐ θ ∂polydiscTorusMeasure (m + 1),
      Tendsto (fun t : ℝ ↦ ‖TauCeti.partialDeriv k φ
        (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ (1 : ℝ)) (𝓝[<] 1)
        (𝓝 ‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) N_poly /
          (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p) ^ 2‖) := by
    have hproj : MeasurePreserving (fun (θ : Fin (m + 1) → AddCircle (1 : ℝ)) (j : Fin m) ↦
        θ (k.succAbove j)) (polydiscTorusMeasure (m + 1)) (polydiscTorusMeasure m) := by
      have hsnd : MeasurePreserving Prod.snd
          ((AddCircle.haarAddCircle (T := 1)).prod (polydiscTorusMeasure m))
          (polydiscTorusMeasure m) := measurePreserving_snd
      convert hsnd.comp hmp.symm using 1
      ext θ j; rfl
    filter_upwards [hproj.quasiMeasurePreserving.ae hae_good] with θ ⟨u₀, A, hp_sl, _, _, _⟩
    have hev_eq : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        ‖TauCeti.partialDeriv k φ
          (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ (1 : ℝ) =
          ‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) N_poly /
            (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) p) ^ 2‖ := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [Real.rpow_one, hderiv_eq _ (polydiscRadialPoint_mem_unitPolydisc (fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using hrk
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht) θ)]
    rw [tendsto_congr' hev_eq]
    have hzk : (r_k : ℂ) * fourier (T := 1) (1 : ℤ) (θ k) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
        norm_fourier_one_eq_one, mul_one]; exact hrk.2.le
    have hp_ne0 : eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p ≠ 0 := by
      have hθ_eq : θ = Fin.insertNth k (θ k) (fun j ↦ θ (k.succAbove j)) := by
        ext i; rcases eq_or_ne i k with rfl | hne
        · simp
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
      conv_lhs => arg 1; rw [hθ_eq, polydiscRadialPoint_insertNth]
      exact hp_sl _ hzk
    have hrad_c : Continuous (fun t : ℝ ↦
        polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) := continuous_pi fun i ↦ by
      rcases eq_or_ne i k with rfl | hne
      · simp [polydiscRadialPoint_apply, continuous_const]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [polydiscRadialPoint_apply, Fin.insertNth_apply_succAbove]
        exact Complex.continuous_ofReal.mul continuous_const
    exact ((N_poly.continuous_eval.comp hrad_c).continuousAt.div
      (((p.continuous_eval.comp hrad_c).pow 2).continuousAt)
      (pow_ne_zero 2 hp_ne0)).norm.tendsto.mono_left nhdsWithin_le_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 / (1 - r_k))
    hmeas (hbound_dom.mono fun _ h ↦ Eventually.of_forall h) (integrable_const _) hae_lim
  have hlim_eq : (∫ θ : Fin (m + 1) → AddCircle (1 : ℝ),
      ‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) N_poly /
        (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p) ^ 2‖
      ∂polydiscTorusMeasure (m + 1)) =
      ∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖
        ∂AddCircle.haarAddCircle ∂polydiscTorusMeasure m := by
    rw [← hmp.integral_comp']
    have he_eq (pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ))) :
        polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) (e pair) =
          Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
            (polydiscRadialPoint (fun _ ↦ 1) pair.2) := by
      rw [show e pair = Fin.insertNth k pair.1 pair.2 from rfl, polydiscRadialPoint_insertNth]
    simp_rw [he_eq]
    dsimp only [N_poly, q]
    have hsymm := (integral_prod_symm
      (fun pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)) ↦
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
          (polydiscRadialPoint (fun _ ↦ 1) pair.2))
            (C (u : ℂ) * (pderiv k (mvPolyReflect d p) * p - mvPolyReflect d p * pderiv k p)) /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) pair.1)
            (polydiscRadialPoint (fun _ ↦ 1) pair.2)) p) ^ 2‖)
      (integrable_radial_slice_partialDeriv k hd hp_nz hrel u hrk)).symm
    dsimp only at hsymm
    exact hsymm.symm
  simpa only [polydiscRadialMean_def, hlim_eq] using htend

private lemma polydiscRadialMean_partialDeriv_rationalInner_succ_le {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) :
    ∀ r : Fin (m + 1) → ℝ, (∀ i, r i ∈ Set.Ico (0 : ℝ) 1) →
      polydiscRadialMean 1
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) r ≤
          (d k : ℝ) := by
  let q := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q / eval z p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ := C (u : ℂ) * (pderiv k q * p - q * pderiv k p)
  have hderiv_eq : ∀ z ∈ unitPolydisc (m + 1),
      TauCeti.partialDeriv k φ z = eval z N_poly / (eval z p) ^ 2 := fun z hz ↦ by
    let c : ℂ := (u : ℂ)
    dsimp [φ, N_poly]
    change TauCeti.partialDeriv k (fun w ↦ c * eval w q / eval w p) z =
      eval z (C c * (pderiv k q * p - q * pderiv k p)) / (eval z p) ^ 2
    rw [show (fun w ↦ c * eval w q / eval w p) = fun w ↦ eval w (C c * q) / eval w p from
        funext fun w ↦ by simp [mul_div_assoc],
      partialDeriv_rational_eq k hp_nz hz, pderiv_C_mul]
    simp only [map_mul, map_sub, eval_C]; ring
  have hderiv_diff : DifferentiableOn ℂ (TauCeti.partialDeriv k φ) (unitPolydisc (m + 1)) := by
    refine DifferentiableOn.congr (f := fun z ↦ eval z N_poly / eval z (p ^ 2))
      (differentiableOn_mvPoly_div N_poly (p ^ 2) (unitPolydisc (m + 1)) fun z hz ↦ by
        rw [map_pow]; exact pow_ne_zero 2 (hp_nz z hz))
      (fun z hz ↦ by rw [hderiv_eq z hz, map_pow])
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro r hr
  let r_k := r k
  have hrk : r_k ∈ Set.Ico (0 : ℝ) 1 := hr k
  let r' : Fin m → ℝ := fun j ↦ r (k.succAbove j)
  have htend := tendsto_radial_slice_integral_partialDeriv k hd hp_nz hrel u hrk
  have hev_le : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      polydiscRadialMean 1 (TauCeti.partialDeriv k φ) r ≤
        polydiscRadialMean 1 (TauCeti.partialDeriv k φ) (Fin.insertNth k r_k (fun _ ↦ t)) := by
    have hall : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ j : Fin m, r' j < t :=
      Filter.eventually_all.mpr fun j ↦
        Filter.Eventually.mono (Ioo_mem_nhdsLT (hr (k.succAbove j)).2) fun _ h ↦ h.1
    filter_upwards [hall, Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht_all ht_ico
    refine PolydiscHardy.polydiscRadialMean_mono zero_lt_one hderiv_diff
      (fun i ↦ (hr i).1) (fun i ↦ ?_) (fun i ↦ ?_)
    · rcases eq_or_ne i k with rfl | hne
      · simp [r_k]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [Fin.insertNth_apply_succAbove]
        exact (ht_all j).le
    · rcases eq_or_ne i k with rfl | hne
      · simpa [r_k] using hrk.2
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht_ico.2
  dsimp only [φ, q] at hev_le
  have hle_lim := ge_of_tendsto htend hev_le
  refine hle_lim.trans ?_
  have hae_slice : ∀ᵐ θ' ∂polydiscTorusMeasure m,
      (∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖
        ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ≤ (d k : ℝ) := by
    filter_upwards [ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u] with θ'
      ⟨u₀, A, hp_sl, hA_zeros, hA_card, hbl⟩
    have heq_int : (fun θ_k : AddCircle (1 : ℝ) ↦
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖) =
        fun θ_k ↦ ‖deriv (blaschkeProduct u₀ A)
          ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)‖ := by
      funext θ_k
      have hzk_ball : (r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
          norm_fourier_one_eq_one, mul_one]; exact hrk.2
      rw [slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl hzk_ball]
    rw [heq_int, ← hA_card]
    exact integral_norm_deriv_blaschkeProduct_radial_le u₀ hA_zeros hrk
  have hint_l := (integrable_radial_slice_partialDeriv k hd hp_nz hrel u hrk).integral_prod_right
  calc ∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖
        ∂AddCircle.haarAddCircle ∂polydiscTorusMeasure m
      ≤ ∫ _ : Fin m → AddCircle (1 : ℝ), (d k : ℝ) ∂polydiscTorusMeasure m :=
        integral_mono_ae hint_l (integrable_const _) hae_slice
    _ = (d k : ℝ) := by simp

/-- Holomorphy of $\partial_{z_k}\phi$ on the open unit polydisc $\mathbb{D}^n$. -/
theorem differentiableOn_partialDeriv_rationalInner {n : ℕ} (k : Fin n)
    {p q : MvPolynomial (Fin n) ℂ} (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0) (u : Circle) :
    DifferentiableOn ℂ (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z q / eval z p))
      (unitPolydisc n) := by
  let c : ℂ := (u : ℂ)
  let N_poly : MvPolynomial (Fin n) ℂ := C c * (pderiv k q * p - q * pderiv k p)
  refine DifferentiableOn.congr (f := fun z ↦ eval z N_poly / eval z (p ^ 2))
    (differentiableOn_mvPoly_div N_poly (p ^ 2) (unitPolydisc n) fun z hz ↦ by
      rw [map_pow]; exact pow_ne_zero 2 (hp_nz z hz))
    (fun z hz ↦ ?_)
  · change TauCeti.partialDeriv k (fun w ↦ c * eval w q / eval w p) z =
      eval z N_poly / eval z (p ^ 2)
    have hq_eq : (fun w ↦ c * eval w q / eval w p) = fun w ↦ eval w (C c * q) / eval w p :=
      funext fun w ↦ by simp [mul_div_assoc]
    rw [hq_eq, partialDeriv_rational_eq k hp_nz hz, pderiv_C_mul]
    simp only [N_poly, map_mul, map_sub, map_pow, eval_C]; ring

/-- **Partial-derivative $H^1(\mathbb{D}^n)$ bound** for rational inner functions:
if `∀ j, p.degreeOf j ≤ d j`, `p` is nonvanishing on $\mathbb{D}^n$, and
`IsRelPrime p (mvPolyReflect d p)`, then $\partial_{z_k}(u\,\tilde{p}/p)$ satisfies the $H^1$
poly-radial bound with constant `d k`. -/
theorem satisfiesPolydiscHardyBound_partialDeriv_rationalInner {n : ℕ} (k : Fin n)
    {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) :
    SatisfiesPolydiscHardyBound 1 n
      (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · rw [satisfiesPolydiscHardyBound_iff]
    exact ⟨d k, polydiscRadialMean_partialDeriv_rationalInner_succ_le k hd hp_nz hrel u⟩

/-- Bundled element $\partial_{z_k}(u\,\tilde{p}/p) \in H^1(\mathbb{D}^n)$ (`PolydiscHardy 1 n`). -/
def partialDerivRationalInnerHardy {n : ℕ} (k : Fin n) {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) : PolydiscHardy 1 n :=
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  PolydiscHardy.mkOfDifferentiableOn
    (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p))
    (differentiableOn_partialDeriv_rationalInner k hp_nz u)
    (satisfiesPolydiscHardyBound_partialDeriv_rationalInner k hd hp_nz hrel u)

theorem partialDerivRationalInnerHardy_apply {n : ℕ} (k : Fin n) {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {z : Fin n → ℂ}
    (hz : z ∈ unitPolydisc n) :
    partialDerivRationalInnerHardy k hd hp_nz hrel u z =
      TauCeti.partialDeriv k (fun w ↦ (u : ℂ) * eval w (mvPolyReflect d p) / eval w p) z :=
  PolydiscHardy.mkOfDifferentiableOn_apply_of_mem _ _ hz

/-- **Exact $H^1(\mathbb{D}^n)$ norm identity for partial derivatives of rational inner functions**:
for $\phi = u \, \tilde{p}/p$ with `p` nonvanishing on $\mathbb{D}^n$ and
`IsRelPrime p (mvPolyReflect d p)`, $\|\partial_{z_k}\phi\|_{H^1(\mathbb{D}^n)} = d_k$. -/
theorem norm_partialDerivRationalInnerHardy_eq {n : ℕ} (k : Fin n) {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) :
    ‖partialDerivRationalInnerHardy k hd hp_nz hrel u‖ = (d k : ℝ) := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    have : Nonempty {r : Fin (m + 1) → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    let H := partialDerivRationalInnerHardy k hd hp_nz hrel u
    have hle : ‖H‖ ≤ (d k : ℝ) := by
      rw [← Real.rpow_one ‖H‖, PolydiscHardy.norm_rpow_eq_iSup]
      refine ciSup_le fun r ↦ ?_
      have hcongr : polydiscRadialMean 1 H r.1 = polydiscRadialMean 1
          (TauCeti.partialDeriv k
            (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) r.1 := by
        rw [polydiscRadialMean_def, polydiscRadialMean_def]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
          exact congrArg (fun w ↦ ‖w‖ ^ (1 : ℝ))
            (partialDerivRationalInnerHardy_apply k hd hp_nz hrel u
              (polydiscRadialPoint_mem_unitPolydisc r.2 θ)))
      rw [hcongr]
      exact polydiscRadialMean_partialDeriv_rationalInner_succ_le k hd hp_nz hrel u r.1 r.2
    have hge : (d k : ℝ) ≤ ‖H‖ := by
      let q := mvPolyReflect d p
      let N_poly : MvPolynomial (Fin (m + 1)) ℂ := C (u : ℂ) * (pderiv k q * p - q * pderiv k p)
      let sliceInt : ℝ → (Fin m → AddCircle (1 : ℝ)) → ℝ := fun r_k θ' ↦
        ∫ θ_k : AddCircle (1 : ℝ),
          ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
            (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
              (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖
          ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩
      let S : ℝ → ℝ := fun r_k ↦ ∫ θ' : Fin m → AddCircle (1 : ℝ), sliceInt r_k θ'
        ∂polydiscTorusMeasure m
      have hS_le : ∀ r_k ∈ Set.Ico (0 : ℝ) 1, S r_k ≤ ‖H‖ := fun r_k hrk ↦ by
        have htend := tendsto_radial_slice_integral_partialDeriv k hd hp_nz hrel u hrk
        refine le_of_tendsto htend ?_
        filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
        have hr_mem : ∀ i : Fin (m + 1),
            (Fin.insertNth (α := fun _ ↦ ℝ) k r_k (fun _ : Fin m ↦ t) i) ∈ Set.Ico (0 : ℝ) 1 :=
          fun i ↦ by
            rcases eq_or_ne i k with hik | hne
            · rw [hik, Fin.insertNth_apply_same]; exact hrk
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              rw [Fin.insertNth_apply_succAbove]; exact ht
        have hcongr : polydiscRadialMean 1
            (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z q / eval z p))
            (Fin.insertNth k r_k (fun _ ↦ t)) =
            polydiscRadialMean 1 H (Fin.insertNth k r_k (fun _ ↦ t)) := by
          rw [polydiscRadialMean_def, polydiscRadialMean_def]
          exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
            exact congrArg (fun w ↦ ‖w‖ ^ (1 : ℝ))
              (partialDerivRationalInnerHardy_apply k hd hp_nz hrel u
                (polydiscRadialPoint_mem_unitPolydisc hr_mem θ)).symm)
        rw [hcongr]
        simpa using PolydiscHardy.polydiscRadialMean_le_norm_rpow H hr_mem
      have hS_lim : Tendsto S (𝓝[<] 1) (𝓝 (d k : ℝ)) := by
        rw [← show (∫ _ : Fin m → AddCircle (1 : ℝ), (d k : ℝ) ∂polydiscTorusMeasure m) = (d k : ℝ)
            from by simp]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (d k : ℝ)) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r_k hrk
          exact (integrable_radial_slice_partialDeriv k hd hp_nz hrel u
            hrk).integral_prod_right.aestronglyMeasurable
        · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r_k hrk
          filter_upwards [ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u] with θ'
            ⟨u₀, A, hp_sl, hA_zeros, hA_card, hbl⟩
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have heq_int : (fun θ_k : AddCircle (1 : ℝ) ↦
              ‖eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
                (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
                (eval (Fin.insertNth k ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)
                  (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖) =
              fun θ_k ↦ ‖deriv (blaschkeProduct u₀ A)
                ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)‖ := by
            funext θ_k
            have hzk_ball : (r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
                norm_fourier_one_eq_one, mul_one]; exact hrk.2
            rw [slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl hzk_ball]
          have heq_int' : sliceInt r_k θ' = ∫ θ_k : AddCircle (1 : ℝ),
              ‖deriv (blaschkeProduct u₀ A) ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)‖
              ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := congrArg (∫ θ_k, · θ_k ∂_) heq_int
          change sliceInt r_k θ' ≤ (d k : ℝ)
          rw [heq_int', ← hA_card]
          exact integral_norm_deriv_blaschkeProduct_radial_le u₀ hA_zeros hrk
        · filter_upwards [ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u] with θ'
            ⟨u₀, A, hp_sl, hA_zeros, hA_card, hbl⟩
          have hev_eq : ∀ᶠ r_k in 𝓝[<] (1 : ℝ), sliceInt r_k θ' =
              ∫ θ_k : AddCircle (1 : ℝ),
                ‖deriv (blaschkeProduct u₀ A) ((r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k)‖
                ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩ := by
            filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r_k hrk
            refine integral_congr_ae (Eventually.of_forall fun θ_k ↦ ?_)
            have hzk_ball : (r_k : ℂ) * fourier (T := 1) (1 : ℤ) θ_k ∈ Metric.ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
                norm_fourier_one_eq_one, mul_one]; exact hrk.2
            exact congrArg norm
              (slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl hzk_ball)
          rw [tendsto_congr' hev_eq, ← hA_card]
          exact tendsto_integral_norm_deriv_blaschkeProduct u₀ hA_zeros
      exact le_of_tendsto hS_lim
        (by filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r_k hrk; exact hS_le r_k hrk)
    exact le_antisymm hle hge

/-- Supremum characterization of the partial-derivative $H^1(\mathbb{D}^n)$ norm identity
without bundling into `PolydiscHardy 1 n`. -/
theorem iSup_polydiscRadialMean_partialDeriv_rationalInner_eq {n : ℕ} (k : Fin n)
    {d : Fin n → ℕ} {p : MvPolynomial (Fin n) ℂ} (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) :
    (⨆ r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1},
      polydiscRadialMean 1
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p))
        r.1) = (d k : ℝ) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
    ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
  let H := partialDerivRationalInnerHardy k hd hp_nz hrel u
  have heq_mean (r : {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1}) :
      polydiscRadialMean 1
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) r.1 =
      polydiscRadialMean 1 H r.1 := by
    rw [polydiscRadialMean_def, polydiscRadialMean_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    exact congrArg (fun w ↦ ‖w‖ ^ (1 : ℝ))
      (partialDerivRationalInnerHardy_apply k hd hp_nz hrel u
        (polydiscRadialPoint_mem_unitPolydisc r.2 θ)).symm
  simp_rw [heq_mean]
  have hnorm := norm_partialDerivRationalInnerHardy_eq k hd hp_nz hrel u
  simpa [H, Real.rpow_one] using (PolydiscHardy.norm_rpow_eq_iSup H).symm.trans
    (by rw [Real.rpow_one]; exact hnorm)

end PartialDerivH1

end Complex
