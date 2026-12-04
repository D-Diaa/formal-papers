/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.PoissonLp
public import PaperLib.Analysis.PolydiscDirichletSpace.SliceZeroDist
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Level-Set $H^q$ Characterization for Rational Inner Functions

This module proves the boundary level-set characterization of
$\partial_{z_k}\phi \in H^q(\mathbb{D}^n)$ for all $1 \le q < \infty$
(`Complex.satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff`), using the
two-sided $L^q(\mathbb{T})$ Poisson kernel comparability from `PoissonLp` and the
$q = 1$ boundary zero-distance integrability from `SliceZeroDist`.

## Main declarations

* `Complex.blaschkeZeroDist_eq_sliceBlaschkeZeroDist_of_slice_eq`
* `Complex.lintegral_sliceBlaschkeZeroDist_rpow_eq`
* `Complex.satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff`
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Level-Set Characterization of $\partial_{z_k}\phi \in H^q(\mathbb{D}^n)$ -/

section LevelSetHardyQ

private lemma poissonKernel_nonneg_of_ball {a ζ : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hζ : ‖ζ‖ = 1) : 0 ≤ poissonKernel 0 a ζ := by
  rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
  exact div_nonneg (sub_nonneg.mpr ((sq_le_one_iff₀ (norm_nonneg a)).mpr
    (mem_ball_zero_iff.mp ha).le)) (sq_nonneg _)

private lemma polydiscRadialPoint_insertNth {m : ℕ} (k : Fin (m + 1)) (r_k : ℝ) (r' : Fin m → ℝ)
    (θ_k : AddCircle (1 : ℝ)) (θ' : Fin m → AddCircle (1 : ℝ)) :
    polydiscRadialPoint (Fin.insertNth k r_k r') (Fin.insertNth k θ_k θ') =
      Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
        (polydiscRadialPoint r' θ') := by
  ext i; rcases eq_or_ne i k with rfl | hne
  · simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [polydiscRadialPoint_apply]

private lemma continuous_insertNth_polydisc {m : ℕ} (k : Fin (m + 1)) (r_k : ℝ) :
    Continuous (fun pair : (Fin m → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) ↦
      Fin.insertNth (α := fun _ ↦ ℂ) k ((r_k : ℂ) * PolydiscHardyCore.circleChar pair.2)
        (polydiscRadialPoint (fun _ ↦ 1) pair.1)) :=
  continuous_pi fun i ↦ by
    rcases eq_or_ne i k with hik | hne
    · subst hik; simp only [Fin.insertNth_apply_same]
      exact continuous_const.mul (PolydiscHardyCore.continuous_circleChar.comp continuous_snd)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp ((continuous_polydiscRadialPoint _).comp continuous_fst)

private lemma hasDerivAt_eval_update {n : ℕ} (k : Fin n) (p : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    HasDerivAt (fun s ↦ eval (Function.update z k s) p)
      (eval z (MvPolynomial.pderiv k p)) (z k) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.pderiv_C] using hasDerivAt_const (z k) c
  | add p q hp hq => convert hp.add hq using 1 <;> [funext s; skip] <;> simp
  | mul_X p i hp =>
    have hXi : HasDerivAt (fun s ↦ Function.update z k s i) (if i = k then 1 else 0) (z k) := by
      rcases eq_or_ne i k with rfl | hne
      · convert hasDerivAt_id (z i) <;> simp
      · convert hasDerivAt_const (z k) (z i) <;> simp [hne]
    convert hp.mul hXi using 1
    · funext s; simp
    · rcases eq_or_ne i k with rfl | hne <;> simp [Function.update_eq_self, *] <;> ring

private lemma partialDeriv_rationalInner_eq {n : ℕ} (k : Fin n) {d : Fin n → ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp_nz : ∀ z ∈ unitPolydisc n, eval z p ≠ 0) (u : Circle)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    TauCeti.partialDeriv k (fun w ↦ (u : ℂ) * eval w (mvPolyReflect d p) / eval w p) z =
      eval z (C (u : ℂ) * (MvPolynomial.pderiv k (mvPolyReflect d p) * p -
        mvPolyReflect d p * MvPolynomial.pderiv k p)) / (eval z p) ^ 2 := by
  have hdiff : DifferentiableAt ℂ
      (fun w ↦ (u : ℂ) * eval w (mvPolyReflect d p) / eval w p) z := by
    have heq : (fun w ↦ (u : ℂ) * eval w (mvPolyReflect d p) / eval w p) =
        (fun w ↦ (u : ℂ) * eval w (mvPolyReflect d p)) * (fun w ↦ (eval w p)⁻¹) :=
      funext fun w ↦ div_eq_mul_inv _ _
    rw [heq]
    exact ((MvPolynomial.differentiable_eval (mvPolyReflect d p) z).const_mul (u : ℂ)).mul
      ((differentiableAt_inv (hp_nz z hz)).comp z (MvPolynomial.differentiable_eval p z))
  rw [TauCeti.partialDeriv_eq_deriv_update hdiff]
  have hdiv := ((hasDerivAt_eval_update k (mvPolyReflect d p) z).const_mul (u : ℂ)).fun_div
    (hasDerivAt_eval_update k p z) (by simpa only [Function.update_eq_self] using hp_nz z hz)
  simp only [Function.update_eq_self, map_mul, map_sub, eval_C] at hdiv ⊢
  rw [hdiv.deriv]; ring

private lemma norm_partialDeriv_le_of_norm_le_one {m : ℕ} (k : Fin (m + 1))
    {f : (Fin (m + 1) → ℂ) → ℂ} (hf_diff : DifferentiableOn ℂ f (unitPolydisc (m + 1)))
    (hf_le : ∀ w ∈ unitPolydisc (m + 1), ‖f w‖ ≤ 1)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) {ζ_k : ℂ} (hζk : ‖ζ_k‖ = 1)
    {w' : Fin m → ℂ} (hw' : w' ∈ unitPolydisc m) :
    ‖TauCeti.partialDeriv k f (Fin.insertNth k ((r_k : ℂ) * ζ_k) w')‖ ≤ 2 / (1 - r_k) := by
  let z_k : ℂ := (r_k : ℂ) * ζ_k
  let z : Fin (m + 1) → ℂ := Fin.insertNth k z_k w'
  have hz_mem : z ∈ unitPolydisc (m + 1) := mem_unitPolydisc_iff.mpr fun i ↦ by
    rcases eq_or_ne i k with rfl | hne
    · simpa [z, z_k, Complex.norm_real, Real.norm_of_nonneg hrk.1, hζk] using hrk.2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simpa [z] using mem_unitPolydisc_iff.mp hw' j
  rw [TauCeti.partialDeriv_eq_deriv_update
    (hf_diff.differentiableAt ((isOpen_unitPolydisc _).mem_nhds hz_mem))]
  have hline_eq : (fun s : ℂ ↦ f (Function.update z k s)) = fun s ↦ f (Fin.insertNth k s w') := by
    funext s; congr 1; ext i; rcases eq_or_ne i k with hik | hne
    · simp [z, hik]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [z, hne]
  rw [hline_eq, show z k = z_k from Fin.insertNth_apply_same (α := fun _ ↦ ℂ) k z_k w']
  let ρ : ℝ := (1 - r_k) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hrk.2]
  have hsub : Metric.closedBall z_k ρ ⊆ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    have hzk_n : ‖z_k‖ = r_k := by simp [z_k, Complex.norm_real, Real.norm_of_nonneg hrk.1, hζk]
    calc ‖s‖ = ‖(s - z_k) + z_k‖ := by ring_nf
      _ ≤ ‖s - z_k‖ + ‖z_k‖ := norm_add_le _ _
      _ ≤ ρ + r_k := add_le_add (mem_closedBall_iff_norm.mp hs) hzk_n.le
      _ = (1 + r_k) / 2 := by dsimp [ρ]; ring
      _ < 1 := by linarith [hrk.2]
  have hdiff_cl : DiffContOnCl ℂ (fun s ↦ f (Fin.insertNth k s w')) (Metric.ball z_k ρ) := by
    refine ((hf_diff.comp (differentiable_pi.mpr fun i ↦ by
      rcases eq_or_ne i k with rfl | hne
      · simpa only [Fin.insertNth_apply_same] using
          (differentiable_fun_id : Differentiable ℂ fun x : ℂ ↦ x)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp).differentiableOn fun u hu ↦
        mem_unitPolydisc_iff.mpr fun i ↦ by
          rcases eq_or_ne i k with rfl | hne
          · simpa using mem_ball_zero_iff.mp (hsub hu)
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simpa using mem_unitPolydisc_iff.mp hw' j).mono ?_).diffContOnCl
    rw [closure_ball z_k hρ.ne']
  calc ‖deriv (fun s ↦ f (Fin.insertNth k s w')) z_k‖ ≤ 1 / ρ :=
        _root_.Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff_cl fun s hs ↦
          hf_le _ (mem_unitPolydisc_iff.mpr fun i ↦ by
            rcases eq_or_ne i k with rfl | hne
            · simpa using mem_ball_zero_iff.mp (hsub (sphere_subset_closedBall hs))
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              simpa using mem_unitPolydisc_iff.mp hw' j)
    _ = 2 / (1 - r_k) := by dsimp [ρ]; field_simp

private lemma slice_rational_deriv_eq_deriv_blaschkeProduct {m : ℕ} (k : Fin (m + 1))
    {p q N_poly : MvPolynomial (Fin (m + 1)) ℂ} {u u₀ : Circle} {A : Multiset ℂ}
    {ζ' : Fin m → ℂ}
    (hN : N_poly = C (u : ℂ) * (MvPolynomial.pderiv k q * p - q * MvPolynomial.pderiv k p))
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
    · simp [z, hik]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [z, hne]
  have hzk : z k = w := Fin.insertNth_apply_same (α := fun _ ↦ ℂ) k w ζ'
  have hpz : eval (Function.update z k (z k)) p ≠ 0 := by
    rw [Function.update_eq_self]
    exact hp_sl w (ball_subset_closedBall hw)
  have hrat_at : HasDerivAt
      (fun s ↦ (u : ℂ) * eval (Function.update z k s) q / eval (Function.update z k s) p)
      (((u : ℂ) * eval z (MvPolynomial.pderiv k q) * eval z p -
        (u : ℂ) * eval z q * eval z (MvPolynomial.pderiv k p)) / (eval z p) ^ 2) w := by
    rw [← hzk]
    convert ((hasDerivAt_eval_update k q z).const_mul (u : ℂ)).fun_div
      (hasDerivAt_eval_update k p z) hpz using 1
    simp only [Function.update_eq_self]
  have hrat_d : HasDerivAt
      (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q / eval (Fin.insertNth k s ζ') p)
      (((u : ℂ) * eval z (MvPolynomial.pderiv k q) * eval z p -
        (u : ℂ) * eval z q * eval z (MvPolynomial.pderiv k p)) / (eval z p) ^ 2) w :=
    hrat_at.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp only [hup])
  have hev : (fun s ↦ (u : ℂ) * eval (Fin.insertNth k s ζ') q /
      eval (Fin.insertNth k s ζ') p) =ᶠ[𝓝 w] blaschkeProduct u₀ A :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun s hs ↦
      hbl s (ball_subset_closedBall hs)
  rw [← hev.deriv_eq, hrat_d.deriv, hN, map_mul, eval_C, map_sub, map_mul, map_mul]
  change _ = ((u : ℂ) * eval z (MvPolynomial.pderiv k q) * eval z p -
    (u : ℂ) * eval z q * eval z (MvPolynomial.pderiv k p)) / (eval z p) ^ 2; ring

private lemma slice_rational_deriv_eq_deriv_blaschkeProduct_closedBall {m : ℕ} (k : Fin (m + 1))
    {p q N_poly : MvPolynomial (Fin (m + 1)) ℂ} {u u₀ : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {ζ' : Fin m → ℂ}
    (hN : N_poly = C (u : ℂ) * (MvPolynomial.pderiv k q * p - q * MvPolynomial.pderiv k p))
    (hp_sl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, eval (Fin.insertNth k w ζ') p ≠ 0)
    (hbl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (u : ℂ) * eval (Fin.insertNth k w ζ') q / eval (Fin.insertNth k w ζ') p =
        blaschkeProduct u₀ A w)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    eval (Fin.insertNth k ζ ζ') N_poly / (eval (Fin.insertNth k ζ ζ') p) ^ 2 =
      deriv (blaschkeProduct u₀ A) ζ := by
  have hrad : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
    simpa using ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).mul tendsto_const_nhds
  have hline_c : Continuous (fun w : ℂ ↦ Fin.insertNth (α := fun _ ↦ ℂ) k w ζ') :=
    continuous_pi fun i ↦ by
      rcases eq_or_ne i k with hik | hne
      · subst hik
        simpa only [Fin.insertNth_apply_same] using (continuous_id' : Continuous fun x : ℂ ↦ x)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simpa only [Fin.insertNth_apply_succAbove] using continuous_const
  have hlhs_at : ContinuousAt (fun w : ℂ ↦
      eval (Fin.insertNth k w ζ') N_poly / (eval (Fin.insertNth k w ζ') p) ^ 2) ζ :=
    ((MvPolynomial.continuous_eval N_poly).comp hline_c).continuousAt.div
      (((MvPolynomial.continuous_eval p).comp hline_c).pow 2).continuousAt
      (pow_ne_zero 2 (hp_sl ζ (mem_closedBall_zero_iff.mpr hζ.le)))
  have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u₀ A) (Metric.closedBall (0 : ℂ) 1) :=
    (analyticOnNhd_blaschkeProduct u₀ A).mono (closedBall_subset_setOf_conj_mul_ne_one hA)
  have hev : (fun t : ℝ ↦ eval (Fin.insertNth k ((t : ℂ) * ζ) ζ') N_poly /
        (eval (Fin.insertNth k ((t : ℂ) * ζ) ζ') p) ^ 2) =ᶠ[𝓝[<] (1 : ℝ)]
      fun t : ℝ ↦ deriv (blaschkeProduct u₀ A) ((t : ℂ) * ζ) := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    exact slice_rational_deriv_eq_deriv_blaschkeProduct k hN hp_sl hbl (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hζ, mul_one]
      exact ht.2)
  exact tendsto_nhds_unique (hlhs_at.tendsto.comp hrad)
    (((hB_an.deriv ζ (mem_closedBall_zero_iff.mpr hζ.le)).continuousAt.tendsto.comp hrad).congr'
      hev.symm)

/-- Equality between the Blaschke boundary zero-distance of a slice Blaschke factorization
`blaschkeProduct u₀ A` and `sliceBlaschkeZeroDist k d p θ'` on the generic locus
`sliceGoodSet k d p`. -/
theorem blaschkeZeroDist_eq_sliceBlaschkeZeroDist_of_slice_eq {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    {θ' : Fin m → AddCircle (1 : ℝ)} (hθ' : θ' ∈ sliceGoodSet k d p)
    {u u₀ : Circle} {A : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A)
    (hp_sl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p ≠ 0)
    (hbl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ'))
        (mvPolyReflect d p) /
        eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p =
          blaschkeProduct u₀ A w) :
    blaschkeZeroDist A = sliceBlaschkeZeroDist k d p θ' := by
  have hζ' := norm_polydiscRadialPoint_one m θ'
  have hmem_iff (a : ℂ) (ha_nz : a ≠ 0) : a ∈ A ↔ a ∈ sliceBlaschkeZeros k d p θ' := by
    have ha_norm : ‖a‖ < 1 → (a ∈ A ↔ a ∈ sliceBlaschkeZeros k d p θ') := fun ha1 ↦ by
      have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha1
      rw [← blaschkeProduct_eq_zero_iff u₀ hA ha_ball, ← hbl a (ball_subset_closedBall ha_ball),
        div_eq_zero_iff, mul_eq_zero]
      have hpa := hp_sl a (ball_subset_closedBall ha_ball)
      have hnz : ∀ j : Fin (m + 1),
          Fin.insertNth (α := fun _ ↦ ℂ) k a (polydiscRadialPoint (fun _ ↦ 1) θ') j ≠ 0 :=
        fun j ↦ by
          rcases eq_or_ne j k with rfl | hne
          · simpa using ha_nz
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne; rw [Fin.insertNth_apply_succAbove]
            exact norm_ne_zero_iff.mp (by rw [hζ' i]; exact one_ne_zero)
      have harg : (fun j ↦ (starRingEnd ℂ (Fin.insertNth (α := fun _ ↦ ℂ) k a
          (polydiscRadialPoint (fun _ ↦ 1) θ') j))⁻¹) =
          Fin.insertNth (α := fun _ ↦ ℂ) k ((starRingEnd ℂ a)⁻¹)
            (polydiscRadialPoint (fun _ ↦ 1) θ') := by
        ext j; rcases eq_or_ne j k with rfl | hne
        · simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove]
          exact inv_eq_of_mul_eq_one_left
            (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ' i]; norm_num)
      have hprod_ne : (∏ j : Fin (m + 1), Fin.insertNth (α := fun _ ↦ ℂ) k a
          (polydiscRadialPoint (fun _ ↦ 1) θ') j ^ d j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hnz j)
      have hsub_eq : (eval (Fin.insertNth k a (polydiscRadialPoint (fun _ ↦ 1) θ'))
            (mvPolyReflect d p) = 0 ∨
            eval (Fin.insertNth k a (polydiscRadialPoint (fun _ ↦ 1) θ')) p = 0) ↔
          Polynomial.eval ((starRingEnd ℂ a)⁻¹) (slicePoly k p θ') = 0 := by
        rw [eval_mvPolyReflect_eq hd hnz, harg, mul_eq_zero,
          slicePoly_eval k p θ' ((starRingEnd ℂ a)⁻¹)]
        simp [hpa, hprod_ne]
      have hf_ne : slicePoly k p θ' ≠ 0 := fun hf0 ↦
        hp_sl 0 (mem_closedBall_self zero_le_one) (by
          rw [← slicePoly_eval, hf0, Polynomial.eval_zero])
      rw [or_iff_right (show ¬ (u : ℂ) = 0 from Circle.coe_ne_zero u), hsub_eq,
        sliceBlaschkeZeros_def]
      constructor
      · intro hrt
        have hinv : (starRingEnd ℂ ((starRingEnd ℂ a)⁻¹))⁻¹ = a := by
          rw [map_inv₀, inv_inv, starRingEnd_self_apply]
        exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr
          ⟨_, (Polynomial.mem_roots hf_ne).mpr hrt, hinv⟩))
      · intro ha_sl
        rcases Multiset.mem_add.mp ha_sl with ha0 | har
        · exact absurd (Multiset.eq_of_mem_replicate ha0) ha_nz
        · rcases Multiset.mem_map.mp har with ⟨α, hα, hα_eq⟩
          rw [show (starRingEnd ℂ a)⁻¹ = α by
            rw [← hα_eq, map_inv₀, inv_inv, starRingEnd_self_apply]]
          exact (Polynomial.mem_roots hf_ne).mp hα
    exact ⟨fun haA ↦ (ha_norm (hA a haA)).mp haA,
      fun haS ↦ (ha_norm ((sliceBlaschkeZeros_isUnitDisc k hd hp_nz hθ').1 a haS)).mpr haS⟩
  rw [sliceBlaschkeZeroDist_of_mem k d p hθ']
  have hle_dist (B C : Multiset ℂ) (hBC : ∀ a, a ≠ 0 → a ∈ C → a ∈ B) :
      blaschkeZeroDist B ≤ blaschkeZeroDist C := by
    conv_rhs => rw [blaschkeZeroDist_def]
    split_ifs with hne
    · rw [Finset.le_inf'_iff]; intro a ha
      by_cases ha0 : a = 0
      · rw [ha0, norm_zero, sub_zero]; exact blaschkeZeroDist_le_one B
      · exact blaschkeZeroDist_le_one_sub_norm (hBC a ha0 (Multiset.mem_toFinset.mp ha))
    · exact blaschkeZeroDist_le_one B
  exact le_antisymm (hle_dist _ _ fun a ha0 ↦ (hmem_iff a ha0).mpr)
    (hle_dist _ _ fun a ha0 ↦ (hmem_iff a ha0).mp)

private lemma rpow_multiset_sum_le_card_rpow_mul_sum_rpow {q : ℝ} (hq : 1 ≤ q)
    (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    s.sum ^ q ≤ (s.card : ℝ) ^ (q - 1) * (s.map (· ^ q)).sum := by
  induction s using Quotient.inductionOn with
  | h l =>
    change l.sum ^ q ≤ (l.length : ℝ) ^ (q - 1) * (l.map (· ^ q)).sum
    have hsum1 : l.sum = ∑ i : Fin l.length, l[i.1] := by rw [← Fin.sum_ofFn, List.ofFn_getElem]
    have hsum2 : (l.map (· ^ q)).sum = ∑ i : Fin l.length, l[i.1] ^ q := by
      rw [← Fin.sum_ofFn]; congr 1
      rw [show (List.ofFn fun i : Fin l.length ↦ l[i.1] ^ q) =
        (List.ofFn fun i : Fin l.length ↦ l[i.1]).map (· ^ q) by rw [List.map_ofFn]; rfl,
        List.ofFn_getElem]
    rw [hsum1, hsum2]
    simpa [Finset.card_univ, Fintype.card_fin] using
      Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
        (f := fun i : Fin l.length ↦ l[i.1]) hq
        (fun i _ ↦ hs _ (Multiset.mem_coe.mpr (List.getElem_mem _)))

private lemma exists_const_integral_deriv_blaschkeProduct_rpow_bounds {q : ℝ} (hq : 1 < q)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A → A.card = N →
      c₁ * blaschkeZeroDist A ^ (1 - q) ≤
        (∫ θ : AddCircle (1 : ℝ),
          ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) ∧
      (∫ θ : AddCircle (1 : ℝ),
          ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) ≤
        c₂ * blaschkeZeroDist A ^ (1 - q) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hk_bd⟩ := exists_const_integral_poissonKernel_rpow_bounds hq
  refine ⟨k₁, (N : ℝ) ^ q * k₂, hk₁, by positivity, fun u A hA hcard ↦ ?_⟩
  have hA_ne : A.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Multiset.toFinset_eq_empty]
    rintro rfl; simp at hcard; omega
  have hpt : ∀ θ : AddCircle (1 : ℝ),
      ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q =
        ((A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ)).sum) ^ q := fun θ ↦ by
    rw [norm_deriv_blaschkeProduct_on_sphere u hA
      (mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar θ))]
  have hpk_int (a : ℂ) (ha : a ∈ A) :
      Integrable (fun θ : AddCircle (1 : ℝ) ↦
        poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q)
        PolydiscHardyCore.unitCircleMeasure := by
    have heq : (fun θ : AddCircle (1 : ℝ) ↦
        poissonKernel 0 a (PolydiscHardyCore.circleChar θ)) = fun θ ↦
        (1 - ‖a‖ ^ 2) / ‖PolydiscHardyCore.circleChar θ - a‖ ^ 2 := funext fun θ ↦ by
      rw [poissonKernel_def, sub_zero, sub_zero, PolydiscHardyCore.norm_circleChar, one_pow]
    have hpk_c : Continuous (fun θ : AddCircle (1 : ℝ) ↦
        poissonKernel 0 a (PolydiscHardyCore.circleChar θ)) := by
      rw [heq]
      refine Continuous.div continuous_const
        ((PolydiscHardyCore.continuous_circleChar.sub continuous_const).norm.pow 2)
        fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ by
          have h1 : ‖PolydiscHardyCore.circleChar θ‖ = ‖a‖ := by rw [sub_eq_zero.mp h0]
          rw [PolydiscHardyCore.norm_circleChar] at h1; exact (hA a ha).ne h1.symm)
    exact (hpk_c.rpow_const fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u A) (Metric.sphere (0 : ℂ) 1) :=
    (analyticOnNhd_blaschkeProduct u A).mono fun _ hz ↦
      closedBall_subset_setOf_conj_mul_ne_one hA (sphere_subset_closedBall hz)
  have hderiv_int : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q)
      PolydiscHardyCore.unitCircleMeasure :=
    (((hB_an.deriv.continuousOn.comp_continuous PolydiscHardyCore.continuous_circleChar
      fun θ ↦ mem_sphere_zero_iff_norm.mpr (PolydiscHardyCore.norm_circleChar θ)).norm).rpow_const
      fun _ ↦ Or.inr (by linarith)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  obtain ⟨a₀, ha₀_fin, ha₀_min⟩ := A.toFinset.exists_mem_eq_inf' hA_ne (fun x ↦ 1 - ‖x‖)
  have ha₀ : a₀ ∈ A := Multiset.mem_toFinset.mp ha₀_fin
  have hε_eq : blaschkeZeroDist A = 1 - ‖a₀‖ := by
    rw [blaschkeZeroDist_def]; exact (dite_eq_left hA_ne).trans ha₀_min
  have hε_pos : 0 < blaschkeZeroDist A := blaschkeZeroDist_pos hA
  constructor
  · have h1 := (hk_bd a₀ (mem_ball_zero_iff.mpr (hA a₀ ha₀))).1
    rw [← hε_eq] at h1
    refine h1.trans (integral_mono (hpk_int a₀ ha₀) hderiv_int fun θ ↦ ?_)
    rw [hpt]
    exact Real.rpow_le_rpow (poissonKernel_nonneg_of_ball (mem_ball_zero_iff.mpr (hA a₀ ha₀))
      (PolydiscHardyCore.norm_circleChar θ)) (Multiset.single_le_sum (fun x hx ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        exact poissonKernel_nonneg_of_ball (mem_ball_zero_iff.mpr (hA a ha))
          (PolydiscHardyCore.norm_circleChar θ)) _ (Multiset.mem_map.mpr ⟨a₀, ha₀, rfl⟩))
      (by linarith)
  · have hup_pt : ∀ θ : AddCircle (1 : ℝ),
        ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q ≤
          (N : ℝ) ^ (q - 1) *
            (A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum :=
        fun θ ↦ by
      rw [hpt]
      have hrp := rpow_multiset_sum_le_card_rpow_mul_sum_rpow hq.le
        (A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ)) fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          exact poissonKernel_nonneg_of_ball (mem_ball_zero_iff.mpr (hA a ha))
            (PolydiscHardyCore.norm_circleChar θ)
      rwa [Multiset.card_map, hcard, Multiset.map_map] at hrp
    have haux_int : ∀ s : Multiset ℂ,
        (∀ a ∈ s, Integrable (fun θ ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q)
          PolydiscHardyCore.unitCircleMeasure) →
        Integrable (fun θ ↦
          (s.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum)
          PolydiscHardyCore.unitCircleMeasure := fun s hpk ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp_rw [Multiset.map_cons, Multiset.sum_cons]
        exact (hpk a (Multiset.mem_cons_self a t)).add
          (ih fun b hb ↦ hpk b (Multiset.mem_cons_of_mem hb))
    have haux_bd : ∀ s : Multiset ℂ,
        (∀ a ∈ s, Integrable (fun θ ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q)
          PolydiscHardyCore.unitCircleMeasure) →
        (∀ a ∈ s, (∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q
          ∂PolydiscHardyCore.unitCircleMeasure) ≤ k₂ * blaschkeZeroDist A ^ (1 - q)) →
        (∫ θ : AddCircle (1 : ℝ),
          (s.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum
          ∂PolydiscHardyCore.unitCircleMeasure) ≤
          (s.card : ℝ) * (k₂ * blaschkeZeroDist A ^ (1 - q)) := fun s hpk hle ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp_rw [Multiset.map_cons, Multiset.sum_cons]
        rw [integral_add (hpk a (Multiset.mem_cons_self a t))
          (haux_int t fun b hb ↦ hpk b (Multiset.mem_cons_of_mem hb))]
        have ih' := ih (fun b hb ↦ hpk b (Multiset.mem_cons_of_mem hb))
          (fun b hb ↦ hle b (Multiset.mem_cons_of_mem hb))
        have h1 := hle a (Multiset.mem_cons_self a t)
        rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one]; linarith
    have hsum_bd : (∫ θ : AddCircle (1 : ℝ),
        (A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum
        ∂PolydiscHardyCore.unitCircleMeasure) ≤
        (N : ℝ) * (k₂ * blaschkeZeroDist A ^ (1 - q)) := by
      rw [← hcard]
      exact haux_bd A hpk_int fun a ha ↦ (hk_bd a (mem_ball_zero_iff.mpr (hA a ha))).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hε_pos
          (blaschkeZeroDist_le_one_sub_norm ha) (by linarith)) hk₂.le)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNq : (N : ℝ) ^ (q - 1) * (N : ℝ) = (N : ℝ) ^ q := by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_neg_one]; field_simp [hN_pos.ne']
    calc (∫ θ : AddCircle (1 : ℝ),
            ‖deriv (blaschkeProduct u A) (PolydiscHardyCore.circleChar θ)‖ ^ q
            ∂PolydiscHardyCore.unitCircleMeasure)
        ≤ ∫ θ : AddCircle (1 : ℝ), (N : ℝ) ^ (q - 1) *
            (A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum
            ∂PolydiscHardyCore.unitCircleMeasure :=
          integral_mono hderiv_int ((haux_int A hpk_int).const_mul _) hup_pt
      _ = (N : ℝ) ^ (q - 1) * ∫ θ : AddCircle (1 : ℝ),
            (A.map fun a ↦ poissonKernel 0 a (PolydiscHardyCore.circleChar θ) ^ q).sum
            ∂PolydiscHardyCore.unitCircleMeasure := integral_const_mul _ _
      _ ≤ (N : ℝ) ^ (q - 1) * ((N : ℝ) * (k₂ * blaschkeZeroDist A ^ (1 - q))) :=
          mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = ((N : ℝ) ^ q * k₂) * blaschkeZeroDist A ^ (1 - q) := by
          rw [← mul_assoc, hNq, mul_assoc]

private lemma integrable_radial_slice_rpow {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (hq : 0 < q)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun pair : (Fin m → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) ↦
      ‖eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar pair.2)
        (polydiscRadialPoint (fun _ ↦ 1) pair.1))
          (C (u : ℂ) * (MvPolynomial.pderiv k (mvPolyReflect d p) * p -
            mvPolyReflect d p * MvPolynomial.pderiv k p)) /
        (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar pair.2)
          (polydiscRadialPoint (fun _ ↦ 1) pair.1)) p) ^ 2‖ ^ q)
      ((polydiscTorusMeasure m).prod PolydiscHardyCore.unitCircleMeasure) := by
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ :=
    C (u : ℂ) * (MvPolynomial.pderiv k (mvPolyReflect d p) * p -
      mvPolyReflect d p * MvPolynomial.pderiv k p)
  have hpair_c := continuous_insertNth_polydisc k r_k
  refine (integrable_const ((2 / (1 - r_k)) ^ q)).mono'
    ((((((MvPolynomial.continuous_eval N_poly).comp hpair_c).measurable.div
      (((MvPolynomial.continuous_eval p).comp hpair_c).pow
        2).measurable).norm).pow_const q).aestronglyMeasurable) ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u)] with pair
    ⟨u₀, A, hp_sl, hA_zeros, _, hbl⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  let z_k : ℂ := (r_k : ℂ) * PolydiscHardyCore.circleChar pair.2
  have hzk_ball : z_k ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
      PolydiscHardyCore.norm_circleChar, mul_one]; exact hrk.2
  change ‖eval (Fin.insertNth k z_k (polydiscRadialPoint (fun _ ↦ 1) pair.1)) N_poly /
    (eval (Fin.insertNth k z_k (polydiscRadialPoint (fun _ ↦ 1) pair.1)) p) ^ 2‖ ^ q ≤ _
  rw [slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl hzk_ball]
  let ρ : ℝ := (1 - r_k) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hrk.2]
  have hsub : Metric.closedBall z_k ρ ⊆ Metric.ball (0 : ℂ) 1 := fun s hs ↦ by
    rw [mem_ball_zero_iff]
    have hzk_n : ‖z_k‖ = r_k := by
      simp [z_k, Complex.norm_real, Real.norm_of_nonneg hrk.1, PolydiscHardyCore.norm_circleChar]
    calc ‖s‖ = ‖(s - z_k) + z_k‖ := by ring_nf
      _ ≤ ‖s - z_k‖ + ‖z_k‖ := norm_add_le _ _
      _ ≤ ρ + r_k := add_le_add (mem_closedBall_iff_norm.mp hs) hzk_n.le
      _ = (1 + r_k) / 2 := by dsimp [ρ]; ring
      _ < 1 := by linarith [hrk.2]
  have hdiff_cl : DiffContOnCl ℂ (blaschkeProduct u₀ A) (Metric.ball z_k ρ) := by
    refine ((differentiableOn_blaschkeProduct_closedBall u₀ hA_zeros).mono ?_).diffContOnCl
    rw [closure_ball z_k hρ.ne']; exact hsub.trans ball_subset_closedBall
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
  calc ‖deriv (blaschkeProduct u₀ A) z_k‖ ≤ 1 / ρ :=
        _root_.Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hdiff_cl fun s hs ↦
          norm_blaschkeProduct_le_one u₀ hA_zeros (hsub (sphere_subset_closedBall hs))
    _ = 2 / (1 - r_k) := by dsimp [ρ]; field_simp

private lemma tendsto_polydiscRadialMean_partialDeriv_rationalInner {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (hq : 0 < q)
    {r_k : ℝ} (hrk : r_k ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦
      polydiscRadialMean q
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p))
        (Fin.insertNth k r_k (fun _ ↦ t))) (𝓝[<] 1)
      (𝓝 (∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ'))
            (C (u : ℂ) * (MvPolynomial.pderiv k (mvPolyReflect d p) * p -
              mvPolyReflect d p * MvPolynomial.pderiv k p)) /
          (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q
        ∂PolydiscHardyCore.unitCircleMeasure ∂polydiscTorusMeasure m)) := by
  let q_poly := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q_poly / eval z p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ :=
    C (u : ℂ) * (MvPolynomial.pderiv k q_poly * p - q_poly * MvPolynomial.pderiv k p)
  have hderiv_diff : DifferentiableOn ℂ (TauCeti.partialDeriv k φ) (unitPolydisc (m + 1)) :=
    differentiableOn_partialDeriv_rationalInner k hp_nz u
  have hφ_inn : IsRationalInner (m + 1) φ := isRationalInner_mvPolyReflect hd hp_nz u
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AddCircle (1 : ℝ)) k).symm
  have hmp : MeasurePreserving e
      ((AddCircle.haarAddCircle (T := 1)).prod (polydiscTorusMeasure m))
      (polydiscTorusMeasure (m + 1)) := by
    rw [polydiscTorusMeasure_def, polydiscTorusMeasure_def]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ @AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) k).symm
  have hθ_eq (θ : Fin (m + 1) → AddCircle (1 : ℝ)) :
      θ = Fin.insertNth k (θ k) (fun j ↦ θ (k.succAbove j)) := by
    ext i; rcases eq_or_ne i k with rfl | hne
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp
  have hbound_dom : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ θ : Fin (m + 1) → AddCircle (1 : ℝ),
      ‖‖TauCeti.partialDeriv k φ
        (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ q‖ ≤
        (2 / (1 - r_k)) ^ q := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht θ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hrt : polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ =
        Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar (θ k))
          (polydiscRadialPoint (fun _ ↦ t) (fun j ↦ θ (k.succAbove j))) := by
      conv_lhs => rw [hθ_eq θ, polydiscRadialPoint_insertNth]
    rw [hrt]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_partialDeriv_le_of_norm_le_one k hφ_inn.differentiableOn (fun _ ↦ hφ_inn.norm_le_one)
        hrk (PolydiscHardyCore.norm_circleChar (θ k))
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) _)) hq.le
  have hmeas : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (fun θ : Fin (m + 1) → AddCircle (1 : ℝ) ↦
        ‖TauCeti.partialDeriv k φ
          (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ q)
        (polydiscTorusMeasure (m + 1)) := by
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    refine (((hderiv_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
      fun θ ↦ polydiscRadialPoint_mem_unitPolydisc (fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using hrk
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht) θ).norm).rpow_const
      fun _ ↦ Or.inr hq.le).aestronglyMeasurable
  have hae_lim : ∀ᵐ θ ∂polydiscTorusMeasure (m + 1),
      Tendsto (fun t : ℝ ↦ ‖TauCeti.partialDeriv k φ
        (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ q) (𝓝[<] 1)
        (𝓝 (‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) N_poly /
          (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p) ^ 2‖ ^ q)) := by
    have hproj : MeasurePreserving (fun (θ : Fin (m + 1) → AddCircle (1 : ℝ)) (j : Fin m) ↦
        θ (k.succAbove j)) (polydiscTorusMeasure (m + 1)) (polydiscTorusMeasure m) := by
      convert (measurePreserving_snd (μ := AddCircle.haarAddCircle (T := 1))
        (ν := polydiscTorusMeasure m)).comp hmp.symm using 1
      ext θ j; rfl
    filter_upwards [hproj.quasiMeasurePreserving.ae
      (ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u)] with θ ⟨u₀, A, hp_sl, _, _, _⟩
    have hev_eq : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        ‖TauCeti.partialDeriv k φ
          (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ)‖ ^ q =
          ‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) N_poly /
            (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) p) ^ 2‖ ^ q := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [partialDeriv_rationalInner_eq k hp_nz u
        (polydiscRadialPoint_mem_unitPolydisc (fun i ↦ by
          rcases eq_or_ne i k with rfl | hne
          · simpa using hrk
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht) θ)]
    rw [tendsto_congr' hev_eq]
    have hp_ne0 : eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p ≠ 0 := by
      conv_lhs => arg 1; rw [hθ_eq θ, polydiscRadialPoint_insertNth]
      exact hp_sl _ (mem_closedBall_zero_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
          PolydiscHardyCore.norm_circleChar, mul_one]; exact hrk.2.le))
    have hrad_c : Continuous (fun t : ℝ ↦
        polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ t)) θ) := continuous_pi fun i ↦ by
      rcases eq_or_ne i k with rfl | hne
      · simp [polydiscRadialPoint_apply, continuous_const]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [polydiscRadialPoint_apply, Fin.insertNth_apply_succAbove]
        exact Complex.continuous_ofReal.mul continuous_const
    exact (((MvPolynomial.continuous_eval N_poly |>.comp hrad_c).continuousAt.div
      (((MvPolynomial.continuous_eval p |>.comp hrad_c).pow 2).continuousAt)
      (pow_ne_zero 2 hp_ne0)).norm.rpow_const (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 / (1 - r_k)) ^ q)
    hmeas (hbound_dom.mono fun _ h ↦ Eventually.of_forall h) (integrable_const _) hae_lim
  have hint_prod := integrable_radial_slice_rpow k hd hp_nz hrel u hq hrk
  have hlim_eq : (∫ θ : Fin (m + 1) → AddCircle (1 : ℝ),
      ‖eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) N_poly /
        (eval (polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) θ) p) ^ 2‖ ^ q
      ∂polydiscTorusMeasure (m + 1)) =
      ∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
        ‖eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
          (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
          (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q
        ∂PolydiscHardyCore.unitCircleMeasure ∂polydiscTorusMeasure m := by
    rw [← hmp.integral_comp']
    have he_eq (pair : AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ))) :
        polydiscRadialPoint (Fin.insertNth k r_k (fun _ ↦ 1)) (e pair) =
          Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar pair.1)
            (polydiscRadialPoint (fun _ ↦ 1) pair.2) := by
      rw [show e pair = Fin.insertNth k pair.1 pair.2 from rfl, polydiscRadialPoint_insertNth]
    simp_rw [he_eq, ← PolydiscHardyCore.unitCircleMeasure_def]
    have hswap : MeasurePreserving
        (MeasurableEquiv.prodComm :
          (Fin m → AddCircle (1 : ℝ)) × AddCircle (1 : ℝ) ≃ᵐ
            AddCircle (1 : ℝ) × (Fin m → AddCircle (1 : ℝ)))
        ((polydiscTorusMeasure m).prod PolydiscHardyCore.unitCircleMeasure)
        (PolydiscHardyCore.unitCircleMeasure.prod (polydiscTorusMeasure m)) :=
      Measure.measurePreserving_swap
    rw [← hswap.integral_comp']
    exact integral_prod _ hint_prod
  simpa only [polydiscRadialMean_def, hlim_eq] using htend

private lemma blaschkeProduct_exists_radius_gt_one_local (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ (blaschkeProduct u A) (Metric.ball (0 : ℂ) R) := by
  let M_A : ℝ := if h : A.toFinset.Nonempty then A.toFinset.sup' h norm else 0
  have hMA_lt : M_A < 1 := by
    dsimp [M_A]; split_ifs with h
    · rw [Finset.sup'_lt_iff]; exact fun a ha ↦ hA a (Multiset.mem_toFinset.mp ha)
    · exact zero_lt_one
  have hMA_nn : 0 ≤ M_A := by
    dsimp [M_A]; split_ifs with h
    · exact (norm_nonneg _).trans (Finset.le_sup' norm h.choose_spec)
    · exact le_rfl
  let R : ℝ := if M_A = 0 then 2 else (1 + M_A⁻¹) / 2
  have hR_gt : 1 < R := by
    dsimp [R]; split_ifs with h0
    · norm_num
    · linarith [(one_lt_inv₀ (lt_of_le_of_ne hMA_nn (Ne.symm h0))).mpr hMA_lt]
  refine ⟨R, hR_gt,
    (analyticOnNhd_blaschkeProduct u A).differentiableOn.mono fun z hz a ha ↦ ?_⟩
  have hle : ‖starRingEnd ℂ a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have ha_le : ‖a‖ ≤ M_A := by
      dsimp [M_A]; split_ifs with h
      · exact Finset.le_sup' norm (Multiset.mem_toFinset.mpr ha)
      · exact absurd ⟨a, Multiset.mem_toFinset.mpr ha⟩ h
    by_cases h0 : M_A = 0
    · rw [le_antisymm (h0 ▸ ha_le) (norm_nonneg _), zero_mul]; exact zero_lt_one
    · have hMA_pos : 0 < M_A := lt_of_le_of_ne hMA_nn (Ne.symm h0)
      have hR_eq : R = (1 + M_A⁻¹) / 2 := by dsimp [R]; simp [h0]
      calc ‖a‖ * ‖z‖ ≤ M_A * R :=
            mul_le_mul ha_le (mem_ball_zero_iff.mp hz).le (norm_nonneg _) hMA_nn
        _ < M_A * M_A⁻¹ := mul_lt_mul_of_pos_left
            (hR_eq ▸ by linarith [(one_lt_inv₀ hMA_pos).mpr hMA_lt]) hMA_pos
        _ = 1 := mul_inv_cancel₀ hMA_pos.ne'
  intro heq; rw [heq, norm_one] at hle; exact lt_irrefl 1 hle

/-- Layer-cake identity relating the weighted sublevel-set integral
`∫ x ∈ (1, ∞), x ^ (q - 2) * m_m(sliceSublevelSet k d p x)` to the boundary zero-distance
moment `∫ θ', sliceBlaschkeZeroDist k d p θ' ^ (1 - q)` for `1 < q`. -/
theorem lintegral_sliceBlaschkeZeroDist_rpow_eq {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) {q : ℝ} (hq : 1 < q) :
    ENNReal.ofReal (q - 1) *
        (∫⁻ x in Set.Ioi (1 : ℝ),
          ‖x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x)‖ₑ) + 1 =
      ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q))
        ∂polydiscTorusMeasure m := by
  let S : Set (ℝ × (Fin m → AddCircle (1 : ℝ))) :=
    {pair | sliceBlaschkeZeroDist k d p pair.2 < 1 / pair.1}
  have hS_meas : MeasurableSet S := measurableSet_lt
    ((measurable_sliceBlaschkeZeroDist k hd hp_nz).comp measurable_snd)
    (measurable_const.div measurable_fst)
  have hS_iff (x : ℝ) (θ' : Fin m → AddCircle (1 : ℝ)) :
      (x, θ') ∈ S ↔ θ' ∈ sliceSublevelSet k d p x := (mem_sliceSublevelSet_iff k d p x θ').symm
  have htonelli : (∫⁻ x in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (x ^ (q - 2)) * polydiscTorusMeasure m (sliceSublevelSet k d p x)) =
      ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        (∫⁻ x in Set.Ioi (1 : ℝ),
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ'))
        ∂polydiscTorusMeasure m := by
    have hL : (∫⁻ x in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (x ^ (q - 2)) * polydiscTorusMeasure m (sliceSublevelSet k d p x)) =
        ∫⁻ x in Set.Ioi (1 : ℝ), ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ')
          ∂polydiscTorusMeasure m := by
      refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦ ?_)
      have hsec : (fun θ' ↦
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ')) =
          (sliceSublevelSet k d p x).indicator (fun _ ↦ ENNReal.ofReal (x ^ (q - 2))) := by
        ext θ'
        by_cases h : θ' ∈ sliceSublevelSet k d p x
        · rw [Set.indicator_of_mem ((hS_iff x θ').mpr h), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem (fun hs ↦ h ((hS_iff x θ').mp hs)),
            Set.indicator_of_notMem h]
      dsimp only
      rw [hsec, lintegral_indicator (measurableSet_sliceSublevelSet k hd hp_nz x),
        lintegral_const, Measure.restrict_apply_univ]
    rw [hL]
    exact lintegral_lintegral_swap
      ((measurable_fst.pow_const _).ennreal_ofReal.indicator hS_meas).aemeasurable
  have hae_slice : ∀ᵐ θ' ∂polydiscTorusMeasure m,
      ENNReal.ofReal (q - 1) *
        (∫⁻ x in Set.Ioi (1 : ℝ),
          S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ')) + 1 =
      ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q)) := by
    filter_upwards [ae_mem_sliceGoodSet k hd hp_nz hrel] with θ' hθ'
    let ε := sliceBlaschkeZeroDist k d p θ'
    have hε_pos : 0 < ε := sliceBlaschkeZeroDist_pos_of_mem k hd hp_nz hθ'
    have hε_le1 : ε ≤ 1 := sliceBlaschkeZeroDist_le_one k d p θ'
    have h1le : (1 : ℝ) ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    have hno_r : (volume.restrict (Set.Ioi (1 : ℝ))) ({1 / ε} : Set ℝ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) zero_le
    have hae_ind : ∀ᵐ x ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ') =
          (Set.Ioc (1 : ℝ) (1 / ε)).indicator (fun y ↦ ENNReal.ofReal (y ^ (q - 2))) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        compl_mem_ae_iff.mpr hno_r] with x hx hne
      have hx_pos : 0 < x := zero_lt_one.trans hx
      have hiff_lt : (x, θ') ∈ S ↔ x < 1 / ε := by
        change ε < 1 / x ↔ x < 1 / ε
        rw [lt_div_iff₀ hx_pos, mul_comm, ← lt_div_iff₀ hε_pos]
      by_cases hlt : x < 1 / ε
      · rw [Set.indicator_of_mem (hiff_lt.mpr hlt),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hlt.le⟩)]
      · rw [Set.indicator_of_notMem (fun h ↦ hlt (hiff_lt.mp h)),
          Set.indicator_of_notMem fun hmem ↦ by
            rcases Set.mem_Ioc.mp hmem with ⟨_, hle⟩
            exact hne (show x = 1 / ε from le_antisymm hle (not_lt.mp hlt))]
    have hl_eq : (∫⁻ x in Set.Ioi (1 : ℝ),
        S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ')) =
        ENNReal.ofReal ((ε ^ (1 - q) - 1) / (q - 1)) := by
      calc ∫⁻ x in Set.Ioi (1 : ℝ),
              S.indicator (fun pair ↦ ENNReal.ofReal (pair.1 ^ (q - 2))) (x, θ')
          = ∫⁻ x in Set.Ioi (1 : ℝ),
              (Set.Ioc (1 : ℝ) (1 / ε)).indicator
                (fun y ↦ ENNReal.ofReal (y ^ (q - 2))) x := lintegral_congr_ae hae_ind
        _ = ∫⁻ x in Set.Ioc (1 : ℝ) (1 / ε), ENNReal.ofReal (x ^ (q - 2)) := by
            rw [lintegral_indicator measurableSet_Ioc,
              Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_comm, Set.inter_eq_right.mpr fun _ hx ↦ (Set.mem_Ioc.mp hx).1]
        _ = ENNReal.ofReal (∫ x in Set.Ioc (1 : ℝ) (1 / ε), x ^ (q - 2)) := by
            have hcont_x : ContinuousOn (fun x : ℝ ↦ x ^ (q - 2)) (Set.Icc (1 : ℝ) (1 / ε)) :=
              continuousOn_id.rpow_const fun x hx ↦ Or.inl (zero_lt_one.trans_le hx.1).ne'
            rw [ofReal_integral_eq_lintegral_ofReal
              ((hcont_x.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
              (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
                Real.rpow_nonneg (zero_lt_one.trans hx.1).le _)]
        _ = ENNReal.ofReal ((ε ^ (1 - q) - 1) / (q - 1)) := by
            have h0_nmem : (0 : ℝ) ∉ Set.uIcc 1 (1 / ε) := by
              rw [Set.uIcc_of_le h1le]; intro ⟨h1, _⟩; linarith
            rw [← intervalIntegral.integral_of_le h1le,
              integral_rpow (Or.inr ⟨by linarith, h0_nmem⟩),
              show q - 2 + 1 = q - 1 by ring, Real.one_rpow, one_div, Real.inv_rpow hε_pos.le,
              ← Real.rpow_neg hε_pos.le, neg_sub]
    have h1_le_pow : 1 ≤ ε ^ (1 - q) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε_pos hε_le1 (by linarith)
    have hq1_pos : 0 < q - 1 := by linarith
    rw [hl_eq, ← ENNReal.ofReal_mul hq1_pos.le, mul_div_cancel₀ _ hq1_pos.ne',
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by linarith) zero_le_one, sub_add_cancel]
  have heq_enorm : (∫⁻ x in Set.Ioi (1 : ℝ),
      ‖x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x)‖ₑ) =
      ∫⁻ x in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (x ^ (q - 2)) * polydiscTorusMeasure m (sliceSublevelSet k d p x) := by
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hx_nn : 0 ≤ x ^ (q - 2) := Real.rpow_nonneg (zero_lt_one.trans hx).le _
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hx_nn measureReal_nonneg),
      ENNReal.ofReal_mul hx_nn, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq_enorm, htonelli, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    show (1 : ℝ≥0∞) = ∫⁻ _ : Fin m → AddCircle (1 : ℝ), 1 ∂polydiscTorusMeasure m by
      rw [lintegral_const, measure_univ, mul_one],
    ← lintegral_add_right _ measurable_const]
  exact lintegral_congr_ae hae_slice

private lemma satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff_dk_zero {m : ℕ}
    (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (hq : 1 < q)
    (hdk0 : d k = 0) :
    SatisfiesPolydiscHardyBound q (m + 1)
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) ↔
      IntegrableOn (fun x : ℝ ↦
        x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
        (Set.Ioi (1 : ℝ)) volume := by
  let q_poly := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q_poly / eval z p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ :=
    C (u : ℂ) * (MvPolynomial.pderiv k q_poly * p - q_poly * MvPolynomial.pderiv k p)
  have hnot_mem (r : MvPolynomial (Fin (m + 1)) ℂ) (hr : r.degreeOf k = 0) : k ∉ r.vars := by
    intro hmem
    obtain ⟨α, hα_supp, hαk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp hmem
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hαk)
    have hle := MvPolynomial.monomial_le_degreeOf k hα_supp; omega
  have hN0 : N_poly = 0 := by
    simp [N_poly, MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (hnot_mem p (Nat.eq_zero_of_le_zero ((hd k).trans_eq hdk0))),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (hnot_mem q_poly (Nat.eq_zero_of_le_zero
        ((degreeOf_mvPolyReflect_le d p k).trans_eq hdk0)))]
  have hL : SatisfiesPolydiscHardyBound q (m + 1) (TauCeti.partialDeriv k φ) := by
    rw [satisfiesPolydiscHardyBound_iff]
    refine ⟨0, fun r hr ↦ ?_⟩
    rw [polydiscRadialMean_def, show (fun θ ↦ ‖TauCeti.partialDeriv k φ
      (polydiscRadialPoint r θ)‖ ^ q) = fun _ ↦ 0 from funext fun θ ↦ by
        rw [partialDeriv_rationalInner_eq k hp_nz u (polydiscRadialPoint_mem_unitPolydisc hr θ),
          show C (u : ℂ) * (MvPolynomial.pderiv k (mvPolyReflect d p) * p -
            mvPolyReflect d p * MvPolynomial.pderiv k p) = N_poly from rfl,
          hN0, map_zero, zero_div, norm_zero, Real.zero_rpow (by linarith)], integral_zero]
  have hR : IntegrableOn (fun x : ℝ ↦
      x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
      (Set.Ioi (1 : ℝ)) volume := by
    refine integrableOn_zero.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hsub_null : sliceSublevelSet k d p x ⊆ (sliceGoodSet k d p)ᶜ := fun θ' hθ' hgood ↦ by
      have hzeros := (sliceBlaschkeZeros_isUnitDisc k hd hp_nz hgood).2
      rw [hdk0, Multiset.card_eq_zero] at hzeros
      have h1 : sliceBlaschkeZeroDist k d p θ' = 1 := by
        rw [sliceBlaschkeZeroDist_of_mem k d p hgood, hzeros, blaschkeZeroDist_zero]
      have hlt : (1 : ℝ) < 1 / x := h1 ▸ (mem_sliceSublevelSet_iff k d p x θ').mp hθ'
      have : (1 / x : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hx)).mpr hx
      linarith
    have hnull : polydiscTorusMeasure m (sliceSublevelSet k d p x) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_mem_sliceGoodSet k hd hp_nz hrel))
    simp [measureReal_def, hnull]
  exact iff_of_true hL hR

private lemma satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff_gt_one {m : ℕ}
    (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (hq : 1 < q) :
    SatisfiesPolydiscHardyBound q (m + 1)
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) ↔
      IntegrableOn (fun x : ℝ ↦
        x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
        (Set.Ioi (1 : ℝ)) volume := by
  by_cases hdk0 : d k = 0
  · exact satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff_dk_zero
      k hd hp_nz hrel u hq hdk0
  let q_poly := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q_poly / eval z p
  let N_poly : MvPolynomial (Fin (m + 1)) ℂ :=
    C (u : ℂ) * (MvPolynomial.pderiv k q_poly * p - q_poly * MvPolynomial.pderiv k p)
  have hderiv_diff : DifferentiableOn ℂ (TauCeti.partialDeriv k φ) (unitPolydisc (m + 1)) :=
    differentiableOn_partialDeriv_rationalInner k hp_nz u
  have hq_pos : 0 < q := by linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hblasch_bd⟩ :=
    exists_const_integral_deriv_blaschkeProduct_rpow_bounds hq (d k) (Nat.pos_of_ne_zero hdk0)
  have hae_bl := ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u
  have hae_good := ae_mem_sliceGoodSet k hd hp_nz hrel
  let G_bd : (Fin m → AddCircle (1 : ℝ)) → AddCircle (1 : ℝ) → ℝ := fun θ' θ_k ↦
    ‖eval (Fin.insertNth k (PolydiscHardyCore.circleChar θ_k)
      (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
      (eval (Fin.insertNth k (PolydiscHardyCore.circleChar θ_k)
        (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q
  let I_bd : (Fin m → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun θ' ↦
    ∫⁻ θ_k : AddCircle (1 : ℝ), ENNReal.ofReal (G_bd θ' θ_k)
      ∂PolydiscHardyCore.unitCircleMeasure
  have hI_eq_fn {θ' : Fin m → AddCircle (1 : ℝ)} {u₀ : Circle} {A : Multiset ℂ}
      (hA_zeros : IsUnitDiscBlaschkeZeros A)
      (hp_sl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p ≠ 0)
      (hbl : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        (u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) q_poly /
          eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p =
          blaschkeProduct u₀ A w) :
      I_bd θ' = ENNReal.ofReal (∫ θ_k : AddCircle (1 : ℝ),
        ‖deriv (blaschkeProduct u₀ A) (PolydiscHardyCore.circleChar θ_k)‖ ^ q
        ∂PolydiscHardyCore.unitCircleMeasure) := by
    have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u₀ A) (Metric.sphere (0 : ℂ) 1) :=
      (analyticOnNhd_blaschkeProduct u₀ A).mono fun _ hz ↦
        closedBall_subset_setOf_conj_mul_ne_one hA_zeros (sphere_subset_closedBall hz)
    have hint_B : Integrable (fun θ_k : AddCircle (1 : ℝ) ↦
        ‖deriv (blaschkeProduct u₀ A) (PolydiscHardyCore.circleChar θ_k)‖ ^ q)
        PolydiscHardyCore.unitCircleMeasure :=
      (((hB_an.deriv.continuousOn.comp_continuous PolydiscHardyCore.continuous_circleChar
        fun θ_k ↦ mem_sphere_zero_iff_norm.mpr
          (PolydiscHardyCore.norm_circleChar θ_k)).norm).rpow_const
        fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [ofReal_integral_eq_lintegral_ofReal hint_B
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr_ae (Eventually.of_forall fun θ_k ↦ ?_)
    dsimp only [I_bd, G_bd]
    rw [slice_rational_deriv_eq_deriv_blaschkeProduct_closedBall k hA_zeros rfl hp_sl hbl
      (PolydiscHardyCore.norm_circleChar θ_k)]
  have hI_comp : (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m) < ⊤ ↔
      (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q))
        ∂polydiscTorusMeasure m) < ⊤ := by
    have hae_two : ∀ᵐ θ' ∂polydiscTorusMeasure m,
        ENNReal.ofReal c₁ * ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q)) ≤
          I_bd θ' ∧
        I_bd θ' ≤
          ENNReal.ofReal c₂ * ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q)) := by
      filter_upwards [hae_bl, hae_good] with θ' ⟨u₀, A, hp_sl, hA_zeros, hA_card, hbl⟩ hθ'
      have heps := blaschkeZeroDist_eq_sliceBlaschkeZeroDist_of_slice_eq k hd hp_nz hθ'
        hA_zeros hp_sl hbl
      have hI_eq := hI_eq_fn hA_zeros hp_sl hbl
      obtain ⟨hb1, hb2⟩ := hblasch_bd u₀ A hA_zeros hA_card
      rw [hI_eq, ← heps]
      exact ⟨by rw [← ENNReal.ofReal_mul hc₁.le]; exact ENNReal.ofReal_le_ofReal hb1,
        by rw [← ENNReal.ofReal_mul hc₂.le]; exact ENNReal.ofReal_le_ofReal hb2⟩
    have hlow_l : ENNReal.ofReal c₁ *
        (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
          ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q)) ∂polydiscTorusMeasure m) ≤
        ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hae_two.mono fun _ h ↦ h.1)
    have hup_l : (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m) ≤
        ENNReal.ofReal c₂ * ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
          ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q)) ∂polydiscTorusMeasure m := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hae_two.mono fun _ h ↦ h.2)
    constructor
    · intro hlt
      rcases ENNReal.mul_lt_top_iff.mp (lt_of_le_of_lt hlow_l hlt) with ⟨_, h⟩ | hc0 | h0
      · exact h
      · exact absurd (ENNReal.ofReal_eq_zero.mp hc0) (not_le_of_gt hc₁)
      · exact h0 ▸ ENNReal.zero_lt_top
    · exact fun hlt ↦ lt_of_le_of_lt hup_l (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
  have hH_iff : SatisfiesPolydiscHardyBound q (m + 1) (TauCeti.partialDeriv k φ) ↔
      (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m) < ⊤ := by
    rw [satisfiesPolydiscHardyBound_iff]
    constructor
    · rintro ⟨M, hM⟩
      let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hrseq_mem : ∀ n : ℕ, rseq n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
        dsimp [rseq]
        have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact ⟨by linarith, by linarith [(show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)]⟩
      have hrseq_lim : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrseq_mem n).2⟩
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              simp [Function.comp_apply, Nat.cast_add, add_assoc]; norm_num
        simpa [rseq] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub h0
      let J_rad : ℕ → (Fin m → AddCircle (1 : ℝ)) → ℝ≥0∞ := fun n θ' ↦
        ∫⁻ θ_k : AddCircle (1 : ℝ), ENNReal.ofReal
          (‖eval (Fin.insertNth k ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
            (eval (Fin.insertNth k ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)
              (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q)
          ∂PolydiscHardyCore.unitCircleMeasure
      have hJ_meas (n : ℕ) : Measurable (J_rad n) := by
        dsimp only [J_rad]; simp_rw [PolydiscHardyCore.unitCircleMeasure_def]
        exact ((((((MvPolynomial.continuous_eval N_poly).comp
          (continuous_insertNth_polydisc k (rseq n))).measurable.div
          (((MvPolynomial.continuous_eval p).comp
            (continuous_insertNth_polydisc k (rseq n))).pow 2).measurable).norm).pow_const
          q).ennreal_ofReal).lintegral_prod_right'
      have hJ_int_le (n : ℕ) :
          (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), J_rad n θ' ∂polydiscTorusMeasure m) ≤
            ENNReal.ofReal M := by
        have htend := tendsto_polydiscRadialMean_partialDeriv_rationalInner k hd hp_nz hrel u
          hq_pos (hrseq_mem n)
        have hle_M := le_of_tendsto htend (by
          filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
          exact hM _ fun i ↦ by
            rcases eq_or_ne i k with hik | hne
            · rw [hik, Fin.insertNth_apply_same]; exact hrseq_mem n
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              rw [Fin.insertNth_apply_succAbove]; exact ht)
        have hint_prod := integrable_radial_slice_rpow k hd hp_nz hrel u hq_pos (hrseq_mem n)
        have h1 := ofReal_integral_eq_lintegral_ofReal hint_prod
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        rw [integral_prod _ hint_prod] at h1
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hle_M)
        rw [h1, ← lintegral_prod _ hint_prod.aemeasurable.ennreal_ofReal]
      have hae_fatou : I_bd ≤ᵐ[polydiscTorusMeasure m]
          fun θ' ↦ Filter.liminf (fun n ↦ J_rad n θ') atTop := by
        filter_upwards [hae_bl] with θ' ⟨u₀, A, hp_sl, hA_zeros, _, hbl⟩
        have hB_an : AnalyticOnNhd ℂ (blaschkeProduct u₀ A) (Metric.closedBall (0 : ℂ) 1) :=
          (analyticOnNhd_blaschkeProduct u₀ A).mono
            (closedBall_subset_setOf_conj_mul_ne_one hA_zeros)
        obtain ⟨M_B, hM_B⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
          hB_an.deriv.continuousOn
        have hr_ball (n : ℕ) (θ_k : AddCircle (1 : ℝ)) :
            (rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hrseq_mem n).1, PolydiscHardyCore.norm_circleChar, mul_one]
          exact (hrseq_mem n).2
        have hcont_n (n : ℕ) : Continuous (fun θ_k : AddCircle (1 : ℝ) ↦
            ‖deriv (blaschkeProduct u₀ A)
              ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)‖ ^ q) :=
          ((hB_an.deriv.continuousOn.comp_continuous
            (continuous_const.mul PolydiscHardyCore.continuous_circleChar) fun θ_k ↦
              ball_subset_closedBall (hr_ball n θ_k)).norm).rpow_const
            fun _ ↦ Or.inr hq_pos.le
        have hJ_eq (n : ℕ) : J_rad n θ' = ENNReal.ofReal (∫ θ_k : AddCircle (1 : ℝ),
            ‖deriv (blaschkeProduct u₀ A)
              ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)‖ ^ q
            ∂PolydiscHardyCore.unitCircleMeasure) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((hcont_n n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
          refine lintegral_congr_ae (Eventually.of_forall fun θ_k ↦ ?_)
          dsimp only [J_rad]
          rw [slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl (hr_ball n θ_k)]
        have hI_eq := hI_eq_fn hA_zeros hp_sl hbl
        have htend_B : Tendsto (fun n : ℕ ↦ ∫ θ_k : AddCircle (1 : ℝ),
            ‖deriv (blaschkeProduct u₀ A)
              ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)‖ ^ q
            ∂PolydiscHardyCore.unitCircleMeasure) atTop
            (𝓝 (∫ θ_k : AddCircle (1 : ℝ),
              ‖deriv (blaschkeProduct u₀ A) (PolydiscHardyCore.circleChar θ_k)‖ ^ q
              ∂PolydiscHardyCore.unitCircleMeasure)) := by
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ (max M_B 0) ^ q)
            (fun n ↦ (hcont_n n).aestronglyMeasurable) (integrable_const _)
            (fun n ↦ Eventually.of_forall fun θ_k ↦ by
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) ((hM_B _
                (ball_subset_closedBall (hr_ball n θ_k))).trans (le_max_left _ _)) hq_pos.le)
            (Eventually.of_forall fun θ_k ↦ by
              have hlim_arg : Tendsto
                  (fun n : ℕ ↦ (rseq n : ℂ) * PolydiscHardyCore.circleChar θ_k)
                  atTop (𝓝 (PolydiscHardyCore.circleChar θ_k)) := by
                simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).comp
                  (hrseq_lim.mono_right nhdsWithin_le_nhds)).mul tendsto_const_nhds
              exact ((hB_an.deriv _ (by rw [mem_closedBall_zero_iff,
                PolydiscHardyCore.norm_circleChar])).continuousAt.norm.rpow_const
                (Or.inr hq_pos.le)).tendsto.comp hlim_arg)
        have htend_en : Tendsto (fun n : ℕ ↦ J_rad n θ') atTop (𝓝 (I_bd θ')) := by
          simp_rw [hJ_eq, hI_eq]; exact ENNReal.tendsto_ofReal htend_B
        rw [htend_en.liminf_eq]
      calc ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m
          ≤ ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
              Filter.liminf (fun n ↦ J_rad n θ') atTop ∂polydiscTorusMeasure m :=
            lintegral_mono_ae hae_fatou
        _ ≤ Filter.liminf (fun n ↦
              ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), J_rad n θ' ∂polydiscTorusMeasure m) atTop :=
            lintegral_liminf_le hJ_meas
        _ ≤ ENNReal.ofReal M :=
            Filter.liminf_le_of_frequently_le' (Eventually.of_forall hJ_int_le).frequently
        _ < ⊤ := ENNReal.ofReal_lt_top
    · intro hfin
      let M : ℝ := (∫⁻ θ' : Fin m → AddCircle (1 : ℝ), I_bd θ' ∂polydiscTorusMeasure m).toReal
      refine ⟨M, fun r hr ↦ ?_⟩
      let r_k := r k
      have hrk : r_k ∈ Set.Ico (0 : ℝ) 1 := hr k
      have htend := tendsto_polydiscRadialMean_partialDeriv_rationalInner k hd hp_nz hrel u
        hq_pos hrk
      have hev_le : ∀ᶠ t in 𝓝[<] (1 : ℝ),
          polydiscRadialMean q (TauCeti.partialDeriv k φ) r ≤
            polydiscRadialMean q (TauCeti.partialDeriv k φ)
              (Fin.insertNth k r_k (fun _ ↦ t)) := by
        have hall : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ j : Fin m, r (k.succAbove j) < t :=
          Filter.eventually_all.mpr fun j ↦
            Filter.Eventually.mono (Ioo_mem_nhdsLT (hr (k.succAbove j)).2) fun _ h ↦ h.1
        filter_upwards [hall, Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht_all ht_ico
        refine PolydiscHardy.polydiscRadialMean_mono hq_pos hderiv_diff
          (fun i ↦ (hr i).1) (fun i ↦ ?_) (fun i ↦ ?_)
        · rcases eq_or_ne i k with rfl | hne
          · simp [r_k]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simp only [Fin.insertNth_apply_succAbove]; exact (ht_all j).le
        · rcases eq_or_ne i k with rfl | hne
          · simpa [r_k] using hrk.2
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simpa using ht_ico.2
      have hlim_le : (∫ θ' : Fin m → AddCircle (1 : ℝ), ∫ θ_k : AddCircle (1 : ℝ),
          ‖eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
            (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
            (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
              (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q
          ∂PolydiscHardyCore.unitCircleMeasure ∂polydiscTorusMeasure m) ≤ M := by
        have hslice_le : ∀ᵐ θ' ∂polydiscTorusMeasure m,
            ENNReal.ofReal (∫ θ_k : AddCircle (1 : ℝ),
              ‖eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
                (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
                (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
                  (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2‖ ^ q
              ∂PolydiscHardyCore.unitCircleMeasure) ≤ I_bd θ' := by
          filter_upwards [hae_bl] with θ' ⟨u₀, A, hp_sl, hA_zeros, _, hbl⟩
          obtain ⟨R_B, hR_gt, hB_diffR⟩ := blaschkeProduct_exists_radius_gt_one_local u₀ hA_zeros
          rw [hI_eq_fn hA_zeros hp_sl hbl]
          refine ENNReal.ofReal_le_ofReal ?_
          have hint_eq (θ_k : AddCircle (1 : ℝ)) :
              eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
                (polydiscRadialPoint (fun _ ↦ 1) θ')) N_poly /
                (eval (Fin.insertNth k ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)
                  (polydiscRadialPoint (fun _ ↦ 1) θ')) p) ^ 2 =
                deriv (blaschkeProduct u₀ A)
                  ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k) :=
            slice_rational_deriv_eq_deriv_blaschkeProduct k rfl hp_sl hbl (by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrk.1,
                PolydiscHardyCore.norm_circleChar, mul_one]; exact hrk.2)
          simp_rw [hint_eq]
          let ρ₀ : ℝ := (1 + R_B) / 2
          have hρ₀_gt : 1 < ρ₀ := by dsimp [ρ₀]; linarith
          let F_dil : ℂ → ℂ := fun w ↦ deriv (blaschkeProduct u₀ A) ((ρ₀ : ℂ) * w)
          have hF_diff : DifferentiableOn ℂ F_dil (Metric.ball (0 : ℂ) 1) := by
            refine (hB_diffR.deriv isOpen_ball).comp
              ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ ?_
            rw [mem_ball_zero_iff] at hw ⊢
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
            calc ρ₀ * ‖w‖ < ρ₀ * 1 := mul_lt_mul_of_pos_left hw (by linarith)
              _ < R_B := by dsimp [ρ₀]; linarith
          have hmono := PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn hF_diff
            hq_pos (r₁ := r_k / ρ₀) (r₂ := 1 / ρ₀) (div_nonneg hrk.1 (by linarith))
            (div_le_div_of_nonneg_right hrk.2.le (by linarith))
            ((div_lt_one (by linarith)).mpr hρ₀_gt)
          have heq1 : (fun θ_k ↦ ‖F_dil (((r_k / ρ₀ : ℝ) : ℂ) *
              PolydiscHardyCore.circleChar θ_k)‖ ^ q) = fun θ_k ↦ ‖deriv (blaschkeProduct u₀ A)
              ((r_k : ℂ) * PolydiscHardyCore.circleChar θ_k)‖ ^ q := funext fun θ_k ↦ by
            dsimp [F_dil]; congr 3
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by linarith)]
          have heq2 : (fun θ_k ↦ ‖F_dil (((1 / ρ₀ : ℝ) : ℂ) *
              PolydiscHardyCore.circleChar θ_k)‖ ^ q) = fun θ_k ↦ ‖deriv (blaschkeProduct u₀ A)
              (PolydiscHardyCore.circleChar θ_k)‖ ^ q := funext fun θ_k ↦ by
            dsimp [F_dil]; congr 3
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel (by linarith),
              Complex.ofReal_one, one_mul]
          rwa [heq1, heq2] at hmono
        have hint_outer :=
          (integrable_radial_slice_rpow k hd hp_nz hrel u hq_pos hrk).integral_prod_left
        have hle_toReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin.ne).mpr
          ((ofReal_integral_eq_lintegral_ofReal hint_outer
            (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
              Real.rpow_nonneg (norm_nonneg _) _)).symm ▸ lintegral_mono_ae hslice_le)
        rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
          integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hle_toReal
      exact (ge_of_tendsto htend hev_le).trans hlim_le
  have hlayer_iff :
      (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - q))
        ∂polydiscTorusMeasure m) < ⊤ ↔
      IntegrableOn (fun x : ℝ ↦
        x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
        (Set.Ioi (1 : ℝ)) volume := by
    let φ_meas : ℝ → ℝ := fun x ↦ (polydiscTorusMeasure m).real (sliceSublevelSet k d p x)
    let ψ : ℝ → ℝ := fun x ↦ if 0 < x then φ_meas x else 1
    have hanti : Antitone ψ := fun x y hxy ↦ by
      dsimp [ψ]; split_ifs with hy hx hx
      · exact measureReal_mono (fun θ' hθ' ↦
          (mem_sliceSublevelSet_iff k d p x θ').mpr
            ((mem_sliceSublevelSet_iff k d p y θ').mp hθ' |>.trans_le
              (one_div_le_one_div_of_le hx hxy))) (measure_ne_top _ _)
      · exact measureReal_le_one
      · exact absurd (hx.trans_le hxy) hy
      · exact le_rfl
    have hmeas_φ : AEMeasurable φ_meas (volume.restrict (Set.Ioi (1 : ℝ))) :=
      hanti.measurable.aemeasurable.congr <|
        ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
          dsimp [ψ]; exact ite_eq_left_iff.mpr fun h ↦ absurd (zero_lt_one.trans hx) h
    have hmeas_int : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (q - 2) * φ_meas x)
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (measurable_id.pow_const _).aemeasurable.aestronglyMeasurable.mul
        hmeas_φ.aestronglyMeasurable
    have hlayer_eq := lintegral_sliceBlaschkeZeroDist_rpow_eq k hd hp_nz hrel hq
    constructor
    · intro hfin_eps
      refine ⟨hmeas_int, ?_⟩
      change (∫⁻ x in Set.Ioi (1 : ℝ), ‖x ^ (q - 2) * φ_meas x‖ₑ) < ⊤
      have hmul_lt : ENNReal.ofReal (q - 1) *
          (∫⁻ x in Set.Ioi (1 : ℝ), ‖x ^ (q - 2) * φ_meas x‖ₑ) < ⊤ :=
        lt_of_le_of_lt le_self_add (hlayer_eq.symm ▸ hfin_eps)
      rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, h⟩ | hq0 | h0
      · exact h
      · exact absurd (ENNReal.ofReal_eq_zero.mp hq0) (by linarith)
      · exact h0 ▸ ENNReal.zero_lt_top
    · intro hint_on
      rw [← hlayer_eq]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hint_on.hasFiniteIntegral, ENNReal.one_lt_top⟩
  exact hH_iff.trans (hI_comp.trans hlayer_iff)

/-- Boundary level-set characterization of $\partial_{z_k}\phi \in H^q(\mathbb{D}^{m+1})$ for all
$1 \le q < \infty$ (Bickel–Pascoe–Sola, *Amer. J. Math.* 144 (2022), Theorem 2.1): for any
rational inner function $\phi(z) = u\,\tilde{p}_d(z)/p(z)$ with $\mathrm{deg}_{z_j}(p) \le d_j$,
$p \neq 0$ on $\mathbb{D}^{m+1}$, and $\gcd(p, \tilde{p}_d) = 1$,
$\partial_{z_k}\phi \in H^q(\mathbb{D}^{m+1})$ if and only if
$\int_1^\infty x^{q - 2} m_m(\Omega_{k, x}(p, d))\,dx < \infty$. -/
theorem satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (hq : 1 ≤ q) :
    SatisfiesPolydiscHardyBound q (m + 1)
        (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p)) ↔
      IntegrableOn (fun x : ℝ ↦
        x ^ (q - 2) * (polydiscTorusMeasure m).real (sliceSublevelSet k d p x))
        (Set.Ioi (1 : ℝ)) volume := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · obtain ⟨hH1, hint1⟩ := levelset_hardy_char_one k hd hp_nz hrel u
    exact iff_of_true hH1 (by simpa [show (1 : ℝ) - 2 = -1 by ring] using hint1)
  · exact satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff_gt_one k hd hp_nz hrel u hgt

end LevelSetHardyQ

end Complex
