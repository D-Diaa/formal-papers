module

public import PaperLib.Geometry.RealAlgebraic.AdditiveCoordPDE

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.MvPolynomial.Jacobian
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Additive Coordinate Frobenius Integrability Theorem

This module proves the constructive real-analytic Frobenius integrability theorem for the
additive coordinate ratio PDE operator `PaperLib.RealAlgebraic.additiveRatioPDE` in dimension
$s \ge 4$: if a real multivariate polynomial $F \in \mathbb{R}[X_0, \dots, X_{s-1}]$ divides
`additiveRatioPDE i₀ i₁ i₂ i₃ F` for every quadruple of distinct coordinate indices, and a subset
$Q \subseteq \mathbb{R}^s$ locally coincides with $\{F = 0\}$ near a point $p$ where $F(p) = 0$
and every partial derivative $\partial_r F(p)$ is nonzero, then $Q$ admits a local real-analytic
additive coordinate representation
`PaperLib.Geometry.RealAlgebraic.HasAnalyticAdditiveCoordRep s Q`.

The proof is entirely constructive and elementary, combining the real-analytic implicit and
inverse function theorems, parameter-dependent interval integration for one-dimensional
antiderivatives, and coordinatewise mean-value constancy on open product boxes.

All theorems use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.RealAlgebraic.hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE`: local
  real-analytic additive coordinate representation from divisibility of `additiveRatioPDE` by $F$
  at a non-degenerate gradient point ($s \ge 4$).
- `PaperLib.RealAlgebraic.hasAnalyticAdditiveCoordRep_sumZeroHyperplane_via_frobenius`: concrete
  application to the sum-zero hyperplane
  `PaperLib.Geometry.RealAlgebraic.sumZeroHyperplane s` ($s \ge 4$).

## References

* G. Elekes and E. Szabó, *How to find groups? (And how to use them in Erdős geometry?)*,
  Combinatorica **32**(5) (2012), 537–571.
* O. E. Raz, M. Sharir, and F. de Zeeuw, *The Elekes–Szabó Theorem in Four Dimensions*,
  Israel Journal of Mathematics **227**(2) (2018), 663–690.
-/

public section

open Filter Function MeasureTheory MvPolynomial Set Topology
open scoped Interval
open PaperLib.Geometry.RealAlgebraic

namespace PaperLib.RealAlgebraic

section Helpers

private noncomputable def snocCLE (m : ℕ) :
    ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
  let toLin : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun wz ↦ Fin.snoc wz.1 wz.2
      map_add' := fun a b ↦ by
        ext j; exact Fin.lastCases (by simp) (fun i ↦ by simp) j
      map_smul' := fun c a ↦ by
        ext j; exact Fin.lastCases (by simp) (fun i ↦ by simp) j }
  let invLin : (Fin (m + 1) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ) :=
    { toFun := fun x ↦ (Fin.init x, x (Fin.last m))
      map_add' := fun a b ↦ by ext <;> simp [Fin.init]
      map_smul' := fun c a ↦ by ext <;> simp [Fin.init] }
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := toLin
      invFun := invLin
      left_inv := fun ⟨w, z⟩ ↦ by ext <;> simp [toLin, invLin]
      right_inv := fun x ↦ by
        ext j
        exact Fin.lastCases (by simp [toLin, invLin])
          (fun i ↦ by simp [toLin, invLin, Fin.init]) j }

private lemma update_mem_pi {m : ℕ} {I : Fin m → Set ℝ} {w : Fin m → ℝ}
    (hw : w ∈ Set.pi Set.univ I) {k : Fin m} {t : ℝ} (ht : t ∈ I k) :
    Function.update w k t ∈ Set.pi Set.univ I := by
  classical
  intro j _
  by_cases hj : j = k
  · subst hj; rwa [Function.update_self]
  · rw [Function.update_of_ne hj]; exact hw j (Set.mem_univ j)

private lemma analyticAt_update {m : ℕ} (w : Fin m → ℝ) (k : Fin m) (t : ℝ) :
    AnalyticAt ℝ (fun u ↦ Function.update w k u) t := by
  classical
  have heq : (fun u ↦ Function.update w k u) =
      fun u ↦ Function.update w k t + (u - t) • Pi.single (M := fun _ : Fin m ↦ ℝ) k (1 : ℝ) := by
    funext u; ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [heq]
  exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)

private lemma exists_pos_le_all {m : ℕ} [NeZero m] (f : Fin m → ℝ) (hf : ∀ r, 0 < f r) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : Fin m, c ≤ f r := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  let S := Finset.univ.image f
  refine ⟨S.min' (hne.image f), ?_, fun r ↦
    Finset.min'_le S _ (Finset.mem_image_of_mem f (Finset.mem_univ r))⟩
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem S (hne.image f))
  rw [← hr]
  exact hf r

private lemma hasDerivAt_eval_snoc_last {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ)
    (w : Fin m → ℝ) (z₀ : ℝ) :
    HasDerivAt (fun z ↦ eval (Fin.snoc w z) P)
      (eval (Fin.snoc w z₀) (pderiv (Fin.last m) P)) z₀ := by
  let x : Fin (m + 1) → ℝ := Fin.snoc w z₀
  have hline : (fun z ↦ Fin.snoc (α := fun _ ↦ ℝ) w z) =
      fun z ↦ x + (z - z₀) • Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) (1 : ℝ) := by
    funext z; ext j
    refine Fin.lastCases (by simp [x]) (fun i ↦ ?_) j
    have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
    simp [x, hne]
  let L_P : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (m + 1), eval x (pderiv j P) • ContinuousLinearMap.proj (R := ℝ) j
  have harg : HasDerivAt
      (fun z ↦ x + (z - z₀) • Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) (1 : ℝ))
      (Pi.single (Fin.last m) (1 : ℝ)) z₀ := by
    simpa using (((hasDerivAt_id z₀).sub_const z₀).smul_const
      (Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) (1 : ℝ))).const_add x
  have hfl' : HasFDerivAt (fun y ↦ eval y P) L_P
      (x + (z₀ - z₀) • Pi.single (M := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) (1 : ℝ)) := by
    simpa using MvPolynomial.hasFDerivAt_eval P x
  have hcomp := hfl'.comp_hasDerivAt z₀ harg
  have hval : L_P (Pi.single (Fin.last m) (1 : ℝ)) = eval x (pderiv (Fin.last m) P) := by
    simp [L_P, Pi.single_apply]
  rw [hval] at hcomp
  convert hcomp using 1
  funext z
  exact congrArg (fun y ↦ eval y P) (congrFun hline z)

private lemma hasDerivAt_eval_snoc_update {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ)
    (w : Fin m → ℝ) (k : Fin m) {φ : ℝ → ℝ} {d : ℝ} (hφ : HasDerivAt φ d (w k)) :
    HasDerivAt (fun t ↦ eval (Fin.snoc (Function.update w k t) (φ t)) P)
      (eval (Fin.snoc w (φ (w k))) (pderiv k.castSucc P) +
        eval (Fin.snoc w (φ (w k))) (pderiv (Fin.last m) P) * d) (w k) := by
  classical
  let x : Fin (m + 1) → ℝ := Fin.snoc w (φ (w k))
  let ek : Fin (m + 1) → ℝ := Pi.single k.castSucc (1 : ℝ)
  let el : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
  have hline : (fun t ↦ Fin.snoc (α := fun _ ↦ ℝ) (Function.update w k t) (φ t)) =
      fun t ↦ (x + (t - w k) • ek) + (φ t - φ (w k)) • el := by
    funext t; ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hne : Fin.last m ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      simp [x, ek, el, hne]
    · have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i
      by_cases hi : i = k
      · subst hi; simp [x, ek, el, hne]
      · have hik : i.castSucc ≠ k.castSucc := fun h ↦ hi (Fin.castSucc_injective m h)
        simp [x, ek, el, hne, hi, hik]
  let L_P : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (m + 1), eval x (pderiv j P) • ContinuousLinearMap.proj (R := ℝ) j
  have h1 : HasDerivAt (fun t ↦ x + (t - w k) • ek) ek (w k) := by
    simpa using (((hasDerivAt_id (w k)).sub_const (w k)).smul_const ek).const_add x
  have h2 : HasDerivAt (fun t ↦ (φ t - φ (w k)) • el) (d • el) (w k) :=
    (hφ.sub_const (φ (w k))).smul_const el
  have hfl' : HasFDerivAt (fun y ↦ eval y P) L_P
      ((x + (w k - w k) • ek) + (φ (w k) - φ (w k)) • el) := by
    simpa using MvPolynomial.hasFDerivAt_eval P x
  have hcomp := hfl'.comp_hasDerivAt (w k) (h1.add h2)
  have hval : L_P (ek + d • el) =
      eval x (pderiv k.castSucc P) + eval x (pderiv (Fin.last m) P) * d := by
    rw [map_add, map_smul]
    have hc1 : L_P ek = eval x (pderiv k.castSucc P) := by simp [L_P, ek, Pi.single_apply]
    have hc2 : L_P el = eval x (pderiv (Fin.last m) P) := by simp [L_P, el, Pi.single_apply]
    rw [hc1, hc2, smul_eq_mul, mul_comm]
  rw [hval] at hcomp
  convert hcomp using 1
  funext t
  exact congrArg (fun y ↦ eval y P) (congrFun hline t)

private lemma coord_indep_of_update {m : ℕ} {I : Fin m → Set ℝ}
    {h : (Fin m → ℝ) → ℝ} {S : Finset (Fin m)}
    (hind : ∀ k ∈ S, ∀ w ∈ Set.pi Set.univ I, ∀ t ∈ I k, h (Function.update w k t) = h w) :
    ∀ w₁ ∈ Set.pi Set.univ I, ∀ w₂ ∈ Set.pi Set.univ I,
      (∀ k : Fin m, k ∉ S → w₁ k = w₂ k) → h w₁ = h w₂ := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro w₁ _ w₂ _ heq
    rw [funext fun k ↦ heq k (Finset.notMem_empty k)]
  | @insert k S' hk ih =>
    intro w₁ hw₁ w₂ hw₂ heq
    have hind' : ∀ j ∈ S', ∀ w ∈ Set.pi Set.univ I, ∀ t ∈ I j,
        h (Function.update w j t) = h w :=
      fun j hj ↦ hind j (Finset.mem_insert_of_mem hj)
    let w' := Function.update w₁ k (w₂ k)
    have hw' : w' ∈ Set.pi Set.univ I := update_mem_pi hw₁ (hw₂ k (Set.mem_univ k))
    have hstep : h w' = h w₁ :=
      hind k (Finset.mem_insert_self k S') w₁ hw₁ (w₂ k) (hw₂ k (Set.mem_univ k))
    have hrest : h w' = h w₂ := by
      refine ih hind' w' hw' w₂ hw₂ fun j hj ↦ ?_
      dsimp only [w']
      by_cases hjk : j = k
      · subst hjk; simp
      · rw [Function.update_of_ne hjk]
        exact heq j (fun hmem ↦ (Finset.mem_insert.mp hmem).elim hjk hj)
    exact hstep.symm.trans hrest

private lemma analyticAt_intervalIntegral_of_analyticOnNhd_Ioo {a b x₀ p₀ : ℝ}
    {α : ℝ → ℝ} (hα : AnalyticOnNhd ℝ α (Ioo a b)) (hp₀ : p₀ ∈ Ioo a b) (hx₀ : x₀ ∈ Ioo a b) :
    AnalyticAt ℝ (fun x ↦ ∫ u in p₀..x, α u) x₀ := by
  let L : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ t • ContinuousLinearMap.id ℝ ℝ
  have hL_meas : AEStronglyMeasurable L (volume.restrict (Ι (0 : ℝ) 1)) :=
    (continuous_id.smul continuous_const).aestronglyMeasurable
  have hL_norm : ∀ᵐ t, t ∈ Ι (0 : ℝ) 1 → ‖L t‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1 : ‖L t‖ = |t| := by simp [L, norm_smul, Real.norm_eq_abs]
    rw [h1, abs_of_pos ht.1]
    exact ht.2
  have hint_an : AnalyticAt ℝ (fun x ↦ ∫ t in (0 : ℝ)..1, α (x₀ + L t (x - x₀))) x₀ :=
    (hα x₀ hx₀).intervalIntegral_comp hL_meas hL_norm
  have hmul_an : AnalyticAt ℝ
      (fun x ↦ (∫ u in p₀..x₀, α u) + (x - x₀) * ∫ t in (0 : ℝ)..1, α (x₀ + L t (x - x₀))) x₀ :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hint_an)
  refine hmul_an.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx₀] with x hx
  have hint1 : IntervalIntegrable α volume p₀ x₀ :=
    (hα.continuousOn.mono (ordConnected_Ioo.uIcc_subset hp₀ hx₀)).intervalIntegrable
  have hint2 : IntervalIntegrable α volume x₀ x :=
    (hα.continuousOn.mono (ordConnected_Ioo.uIcc_subset hx₀ hx)).intervalIntegrable
  have hsub_eq : (x - x₀) * ∫ t in (0 : ℝ)..1, α (x₀ + L t (x - x₀)) = ∫ u in x₀..x, α u := by
    by_cases hxx₀ : x = x₀
    · subst hxx₀; simp
    · have hcomp : ∫ t in (0 : ℝ)..1, α ((x - x₀) * t + x₀) =
          (x - x₀)⁻¹ * ∫ u in x₀..x, α u := by
        simpa [smul_eq_mul] using
          intervalIntegral.integral_comp_mul_add α (sub_ne_zero.mpr hxx₀) x₀ (a := (0 : ℝ)) (b := 1)
      have harg : (fun t : ℝ ↦ α (x₀ + L t (x - x₀))) = fun t ↦ α ((x - x₀) * t + x₀) := by
        funext t
        simp only [L, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        ring_nf
      rw [harg, hcomp, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hxx₀), one_mul]
  rw [hsub_eq, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]

private lemma openPartialHomeomorph_isOpen_image_target {Θ : OpenPartialHomeomorph ℝ ℝ}
    {V : Set ℝ} (hV_open : IsOpen V) (hV_sub : V ⊆ Θ.target) :
    IsOpen (Θ.symm '' V) := by
  have heq : Θ.symm '' V = Θ.source ∩ Θ ⁻¹' V := by
    ext u
    refine ⟨?_, fun ⟨hu_src, hu_V⟩ ↦ ⟨Θ u, hu_V, Θ.left_inv hu_src⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨Θ.map_target (hV_sub hv), by simpa [Θ.right_inv (hV_sub hv)] using hv⟩
  rw [heq]
  exact Θ.continuousOn.isOpen_inter_preimage Θ.open_source hV_open

private lemma openPartialHomeomorph_isOpen_image_source {Θ : OpenPartialHomeomorph ℝ ℝ}
    {V : Set ℝ} (hV_open : IsOpen V) (hV_sub : V ⊆ Θ.source) :
    IsOpen (Θ '' V) := by
  have heq : Θ '' V = Θ.target ∩ Θ.symm ⁻¹' V := by
    ext u
    refine ⟨?_, fun ⟨hu_tgt, hu_V⟩ ↦ ⟨Θ.symm u, hu_V, Θ.right_inv hu_tgt⟩⟩
    rintro ⟨v, hv, rfl⟩
    exact ⟨Θ.map_source (hV_sub hv), by simpa [Θ.left_inv (hV_sub hv)] using hv⟩
  rw [heq]
  exact Θ.continuousOn_symm.isOpen_inter_preimage Θ.open_target hV_open

private lemma openPartialHomeomorph_bijOn_invOn_of_subset_target {Θ : OpenPartialHomeomorph ℝ ℝ}
    {V : Set ℝ} (hV_sub : V ⊆ Θ.target) :
    Set.BijOn Θ (Θ.symm '' V) V ∧ Set.InvOn Θ.symm Θ (Θ.symm '' V) V := by
  have hmaps : Set.MapsTo Θ (Θ.symm '' V) V := by
    rintro _ ⟨v, hv, rfl⟩; simpa [Θ.right_inv (hV_sub hv)] using hv
  have hlinv : Set.LeftInvOn Θ.symm Θ (Θ.symm '' V) := by
    rintro _ ⟨v, hv, rfl⟩; exact Θ.left_inv (Θ.map_target (hV_sub hv))
  have hrinv : Set.RightInvOn Θ.symm Θ V := fun v hv ↦ Θ.right_inv (hV_sub hv)
  exact ⟨⟨hmaps, hlinv.injOn, fun v hv ↦ ⟨Θ.symm v, ⟨v, hv, rfl⟩, hrinv hv⟩⟩, hlinv, hrinv⟩

private lemma openPartialHomeomorph_bijOn_invOn_of_subset_source {Θ : OpenPartialHomeomorph ℝ ℝ}
    {V : Set ℝ} (hV_sub : V ⊆ Θ.source) :
    Set.BijOn Θ.symm (Θ '' V) V ∧ Set.InvOn Θ Θ.symm (Θ '' V) V := by
  have hmaps : Set.MapsTo Θ.symm (Θ '' V) V := by
    rintro _ ⟨v, hv, rfl⟩; simpa [Θ.left_inv (hV_sub hv)] using hv
  have hlinv : Set.LeftInvOn Θ Θ.symm (Θ '' V) := by
    rintro _ ⟨v, hv, rfl⟩; exact Θ.right_inv (Θ.map_source (hV_sub hv))
  have hrinv : Set.RightInvOn Θ Θ.symm V := fun v hv ↦ Θ.left_inv (hV_sub hv)
  exact ⟨⟨hmaps, hlinv.injOn, fun v hv ↦ ⟨Θ v, ⟨v, hv, rfl⟩, hrinv hv⟩⟩, hlinv, hrinv⟩

private lemma hasDerivAt_symm_of_openPartialHomeomorph {Θ : OpenPartialHomeomorph ℝ ℝ}
    {f : ℝ → ℝ} (hΘ : ⇑Θ = f) (hsymm_an : AnalyticOnNhd ℝ Θ.symm Θ.target)
    {v d : ℝ} (hv : v ∈ Θ.target) (hd : HasDerivAt f d (Θ.symm v)) (hd_ne : d ≠ 0) :
    HasDerivAt Θ.symm d⁻¹ v := by
  have hdiff : DifferentiableAt ℝ Θ.symm v := (hsymm_an v hv).differentiableAt
  have hcomp : HasDerivAt (f ∘ Θ.symm) (d * deriv Θ.symm v) v := hd.comp v hdiff.hasDerivAt
  have hev : (f ∘ Θ.symm) =ᶠ[𝓝 v] id := by
    filter_upwards [Θ.open_target.mem_nhds hv] with y hy
    change f (Θ.symm y) = y
    rw [← hΘ]; exact Θ.right_inv hy
  have hmul : d * deriv Θ.symm v = 1 :=
    hcomp.unique ((hasDerivAt_id v).congr_of_eventuallyEq hev)
  have heq : deriv Θ.symm v = d⁻¹ := by
    rw [← one_div, eq_div_iff hd_ne]; linarith
  rw [← heq]
  exact hdiff.hasDerivAt

private lemma exists_implicit_box {m : ℕ} {F : MvPolynomial (Fin (m + 1)) ℝ}
    {p : Fin (m + 1) → ℝ} (hpF : eval p F = 0)
    (hp_grad : ∀ r : Fin (m + 1), eval p (pderiv r F) ≠ 0)
    {W : Fin (m + 1) → Set ℝ} (hW : ∀ r : Fin (m + 1), IsOpen (W r) ∧ p r ∈ W r) :
    ∃ (g : (Fin m → ℝ) → ℝ) (δ₁ δ₂ : ℝ),
      0 < δ₁ ∧ 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧
      g (Fin.init p) = p (Fin.last m) ∧
      AnalyticOnNhd ℝ g
        (Set.pi Set.univ fun r : Fin m ↦ Ioo (Fin.init p r - δ₂) (Fin.init p r + δ₂)) ∧
      (∀ w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (Fin.init p r - δ₂) (Fin.init p r + δ₂)),
        g w ∈ Ioo (p (Fin.last m) - δ₁) (p (Fin.last m) + δ₁)) ∧
      (∀ w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (Fin.init p r - δ₁) (Fin.init p r + δ₁)),
        ∀ z ∈ Ioo (p (Fin.last m) - δ₁) (p (Fin.last m) + δ₁),
          Fin.snoc w z ∈ Set.pi Set.univ W ∧
          (eval (Fin.snoc w z) F = 0 ↔ g w = z) ∧
          ∀ r : Fin (m + 1), eval (Fin.snoc w z) (pderiv r F) ≠ 0) := by
  let p' : Fin m → ℝ := Fin.init p
  let p_last : ℝ := p (Fin.last m)
  have hsnoc_p : snocCLE m (p', p_last) = p := Fin.snoc_init_self p
  let f : (Fin m → ℝ) × ℝ → ℝ := fun wz ↦ eval (snocCLE m wz) F
  have hf_an : AnalyticAt ℝ f (p', p_last) :=
    (AnalyticOnNhd.eval_mvPolynomial F (snocCLE m (p', p_last)) (Set.mem_univ _)).comp
      ((snocCLE m).toContinuousLinearMap.analyticAt (p', p_last))
  have hf0 : f (p', p_last) = 0 := by simp only [f, hsnoc_p, hpF]
  have hdz : HasDerivAt (fun z ↦ f (p', z)) (eval p (pderiv (Fin.last m) F)) p_last := by
    have h := hasDerivAt_eval_snoc_last F p' p_last
    rwa [Fin.snoc_init_self p] at h
  have hdz_ne : deriv (fun z ↦ f (p', z)) p_last ≠ 0 := by
    rw [hdz.deriv]; exact hp_grad (Fin.last m)
  obtain ⟨g, hg_an, hg_p', _, hg_iff⟩ :=
    hf_an.exists_analyticAt_eventually_eq_zero_iff hf0 hdz_ne
  have hW_open : IsOpen (Set.pi Set.univ W) := isOpen_set_pi Set.finite_univ fun r _ ↦ (hW r).1
  have hW_nhds : Set.pi Set.univ W ∈ 𝓝 (snocCLE m (p', p_last)) := by
    rw [hsnoc_p]; exact hW_open.mem_nhds fun r _ ↦ (hW r).2
  have hsnoc_W : ∀ᶠ wz : (Fin m → ℝ) × ℝ in 𝓝 (p', p_last),
      snocCLE m wz ∈ Set.pi Set.univ W :=
    (snocCLE m).continuous.continuousAt.eventually hW_nhds
  have hgrad_ev : ∀ r : Fin (m + 1), ∀ᶠ wz : (Fin m → ℝ) × ℝ in 𝓝 (p', p_last),
      eval (snocCLE m wz) (pderiv r F) ≠ 0 := fun r ↦
    (((AnalyticOnNhd.eval_mvPolynomial (pderiv r F) _ (Set.mem_univ _)).comp
      ((snocCLE m).toContinuousLinearMap.analyticAt (p', p_last))).continuousAt).eventually_ne
      (by simpa [hsnoc_p] using hp_grad r)
  have hall_wz : ∀ᶠ wz : (Fin m → ℝ) × ℝ in 𝓝 (p', p_last),
      snocCLE m wz ∈ Set.pi Set.univ W ∧
      (eval (snocCLE m wz) F = 0 ↔ g wz.1 = wz.2) ∧
      ∀ r : Fin (m + 1), eval (snocCLE m wz) (pderiv r F) ≠ 0 := by
    filter_upwards [hsnoc_W, hg_iff, Filter.eventually_all.mpr hgrad_ev] with wz h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.eventually_nhds_iff.mp hall_wz
  have hg_ev_mem : ∀ᶠ w in 𝓝 p', g w ∈ Ioo (p_last - δ₁) (p_last + δ₁) :=
    hg_an.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      rw [hg_p']; exact ⟨by linarith, by linarith⟩))
  obtain ⟨δ₂', hδ₂'_pos, hδ₂'_ball⟩ :=
    Metric.eventually_nhds_iff.mp (hg_an.eventually_analyticAt.and hg_ev_mem)
  let δ₂ : ℝ := min δ₁ δ₂'
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos hδ₂'_pos
  have hball_of_pi : ∀ {δ : ℝ} (hδ : 0 < δ) {w : Fin m → ℝ},
      w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (p' r - δ) (p' r + δ)) → dist w p' < δ := by
    intro δ hδ w hw
    rw [dist_pi_lt_iff hδ]
    intro r
    have hr := hw r (Set.mem_univ r)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨g, δ₁, δ₂, hδ₁_pos, hδ₂_pos, min_le_left _ _, hg_p', ?_, ?_, ?_⟩
  · intro w hw
    exact (hδ₂'_ball ((hball_of_pi hδ₂_pos hw).trans_le (min_le_right _ _))).1
  · intro w hw
    exact (hδ₂'_ball ((hball_of_pi hδ₂_pos hw).trans_le (min_le_right _ _))).2
  · intro w hw z hz
    have hdw : dist w p' < δ₁ := hball_of_pi hδ₁_pos hw
    have hdz' : dist z p_last < δ₁ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
    exact hδ₁_ball (show dist (w, z) (p', p_last) < δ₁ from max_lt hdw hdz')

/-- From divisibility `F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F` on an open product box `B'` around `p'`,
extract one-variable real-analytic nowhere-zero scaling functions `α : Fin m → ℝ → ℝ` satisfying
`gDeriv r w * α 0 (w 0) = gDeriv 0 w * α r (w r)` on `B'`. -/
private lemma exists_analytic_scaling_of_dvd_additiveRatioPDE
    {m : ℕ} (hm : 3 ≤ m) {F : MvPolynomial (Fin (m + 1)) ℝ}
    (hdvd : ∀ i₀ i₁ i₂ i₃ : Fin (m + 1),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)
    {p' : Fin m → ℝ} {δ₂ : ℝ} (hδ₂_pos : 0 < δ₂) {g : (Fin m → ℝ) → ℝ}
    (hg_an : AnalyticOnNhd ℝ g (Set.pi Set.univ fun r : Fin m ↦ Ioo (p' r - δ₂) (p' r + δ₂)))
    (hg_eval_zero : ∀ w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (p' r - δ₂) (p' r + δ₂)),
      eval (Fin.snoc w (g w)) F = 0)
    (hg_grad_ne : ∀ w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (p' r - δ₂) (p' r + δ₂)),
      ∀ r : Fin (m + 1), eval (Fin.snoc w (g w)) (pderiv r F) ≠ 0) :
    let I : Fin m → Set ℝ := fun r ↦ Ioo (p' r - δ₂) (p' r + δ₂)
    let B' : Set (Fin m → ℝ) := Set.pi Set.univ I
    let gDeriv : Fin m → (Fin m → ℝ) → ℝ := fun r w ↦
      -(eval (Fin.snoc w (g w)) (pderiv r.castSucc F)) /
        eval (Fin.snoc w (g w)) (pderiv (Fin.last m) F)
    (∀ w ∈ B', ∀ k : Fin m, HasDerivAt (fun t ↦ g (Function.update w k t)) (gDeriv k w) (w k)) ∧
    ∃ α : Fin m → ℝ → ℝ,
      (∀ r : Fin m, α r (p' r) = gDeriv r p') ∧
      (∀ r : Fin m, ∀ t ∈ I r, α r t ≠ 0) ∧
      (∀ r : Fin m, AnalyticOnNhd ℝ (α r) (I r)) ∧
      (∀ r : Fin m, ∀ w ∈ B',
        gDeriv r w * α ⟨0, by omega⟩ (w ⟨0, by omega⟩) =
          gDeriv ⟨0, by omega⟩ w * α r (w r)) := by
  classical
  intro I B' gDeriv
  have hp'_I : ∀ r : Fin m, p' r ∈ I r := fun r ↦ ⟨by linarith, by linarith⟩
  have hp'_B' : p' ∈ B' := fun r _ ↦ hp'_I r
  have hgDeriv_ne : ∀ r : Fin m, ∀ w ∈ B', gDeriv r w ≠ 0 := fun r w hw ↦
    div_ne_zero (neg_ne_zero.mpr (hg_grad_ne w hw r.castSucc)) (hg_grad_ne w hw (Fin.last m))
  have hg_update_hd : ∀ w ∈ B', ∀ k : Fin m,
      HasDerivAt (fun t ↦ g (Function.update w k t)) (gDeriv k w) (w k) := by
    intro w hw k
    have hφ_diff : DifferentiableAt ℝ (fun t ↦ g (Function.update w k t)) (w k) :=
      ((hg_an w hw).comp_of_eq (analyticAt_update w k (w k)) (by simp)).differentiableAt
    have hF_hd := hasDerivAt_eval_snoc_update F w k hφ_diff.hasDerivAt
    have hF_ev : (fun t ↦ eval (Fin.snoc (Function.update w k t)
        (g (Function.update w k t))) F) =ᶠ[𝓝 (w k)] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hw k (Set.mem_univ k))] with t ht
      exact hg_eval_zero _ (update_mem_pi hw ht)
    have hsum0 : eval (Fin.snoc w (g w)) (pderiv k.castSucc F) +
        eval (Fin.snoc w (g w)) (pderiv (Fin.last m) F) *
          deriv (fun t ↦ g (Function.update w k t)) (w k) = 0 := by
      simpa using hF_hd.unique ((hasDerivAt_const (w k) (0 : ℝ)).congr_of_eventuallyEq hF_ev)
    have hd_eq : deriv (fun t ↦ g (Function.update w k t)) (w k) = gDeriv k w := by
      rw [eq_div_iff (hg_grad_ne w hw (Fin.last m))]; linarith
    rw [← hd_eq]
    exact hφ_diff.hasDerivAt
  let ratio : Fin m → Fin m → (Fin m → ℝ) → ℝ := fun i j w ↦
    eval (Fin.snoc w (g w)) (pderiv i.castSucc F) /
      eval (Fin.snoc w (g w)) (pderiv j.castSucc F)
  have hratio_eq_gDeriv : ∀ i j : Fin m, ∀ w ∈ B',
      ratio i j w = gDeriv i w / gDeriv j w := by
    intro i j w hw
    dsimp only [ratio, gDeriv]
    have hfl := hg_grad_ne w hw (Fin.last m)
    have hfj := hg_grad_ne w hw j.castSucc
    field_simp
  have hratio_an : ∀ i j : Fin m, AnalyticOnNhd ℝ (ratio i j) B' := by
    intro i j w hw
    have hsnoc_an : AnalyticAt ℝ (fun u : Fin m → ℝ ↦ snocCLE m (u, g u)) w :=
      ((snocCLE m).toContinuousLinearMap.analyticAt (w, g w)).comp_of_eq
        (analyticAt_id.prod (hg_an w hw)) rfl
    have hnum : AnalyticAt ℝ (fun u ↦ eval (snocCLE m (u, g u)) (pderiv i.castSucc F)) w :=
      (AnalyticOnNhd.eval_mvPolynomial (pderiv i.castSucc F) _ (Set.mem_univ _)).comp hsnoc_an
    have hden : AnalyticAt ℝ (fun u ↦ eval (snocCLE m (u, g u)) (pderiv j.castSucc F)) w :=
      (AnalyticOnNhd.eval_mvPolynomial (pderiv j.castSucc F) _ (Set.mem_univ _)).comp hsnoc_an
    exact hnum.div hden (hg_grad_ne w hw j.castSucc)
  have hratio_indep_coord : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
      ∀ w ∈ B', ∀ t ∈ I k, ratio i j (Function.update w k t) = ratio i j w := by
    intro i j k hij hik hjk w hw t ht
    have hderiv0 : ∀ s ∈ I k, deriv (fun u ↦ ratio i j (Function.update w k u)) s = 0 := by
      intro s hs
      let ws := Function.update w k s
      have hws : ws ∈ B' := update_mem_pi hw hs
      have hws_k : ws k = s := Function.update_self k s w
      have hupd_eq : ∀ u, Function.update ws k u = Function.update w k u := fun u ↦ by
        ext r; by_cases hr : r = k <;> simp [ws, hr]
      have hnum_hd : HasDerivAt
          (fun u ↦ eval (Fin.snoc (Function.update w k u) (g (Function.update w k u)))
            (pderiv i.castSucc F))
          (eval (Fin.snoc ws (g ws)) (pderiv k.castSucc (pderiv i.castSucc F)) +
            eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) (pderiv i.castSucc F)) * gDeriv k ws)
          s := by
        have h := hasDerivAt_eval_snoc_update (pderiv i.castSucc F) ws k (hg_update_hd ws hws k)
        rw [Function.update_eq_self, hws_k] at h
        simpa only [hupd_eq] using h
      have hden_hd : HasDerivAt
          (fun u ↦ eval (Fin.snoc (Function.update w k u) (g (Function.update w k u)))
            (pderiv j.castSucc F))
          (eval (Fin.snoc ws (g ws)) (pderiv k.castSucc (pderiv j.castSucc F)) +
            eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) (pderiv j.castSucc F)) * gDeriv k ws)
          s := by
        have h := hasDerivAt_eval_snoc_update (pderiv j.castSucc F) ws k (hg_update_hd ws hws k)
        rw [Function.update_eq_self, hws_k] at h
        simpa only [hupd_eq] using h
      have hdiv_hd : HasDerivAt (fun u ↦ ratio i j (Function.update w k u)) _ s :=
        hnum_hd.div hden_hd (hg_grad_ne ws hws j.castSucc)
      rw [hdiv_hd.deriv]
      obtain ⟨H, hH⟩ := hdvd i.castSucc j.castSucc k.castSucc (Fin.last m)
        (fun h ↦ hij (Fin.castSucc_injective m h)) (fun h ↦ hik (Fin.castSucc_injective m h))
        (Fin.castSucc_ne_last i) (fun h ↦ hjk (Fin.castSucc_injective m h))
        (Fin.castSucc_ne_last j) (Fin.castSucc_ne_last k)
      have hpde0 : eval (Fin.snoc ws (g ws))
          (additiveRatioPDE i.castSucc j.castSucc k.castSucc (Fin.last m) F) = 0 := by
        rw [hH, map_mul, hg_eval_zero ws hws, zero_mul]
      have hfl := hg_grad_ne ws hws (Fin.last m)
      rw [additiveRatioPDE_def] at hpde0
      simp only [map_sub, map_mul] at hpde0
      dsimp only [gDeriv]
      have hnum0 :
          (eval (Fin.snoc ws (g ws)) (pderiv k.castSucc (pderiv i.castSucc F)) +
            eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) (pderiv i.castSucc F)) *
              (-eval (Fin.snoc ws (g ws)) (pderiv k.castSucc F) /
                eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) F))) *
            eval (Fin.snoc ws (g ws)) (pderiv j.castSucc F) -
          eval (Fin.snoc ws (g ws)) (pderiv i.castSucc F) *
            (eval (Fin.snoc ws (g ws)) (pderiv k.castSucc (pderiv j.castSucc F)) +
              eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) (pderiv j.castSucc F)) *
                (-eval (Fin.snoc ws (g ws)) (pderiv k.castSucc F) /
                  eval (Fin.snoc ws (g ws)) (pderiv (Fin.last m) F))) = 0 := by
        field_simp [hfl]
        linear_combination hpde0
      rw [hnum0, zero_div]
    have hdiff : DifferentiableOn ℝ (fun u ↦ ratio i j (Function.update w k u)) (I k) := by
      intro s hs
      exact ((hratio_an i j _ (update_mem_pi hw hs)).comp_of_eq
        (analyticAt_update w k s) rfl).differentiableAt.differentiableWithinAt
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
      (fun s hs ↦ hderiv0 s hs) ht (hw k (Set.mem_univ k))
    simpa using hconst
  have hratio_eq_of_eq_pair : ∀ i j : Fin m, i ≠ j → ∀ w₁ ∈ B', ∀ w₂ ∈ B',
      w₁ i = w₂ i → w₁ j = w₂ j → ratio i j w₁ = ratio i j w₂ := by
    intro i j hij w₁ hw₁ w₂ hw₂ hi hj
    refine coord_indep_of_update (S := (Finset.univ.erase i).erase j) ?_ w₁ hw₁ w₂ hw₂ ?_
    · intro k hk w hw t ht
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact hratio_indep_coord i j k hij hki.symm hkj.symm w hw t ht
    · intro k hk
      by_cases hkj : k = j
      · exact hkj ▸ hj
      · by_cases hki : k = i
        · exact hki ▸ hi
        · exact absurd
            (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩) hk
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  let α : Fin m → ℝ → ℝ := fun r t ↦
    if r = i0 then ratio i0 i1 (Function.update p' i0 t) * gDeriv i1 p'
    else ratio r i0 (Function.update p' r t) * gDeriv i0 p'
  refine ⟨hg_update_hd, α, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp only [α]
    split_ifs with hr
    · subst hr
      simp only [Function.update_eq_self, hratio_eq_gDeriv i0 i1 p' hp'_B']
      exact div_mul_cancel₀ _ (hgDeriv_ne i1 p' hp'_B')
    · simp only [Function.update_eq_self, hratio_eq_gDeriv r i0 p' hp'_B']
      exact div_mul_cancel₀ _ (hgDeriv_ne i0 p' hp'_B')
  · intro r t ht
    have hpt : Function.update p' r t ∈ B' := update_mem_pi hp'_B' ht
    dsimp only [α]
    split_ifs with hr
    · subst hr
      rw [hratio_eq_gDeriv i0 i1 _ hpt]
      exact mul_ne_zero (div_ne_zero (hgDeriv_ne i0 _ hpt) (hgDeriv_ne i1 _ hpt))
        (hgDeriv_ne i1 p' hp'_B')
    · rw [hratio_eq_gDeriv r i0 _ hpt]
      exact mul_ne_zero (div_ne_zero (hgDeriv_ne r _ hpt) (hgDeriv_ne i0 _ hpt))
        (hgDeriv_ne i0 p' hp'_B')
  · intro r t ht
    have hpt : Function.update p' r t ∈ B' := update_mem_pi hp'_B' ht
    dsimp only [α]
    split_ifs with hr
    · subst hr
      exact ((hratio_an i0 i1 _ hpt).comp_of_eq
        (analyticAt_update p' i0 t) rfl).mul analyticAt_const
    · exact ((hratio_an r i0 _ hpt).comp_of_eq
        (analyticAt_update p' r t) rfl).mul analyticAt_const
  · have hα0_alt : ∀ t ∈ I i0, ∀ k : Fin m, k ≠ i0 →
        ratio i0 k (Function.update p' i0 t) * gDeriv k p' = α i0 t := by
      intro t ht k hk
      simp only [α, ite_true]
      by_cases hk1 : k = i1
      · subst hk1; rfl
      · let u := Function.update p' i0 t
        have hu : u ∈ B' := update_mem_pi hp'_B' ht
        have h1k_eq : ratio i1 k u = ratio i1 k p' :=
          hratio_eq_of_eq_pair i1 k (Ne.symm hk1) u hu p' hp'_B'
            (Function.update_of_ne h01.symm t p') (Function.update_of_ne hk t p')
        have hmul_ratio : ratio i0 k u = ratio i0 i1 u * ratio i1 k u := by
          rw [hratio_eq_gDeriv i0 k u hu, hratio_eq_gDeriv i0 i1 u hu, hratio_eq_gDeriv i1 k u hu]
          have h1 := hgDeriv_ne i1 u hu; have hk' := hgDeriv_ne k u hu; field_simp
        rw [hmul_ratio, h1k_eq, hratio_eq_gDeriv i1 k p' hp'_B']
        have hkp' := hgDeriv_ne k p' hp'_B'
        dsimp only [u]; field_simp
    intro r w hw
    by_cases hr : r = i0
    · subst hr; ring
    · let k : Fin m := if r = i1 then i2 else i1
      have hk0 : k ≠ i0 := by dsimp only [k]; split_ifs <;> [exact h02.symm; exact h01.symm]
      have hkr : k ≠ r := by
        dsimp only [k]; split_ifs with h
        · subst h; exact h12.symm
        · exact Ne.symm h
      let u0 : Fin m → ℝ := Function.update p' i0 (w i0)
      let ur : Fin m → ℝ := Function.update p' r (w r)
      let u₁ : Fin m → ℝ := Function.update u0 r (w r)
      have hu0 : u0 ∈ B' := update_mem_pi hp'_B' (hw i0 (Set.mem_univ i0))
      have hur : ur ∈ B' := update_mem_pi hp'_B' (hw r (Set.mem_univ r))
      have hu₁ : u₁ ∈ B' := update_mem_pi hu0 (hw r (Set.mem_univ r))
      have h1 : ratio r i0 w = ratio r i0 u₁ :=
        hratio_eq_of_eq_pair r i0 hr w hw u₁ hu₁
          (by simp [u₁]) (by simp [u₁, u0, Ne.symm hr])
      have h2 : ratio r i0 u₁ = ratio r k u₁ * ratio k i0 u₁ := by
        rw [hratio_eq_gDeriv r i0 u₁ hu₁, hratio_eq_gDeriv r k u₁ hu₁,
          hratio_eq_gDeriv k i0 u₁ hu₁]
        have hku₁ := hgDeriv_ne k u₁ hu₁; have h0u₁ := hgDeriv_ne i0 u₁ hu₁; field_simp
      have h3 : ratio r k u₁ = ratio r k ur :=
        hratio_eq_of_eq_pair r k (Ne.symm hkr) u₁ hu₁ ur hur
          (by simp [u₁, ur]) (by simp [u₁, u0, ur, hkr, hk0])
      have h4 : ratio r k ur = ratio r i0 ur * ratio i0 k ur := by
        rw [hratio_eq_gDeriv r k ur hur, hratio_eq_gDeriv r i0 ur hur,
          hratio_eq_gDeriv i0 k ur hur]
        have h0ur := hgDeriv_ne i0 ur hur; have hkur := hgDeriv_ne k ur hur; field_simp
      have h5 : ratio i0 k ur = gDeriv i0 p' / gDeriv k p' :=
        (hratio_eq_of_eq_pair i0 k hk0.symm ur hur p' hp'_B'
          (Function.update_of_ne (Ne.symm hr) (w r) p')
          (Function.update_of_ne hkr (w r) p')).trans (hratio_eq_gDeriv i0 k p' hp'_B')
      have h6 : ratio k i0 u₁ = ratio k i0 u0 :=
        hratio_eq_of_eq_pair k i0 hk0 u₁ hu₁ u0 hu0
          (by simp [u₁, u0, hkr, hk0]) (by simp [u₁, u0, Ne.symm hr])
      have h7 : ratio k i0 u0 * ratio i0 k u0 = 1 := by
        rw [hratio_eq_gDeriv k i0 u0 hu0, hratio_eq_gDeriv i0 k u0 hu0]
        have hku0 := hgDeriv_ne k u0 hu0; have h0u0 := hgDeriv_ne i0 u0 hu0; field_simp
      have h8 : ratio i0 k u0 * gDeriv k p' = α i0 (w i0) :=
        hα0_alt (w i0) (hw i0 (Set.mem_univ i0)) k hk0
      have hαr_eq : α r (w r) = ratio r i0 ur * gDeriv i0 p' := by
        simp only [α, hr, ite_false]; rfl
      have hgk := hgDeriv_ne k p' hp'_B'
      have hrat_eq : ratio r i0 w * α i0 (w i0) = α r (w r) := by
        rw [h1, h2, h3, h4, h5, h6, hαr_eq, ← h8]
        calc (ratio r i0 ur * (gDeriv i0 p' / gDeriv k p')) * ratio k i0 u0 *
              (ratio i0 k u0 * gDeriv k p')
            = ratio r i0 ur * gDeriv i0 p' * (ratio k i0 u0 * ratio i0 k u0) *
                (gDeriv k p' / gDeriv k p') := by ring
          _ = ratio r i0 ur * gDeriv i0 p' := by rw [h7, div_self hgk]; ring
      rw [hratio_eq_gDeriv r i0 w hw] at hrat_eq
      have hg0w := hgDeriv_ne i0 w hw
      calc gDeriv r w * α i0 (w i0)
          = (gDeriv r w / gDeriv i0 w * α i0 (w i0)) * gDeriv i0 w := by field_simp [hg0w]
        _ = gDeriv i0 w * α r (w r) := by rw [hrat_eq]; ring

private lemma hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE_succ
    {m : ℕ} (hm : 3 ≤ m) {Q : Set (Fin (m + 1) → ℝ)}
    {F : MvPolynomial (Fin (m + 1)) ℝ}
    (hdvd : ∀ i₀ i₁ i₂ i₃ : Fin (m + 1),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)
    {p : Fin (m + 1) → ℝ} (hpF : eval p F = 0)
    (hp_grad : ∀ r : Fin (m + 1), eval p (pderiv r F) ≠ 0)
    {W : Fin (m + 1) → Set ℝ} (hW : ∀ r : Fin (m + 1), IsOpen (W r) ∧ p r ∈ W r)
    (hQW : Set.pi Set.univ W ∩ Q = Set.pi Set.univ W ∩ {x | eval x F = 0}) :
    HasAnalyticAdditiveCoordRep (m + 1) Q := by
  classical
  have : NeZero m := ⟨by omega⟩
  let p' : Fin m → ℝ := Fin.init p
  let p_last : ℝ := p (Fin.last m)
  obtain ⟨g, δ₁, δ₂, hδ₁_pos, hδ₂_pos, hδ₂_le, hg_p', hg_an, hg_maps, hbox⟩ :=
    exists_implicit_box hpF hp_grad hW
  let I : Fin m → Set ℝ := fun r ↦ Ioo (p' r - δ₂) (p' r + δ₂)
  let B' : Set (Fin m → ℝ) := Set.pi Set.univ I
  let I_last : Set ℝ := Ioo (p_last - δ₁) (p_last + δ₁)
  have hp'_I : ∀ r : Fin m, p' r ∈ I r := fun r ↦ ⟨by linarith, by linarith⟩
  have hp'_B' : p' ∈ B' := fun r _ ↦ hp'_I r
  have hB'_sub1 : ∀ w ∈ B',
      w ∈ Set.pi Set.univ (fun r : Fin m ↦ Ioo (p' r - δ₁) (p' r + δ₁)) := fun w hw r _ ↦
    ⟨by linarith [(hw r (Set.mem_univ r)).1], by linarith [(hw r (Set.mem_univ r)).2]⟩
  have hg_eval_zero : ∀ w ∈ B', eval (Fin.snoc w (g w)) F = 0 := fun w hw ↦
    ((hbox w (hB'_sub1 w hw) (g w) (hg_maps w hw)).2.1).mpr rfl
  have hg_grad_ne : ∀ w ∈ B', ∀ r : Fin (m + 1), eval (Fin.snoc w (g w)) (pderiv r F) ≠ 0 :=
    fun w hw r ↦ (hbox w (hB'_sub1 w hw) (g w) (hg_maps w hw)).2.2 r
  let gDeriv : Fin m → (Fin m → ℝ) → ℝ := fun r w ↦
    -(eval (Fin.snoc w (g w)) (pderiv r.castSucc F)) /
      eval (Fin.snoc w (g w)) (pderiv (Fin.last m) F)
  have hgDeriv_ne : ∀ r : Fin m, ∀ w ∈ B', gDeriv r w ≠ 0 := fun r w hw ↦
    div_ne_zero (neg_ne_zero.mpr (hg_grad_ne w hw r.castSucc)) (hg_grad_ne w hw (Fin.last m))
  obtain ⟨hg_update_hd, α, hα_at_p', hα_ne, hα_an, hprop⟩ :=
    exists_analytic_scaling_of_dvd_additiveRatioPDE hm hdvd hδ₂_pos hg_an hg_eval_zero hg_grad_ne
  let i0 : Fin m := ⟨0, by omega⟩
  -- Integrate `α r` to obtain one-variable real-analytic coordinate charts `π_init r`
  let π_init : Fin m → ℝ → ℝ := fun r t ↦ ∫ u in (p' r)..t, α r u
  have hπ_init_zero : ∀ r : Fin m, π_init r (p' r) = 0 := fun _ ↦ intervalIntegral.integral_same
  have hπ_init_an : ∀ r : Fin m, AnalyticOnNhd ℝ (π_init r) (I r) := fun r t ht ↦
    analyticAt_intervalIntegral_of_analyticOnNhd_Ioo (hα_an r) (hp'_I r) ht
  have hπ_init_hd : ∀ r : Fin m, ∀ t ∈ I r, HasDerivAt (π_init r) (α r t) t := by
    intro r t ht
    have hint : IntervalIntegrable (α r) volume (p' r) t :=
      ((hα_an r).continuousOn.mono (ordConnected_Ioo.uIcc_subset (hp'_I r) ht)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter (α r) (𝓝 t) volume :=
      (hα_an r).continuousOn.stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas (hα_an r t ht).continuousAt
  -- Local real-analytic inverses `Θ r` of `π_init r` near `p' r`
  have hex_Θ : ∀ r : Fin m, ∃ Θ : OpenPartialHomeomorph ℝ ℝ,
      ⇑Θ = π_init r ∧ p' r ∈ Θ.source ∧ Θ.source ⊆ I r ∧
      AnalyticOnNhd ℝ (π_init r) Θ.source ∧ AnalyticOnNhd ℝ Θ.symm Θ.target := by
    intro r
    let Lr : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (α r (p' r)) (hα_ne r (p' r) (hp'_I r)))
    have hLr : fderiv ℝ (π_init r) (p' r) = Lr := by
      ext; simp [Lr, (hπ_init_hd r (p' r) (hp'_I r)).deriv]
    exact (hπ_init_an r (p' r) (hp'_I r)).exists_openPartialHomeomorph hLr
      (isOpen_Ioo.mem_nhds (hp'_I r))
  choose Θ hΘ_coe hΘ_src hΘ_sub hΘ_an hΘ_symm_an using hex_Θ
  let ψ_init : Fin m → ℝ → ℝ := fun r ↦ (Θ r).symm
  have h0_tgt : ∀ r : Fin m, (0 : ℝ) ∈ (Θ r).target := by
    intro r
    have hval : (Θ r) (p' r) = 0 := by rw [hΘ_coe r]; exact hπ_init_zero r
    rw [← hval]; exact (Θ r).map_source (hΘ_src r)
  have hψ_init_zero : ∀ r : Fin m, ψ_init r 0 = p' r := by
    intro r
    have hval : (Θ r) (p' r) = 0 := by rw [hΘ_coe r]; exact hπ_init_zero r
    simpa [ψ_init, hval] using (Θ r).left_inv (hΘ_src r)
  have hψ_init_hd : ∀ r : Fin m, ∀ v ∈ (Θ r).target,
      HasDerivAt (ψ_init r) (α r (ψ_init r v))⁻¹ v := by
    intro r v hv
    have hmemI : ψ_init r v ∈ I r := hΘ_sub r ((Θ r).map_target hv)
    exact hasDerivAt_symm_of_openPartialHomeomorph (hΘ_coe r) (hΘ_symm_an r) hv
      (hπ_init_hd r _ hmemI) (hα_ne r _ hmemI)
  -- Construct `γ` and its local real-analytic inverse `Θ_last` for the last coordinate
  let γ : ℝ → ℝ := fun v ↦ g (Function.update p' i0 (ψ_init i0 (-v)))
  have hγ_zero : γ 0 = p_last := by
    simp only [γ, neg_zero, hψ_init_zero i0, Function.update_eq_self]
    exact hg_p'
  have hγ_an0 : AnalyticAt ℝ γ 0 := by
    have h1 : AnalyticAt ℝ (fun v : ℝ ↦ ψ_init i0 (-v)) 0 :=
      (hΘ_symm_an i0 0 (h0_tgt i0)).comp_of_eq analyticAt_id.neg (by simp)
    exact (hg_an p' hp'_B').comp_of_eq
      ((analyticAt_update p' i0 (p' i0)).comp_of_eq h1 (by simp [hψ_init_zero i0]))
      (by simp [hψ_init_zero i0])
  have hγ_hd0 : HasDerivAt γ (-1) 0 := by
    have hψ0 : HasDerivAt (ψ_init i0) (α i0 (p' i0))⁻¹ (-0) := by
      simpa [hψ_init_zero i0] using hψ_init_hd i0 0 (h0_tgt i0)
    have h1 : HasDerivAt (fun v : ℝ ↦ ψ_init i0 (-v)) ((α i0 (p' i0))⁻¹ * (-1)) 0 :=
      hψ0.comp 0 (hasDerivAt_id (0 : ℝ)).neg
    have hg0 : HasDerivAt (fun t ↦ g (Function.update p' i0 t))
        (gDeriv i0 p') (ψ_init i0 (-0)) := by
      simpa [hψ_init_zero i0] using hg_update_hd p' hp'_B' i0
    have hcomp := hg0.comp 0 h1
    have hval : gDeriv i0 p' * ((α i0 (p' i0))⁻¹ * (-1)) = -1 := by
      have hα0 : α i0 (p' i0) = gDeriv i0 p' := hα_at_p' i0
      rw [hα0]
      have hne := hgDeriv_ne i0 p' hp'_B'
      field_simp
    rwa [hval] at hcomp
  let L_last : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-1 : ℝ) (by norm_num))
  have hL_last : fderiv ℝ γ 0 = L_last := by ext; simp [L_last, hγ_hd0.deriv]
  have hs_last : γ ⁻¹' I_last ∈ 𝓝 (0 : ℝ) :=
    hγ_an0.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by rw [hγ_zero]; exact ⟨by linarith, by linarith⟩))
  obtain ⟨Θ_last, hΘ_last_coe, h0_last_src, hΘ_last_sub, hΘ_last_an, hΘ_last_symm_an⟩ :=
    hγ_an0.exists_openPartialHomeomorph hL_last hs_last
  let ψ_last : ℝ → ℝ := γ
  let π_last : ℝ → ℝ := Θ_last.symm
  -- Shrink to a product box `J' ⊆ B'` on which `g w = γ (-(∑ r, π_init r (w r)))`
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp (Θ i0).open_target 0 (h0_tgt i0)
  have hη_Ioo : Ioo (-η) η ⊆ (Θ i0).target := fun v hv ↦
    hη_sub (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hv)
  have hρ_each : ∀ r : Fin m, ∃ ρr : ℝ, 0 < ρr ∧
      Ioo (p' r - ρr) (p' r + ρr) ⊆ (Θ r).source ∧
      ∀ u ∈ Ioo (p' r - ρr) (p' r + ρr), |π_init r u| < η / (2 * (m : ℝ)) := by
    intro r
    have hnhds1 : (Θ r).source ∈ 𝓝 (p' r) := (Θ r).open_source.mem_nhds (hΘ_src r)
    have hbound_pos : 0 < η / (2 * (m : ℝ)) := div_pos hη_pos (by positivity)
    have hnhds2 : {u | |π_init r u| < η / (2 * (m : ℝ))} ∈ 𝓝 (p' r) := by
      have hev := ((hπ_init_an r (p' r) (hp'_I r)).continuousAt).eventually
        (Metric.ball_mem_nhds (π_init r (p' r)) hbound_pos)
      filter_upwards [hev] with u hu
      simpa [Metric.mem_ball, Real.dist_eq, hπ_init_zero r] using hu
    obtain ⟨ρr, hρr_pos, hρr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨ρr, hρr_pos, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact (hρr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).1
    · exact (hρr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).2
  choose ρ_fn hρ_pos hρ_src hρ_bound using hρ_each
  obtain ⟨ρ, hρ_min_pos, hρ_min_le⟩ := exists_pos_le_all ρ_fn hρ_pos
  let J : Fin m → Set ℝ := fun r ↦ Ioo (p' r - ρ) (p' r + ρ)
  let J' : Set (Fin m → ℝ) := Set.pi Set.univ J
  have hJ_sub_src : ∀ r : Fin m, J r ⊆ (Θ r).source := fun r u hu ↦
    hρ_src r ⟨by linarith [hu.1, hρ_min_le r], by linarith [hu.2, hρ_min_le r]⟩
  have hJ_sub_I : ∀ r : Fin m, J r ⊆ I r := fun r ↦ (hJ_sub_src r).trans (hΘ_sub r)
  have hJ'_sub_B' : J' ⊆ B' := fun w hw r hr ↦ hJ_sub_I r (hw r hr)
  have hp'_J : ∀ r : Fin m, p' r ∈ J r := fun r ↦ ⟨by linarith, by linarith⟩
  have hp'_J' : p' ∈ J' := fun r _ ↦ hp'_J r
  have hJ_bound : ∀ r : Fin m, ∀ u ∈ J r, |π_init r u| < η / (2 * (m : ℝ)) := fun r u hu ↦
    hρ_bound r u ⟨by linarith [hu.1, hρ_min_le r], by linarith [hu.2, hρ_min_le r]⟩
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  have hsum_half : ∀ u ∈ J', ∑ r : Fin m, |π_init r (u r)| < η / 2 := by
    intro u hu
    have h1 : ∑ r : Fin m, |π_init r (u r)| < ∑ _r : Fin m, (η / (2 * (m : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty huniv_ne fun r _ ↦ hJ_bound r (u r) (hu r (Set.mem_univ r))
    have h2 : ∑ _r : Fin m, (η / (2 * (m : ℝ))) = η / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hg_eq_gamma : ∀ w ∈ J', g w = ψ_last (-(∑ r : Fin m, π_init r (w r))) := by
    intro w hw
    let t : ℝ := ∑ r : Fin m, π_init r (w r)
    have ht_abs : |t| < η / 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt (hsum_half w hw)
    let S_rest : (Fin m → ℝ) → ℝ := fun u ↦ ∑ r ∈ Finset.univ.erase i0, π_init r (u r)
    have harg_tgt : ∀ u ∈ J', t - S_rest u ∈ (Θ i0).target := by
      intro u hu
      apply hη_Ioo
      have hS_abs : |S_rest u| < η / 2 :=
        ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)).trans_lt (hsum_half u hu)
      exact abs_lt.mp ((abs_sub t (S_rest u)).trans_lt (by linarith))
    let Φ : (Fin m → ℝ) → ℝ := fun u ↦ g (Function.update u i0 (ψ_init i0 (t - S_rest u)))
    have hΦ_indep : ∀ k : Fin m, ∀ u ∈ J', ∀ s ∈ J k, Φ (Function.update u k s) = Φ u := by
      intro k u hu s hs
      by_cases hk0 : k = i0
      · subst hk0
        have hS_eq : S_rest (Function.update u i0 s) = S_rest u :=
          Finset.sum_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
        simp only [Φ, hS_eq, Function.update_idem]
      · have hΦ_hd : ∀ s' ∈ J k, HasDerivAt (fun q ↦ Φ (Function.update u k q)) 0 s' := by
          intro s' hs'
          let u' := Function.update u k s'
          have hu' : u' ∈ J' := update_mem_pi hu hs'
          let c_rest : ℝ := t - ∑ r ∈ (Finset.univ.erase i0).erase k, π_init r (u r)
          have hS_split : ∀ q : ℝ, t - S_rest (Function.update u k q) = c_rest - π_init k q := by
            intro q
            dsimp only [S_rest, c_rest]
            have hk_mem : k ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
            rw [← Finset.add_sum_erase _ _ hk_mem, Function.update_self]
            have hcongr : ∑ r ∈ (Finset.univ.erase i0).erase k,
                π_init r (Function.update u k q r) =
                ∑ r ∈ (Finset.univ.erase i0).erase k, π_init r (u r) :=
              Finset.sum_congr rfl fun r hr ↦ by
                rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
            rw [hcongr]; ring
          have harg_hd : HasDerivAt (fun q ↦ t - S_rest (Function.update u k q))
              (-α k s') s' := by
            rw [funext hS_split]
            exact (hπ_init_hd k s' (hJ_sub_I k hs')).const_sub c_rest
          let y₀ : ℝ := ψ_init i0 (t - S_rest u')
          have hy₀_mem : y₀ ∈ I i0 := hΘ_sub i0 ((Θ i0).map_target (harg_tgt u' hu'))
          have hψ_hd : HasDerivAt (fun q ↦ ψ_init i0 (t - S_rest (Function.update u k q)))
              ((α i0 y₀)⁻¹ * (-α k s')) s' :=
            (hψ_init_hd i0 (t - S_rest u') (harg_tgt u' hu')).comp s' harg_hd
          let z : Fin m → ℝ := Function.update u' i0 y₀
          have hz_B' : z ∈ B' := update_mem_pi (hJ'_sub_B' hu') hy₀_mem
          let ek : Fin m → ℝ := Pi.single k (1 : ℝ)
          let e0 : Fin m → ℝ := Pi.single i0 (1 : ℝ)
          have hline : (fun q ↦ Function.update (Function.update u k q) i0
              (ψ_init i0 (t - S_rest (Function.update u k q)))) =
              fun q ↦ (z + (q - s') • ek) +
                (ψ_init i0 (t - S_rest (Function.update u k q)) - y₀) • e0 := by
            funext q; ext r
            by_cases hr0 : r = i0
            · subst hr0; simp [z, ek, e0, Ne.symm hk0]
            · by_cases hrk : r = k
              · subst hrk; simp [z, u', ek, e0, hk0]
              · simp [z, u', ek, e0, hr0, hrk]
          have hg_fd : HasFDerivAt g (fderiv ℝ g z) z :=
            (hg_an z hz_B').differentiableAt.hasFDerivAt
          have hfderiv_single : ∀ r : Fin m, fderiv ℝ g z (Pi.single r (1 : ℝ)) = gDeriv r z := by
            intro r
            let er : Fin m → ℝ := Pi.single r (1 : ℝ)
            have hline_r : (fun q ↦ Function.update z r q) = fun q ↦ z + (q - z r) • er := by
              funext q; ext j
              by_cases hj : j = r
              · subst hj; simp [er]
              · simp [er, hj]
            have h1 : HasDerivAt (fun q ↦ z + (q - z r) • er) er (z r) := by
              simpa using (((hasDerivAt_id (z r)).sub_const (z r)).smul_const er).const_add z
            have hcomp := (by simpa using hg_fd :
              HasFDerivAt g (fderiv ℝ g z) (z + (z r - z r) • er)).comp_hasDerivAt (z r) h1
            have hcomp' : HasDerivAt (fun q ↦ g (Function.update z r q))
                (fderiv ℝ g z er) (z r) := by
              convert hcomp using 1; funext q; exact congrArg g (congrFun hline_r q)
            exact hcomp'.unique (hg_update_hd z hz_B' r)
          have ha1 : HasDerivAt (fun q ↦ z + (q - s') • ek) ek s' := by
            simpa using (((hasDerivAt_id s').sub_const s').smul_const ek).const_add z
          have ha2 : HasDerivAt
              (fun q ↦ (ψ_init i0 (t - S_rest (Function.update u k q)) - y₀) • e0)
              (((α i0 y₀)⁻¹ * (-α k s')) • e0) s' :=
            (hψ_hd.sub_const y₀).smul_const e0
          have hg_fd' : HasFDerivAt g (fderiv ℝ g z)
              ((z + (s' - s') • ek) +
                (ψ_init i0 (t - S_rest (Function.update u k s')) - y₀) • e0) := by
            simpa [y₀, u'] using hg_fd
          have hcomp := hg_fd'.comp_hasDerivAt s' (ha1.add ha2)
          have hval : fderiv ℝ g z (ek + ((α i0 y₀)⁻¹ * (-α k s')) • e0) = 0 := by
            rw [map_add, map_smul, hfderiv_single k, hfderiv_single i0, smul_eq_mul]
            have hpr := hprop k z hz_B'
            have hz0 : z i0 = y₀ := Function.update_self i0 y₀ u'
            have hzk : z k = s' := by simp [z, u', hk0]
            rw [hz0, hzk] at hpr
            have hα0_ne := hα_ne i0 y₀ hy₀_mem
            field_simp [hα0_ne]; linarith
          rw [hval] at hcomp
          convert hcomp using 1
          funext q; exact congrArg g (congrFun hline q)
        have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun s' hs' ↦ (hΦ_hd s' hs').differentiableAt.differentiableWithinAt)
          (fun s' hs' ↦ (hΦ_hd s' hs').deriv) hs (hu k (Set.mem_univ k))
        simpa using hconst
    have hΦ_eq : Φ w = Φ p' :=
      coord_indep_of_update (S := Finset.univ) (fun k _ ↦ hΦ_indep k)
        w hw p' hp'_J' (fun k hk ↦ absurd (Finset.mem_univ k) hk)
    have hΦ_w : Φ w = g w := by
      have hsub : t - S_rest w = π_init i0 (w i0) := by
        have hsum : t = π_init i0 (w i0) + S_rest w :=
          (Finset.add_sum_erase Finset.univ (fun r ↦ π_init r (w r)) (Finset.mem_univ i0)).symm
        linarith
      have hψ_w : ψ_init i0 (π_init i0 (w i0)) = w i0 := by
        rw [← hΘ_coe i0]; exact (Θ i0).left_inv (hJ_sub_src i0 (hw i0 (Set.mem_univ i0)))
      simp [Φ, hsub, hψ_w]
    have hΦ_p' : Φ p' = ψ_last (-t) := by
      have hS_p' : S_rest p' = 0 := Finset.sum_eq_zero fun r _ ↦ hπ_init_zero r
      simp [Φ, ψ_last, γ, hS_p']
    rw [← hΦ_w, hΦ_eq, hΦ_p']
  -- Choose `ε > 0` so `V := Ioo (-ε) ε` fits into all inverse chart domains
  have hε_each : ∀ r : Fin m, ∃ εr : ℝ, 0 < εr ∧
      Ioo (-εr) εr ⊆ (Θ r).target ∧ ∀ v ∈ Ioo (-εr) εr, ψ_init r v ∈ J r := by
    intro r
    have hnhds1 : (Θ r).target ∈ 𝓝 (0 : ℝ) := (Θ r).open_target.mem_nhds (h0_tgt r)
    have hnhds2 : ψ_init r ⁻¹' J r ∈ 𝓝 (0 : ℝ) :=
      ((hΘ_symm_an r 0 (h0_tgt r)).continuousAt).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by change ψ_init r 0 ∈ J r; rw [hψ_init_zero r]; exact hp'_J r))
    obtain ⟨εr, hεr_pos, hεr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨εr, hεr_pos, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · exact (hεr_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hv)).1
    · exact (hεr_sub (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hv)).2
  choose ε_fn hε_pos hε_tgt hε_J using hε_each
  obtain ⟨ε_last, hε_last_pos, hε_last_sub⟩ :=
    Metric.isOpen_iff.mp Θ_last.open_source 0 h0_last_src
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := exists_pos_le_all ε_fn hε_pos
  let ε : ℝ := min ε₀ (ε_last / (m : ℝ))
  have hε_pos_all : 0 < ε := lt_min hε₀_pos (div_pos hε_last_pos (by positivity))
  let V : Set ℝ := Ioo (-ε) ε
  have hV_open : IsOpen V := isOpen_Ioo
  have h0_V : (0 : ℝ) ∈ V := ⟨by linarith, by linarith⟩
  have hV_sub_tgt : ∀ r : Fin m, V ⊆ (Θ r).target := fun r v hv ↦
    hε_tgt r ⟨by linarith [hv.1, min_le_left ε₀ (ε_last / (m : ℝ)), hε₀_le r],
      by linarith [hv.2, min_le_left ε₀ (ε_last / (m : ℝ)), hε₀_le r]⟩
  have hV_maps_J : ∀ r : Fin m, ∀ v ∈ V, ψ_init r v ∈ J r := fun r v hv ↦
    hε_J r v ⟨by linarith [hv.1, min_le_left ε₀ (ε_last / (m : ℝ)), hε₀_le r],
      by linarith [hv.2, min_le_left ε₀ (ε_last / (m : ℝ)), hε₀_le r]⟩
  have hmε_sub_last : Ioo (-((m : ℝ) * ε)) ((m : ℝ) * ε) ⊆ Θ_last.source := by
    intro v hv
    apply hε_last_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    have hme : (m : ℝ) * ε ≤ ε_last := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      calc (m : ℝ) * ε ≤ (m : ℝ) * (ε_last / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hm_pos.le
        _ = ε_last := mul_div_cancel₀ _ hm_pos.ne'
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hV_sub_last : V ⊆ Θ_last.source := by
    intro v hv
    apply hmε_sub_last
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hε_le : ε ≤ (m : ℝ) * ε := le_mul_of_one_le_left hε_pos_all.le hm1
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  -- Assemble the `Fin (m + 1)` charts and open neighborhoods
  let π : Fin (m + 1) → ℝ → ℝ := Fin.lastCases π_last π_init
  let ψ : Fin (m + 1) → ℝ → ℝ := Fin.lastCases ψ_last ψ_init
  let U : Fin (m + 1) → Set ℝ := Fin.lastCases (Θ_last '' V) (fun r ↦ (Θ r).symm '' V)
  refine ⟨U, V, ?_, hV_open, h0_V, π, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [U] using openPartialHomeomorph_isOpen_image_source hV_open hV_sub_last
    · simpa [U] using openPartialHomeomorph_isOpen_image_target hV_open (hV_sub_tgt r)
  · intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · dsimp only [U, π]; simp only [Fin.lastCases_last]
      exact hΘ_last_symm_an.mono fun _ ⟨v, hv, h⟩ ↦ h ▸ Θ_last.map_source (hV_sub_last hv)
    · dsimp only [U, π]; simp only [Fin.lastCases_castSucc]
      exact (hΘ_an r).mono fun _ ⟨v, hv, h⟩ ↦ h ▸ (Θ r).map_target (hV_sub_tgt r hv)
  · intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · dsimp only [ψ]; simp only [Fin.lastCases_last]; exact hΘ_last_an.mono hV_sub_last
    · dsimp only [ψ]; simp only [Fin.lastCases_castSucc]; exact (hΘ_symm_an r).mono (hV_sub_tgt r)
  · intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [U, π, π_last] using
        (openPartialHomeomorph_bijOn_invOn_of_subset_source hV_sub_last).1
    · have h := (openPartialHomeomorph_bijOn_invOn_of_subset_target (hV_sub_tgt r)).1
      simpa [U, π, hΘ_coe r] using h
  · intro j
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · simpa [U, π, ψ, π_last, ψ_last, hΘ_last_coe] using
        (openPartialHomeomorph_bijOn_invOn_of_subset_source hV_sub_last).2
    · have h := (openPartialHomeomorph_bijOn_invOn_of_subset_target (hV_sub_tgt r)).2
      simpa [U, π, ψ, ψ_init, hΘ_coe r] using h
  · intro x hx
    let w : Fin m → ℝ := Fin.init x
    let z : ℝ := x (Fin.last m)
    have hx_snoc : Fin.snoc w z = x := Fin.snoc_init_self x
    have hw_J' : w ∈ J' := by
      intro r _
      obtain ⟨v, hv, hxv⟩ : x r.castSucc ∈ (Θ r).symm '' V := by simpa [U] using hx r.castSucc
      change x r.castSucc ∈ J r
      rw [← hxv]; exact hV_maps_J r v hv
    have hw_B' : w ∈ B' := hJ'_sub_B' hw_J'
    have hπw_V : ∀ r : Fin m, π_init r (w r) ∈ V := by
      intro r
      obtain ⟨v, hv, hxv⟩ : x r.castSucc ∈ (Θ r).symm '' V := by simpa [U] using hx r.castSucc
      have : π_init r (w r) = v := by
        change π_init r (x r.castSucc) = v
        rw [← hxv, ← hΘ_coe r]; exact (Θ r).right_inv (hV_sub_tgt r hv)
      rwa [this]
    have hneg_sum_src : -(∑ r : Fin m, π_init r (w r)) ∈ Θ_last.source := by
      apply hmε_sub_last
      have hsum_abs : |∑ r : Fin m, π_init r (w r)| < (m : ℝ) * ε := by
        calc |∑ r : Fin m, π_init r (w r)|
            ≤ ∑ r : Fin m, |π_init r (w r)| := Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _r : Fin m, ε :=
              Finset.sum_lt_sum_of_nonempty huniv_ne fun r _ ↦ abs_lt.mpr (hπw_V r)
          _ = (m : ℝ) * ε := by simp
      exact abs_lt.mp (by simpa [abs_neg] using hsum_abs)
    have hz_tgt : z ∈ Θ_last.target := by
      obtain ⟨v, hv, hzv⟩ : z ∈ Θ_last '' V := by simpa [U, z] using hx (Fin.last m)
      rw [← hzv]; exact Θ_last.map_source (hV_sub_last hv)
    have hz_Ilast : z ∈ I_last := by
      have hmem : γ (Θ_last.symm z) ∈ I_last := hΘ_last_sub (Θ_last.map_target hz_tgt)
      rwa [← hΘ_last_coe, Θ_last.right_inv hz_tgt] at hmem
    have hx_box := hbox w (hB'_sub1 w hw_B') z hz_Ilast
    have hx_W : x ∈ Set.pi Set.univ W := by simpa [hx_snoc] using hx_box.1
    have hQ_iff_F : x ∈ Q ↔ eval x F = 0 := by
      have hmem : x ∈ Set.pi Set.univ W ∩ Q ↔ x ∈ Set.pi Set.univ W ∩ {y | eval y F = 0} := by
        rw [hQW]
      simpa [hx_W] using hmem
    have hF_iff_g : eval x F = 0 ↔ g w = z := by simpa [hx_snoc] using hx_box.2.1
    have hψ_iff_π : ψ_last (-(∑ r : Fin m, π_init r (w r))) = z ↔
        -(∑ r : Fin m, π_init r (w r)) = π_last z := by
      constructor
      · intro h
        have h' := congrArg Θ_last.symm h
        simpa [ψ_last, π_last, ← hΘ_last_coe, Θ_last.left_inv hneg_sum_src] using h'
      · intro h
        have h' := congrArg Θ_last h
        simpa [ψ_last, π_last, hΘ_last_coe, Θ_last.right_inv hz_tgt] using h'
    have hsum_eq : ∑ j : Fin (m + 1), π j (x j) = (∑ r : Fin m, π_init r (w r)) + π_last z := by
      rw [Fin.sum_univ_castSucc]; simp [π, w, z, Fin.init]
    rw [hQ_iff_F, hF_iff_g, hg_eq_gamma w hw_J', hψ_iff_π, hsum_eq]
    constructor <;> intro h <;> linarith

end Helpers

/-! ### Main Frobenius Integrability Theorem and Witness -/

/-- **Real-analytic Frobenius integrability for the additive coordinate ratio PDE ($s \ge 4$).**
If a polynomial $F \in \mathbb{R}[X_0, \dots, X_{s-1}]$ divides `additiveRatioPDE i₀ i₁ i₂ i₃ F`
for every quadruple of distinct coordinate indices, and $Q \subseteq \mathbb{R}^s$ coincides with
$\{F = 0\}$ on an open product neighborhood $\prod_{r} W_r$ of a point $p$ with $F(p) = 0$ and
$(\partial_r F)(p) \ne 0$ for all $r \in \mathrm{Fin}\,s$, then $Q$ admits a local real-analytic
additive coordinate representation. -/
theorem hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE
    {s : ℕ} (hs : 4 ≤ s) {Q : Set (Fin s → ℝ)}
    {F : MvPolynomial (Fin s) ℝ}
    (hdvd : ∀ i₀ i₁ i₂ i₃ : Fin s,
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F)
    {p : Fin s → ℝ} (hpF : MvPolynomial.eval p F = 0)
    (hp_grad : ∀ r : Fin s, MvPolynomial.eval p (MvPolynomial.pderiv r F) ≠ 0)
    {W : Fin s → Set ℝ} (hW : ∀ r : Fin s, IsOpen (W r) ∧ p r ∈ W r)
    (hQW : Set.pi Set.univ W ∩ Q = Set.pi Set.univ W ∩ {x | MvPolynomial.eval x F = 0}) :
    HasAnalyticAdditiveCoordRep s Q := by
  let m : ℕ := s - 1
  have hm_eq : m + 1 = s := by omega
  have hm3 : 3 ≤ m := by omega
  let e : Fin (m + 1) ≃ Fin s := finCongr hm_eq
  let F' : MvPolynomial (Fin (m + 1)) ℝ := MvPolynomial.rename e.symm F
  let Q' : Set (Fin (m + 1) → ℝ) := (fun y ↦ y ∘ e.symm) ⁻¹' Q
  let p' : Fin (m + 1) → ℝ := p ∘ e
  let W' : Fin (m + 1) → Set ℝ := W ∘ e
  have heval_F' (y : Fin (m + 1) → ℝ) : eval y F' = eval (y ∘ e.symm) F := by
    rw [MvPolynomial.eval_rename]
  have hdvd' : ∀ i₀ i₁ i₂ i₃ : Fin (m + 1),
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      F' ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F' := by
    intro i₀ i₁ i₂ i₃ h01 h02 h03 h12 h13 h23
    have hd := hdvd (e i₀) (e i₁) (e i₂) (e i₃)
      (fun h ↦ h01 (e.injective h)) (fun h ↦ h02 (e.injective h))
      (fun h ↦ h03 (e.injective h)) (fun h ↦ h12 (e.injective h))
      (fun h ↦ h13 (e.injective h)) (fun h ↦ h23 (e.injective h))
    have hren : MvPolynomial.rename e.symm (additiveRatioPDE (e i₀) (e i₁) (e i₂) (e i₃) F) =
        additiveRatioPDE i₀ i₁ i₂ i₃ F' := by
      simpa [F'] using rename_additiveRatioPDE e.symm (e i₀) (e i₁) (e i₂) (e i₃) F
    rw [← hren]
    exact map_dvd (MvPolynomial.rename e.symm) hd
  have hp_comp : p' ∘ e.symm = p := by ext i; simp [p']
  have hpF' : eval p' F' = 0 := by rw [heval_F', hp_comp]; exact hpF
  have hp_grad' : ∀ r : Fin (m + 1), eval p' (pderiv r F') ≠ 0 := by
    intro r
    have hpder : pderiv r F' = MvPolynomial.rename e.symm (pderiv (e r) F) := by
      simpa [F'] using MvPolynomial.pderiv_rename e.symm.injective (e r) F
    rw [hpder, MvPolynomial.eval_rename]
    change eval (p' ∘ e.symm) (pderiv (e r) F) ≠ 0
    rw [hp_comp]
    exact hp_grad (e r)
  have hW' : ∀ r : Fin (m + 1), IsOpen (W' r) ∧ p' r ∈ W' r := fun r ↦ hW (e r)
  have hQW' : Set.pi Set.univ W' ∩ Q' = Set.pi Set.univ W' ∩ {y | eval y F' = 0} := by
    ext y
    have hmemW : y ∈ Set.pi Set.univ W' ↔ y ∘ e.symm ∈ Set.pi Set.univ W := by
      constructor
      · intro hy i _; simpa [W'] using hy (e.symm i) (Set.mem_univ _)
      · intro hy r _; simpa [W'] using hy (e r) (Set.mem_univ _)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Q', heval_F']
    have hq := Set.ext_iff.mp hQW (y ∘ e.symm)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hq
    rw [hmemW]
    exact hq
  obtain ⟨U, V, hU, hV, h0, π, ψ, hπ, hψ, hbij, hinv, hiff⟩ :=
    hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE_succ hm3 hdvd' hpF' hp_grad' hW' hQW'
  refine ⟨fun i ↦ U (e.symm i), V, fun i ↦ hU (e.symm i), hV, h0,
    fun i ↦ π (e.symm i), fun i ↦ ψ (e.symm i),
    fun i ↦ hπ (e.symm i), fun i ↦ hψ (e.symm i),
    fun i ↦ hbij (e.symm i), fun i ↦ hinv (e.symm i), fun x hx ↦ ?_⟩
  have hsum : ∑ i : Fin s, π (e.symm i) (x i) = ∑ r : Fin (m + 1), π r ((x ∘ e) r) := by
    refine (Equiv.sum_comp e fun i ↦ π (e.symm i) (x i)).symm.trans ?_
    exact Finset.sum_congr rfl fun r _ ↦ by simp
  have hx' : ∀ r : Fin (m + 1), (x ∘ e) r ∈ U r := fun r ↦ by simpa using hx (e r)
  have hcomp : (x ∘ e) ∘ e.symm = x := by ext i; simp
  rw [hsum]
  simpa [Q', hcomp] using hiff (x ∘ e) hx'

/-- Concrete witness: the sum-zero hyperplane `sumZeroHyperplane s` ($s \ge 4$) admits a local
real-analytic additive coordinate representation via
`PaperLib.RealAlgebraic.hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE`. -/
theorem hasAnalyticAdditiveCoordRep_sumZeroHyperplane_via_frobenius {s : ℕ} (hs : 4 ≤ s) :
    HasAnalyticAdditiveCoordRep s (sumZeroHyperplane s) := by
  let F : MvPolynomial (Fin s) ℝ := ∑ r : Fin s, (MvPolynomial.X r : MvPolynomial (Fin s) ℝ)
  have hdvd : ∀ i₀ i₁ i₂ i₃ : Fin s,
      i₀ ≠ i₁ → i₀ ≠ i₂ → i₀ ≠ i₃ → i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      F ∣ additiveRatioPDE i₀ i₁ i₂ i₃ F := by
    intro i₀ i₁ i₂ i₃ _ _ _ _ _ _
    rw [additiveRatioPDE_sum_X]
    exact dvd_zero F
  have hpF : MvPolynomial.eval (0 : Fin s → ℝ) F = 0 := by simp [F]
  have hp_grad : ∀ r : Fin s, MvPolynomial.eval (0 : Fin s → ℝ) (MvPolynomial.pderiv r F) ≠ 0 := by
    intro r
    have h1 : MvPolynomial.pderiv r F = 1 := by
      rw [map_sum, Finset.sum_eq_single r]
      · exact MvPolynomial.pderiv_X_self r
      · intro j _ hjr; exact MvPolynomial.pderiv_X_of_ne hjr
      · intro hr; exact absurd (Finset.mem_univ r) hr
    simp [h1]
  have hQW : Set.pi Set.univ (fun _ : Fin s ↦ (Set.univ : Set ℝ)) ∩ sumZeroHyperplane s =
      Set.pi Set.univ (fun _ : Fin s ↦ (Set.univ : Set ℝ)) ∩
        {x | MvPolynomial.eval x F = 0} := by
    ext x; simp [F, mem_sumZeroHyperplane_iff]
  exact hasAnalyticAdditiveCoordRep_of_dvd_additiveRatioPDE hs hdvd hpF hp_grad
    (fun _ ↦ ⟨isOpen_univ, Set.mem_univ _⟩) hQW

end PaperLib.RealAlgebraic
