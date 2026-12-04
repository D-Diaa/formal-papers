module

public import PaperLib.Analysis.MicrolocalRadialPropagation.SemiclassicalDiffeo

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pullback of Schwartz Functions and Uniform Semiclassical Sobolev Bounds

This module defines the pullback operator `schwartzCompDiff` along a global
$C_b^\infty$-diffeomorphism `GlobalCbDiff d` on $\mathbb{R}^d$ and proves uniform-in-$h \in (0, 1]$
boundedness on the semiclassical Sobolev spaces $H_h^s(\mathbb{R}^d)$ for every $s \in \mathbb{R}$.

## Main declarations

- `Microlocal.SemiclassicalAnalysis.schwartzCompDiff`: pullback of Schwartz functions along a
  `GlobalCbDiff`.
- `Microlocal.SemiclassicalAnalysis.norm_sobolevLp_nat_compDiff_le`: quantitative $H^r$ bound for
  pullback along a `GlobalCbDiff`.
- `Microlocal.SemiclassicalAnalysis.exists_semiclassicalSobolevLp_compDiff_bound`: uniform $H_h^s$
  boundedness of pullback along any `GlobalCbDiff` on $(0, 1]$.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset ContinuousLinearMap Metric Set Filter
open scoped SchwartzMap RealInnerProductSpace ENNReal NNReal ContDiff Topology

namespace Microlocal

namespace SemiclassicalAnalysis

section PullbackBounds

variable {d : ℕ}

/-- Pullback of a Schwartz function along a global $C_b^\infty$-diffeomorphism `Φ`. -/
def schwartzCompDiff (Φ : GlobalCbDiff d) :
    𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) where
  toFun u :=
    { toFun := u ∘ Φ.toFun
      smooth' := (u.smooth ⊤).comp Φ.contDiff_toFun
      decay' := fun k n ↦ by
        obtain ⟨C1, hC1, hinv1⟩ := Φ.bound_invFun 1 le_rfl
        have hlip : ∀ y₁ y₂, ‖Φ.invFun y₁ - Φ.invFun y₂‖ ≤ C1 * ‖y₁ - y₂‖ := fun y₁ y₂ ↦
          Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun z _ ↦ Φ.contDiff_invFun.differentiable (by simp) z)
            (fun z _ ↦ by simpa [norm_iteratedFDeriv_one] using hinv1 z)
            convex_univ (Set.mem_univ y₂) (Set.mem_univ y₁)
        have hx_le : ∀ x, ‖x‖ ≤ ‖Φ.invFun 0‖ + C1 * ‖Φ.toFun x‖ := fun x ↦ by
          have h := hlip (Φ.toFun x) 0
          rw [Φ.left_inv x, sub_zero] at h
          have htri : ‖x‖ ≤ ‖x - Φ.invFun 0‖ + ‖Φ.invFun 0‖ := by
            simpa [sub_add_cancel] using norm_add_le (x - Φ.invFun 0) (Φ.invFun 0)
          linarith
        have hD_ex : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ n → ∀ x,
            ‖iteratedFDeriv ℝ i Φ.toFun x‖ ≤ D ^ i := by
          have hbd : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
              ∀ x, ‖iteratedFDeriv ℝ (i + 1) Φ.toFun x‖ ≤ C :=
            fun i ↦ Φ.bound_toFun (i + 1) (Nat.succ_pos i)
          choose CF hCF_nn hCF using hbd
          let D : ℝ := 1 + ∑ i ∈ Finset.range n, CF i
          have hD1 : 1 ≤ D := by
            have : 0 ≤ ∑ i ∈ Finset.range n, CF i := Finset.sum_nonneg fun i _ ↦ hCF_nn i
            linarith
          refine ⟨D, hD1, fun i hi1 hin x ↦ ?_⟩
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          have h1 := hCF r x
          have h2 : CF r ≤ D := by
            have hs : CF r ≤ ∑ j ∈ Finset.range n, CF j :=
              Finset.single_le_sum (fun j _ ↦ hCF_nn j) (Finset.mem_range.mpr (by omega))
            linarith
          exact h1.trans (h2.trans (le_self_pow₀ hD1 (by omega)))
        obtain ⟨D, hD1, hD⟩ := hD_ex
        let A : ℝ := 1 + ‖Φ.invFun 0‖ + C1
        have hA1 : 1 ≤ A := by linarith [norm_nonneg (Φ.invFun 0)]
        have hxk : ∀ x, ‖x‖ ^ k ≤ A ^ k * (1 + ‖Φ.toFun x‖) ^ k := fun x ↦ by
          have h1 : ‖x‖ ≤ A * (1 + ‖Φ.toFun x‖) := by
            calc ‖x‖ ≤ ‖Φ.invFun 0‖ + C1 * ‖Φ.toFun x‖ := hx_le x
              _ ≤ (1 + ‖Φ.invFun 0‖ + C1) * 1 + (1 + ‖Φ.invFun 0‖ + C1) * ‖Φ.toFun x‖ := by
                  nlinarith [norm_nonneg (Φ.invFun 0), norm_nonneg (Φ.toFun x)]
              _ = A * (1 + ‖Φ.toFun x‖) := by ring
          calc ‖x‖ ^ k ≤ (A * (1 + ‖Φ.toFun x‖)) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
            _ = A ^ k * (1 + ‖Φ.toFun x‖) ^ k := mul_pow _ _ _
        have hu_bd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧
            ∀ y, (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ i u y‖ ≤ B := fun i ↦ by
          have hb0 := u.decay' 0 i
          have hbk := u.decay' k i
          obtain ⟨B0, hB0⟩ := hb0
          obtain ⟨Bk, hBk⟩ := hbk
          refine ⟨2 ^ k * (max B0 0 + max Bk 0), by positivity, fun y ↦ ?_⟩
          have h1 : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ k) := by
            have hm : 1 + ‖y‖ ≤ 2 * max 1 ‖y‖ := by linarith [le_max_left 1 ‖y‖, le_max_right 1 ‖y‖]
            calc (1 + ‖y‖) ^ k ≤ (2 * max 1 ‖y‖) ^ k := pow_le_pow_left₀ (by positivity) hm k
              _ = 2 ^ k * (max 1 ‖y‖) ^ k := mul_pow _ _ _
              _ ≤ 2 ^ k * (1 + ‖y‖ ^ k) := by
                  gcongr
                  rcases le_total 1 ‖y‖ with h | h
                  · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg y) k]
                  · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg y) k]
          calc (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ i u y‖
              ≤ 2 ^ k * (1 + ‖y‖ ^ k) * ‖iteratedFDeriv ℝ i u y‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = 2 ^ k * (‖y‖ ^ 0 * ‖iteratedFDeriv ℝ i u y‖ +
                  ‖y‖ ^ k * ‖iteratedFDeriv ℝ i u y‖) := by ring
            _ ≤ 2 ^ k * (max B0 0 + max Bk 0) := by
                gcongr
                · exact (hB0 y).trans (le_max_left _ _)
                · exact (hBk y).trans (le_max_left _ _)
        choose Bu hBu_nn hBu using hu_bd
        let Btot : ℝ := ∑ i ∈ Finset.range (n + 1), Bu i
        refine ⟨A ^ k * ((Nat.factorial n : ℝ) * Btot * D ^ n), fun x ↦ ?_⟩
        have hcomp := norm_iteratedFDeriv_comp_le (u.smooth ⊤) Φ.contDiff_toFun
          (by exact_mod_cast le_top) x (n := n)
          (C := Btot / (1 + ‖Φ.toFun x‖) ^ k) (D := D)
          (fun i hi ↦ by
            have hpos : (0 : ℝ) < (1 + ‖Φ.toFun x‖) ^ k := by positivity
            rw [le_div_iff₀ hpos, mul_comm]
            exact (hBu i (Φ.toFun x)).trans
              (Finset.single_le_sum (fun j _ ↦ hBu_nn j) (Finset.mem_range.mpr (by omega))))
          (fun i hi1 hin ↦ hD i hi1 hin x)
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u ∘ Φ.toFun) x‖
            ≤ (A ^ k * (1 + ‖Φ.toFun x‖) ^ k) *
                ((Nat.factorial n : ℝ) * (Btot / (1 + ‖Φ.toFun x‖) ^ k) * D ^ n) :=
              mul_le_mul (hxk x) hcomp (norm_nonneg _) (by positivity)
          _ = A ^ k * ((Nat.factorial n : ℝ) * Btot * D ^ n) := by
              have hne : (1 + ‖Φ.toFun x‖) ^ k ≠ 0 := by positivity
              field_simp [hne] }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Pointwise evaluation of the pullback `schwartzCompDiff Φ u` at `x`. -/
@[simp] lemma schwartzCompDiff_apply (Φ : GlobalCbDiff d) (u : 𝓢(TauCeti.CoordinateSpace d, ℂ))
    (x : TauCeti.CoordinateSpace d) :
    schwartzCompDiff Φ u x = u (Φ.toFun x) := by
  have h : (schwartzCompDiff Φ u : TauCeti.CoordinateSpace d → ℂ) = u ∘ Φ.toFun := rfl
  exact congrFun h x

private lemma det_fderiv_abs_bound_and_smooth (Φ : GlobalCbDiff d) {r : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (hbd : ∀ k, 1 ≤ k → k ≤ r + 1 → ∀ y, ‖iteratedFDeriv ℝ k Φ.invFun y‖ ≤ D) :
    IsCbSmooth (fun y ↦ (((|(fderiv ℝ Φ.invFun y).det| : ℝ) : ℂ))) ∧
    (∀ y, |(fderiv ℝ Φ.invFun y).det| ≤ (Nat.factorial d : ℝ) * D ^ d) ∧
    (∀ k ≤ r, ∀ y,
      ‖iteratedFDeriv ℝ k (fun z ↦ (((|(fderiv ℝ Φ.invFun z).det| : ℝ) : ℂ))) y‖ ≤
        (Nat.factorial d : ℝ) * ((d + 1 : ℝ) ^ k * D ^ d)) := by
  let B := fun y ↦ fderiv ℝ Φ.invFun y
  have hB_cd : ContDiff ℝ ∞ B := Φ.contDiff_invFun.fderiv_right (m := ∞) (by simp)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let entry (i j : Fin d) : TauCeti.CoordinateSpace d → ℝ := fun y ↦ B y (b j) i
  have hentry_cd : ∀ i j, ContDiff ℝ ∞ (entry i j) := fun i j ↦
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (TauCeti.CoordinateSpace d)
      (b j))).contDiff.comp hB_cd
  have hentry_le : ∀ i j (k : ℕ) y,
      ‖iteratedFDeriv ℝ k (entry i j) y‖ ≤ ‖iteratedFDeriv ℝ (k + 1) Φ.invFun y‖ := fun i j k y ↦ by
    let L : (TauCeti.CoordinateSpace d →L[ℝ] TauCeti.CoordinateSpace d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp
        (ContinuousLinearMap.apply ℝ (TauCeti.CoordinateSpace d) (b j))
    have hL : ‖L‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      rw [one_mul]
      have h1 : ‖(T (b j)) i‖ ≤ ‖T (b j)‖ := PiLp.norm_apply_le (T (b j)) i
      have hb : ‖b j‖ = 1 := b.orthonormal.1 j
      exact h1.trans ((T.le_opNorm (b j)).trans_eq (by rw [hb, mul_one]))
    have h1 := L.norm_iteratedFDeriv_comp_left (hB_cd.contDiffAt (x := y))
      (by exact_mod_cast le_top) (n := k)
    rw [norm_iteratedFDeriv_fderiv] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  let detFn : TauCeti.CoordinateSpace d → ℝ := fun y ↦ LinearMap.det (B y).toLinearMap
  have hdet_eq : ∀ y, detFn y =
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, entry (σ i) i y := by
    intro y
    dsimp only [detFn]
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [entry, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
  have hprod_cb : ∀ (s : Finset (Fin d)) (σ : Equiv.Perm (Fin d)),
      ContDiff ℝ ∞ (fun y ↦ ∏ i ∈ s, entry (σ i) i y) ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ y, ‖iteratedFDeriv ℝ k (fun z ↦ ∏ i ∈ s, entry (σ i) i z) y‖ ≤ C) ∧
      (∀ k ≤ r, ∀ y,
        ‖iteratedFDeriv ℝ k (fun z ↦ ∏ i ∈ s, entry (σ i) i z) y‖ ≤
          (s.card : ℝ) ^ k * D ^ s.card) := by
    intro s σ
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨contDiff_const, fun k ↦ ⟨1, zero_le_one, fun y ↦ ?_⟩, fun k _ y ↦ ?_⟩
      · by_cases hk : k = 0
        · subst hk; simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne hk]
      · by_cases hk : k = 0
        · subst hk; simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne hk]
    | cons a s ha ih =>
      obtain ⟨hcd_s, hcb_s, hbd_s⟩ := ih
      have hcd_cons : ContDiff ℝ ∞ (fun y ↦ ∏ i ∈ Finset.cons a s ha, entry (σ i) i y) := by
        simpa only [Finset.prod_cons] using (hentry_cd (σ a) a).mul hcd_s
      refine ⟨hcd_cons, fun k ↦ ?_, fun k hk y ↦ ?_⟩
      · have hmul_ex : ∀ j : ℕ, ∃ Ca Cs : ℝ, 0 ≤ Ca ∧ 0 ≤ Cs ∧
            (∀ y, ‖iteratedFDeriv ℝ j (entry (σ a) a) y‖ ≤ Ca) ∧
            (∀ y, ‖iteratedFDeriv ℝ (k - j) (fun z ↦ ∏ i ∈ s, entry (σ i) i z) y‖ ≤ Cs) := by
          intro j
          obtain ⟨Ca, hCa, ha'⟩ := Φ.bound_invFun (j + 1) (Nat.succ_pos j)
          obtain ⟨Cs, hCs, hs'⟩ := hcb_s (k - j)
          exact ⟨Ca, Cs, hCa, hCs, fun y ↦ (hentry_le (σ a) a j y).trans (ha' y), hs'⟩
        choose Ca Cs hCa hCs ha' hs' using hmul_ex
        refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Ca j * Cs j,
          Finset.sum_nonneg fun j _ ↦ by
            have := hCa j
            have := hCs j
            positivity, fun y ↦ ?_⟩
        simp only [Finset.prod_cons]
        refine (norm_iteratedFDeriv_mul_le (hentry_cd (σ a) a) hcd_s y (n := k)
          (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have h1 := ha' j y
        have h2 := hs' j y
        have := hCa j
        gcongr
      · simp only [Finset.prod_cons, Finset.card_cons, Nat.cast_succ, pow_succ]
        have hmul := norm_iteratedFDeriv_mul_le (hentry_cd (σ a) a) hcd_s y (n := k)
          (by exact_mod_cast le_top)
        calc ‖iteratedFDeriv ℝ k (fun z ↦ entry (σ a) a z * ∏ i ∈ s, entry (σ i) i z) y‖
            ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D *
                ((s.card : ℝ) ^ (k - j) * D ^ s.card) := by
              refine hmul.trans (Finset.sum_le_sum fun j hj ↦ ?_)
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have h1 : ‖iteratedFDeriv ℝ j (entry (σ a) a) y‖ ≤ D :=
                (hentry_le (σ a) a j y).trans (hbd (j + 1) (Nat.succ_pos j) (by omega) y)
              have h2 := hbd_s (k - j) (by omega) y
              gcongr
          _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * 1 ^ j * (s.card : ℝ) ^ (k - j)) *
                (D ^ s.card * D) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ((1 : ℝ) + s.card) ^ k * (D ^ s.card * D) := by
              rw [add_pow]; congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ((s.card : ℝ) + 1) ^ k * (D ^ s.card * D) := by rw [add_comm (1 : ℝ)]
  have hdet_cd : ContDiff ℝ ∞ detFn := by
    rw [show detFn = _ from funext hdet_eq]
    exact ContDiff.sum fun σ _ ↦ contDiff_const.mul (hprod_cb Finset.univ σ).1
  have hdet_ne : ∀ y, detFn y ≠ 0 := fun y h0 ↦ by
    have hcomp : (B y).toLinearMap.comp (fderiv ℝ Φ.toFun (Φ.invFun y)).toLinearMap =
        LinearMap.id := by
      have h1 : HasFDerivAt (Φ.invFun ∘ Φ.toFun)
          ((fderiv ℝ Φ.invFun (Φ.toFun (Φ.invFun y))).comp
            (fderiv ℝ Φ.toFun (Φ.invFun y))) (Φ.invFun y) :=
        (Φ.contDiff_invFun.differentiable (by simp) _).hasFDerivAt.comp (Φ.invFun y)
          (Φ.contDiff_toFun.differentiable (by simp) (Φ.invFun y)).hasFDerivAt
      rw [Φ.right_inv y, show Φ.invFun ∘ Φ.toFun = id from funext Φ.left_inv] at h1
      apply LinearMap.ext; intro v
      exact congrArg (fun L ↦ L v) (h1.unique (hasFDerivAt_id _))
    have hdet1 : detFn y * LinearMap.det (fderiv ℝ Φ.toFun (Φ.invFun y)).toLinearMap = 1 := by
      dsimp only [detFn]
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    rw [h0, zero_mul] at hdet1
    exact zero_ne_one hdet1
  have hsign : (∀ y, |detFn y| = detFn y) ∨ (∀ y, |detFn y| = -detFn y) := by
    rcases lt_or_gt_of_ne (hdet_ne 0) with hneg | hpos
    · right; intro y
      refine abs_of_neg (lt_of_le_of_ne ?_ (hdet_ne y))
      by_contra hlt
      push Not at hlt
      have h0mem : (0 : ℝ) ∈ Set.Icc (detFn 0) (detFn y) := ⟨hneg.le, hlt.le⟩
      obtain ⟨z, _, hz⟩ :=
        isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ y)
          hdet_cd.continuous.continuousOn h0mem
      exact hdet_ne z hz
    · left; intro y
      refine abs_of_pos (lt_of_le_of_ne ?_ (hdet_ne y).symm)
      by_contra hlt
      push Not at hlt
      have h0mem : (0 : ℝ) ∈ Set.Icc (detFn y) (detFn 0) := ⟨hlt.le, hpos.le⟩
      obtain ⟨z, _, hz⟩ :=
        isPreconnected_univ.intermediate_value (Set.mem_univ y) (Set.mem_univ 0)
          hdet_cd.continuous.continuousOn h0mem
      exact hdet_ne z hz
  have hdet_cb : IsCbSmooth detFn := by
    refine ⟨hdet_cd, fun k ↦ ?_⟩
    choose Cp hCp_nn hCp using fun σ ↦ (hprod_cb Finset.univ σ).2.1 k
    refine ⟨∑ σ : Equiv.Perm (Fin d), Cp σ, Finset.sum_nonneg fun σ _ ↦ hCp_nn σ, fun y ↦ ?_⟩
    rw [show detFn = _ from funext hdet_eq,
      iteratedFDeriv_sum fun σ _ ↦
        (contDiff_const.mul (hprod_cb Finset.univ σ).1).of_le (by exact_mod_cast le_top),
      Finset.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    have hsm : iteratedFDeriv ℝ k
        (fun z ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, entry (σ i) i z) y =
        (Equiv.Perm.sign σ : ℝ) • iteratedFDeriv ℝ k (fun z ↦ ∏ i : Fin d, entry (σ i) i z) y := by
      change iteratedFDeriv ℝ k
        ((Equiv.Perm.sign σ : ℝ) • fun z ↦ ∏ i : Fin d, entry (σ i) i z) y = _
      exact iteratedFDeriv_const_smul_apply (((hprod_cb Finset.univ σ).1.contDiffAt (x := y)).of_le
        (by exact_mod_cast le_top))
    have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsm, norm_smul, Real.norm_eq_abs, hsign_abs, one_mul]
    exact hCp σ y
  have hdet_r : ∀ k ≤ r, ∀ y,
      ‖iteratedFDeriv ℝ k detFn y‖ ≤ (Nat.factorial d : ℝ) * ((d + 1 : ℝ) ^ k * D ^ d) := by
    intro k hk y
    rw [show detFn = _ from funext hdet_eq,
      iteratedFDeriv_sum fun σ _ ↦
        (contDiff_const.mul (hprod_cb Finset.univ σ).1).of_le (by exact_mod_cast le_top),
      Finset.sum_apply]
    calc ‖∑ σ : Equiv.Perm (Fin d),
            iteratedFDeriv ℝ k (fun z ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, entry (σ i) i z) y‖
        ≤ ∑ σ : Equiv.Perm (Fin d),
            ‖iteratedFDeriv ℝ k (fun z ↦ ∏ i : Fin d, entry (σ i) i z) y‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
          have hsm : iteratedFDeriv ℝ k
              (fun z ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, entry (σ i) i z) y =
              (Equiv.Perm.sign σ : ℝ) •
                iteratedFDeriv ℝ k (fun z ↦ ∏ i : Fin d, entry (σ i) i z) y := by
            change iteratedFDeriv ℝ k
              ((Equiv.Perm.sign σ : ℝ) • fun z ↦ ∏ i : Fin d, entry (σ i) i z) y = _
            exact iteratedFDeriv_const_smul_apply
              (((hprod_cb Finset.univ σ).1.contDiffAt (x := y)).of_le (by exact_mod_cast le_top))
          have hsign_abs : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsm, norm_smul, Real.norm_eq_abs, hsign_abs, one_mul]
      _ ≤ ∑ _σ : Equiv.Perm (Fin d), ((d : ℝ) ^ k * D ^ d) :=
          Finset.sum_le_sum fun σ _ ↦ by
            simpa only [Finset.card_univ, Fintype.card_fin] using
              (hprod_cb Finset.univ σ).2.2 k hk y
      _ = (Nat.factorial d : ℝ) * ((d : ℝ) ^ k * D ^ d) := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (Nat.factorial d : ℝ) * ((d + 1 : ℝ) ^ k * D ^ d) := by gcongr; linarith
  have hdet_eq_clm : ∀ y, (fderiv ℝ Φ.invFun y).det = detFn y := fun _ ↦ rfl
  have habs_eq : (fun y ↦ (((|(fderiv ℝ Φ.invFun y).det| : ℝ) : ℂ))) =
      (fun y ↦ ((detFn y : ℝ) : ℂ)) ∨
      (fun y ↦ (((|(fderiv ℝ Φ.invFun y).det| : ℝ) : ℂ))) =
      (fun y ↦ -((detFn y : ℝ) : ℂ)) := by
    rcases hsign with hp | hn
    · left; ext y; rw [hdet_eq_clm y, hp y]
    · right; ext y; rw [hdet_eq_clm y, hn y, Complex.ofReal_neg]
  have hofC : ∀ k y, ‖iteratedFDeriv ℝ k (fun z ↦ ((detFn z : ℝ) : ℂ)) y‖ =
      ‖iteratedFDeriv ℝ k detFn y‖ := fun k y ↦
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hdet_cd.contDiffAt (x := y))
      (by exact_mod_cast le_top)
  refine ⟨?_, fun y ↦ ?_, fun k hk y ↦ ?_⟩
  · rcases habs_eq with h | h
    · rw [h]
      refine ⟨Complex.ofRealCLM.contDiff.comp hdet_cd, fun k ↦ ?_⟩
      obtain ⟨C, hC, hbd'⟩ := hdet_cb.2 k
      exact ⟨C, hC, fun y ↦ (hofC k y).le.trans (hbd' y)⟩
    · rw [h]
      refine ⟨(Complex.ofRealCLM.contDiff.comp hdet_cd).neg, fun k ↦ ?_⟩
      obtain ⟨C, hC, hbd'⟩ := hdet_cb.2 k
      refine ⟨C, hC, fun y ↦ ?_⟩
      rw [show (fun z ↦ -((detFn z : ℝ) : ℂ)) = -(fun z ↦ ((detFn z : ℝ) : ℂ)) from rfl,
        iteratedFDeriv_neg, Pi.neg_apply, norm_neg, hofC]
      exact hbd' y
  · have h0 := hdet_r 0 (Nat.zero_le r) y
    simpa [detFn, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  · rcases habs_eq with h | h
    · rw [h, hofC]; exact hdet_r k hk y
    · rw [h, show (fun z ↦ -((detFn z : ℝ) : ℂ)) = -(fun z ↦ ((detFn z : ℝ) : ℂ)) from rfl,
        iteratedFDeriv_neg, Pi.neg_apply, norm_neg, hofC]
      exact hdet_r k hk y

/-- Quantitative `H^r` (`r : ℕ`) bound for pullback along a global $C_b^\infty$-diffeomorphism `Φ`,
depending ONLY on `r, d` and uniform bounds `D ≥ 1` on positive-order derivatives up to order `r`
of `Φ.toFun` and order `1` of `Φ.invFun`. -/
theorem norm_sobolevLp_nat_compDiff_le (r : ℕ) (Φ : GlobalCbDiff d) {D : ℝ} (hD : 1 ≤ D)
    (hF : ∀ k, 1 ≤ k → k ≤ r → ∀ x, ‖iteratedFDeriv ℝ k Φ.toFun x‖ ≤ D)
    (hInv1 : ∀ y, ‖fderiv ℝ Φ.invFun y‖ ≤ D)
    (u : 𝓢(TauCeti.CoordinateSpace d, ℂ)) :
    ‖sobolevLp (r : ℝ) (schwartzCompDiff Φ u)‖ ≤
      ((d + 1 : ℝ) ^ r * √((Nat.factorial d : ℝ) * D ^ d) *
        (1 + ∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * (Nat.factorial k : ℝ) * D ^ k *
          ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i)) *
        ‖sobolevLp (r : ℝ) u‖ := by
  have hdet_le : ∀ y, |(fderiv ℝ Φ.invFun y).det| ≤ (Nat.factorial d : ℝ) * D ^ d :=
    (det_fderiv_abs_bound_and_smooth Φ (r := 0) hD
      (fun k hk1 hk0 y ↦ by
        obtain rfl : k = 1 := by omega
        simpa [norm_iteratedFDeriv_one] using hInv1 y)).2.1
  have hcov : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∫ x : TauCeti.CoordinateSpace d, ‖w (Φ.toFun x)‖ ^ 2 ≤
        ((Nat.factorial d : ℝ) * D ^ d) * ∫ y : TauCeti.CoordinateSpace d, ‖w y‖ ^ 2 := by
    intro w
    have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
      MeasurableSet.univ
      (fun y _ ↦ (Φ.contDiff_invFun.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
      Φ.right_inv.injective.injOn (fun x ↦ ‖w (Φ.toFun x)‖ ^ 2)
    have himg : Φ.invFun '' Set.univ = Set.univ := by
      ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨Φ.toFun x, Set.mem_univ _, Φ.left_inv x⟩⟩
    rw [himg, Measure.restrict_univ] at hch
    rw [hch]
    have hintR : Integrable (fun y : TauCeti.CoordinateSpace d ↦
        ((Nat.factorial d : ℝ) * D ^ d) * ‖w y‖ ^ 2) := by
      have hsq_int : Integrable (fun y : TauCeti.CoordinateSpace d ↦ ‖w y‖ ^ 2) volume :=
        ((w.memLp 2 volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (.of_forall fun _ ↦ by simp)
      exact hsq_int.const_mul _
    have hintL : Integrable (fun y : TauCeti.CoordinateSpace d ↦
        |(fderiv ℝ Φ.invFun y).det| * ‖w y‖ ^ 2) := by
      refine hintR.mono' ?_ (.of_forall fun y ↦ ?_)
      · exact (((det_fderiv_abs_bound_and_smooth Φ (r := 0) hD
          (fun k hk1 hk0 y ↦ by
            obtain rfl : k = 1 := by omega
            simpa [norm_iteratedFDeriv_one] using hInv1 y)).1.1.continuous.norm).mul
          (w.continuous.norm.pow 2)).aestronglyMeasurable.congr
          (.of_forall fun y ↦ by simp [abs_of_nonneg (abs_nonneg _)])
      · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hdet_le y) (sq_nonneg _)
    calc ∫ y, |(fderiv ℝ Φ.invFun y).det| • ‖w (Φ.toFun (Φ.invFun y))‖ ^ 2
        = ∫ y, |(fderiv ℝ Φ.invFun y).det| * ‖w y‖ ^ 2 := by
          refine integral_congr_ae (.of_forall fun y ↦ by simp [Φ.right_inv y])
      _ ≤ ∫ y, ((Nat.factorial d : ℝ) * D ^ d) * ‖w y‖ ^ 2 :=
          integral_mono hintL hintR fun y ↦ mul_le_mul_of_nonneg_right (hdet_le y) (sq_nonneg _)
      _ = ((Nat.factorial d : ℝ) * D ^ d) * ∫ y, ‖w y‖ ^ 2 := integral_const_mul _ _
  have hl2_comp : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖(schwartzCompDiff Φ w).toLp 2 volume‖ ≤
        √((Nat.factorial d : ℝ) * D ^ d) * ‖w.toLp 2 volume‖ := by
    intro w
    have hsq : ‖(schwartzCompDiff Φ w).toLp 2 volume‖ ^ 2 ≤
        (√((Nat.factorial d : ℝ) * D ^ d) * ‖w.toLp 2 volume‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), l2_norm_sq_eq_integral_norm_sq,
        l2_norm_sq_eq_integral_norm_sq]
      have hL : ∫ x, ‖((schwartzCompDiff Φ w).toLp 2 volume : _ → ℂ) x‖ ^ 2 =
          ∫ x, ‖w (Φ.toFun x)‖ ^ 2 :=
        integral_congr_ae (by
          filter_upwards [(schwartzCompDiff Φ w).coeFn_toLp 2 volume] with x hx
          rw [hx]; rfl)
      have hR : ∫ y, ‖(w.toLp 2 volume : _ → ℂ) y‖ ^ 2 = ∫ y, ‖w y‖ ^ 2 :=
        integral_congr_ae (by filter_upwards [w.coeFn_toLp 2 volume] with y hy; rw [hy])
      rw [hL, hR]
      exact hcov w
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let v := schwartzCompDiff Φ u
  have hv0 : ‖v.toLp 2 volume‖ ≤ √((Nat.factorial d : ℝ) * D ^ d) * ‖sobolevLp (r : ℝ) u‖ := by
    calc ‖v.toLp 2 volume‖ ≤ √((Nat.factorial d : ℝ) * D ^ d) * ‖u.toLp 2 volume‖ := hl2_comp u
      _ = √((Nat.factorial d : ℝ) * D ^ d) * ‖sobolevLp 0 u‖ := by rw [norm_sobolevLp_zero]
      _ ≤ √((Nat.factorial d : ℝ) * D ^ d) * ‖sobolevLp (r : ℝ) u‖ :=
          mul_le_mul_of_nonneg_left (norm_sobolevLp_mono (Nat.cast_nonneg r) u) (Real.sqrt_nonneg _)
  have hderiv : ∀ (k : ℕ) (hk : k ≤ r) (f : Fin k → Fin d),
      ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖ ≤
        √((Nat.factorial d : ℝ) * D ^ d) * ((Nat.factorial k : ℝ) * D ^ k *
          ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
          ‖sobolevLp (r : ℝ) u‖ := by
    intro k hk f
    have hpt : ∀ x : TauCeti.CoordinateSpace d,
        ‖listCoordDerivOp (List.ofFn f) v x‖ ≤
          (Nat.factorial k : ℝ) * D ^ k * ∑ i ∈ Finset.range (k + 1),
            ∑ β : Fin i → Fin d, ‖listCoordDerivOp (List.ofFn β) u (Φ.toFun x)‖ := fun x ↦ by
      rw [listCoordDerivOp_apply]
      have h1_raw := TauCeti.norm_coordinateDeriv_le (List.ofFn f) (v.smooth _) x
      have hlen_eq : ∀ m : ℕ, (List.ofFn f).length = m →
          ‖iteratedFDeriv ℝ (List.ofFn f).length (v : _ → ℂ) x‖ =
            ‖iteratedFDeriv ℝ m (v : _ → ℂ) x‖ := fun m hm ↦ by subst hm; rfl
      have h1 : ‖TauCeti.coordinateDeriv (List.ofFn f) (v : _ → ℂ) x‖ ≤
          ‖iteratedFDeriv ℝ k (u ∘ Φ.toFun) x‖ :=
        h1_raw.trans_eq (hlen_eq k List.length_ofFn)
      let Su : ℝ := ∑ i ∈ Finset.range (k + 1),
        ∑ β : Fin i → Fin d, ‖listCoordDerivOp (List.ofFn β) u (Φ.toFun x)‖
      have hcomp := norm_iteratedFDeriv_comp_le (u.smooth ⊤) Φ.contDiff_toFun
        (by exact_mod_cast le_top) x (n := k) (C := Su) (D := D)
        (fun i hi ↦ by
          have hu_i : ‖iteratedFDeriv ℝ i (u : TauCeti.CoordinateSpace d → ℂ) (Φ.toFun x)‖ ≤
              ∑ β : Fin i → Fin d, ‖listCoordDerivOp (List.ofFn β) u (Φ.toFun x)‖ := by
            simpa only [listCoordDerivOp_apply] using
              TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
                (u.smooth i) (Φ.toFun x) (k := i)
          exact hu_i.trans (Finset.single_le_sum
            (f := fun j ↦ ∑ β : Fin j → Fin d, ‖listCoordDerivOp (List.ofFn β) u (Φ.toFun x)‖)
            (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
        (fun i hi1 hik ↦ (hF i hi1 (hik.trans hk) x).trans (le_self_pow₀ hD (by omega)))
      calc ‖TauCeti.coordinateDeriv (List.ofFn f) (v : _ → ℂ) x‖
          ≤ ‖iteratedFDeriv ℝ k (u ∘ Φ.toFun) x‖ := h1
        _ ≤ (Nat.factorial k : ℝ) * Su * D ^ k := hcomp
        _ = (Nat.factorial k : ℝ) * D ^ k * Su := by ring
    let termLp (i : ℕ) : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
      ∑ β : Fin i → Fin d,
        (((schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).memLp 2 volume).norm).toLp
          (fun x ↦ ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖)
    let rhsLp : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
      ((Nat.factorial k : ℝ) * D ^ k) • ∑ i ∈ Finset.range (k + 1), termLp i
    have hterm_ae : ∀ i : ℕ, (termLp i : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
        fun x ↦ ∑ β : Fin i → Fin d,
          ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖ := fun i ↦ by
      have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin i → Fin d))
        (fun β ↦
          (((schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).memLp 2 volume).norm).toLp
            (fun x ↦ ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖))
      have hall : ∀ᵐ x ∂volume, ∀ β : Fin i → Fin d,
          ((((schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).memLp 2 volume).norm).toLp
            (fun z ↦ ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) z‖) : _ → ℝ) x =
              ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖ :=
        ae_all_iff.mpr fun β ↦ MemLp.coeFn_toLp _
      filter_upwards [hsum_ae, hall] with x h1 h2
      rw [h1]
      exact Finset.sum_congr rfl fun β _ ↦ h2 β
    have hrhs_ae : (rhsLp : TauCeti.CoordinateSpace d → ℝ) =ᵐ[volume]
        fun x ↦ (Nat.factorial k : ℝ) * D ^ k * ∑ i ∈ Finset.range (k + 1),
          ∑ β : Fin i → Fin d, ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖ := by
      have hsum_ae := Lp.coeFn_fun_finsetSum (Finset.range (k + 1)) termLp
      have hall : ∀ᵐ x ∂volume, ∀ i : ℕ,
          (termLp i : TauCeti.CoordinateSpace d → ℝ) x =
            ∑ β : Fin i → Fin d,
              ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖ :=
        ae_all_iff.mpr hterm_ae
      let sumTerms : Lp ℝ 2 (volume : Measure (TauCeti.CoordinateSpace d)) :=
        ∑ i ∈ Finset.range (k + 1), termLp i
      filter_upwards [Lp.coeFn_smul ((Nat.factorial k : ℝ) * D ^ k) sumTerms, hsum_ae, hall]
        with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ h3 i
    have hle_lp : ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖ ≤ ‖rhsLp‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(listCoordDerivOp (List.ofFn f) v).coeFn_toLp 2 volume, hrhs_ae]
        with x h1 h2
      rw [h1, h2, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
      exact hpt x
    calc ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖
        ≤ ((Nat.factorial k : ℝ) * D ^ k) * ‖∑ i ∈ Finset.range (k + 1), termLp i‖ := by
          refine hle_lp.trans_eq ?_
          simp only [rhsLp, norm_smul, Real.norm_of_nonneg (by positivity :
            0 ≤ (Nat.factorial k : ℝ) * D ^ k)]
      _ ≤ ((Nat.factorial k : ℝ) * D ^ k) * ∑ i ∈ Finset.range (k + 1),
            ∑ β : Fin i → Fin d,
              ‖(schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).toLp 2 volume‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun β _ ↦ le_of_eq ?_))) (by positivity)
          have hsq : ‖(((schwartzCompDiff Φ
                (listCoordDerivOp (List.ofFn β) u)).memLp 2 volume).norm).toLp
                (fun x ↦ ‖schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u) x‖)‖ ^ 2 =
              ‖(schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).toLp 2 volume‖ ^ 2 := by
            rw [Lp.norm_def, Lp.norm_def,
              eLpNorm_congr_ae (MemLp.coeFn_toLp _),
              eLpNorm_congr_ae ((schwartzCompDiff Φ _).coeFn_toLp 2 volume),
              eLpNorm_norm _ (schwartzCompDiff Φ _).continuous.aestronglyMeasurable]
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      _ ≤ ((Nat.factorial k : ℝ) * D ^ k) * ∑ i ∈ Finset.range (k + 1),
            (d : ℝ) ^ i *
              (√((Nat.factorial d : ℝ) * D ^ d) * (2 * π) ^ i * ‖sobolevLp (r : ℝ) u‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          calc ∑ β : Fin i → Fin d,
                  ‖(schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).toLp 2 volume‖
              ≤ ∑ _β : Fin i → Fin d,
                  √((Nat.factorial d : ℝ) * D ^ d) * (2 * π) ^ i * ‖sobolevLp (r : ℝ) u‖ := by
                refine Finset.sum_le_sum fun β _ ↦ ?_
                have h1 := hl2_comp (listCoordDerivOp (List.ofFn β) u)
                have h2 := norm_listCoordDerivOp_L2_le (List.ofFn β) u
                simp only [List.length_ofFn] at h2
                have h3 : ‖sobolevLp (i : ℝ) u‖ ≤ ‖sobolevLp (r : ℝ) u‖ :=
                  norm_sobolevLp_mono (by exact_mod_cast hik.trans hk) u
                calc ‖(schwartzCompDiff Φ (listCoordDerivOp (List.ofFn β) u)).toLp 2 volume‖
                    ≤ √((Nat.factorial d : ℝ) * D ^ d) *
                        ((2 * π) ^ i * ‖sobolevLp (i : ℝ) u‖) :=
                      h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
                  _ ≤ √((Nat.factorial d : ℝ) * D ^ d) *
                        ((2 * π) ^ i * ‖sobolevLp (r : ℝ) u‖) := by gcongr
                  _ = _ := by ring
            _ = (d : ℝ) ^ i *
                  (√((Nat.factorial d : ℝ) * D ^ d) * (2 * π) ^ i * ‖sobolevLp (r : ℝ) u‖) := by
                simp [Finset.sum_const, Fintype.card_fin]
      _ = √((Nat.factorial d : ℝ) * D ^ d) * ((Nat.factorial k : ℝ) * D ^ k *
            ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
            ‖sobolevLp (r : ℝ) u‖ := by
          have hpull : ∑ i ∈ Finset.range (k + 1),
                (d : ℝ) ^ i *
                  (√((Nat.factorial d : ℝ) * D ^ d) * (2 * π) ^ i * ‖sobolevLp (r : ℝ) u‖) =
              (∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
                √((Nat.factorial d : ℝ) * D ^ d) * ‖sobolevLp (r : ℝ) u‖ := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull]; ring
  calc ‖sobolevLp (r : ℝ) v‖
      ≤ ((d + 1 : ℝ) ^ r) * (‖v.toLp 2 volume‖ +
          ∑ k ∈ Finset.Icc 1 r, ∑ f : Fin k → Fin d,
            ‖(listCoordDerivOp (List.ofFn f) v).toLp 2 volume‖) := norm_sobolevLp_nat_le r v
    _ ≤ ((d + 1 : ℝ) ^ r) * (√((Nat.factorial d : ℝ) * D ^ d) * ‖sobolevLp (r : ℝ) u‖ +
          ∑ k ∈ Finset.Icc 1 r, ∑ _f : Fin k → Fin d,
            √((Nat.factorial d : ℝ) * D ^ d) * ((Nat.factorial k : ℝ) * D ^ k *
              ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
              ‖sobolevLp (r : ℝ) u‖) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hv0 (Finset.sum_le_sum fun k hk ↦
          Finset.sum_le_sum fun f _ ↦ hderiv k (Finset.mem_Icc.mp hk).2 f)) (by positivity)
    _ = ((d + 1 : ℝ) ^ r * √((Nat.factorial d : ℝ) * D ^ d) *
          (1 + ∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * (Nat.factorial k : ℝ) * D ^ k *
            ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i)) *
          ‖sobolevLp (r : ℝ) u‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        have hsum : ∑ k ∈ Finset.Icc 1 r,
              (d : ℝ) ^ k * (√((Nat.factorial d : ℝ) * D ^ d) *
                ((Nat.factorial k : ℝ) * D ^ k *
                  ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
                ‖sobolevLp (r : ℝ) u‖) =
            √((Nat.factorial d : ℝ) * D ^ d) *
              (∑ k ∈ Finset.Icc 1 r, (d : ℝ) ^ k * (Nat.factorial k : ℝ) * D ^ k *
                ∑ i ∈ Finset.range (k + 1), (d : ℝ) ^ i * (2 * π) ^ i) *
              ‖sobolevLp (r : ℝ) u‖ := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring

/-- Uniform-in-`h ∈ (0, 1]` semiclassical `H_h^s` bound for pullback along any global
$C_b^\infty$-diffeomorphism `Φ`. -/
theorem exists_semiclassicalSobolevLp_compDiff_bound (Φ : GlobalCbDiff d) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ), 0 < h → h ≤ 1 →
      ∀ u : 𝓢(TauCeti.CoordinateSpace d, ℂ),
        ‖semiclassicalSobolevLp h s (schwartzCompDiff Φ u)‖ ≤
          C * ‖semiclassicalSobolevLp h s u‖ := by
  let k : ℤ := ⌊s⌋
  let R : ℕ := max k.natAbs (k + 1).natAbs
  have hD_ex : ∃ D : ℝ, 1 ≤ D ∧
      (∀ j, 1 ≤ j → j ≤ R + 1 → ∀ x, ‖iteratedFDeriv ℝ j Φ.toFun x‖ ≤ D) ∧
      (∀ j, 1 ≤ j → j ≤ R + 1 → ∀ y, ‖iteratedFDeriv ℝ j Φ.invFun y‖ ≤ D) := by
    have h1 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖iteratedFDeriv ℝ (j + 1) Φ.toFun x‖ ≤ C :=
      fun j ↦ Φ.bound_toFun (j + 1) (Nat.succ_pos j)
    have h2 : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ y, ‖iteratedFDeriv ℝ (j + 1) Φ.invFun y‖ ≤ C :=
      fun j ↦ Φ.bound_invFun (j + 1) (Nat.succ_pos j)
    choose C1 hC1_nn hC1 using h1
    choose C2 hC2_nn hC2 using h2
    let D : ℝ := 1 + (∑ j ∈ Finset.range (R + 1), C1 j) + ∑ j ∈ Finset.range (R + 1), C2 j
    have hs1 : 0 ≤ ∑ j ∈ Finset.range (R + 1), C1 j := Finset.sum_nonneg fun j _ ↦ hC1_nn j
    have hs2 : 0 ≤ ∑ j ∈ Finset.range (R + 1), C2 j := Finset.sum_nonneg fun j _ ↦ hC2_nn j
    refine ⟨D, by linarith, fun j hj1 hj2 x ↦ ?_, fun j hj1 hj2 y ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hle : C1 m ≤ ∑ i ∈ Finset.range (R + 1), C1 i :=
        Finset.single_le_sum (fun i _ ↦ hC1_nn i) (Finset.mem_range.mpr (by omega))
      linarith [hC1 m x]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hle : C2 m ≤ ∑ i ∈ Finset.range (R + 1), C2 i :=
        Finset.single_le_sum (fun i _ ↦ hC2_nn i) (Finset.mem_range.mpr (by omega))
      linarith [hC2 m y]
  obtain ⟨D, hD, hF_D, hInv_D⟩ := hD_ex
  let Kpos (r : ℕ) : ℝ :=
    (d + 1 : ℝ) ^ r * √((Nat.factorial d : ℝ) * D ^ d) *
      (1 + ∑ j ∈ Finset.Icc 1 r, (d : ℝ) ^ j * (Nat.factorial j : ℝ) * D ^ j *
        ∑ i ∈ Finset.range (j + 1), (d : ℝ) ^ i * (2 * π) ^ i)
  let Kmul (r : ℕ) : ℝ :=
    ((d + 1 : ℝ) ^ r * (1 + ∑ j ∈ Finset.Icc 1 r, (d : ℝ) ^ j * 2 ^ j *
      ∑ i ∈ Finset.range (j + 1), (d : ℝ) ^ (j - i) * (2 * π) ^ (j - i))) *
      ((Nat.factorial d : ℝ) * ((d + 1 : ℝ) ^ r * D ^ d))
  let K (m : ℤ) : ℝ := max (Kpos m.natAbs) (Kmul m.natAbs * Kpos m.natAbs)
  have hKpos_nn : ∀ r, 0 ≤ Kpos r := fun r ↦ by
    refine mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ by positivity)))
  have hKmul_nn : ∀ r, 0 ≤ Kmul r := fun r ↦ by
    refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ by positivity)))) (by positivity)
  have hK_nn : ∀ m, 0 ≤ K m := fun m ↦ le_trans (hKpos_nn m.natAbs) (le_max_left _ _)
  let Ctot : ℝ := max (K k) (K (k + 1))
  have hCtot_nn : 0 ≤ Ctot := le_trans (hK_nn k) (le_max_left _ _)
  refine ⟨Ctot, hCtot_nn, fun h hh hh1 u ↦ ?_⟩
  let Φh := Φ.scale h hh
  have hΦh_F : ∀ j, 1 ≤ j → j ≤ R + 1 → ∀ x, ‖iteratedFDeriv ℝ j Φh.toFun x‖ ≤ D :=
    fun j hj1 hj2 x ↦ (Φ.norm_iteratedFDeriv_scale_toFun_le hh hh1 hj1 x).trans (hF_D j hj1 hj2 _)
  have hΦh_Inv : ∀ j, 1 ≤ j → j ≤ R + 1 → ∀ y, ‖iteratedFDeriv ℝ j Φh.invFun y‖ ≤ D :=
    fun j hj1 hj2 y ↦
      (Φ.norm_iteratedFDeriv_scale_invFun_le hh hh1 hj1 y).trans (hInv_D j hj1 hj2 _)
  have hint_bd : ∀ m : ℤ, m.natAbs ≤ R → ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ‖sobolevLp (m : ℝ) (schwartzCompDiff Φh v)‖ ≤ K m * ‖sobolevLp (m : ℝ) v‖ := by
    intro m hm v
    rcases Int.natAbs_eq m with hpos | hneg
    · have hm_eq : (m : ℝ) = (m.natAbs : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hpos
      rw [hm_eq]
      have h1 := norm_sobolevLp_nat_compDiff_le m.natAbs Φh hD
        (fun j hj1 hj2 x ↦ hΦh_F j hj1 (by omega) x)
        (fun y ↦ by simpa [norm_iteratedFDeriv_one] using hΦh_Inv 1 le_rfl (by omega) y) v
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · have hm_eq : (m : ℝ) = -(m.natAbs : ℝ) := by
        simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hneg
      rw [hm_eq]
      let J : TauCeti.CoordinateSpace d → ℂ :=
        fun y ↦ (((|(fderiv ℝ Φh.invFun y).det| : ℝ) : ℂ))
      have hJ := det_fderiv_abs_bound_and_smooth Φh (r := m.natAbs) hD
        (fun j hj1 hj2 y ↦ hΦh_Inv j hj1 (by omega) y)
      let S : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace d, ℂ) :=
        (SchwartzMap.smulLeftCLM ℂ J).toLinearMap.comp (schwartzCompDiff Φh.symm)
      have hadj : ∀ w₁ w₂ : 𝓢(TauCeti.CoordinateSpace d, ℂ),
          ∫ x, schwartzCompDiff Φh w₁ x * w₂ x = ∫ y, w₁ y * S w₂ y := by
        intro w₁ w₂
        have hch := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
          MeasurableSet.univ
          (fun y _ ↦ (Φh.contDiff_invFun.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
          Φh.right_inv.injective.injOn (fun x ↦ w₁ (Φh.toFun x) * w₂ x)
        have himg : Φh.invFun '' Set.univ = Set.univ := by
          ext x; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨Φh.toFun x, Set.mem_univ _, Φh.left_inv x⟩⟩
        rw [himg, Measure.restrict_univ] at hch
        change ∫ x, w₁ (Φh.toFun x) * w₂ x = _
        rw [hch]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [S, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          SchwartzMap.smulLeftCLM_apply_apply hJ.1.hasTemperateGrowth,
          schwartzCompDiff_apply, GlobalCbDiff.symm_toFun, J, Φh.right_inv y,
          Complex.real_smul, smul_eq_mul]
        ring
      have hS_bd : ∀ w : 𝓢(TauCeti.CoordinateSpace d, ℂ),
          ‖sobolevLp (m.natAbs : ℝ) (S w)‖ ≤
            (Kmul m.natAbs * Kpos m.natAbs) * ‖sobolevLp (m.natAbs : ℝ) w‖ := fun w ↦ by
        have h1 := norm_sobolevLp_nat_mul_le m.natAbs J hJ.1.hasTemperateGrowth
          (M := (Nat.factorial d : ℝ) * ((d + 1 : ℝ) ^ m.natAbs * D ^ d)) (by positivity)
          (fun j hj y ↦ (hJ.2.2 j hj y).trans (by
            have hd1 : (1 : ℝ) ≤ (d + 1 : ℝ) := by exact_mod_cast Nat.succ_pos d
            gcongr))
          (schwartzCompDiff Φh.symm w)
        have h2 := norm_sobolevLp_nat_compDiff_le m.natAbs Φh.symm hD
          (fun j hj1 hj2 y ↦ hΦh_Inv j hj1 (by omega) y)
          (fun x ↦ by simpa [norm_iteratedFDeriv_one] using hΦh_F 1 le_rfl (by omega) x) w
        calc ‖sobolevLp (m.natAbs : ℝ) (S w)‖
            ≤ Kmul m.natAbs * ‖sobolevLp (m.natAbs : ℝ) (schwartzCompDiff Φh.symm w)‖ := h1
          _ ≤ Kmul m.natAbs * (Kpos m.natAbs * ‖sobolevLp (m.natAbs : ℝ) w‖) :=
              mul_le_mul_of_nonneg_left h2 (hKmul_nn _)
          _ = (Kmul m.natAbs * Kpos m.natAbs) * ‖sobolevLp (m.natAbs : ℝ) w‖ := by ring
      have hneg_bd := norm_sobolevLp_neg_le_of_adjoint (schwartzCompDiff Φh) S m.natAbs
        (mul_nonneg (hKmul_nn _) (hKpos_nn _)) hadj hS_bd v
      exact hneg_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let T : 𝓢(TauCeti.CoordinateSpace d, ℂ) →ₗ[ℂ] (TauCeti.CoordinateSpace d → ℂ) :=
    { toFun := fun v ζ ↦ (𝓕 (schwartzCompDiff Φh v)) ζ
      map_add' := fun v₁ v₂ ↦ by
        funext ζ
        change (𝓕 (schwartzCompDiff Φh (v₁ + v₂))) ζ =
          (𝓕 (schwartzCompDiff Φh v₁)) ζ + (𝓕 (schwartzCompDiff Φh v₂)) ζ
        rw [map_add, FourierTransform.fourier_add, add_apply]
      map_smul' := fun c v ↦ by
        funext ζ
        change (𝓕 (schwartzCompDiff Φh (c • v))) ζ =
          c * (𝓕 (schwartzCompDiff Φh v)) ζ
        rw [map_smul, FourierTransform.fourier_smul, smul_apply, smul_eq_mul] }
  have hT_int : ∀ m : ℤ, m.natAbs ≤ R → ∀ v : 𝓢(TauCeti.CoordinateSpace d, ℂ),
      ∃ f : Lp ℂ 2 (volume : Measure (TauCeti.CoordinateSpace d)),
        (f : TauCeti.CoordinateSpace d → ℂ) =ᵐ[volume]
          (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (((m : ℝ) - 0) / 2) : ℝ) : ℂ) * T v ζ) ∧
        ‖f‖ ≤ K m * ‖sobolevLp (m : ℝ) v‖ := fun m hm v ↦
    ⟨sobolevLp (m : ℝ) (schwartzCompDiff Φh v),
      by
        filter_upwards [sobolevLp_coeFn (m : ℝ) (schwartzCompDiff Φh v)] with ζ hζ
        change _ = (((1 + ‖ζ‖ ^ 2) ^ (((m : ℝ) - 0) / 2) : ℝ) : ℂ) *
          (𝓕 (schwartzCompDiff Φh v)) ζ
        simpa only [sub_zero] using hζ,
      hint_bd m hm v⟩
  obtain ⟨f, hfae, hfnorm⟩ := sobolev_interpolation_of_int T k 0 (hK_nn k) (hK_nn (k + 1))
    (fun v ↦ (𝓕 (schwartzCompDiff Φh v)).continuous.aestronglyMeasurable)
    (hT_int k (le_max_left _ _))
    (by simpa [Int.cast_add, Int.cast_one] using hT_int (k + 1) (le_max_right _ _))
    (Int.floor_le s) (Int.lt_floor_add_one s).le (dilateSchwartz h hh u)
  have hdil_eq : dilateSchwartz h hh (schwartzCompDiff Φ u) =
      schwartzCompDiff Φh (dilateSchwartz h hh u) := by
    ext z
    simp only [dilateSchwartz_apply, schwartzCompDiff_apply, Φh, GlobalCbDiff.scale_toFun,
      smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hf_eq : f = sobolevLp s (dilateSchwartz h hh (schwartzCompDiff Φ u)) := by
    apply Lp.ext
    rw [hdil_eq]
    filter_upwards [hfae, sobolevLp_coeFn s (schwartzCompDiff Φh (dilateSchwartz h hh u))]
      with ζ h1 h2
    simp only [sub_zero] at h1
    exact h1.trans h2.symm
  rw [norm_semiclassicalSobolevLp_eq_dilate h hh s, norm_semiclassicalSobolevLp_eq_dilate h hh s,
    ← hf_eq]
  refine hfnorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hθ0 : 0 ≤ s - (k : ℝ) := sub_nonneg.mpr (Int.floor_le s)
  have hθ1 : 0 ≤ (k : ℝ) + 1 - s := sub_nonneg.mpr (Int.lt_floor_add_one s).le
  calc (K k) ^ ((k : ℝ) + 1 - s) * (K (k + 1)) ^ (s - (k : ℝ))
      ≤ Ctot ^ ((k : ℝ) + 1 - s) * Ctot ^ (s - (k : ℝ)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = Ctot := by
        rcases eq_or_lt_of_le hCtot_nn with h0 | hpos
        · rw [← h0]
          by_cases hs0 : s = (k : ℝ)
          · rw [hs0]; simp
          · rw [Real.zero_rpow (sub_ne_zero.mpr hs0), mul_zero]
        · rw [← Real.rpow_add hpos, show (k : ℝ) + 1 - s + (s - (k : ℝ)) = 1 by ring,
            Real.rpow_one]


end PullbackBounds

end SemiclassicalAnalysis

end Microlocal
