/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.SubmultiplicativeRay

import PaperLib.Analysis.Subadditive.PositiveFekete
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Quotient Seminorm Rays, Non-Archimedean Stein–Weiss Interpolation, and Fekete Homogenization

Quotient seminorms along surjective linear maps, quotient commutation for submultiplicative rays
under optimal lifts, non-Archimedean Stein–Weiss interpolation for orthogonal Hermitian rays via
Hadamard's three-lines theorem, and Fekete homogenization of superadditive weights with multinomial
asymptotic ray bounds on graded algebras.

## Main declarations

* `Seminorm.quotientOfSurj`, `Seminorm.quotientOfSurj_def`, `Seminorm.quotientOfSurj_apply_le`,
  `Seminorm.le_quotientOfSurj_iff`: quotient seminorms along surjective linear maps.
* `Seminorm.nonarchRay_quotientOfSurj_le`, `Seminorm.nonarchRay_quotientOfSurj_eq_of_lift`,
  `Seminorm.hermitianRay_quotientOfSurj_le`: quotient submultiplicative-ray bounds, lift
  commutation, and non-Archimedean Stein–Weiss interpolation.
* `Seminorm.homogenizeWeight`, `Seminorm.homogenizeWeight_def`, `Seminorm.le_homogenizeWeight`,
  `Seminorm.homogenizeWeight_le`, `Seminorm.tendsto_homogenizeWeight`,
  `Seminorm.homogenizeWeight_mul_pow`, `Seminorm.homogenizeWeight_add_le`,
  `Seminorm.nonarchRay_pow_sum_le`, `Seminorm.tendsto_homogenizeRay_le`: Fekete homogenization,
  superadditivity, and multinomial graded-algebra ray bounds.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Module Set Topology
open scoped ComplexOrder InnerProductSpace NNReal Pointwise RealInnerProductSpace

namespace Seminorm

section Helpers

private lemma mul_sInf_le_of_forall {S : Set ℝ} (hS : S.Nonempty) {a b : ℝ} (ha : 0 ≤ a)
    (hle : ∀ r ∈ S, b ≤ a * r) : b ≤ a * sInf S := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain ⟨r₀, hr₀⟩ := hS; simpa using hle r₀ hr₀
  · rw [← div_le_iff₀' ha_pos]; exact le_csInf hS fun r hr ↦ (div_le_iff₀' ha_pos).mpr (hle r hr)

private lemma sInf_add_sInf_le {S₁ S₂ : Set ℝ} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) {b : ℝ}
    (hle : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₂, b ≤ r₁ + r₂) : b ≤ sInf S₁ + sInf S₂ := by
  have h : b - sInf S₁ ≤ sInf S₂ := le_csInf h₂ fun r₂ hr₂ ↦ sub_le_iff_le_add'.mpr
    (sub_le_iff_le_add.mp (le_csInf h₁ fun r₁ hr₁ ↦ sub_le_iff_le_add.mpr (hle r₁ hr₁ r₂ hr₂)))
  linarith

private lemma rayWeight_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V] (N : Seminorm ℂ V)
    (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (t : ℝ) (v : V) :
    0 ≤ Real.exp (-t * (χ v).untopD 0) * N v := mul_nonneg (Real.exp_pos _).le (apply_nonneg N v)

private lemma exp_neg_mul_untopD_le {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (χ₁ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₁)
    (χ₂ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V₂) {u : V₁} {v : V₂}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : χ₁ u ≤ χ₂ v) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * (χ₂ v).untopD 0) ≤ Real.exp (-t * (χ₁ u).untopD 0) := by
  lift χ₁ u to ℝ using (χ₁.map_ne_top_iff.mpr hu) with a
  lift χ₂ v to ℝ using (χ₂.map_ne_top_iff.mpr hv) with b
  have hab : a ≤ b := WithTop.coe_le_coe.mp h
  simp only [WithTop.untopD_coe]; exact Real.exp_le_exp.mpr (by nlinarith)

end Helpers

/-! ### Section 1: Quotient Seminorms and Non-Archimedean Stein–Weiss Interpolation -/

section QuotientAndSteinWeiss

section QuotientBasic
variable {𝕜 V W : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- The **quotient seminorm** `quotientOfSurj N q hq` induced on `W` along a surjective `𝕜`-linear
map `q : V →ₗ[𝕜] W`. -/
noncomputable def quotientOfSurj (N : Seminorm 𝕜 V) (q : V →ₗ[𝕜] W)
    (hq : Function.Surjective q) : Seminorm 𝕜 W :=
  Seminorm.ofSMulLE (fun w ↦ sInf {r : ℝ | ∃ v : V, q v = w ∧ r = N v})
    (by
      have hnn : ∀ r ∈ {r : ℝ | ∃ v : V, q v = 0 ∧ r = N v}, 0 ≤ r := by
        rintro r ⟨v, -, rfl⟩; exact apply_nonneg N v
      exact le_antisymm ((csInf_le ⟨0, hnn⟩ ⟨0, map_zero q, rfl⟩).trans_eq (map_zero N))
        (Real.sInf_nonneg hnn))
    (fun w₁ w₂ ↦ by
      obtain ⟨u₁, hu₁⟩ := hq w₁; obtain ⟨u₂, hu₂⟩ := hq w₂
      refine sInf_add_sInf_le ?_ ?_ ?_
      · exact ⟨_, u₁, hu₁, rfl⟩
      · exact ⟨_, u₂, hu₂, rfl⟩
      rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
      calc sInf {r : ℝ | ∃ v : V, q v = w₁ + w₂ ∧ r = N v}
          ≤ N (v₁ + v₂) := csInf_le ⟨0, by rintro r ⟨v, -, rfl⟩; exact apply_nonneg N v⟩
              ⟨v₁ + v₂, by rw [map_add, hv₁, hv₂], rfl⟩
        _ ≤ N v₁ + N v₂ := map_add_le_add N v₁ v₂)
    (fun c w ↦ by
      obtain ⟨u, hu⟩ := hq w
      refine mul_sInf_le_of_forall ?_ (norm_nonneg c) ?_
      · exact ⟨_, u, hu, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      calc sInf {r : ℝ | ∃ v : V, q v = c • w ∧ r = N v}
          ≤ N (c • v) := csInf_le ⟨0, by rintro r ⟨v, -, rfl⟩; exact apply_nonneg N v⟩
              ⟨c • v, by rw [map_smul, hv], rfl⟩
        _ = ‖c‖ * N v := map_smul_eq_mul N c v)

/-- Definitional unfolding of `Seminorm.quotientOfSurj`. -/
theorem quotientOfSurj_def (N : Seminorm 𝕜 V) (q : V →ₗ[𝕜] W)
    (hq : Function.Surjective q) (w : W) :
    quotientOfSurj N q hq w = sInf {r : ℝ | ∃ v : V, q v = w ∧ r = N v} := rfl

/-- Quotient seminorm contraction: `quotientOfSurj N q hq (q v) ≤ N v`. -/
theorem quotientOfSurj_apply_le (N : Seminorm 𝕜 V) (q : V →ₗ[𝕜] W)
    (hq : Function.Surjective q) (v : V) : quotientOfSurj N q hq (q v) ≤ N v :=
  csInf_le ⟨0, by rintro r ⟨u, -, rfl⟩; exact apply_nonneg N u⟩ ⟨v, rfl, rfl⟩

/-- Characterization of `N_W ≤ quotientOfSurj N q hq`: `∀ v : V, N_W (q v) ≤ N v`. -/
theorem le_quotientOfSurj_iff (N : Seminorm 𝕜 V) (N_W : Seminorm 𝕜 W) (q : V →ₗ[𝕜] W)
    (hq : Function.Surjective q) : N_W ≤ quotientOfSurj N q hq ↔ ∀ v : V, N_W (q v) ≤ N v := by
  refine ⟨fun h v ↦ (h (q v)).trans (quotientOfSurj_apply_le N q hq v), fun h w ↦ ?_⟩
  obtain ⟨u, hu⟩ := hq w
  exact le_csInf ⟨N u, ⟨u, hu, rfl⟩⟩ fun _ ⟨v, hv, hr⟩ ↦ hr ▸ hv ▸ h v

end QuotientBasic

section SteinWeiss
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- **Quotient inequality for submultiplicative rays**: for all `t ≥ 0`,
`nonarchRay (quotientOfSurj N q hq) χ_W t ≤ quotientOfSurj (nonarchRay N χ t) q hq`. -/
theorem nonarchRay_quotientOfSurj_le (N : Seminorm ℂ V) (q : V →ₗ[ℂ] W)
    (hq : Function.Surjective q) (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V)
    (χ_W : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) W)
    (hχ : ∀ w : W, χ_W w = ⨆ v : {v : V // q v = w}, χ v.1) {t : ℝ} (ht : 0 ≤ t) :
    nonarchRay (quotientOfSurj N q hq) χ_W t ≤ quotientOfSurj (nonarchRay N χ t) q hq := by
  rw [le_quotientOfSurj_iff]; intro v
  refine le_nonarchRay N χ t fun n f hv ↦
    (nonarchRay_le_sum_mul (quotientOfSurj N q hq) χ_W t (fun i ↦ q (f i))
      (by rw [hv, map_sum])).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hqi : q (f i) = 0
  · rw [hqi, map_zero (quotientOfSurj N q hq), mul_zero]; exact rayWeight_nonneg N χ t (f i)
  · have hfi : f i ≠ 0 := fun h0 ↦ hqi (by simp [h0])
    have hχ_le : χ (f i) ≤ χ_W (q (f i)) := by
      rw [hχ (q (f i))]; exact le_ciSup (f := fun v : {v : V // q v = q (f i)} ↦ χ v.1)
        (OrderTop.bddAbove _) ⟨f i, rfl⟩
    exact mul_le_mul (exp_neg_mul_untopD_le χ χ_W hfi hqi hχ_le ht)
      (quotientOfSurj_apply_le N q hq (f i)) (apply_nonneg _ _) (Real.exp_pos _).le

/-- Exact quotient commutation for `nonarchRay` under simultaneous optimal lifts. -/
theorem nonarchRay_quotientOfSurj_eq_of_lift (N : Seminorm ℂ V) (q : V →ₗ[ℂ] W)
    (hq : Function.Surjective q) (χ : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V)
    (χ_W : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) W)
    (hχ : ∀ w : W, χ_W w = ⨆ v : {v : V // q v = w}, χ v.1)
    (hlift : ∀ w : W, ∃ v : V, q v = w ∧ N v ≤ quotientOfSurj N q hq w ∧ χ_W w ≤ χ v)
    {t : ℝ} (ht : 0 ≤ t) :
    nonarchRay (quotientOfSurj N q hq) χ_W t = quotientOfSurj (nonarchRay N χ t) q hq := by
  refine le_antisymm (nonarchRay_quotientOfSurj_le N q hq χ χ_W hχ ht) fun w ↦ ?_
  refine le_nonarchRay (quotientOfSurj N q hq) χ_W t fun n g hwg ↦ ?_
  choose s hqs hsN hsχ using hlift
  let f : Fin n → V := fun i ↦ @ite V (g i = 0) (Classical.propDecidable _) 0 (s (g i))
  have hqf : q (∑ i, f i) = w := by
    rw [map_sum, hwg]; exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hgi : g i = 0 <;> simp [f, hgi, hqs]
  refine (hqf ▸ quotientOfSurj_apply_le (nonarchRay N χ t) q hq (∑ i, f i)).trans
    ((nonarchRay_le_sum_mul N χ t f rfl).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  by_cases hgi : g i = 0
  · simp [f, hgi]
  · have hsne : s (g i) ≠ 0 := fun h0 ↦ hgi (by simpa [hqs] using congrArg q h0)
    simpa [f, hgi] using mul_le_mul (exp_neg_mul_untopD_le χ_W χ hgi hsne (hsχ (g i)) ht)
      (hsN (g i)) (apply_nonneg N _) (Real.exp_pos _).le

private lemma hermitianRay_hadamard_step {n m : ℕ}
    (b_V : Module.Basis (Fin n) ℂ V) (b_W : Module.Basis (Fin m) ℂ W) (q : V →ₗ[ℂ] W)
    (α : Fin n → ℝ) (β : Fin m → ℝ) {t h C : ℝ} (ht : 0 < t) (hth : t < h) (hC : 0 ≤ C)
    (h0 : ∀ u : V, hermitianBasisSeminorm b_W (fun _ ↦ 1) (q u) ≤
      hermitianBasisSeminorm b_V (fun _ ↦ 1) u)
    (hh : ∀ u : V, hermitianBasisSeminorm b_W (fun j ↦ Real.exp (-h * β j)) (q u) ≤
      C * hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-h * α i)) u) (v : V) :
    hermitianBasisSeminorm b_W (fun j ↦ Real.exp (-t * β j)) (q v) ≤
      C ^ (t / h) * hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-t * α i)) v := by
  let H₀_t : ℝ → Seminorm ℂ V := fun s ↦ hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-s * α i))
  let H₁_t : ℝ → Seminorm ℂ W := fun s ↦ hermitianBasisSeminorm b_W (fun j ↦ Real.exp (-s * β j))
  by_cases hv0 : H₀_t t v = 0
  · have hvz : v = 0 :=
      (isDefinite_hermitianBasisSeminorm b_V fun _ ↦ (Real.exp_pos _).ne') v hv0
    subst hvz; simp
  · have hH₀t_pos : 0 < H₀_t t v := lt_of_le_of_ne (apply_nonneg (H₀_t t) v) (Ne.symm hv0)
    by_cases hqw0 : H₁_t t (q v) = 0
    · change H₁_t t (q v) ≤ C ^ (t / h) * H₀_t t v; rw [hqw0]; positivity
    · have hqw_pos : 0 < H₁_t t (q v) :=
        lt_of_le_of_ne (apply_nonneg (H₁_t t) (q v)) (Ne.symm hqw0)
      let w_vec : Fin m → ℂ := fun j ↦ ((Real.exp (-t * β j) : ℝ) : ℂ) * b_W.repr (q v) j
      have hS_sq : H₁_t t (q v) ^ 2 = ∑ j : Fin m, ‖w_vec j‖ ^ 2 := by
        rw [hermitianBasisSeminorm_sq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [w_vec, Complex.norm_exp]
      let u : Fin m → ℂ := fun j ↦ star (w_vec j) / (H₁_t t (q v) : ℂ)
      have hu_sq : ∑ j : Fin m, ‖u j‖ ^ 2 = 1 := by
        have hdiv (j : Fin m) : ‖u j‖ ^ 2 = ‖w_vec j‖ ^ 2 / H₁_t t (q v) ^ 2 := by
          simp [u, Complex.norm_real, Real.norm_of_nonneg hqw_pos.le, div_pow]
        simp_rw [hdiv, ← Finset.sum_div, ← hS_sq, div_self (sq_pos_of_pos hqw_pos).ne']
      let c_vec : Fin n → ℂ := fun i ↦ ((Real.exp (-t * α i) : ℝ) : ℂ) * b_V.repr v i
      have hc_sq : H₀_t t v ^ 2 = ∑ i : Fin n, ‖c_vec i‖ ^ 2 := by
        rw [hermitianBasisSeminorm_sq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [c_vec, Complex.norm_exp]
      let f : ℂ → ℂ := fun z ↦ ∑ j : Fin m, ∑ i : Fin n,
        u j * b_W.repr (q (b_V i)) j * c_vec i * Complex.exp (z * ((α i - β j : ℝ) : ℂ))
      have hf_diff : Differentiable ℂ f := Differentiable.fun_sum fun _ _ ↦
        Differentiable.fun_sum fun _ _ ↦ ((differentiable_id.mul_const _).cexp).const_mul _
      have hf_bdd :
          BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 h) := by
        refine ⟨∑ j : Fin m, ∑ i : Fin n,
          ‖u j * b_W.repr (q (b_V i)) j * c_vec i‖ * Real.exp (h * |α i - β j|), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        simp only [Complex.HadamardThreeLines.verticalClosedStrip, mem_preimage, mem_Icc] at hz
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
        rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul, abs_of_nonneg hz.1]; gcongr; exact hz.2))) (norm_nonneg _)
      let vz : ℂ → V := fun z ↦ ∑ i : Fin n, (Complex.exp (z * (α i : ℂ)) * c_vec i) • b_V i
      have hf_line (z : ℂ) : ‖f z‖ ≤ H₁_t z.re (q (vz z)) := by
        have hrep_qz (j : Fin m) : b_W.repr (q (vz z)) j =
            ∑ i : Fin n, (Complex.exp (z * (α i : ℂ)) * c_vec i) * b_W.repr (q (b_V i)) j := by
          simp [vz, map_sum, map_smul, smul_eq_mul]
        have hf_eq : f z = ∑ j : Fin m,
            (u j * Complex.exp (-z * (β j : ℂ))) * b_W.repr (q (vz z)) j := by
          simp_rw [hrep_qz, Finset.mul_sum]; dsimp [f]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show z * ((α i - β j : ℝ) : ℂ) = z * (α i : ℂ) + -(z * (β j : ℂ)) by push_cast; ring,
            Complex.exp_add, neg_mul]; ring
        rw [hf_eq]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin m ↦ ‖u j‖)
          (fun j : Fin m ↦ Real.exp (-z.re * β j) * ‖b_W.repr (q (vz z)) j‖)
        rw [hu_sq, one_mul, ← hermitianBasisSeminorm_sq] at hcs
        have hsum_le : ∑ j : Fin m, ‖u j‖ * (Real.exp (-z.re * β j) * ‖b_W.repr (q (vz z)) j‖) ≤
            H₁_t z.re (q (vz z)) := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)]
          exact (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_sq (apply_nonneg _ _))
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hsum_le)
        rw [norm_mul, norm_mul, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul, mul_assoc]
      have hHz (z : ℂ) : H₀_t z.re (vz z) = H₀_t t v := by
        rw [hermitianBasisSeminorm_apply]
        have hterm (i : Fin n) :
            (Real.exp (-z.re * α i) * ‖b_V.repr (vz z) i‖) ^ 2 = ‖c_vec i‖ ^ 2 := by
          have hrep : b_V.repr (vz z) i = Complex.exp (z * (α i : ℂ)) * c_vec i := by
            dsimp [vz]; rw [map_sum, Finset.sum_apply']
            simp [map_smul, Finsupp.single_apply]
          rw [hrep, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero, ← mul_assoc, ← Real.exp_add,
            show -z.re * α i + z.re * α i = 0 by ring, Real.exp_zero, one_mul]
        simp_rw [hterm, ← hc_sq, Real.sqrt_sq hH₀t_pos.le]
      have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
        (lt_trans ht hth) (⟨by simp [ht.le], by simp [hth.le]⟩ :
          (t : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 h)
        hf_diff.diffContOnCl hf_bdd
        (fun z hz ↦ (hf_line z).trans (by
          change H₁_t z.re (q (vz z)) ≤ 1 * H₀_t t v
          rw [one_mul, ← hHz z, show z.re = 0 from hz]; simpa [H₀_t, H₁_t] using h0 (vz z)))
        (fun z hz ↦ (hf_line z).trans (by
          change H₁_t z.re (q (vz z)) ≤ C * H₀_t t v
          rw [← hHz z, show z.re = h from hz]; exact hh (vz z)))
      have hft_eq : f (t : ℂ) = (H₁_t t (q v) : ℂ) := by
        have hrep_qv (j : Fin m) : b_W.repr (q v) j =
            ∑ i : Fin n, b_V.repr v i * b_W.repr (q (b_V i)) j := by
          conv_lhs => rw [← b_V.sum_repr v, map_sum]; simp [map_smul, smul_eq_mul]
        calc f (t : ℂ)
            = ∑ j : Fin m, u j * ((Real.exp (-t * β j) : ℝ) : ℂ) *
                ∑ i : Fin n, b_V.repr v i * b_W.repr (q (b_V i)) j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hexp_t : ((Real.exp (-t * α i) : ℝ) : ℂ) *
                  Complex.exp ((t : ℂ) * ((α i - β j : ℝ) : ℂ)) =
                  ((Real.exp (-t * β j) : ℝ) : ℂ) := by
                rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_exp]
                congr 1; push_cast; ring
              dsimp [c_vec]
              calc u j * b_W.repr (q (b_V i)) j * (((Real.exp (-t * α i) : ℝ) : ℂ) *
                    b_V.repr v i) * Complex.exp ((t : ℂ) * ((α i - β j : ℝ) : ℂ))
                  = u j * (((Real.exp (-t * α i) : ℝ) : ℂ) *
                      Complex.exp ((t : ℂ) * ((α i - β j : ℝ) : ℂ))) *
                      (b_V.repr v i * b_W.repr (q (b_V i)) j) := by ring
                _ = u j * ((Real.exp (-t * β j) : ℝ) : ℂ) *
                      (b_V.repr v i * b_W.repr (q (b_V i)) j) := by rw [hexp_t]
          _ = ((∑ j : Fin m, ‖w_vec j‖ ^ 2 : ℝ) : ℂ) / (H₁_t t (q v) : ℂ) := by
              simp_rw [← hrep_qv, u, div_mul_eq_mul_div, ← Finset.sum_div]
              push_cast; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Complex.conj_mul', ← Complex.star_def]
              dsimp [w_vec]; simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
              ring
          _ = (H₁_t t (q v) : ℂ) := by
              rw [← hS_sq, Complex.ofReal_pow, sq,
                mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hqw0)]
      rw [hft_eq, Complex.norm_real, Real.norm_of_nonneg hqw_pos.le] at hhad
      refine hhad.trans_eq ?_
      simp only [Complex.ofReal_re, sub_zero, one_mul, Real.mul_rpow hC hH₀t_pos.le]
      rw [mul_left_comm, ← Real.rpow_add hH₀t_pos, sub_add_cancel, Real.rpow_one]

/-- **Non-Archimedean Stein–Weiss interpolation**: if `H₁ ≤ quotientOfSurj H₀ q hq` and
`∀ v, χ_V v ≤ χ_W (q v)`, then for all `t ≥ 0`, `H₁_t ≤ quotientOfSurj H₀_t q hq`. -/
theorem hermitianRay_quotientOfSurj_le {n m : ℕ}
    (b_V : Module.Basis (Fin n) ℂ V) (b_W : Module.Basis (Fin m) ℂ W)
    (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    (χ_V : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) V) (hχV : χ_V.Diagonalizes b_V)
    (χ_W : NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) W) (hχW : χ_W.Diagonalizes b_W)
    (hH : hermitianBasisSeminorm b_W (fun _ ↦ 1) ≤
      quotientOfSurj (hermitianBasisSeminorm b_V (fun _ ↦ 1)) q hq)
    (hχ : ∀ v : V, χ_V v ≤ χ_W (q v)) {t : ℝ} (ht : 0 ≤ t) :
    hermitianBasisSeminorm b_W (fun j ↦ Real.exp (-t * (χ_W (b_W j)).untopD 0)) ≤
      quotientOfSurj
        (hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-t * (χ_V (b_V i)).untopD 0))) q hq := by
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b_V
  have : FiniteDimensional ℂ W := Module.Finite.of_basis b_W
  rw [le_quotientOfSurj_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · intro v
    have : Subsingleton W :=
      Module.finrank_zero_iff.mp (by rw [Module.finrank_eq_card_basis b_W]; simp)
    simp [Subsingleton.elim (q v) 0]
  · have hn_pos : 0 < n := by
      by_contra hn0; rw [not_lt, Nat.le_zero] at hn0; subst hn0
      have : Subsingleton V :=
        Module.finrank_zero_iff.mp (by rw [Module.finrank_eq_card_basis b_V]; simp)
      obtain ⟨v, hv⟩ := hq (b_W ⟨0, hm_pos⟩)
      rw [Subsingleton.elim v 0, map_zero] at hv; exact b_W.ne_zero ⟨0, hm_pos⟩ hv.symm
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using (le_quotientOfSurj_iff _ _ q hq).mp hH
    · let H₀ := hermitianBasisSeminorm b_V (fun _ ↦ 1)
      let H₁ := hermitianBasisSeminorm b_W (fun _ ↦ 1)
      have hH₀_def : H₀.IsDefinite := isDefinite_hermitianBasisSeminorm b_V fun _ ↦ one_ne_zero
      have hH₁_def : H₁.IsDefinite := isDefinite_hermitianBasisSeminorm b_W fun _ ↦ one_ne_zero
      have hcoarse (s : ℝ) (hs : 0 ≤ s) (v : V) :
          hermitianBasisSeminorm b_W (fun j ↦ Real.exp (-s * (χ_W (b_W j)).untopD 0)) (q v) ≤
            ((m * n : ℕ) : ℝ) *
              hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-s * (χ_V (b_V i)).untopD 0)) v := by
        let wW : Fin m → ℝ := fun j ↦ Real.exp (-s * (χ_W (b_W j)).untopD 0)
        let wV : Fin n → ℝ := fun i ↦ Real.exp (-s * (χ_V (b_V i)).untopD 0)
        have h1 : hermitianBasisSeminorm b_W wW (q v) ≤ (m : ℝ) * nonarchRay H₁ χ_W s (q v) :=
          (le_exp_supDist_mul (hH₁_def.nonarchRay χ_W s)
            (isDefinite_hermitianBasisSeminorm b_W (w := wW) fun _ ↦ (Real.exp_pos _).ne')
            (q v)).trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
              (supDist_nonarchRay_le hm_pos b_W H₁ hH₁_def χ_W hχW hs)).trans_eq (by
                rw [supDist_self, zero_add, Real.exp_log (Nat.cast_pos.mpr hm_pos)]))
              (apply_nonneg _ _))
        have h2 : nonarchRay H₁ χ_W s (q v) ≤ nonarchRay H₀ χ_V s v := by
          refine le_nonarchRay H₀ χ_V s fun k f hfv ↦
            (nonarchRay_le_sum_mul H₁ χ_W s (fun i ↦ q (f i))
              (by rw [hfv, map_sum])).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          by_cases hqi : q (f i) = 0
          · rw [hqi, map_zero H₁, mul_zero]; exact rayWeight_nonneg H₀ χ_V s (f i)
          · have hfi : f i ≠ 0 := fun h0 ↦ hqi (by simp [h0])
            exact mul_le_mul (exp_neg_mul_untopD_le χ_V χ_W hfi hqi (hχ (f i)) hs)
              ((le_quotientOfSurj_iff H₀ H₁ q hq).mp hH (f i))
              (apply_nonneg H₁ _) (Real.exp_pos _).le
        have h3 : nonarchRay H₀ χ_V s v ≤ (n : ℝ) * hermitianBasisSeminorm b_V wV v := by
          have hexp := exp_neg_supDist_mul_le (hH₀_def.nonarchRay χ_V s)
            (isDefinite_hermitianBasisSeminorm b_V (w := wV) fun _ ↦ (Real.exp_pos _).ne') v
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hexp
          exact hexp.trans (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr
            (supDist_nonarchRay_le hn_pos b_V H₀ hH₀_def χ_V hχV hs)).trans_eq (by
              rw [supDist_self, zero_add, Real.exp_log (Nat.cast_pos.mpr hn_pos)]))
            (apply_nonneg _ _))
        calc hermitianBasisSeminorm b_W wW (q v)
            ≤ (m : ℝ) * ((n : ℝ) * hermitianBasisSeminorm b_V wV v) :=
              h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg m))
          _ = ((m * n : ℕ) : ℝ) * hermitianBasisSeminorm b_V wV v := by push_cast; ring
      intro v
      let H₀_v := hermitianBasisSeminorm b_V (fun i ↦ Real.exp (-t * (χ_V (b_V i)).untopD 0)) v
      have hmn_pos : (0 : ℝ) < (m * n : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hm_pos hn_pos)
      have htend : Tendsto (fun h : ℝ ↦ (((m * n : ℕ) : ℝ) ^ (t / h)) * H₀_v)
          atTop (𝓝 (1 * H₀_v)) := by
        simpa using ((Real.continuousAt_const_rpow hmn_pos.ne').tendsto.comp
          (tendsto_const_nhds.div_atTop tendsto_id)).mul_const H₀_v
      refine (tendsto_le_of_eventuallyLE tendsto_const_nhds htend
        (eventually_atTop.mpr ⟨t + 1, fun h hh ↦ hermitianRay_hadamard_step b_V b_W q
          (fun i ↦ (χ_V (b_V i)).untopD 0) (fun j ↦ (χ_W (b_W j)).untopD 0)
          ht_pos (by linarith) hmn_pos.le ((le_quotientOfSurj_iff H₀ H₁ q hq).mp hH)
          (hcoarse h (by linarith)) v⟩)).trans_eq (one_mul _)

end SteinWeiss

end QuotientAndSteinWeiss

/-! ### Section 2: Fekete Homogenization and Multinomial Estimate -/

section FeketeHomogenization

section HomogenizeWeight
variable {A : Type*}

/-- Fekete homogenization of a superadditive weight family `w : ℕ → A → ℝ` on a monoid `A`. -/
noncomputable def homogenizeWeight [Monoid A] (w : ℕ → A → ℝ) (k : ℕ) (x : A) : ℝ :=
  sSup ((fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) '' Set.Ici 1)

/-- Definitional unfolding of `Seminorm.homogenizeWeight`. -/
theorem homogenizeWeight_def [Monoid A] (w : ℕ → A → ℝ) (k : ℕ) (x : A) :
    homogenizeWeight w k x = sSup ((fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) '' Set.Ici 1) := rfl

private lemma bddAbove_homogenizeWeight_on [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    {k : ℕ} (x : A) (hw_bdd : ∀ m, 1 ≤ m → w (m * k) (x ^ m) ≤ M * ((m * k : ℕ) : ℝ)) :
    BddAbove ((fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) '' Set.Ici 1) := by
  refine ⟨M * k, ?_⟩; rintro _ ⟨m, hm, rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]; exact (hw_bdd m hm).trans_eq (by push_cast; ring)

/-- Monotonicity of Fekete homogenization: `w k x ≤ homogenizeWeight w k x` for `1 ≤ k`. -/
theorem le_homogenizeWeight [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    (hw_bdd : ∀ k x, 1 ≤ k → w k x ≤ M * k) {k : ℕ} (hk : 1 ≤ k) (x : A) :
    w k x ≤ homogenizeWeight w k x :=
  le_csSup (bddAbove_homogenizeWeight_on x fun m hm ↦ hw_bdd (m * k) (x ^ m) (Nat.mul_pos hm hk))
    ⟨1, Set.mem_Ici.mpr le_rfl, by simp⟩

/-- Linear upper bound on `homogenizeWeight`: `homogenizeWeight w k x ≤ M * k` for `1 ≤ k`. -/
theorem homogenizeWeight_le [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    (hw_bdd : ∀ k x, 1 ≤ k → w k x ≤ M * k) {k : ℕ} (hk : 1 ≤ k) (x : A) :
    homogenizeWeight w k x ≤ M * (k : ℝ) := by
  refine csSup_le ⟨w k x, 1, Set.mem_Ici.mpr le_rfl, by simp⟩ ?_
  rintro _ ⟨m, hm, rfl⟩; rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  exact (hw_bdd (m * k) (x ^ m) (Nat.mul_pos hm hk)).trans_eq (by push_cast; ring)

private lemma tendsto_homogenizeWeight_on_pow [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    {k : ℕ} (x : A)
    (hw_pow : ∀ m n, 1 ≤ m → 1 ≤ n →
      w (m * k) (x ^ m) + w (n * k) (x ^ n) ≤ w ((m + n) * k) (x ^ (m + n)))
    (hw_bdd : ∀ m, 1 ≤ m → w (m * k) (x ^ m) ≤ M * ((m * k : ℕ) : ℝ)) :
    Tendsto (fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) atTop (𝓝 (homogenizeWeight w k x)) := by
  let a : ℕ → ℝ := fun m ↦ -w (m * k) (x ^ m)
  have ha_pos : Subadditive.PosSubadditive a := fun m n hm hn ↦ by
    dsimp [a]; linarith [hw_pow m n hm hn]
  have ha_bdd : ∀ m : ℕ, 1 ≤ m → (-M * k) * (m : ℝ) ≤ a m ∧ a m ≤ a 1 * (m : ℝ) :=
    fun m hm ↦ ⟨by dsimp [a]; have h := hw_bdd m hm; push_cast at h; linarith,
      by simpa [a, mul_comm] using ha_pos.apply_mul_le hm le_rfl⟩
  obtain ⟨L, _, hL⟩ := Subadditive.tendsto_div_of_pos_of_bdd ha_pos ha_bdd
  have hneg_L : Tendsto (fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) atTop (𝓝 (-L)) := by
    simpa [a, neg_div] using hL.neg
  have hL_eq : homogenizeWeight w k x = -L := le_antisymm
    (csSup_le ⟨w k x, 1, Set.mem_Ici.mpr le_rfl, by simp⟩ fun _ ⟨m, hm, hr⟩ ↦ hr ▸ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hsub : ∀ n : ℕ, 1 ≤ n → w (m * k) (x ^ m) / (m : ℝ) ≤
          w ((n * m) * k) (x ^ (n * m)) / ((n * m : ℕ) : ℝ) := fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hmul := ha_pos.apply_mul_le hn hm; dsimp [a] at hmul; push_cast
        rw [div_le_div_iff₀ hm_pos (mul_pos hn_pos hm_pos)]; nlinarith
      exact ge_of_tendsto (hneg_L.comp (tendsto_atTop_atTop.mpr fun N ↦
        ⟨N, fun n hn ↦ le_mul_of_le_of_one_le hn hm⟩)) (eventually_atTop.mpr ⟨1, hsub⟩))
    (le_of_tendsto hneg_L (eventually_atTop.mpr ⟨1, fun m (hm : 1 ≤ m) ↦
      le_csSup (bddAbove_homogenizeWeight_on x hw_bdd) ⟨m, Set.mem_Ici.mpr hm, rfl⟩⟩))
  rwa [hL_eq]

/-- **Fekete convergence for superadditive weights**:
`w (m * k) (x ^ m) / m → homogenizeWeight w k x`. -/
theorem tendsto_homogenizeWeight [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    (hw_add : ∀ m n x y, 1 ≤ m → 1 ≤ n → w m x + w n y ≤ w (m + n) (x * y))
    (hw_bdd : ∀ k x, 1 ≤ k → w k x ≤ M * k) {k : ℕ} (hk : 1 ≤ k) (x : A) :
    Tendsto (fun m : ℕ ↦ w (m * k) (x ^ m) / (m : ℝ)) atTop (𝓝 (homogenizeWeight w k x)) :=
  tendsto_homogenizeWeight_on_pow x (fun m n hm hn ↦ by
    rw [add_mul, pow_add]
    exact hw_add (m * k) (n * k) (x ^ m) (x ^ n) (Nat.mul_pos hm hk) (Nat.mul_pos hn hk))
    (fun m hm ↦ hw_bdd (m * k) (x ^ m) (Nat.mul_pos hm hk))

/-- Positive-integer homogeneity of Fekete homogenization. -/
theorem homogenizeWeight_mul_pow [Monoid A] {w : ℕ → A → ℝ} {M : ℝ}
    (hw_add : ∀ m n x y, 1 ≤ m → 1 ≤ n → w m x + w n y ≤ w (m + n) (x * y))
    (hw_bdd : ∀ k x, 1 ≤ k → w k x ≤ M * k) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (x : A) :
    homogenizeWeight w (m * k) (x ^ m) = (m : ℝ) * homogenizeWeight w k x := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine tendsto_nhds_unique (tendsto_homogenizeWeight hw_add hw_bdd (Nat.mul_pos hm hk) (x ^ m))
    ((((tendsto_homogenizeWeight hw_add hw_bdd hk x).comp (tendsto_atTop_atTop.mpr fun N ↦
      ⟨N, fun n hn ↦ le_mul_of_le_of_one_le hn hm⟩)).const_mul (m : ℝ)).congr'
      ((eventually_ge_atTop 1).mono fun n _ ↦ by
        dsimp only [Function.comp_apply]; rw [mul_assoc, pow_mul']; push_cast
        field_simp [hm_pos.ne']))

/-- Superadditivity of `homogenizeWeight` on a commutative monoid. -/
theorem homogenizeWeight_add_le [CommMonoid A] {w : ℕ → A → ℝ} {M : ℝ}
    (hw_add : ∀ m n x y, 1 ≤ m → 1 ≤ n → w m x + w n y ≤ w (m + n) (x * y))
    (hw_bdd : ∀ k x, 1 ≤ k → w k x ≤ M * k) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x y : A) :
    homogenizeWeight w k x + homogenizeWeight w l y ≤ homogenizeWeight w (k + l) (x * y) := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_homogenizeWeight hw_add hw_bdd hk x).add
      (tendsto_homogenizeWeight hw_add hw_bdd hl y))
    (tendsto_homogenizeWeight hw_add hw_bdd (hk.trans (Nat.le_add_right k l)) (x * y))
    ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  change w (m * k) (x ^ m) / (m : ℝ) + w (m * l) (y ^ m) / (m : ℝ) ≤
    w (m * (k + l)) ((x * y) ^ m) / (m : ℝ)
  rw [← add_div, mul_add, mul_pow]
  exact div_le_div_of_nonneg_right
    (hw_add (m * k) (m * l) (x ^ m) (y ^ m) (Nat.mul_pos hm hk) (Nat.mul_pos hm hl))
    (Nat.cast_nonneg m)

end HomogenizeWeight

section GradedAlgebraEstimate
variable {A : Type*} [CommRing A] [Algebra ℂ A]

private lemma seminorm_prod_pow_le {ι : Type*} (N_A : ℕ → Seminorm ℂ A)
    (hN_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → N_A (p + q) (a * b) ≤ N_A p a * N_A q b)
    {d : ℕ} (hd : 1 ≤ d) (f : ι → A) (s : Finset ι) (hs : s.Nonempty)
    (α : ι → ℕ) (hα : ∀ i ∈ s, 1 ≤ α i) :
    N_A ((∑ i ∈ s, α i) * d) (∏ i ∈ s, f i ^ α i) ≤ ∏ i ∈ s, N_A d (f i) ^ α i := by
  have hpow (x : A) (r : ℕ) (hr : 1 ≤ r) : N_A (r * d) (x ^ r) ≤ N_A d x ^ r := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [add_mul, one_mul, pow_succ, pow_succ]
      exact (hN_mul (k * d) d _ x (Nat.mul_pos hk hd) hd).trans
        (mul_le_mul_of_nonneg_right ih (apply_nonneg _ _))
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i s' hi ih =>
    have hi1 := hα i (Finset.mem_insert_self i s')
    by_cases hs' : s' = ∅
    · subst hs'; simpa using hpow (f i) (α i) hi1
    · have hs'1 : ∀ j ∈ s', 1 ≤ α j := fun j hj ↦ hα j (Finset.mem_insert_of_mem hj)
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
      have hsum1 : 1 ≤ (∑ j ∈ s', α j) * d := Nat.mul_pos
        (lt_of_lt_of_le (hs'1 j₀ hj₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)) hd
      rw [Finset.sum_insert hi, add_mul, Finset.prod_insert hi, Finset.prod_insert hi]
      exact (hN_mul _ _ _ _ (Nat.mul_pos hi1 hd) hsum1).trans
        (mul_le_mul (hpow (f i) (α i) hi1) (ih ⟨j₀, hj₀⟩ hs'1)
          (apply_nonneg _ _) (pow_nonneg (apply_nonneg _ _) _))

private lemma nonarch_prod_pow_ge {ι : Type*}
    (χ : ℕ → NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) A)
    (hχ_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → χ p a + χ q b ≤ χ (p + q) (a * b))
    {d : ℕ} (hd : 1 ≤ d) (f : ι → A) (s : Finset ι) (hs : s.Nonempty)
    (α : ι → ℕ) (hα : ∀ i ∈ s, 1 ≤ α i) :
    ∑ i ∈ s, χ (α i * d) (f i ^ α i) ≤ χ ((∑ i ∈ s, α i) * d) (∏ i ∈ s, f i ^ α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i s' hi ih =>
    have hi1 := hα i (Finset.mem_insert_self i s')
    by_cases hs' : s' = ∅
    · subst hs'; simp
    · have hs'1 : ∀ j ∈ s', 1 ≤ α j := fun j hj ↦ hα j (Finset.mem_insert_of_mem hj)
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
      have hsum1 : 1 ≤ (∑ j ∈ s', α j) * d := Nat.mul_pos
        (lt_of_lt_of_le (hs'1 j₀ hj₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)) hd
      rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, Finset.prod_insert hi]
      exact (add_le_add_right (ih ⟨j₀, hj₀⟩ hs'1) _).trans
        (hχ_mul _ _ _ _ (Nat.mul_pos hi1 hd) hsum1)

/-- **Multinomial homogenization estimate**: for a graded submultiplicative seminorm family `N_A`
and superadditive non-Archimedean norm family `χ` on `A`, with `M * N * l * t` exponent. -/
theorem nonarchRay_pow_sum_le (N_A : ℕ → Seminorm ℂ A)
    (hN_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → N_A (p + q) (a * b) ≤ N_A p a * N_A q b)
    (χ : ℕ → NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) A)
    (hχ_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → χ p a + χ q b ≤ χ (p + q) (a * b))
    {N d l m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (f : Fin N → A) (w_hom : Fin N → ℝ) {M t ε : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h_large : ∀ i r, l ≤ r → 1 ≤ r → f i ^ r ≠ 0 →
      (r : ℝ) * (w_hom i - ε) ≤ (χ (r * d) (f i ^ r)).untopD 0)
    (h_small : ∀ i r, 1 ≤ r → r ≤ l → f i ^ r ≠ 0 →
      (r : ℝ) * (w_hom i - M) ≤ (χ (r * d) (f i ^ r)).untopD 0) :
    nonarchRay (N_A (m * d)) (χ (m * d)) t ((∑ i : Fin N, f i) ^ m) ≤
      Real.exp (M * (N : ℝ) * (l : ℝ) * t) * Real.exp (ε * (m : ℝ) * t) *
        (∑ i : Fin N, N_A d (f i) * Real.exp (-t * w_hom i)) ^ m := by
  let univN : Finset (Fin N) := Finset.univ
  have hexp_mult : (∑ i : Fin N, N_A d (f i) * Real.exp (-t * w_hom i)) ^ m =
      ∑ α ∈ univN.piAntidiag m, (Nat.multinomial univN α : ℝ) *
        ∏ i : Fin N, (N_A d (f i) * Real.exp (-t * w_hom i)) ^ α i := by
    simpa [Nat.cast_sum] using Finset.sum_pow_eq_sum_piAntidiag univN
      (fun i : Fin N ↦ N_A d (f i) * Real.exp (-t * w_hom i)) m
  rw [hexp_mult, Finset.mul_sum]; let idxEquiv := (univN.piAntidiag m).equivFin
  have hsum_f : (∑ i : Fin N, f i) ^ m = ∑ k : Fin (univN.piAntidiag m).card,
      (Nat.multinomial univN (idxEquiv.symm k).1 : ℂ) •
        ∏ i : Fin N, f i ^ (idxEquiv.symm k).1 i := by
    rw [Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_attach (univN.piAntidiag m)]
    simpa [Algebra.smul_def] using (Equiv.sum_comp idxEquiv.symm
      fun α : {α // α ∈ univN.piAntidiag m} ↦
        (Nat.multinomial univN α.1 : ℂ) • ∏ i : Fin N, f i ^ α.1 i).symm
  have hray' : nonarchRay (N_A (m * d)) (χ (m * d)) t ((∑ i : Fin N, f i) ^ m) ≤
      ∑ α ∈ univN.piAntidiag m,
        Real.exp (-t * (χ (m * d) ((Nat.multinomial univN α : ℂ) •
          ∏ i : Fin N, f i ^ α i)).untopD 0) *
          N_A (m * d) ((Nat.multinomial univN α : ℂ) • ∏ i : Fin N, f i ^ α i) := by
    refine (nonarchRay_le_sum_mul (N_A (m * d)) (χ (m * d)) t _ hsum_f).trans_eq ?_
    rw [← Finset.sum_attach (univN.piAntidiag m)]
    exact Equiv.sum_comp idxEquiv.symm fun α : {α // α ∈ univN.piAntidiag m} ↦
      Real.exp (-t * (χ (m * d) ((Nat.multinomial univN α.1 : ℂ) •
        ∏ i : Fin N, f i ^ α.1 i)).untopD 0) *
        N_A (m * d) ((Nat.multinomial univN α.1 : ℂ) • ∏ i : Fin N, f i ^ α.1 i)
  refine hray'.trans (Finset.sum_le_sum fun α hα ↦ ?_)
  have hα_sum : ∑ i : Fin N, α i = m := (Finset.mem_piAntidiag.mp hα).1
  let g : A := (Nat.multinomial univN α : ℂ) • ∏ i : Fin N, f i ^ α i
  change Real.exp (-t * (χ (m * d) g).untopD 0) * N_A (m * d) g ≤ _
  by_cases hg : g = 0
  · rw [hg, map_zero (N_A (m * d)), mul_zero]; positivity
  · have hmult_ne : (Nat.multinomial univN α : ℂ) ≠ 0 := fun h0 ↦ hg (by simp [g, h0])
    have hprod_ne : ∏ i : Fin N, f i ^ α i ≠ 0 := fun h0 ↦ hg (by simp [g, h0])
    let S : Finset (Fin N) := univN.filter (fun i : Fin N ↦ 0 < α i)
    have hS_pos : ∀ i ∈ S, 1 ≤ α i := fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hS_zero : ∀ i ∉ S, α i = 0 := fun i hi ↦ by
      have : ¬ 0 < α i := fun hp ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩); omega
    have hS_ne : S.Nonempty := by
      by_contra hS0; rw [Finset.not_nonempty_iff_eq_empty] at hS0
      have hzero : ∀ i : Fin N, α i = 0 := fun i ↦ hS_zero i (by simp [hS0])
      simp [hzero] at hα_sum; omega
    have hsum_S : ∑ i ∈ S, α i = m := by
      rw [← hα_sum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ hS_zero i hi
    have hprod_S : ∏ i : Fin N, f i ^ α i = ∏ i ∈ S, f i ^ α i :=
      (Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hS_zero i hi]).symm
    have hN_g : N_A (m * d) g ≤ (Nat.multinomial univN α : ℝ) * ∏ i : Fin N, N_A d (f i) ^ α i := by
      dsimp [g]; rw [map_smul_eq_mul, Complex.norm_natCast]
      have hp := seminorm_prod_pow_le N_A hN_mul hd f S hS_ne α hS_pos
      rw [hsum_S, ← hprod_S, Finset.prod_subset (Finset.filter_subset _ _)
        (fun i _ hi ↦ by simp [hS_zero i hi])] at hp
      exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    have hfi_ne : ∀ i : Fin N, f i ^ α i ≠ 0 := fun i h0 ↦
      hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hχ_sum_le : ∑ i ∈ S, (χ (α i * d) (f i ^ α i)).untopD 0 ≤ (χ (m * d) g).untopD 0 := by
      have hχ_prod := nonarch_prod_pow_ge χ hχ_mul hd f S hS_ne α hS_pos
      have hχ_g : χ (m * d) g = χ (m * d) (∏ i : Fin N, f i ^ α i) := by
        dsimp [g]
        rw [(χ (m * d)).map_smul, NonarchimedeanNorm.trivAddVal_of_ne_zero hmult_ne, zero_add]
      rw [hsum_S, ← hprod_S, ← hχ_g] at hχ_prod
      have hcoe : ∑ i ∈ S, χ (α i * d) (f i ^ α i) =
          ((∑ i ∈ S, (χ (α i * d) (f i ^ α i)).untopD 0 : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases hv : χ (α i * d) (f i ^ α i) with
        | top => exact (hfi_ne i ((χ (α i * d)).map_eq_top_iff.mp hv)).elim
        | coe r => simp
      rw [hcoe] at hχ_prod
      cases hvg : χ (m * d) g with
      | top => exact (hg ((χ (m * d)).map_eq_top_iff.mp hvg)).elim
      | coe r => rw [hvg, WithTop.coe_le_coe] at hχ_prod; simpa using hχ_prod
    have hexp_bound : -t * (χ (m * d) g).untopD 0 ≤
        (M * (N : ℝ) * (l : ℝ) * t) + (ε * (m : ℝ) * t) +
          ∑ i : Fin N, (α i : ℝ) * (-t * w_hom i) := by
      have h1 : -t * (χ (m * d) g).untopD 0 ≤ ∑ i ∈ S, -t * (χ (α i * d) (f i ^ α i)).untopD 0 := by
        rw [← Finset.mul_sum, neg_mul, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hχ_sum_le ht)
      have hterm_i : ∀ i ∈ S, -t * (χ (α i * d) (f i ^ α i)).untopD 0 ≤
          (α i : ℝ) * (-t * w_hom i) + ε * (α i : ℝ) * t + M * (l : ℝ) * t := fun i hi ↦ by
        have hi_pos := hS_pos i hi; have hmlt : 0 ≤ M * (l : ℝ) * t := by positivity
        have hεt : 0 ≤ ε * (α i : ℝ) * t := by positivity
        by_cases hli : l ≤ α i
        · have := h_large i (α i) hli hi_pos (hfi_ne i); nlinarith
        · have hle_l := le_of_not_ge hli; have := h_small i (α i) hi_pos hle_l (hfi_ne i)
          have h1' : (α i : ℝ) ≤ l := Nat.cast_le.mpr hle_l
          have h2' : M * (α i : ℝ) * t ≤ M * (l : ℝ) * t := by gcongr
          nlinarith
      have hsum_S_eq :
          ∑ i ∈ S, (α i : ℝ) * (-t * w_hom i) = ∑ i : Fin N, (α i : ℝ) * (-t * w_hom i) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simp [hS_zero i hi]
      have hsum_ε : ∑ i ∈ S, ε * (α i : ℝ) * t = ε * (m : ℝ) * t := by
        have hcast : ∑ i ∈ S, (α i : ℝ) = (m : ℝ) := by exact_mod_cast hsum_S
        calc ∑ i ∈ S, ε * (α i : ℝ) * t = (∑ i ∈ S, (α i : ℝ)) * (ε * t) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ε * (m : ℝ) * t := by rw [hcast]; ring
      have hsum_M : ∑ _i ∈ S, M * (l : ℝ) * t ≤ M * (N : ℝ) * (l : ℝ) * t := by
        have hcard : (S.card : ℝ) ≤ N :=
          by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
        simpa [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ M * (l : ℝ) * t)
      calc -t * (χ (m * d) g).untopD 0 ≤ ∑ i ∈ S, -t * (χ (α i * d) (f i ^ α i)).untopD 0 := h1
        _ ≤ ∑ i ∈ S, ((α i : ℝ) * (-t * w_hom i) + ε * (α i : ℝ) * t + M * (l : ℝ) * t) :=
            Finset.sum_le_sum hterm_i
        _ = (∑ i ∈ S, (α i : ℝ) * (-t * w_hom i)) + (∑ i ∈ S, ε * (α i : ℝ) * t) +
              (∑ _i ∈ S, M * (l : ℝ) * t) := by simp_rw [Finset.sum_add_distrib]
        _ ≤ (M * (N : ℝ) * (l : ℝ) * t) + (ε * (m : ℝ) * t) +
              ∑ i : Fin N, (α i : ℝ) * (-t * w_hom i) := by rw [hsum_S_eq, hsum_ε]; linarith
    have hexp_g : Real.exp (-t * (χ (m * d) g).untopD 0) ≤
        Real.exp (M * (N : ℝ) * (l : ℝ) * t) * Real.exp (ε * (m : ℝ) * t) *
          ∏ i : Fin N, Real.exp (-t * w_hom i) ^ α i :=
      (Real.exp_le_exp.mpr hexp_bound).trans_eq <| by
        rw [Real.exp_add, Real.exp_add, Real.exp_sum]; congr 1
        exact Finset.prod_congr rfl fun i _ ↦ Real.exp_nat_mul _ _
    exact (mul_le_mul hexp_g hN_g (apply_nonneg _ _) (by positivity)).trans_eq <| by
      simp_rw [mul_pow, Finset.prod_mul_distrib]; ring

/-- **Asymptotic Fekete homogenization bound**: any `R : ℝ` bounded eventually by
`(nonarchRay (N_A (m * d)) (χ (m * d)) t ((∑ i, f i) ^ m)) ^ (1 / m)` satisfies
`R ≤ ∑ i, N_A d (f i) * Real.exp (-t * homogenizeWeight w d (f i))`. -/
theorem tendsto_homogenizeRay_le [IsDomain A] (N_A : ℕ → Seminorm ℂ A)
    (hN_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → N_A (p + q) (a * b) ≤ N_A p a * N_A q b)
    (χ : ℕ → NonarchimedeanNorm (NonarchimedeanNorm.trivAddVal ℂ) A)
    (hχ_mul : ∀ p q a b, 1 ≤ p → 1 ≤ q → χ p a + χ q b ≤ χ (p + q) (a * b))
    {M_χ : ℝ} (hχ_bdd : ∀ k a, 1 ≤ k → a ≠ 0 → (χ k a).untopD 0 ≤ M_χ * k)
    {N d : ℕ} (hd : 1 ≤ d) (f : Fin N → A) {t R : ℝ} (ht : 0 ≤ t)
    (hR : ∀ᶠ m : ℕ in atTop,
      R ≤ (nonarchRay (N_A (m * d)) (χ (m * d)) t ((∑ i : Fin N, f i) ^ m)) ^ (1 / (m : ℝ))) :
    let w : ℕ → A → ℝ := fun k a ↦ @ite ℝ (a = 0) (Classical.propDecidable _) 0 ((χ k a).untopD 0)
    R ≤ ∑ i : Fin N, N_A d (f i) * Real.exp (-t * homogenizeWeight w d (f i)) := by
  intro w; let w_hom : Fin N → ℝ := fun i ↦ homogenizeWeight w d (f i)
  let S_rhs : ℝ := ∑ i : Fin N, N_A d (f i) * Real.exp (-t * w_hom i)
  have hS_rhs_nn : 0 ≤ S_rhs := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (apply_nonneg (N_A d) (f i)) (Real.exp_pos _).le
  have hpow_nz : ∀ a : A, a ≠ 0 → ∀ m n, 1 ≤ m → 1 ≤ n →
      w (m * d) (a ^ m) + w (n * d) (a ^ n) ≤ w ((m + n) * d) (a ^ (m + n)) :=
    fun a ha m n hm hn ↦ by
    have h1 := pow_ne_zero m ha; have h2 := pow_ne_zero n ha; have h3 := pow_ne_zero (m + n) ha
    simp only [w, h1, h2, h3, ↓reduceIte]
    have hle := hχ_mul (m * d) (n * d) (a ^ m) (a ^ n) (Nat.mul_pos hm hd) (Nat.mul_pos hn hd)
    rw [← add_mul, ← pow_add] at hle
    lift χ (m * d) (a ^ m) to ℝ using ((χ (m * d)).map_ne_top_iff.mpr h1) with x₁
    lift χ (n * d) (a ^ n) to ℝ using ((χ (n * d)).map_ne_top_iff.mpr h2) with x₂
    lift χ ((m + n) * d) (a ^ (m + n)) to ℝ using ((χ ((m + n) * d)).map_ne_top_iff.mpr h3) with x₃
    rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle; simpa only [WithTop.untopD_coe] using hle
  have hbdd_nz : ∀ a : A, a ≠ 0 → ∀ m, 1 ≤ m →
      w (m * d) (a ^ m) ≤ max M_χ 0 * ((m * d : ℕ) : ℝ) := fun a ha m hm ↦ by
    have h1 := pow_ne_zero m ha; simp only [w, h1, ↓reduceIte]
    exact (hχ_bdd (m * d) (a ^ m) (Nat.mul_pos hm hd) h1).trans
      (mul_le_mul_of_nonneg_right (le_max_left M_χ 0) (Nat.cast_nonneg _))
  have heps : ∀ ε : ℝ, 0 < ε → R ≤ Real.exp (ε * t) * S_rhs := fun ε hε ↦ by
    have hthr : ∀ i : Fin N, ∃ L_i : ℕ, 1 ≤ L_i ∧ ∀ r : ℕ, L_i ≤ r → f i ^ r ≠ 0 →
        (r : ℝ) * (w_hom i - ε) ≤ (χ (r * d) (f i ^ r)).untopD 0 := fun i ↦ by
      by_cases hfi0 : f i = 0
      · exact ⟨1, le_rfl, fun r hr hfr ↦ absurd (by rw [hfi0, zero_pow (by omega)]) hfr⟩
      · obtain ⟨L_i, hL_i⟩ := eventually_atTop.mp ((tendsto_homogenizeWeight_on_pow (f i)
          (hpow_nz (f i) hfi0) (hbdd_nz (f i) hfi0)).eventually (lt_mem_nhds (sub_lt_self _ hε)))
        refine ⟨max L_i 1, le_max_right L_i 1, fun r hr hfr ↦ ?_⟩
        have hr_cast : (0 : ℝ) < r := Nat.cast_pos.mpr ((le_max_right L_i 1).trans hr)
        have hlt := hL_i r ((le_max_left L_i 1).trans hr)
        simp only [w, hfr, ↓reduceIte] at hlt; rw [mul_comm]; exact (le_div_iff₀ hr_cast).mp hlt.le
    choose L _ hL_spec using hthr
    let l : ℕ := (Finset.univ.sup L) + 1
    let pairs := @Finset.filter (Fin N × ℕ) (fun p ↦ f p.1 ^ p.2 ≠ 0)
      (Classical.decPred _) ((Finset.univ : Finset (Fin N)) ×ˢ Finset.Icc 1 l)
    let gap : Fin N × ℕ → ℝ :=
      fun p ↦ max 0 (w_hom p.1 - (χ (p.2 * d) (f p.1 ^ p.2)).untopD 0 / (p.2 : ℝ))
    let M : ℝ := if h : pairs.Nonempty then pairs.sup' h gap else 0
    have hM : 0 ≤ M := by
      dsimp [M]; split_ifs with h
      · obtain ⟨p₀, hp₀⟩ := h; exact (le_max_left _ _).trans (Finset.le_sup' gap hp₀)
      · exact le_rfl
    have h_small : ∀ i r, 1 ≤ r → r ≤ l → f i ^ r ≠ 0 →
        (r : ℝ) * (w_hom i - M) ≤ (χ (r * d) (f i ^ r)).untopD 0 := fun i r hr1 hrl hfr ↦ by
      have hp_mem : (i, r) ∈ pairs := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr ⟨hr1, hrl⟩⟩, hfr⟩
      have hleM : w_hom i - (χ (r * d) (f i ^ r)).untopD 0 / (r : ℝ) ≤ M := by
        dsimp [M]; split_ifs with hne
        · exact (le_max_right _ _).trans (Finset.le_sup' gap hp_mem)
        · exact absurd ⟨(i, r), hp_mem⟩ hne
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hmul := mul_le_mul_of_nonneg_left hleM hr_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hr_pos.ne'] at hmul; linarith
    have htend_rhs : Tendsto (fun m : ℕ ↦
        Real.exp (M * (N : ℝ) * (l : ℝ) * t / (m : ℝ)) * (Real.exp (ε * t) * S_rhs))
        atTop (𝓝 (1 * (Real.exp (ε * t) * S_rhs))) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const _
    refine (tendsto_le_of_eventuallyLE tendsto_const_nhds htend_rhs ?_).trans_eq (one_mul _)
    filter_upwards [hR, eventually_ge_atTop 1] with m hmR hm1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hbound := nonarchRay_pow_sum_le N_A hN_mul χ hχ_mul hd hm1 f w_hom hM ht hε.le
      (fun i r hr _ hfr ↦ hL_spec i r ((Finset.le_sup (Finset.mem_univ i)).trans
        (Nat.le_of_succ_le hr)) hfr) h_small
    have hrpow := Real.rpow_le_rpow (apply_nonneg _ _) hbound (by positivity : 0 ≤ 1 / (m : ℝ))
    rw [Real.mul_rpow (by positivity) (pow_nonneg hS_rhs_nn m),
      Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, one_div,
      Real.pow_rpow_inv_natCast hS_rhs_nn (by omega), ← Real.exp_mul, ← Real.exp_mul,
      show M * (N : ℝ) * (l : ℝ) * t * (m : ℝ)⁻¹ = M * (N : ℝ) * (l : ℝ) * t / (m : ℝ) by ring,
      show ε * (m : ℝ) * t * (m : ℝ)⁻¹ = ε * t by field_simp [hm_pos.ne'],
      mul_assoc, ← one_div] at hrpow
    exact hmR.trans hrpow
  have htend_seq : Tendsto (fun k : ℕ ↦ Real.exp (((1 : ℝ) / ((k : ℝ) + 1)) * t) * S_rhs)
      atTop (𝓝 (Real.exp (0 * t) * S_rhs)) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const t)).mul_const S_rhs)
  refine (tendsto_le_of_eventuallyLE tendsto_const_nhds htend_seq (eventually_atTop.mpr
    ⟨0, fun k _ ↦ heps (1 / ((k : ℝ) + 1)) (by positivity)⟩)).trans_eq ?_
  rw [zero_mul, Real.exp_zero, one_mul]

end GradedAlgebraEstimate

end FeketeHomogenization

end Seminorm
